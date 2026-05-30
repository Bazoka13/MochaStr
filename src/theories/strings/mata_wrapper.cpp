#include "mocha/theories/strings/mata_wrapper.h"
#include "utils/logging/profiling.h"

#include <iostream>
#include <stack>
#include <ctime>
#include <queue>
#include <cmath>

using namespace mata;
using namespace mata::nfa;
using namespace mata::nfa::builder;
using namespace mata::nft;
using namespace mata::applications;
using namespace mata::applications::strings;

namespace mocha::theories::strings {
    bool is_full(Term term){
        Kind kind = term_kind(term);
        if(kind==Kind::RE_ALL)
            return true;
        if(kind==Kind::RE_STAR&&term_kind(term_children(term)[0])==Kind::RE_ALLCHAR)
            return true;
        return false;
    }
    bool is_positive_full(Term term){
        Kind kind = term_kind(term);
        if(kind==Kind::RE_PLUS&&term_kind(term_children(term)[0])==Kind::RE_ALLCHAR)
            return true;
        if(kind==Kind::RE_CONCAT){
            std::vector<Term> children = term_children(term);
            if(children.size()==2){
                Term first = children[0];
                Term second = children[1];
                if((term_kind(first)==Kind::RE_ALLCHAR&&is_full(second))||
                   (term_kind(second)==Kind::RE_ALLCHAR&&is_full(first))){
                    return true;
                }
            }
        }   
        return false;
    }
    // Nfa large_concat(const Nfa& body_nfa, unsigned count) {
    //     Nfa nfa_part = create_empty_string_nfa();
    //     Nfa nfa = create_empty_string_nfa();
    //     //todo: optimize. It seems that simply (/5) is better than proof-based.
    //     // int tmp = (int)(count)/3;
    //     // const unsigned CONCAT  = (tmp<=400)?tmp:static_cast<unsigned>(std::cbrt((count * count) / 4u)) + 1;
    //     const unsigned CONCAT =100;
    //     for(unsigned i = 0; i < CONCAT; i++) {
    //         nfa_part.concatenate(body_nfa);
    //         nfa_part.trim();
    //     }
    //     unsigned cnt = 0;
    //     for(unsigned i = 0; i < count / CONCAT; i++) {
    //         nfa.concatenate( nfa_part);
    //         nfa.trim();
    //         cnt += CONCAT;
    //     }
    //     for(; cnt <= count; cnt++) {
    //         nfa.concatenate(body_nfa);
    //         nfa.trim();
    //     }
    //     return nfa;
    // }

    Nfa fast_power_concat(const Nfa& body_nfa, int count) {
        Nfa res = create_empty_string_nfa();
        Nfa nfa = body_nfa;
        while(count>0){
            if(count&1){
                res.concatenate(nfa);
                res.trim();
            }
            nfa.concatenate(nfa);
            nfa.trim();
            count>>=1;
        }
        return res;
    }

    
    void mata_wrapper::build_alphabet(Term term,EnumAlphabet* alphabet){
        Kind kind =term_kind(term);
        if(term_is_variable(term)){
            return;
        }
        if(term_is_string_literal(term)){
            mstring str_val = term_string_value(term);
            for(size_t i=0;i<str_val.size();++i){
                alphabet->add_new_symbol(str_val[i]);
            }
        }else if(kind==Kind::STR_TO_RE){
            std::vector<Term> children = term_children(term);
            // std::cout<<term_to_string(term)<<"\n";
            if(!term_is_string_literal(children[0])){
                throw std::runtime_error("str.to_re only support string literal now.");
            }
            build_alphabet(children[0],alphabet);
        }else if(kind==Kind::RE_RANGE){
            std::vector<Term> children = term_children(term);
            if(!term_is_string_literal(children[0])||!term_is_string_literal(children[1])){
                throw std::runtime_error("re.range only support string literal now.");
            }
            mstring from_str = term_string_value(children[0]);
            mstring to_str = term_string_value(children[1]);
            if(from_str.size()!=1||to_str.size()!=1){
                throw std::runtime_error("re.range only support single character now.");
            }
            if(from_str[0]>to_str[0]){
                throw std::runtime_error("re.range invalid range.");
            }
            for(uint32_t cp=from_str[0];cp<=to_str[0];++cp){
                alphabet->add_new_symbol(cp);
            }
        }else{
            std::vector<Term> children = term_children(term);
            for(auto child:children){
                build_alphabet(child,alphabet);
            }
        }
    }
    void mata_wrapper::build_word_nfa(mstring word,Nfa& nfa){
        nfa.clear();
        Symbol start_state = nfa.add_state();
        nfa.initial.insert(start_state);
        Symbol current_state = start_state;
        for(size_t i=0;i<word.size();++i){
            Symbol next_state = nfa.add_state();
            nfa.delta.add(current_state,word[i],next_state);
            current_state = next_state;
        }
        nfa.final.insert(current_state);
    }
    Nfa mata_wrapper::create_or_cache(Term term, EnumAlphabet* alphabet){
        if(nfa_cache_.find(term)!=nfa_cache_.end()){
            hits++;
            Nfa res = nfa_cache_[term];
            res.alphabet=alphabet;
            return res;
        }
        return Nfa(0,{},{},alphabet);
    }
    void mata_wrapper::build_nfa(Term term,Nfa& nfa,EnumAlphabet* alphabet,bool determinize, bool make_complement,bool do_cache){
        // MOCHA_PROFILE_THIS_FUNCTION();
        if(do_cache && nfa_cache_.find(term)!=nfa_cache_.end()){
            hits++;
            nfa = nfa_cache_[term];
            if(make_complement){
                nfa = complement(nfa,*alphabet,{{"algorithm", "classical"}});
            }
            return;
        }
        // std::cout<<"Building Nfa for term: "<<term_to_string(term)<<std::endl;
        if(term_is_variable(term)){
            throw std::runtime_error("cannot build nfa for variable.");
        }
        Kind kind =term_kind(term);
        
        if(term_is_string_literal(term)){
            mstring str_val = term_string_value(term);
            build_word_nfa(str_val,nfa);
            nfa_cache_[term]=nfa;
            return;
        }
        if(!term_is_reglan(term)){
            throw std::runtime_error("cannot build nfa for non-regular language.");
        }
        
        std::stack<std::pair<Term,bool>> postorder_stack;
        postorder_stack.push({term,false});
        std::stack<Nfa> nfa_stack;
        std::unordered_map<Term, unsigned> num_of_regex_arguments;
        while(!postorder_stack.empty()){
            
            auto [current_term,visited] = postorder_stack.top();
            postorder_stack.pop();
            if(do_cache && nfa_cache_.find(current_term)!=nfa_cache_.end()){
                Nfa cached_nfa = nfa_cache_[current_term];
                cached_nfa.alphabet=alphabet;
                nfa_stack.push(std::move(cached_nfa));
                continue;
            }
            if(!visited){
                postorder_stack.push({current_term,true});
                std::vector<Term> args = term_children(current_term),children;
                for(const auto& arg:args){
                    if(term_is_reglan(arg)){
                        children.push_back(arg);
                    }
                }
                num_of_regex_arguments[current_term] = children.size();
                for (auto child : children) {
                    postorder_stack.push({child, false});
                }
            }else{
                std::vector<Nfa> arg_nfas;
                unsigned num_of_children = num_of_regex_arguments.at(current_term);
                for (unsigned arg_idx = 0; arg_idx < num_of_children; ++arg_idx) {
                    arg_nfas.push_back(std::move(nfa_stack.top()));
                    nfa_stack.pop();
                }
                // std::cout<< "Building Nfa for term: " << term_to_string(current_term) << std::endl;
                Kind current_kind = term_kind(current_term);
                Nfa result=create_or_cache(current_term,alphabet);
                if (current_kind==Kind::STR_TO_RE) {
                    mstring arg_string= term_string_value(term_children(current_term)[0]);
                    build_word_nfa(arg_string,result);
                } else if (current_kind==Kind::RE_CONCAT) {
                    result = std::move(arg_nfas.at(0));
                    for (unsigned int i = 1; i < num_of_children; ++i) {
                        result.concatenate( arg_nfas.at(i));
                        // std::cout<<result.print_to_dot()<<"\n";
                        // result.alphabet->clear();
                       arg_nfas[i].clear();
                    }
                    result = result.trim();            
                } else if (current_kind==Kind::RE_COMP) { 
                    result = std::move(arg_nfas.at(0));
                    if (current_term == term) {
                        make_complement = !make_complement;
                    } else {
                        result = complement(result,*alphabet,{{"algorithm", "classical"}});
                    }
                } else if (is_positive_full(current_term)) { 
                    auto st = result.add_state(),ed = result.add_state();
                    result.initial.insert(st);
                    result.final.insert(ed);
                    for (const auto& symbol : alphabet->get_alphabet_symbols()) {
                        result.delta.add(st, symbol, ed);
                        result.delta.add(ed, symbol, ed);
                    }
                } else if (current_kind==Kind::RE_NONE) { 
                    // Nfa is already empty.
                }else if (current_kind==Kind::RE_ALLCHAR) { 
                    auto st = result.add_state(),ed = result.add_state();
                    result.initial.insert(st);
                    result.final.insert(ed);
                    for (const auto& symbol : alphabet->get_alphabet_symbols()) {
                        result.delta.add(st, symbol, ed);
                    }
                } else if (is_full(current_term)) {
                    auto st = result.add_state();
                    result.initial.insert(st);
                    result.final.insert(st);
                    for (const auto& symbol : alphabet->get_alphabet_symbols()) {
                        result.delta.add(st, symbol, st);
                    }
                } else if (current_kind==Kind::RE_INTER) { 
                    result = std::move(arg_nfas.at(0));
                    if (result.num_of_states() >= RED_BOUND) {
                        result = mata::nfa::reduce(result);
                    }
                    for (unsigned int i = 1; i < num_of_children; ++i) {
                        Nfa next_arg = std::move(arg_nfas.at(i));
                        if (next_arg.num_of_states() >= RED_BOUND) {
                            next_arg = mata::nfa::reduce(next_arg);
                        }
                        result = intersection(result, next_arg).trim();
                    }
                } else if (current_kind==Kind::RE_LOOP) {
                    int low, high;
                    auto children = term_children(current_term);
                    if (children.size() == 3) {
                        low = static_cast<int>(term_int_value(children[0]));
                        high = static_cast<int>(term_int_value(children[1]));
                    }else throw std::runtime_error("loop should contain at least lower bound");
                    
                    Nfa body_nfa = std::move(arg_nfas[0]);
                    if (body_nfa.is_lang_empty()) {
                        if (low == 0) {
                            result = create_empty_string_nfa();
                            result.alphabet=alphabet;
                        } else {
                            result = std::move(body_nfa);
                        }
                    } else if(body_nfa.is_universal(*alphabet)) {
                        result = std::move(body_nfa);
                    } else {
                        body_nfa.unify_final();
                        body_nfa.unify_initial();
                        body_nfa = reduce(body_nfa);
                        result = create_empty_string_nfa();
                        result.alphabet=alphabet;
                        
                        result = fast_power_concat(body_nfa, low);
                        // if(low >= LOOP_BOUND) {
                        //     result = large_concat(body_nfa, low);
                        // } else {
                        //     for (unsigned i = 0; i < low; ++i) {
                        //         result.concatenate(body_nfa);
                        //         result = result.trim();
                        //     }
                        // }
                        auto new_state = body_nfa.add_state();
                        body_nfa.initial.insert(new_state);
                        body_nfa.final.insert(new_state);
                        body_nfa.unify_initial();
                        body_nfa = mata::nfa::reduce(body_nfa);

                        auto tmp_nfa = fast_power_concat(body_nfa, high - low);
                        // int cnt = (high - low) / 2;
                        //  for (int i = 0; i < (int(high)-int(low))/2-1; ++i) {
                        //     tmp_nfa.concatenate(body_nfa);
                        //     tmp_nfa = tmp_nfa.trim();
                        // }
                        // tmp_nfa.concatenate(tmp_nfa); tmp_nfa = tmp_nfa.trim();
                        // if(cnt+cnt!=int(high)-int(low)) {
                        //     tmp_nfa.concatenate(body_nfa); tmp_nfa = tmp_nfa.trim();
                        // }
                        result.concatenate(tmp_nfa);
                        result = result.trim();
                    }

                }else if (current_kind==Kind::RE_OPT) {
                    result = std::move(arg_nfas.at(0));
                    result.unify_initial();
                    for (const auto& initial : result.initial) {
                        result.initial.insert(initial);
                    }
                } else if (current_kind==Kind::RE_RANGE) { 
                    auto children = term_children(current_term);
                    const auto range_begin=children[0];
                    const auto range_end=children[1];
                    const auto range_begin_value=term_string_value(range_begin)[0];
                    const auto range_end_value=term_string_value(range_end)[0];
                    auto st = result.add_state(),ed = result.add_state();
                    result.initial.insert(st);
                    result.final.insert(ed);
                    auto current_value=  range_begin_value;
                    while (current_value <= range_end_value) {
                        result.delta.add(st, current_value, ed);
                        ++current_value;
                    }
                } else if (current_kind==Kind::STR_REV) { 
                    throw std::runtime_error("reverse is unsupported");
                } else if (current_kind==Kind::RE_UNION) {
                    result = std::move(arg_nfas.at(0));
                    for(unsigned int i=1;i<num_of_children;++i){
                        result.unite_nondet_with(arg_nfas.at(i));
                    }           
                } else if (current_kind==Kind::RE_STAR) { 
                    result = std::move(arg_nfas.at(0));
                    for (const auto& final : result.final) {
                        for (const auto& initial : result.initial) {
                            result.delta.add(final,mata::nfa::EPSILON,initial);
                        }
                    }
                    result.remove_epsilon();
                    auto new_state = result.add_state();
                    result.initial.insert(new_state);
                    result.final.insert(new_state);

                } else if (current_kind==Kind::RE_PLUS) {
                    result = std::move(arg_nfas.at(0));
                    for (const auto& final : result.final) {
                        for (const auto& initial : result.initial) {
                            result.delta.add(final,mata::nfa::EPSILON, initial);
                        }
                    }
                    result.remove_epsilon();
                }else {
                    throw std::runtime_error("unsupported operation in regex");
                }
                if(result.num_of_states() < RED_BOUND) {
                    result = mata::nfa::reduce(result);
                }
                if(do_cache)
                    nfa_cache_[current_term]=result;
                nfa_stack.push(std::move(result));
            }
        }
        Nfa final_result = std::move(nfa_stack.top());

        if(determinize && !make_complement) { 
            final_result = minimize(final_result);
        }
        if (make_complement) {
            final_result = complement(final_result,*alphabet,{{"algorithm", "classical"}});
        }
        nfa = std::move(final_result);
        if(do_cache)
            nfa_cache_[term]=nfa;
    }

    bool prefix_automaton::add(const mstring& pattern, const mstring& target){
        if(pattern.empty())return true;
        auto delimiter = pattern[0];
        if (replace_chars[delimiter] || find_non_delimiters[delimiter]) {
            return false;
        }
        for(size_t i=1;i<pattern.size();++i){
            if (replace_chars[pattern[i]] || find_delimiters[pattern[i]] || pattern[i] == delimiter) {
                return false;
            }
        }
        std::set<State> current_states = one_symbol_replace_to_prefix_state[delimiter];
        for(size_t i=1;i<pattern.size();++i){
            if (current_states.empty()) { break; }
            const Symbol& find_char = pattern[i];
            std::set<State> next_states;
            for (const State& current_state : current_states) {
                auto successor = nfa_.delta[current_state].find(find_char);
                if(successor!=nfa_.delta[current_state].end()){
                    auto successors_ = successor->targets;
                    if(!nfa_.final.contains(*successors_.begin())){
                        next_states.insert(*successors_.begin());
                    }
                }
            }
            current_states = next_states;
        }
        if (!current_states.empty()) {
            return false;
        }
        if(nfa_.initial.size()>1)throw std::runtime_error("prefix automaton initial state size >1");
        State initial_state = *nfa_.initial.begin();

        assert(initial_state==0);

        if(nfa_.delta[initial_state].find(delimiter) == nfa_.delta[initial_state].end()){
            State next_state = nfa_.add_state();
            nfa_.delta.add(initial_state, delimiter, next_state);
            replacing_map[next_state] = Word{delimiter};
            one_symbol_replace_to_prefix_state[delimiter].insert(next_state);
        }

        current_states = one_symbol_replace_to_prefix_state[delimiter];
        for(size_t i=1;i<pattern.size();++i){
            if (current_states.empty()) { break; }
            const Symbol& find_char = pattern[i];
            std::set<State> next_states;
            for (State current_state : current_states) {
                auto successor = nfa_.delta[current_state].find(find_char);
                if(successor!=nfa_.delta[current_state].end()){
                    auto successors_ = successor->targets;
                    if(!nfa_.final.contains(successors_.front())){
                        next_states.insert(successors_.front());
                    }
                } else {
                    State next_state = nfa_.add_state();
                    nfa_.delta.add(current_state, find_char, next_state);
                    Word replacing_word = replacing_map.at(current_state);
                    replacing_word.push_back(find_char);
                    replacing_map[next_state] = replacing_word;
                    next_states.insert(next_state);
                }
            }
            current_states = next_states;
        }
        if (!current_states.empty()) { 
            find_delimiters.set(delimiter);
           for(size_t i=1;i<pattern.size();++i){
                auto non_delimiter = pattern[i];
                find_non_delimiters.set(non_delimiter);
            }
            if (target.size() != 1) {
                for (unsigned target_char : target.data()) {
                    replace_chars.set(target_char);
                }
            } else {
                find_delimiters.set(target[0]);
            }

            for (State current_state : current_states) {
                nfa_.final.insert(current_state);
                replacing_map[current_state] = target.data();
                if (target.size() == 1) {
                    one_symbol_replace_to_prefix_state[target[0]].insert(current_state);
                }
            }
        }
        return true;
    }

    void prefix_automaton::build_nft(Nft& nft, EnumAlphabet* alphabet){
        nft.alphabet=alphabet;
        nft = Nft{2, {0}, {0, 1}};
        auto delta_add = [&nft,this](Symbol input, const Word& output, State source,State target) {
            if(output.empty())
                nft.add_transition(source, {input, mata::nft::EPSILON}, target);
            else if(output.size()==1)
                nft.add_transition(source, {input, output[0]}, target);
            else{
                State next_state = nft.add_state();
                nft.add_transition(source, {input, output[0]},next_state);
                
                for (size_t i = 1; i < output.size()-1; ++i) {
                    State temp_state = nft.add_state();
                    nft.add_transition(next_state, {mata::nft::EPSILON, output[i]}, temp_state);
                    next_state = temp_state;
                }
                nft.add_transition(next_state, {mata::nft::EPSILON, output.back()}, target);
            }
        };
        
        
        std::queue<std::pair<State,State> > worklist;
        worklist.push({0, 0});
        std::map<State,State> prefix_state_to_result_state{};
        while (!worklist.empty()) {
            const auto [prefix_state, result_state] = worklist.front();
            worklist.pop();
            for (Symbol symbol : alphabet->get_alphabet_symbols()) {
                auto successor = nfa_.delta[prefix_state].find(symbol);
                if (successor!=nfa_.delta[prefix_state].end()) {
                    auto next_prefix_state = successor->targets;
                    if(next_prefix_state.size()>1||next_prefix_state.empty()){
                        throw std::runtime_error("prefix automaton is nondeterministic");
                    }
                    auto n_state = *next_prefix_state.begin();
                    auto trans_map = nfa_.delta;
                    bool is_last = trans_map[n_state].empty();
                    if (is_last) {
                        delta_add(symbol, replacing_map.at(n_state), result_state, 0);
                    } else {
                        State next_result_state = nft.add_state();
                        nft.add_transition(result_state, {symbol, mata::nft::EPSILON}, next_result_state);
                        worklist.push({n_state, next_result_state});
                        prefix_state_to_result_state[n_state] = next_result_state;
                        delta_add(symbol, replacing_map.at(n_state), result_state, 1);
                    }
                } else {
                    Word replacing_word = replacing_map[prefix_state];
                    auto p_successor = nfa_.delta[0].find(symbol); 
                    if (p_successor!=nfa_.delta[0].end()) {
                        auto prefix_state_for_delimiter = p_successor->targets;
                        if(prefix_state_for_delimiter.size()>1||prefix_state_for_delimiter.empty()){
                            throw std::runtime_error("prefix automato is nondeterministic");
                        }
                        auto p_state = *prefix_state_for_delimiter.begin();
                        auto trans_map = nfa_.delta;
                        bool is_last = trans_map[p_state].empty();
                        if (is_last) {
                            for (const Symbol s : replacing_map.at(p_state)) {
                                replacing_word.push_back(s);
                            }
                            delta_add(symbol, replacing_word, result_state, 0);
                        } else {
                            delta_add(symbol, replacing_word, result_state, prefix_state_to_result_state.at(p_state));
                        }
                    } else {
                        replacing_word.push_back(symbol);
                        delta_add(symbol, replacing_word, result_state, 0);
                    }
                }
            }
        }
    }

    Nfa nfa_sigma_star(EnumAlphabet* alphabet) {
        mata::nfa::Nfa nfa{};
        nfa.alphabet=alphabet;
        nfa.initial = {0};
        nfa.final = {0};
        for (const mata::Symbol& symb : alphabet->get_alphabet_symbols()) {
            nfa.delta.add(0, symb, 0);
        }
        return nfa;
    }

    Nfa sigma_automaton(EnumAlphabet* alphabet){
        mata::nfa::Nfa nfa{};
        nfa.initial = {0};
        nfa.final = {1};
        for (const mata::Symbol& symb : alphabet->get_alphabet_symbols()) {
            nfa.delta.add(0, symb, 1);
        }
        return nfa;
    }
    
} // namespace mocha::theories::strings