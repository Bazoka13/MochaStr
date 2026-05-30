// #include "mocha/theories/strings/mochata_wrapper.h"
// #include "utils/logging/profiling.h"

// #include <iostream>
// #include <stack>
// #include <ctime>
// #include <queue>

// using namespace mochata;
// using namespace mochata::algorithms;
// using namespace mocha::utils;
// namespace mocha::theories::strings {
//     bool is_full(Term term){
//         Kind kind = term_kind(term);
//         if(kind==Kind::RE_ALL)
//             return true;
//         if(kind==Kind::RE_STAR&&term_kind(term_children(term)[0])==Kind::RE_ALLCHAR)
//             return true;
//         return false;
//     }
//     bool is_positive_full(Term term){
//         Kind kind = term_kind(term);
//         if(kind==Kind::RE_PLUS&&term_kind(term_children(term)[0])==Kind::RE_ALLCHAR)
//             return true;
//         if(kind==Kind::RE_CONCAT){
//             std::vector<Term> children = term_children(term);
//             if(children.size()==2){
//                 Term first = children[0];
//                 Term second = children[1];
//                 if((term_kind(first)==Kind::RE_ALLCHAR&&is_full(second))||
//                    (term_kind(second)==Kind::RE_ALLCHAR&&is_full(first))){
//                     return true;
//                 }
//             }
//         }   
//         return false;
//     }
//     NFA large_concat(const NFA& body_nfa, unsigned count) {
//         NFA nfa_part = nfa_empty();
//         NFA nfa = nfa_empty();
//         const unsigned CONCAT = 100;

//         for(unsigned i = 0; i < CONCAT; i++) {
//             nfa_part =nfa_concatenation(nfa_part, body_nfa);
//             nfa_part= nfa_part.trim();
//         }
//         unsigned cnt = 0;
//         for(unsigned i = 0; i < count / CONCAT; i++) {
//             nfa = nfa_concatenation(nfa, nfa_part);
//             nfa = nfa.trim();
//             cnt += CONCAT;
//         }
//         for(; cnt <= count; cnt++) {
//             nfa = nfa_concatenation(nfa, body_nfa);
//             nfa = nfa.trim();
//         }

//         return nfa;
//     }

    
//     void mochata_wrapper::build_alphabet(Term term,AlphabetPtr alphabet){
        
//         if(term_is_variable(term)){
//             return;
//         }
//         Kind kind =term_kind(term);
//         if(term_is_string_literal(term)){
//             mstring str_val = term_string_value(term);
//             for(size_t i=0;i<str_val.size();++i){
//                 alphabet->add_symbol(str_val[i]);
//             }
//         }else if(kind==Kind::STR_TO_RE){
//             std::vector<Term> children = term_children(term);
//             if(!term_is_string_literal(children[0])){
//                 throw std::runtime_error("str.to_re only support string literal now.");
//             }
//             build_alphabet(children[0],alphabet);
//         }else if(kind==Kind::RE_RANGE){
//             std::vector<Term> children = term_children(term);
//             if(!term_is_string_literal(children[0])||!term_is_string_literal(children[1])){
//                 throw std::runtime_error("re.range only support string literal now.");
//             }
//             mstring from_str = term_string_value(children[0]);
//             mstring to_str = term_string_value(children[1]);
//             if(from_str.size()!=1||to_str.size()!=1){
//                 throw std::runtime_error("re.range only support single character now.");
//             }
//             if(from_str[0]>to_str[0]){
//                 throw std::runtime_error("re.range invalid range.");
//             }
//             for(uint32_t cp=from_str[0];cp<=to_str[0];++cp){
//                 alphabet->add_symbol(cp);
//             }
//         }else{
//             std::vector<Term> children = term_children(term);
//             for(auto child:children){
//                 build_alphabet(child,alphabet);
//             }
//         }
//     }
//     void mochata_wrapper::build_word_nfa(mstring word,NFA& nfa){
//         Symbol start_state = nfa.add_state();
//         nfa.set_initial(start_state,true);
//         Symbol current_state = start_state;
//         for(size_t i=0;i<word.size();++i){
//             Symbol next_state = nfa.add_state();
//             nfa.add_transition(current_state,word[i],next_state);
//             current_state = next_state;
//         }
//         nfa.set_final(current_state,true);
//     }
//     NFA mochata_wrapper::create_or_cache(Term term, AlphabetPtr alphabet){
//         if(nfa_cache_.find(term)!=nfa_cache_.end()){
//             hits++;
//             NFA res = nfa_cache_[term];
//             res.set_alphabet(alphabet);
//             return res;
//         }
//         return NFA(alphabet);
//     }
//     void mochata_wrapper::build_nfa(Term term,NFA& nfa,AlphabetPtr alphabet,bool determinize, bool make_complement){
//         MOCHA_PROFILE_THIS_FUNCTION();
//         if(nfa_cache_.find(term)!=nfa_cache_.end()){
//             hits++;
//             nfa = nfa_cache_[term];
//             return;
//         }
//         std::cout<<"Building NFA for term: "<<term_to_string(term)<<std::endl;
//         if(term_is_variable(term)){
//             throw std::runtime_error("cannot build nfa for variable.");
//         }
//         Kind kind =term_kind(term);
        
//         if(term_is_string_literal(term)){
//             mstring str_val = term_string_value(term);
//             build_word_nfa(str_val,nfa);
//             nfa_cache_[term]=nfa;
//             return;
//         }
//         if(!term_is_reglan(term)){
//             throw std::runtime_error("cannot build nfa for non-regular language.");
//         }
        
//         std::stack<std::pair<Term,bool>> postorder_stack;
//         postorder_stack.push({term,false});
//         std::stack<NFA> nfa_stack;
//         std::unordered_map<Term, unsigned> num_of_regex_arguments;
//         while(!postorder_stack.empty()){
            
//             auto [current_term,visited] = postorder_stack.top();
//             postorder_stack.pop();
//             if(nfa_cache_.find(current_term)!=nfa_cache_.end()){
//                 NFA cached_nfa = nfa_cache_[current_term];
//                 cached_nfa.set_alphabet(alphabet);
//                 nfa_stack.push(std::move(cached_nfa));
//                 continue;
//             }
//             if(!visited){
//                 postorder_stack.push({current_term,true});
//                 std::vector<Term> args = term_children(current_term),children;
//                 for(const auto& arg:args){
//                     if(term_is_reglan(arg)){
//                         children.push_back(arg);
//                     }
//                 }
//                 num_of_regex_arguments[current_term] = children.size();
//                 for (auto child : children) {
//                     postorder_stack.push({child, false});
//                 }
//             }else{
//                 std::vector<NFA> arg_nfas;
//                 unsigned num_of_regex_arguments_of_cur_expr = num_of_regex_arguments.at(current_term);
//                 for (unsigned arg_idx = 0; arg_idx < num_of_regex_arguments_of_cur_expr; ++arg_idx) {
//                     arg_nfas.push_back(std::move(nfa_stack.top()));
//                     nfa_stack.pop();
//                 }
//                 Kind current_kind = term_kind(current_term);
//                 NFA result=create_or_cache(current_term,alphabet);
//                 if (current_kind==Kind::STR_TO_RE) {
//                     mstring arg_string= term_string_value(term_children(current_term)[0]);
//                     build_word_nfa(arg_string,result);
//                 } else if (current_kind==Kind::RE_CONCAT) {
//                     result = std::move(arg_nfas.at(0));
//                     for (unsigned int i = 1; i < num_of_regex_arguments_of_cur_expr; ++i) {
//                         result = nfa_concatenation(result, arg_nfas.at(i));
//                         //todo: clear arg_nfas[i]'s alphabet
//                     }
//                     result = result.trim();            
//                 } else if (current_kind==Kind::RE_COMP) { 
//                     result = std::move(arg_nfas.at(0));
//                     if (current_term == term) {
//                         make_complement = !make_complement;
//                     } else {
//                         result = nfa_complement(result);
//                     }
//                 } else if (is_positive_full(current_term)) { 
//                     auto st = result.add_state(),ed = result.add_state();
//                     result.set_initial(st, true);
//                     result.set_final(ed, true);
//                     for (const auto& symbol : alphabet->get_symbols()) {
//                         result.add_transition(st, symbol, ed);
//                         result.add_transition(ed, symbol, ed);
//                     }
//                 } else if (current_kind==Kind::RE_NONE) { 
//                     // NFA is already empty.
//                 }else if (current_kind==Kind::RE_ALLCHAR) { 
//                     auto st = result.add_state(),ed = result.add_state();
//                     result.set_initial(st, true);
//                     result.set_final(ed, true);
//                     for (const auto& symbol : alphabet->get_symbols()) {
//                         result.add_transition(st, symbol, ed);
//                     }
//                 } else if (is_full(current_term)) {
//                     auto st = result.add_state();
//                     result.set_initial(st, true);
//                     result.set_final(st, true);
//                     for (const auto& symbol : alphabet->get_symbols()) {
//                         result.add_transition(st, symbol, st);
//                     }
//                 } else if (current_kind==Kind::RE_INTER) { 
//                     result = std::move(arg_nfas.at(0));
//                     if (result.state_count() >= RED_BOUND) {
//                         // todo: result = mata::nfa::reduce(result);
//                     }
//                     for (unsigned int i = 1; i < num_of_regex_arguments_of_cur_expr; ++i) {
//                         NFA next_arg = std::move(arg_nfas.at(i));
//                         if (next_arg.state_count() >= RED_BOUND) {
//                             // next_arg = mata::nfa::reduce(next_arg);
//                         }
//                         result = nfa_intersection(result, next_arg);
//                     }
//                 } else if (current_kind==Kind::RE_LOOP) {
//                     unsigned low, high;
//                     auto children = term_children(current_term);
//                     if (children.size() == 3) {
//                         low = static_cast<unsigned>(term_int_value(children[0]));
//                         high = static_cast<unsigned>(term_int_value(children[1]));
//                     }else throw std::runtime_error("loop should contain at least lower bound");
                    
//                     NFA body_nfa = std::move(arg_nfas.at(0));

//                     if (is_empty(body_nfa)) {
//                         if (low == 0) {
//                             result = nfa_epsilon(alphabet);
//                         } else {
//                             result = std::move(body_nfa);
//                         }
//                     } else if(is_universal(body_nfa)) {
//                         //todo: universal should be checked on the specific alphabet
//                         result = std::move(body_nfa);
//                     } else {
//                         body_nfa.unify_final_inplace();
//                         body_nfa.unify_initial_inplace();

//                         // body_nfa = reduce(body_nfa);
//                         result = nfa_epsilon(alphabet);
                    
//                         if(low >= LOOP_BOUND) {
//                             result = large_concat(body_nfa, low);
//                         } else {
//                             for (unsigned i = 0; i < low; ++i) {
//                                 result = nfa_concatenation(result, body_nfa);
//                                 result = result.trim();
//                             }
//                         }
//                         auto new_state = body_nfa.add_state();
//                         body_nfa.set_initial(new_state, true);
//                         body_nfa.set_final(new_state, true);
//                         body_nfa.unify_initial_inplace();
//                         // body_nfa = mata::nfa::reduce(body_nfa);
//                         for (unsigned i = 0; i < high - low; ++i) {
//                             result = nfa_concatenation(result, body_nfa);
//                             result = result.trim();
//                         } 
//                     }

//                 }else if (current_kind==Kind::RE_OPT) {
//                     result = std::move(arg_nfas.at(0));
//                     result.unify_initial_inplace();
//                     for (const auto& initial : result.initial_states()) {
//                         result.set_initial(initial, true);
//                     }
//                 } else if (current_kind==Kind::RE_RANGE) { 
//                     auto children = term_children(current_term);
//                     const auto range_begin=children[0];
//                     const auto range_end=children[1];
//                     const auto range_begin_value=term_string_value(range_begin)[0];
//                     const auto range_end_value=term_string_value(range_end)[0];
//                     auto st = result.add_state(),ed = result.add_state();
//                     result.set_initial(st, true);
//                     result.set_final(ed, true);
//                     auto current_value=  range_begin_value;
//                     while (current_value <= range_end_value) {
//                         result.add_transition(st, current_value, ed);
//                         ++current_value;
//                     }
//                 } else if (current_kind==Kind::STR_REV) { 
//                     throw std::runtime_error("reverse is unsupported");
//                 } else if (current_kind==Kind::RE_UNION) {
//                     result = std::move(arg_nfas.at(0));
//                     for(unsigned int i=1;i<num_of_regex_arguments_of_cur_expr;++i){
//                         result = nfa_union(result, arg_nfas.at(i));
//                     }           
//                 } else if (current_kind==Kind::RE_STAR) { 
//                     result = std::move(arg_nfas.at(0));
//                     for (const auto& final : result.final_states()) {
//                         for (const auto& initial : result.initial_states()) {
//                             result.add_epsilon_transition(final, initial);
//                         }
//                     }
//                     result =result.remove_epsilon_transitions();
//                     // Make new initial final in order to accept empty string as is required by kleene-star.
//                     auto new_state = result.add_state();
//                     result.set_initial(new_state, true);
//                     result.set_final(new_state, true);

//                 } else if (current_kind==Kind::RE_PLUS) {
//                     result = std::move(arg_nfas.at(0));
//                     for (const auto& final : result.final_states()) {
//                         for (const auto& initial : result.initial_states()) {
//                             result.add_epsilon_transition(final, initial);
//                         }
//                     }
//                     result =result.remove_epsilon_transitions();
//                 }else {
//                     throw std::runtime_error("unsupported operation in regex");
//                 }
//                 if(result.state_count() < RED_BOUND) {
//                     // result = mata::nfa::reduce(result);
//                 }
//                 nfa_cache_[current_term]=result;
//                 nfa_stack.push(std::move(result));
//             }
//         }
//         NFA final_result = std::move(nfa_stack.top());

//         if(determinize && !make_complement) { 
//             final_result = minimize(final_result);
//         }
//         // Whether to create complement of the final automaton.
//         if (make_complement) {
//             final_result = nfa_complement(final_result);
//         }
//         nfa = std::move(final_result);
//         nfa_cache_[term]=nfa;
//     }

//     bool prefix_automaton::add(const mstring& pattern, const mstring& target){
//         if(pattern.empty())return true;
//         auto delimiter = pattern[0];
//         if (replace_chars[delimiter] || find_non_delimiters[delimiter]) {
//             return false;
//         }
//         for(size_t i=1;i<pattern.size();++i){
//             if (replace_chars[pattern[i]] || find_delimiters[pattern[i]] || pattern[i] == delimiter) {
//                 return false;
//             }
//         }
//         StateSet current_states = one_symbol_replace_to_prefix_state[delimiter];
//         for(size_t i=1;i<pattern.size();++i){
//             if (current_states.empty()) { break; }
//             const Symbol& find_char = pattern[i];
//             StateSet next_states;
//             for (const StateId& current_state : current_states) {
//                 StateSet successors_ = nfa_.get_successors(current_state, find_char);
//                 if(successors_.size()==1){
//                     if(!nfa_.is_final(*successors_.begin())){
//                         next_states.insert(*successors_.begin());
//                     }
//                 }
//             }
//             current_states = next_states;
//         }
//         if (!current_states.empty()) {
//             return false;
//         }
//         if(nfa_.initial_states().size()>1)throw std::runtime_error("prefix automaton initial state size >1");
//         StateId initial_state = nfa_.initial_states().as_vector()[0];
//         if(nfa_.get_successors(initial_state, delimiter).empty()){
//             StateId next_state = nfa_.add_state();
//             nfa_.add_transition(initial_state, delimiter, next_state);
//             replacing_map[next_state] = Word{delimiter};
//             one_symbol_replace_to_prefix_state[delimiter].insert(next_state);
//         }

//         current_states = one_symbol_replace_to_prefix_state[delimiter];
//         for(size_t i=1;i<pattern.size();++i){
//             if (current_states.empty()) { break; }
//             const Symbol& find_char = pattern[i];
//             StateSet next_states;
//             for (StateId current_state : current_states) {
//                 StateSet successors_ = nfa_.get_successors(current_state, find_char);
//                 if(successors_.size()==1){
//                     if(!nfa_.is_final(*successors_.begin())){
//                         next_states.insert(*successors_.begin());
//                     }
//                 } else {
//                     StateId next_state = nfa_.add_state();
//                     nfa_.add_transition(current_state, find_char, next_state);
//                     Word replacing_word = replacing_map.at(current_state);
//                     replacing_word.push_back(find_char);
//                     replacing_map[next_state] = replacing_word;
//                     next_states.insert(next_state);
//                 }
//             }
//             current_states = next_states;
//         }
//         if (!current_states.empty()) { 
//             find_delimiters.set(delimiter);
//            for(size_t i=1;i<pattern.size();++i){
//                 auto non_delimiter = pattern[i];
//                 find_non_delimiters.set(non_delimiter);
//             }
//             if (target.size() != 1) {
//                 for (unsigned target_char : target.data()) {
//                     replace_chars.set(target_char);
//                 }
//             } else {
//                 find_delimiters.set(target[0]);
//             }

//             for (StateId current_state : current_states) {
//                 nfa_.set_final(current_state,true);
//                 replacing_map[current_state] = target.data();
//                 if (target.size() == 1) {
//                     one_symbol_replace_to_prefix_state[target[0]].insert(current_state);
//                 }
//             }
//         }
//         return true;
//     }

//     void prefix_automaton::build_nft(NFT& nft, AlphabetPtr alphabet){
//         nft.set_input_alphabet(alphabet);
//         nft.set_output_alphabet(alphabet);
//         auto add_transition = [&nft,this](Symbol input, const Word& output, StateId source,StateId target) {
            
//             if(output.empty())
//                 nft.add_transition(source, input, EPSILON, target);
//             else if(output.size()==1)
//                 nft.add_transition(source, input, output[0], target);
//             else{
//                 StateId next_state = nft.add_state();
//                 nft.add_transition(source, input, output[0],next_state);
                
//                 for (size_t i = 1; i < output.size()-1; ++i) {
//                     StateId temp_state = nft.add_state();
//                     nft.add_transition(next_state, EPSILON, output[i], temp_state);
//                     next_state = temp_state;
//                 }
//                 nft.add_transition(next_state, EPSILON, output.back(), target);
//             }
//         };
        
        
//         std::queue<std::pair<StateId,StateId> > worklist;
//         worklist.push({0, 0});
//         std::map<StateId,StateId> prefix_state_to_result_state{};
//         while (!worklist.empty()) {
//             const auto [prefix_state, result_state] = worklist.front();
//             worklist.pop();
//             for (Symbol symbol : alphabet->get_symbols()) {
//                 auto next_prefix_state = nfa_.get_successors(prefix_state, symbol);
//                 if (!next_prefix_state.empty()) {
//                     if(next_prefix_state.size()>1){
//                         throw std::runtime_error("prefix automaton is nondeterministic");
//                     }
//                     auto n_state = *next_prefix_state.begin();
//                     auto trans_map = nfa_.transitions().get_map();
//                     bool is_last = trans_map.find(n_state)==trans_map.end()?true:trans_map.at(n_state).empty();
//                     if (is_last) {
//                         add_transition(symbol, replacing_map.at(n_state), result_state, 0);
//                     } else {
//                         StateId next_result_state = nft.add_state();
//                         nft.add_transition(result_state, symbol, EPSILON, next_result_state);
//                         worklist.push({n_state, next_result_state});
//                         prefix_state_to_result_state[n_state] = next_result_state;
//                         add_transition(symbol, replacing_map.at(n_state), result_state, 1);
//                     }
//                 } else {
//                     Word replacing_word = replacing_map[prefix_state];
//                     auto prefix_state_for_delimiter = nfa_.get_successors(0, symbol);
//                     if (!prefix_state_for_delimiter.empty()) {
//                         if(prefix_state_for_delimiter.size()>1){
//                             throw std::runtime_error("prefix automato is nondeterministic");
//                         }
//                         auto p_state = *prefix_state_for_delimiter.begin();
//                         auto trans_map = nfa_.transitions().get_map();
//                         bool is_last = trans_map.find(p_state)==trans_map.end()?true:trans_map.at(p_state).empty();
//                         if (is_last) {
//                             for (const Symbol s : replacing_map.at(p_state)) {
//                                 replacing_word.push_back(s);
//                             }
//                             add_transition(symbol, replacing_word, result_state, 0);
//                         } else {
//                             add_transition(symbol, replacing_word, result_state, prefix_state_to_result_state.at(p_state));
//                         }
//                     } else {
//                         replacing_word.push_back(symbol);
//                         add_transition(symbol, replacing_word, result_state, 0);
//                     }
//                 }
//             }
//         }
//     }
// } // namespace mocha::theories::strings