#include "mocha/theories/strings/string_utils.h"

#include <vector>
#include <unordered_map>
#include <set>
#include "mocha/utils/mstring.h"

#include "core/term/term_impl.h"


using TermManager = mocha::core::term::TermManager;
using namespace mata::nfa;
using namespace mata::nft;
using namespace mata::applications::strings;
using namespace mata;

namespace mocha::theories::strings {

std::vector<Term> stringUtils::divide_str_term(const Term& term) const {
    std::vector<Term> result;
    TermManager* term_manager_ = static_cast<TermManager*>(const_cast<void*>(term.context()));
    // std::cout<<term_to_string(term)<<"\n";
    if (term_kind(term) != Kind::STR_CONCAT) {
        if(term_is_string_literal(term)){
            // divide the string literal into multiple single-character string literals
            const utils::mstring& str_val = term_string_value(term);
            for (std::size_t i = 0; i < str_val.size(); ++i) {
                utils::mstring char_str = str_val.substr(i, 1);
                std::string encoded = "\"" + char_str.encode() + "\"";
                Term char_term = term_manager_->make_literal(encoded, core::types::kStringSortId, false, char_str);
                result.push_back(char_term);
            }
            return result;
        }
        result.push_back(term);
        return result;
    }
    std::vector<Term> children = term_children(term);
    for (const auto& child : children) {
        std::vector<Term> sub_parts = divide_str_term(child);
        result.insert(result.end(), sub_parts.begin(), sub_parts.end());
    }
    return result;
}

std::unordered_map<Term,int> stringUtils::get_symbol_count(const Term& term) const{
    std::unordered_map<Term,int> symbol_count;
    auto terms_concat = divide_str_term(term);
    std::unordered_map<Term,int> coeff;
    for(const Term& term:terms_concat){
        if(term_is_literal(term))
            symbol_count[term] += 1;
    }
    return symbol_count;
}

bool stringUtils::evaluate_symbol_count(const Term& lhs,const Term& rhs)const {
    // true: has symbol with different counts false: all same counts or unknown
    auto lhs_concat = divide_str_term(lhs);
    auto rhs_concat = divide_str_term(rhs);
    std::unordered_map<TermId,int> coeff;
    std::set<TermId> symbols;
    for(const Term& term:lhs_concat){
        if(term_is_literal(term))
            symbols.insert(term.id());
        else if(!term_is_variable(term))return false;
        coeff[term.id()]+=1;
    }
    for(const Term& term:rhs_concat){
        if(term_is_literal(term)){
            if(symbols.find(term.id())==symbols.end())return true;
        }else{
            if(!term_is_variable(term))return false;
            if(coeff.find(term.id())==coeff.end())return false;
        }
        coeff[term.id()]-=1;
    }
    for(auto i:coeff){
        if(symbols.find(i.first)==symbols.end()){
            if(i.second!=0)return false;
        }
    }
    for(auto id:symbols){
        if(coeff[id]!=0)return true;
    }
    return false;
}

int stringUtils::estimate_length_order(const Term& lhs,const Term& rhs)const {
// todo: optimized by entailment
// -1: |lhs|<|rhs| 0:|lhs|=|rhs| 1:|lhs|>|rhs| 2: unknown
    auto lhs_concat = divide_str_term(lhs);
    auto rhs_concat = divide_str_term(rhs);
    if(lhs_concat.empty()){
        if(!rhs_concat.empty()){
            int x =estimate_length_order(rhs,lhs);
            return x==2?2:-x;
        }else{
            return 0;
        }
    }
    std::unordered_map<TermId,int> coeff;
    int constant_length=0;
    for(const Term& term:lhs_concat){
        if(term_is_literal(term))constant_length+=1;
        else coeff[term.id()]+=1;
    }
    bool right_greater = false;
    for(const Term& term:rhs_concat){
        if(term_is_literal(term))constant_length-=1;
        else{
            if(coeff.find(term.id())==coeff.end())return 2;
            coeff[term.id()]-=1;
            if(coeff[term.id()]<0)right_greater=true;
        }
    }
    if(constant_length<0){
        bool fl = false;
        for(auto i:coeff){
            if(i.second>0){
                fl = true;
                break;
            }
        }
        if(!fl)return -1;
    }else if(constant_length==0){
        bool fl = false;
        for(auto i:coeff){
            if(i.second!=0){
                fl = true;
                break;
            }
        }
        if(!fl)return 0;
    }else{
        bool fl = false;
        for(auto i:coeff){
            if(i.second<0){
                fl = true;
                break;
            }
        }
        if(!fl)return 1;
    }

    return 2;
}

std::vector<Term> stringUtils::extract_subvector(size_t length, const Term* it) const {
    std::vector<Term> result;
    for(size_t i=0;i<length;++i){
        result.push_back(it[i]);
    }
    return result;
}

std::vector<TermId> stringUtils::extract_subvector_id(size_t length, const Term* it) const {
    std::vector<TermId> result;
    for(size_t i=0;i<length;++i){
        result.push_back(it[i].id());
    }
    return result;
}

std::vector<Term> stringUtils::find_minimal_loop(const std::vector<Term>& terms) const{
    //use kmp to find the minimal loop
    size_t n = terms.size();
    std::vector<size_t> lps(n,0);
    size_t len = 0;
    size_t i = 1;
    while (i < n) {
        if (terms[i] == terms[len]) {
            len++;
            lps[i] = len;
            i++;
        } else {
            if (len != 0) {
                len = lps[len - 1];
            } else {
                lps[i] = 0;
                i++;
            }
        }
    }
    size_t loop_length = n - lps[n - 1];
    if (loop_length != n && n % loop_length == 0) {
        return extract_subvector(loop_length, terms.data());
    } 
    return terms;
}

int stringUtils::is_sub_vector(const std::vector<Term>& pattern,const std::vector<Term>& source) const {
    // use kmp to check if pattern is subvector of source
    // suppose pos is the first position of pattern in source
    // return pos if the remaining part of source contains string literal with length > 0
    // return -pos if the remaining part of source does not contain string literal
    // return 0 if not found
    size_t m = pattern.size();
    size_t n = source.size();
    if (m == 0 || n == 0 || m > n) {
        return 0;
    }
    std::vector<size_t> lps(m, 0);
    size_t len = 0;
    size_t i = 1;
    while (i < m) {
        if (pattern[i] == pattern[len]) {
            len++;
            lps[i] = len;
            i++;
        } else {
            if (len != 0) {
                len = lps[len - 1];
            } else {
                lps[i] = 0;
                i++;
            }
        }
    }
    i = 0; // index for source
    size_t j = 0; // index for pattern
    while (i < n) {
        if (pattern[j] == source[i]) {
            i++;
            j++;
        }
        if (j == m) {
            // check remaining part
            bool has_literal = false;
            for (size_t k = i; k < n; ++k) {
                if (term_is_literal(source[k])) {
                    has_literal = true;
                    break;
                }
            }
            for (size_t k = 0; k < i - m; ++k) {
                if (term_is_literal(source[k])) {
                    has_literal = true;
                    break;
                }
            }
            return has_literal ? static_cast<int>(i - m) : -static_cast<int>(i - m);
        } else if (i < n && pattern[j] != source[i]) {
            if (j != 0) {
                j = lps[j - 1];
            } else {
                i++;
            }
        }
    }
    return 0;
}


regex_tuple stringUtils::analyze_regex(Term re_term){
    regex_tuple result{0,0,0};
    Kind kind =term_kind(re_term);
    if(kind==Kind::RE_NONE){
        return {-1,1,0};
    }else if(kind==Kind::RE_ALL){
        return {1,-1,0};
    }else if(kind==Kind::RE_ALLCHAR){
        return {-1,-1,1};
    }else if(kind==Kind::STR_TO_RE){
        return analyze_regex(term_children(re_term)[0]);
    }else if(kind==Kind::RE_CONCAT){
        auto children = term_children(re_term);
        for(const auto& child:children){
            regex_tuple child_tuple = analyze_regex(child);
            if(child_tuple.min_length==-1){
                result.min_length=-1;
            }else{
                result.min_length+=child_tuple.min_length;
            }
            if(result.is_empty==0||child_tuple.is_empty==0)result.is_empty=0;
            else{
                result.is_empty=(result.is_empty==1||child_tuple.is_empty==1);
            }
        }
        // std::cout<<term_to_string(re_term)<<": min_length="<<result.min_length<<" is_empty="<<result.is_empty<<"\n";
        if(result.min_length>0)result.is_universal=-1;
        else result.is_universal=0;
        return result;
    }else if(kind==Kind::RE_UNION){
        auto children = term_children(re_term);
        bool all_universal = true,all_empty = true;
        bool all_non_universal = true, all_non_empty = true;
        for(const auto& child:children){
            regex_tuple child_tuple = analyze_regex(child);
            if(result.min_length==-1){
                result.min_length=child_tuple.min_length;
            }else if(child_tuple.min_length!=-1){
                result.min_length=std::min(result.min_length,child_tuple.min_length);
            }
            if(child_tuple.is_universal!=1){
                all_universal=false;
            }
            if(child_tuple.is_universal!=-1){
                all_non_universal=false;
            }
            if(child_tuple.is_empty!=1){
                all_empty=false;
            }
            if(child_tuple.is_empty!=-1){
                all_non_empty=false;
            }
        }
        result.is_universal=all_universal?1:(all_non_universal?-1:0);
        result.is_empty=all_empty?1:(all_non_empty?-1:0);
    }else if(kind==Kind::RE_OPT){
        auto child = term_children(re_term)[0];
        regex_tuple child_tuple = analyze_regex(child);
        return { child_tuple.is_universal, -1, 0 };
    }else if(kind==Kind::RE_RANGE){
        auto children = term_children(re_term);
        Term from = children[0], to = children[1];
        if(term_is_string_literal(from)&&term_is_string_literal(to)){
            utils::mstring from_str = term_string_value(from);
            utils::mstring to_str = term_string_value(to);
            if(from_str.size()==1&&to_str.size()==1&&from_str[0]<=to_str[0]){
                result.min_length=1;
            }else return {-1,1,0};
        }
        return { -1, -1, result.min_length};
    }else if(kind==Kind::STR_CONCAT){
        auto children = term_children(re_term);
        for(const auto& child:children){
            regex_tuple child_tuple = analyze_regex(child);
            if(child_tuple.min_length==-1){
                result.min_length=-1;
            }else{
                result.min_length+=child_tuple.min_length;
            }
        }
        return { -1, -1, result.min_length};
    }else if(term_is_string_literal(re_term)){
        utils::mstring str_val = term_string_value(re_term);
        return { -1, -1, static_cast<int>(str_val.size()) };
    }else if(kind==Kind::RE_LOOP){
        auto children = term_children(re_term);
        Term base_re = children[2];
        int lower_bound = 0;
        if(children.size()>=2){
            lower_bound = term_int_value(children[0]);
        }
        regex_tuple base_tuple = analyze_regex(base_re);
        result.min_length=base_tuple.min_length*lower_bound;
        if(term_int_value(children[1])<lower_bound)
            result.is_empty=1;
        else result.is_empty=0;
        result.is_universal=base_tuple.is_universal;
    }else if(kind==Kind::RE_INTER){
        auto children = term_children(re_term);
        bool all_universal = true,contains_empty = false;
        bool all_non_universal = true;
        for(const auto& child:children){
            regex_tuple child_tuple = analyze_regex(child);
            if(result.min_length==-1){
                result.min_length=child_tuple.min_length;
            }else if(child_tuple.min_length!=-1){
                result.min_length=std::max(result.min_length,child_tuple.min_length);
            }
            if(child_tuple.is_universal!=1){
                all_universal=false;
            }
            if(child_tuple.is_universal!=-1){
                all_non_universal=false;
            }
            if(child_tuple.is_empty==1){
                contains_empty=true;
            }
        }
        result.is_universal=all_universal?1:(all_non_universal?-1:0);
        result.is_empty=contains_empty?1:0;
    }else if(kind==Kind::RE_COMP){
        auto child = term_children(re_term)[0];
        result = analyze_regex(child);
        result.min_length = 0;
        if(result.is_empty == 1) {
            result.is_empty = -1;
            result.is_universal = 1;
        } else if(result.is_universal == 1) {
            result.is_universal = -1;
            result.is_empty = 1;
        } else {
            result.is_universal = 0;
            result.is_empty = 0;
        }
    }else if(kind==Kind::RE_STAR){
        auto child = term_children(re_term)[0];
        auto res = analyze_regex(child);
        result.min_length=0;
        result.is_universal=res.is_universal==1?1:0;
        result.is_empty=-1;
        return result;
    }else if(kind==Kind::RE_PLUS){
        auto child = term_children(re_term)[0];
        auto res = analyze_regex(child);
        res.is_universal=-1;
        return res;
    }
    return result;
}

// bool contains_epsilon(const Term& term, const std::unordered_map<Term, NFA*>& term_to_nfa){
//     auto nfa = term_to_nfa.at(term);
//     return accepts(*nfa,{});
// }

// NFA get_automaton_concat(const std::vector<Term>& concat, const std::unordered_map<Term, NFA*>& term_to_nfa, AlphabetPtr alphabet_) {
//     NFA ret = nfa_epsilon(alphabet_);
//     for(const Term& t : concat) {
//         ret = nfa_concatenation(ret, *(term_to_nfa.at(t)));
//     }
//     return ret;
// }

bool contains_epsilon(const Term& term, const std::unordered_map<Term, std::shared_ptr<Nfa> >& term_to_nfa){
    auto nfa = term_to_nfa.at(term);
    return nfa->is_in_lang(Word{});
}

Nfa get_automaton_concat(const std::vector<Term>& concat, const std::unordered_map<Term, std::shared_ptr<Nfa> >& term_to_nfa, EnumAlphabet* alphabet_) {
    Nfa ret = create_empty_string_nfa(); ret.alphabet=alphabet_;
    for(const Term& t : concat) {
        if(term_to_nfa.find(t)==term_to_nfa.end()){
            std::cout<<term_to_string(t)<<"\n";
        }
        ret = concatenate(ret, *(term_to_nfa.at(t)));
    }
    return ret.trim();
}

bool accpet_literal(const Nfa& nfa, utils::mstring& found_literal){
    if (nfa.initial.size() != 1 || nfa.final.size() != 1 || nfa.num_of_states() != nfa.delta.num_of_transitions() + 1) {
        return false;
    }
    Word word = {};
    auto next_state = *nfa.initial.begin();
    // while (!aut.final.contains(next_state)) {
    //     const auto& state_post = aut.transitions().get_symbols_from(next_state);
    //     if (state_post.size() != 1) { return false; }
    //     const auto& symbol_post = *state_post.begin();
    //     if (aut.get_successors(next_state,symbol_post).size()!= 1) { return false; }
    //     Symbol symbol = symbol_post;
    //     if (symbol==utils::max_char() + 1) { return false; } 
    //     word.push_back(symbol);
    //     next_state = *aut.get_successors(next_state,symbol).begin();
    // }
    while (!nfa.final.contains(next_state)) {
        const StatePost& state_post = nfa.delta[next_state];
        if (state_post.size() != 1) { return false; }
        const SymbolPost& symbol_post = *state_post.begin();
        if (symbol_post.num_of_targets() != 1) { return false; }
        Symbol symbol = symbol_post.symbol;
        if (symbol==utils::max_char() + 1) { return false; } 
        word.push_back(symbol);
        next_state = *symbol_post.targets.begin();
    }
    found_literal = utils::mstring(word);
    return true;
}

Nfa nfa_sigma_eps(EnumAlphabet* alphabet) {
    Nfa nfa{};
    nfa.initial = {0};
    nfa.final = {0,1};
    for (const mata::Symbol& symb : alphabet->get_alphabet_symbols()) {
        nfa.delta.add(0, symb, 1);
    }
    return nfa;
}

std::vector<Meta> create_inclusions(const std::vector<std::vector<Term>>& left_sides, const std::vector<std::vector<Term>>& right_sides){
    std::vector<Meta> result;
    assert(left_sides.size()==right_sides.size());
    for(size_t i=0;i<left_sides.size();++i){
        result.emplace_back(Meta(meta_type::equality,{left_sides[i],right_sides[i]},-1));
    }
    return result;
}

bool is_concatenation_of_literals(const std::vector<Term>& concatenation, utils::mstring& literal) {
    literal.clear();
    for (const Term& term : concatenation) {
        if (term_is_string_literal(term)) {
            literal = literal.concat(term_string_value(term));
        } else {
            return false;
        }
    }
    return true;
}


bool is_sat(const std::unordered_map<Term, std::shared_ptr<Nfa> >& term_to_nfa){
    for (const auto& pr : term_to_nfa) {
        if(pr.second->final.size() == 0) {
            return false;
        }
        if(pr.second->is_lang_empty())
            return false;
    }
    return true;
}

bool is_flat(const std::unordered_map<Term, std::shared_ptr<Nfa> >& term_to_nfa, const Term& t) {
        bool flat = true;

        const mata::nfa::Nfa& aut = *term_to_nfa.at(t);

        mata::nfa::Nfa::TarjanDiscoverCallback callback {};
        callback.scc_discover = [&flat,&aut](const std::vector<mata::nfa::State>& scc, const std::vector<mata::nfa::State>& tarjan_stack) -> bool {
            (void) tarjan_stack;

            for (const mata::nfa::State& st : scc) {
                bool one_input_visited = false;

                for (const mata::nfa::SymbolPost& sp : aut.delta[st]) {
                    for (const mata::nfa::State& tgt : scc) {
                        if (sp.targets.find(tgt) != sp.targets.end()) {

                            bool is_dummy = (sp.symbol==utils::max_char() + 1);
                            if (is_dummy) {  // Dummy symbol is actually an entire set of transitions, so it is the same as seeing transitions with 2 different symbols
                                flat = false;
                                return true;
                            }

                            if (one_input_visited) {
                                flat = false;
                                return true;
                            }

                            one_input_visited = true;
                        }
                    }
                }
            }
            return false;
        };

        aut.tarjan_scc_discover(callback);
        return flat;
    }

bool divide_length_term(Term root, std::vector<Term>& concats){
    if(term_kind(root)==Kind::STR_LENGTH){
        concats.push_back(term_children(root)[0]);
        return true;
    }
    else if(term_kind(root)==Kind::ADD){
        auto children = term_children(root);
        for(auto child:children){
            std::vector<Term> new_concats;
            if(!divide_length_term(child,new_concats))return false;
            else{
                for(Term t:new_concats){
                    concats.push_back(t);
                }
            }
        }
        return true;
    }else{
        if(term_kind(root)==Kind::MUL){
            auto children = term_children(root);
            std::vector<Term> new_concats;
            if(children.size()==2){
                if(term_is_int_literal(children[0])&&divide_length_term(children[1],new_concats)){
                    if(term_int_value(children[0])<0)return false;
                    for(int i=1;i<=term_int_value(children[0]);++i){
                        for(Term t:new_concats){
                            concats.push_back(t);
                        }
                    }
                    return true;
                }else if(term_is_int_literal(children[1])&&divide_length_term(children[0],new_concats)){
                    if(term_int_value(children[1])<0)return false;
                    for(int i=1;i<=term_int_value(children[1]);++i){
                        for(Term t:new_concats){
                            concats.push_back(t);
                        }
                    }
                    return true;
                }
            }
        }
    }
    return false;
}

bool extract_str_len_eq(Term root, std::vector<Term>& concats,int& num){
    if(term_kind(root)==Kind::EQ){
        auto children = term_children(root);
        if(term_is_int_literal(children[1])) std::swap(children[0],children[1]);
        if(!term_is_int_literal(children[0]))return false;
        num = term_int_value(children[0]);
        return divide_length_term(children[1],concats);
    }
    return false;
}

bool extract_str_len_compare(Term root, std::vector<Term>& concats,int& num,bool& is_larger){
    if(term_kind(root)==Kind::LEQ||term_kind(root)==Kind::LT){
        bool int_less=true;
        auto children = term_children(root);
        assert(children.size()==2);
        if(term_is_int_literal(children[1])) num = term_int_value(children[1]),int_less=false;
        else if(term_is_int_literal(children[0])) num = term_int_value(children[0]),int_less=true;
        else return false;
        if(!int_less&&term_kind(root)==Kind::LT)num-=1,is_larger = true; 
        else if(int_less&&term_kind(root)==Kind::LT)num+=1,is_larger = false; 
        is_larger = !int_less;
        Term var = int_less?children[1]:children[0];
        return divide_length_term(var,concats);
    }else if(term_kind(root)==Kind::GT||term_kind(root)==Kind::GEQ){
        bool int_less=true;
        auto children = term_children(root);
        assert(children.size()==2);
        if(term_is_int_literal(children[1])) num = term_int_value(children[1]),int_less=true;
        else if(term_is_int_literal(children[0])) num = term_int_value(children[0]),int_less=false;
        else return false;
        if(!int_less&&term_kind(root)==Kind::GT)num-=1,is_larger = true;
        else if(int_less&&term_kind(root)==Kind::GT)num+=1,is_larger = false;
        is_larger = !int_less;
        Term var = int_less?children[0]:children[1];
        return divide_length_term(var,concats);
    }
    return false;
}


bool is_str_len_plus_integer(const Term& term, Term& str_term, int& num){
    num = 0;
    if(term_kind(term) == Kind::STR_LENGTH){
        str_term =term_children(term)[0];
        return true;
    }
    if(term_kind(term) == Kind::ADD) {
        auto children = term_children(term);
        int fl = 0;
        for(auto child:children){
            if(term_kind(child) == Kind::STR_LENGTH){
                if(fl)return false;
                str_term = term_children(child)[0];
                fl=1;
            } else if (term_is_int_literal(child)) {
                num += term_int_value(child);
            } else {
                return false;
            }
        }
        if(!fl)return false;
        return true;
    }
    return false;
}


int contains_trans_identity(const mata::nft::Nft& transducer, unsigned length) {
    // State represents a node in the BFS: automaton state + tape histories
    struct State {
        mata::nft::State state; // current automaton state
        std::vector<std::vector<mata::Symbol>> tapes; // history of symbols for each tape

        /**
         * Constructor for State.
         * @param s The current automaton state.
         * @param num_tapes The number of tapes (levels) in the transducer.
         * Initializes each tape's history as an empty vector.
         */
        State(mata::nft::State s, unsigned num_tapes) : state(s), tapes(num_tapes) {}

        /**
         * Equality operator for State.
         * @param other The state to compare with.
         * @return True if both the automaton state and all tape histories are equal.
         */
        bool operator==(const State& other) const {
            if (state != other.state) {
                return false;
            }
            return tapes == other.tapes;
        }

        /**
         * Ordering operator for State (for use in std::set).
         * @param other The state to compare with.
         * @return True if this state is ordered before the other.
         */
        bool operator<(const State& other) const {
            if (state < other.state) {
                return true;
            }
            if (state > other.state) {
                return false;
            }
            return tapes < other.tapes;
        }

        /**
         * Checks if any tape differs from the first tape at any position (i.e., not a prefix of identity).
         * In other words the tapes cannot cannot be extended to something having same symbols on all tapes 
         * (e.g., [a, ab] is ok, but [ab, ac] is not).
         * TODO: so-far the function is not able to detect e.g., [ abc, abce, abcd ]
         * @return True if any tape is not a prefix of the first tape; false otherwise.
         */
        bool is_not_prefix() const {
            size_t sz = tapes[0].size();
            for(size_t i = 0; i < sz; i++) {
                for(size_t j = 1; j < tapes.size(); j++) {
                    if(tapes[j].size() <= i) {
                        continue;
                    } 
                    if (tapes[j][i] != tapes[0][i]) {
                        return true;
                    }
                }
            }
            return false;
        }

        /**
         * Checks if all tapes are of equal length and have identical symbols at each position (i.e., identity relation).
         * @return True if all tapes are identical; false otherwise.
         */
        bool is_identity() const {
            size_t sz = tapes[0].size();
            for(size_t i = 0; i < sz; i++) {
                for(size_t j = 1; j < tapes.size(); j++) {
                    if(tapes[j].size() != sz) {
                        return false;
                    }
                    if (tapes[j][i] != tapes[0][i]) {
                        return false;
                    }
                }
            }
            return true;
        }

        /**
         * Returns a new State after reading/writing a symbol on the given tape.
         * @param sym The symbol to write (if not EPSILON).
         * @param tape The tape index to write the symbol to.
         * @return A new State with the updated tape history.
         */
        State step_state(mata::Symbol sym, unsigned tape) {
            State copy(*this);
            if(sym != mata::nft::EPSILON) {
                copy.tapes[tape].push_back(sym);
            }
            return copy;
        }

        /**
         * Returns the maximum length of any tape in this state.
         * @return The maximum tape length.
         */
        size_t max_length() {
            size_t length = 0;
            for(size_t i = 0; i < tapes.size(); i++) {
                if(tapes[i].size() > length) {
                    length = tapes[i].size();
                }
            }
            return length;
        }
    };

    // BFS over state space: (automaton state, tape histories)
    std::set<State> visited_states;
    std::deque<State> queue;
    for(mata::nft::State initial_state : transducer.initial) {
        queue.emplace_back(initial_state, transducer.levels.num_of_levels);
    }
    while(!queue.empty()) {
        State current_state = queue.front();
        queue.pop_front();
        if(visited_states.contains(current_state)) {
            continue;
        }
        visited_states.insert(current_state);
        // Prune if not a prefix of identity
        if(current_state.is_not_prefix()) {
            continue;
        }
        // Accept if in final state and all tapes are identical of required length
        if(transducer.final.contains(current_state.state) && current_state.is_identity()) {
            return 10;
        }
        // If any tape exceeds the required length, stop exploring this path
        if(current_state.max_length() > length) {
            return 30;
        }
        // Explore all transitions from current state
        for(const auto& post : transducer.delta[current_state.state]) {
            for(mata::nft::State dest : post.targets) {
                State next_state = current_state.step_state(post.symbol, transducer.levels[current_state.state]);
                next_state.state = dest;
                queue.push_back(next_state);
            }
        }
    }
    return 20;
}

}  // namespace mocha::theories::strings
