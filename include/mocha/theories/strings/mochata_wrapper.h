// #pragma once

// #include "mochata/api.hpp"
// #include "mocha/api/term.h"
// #include "core/term/term_impl.h"
// #include "core/types/type_system.h"
// #include "utils/trace/trace.h"
// #include <unordered_set>
// #include "utils/bitset.h"
// #include "mocha/utils/mstring.h"

// #include <unordered_map>
// #include <map>

// using namespace mochata;
// using namespace mochata::algorithms;

// namespace mocha::theories::strings {
//     using mstring = mocha::utils::mstring;
//     bool is_full(Term term);
//     bool is_positive_full(Term term);
    
//     class mochata_wrapper{

//         public:
//             mochata_wrapper(const mochata_wrapper&) = delete;
//             mochata_wrapper& operator=(const mochata_wrapper&) = delete;
//             mochata_wrapper(mochata_wrapper&&) = delete;
//             mochata_wrapper& operator=(mochata_wrapper&&) = delete;
//             static mochata_wrapper& operator()() {
//                 return instance();
//             }
//             [[nodiscard]] static mochata_wrapper& instance() {
//                 static mochata_wrapper instance;
//                 return instance;
//             }
//             [[nodiscard]] static mochata_wrapper* ptr() {
//                 return &instance();
//             }
            
//             void build_alphabet(Term term,AlphabetPtr alphabet);
//             void build_nfa(Term term,NFA& nfa,AlphabetPtr alphabet,bool determinize, bool make_complement);
//             NFA create_or_cache(Term term, AlphabetPtr alphabet );
//             int get_hits() const{
//                 return hits;
//             }
//             void build_word_nfa(mstring word,NFA& nfa);
//             const unsigned LOOP_BOUND = 5000;
//             // simulation reduction bound in states (bigger automata are not reduced)
//             const unsigned RED_BOUND = 1000;
//         private:
//             mochata_wrapper() = default;
//             ~mochata_wrapper() = default;           
//             std::unordered_map<Term, NFA> nfa_cache_;
//             // bound for loop (above this number an optimized construction is used)
            
//             int hits=0;
//     };
    
//     class prefix_automaton{
//         //todo: I just use the implementation in noodler. Consider to implement it with AC automaton.
//     public:
//         prefix_automaton(){nfa_ = nfa_empty();}
//         ~prefix_automaton()=default;
//         bool add(const mstring& pattern, const mstring& target);
        
//         void build_nft(NFT& nft, AlphabetPtr alphabet);
//         NFA& get_nfa(){return nfa_;}
//     private:
//         NFA nfa_;
//         mocha::utils::Bitset<197000> replace_chars,find_non_delimiters,find_delimiters;
//         std::unordered_map<StateId,Word> replacing_map;
//         std::unordered_map<Symbol,StateSet> one_symbol_replace_to_prefix_state;
//     };

// } // namespace mocha::theories::strings
    
