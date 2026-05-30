#pragma once

#include "utils/logging/profiling.h"

#include <iostream>
#include <stack>
#include <ctime>
#include <queue>
#include <set>

#include "mata/applications/strings.hh"
#include "mata/nfa/nfa.hh"
#include "mata/nfa/delta.hh"
#include "mata/nfa/builder.hh"
#include "mata/nfa/algorithms.hh"
#include "mata/nft/algorithms.hh"

#include "mocha/api/term.h"
#include "core/term/term_impl.h"
#include "core/types/type_system.h"
#include "utils/trace/trace.h"
#include <unordered_set>
#include "utils/bitset.h"
#include "mocha/utils/mstring.h"

using namespace mata;
using namespace mata::nfa;
using namespace mata::nfa::builder;
using namespace mata::nft;
using namespace mata::applications;

namespace mocha::theories::strings {
    using mstring = mocha::utils::mstring;
    using IntervalWord = std::vector<std::pair<mata::Symbol,mata::Symbol>>;
    bool is_full(Term term);
    bool is_positive_full(Term term);
    
    class mata_wrapper{

        public:
            mata_wrapper(const mata_wrapper&) = delete;
            mata_wrapper& operator=(const mata_wrapper&) = delete;
            mata_wrapper(mata_wrapper&&) = delete;
            mata_wrapper& operator=(mata_wrapper&&) = delete;
            static mata_wrapper& operator()() {
                return instance();
            }
            [[nodiscard]] static mata_wrapper& instance() {
                static mata_wrapper instance;
                return instance;
            }
            [[nodiscard]] static mata_wrapper* ptr() {
                return &instance();
            }
            
            void build_alphabet(Term term,EnumAlphabet* alphabet);
            void build_nfa(Term term, Nfa& nfa,EnumAlphabet* alphabet,bool determinize, bool make_complement,bool do_cache=true);
            Nfa create_or_cache(Term term, EnumAlphabet* alphabet );
            int get_hits() const{
                return hits;
            }
            void insert_dummy(EnumAlphabet* alphabet){
                if(alphabet->get_alphabet_symbols().contains(utils::max_char())){
                    if(alphabet->get_number_of_symbols()!=utils::max_char()+2){
                        alphabet->add_new_symbol(utils::max_char()+1);
                    }
                }else if(alphabet->get_number_of_symbols()!=utils::max_char()+1){
                    alphabet->add_new_symbol(utils::max_char()+1);
                }
            }
            void build_word_nfa(mstring word,Nfa& nfa);
            const unsigned LOOP_BOUND = 5000;
            // simulation reduction bound in states (bigger automata are not reduced)
            const unsigned RED_BOUND = 1000;


            static mata::nfa::Nfa digit_automaton() {
                mata::nfa::Nfa only_digits_aut(2, {0}, {1});
                for (mata::Symbol digit = 48; digit <= 57; ++digit) {
                    only_digits_aut.delta.add(0, digit, 1);
                    only_digits_aut.delta.add(1, digit, 1);
                }
                return only_digits_aut;
            }
            static Nfa digit_automaton_with_epsilon() {
                Nfa only_digits_and_epsilon(1, {0}, {0});
                for (mata::Symbol digit = 48; digit <= 57; ++digit) {
                    only_digits_and_epsilon.delta.add(0, digit, 0);
                }
                return only_digits_and_epsilon;
            }

            static mata::nfa::Nfa decimal_automaton() {
                mata::nfa::Nfa res(2, {0}, {1});
                for (mata::Symbol digit = 48; digit <= 57; ++digit) {
                    res.delta.add(0, digit, 0);
                    res.delta.add(1, digit, 1);
                }
                res.delta.add(0, 46, 1);
                return res;
            }

            static mata::nfa::Nfa digit_automaton_of_length(unsigned length) {
                mata::nfa::Nfa only_digits_of_length(length+1, {0}, {length});
                for (unsigned i = 0; i < length; ++i) {
                    for (mata::Symbol digit = 48; digit <= 57; ++digit) {
                        only_digits_of_length.delta.add(i, digit, i+1);
                    }
                }
                return only_digits_of_length;
            }

            static std::vector<IntervalWord> get_interval_words(const mata::nfa::Nfa& aut){
                assert(aut.initial.size() == 1); // is deterministic and accepts a non-empty language
                assert(aut.is_acyclic()); // accepts a finite language
                std::map<mata::nfa::State, std::vector<IntervalWord>> cur_level = { {*(aut.initial.begin()), {{}}} };

                while (true) {
                    
                    std::map<mata::nfa::State,std::vector<IntervalWord>> next_level;

                    for (auto const& [st, interval_words] : cur_level) {
                        
                        auto trans_from_st_it = aut.delta[st].begin();

                        if (trans_from_st_it == aut.delta[st].end()) {
                            // if there are no transitions, st must be final state (and there is no other state that can be reached in n number of steps)
                            assert(aut.final.contains(st));
                            assert(cur_level.size() == 1);
                            // interval_words should therefore be the accepted interval words by aut
                            
                            return interval_words;
                        }

                        assert(trans_from_st_it->targets.size() == 1); // should be deterministic

                        // target of previous transition
                        mata::nfa::State last_target = *trans_from_st_it->targets.begin();
                        // symbol of previous transition
                        mata::Symbol last_symbol = trans_from_st_it->symbol;
                        // starting symbol of the interval we are currently computing
                        mata::Symbol last_starting_symbol = trans_from_st_it->symbol;

                        ++trans_from_st_it;

                        while (trans_from_st_it != aut.delta[st].end()) {
                            assert(trans_from_st_it->targets.size() == 1); // should be deterministic

                            mata::nfa::State cur_target = *trans_from_st_it->targets.begin();
                            mata::nfa::State cur_symbol = trans_from_st_it->symbol;
                            
                            if (cur_target != last_target || cur_symbol != last_symbol+1) {
                                // we should end the current interval, as the target changed, or there is a gap between symbols
                                std::pair<mata::Symbol,mata::Symbol> cur_interval = {last_starting_symbol, last_symbol};
                                
                                // add the interval to all interval words with whose we reached st and add these interval words to state last_target
                                for (auto vec_of_intervals : interval_words) {
                                    vec_of_intervals.push_back(cur_interval);
                                    next_level[last_target].push_back(vec_of_intervals);
                                }

                                // start new interval
                                last_starting_symbol = cur_symbol;
                            }
                            
                            last_target = cur_target;
                            last_symbol = cur_symbol;
                            ++trans_from_st_it;
                        }
                        std::pair<mata::Symbol,mata::Symbol> cur_interval = {last_starting_symbol, last_symbol};
                        for (auto vec_of_intervals : interval_words) {
                            vec_of_intervals.push_back(cur_interval);
                            next_level[last_target].push_back(vec_of_intervals);
                        }
                    }
                    
                    cur_level = next_level;
                }
            }
            void clear_cache(){
                nfa_cache_.clear();
            }
        private:
            mata_wrapper() = default;
            ~mata_wrapper() = default;           
            std::unordered_map<Term, Nfa> nfa_cache_;
            // bound for loop (above this number an optimized construction is used)
            
            int hits=0;
    };
    
    class prefix_automaton{
        //todo: I just use the implementation in noodler. Consider to implement it with AC automaton.
    public:
        prefix_automaton(){nfa_ = create_empty_string_nfa();}
        ~prefix_automaton()=default;
        bool add(const mstring& pattern, const mstring& target);
        
        void build_nft(Nft& nft, EnumAlphabet* alphabet);
        Nfa& get_nfa(){return nfa_;}
    private:
        Nfa nfa_;
        mocha::utils::Bitset<197000> replace_chars,find_non_delimiters,find_delimiters;
        std::unordered_map<State,Word> replacing_map;
        std::unordered_map<Symbol,std::set<State>> one_symbol_replace_to_prefix_state;
    };

    mata::nfa::Nfa nfa_sigma_star(EnumAlphabet* alphabet);

    mata::nfa::Nfa sigma_automaton(EnumAlphabet* alphabet);
    

} 