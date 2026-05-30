#pragma once

#include <vector>
#include <string>
#include <optional>
#include <memory>
#include <unordered_set>
#include <unordered_map>

#include "mocha/theories/strings/string_constraint.h"
#include "theories/strings/length_manager.h"
#include "core/term/term_impl.h"

using namespace mata::nfa;
using namespace mata::nft;
using namespace mata::applications::strings;
using namespace mata::applications::strings::replace;
using namespace mata::nfa::algorithms;
using namespace mata::nft::algorithms;
using TermManager = mocha::core::term::TermManager;

namespace mocha::theories::strings {

    struct solving_state{
            solving_state(){
            };

            solving_state( std::unordered_map<Term, std::shared_ptr<Nfa> > aut_ass,
                     std::deque<Meta> metas_to_process,
                     std::set<Meta> inclusions,
                     std::set<Meta> transducers,
                     std::set<Meta> metas_not_on_cycle,
                     std::unordered_set<Term> length_sensitive_vars,
                     std::unordered_map<Term, std::vector<Term>> substitution_map,
                     bool has_siblings,
                     Formula disequations = {},
                     std::vector<conversion_constraint> conversions = {},
                    EnumAlphabet* alphabet=nullptr)
                        : aut_ass(aut_ass),
                          substitution_map(substitution_map),
                          inclusions(inclusions),
                          transducers(transducers),
                          metas_not_on_cycle(metas_not_on_cycle),
                          metas_to_process(metas_to_process),
                          length_sensitive_vars(length_sensitive_vars),
                          postponed_disequations(disequations),
                          conversions(conversions),
                          has_siblings(has_siblings) ,
                          alphabet_(alphabet){
                          }

            void apply_substitutions_to_disequations();

            std::unordered_map<Term, std::shared_ptr<Nfa> > aut_ass={};
            std::unordered_map<Term, std::vector<Term>> substitution_map={};

            bool has_siblings = false;

            // set of inclusions (i.e. Meta must be of type equations which we pretend is an inclusion) where we are trying to find aut_ass + substitution_map such that they hold
            std::set<Meta> inclusions={};
            // set of transducers which we want to smiplify so that we only have at most one var in input and at most one var in output
            std::set<Meta> transducers={};

            // set of inclusions/transducers from the previous sets that for sure are not on cycle in the inclusion graph
            // that would be generated from inclusions
            std::set<Meta> metas_not_on_cycle={};

            // contains inclusions/transducers we need to process (for inclusions we want them to hold under aut_ass and substitution_map, for transducers we want to simplify them)
            std::deque<Meta> metas_to_process={};

            // the variables that have length constraint on them in the rest of formula
            std::unordered_set<Term> length_sensitive_vars={};

            Formula postponed_disequations;

            EnumAlphabet* alphabet_;

            // conversions local to this solving state
            std::vector<conversion_constraint> conversions;

            // length conjuncts generated while replacing disequalities in this state
            std::vector<LenNode> disequations_len_formula_conjuncts;

            void flatten_substition_map();
            
            bool is_meta_on_cycle(const Meta &meta) const {
                return metas_not_on_cycle.find(meta) == metas_not_on_cycle.end();
            }
            void remove_meta(const Meta &meta) {
                if (meta.is_eq()) {
                    inclusions.erase(meta);
                } else {
                    assert(meta.is_transducer());
                    transducers.erase(meta);
                }
                metas_not_on_cycle.erase(meta);
            }
            static bool is_dependent(const std::set<Term> &left_side_vars, const std::set<Term> &right_side_vars) {
                if (left_side_vars.empty()) {
                    return false;
                }
                for (auto const &right_var : right_side_vars) {
                    if (term_is_variable(right_var) && left_side_vars.find(right_var) != left_side_vars.end()) {
                        return true;
                    }
                }
                return false;
            }

            void push_back_unique(const Meta &meta) {
                if (std::find(metas_to_process.begin(), metas_to_process.end(), meta) == metas_to_process.end()) {
                    metas_to_process.push_back(meta);
                }
            }
           void push_front_unique(const Meta &meta) {
                if (std::find(metas_to_process.begin(), metas_to_process.end(), meta) == metas_to_process.end()) {
                    metas_to_process.push_front(meta);
                }
            }
            void push_unique(const Meta &meta, bool to_back) {
                if (to_back) {
                    push_back_unique(meta);
                } else {
                    push_front_unique(meta);
                }
            }
            void push_dependent_metas(std::set<Term> vars_to_check_dependency, bool to_back) {
                for (Meta inclusion : inclusions) {
                    if (is_dependent(vars_to_check_dependency, inclusion.get_right_set())) {
                        push_unique(inclusion, to_back);
                    }
                }
                for (Meta transducer : transducers) {
                    if (is_dependent(vars_to_check_dependency, transducer.get_set_args(0))) {
                        push_unique(transducer, to_back);
                    }
                }
            }

            std::vector<Term> get_substituted_vars(const Term& var) const {
                if (substitution_map.count(var) > 0)
                    return substitution_map.at(var);
                else
                    return std::vector<Term>{var};
            }

            Meta add_transducer(std::shared_ptr<mata::nft::Nft> trans, std::vector<Term> input, std::vector<Term> output, bool is_on_cycle = true) {
                Meta new_transducer = Meta(meta_type::transducer,{std::move(input), std::move(output)},trans,-1);
                add_meta(new_transducer, is_on_cycle);
                return new_transducer;
            }

            /**
             * Pushes metas that would depend on the given @p meta in the inclusion graph for processing
             * 
             * More concretely, it pushes all metas whose right side (for inclusion) or inputs (for transducers)
             * contain some variable from the left side/outputs of the given @p meta.
             * It pushes the meta only if it is not pushed already.
             */
            void push_dependent_metas(const Meta &meta, bool to_back) {
                std::set<Term> vars_to_check_dependency;
                if (meta.is_eq()) { 
                    vars_to_check_dependency = meta.get_left_set();
                } else {
                    assert(meta.is_transducer());
                    vars_to_check_dependency=meta.get_set_args(1);
                }
                push_dependent_metas(vars_to_check_dependency, to_back);
            }

            /**
             * @brief Substitutes variables from @p vars_to_substitute in predicates using substitution_map and removes unnnecessary nodes
             * 
             * Concretely, substitutes the variables of both sides of inclusions and vars in inputs/outputs of transducers,
             * both in the corresponding sets and in the worklist of predicates to process (if two nodes become equal, keeps only
             * one). Furthermore, it removes inclusions that have both sides equal after substitution.
             */
            void substitute_vars(const std::set<Term>& vars_to_substitute);


             LenNode get_disequations_underapprox_length_formula() const;

            /**
             * @brief Collect vars that are referenced by constraints stored directly in this state
             *        (e.g., postponed disequality-length conjuncts and conversions) and therefore
             *        must not be fully removed from substitution-related structures.
             */
            std::set<Term> get_vars_referenced_by_state_constraints() const;

            void remove_vars(const std::set<Term>& vars_to_remove, const std::set<Term>& vars_to_keep);

            
            bool contains_length_var(const std::vector<Term>& vars) {
                for (Term var : vars) {
                    if (length_sensitive_vars.find(var) != length_sensitive_vars.end()) {
                        return true;
                    }
                }
                return false;
            }
            
            void push_non_simple_transducers_to_processing() {
                for (const Meta &transducer : transducers) {
                    if (contains_length_var(transducer.get_input()) && (transducer.get_input().size() != 1 || transducer.get_output().size() != 1 || term_is_literal(transducer.get_output()[0]))) {
                        push_unique(transducer, false);
                    }
                }
            }

            std::set<Term> process_substituting_inclusions_from_right(const std::vector<Meta>& inclusions, bool on_cycle);
            std::set<Term> process_substituting_inclusions_from_left(const std::vector<Meta>& inclusions, bool on_cycle);

            Term add_fresh_var(std::shared_ptr<TermManager> term_manager,std::shared_ptr<Nfa> nfa, std::string var_prefix, bool is_length, bool optimize_literal);

            std::vector<Meta> replace_disequality(const Meta& diseq);

        
            void translate_postponed_disequations_to_equations();

            int preprocess_disequations_for_unsat();


            std::pair<std::vector<std::shared_ptr<Nfa>>,std::vector<std::vector<Term>>> get_automata_and_division_of_concatenation(const std::vector<Term>& concatenation, bool group_non_length);
            

            void add_meta(Meta meta, bool is_on_cycle = true) {
                if (!is_on_cycle) {
                    metas_not_on_cycle.insert(meta);
                }
                if (meta.is_eq()) { 
                    inclusions.insert(std::move(meta));
                } else {
                    transducers.insert(std::move(meta));
                }
            }

            LenNode get_lengths(const Term& var) const;

            std::string DOT_name = "init";
            std::string set_new_DOT_name() {
                static size_t DOT_name_counter = 0;
                DOT_name = std::string("SolvingState") + std::to_string(DOT_name_counter);
                ++DOT_name_counter;
                return DOT_name;
            }
            std::string print_to_DOT() const;

    };
} // namespace  mocha::theories::strings