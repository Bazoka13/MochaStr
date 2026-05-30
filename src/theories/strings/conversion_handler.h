#pragma once

#include <vector>
#include <unordered_map>
#include <optional>
#include <memory>
#include <set>

#include "mocha/api/term.h"
#include "mocha/theories/strings/string_constraint.h"
#include "solving_state.h"


namespace mocha::theories::strings {

    class conversion_handler{
        public:
            // conversion_handler(): only_digits(mata_wrapper::instance().digit_automaton_with_epsilon()){};
            
            conversion_handler(std::vector<conversion_constraint> conversions, unsigned underapprox_length) : conversions(conversions), only_digits(mata_wrapper::instance().digit_automaton_with_epsilon()), 
                real_numbers(mata_wrapper::instance().decimal_automaton()), 
                underapprox_length(underapprox_length) {
            };
            
            ~conversion_handler()=default;

            void initialize_solution(solving_state solution,EnumAlphabet* alpha);

            void add_conversion(conversion_constraint c){
                conversions.push_back(c);
            } 
            std::set<Term> get_string_vars_in_conversions() const {
                std::set<Term> conv_string_vars;
                for (const auto &conv : conversions) {
                    conv_string_vars.insert(conv.str);
                }
                return conv_string_vars;
            }
            bool are_there_any_conversions() const { return !conversions.empty(); }
            std::pair<LenNode, LenNodePrecision> get_formula_encoding_conversions(const std::set<Term> subst_vars_not_needed_to_be_handled);
            const std::set<Term>& get_code_subst_vars() const { return code_subst_vars; }
            const std::set<Term>& get_int_subst_vars() const { return int_subst_vars; }
            const std::set<Term>& get_real_subst_vars() const { return real_subst_vars; }
            Term code_version_of(const Term& var) {
                TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(var.context()));
                Term code_var = term_manager->mk_var(core::types::kStringSortId,term_to_string(var) + "!tocode",false);
                return code_var;
            }
            Term int_version_of(const Term& var) {
                TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(var.context()));
                Term code_var = term_manager->mk_var(core::types::kStringSortId,term_to_string(var) + "!toint",false);
                return code_var;
            }
            Term real_version_of(const Term& var) {
                TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(var.context()));
                Term code_var = term_manager->mk_var(core::types::kStringSortId,term_to_string(var) + "!toreal",false);
                return code_var;
            }

            Term dot_position_of(const Term& var) {
                //  return util::mk_internal_noodler_var(var.get_name() + zstring("!dot_position")); 
                TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(var.context()));
                Term code_var = term_manager->mk_var(core::types::kStringSortId,term_to_string(var) + "!dot_position",false);
                return code_var;
            }

            /// Returns the variable for @p var encoding the whole part before the decimal separator in @p var
            Term whole_part_of(const Term& var) { 
                TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(var.context()));
                Term code_var = term_manager->mk_var(core::types::kStringSortId,term_to_string(var) + "!whole_part",false);
                return code_var;
            }

            /// Returns the variable for @p var encoding the decimal part after the decimal separator in @p var
            Term decimal_part_of(const Term& var) { 
                TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(var.context()));
                Term code_var = term_manager->mk_var(core::types::kStringSortId,term_to_string(var) + "!decimal_part",false);
                return code_var;
            }

            /**
             * @brief Get the formula for to_code/from_code substituting variable @p code_subst_var
             * 
             * It basically succinctly encodes that code_version_of(code_subst_var) is equal to one of to_code(w) for some w \in solution.aut_ass.at(code_subst_var) while
             * keeping the correspondence between |code_subst_var| and |w|.
             */
            LenNode get_formula_for_code_subst_var(const Term& code_subst_var);

            /// Get the formula encoding to_code/from_code conversion
            LenNode get_formula_for_code_conversion(const conversion_constraint& conv);


            /**
             * @brief Get the formula for int or real substituting variable @p int_real_subst_var
             * 
             * In the case for int substituting variable, it succinctly encodes that int_version_of(int_real_subst_var) is one of to_int(w) for some w \in solution.aut_ass.at(int_real_subst_var)
             * while keeping the correspondence between |int_real_subst_var|, |w|, and code_version_of(s).
             * In the case of real substituting variable, it also encodes that dot_position_of(int_real_subst_var) is the position of the decimal delimiter of some w \in solution.aut_ass.at(int_real_subst_var)
             * with corresponding whole_part_of(int_real_subst_var) and decimal_part_of(int_real_subst_var).
             * 
             * Note that for w = "", we do not put int_version_of(int_real_subst_var) == -1 but instead int_version_of(int_real_subst_var) == 0.
             * Furthermore, for w = ".", we put dot_position_of(int_real_subst_var) == 1 and whole_part_of(int_real_subst_var) == decimal_part_of(int_real_subst_var) == 0.
             * 
             * @param int_real_subst_var int or real substituting var
             * @return std::pair<LenNode, LenNodePrecision> The resulting formula with its precision (can be underapproximating)
             */
            std::pair<LenNode, LenNodePrecision> get_formula_for_int_real_subst_var(const Term& int_real_subst_var);
            /// Get the formula encoding to_int/from_int/to_real/from_real conversion in @p conv
            LenNode get_formula_for_int_real_conversion(const conversion_constraint& conv);


            /**
             * @brief Encodes the case that @p int_real_subst_var does not encode a valid number
             * 
             * @param int_real_subst_var int or real substituting var
             */
            LenNode get_formula_for_invalid_case(const Term& int_real_subst_var);

            /**
             * @brief Encodes the case that @p int_real_subst_var encodes a valid integer number
             * 
             * @param int_real_subst_var int or real substituting var
             */
            LenNode get_formula_for_valid_int_case(const Term& int_real_subst_var, LenNodePrecision& precision);


            bool is_var_code_subst_var(const Term& var) const { return code_subst_vars.contains(var); }

            bool is_var_int_subst_var(const Term& var) const { return int_subst_vars.contains(var); }

            bool is_var_real_subst_var(const Term& var) const { return real_subst_vars.contains(var); }

            LenNode get_formula_for_number_conversion(Term result, const std::vector<Term>& subst_vars, std::vector<unsigned> lengths_of_subst_vars, std::optional<std::pair<size_t,unsigned>> index_of_subst_var_with_dot_and_dot_position);

            const std::vector<conversion_constraint> get_conversions() const { return conversions; }

            LenNode encode_interval_words(const Term& var, const std::vector<std::vector<std::pair<mata::Symbol,mata::Symbol>>>& interval_words);
        private:
            std::vector<conversion_constraint> conversions;
            solving_state solution;
            std::set<Term> code_subst_vars;
            std::set<Term> int_subst_vars;
            std::set<Term> real_subst_vars;

            mata::nfa::Nfa contain_non_digit;
            // automaton representing all non-valid (real/integer) numbers
            mata::nfa::Nfa non_number;

            const mata::nfa::Nfa real_numbers;
            const mata::nfa::Nfa only_digits;

            std::map<Term,std::vector<unsigned>> int_subst_vars_to_possible_valid_lengths;
            /// maps each var from real_subst_vars to each length of a valid representation of real number (with the position of dot) in solution.aut_ass[var]
            std::map<Term,std::vector<std::pair<unsigned,unsigned>>> real_subst_vars_to_possible_valid_lengths_and_dot_positions;


            unsigned underapprox_length;
            unsigned max_length_of_word_in_aut(const mata::nfa::Nfa aut, LenNodePrecision& precision) {
                if (aut.is_acyclic()) {
                    // there is a finite number of words in aut => the longest possible word is aut.num_of_states()-1
                    return aut.num_of_states()-1;
                } else {
                    // there is infinite number of such words => we need to underapproximate
                    // STRACE(str_conversion, tout << "infinite NFA for which we need to do underapproximation:" << std::endl << aut << std::endl;);
                    precision = LenNodePrecision::UNDERAPPROX;
                    return underapprox_length;
                }
            };

    };



} //namespace mocha::theories::strings
