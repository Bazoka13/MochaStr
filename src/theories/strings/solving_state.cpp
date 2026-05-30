#include "solving_state.h"

#include "utils/trace/trace.h"
#include "mocha/theories/strings/string_utils.h"
#include "theories/strings/base/preprocessor.h"

using namespace mata::nfa;
using namespace mata::nft;
using namespace mata::applications::strings;
using namespace mata::applications::strings::replace;
using namespace mata::nfa::algorithms;
using namespace mata::nft::algorithms;
using TermManager = mocha::core::term::TermManager;

namespace mocha::theories::strings {

    void solving_state::flatten_substition_map() {
        std::unordered_map<Term, std::vector<Term>> new_substitution_map;
        std::function<std::vector<Term>(const Term&)> flatten_var;

        flatten_var = [&new_substitution_map, &flatten_var, this](const Term &var) -> std::vector<Term> {
            if (new_substitution_map.count(var) == 0) {
                std::vector<Term> flattened_mapping;
                for (const auto &subst_var : this->substitution_map.at(var)) {
                    if (aut_ass.count(subst_var) > 0) {
                        // subst_var is not substituted, keep it
                        flattened_mapping.push_back(subst_var);
                    } else {
                        // subst_var has a substitution, flatten it and insert it to the end of flattened_mapping
                        std::vector<Term> flattened_mapping_of_subst_var = flatten_var(subst_var);
                        flattened_mapping.insert(flattened_mapping.end(),
                                                 flattened_mapping_of_subst_var.begin(),
                                                 flattened_mapping_of_subst_var.end());
                    }
                }
                new_substitution_map[var] = flattened_mapping;
                return flattened_mapping;
            } else {
                return new_substitution_map[var];
            }
        };

        for (const auto &subst_map_pair : substitution_map) {
            flatten_var(subst_map_pair.first);
        }

        // utils::Trace("solving_state") << "Flattened substitution map:" << std::endl;
        // for (const auto &var_map : new_substitution_map) {
        //     utils::Trace("solving_state") << "    " << term_to_string(var_map.first) << " ->";
        //     for (const auto &subst_var : var_map.second) {
        //         utils::Trace("solving_state") << " " << term_to_string(subst_var);
        //     }
        //     utils::Trace("solving_state") << std::endl;
        // }
        substitution_map = new_substitution_map;
        apply_substitutions_to_disequations();
    }

    void solving_state::substitute_vars(const std::set<Term>& vars_to_substitute) {
        // substitutes variables in a vector using substitution_map
        auto substitute_vector = [this, &vars_to_substitute](const std::vector<Term> &vector) {
            std::vector<Term> result;
            for (const Term &var : vector) {
                if (vars_to_substitute.find(var)==vars_to_substitute.end()) {
                    result.push_back(var);
                } else {
                    const auto &to_this = substitution_map.at(var);
                    result.insert(result.end(), to_this.begin(), to_this.end());
                }
            }
            return result;
        };

        auto substitute_meta = [&substitute_vector](const Meta &meta) {
            std::vector<std::vector<Term>> new_params;
            for (const auto& param : meta.get_all_args()) {
                new_params.push_back(substitute_vector(param));
            }
            if (meta.is_transducer()) return Meta(meta.get_type(), new_params, meta.get_transducer_ptr(), meta.get_source_literal());
            else return Meta(meta.get_type(), new_params, meta.get_source_literal());
        };

        // returns true if the inclusion has the same thing on both sides
        auto inclusion_has_same_sides = [](const Meta &inclusion) { return (inclusion.is_eq() && inclusion.get_left_side() == inclusion.get_right_side()); };

        // substitutes variables of inclusions in a vector using substitute_map, but does not keep the ones that have the same sides after substitution
        auto substitute_set = [&substitute_meta, &inclusion_has_same_sides](const std::set<Meta> metas) {
            std::set<Meta> new_metas;
            for (const auto &old_pred : metas) {
                auto new_pred = substitute_meta(old_pred);
                if (!inclusion_has_same_sides(new_pred)) { // skip inclusions that have both sides equal
                    new_metas.insert(new_pred);
                }
            }
            return new_metas;
        };

        inclusions = substitute_set(inclusions);
        transducers = substitute_set(transducers);
        metas_not_on_cycle = substitute_set(metas_not_on_cycle);

        // substituting metas to process is bit harder, it is possible that two metas that were supposed to
        // be processed become same after substituting, so we do not want to keep both in metas to process
        std::set<Meta> substituted_metas_to_process;
        std::deque<Meta> new_metas_to_process;
        while (!metas_to_process.empty()) {
            Meta substituted_inclusion = substitute_meta(metas_to_process.front());
            metas_to_process.pop_front();
            if (!inclusion_has_same_sides(substituted_inclusion) && substituted_metas_to_process.find(substituted_inclusion) == substituted_metas_to_process.end()) { 
                substituted_metas_to_process.insert(substituted_inclusion);
                new_metas_to_process.push_back(substituted_inclusion);
            }
        }
        metas_to_process = new_metas_to_process;

        for (auto& [subst_var, substitution] : substitution_map) {
            substitution = substitute_vector(substitution);
        }
        apply_substitutions_to_disequations();
    }

    LenNode solving_state::get_disequations_underapprox_length_formula() const {
        LenNode result{LenNodeType::AND};
        for(const Meta& diseq : postponed_disequations.get_metas()) {
            result.succ.push_back(diseq.get_formula_eq());
        }
        return result;
    }

    std::set<Term> solving_state::get_vars_referenced_by_state_constraints() const {
        std::set<Term> referenced_vars;

        for (const conversion_constraint& conversion : conversions) {
            referenced_vars.insert(conversion.str);
            referenced_vars.insert(conversion.num);
        }

        const std::set<Term> diseq_vars = postponed_disequations.get_vars();
        referenced_vars.insert(diseq_vars.begin(), diseq_vars.end());

        for (const LenNode& conjunct : disequations_len_formula_conjuncts) {
            const std::set<Term> vars_in_conjunct = collect_free_vars(conjunct);
            referenced_vars.insert(vars_in_conjunct.begin(), vars_in_conjunct.end());
        }

        return referenced_vars;
    }

    void solving_state::apply_substitutions_to_disequations() {
        auto substitute_concat = [this](const std::vector<Term>& con) {
            std::vector<Term> result;
            for (const Term& bt : con) {
                const std::vector<Term> subst = get_substituted_vars(bt);
                result.insert(result.end(), subst.begin(), subst.end());
            }
            return result;
        };
        Formula tmp_diseq;
        for (Meta& diseq : postponed_disequations.get_metas()) {
            diseq = Meta(meta_type::disequality,{
                substitute_concat(diseq.get_left_side()),
                substitute_concat(diseq.get_right_side())},-1
            );
            tmp_diseq.add_meta(diseq);
        }
        postponed_disequations = tmp_diseq;
    }

    std::vector<Meta> solving_state::replace_disequality(const Meta& diseq) {
        // automaton accepting empty word or exactly one symbol
        TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(diseq.get_left_side()[0].context()));
        // std::shared_ptr<mata::nfa::Nfa> sigma_eps_automaton = std::make_shared<mata::nfa::Nfa>(aut_ass.sigma_eps_automaton());
        
        std::shared_ptr<Nfa> sigma_eps_automaton = std::make_shared<Nfa>(nfa_sigma_eps(alphabet_));
        // function that will take a1 and a2 and create the "to_code(a1) != to_code(a2)" part of the arithmetic formula
        auto create_to_code_ineq = [this, term_manager](const Term& var1, const Term& var2) {
            // we are going to check that to_code(var1) != to_code(var2), we need exact languages, so we make them length
            length_sensitive_vars.insert(var1);
            length_sensitive_vars.insert(var2);

            // variables that are results of to_code applied to var1/var2

            Term var1_to_code = term_manager->mk_var(core::types::kIntSortId,term_to_string(var1)+"!ineq_to_code",false);
            Term var2_to_code = term_manager->mk_var(core::types::kIntSortId,term_to_string(var2)+"!ineq_to_code",false);

            // add the information that we need to process "var1_to_code = to_code(var1)" and "var2_to_code = to_code(var2)"
            conversions.push_back(conversion_constraint{var1, var1_to_code,Kind::STR_TO_CODE});
            conversions.push_back(conversion_constraint{var2, var2_to_code,Kind::STR_TO_CODE});

            // add to_code(var1) != to_code(var2) to the len formula for disequations
            disequations_len_formula_conjuncts.push_back(LenNode(LenNodeType::NEQ, {var1_to_code, var2_to_code}));
        };

        // This optimization represents the situation where L = a1 and R = a2
        // and we know that a1,a2 \in \Sigma \cup {\epsilon}, i.e. we do not create new equations.
        if (diseq.get_left_side().size() == 1 && diseq.get_right_side().size() == 1) {
            Term a1 = diseq.get_left_side()[0];
            Term a2 = diseq.get_right_side()[0];
            auto autl = aut_ass.at(a1);
            auto autr = aut_ass.at(a2);

            if (mata::nfa::is_included(*autl, *sigma_eps_automaton) && mata::nfa::is_included(*autr, *sigma_eps_automaton)) {
                // create to_code(a1) != to_code(a2)
                create_to_code_ineq(a1, a2);
                return std::vector<Meta>();
            }
        }

        // automaton accepting everything
        std::shared_ptr<Nfa> sigma_star_automaton = std::make_shared<Nfa>(nfa_sigma_star(alphabet_));

        Term x1 = term_manager->mk_var(core::types::kStringSortId,"diseq_start");
        aut_ass[x1] = sigma_star_automaton;
        Term a1 = term_manager->mk_var(core::types::kStringSortId,"diseq_char");
        aut_ass[a1] = sigma_eps_automaton;
        Term y1 = term_manager->mk_var(core::types::kStringSortId,"diseq_end");
        aut_ass[y1] = sigma_star_automaton;
        Term x2 = term_manager->mk_var(core::types::kStringSortId,"diseq_start");
        aut_ass[x2] = sigma_star_automaton;
        Term a2 = term_manager->mk_var(core::types::kStringSortId,"diseq_char");
        aut_ass[a2] = sigma_eps_automaton;
        Term y2 = term_manager->mk_var(core::types::kStringSortId,"diseq_end");
        aut_ass[y2] = sigma_star_automaton;

        std::vector<Meta> new_eqs;
        // L = x1a1y1
        new_eqs.push_back(Meta(meta_type::equality,{diseq.get_left_side(), std::vector<Term>{x1, a1, y1}},-1));
        // R = x2a2y2
        new_eqs.push_back(Meta(meta_type::equality,{diseq.get_right_side(), std::vector<Term>{x2, a2, y2}},-1));

        // we want |x1| == |x2|, making x1 and x2 length ones
        length_sensitive_vars.insert(x1);
        length_sensitive_vars.insert(x2);
        // |x1| = |x2|
        disequations_len_formula_conjuncts.push_back(LenNode(LenNodeType::EQ, {x1, x2}));

        // create to_code(a1) != to_code(a2)
        create_to_code_ineq(a1, a2);

        // we are also going to check for the lengths of y1 and y2, so they have to be length
        length_sensitive_vars.insert(y1);
        length_sensitive_vars.insert(y2);
        // (|a1| = 0) => (|y1| = 0)
        disequations_len_formula_conjuncts.push_back(LenNode(LenNodeType::OR, {LenNode(LenNodeType::NEQ, {a1, 0}), LenNode(LenNodeType::EQ, {y1, 0})}));
        // (|a2| = 0) => (|y2| = 0)
        disequations_len_formula_conjuncts.push_back(LenNode(LenNodeType::OR, {LenNode(LenNodeType::NEQ, {a2, 0}), LenNode(LenNodeType::EQ, {y2, 0})}));

        return new_eqs;
    }

    void solving_state::translate_postponed_disequations_to_equations() {
        // we can add equations from replacing disequations as they are. The right side of 
        // each equation contains fresh variables only. Therefore, they cannot depend on 
        // alredy processed equations.
        for (const Meta& diseq : postponed_disequations.get_metas()) {
            for (const Meta& eq_from_diseq : replace_disequality(diseq)) {
                add_meta(eq_from_diseq, false);
                push_unique(eq_from_diseq, false);
            }
        }

        postponed_disequations.clear();
        assert(postponed_disequations.get_metas().empty());
    }

    int solving_state::preprocess_disequations_for_unsat() {
        if (postponed_disequations.get_metas().empty()) {
            return 10;
        }

        std::set<Term> conversion_vars;
        for (const conversion_constraint& conv : conversions) {
            conversion_vars.insert(conv.str);
        }

        auto mt = postponed_disequations.get_metas()[0].get_left_side()[0].context();
        TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(mt));

        FormulaPreprocessor prep_handler{postponed_disequations, aut_ass, length_sensitive_vars, conversion_vars, term_manager, alphabet_};

        // std::cout<<aut_ass.size()<<"\n";
        // for(auto [k,v]:aut_ass){
        //     std::cout<<term_to_string(k)<<" !\n";
        // }
        // for(auto i:postponed_disequations.get_metas()){
        //     std::cout<<i.to_string(true)<<" !\n";
        // }

        prep_handler.remove_trivial();
        prep_handler.reduce_disequalities();
        prep_handler.propagate_eps();
        prep_handler.refine_languages();
        prep_handler.reduce_disequalities();

        if (!is_sat(prep_handler.get_aut_assignment()) || prep_handler.contains_unsat_eqs_or_diseqs()) {
            return 20;
        }

        // Persist the simplified disequations and refined state back.
        postponed_disequations = prep_handler.get_formula();
        aut_ass = prep_handler.get_aut_assignment();
        const std::unordered_set<Term>& prep_len_vars = prep_handler.get_len_vars();
        length_sensitive_vars.insert(prep_len_vars.begin(), prep_len_vars.end());

        return 10;
    }

    void solving_state::remove_vars(const std::set<Term>& vars_to_remove, const std::set<Term>& vars_to_keep) {
        // for (const Term& var : vars_to_remove) {
        //     if (vars_to_keep.find(var)==vars_to_keep.end()) {
        //         substitution_map.erase(var);
        //         length_sensitive_vars.erase(var);
        //         aut_ass.erase(var);
        //     }
        // }
        std::set<Term> vars_required_by_state = get_vars_referenced_by_state_constraints();
        // std::cout<<vars_to_keep.size()<<"\n";
        // for(auto i:vars_to_keep){
        //     std::cout<<term_to_string(i)<<" kept\n";
        // }
        for (const Term& var : vars_to_remove) {
            if (vars_to_keep.find(var)!=vars_to_keep.end()) {
                continue;
            }
            // std::cout<<"remove "<<term_to_string(var)<<"\n";
            if (vars_required_by_state.contains(var)) {
                aut_ass.erase(var);
                continue;
            }

            substitution_map.erase(var);
            length_sensitive_vars.erase(var);
            aut_ass.erase(var);
        }
    }

    std::set<Term> solving_state::process_substituting_inclusions_from_right(const std::vector<Meta>& inclusions, bool on_cycle) {
        std::set<Term> newly_substituted_vars;
        for (Meta inclusion : inclusions) {
            std::vector<Term> right_side = inclusion.get_right_side();
            if (contains_length_var(right_side)) {
                assert(right_side.size() == 1);
                Term right_var = right_side[0];
                assert(term_is_variable(right_var)); // right_var should not be literal if it is length-aware
                if (substitution_map.find(right_var) == substitution_map.end()) {
                    substitution_map[right_var] = inclusion.get_left_side();
                    aut_ass.erase(right_var);
                    newly_substituted_vars.insert(right_var);
                } else {
                    // right_var is already substituted, therefore we add the inclusion but with substituted right_var into the solving state
                    Meta new_inclusion = Meta(meta_type::equality,{inclusion.get_left_side(), substitution_map.at(right_var)}, -1);
                    add_meta(new_inclusion, on_cycle);
                    // and we also add it into the queue to process (because its right side changed)
                    push_unique(new_inclusion, on_cycle);
                }
            } else {
                // the variables on the right side are non-length, therefore we just add the inclusion into the solving state
                add_meta(inclusion, on_cycle);
                // because all the variables on the right side are non-length, they were not substituted and therefore we do not need to process
                // the inclusion, as the function assumes that it already holds    
            }
        }
        // we need to substitute the variables in all other inclusions/transducers
        substitute_vars(newly_substituted_vars);
        // some simple transducers could possibly become non-simple after substitution, we need to readd them for processing
        push_non_simple_transducers_to_processing();
        // note that we do not need to add any inclusions into processing here, as all inclusions that had a variable from newly_substituted_vars
        // on the right side must have been in the queue already, otherwise it would have to be processed and substituted before

        return newly_substituted_vars;
    }


    std::set<Term> solving_state::process_substituting_inclusions_from_left(const std::vector<Meta>& inclusions, bool on_cycle) {
        std::set<Term> newly_substituted_vars;
        for (Meta inclusion : inclusions) {
            std::vector<Term> left_side = inclusion.get_left_side();
            Term left_var = left_side[0];
            if (term_is_literal(left_var)) {
                continue;
            }
            if (substitution_map.find(left_var)==substitution_map.end()) {
                // if we have not substituted left_var yet, we substitute it now with the right side
                substitution_map[left_var] = inclusion.get_right_side();
                aut_ass.erase(left_var); // left_var is substituted, we need to remove it from automata assignment
                newly_substituted_vars.insert(left_var);
            } else {
                // left_var is already substituted, therefore we add the inclusion but with substituted left_var into the solving state
                Meta new_inclusion = Meta(meta_type::equality,{substitution_map.at(left_var), inclusion.get_right_side()}, -1);
                add_meta(new_inclusion,on_cycle);
                // and we also add it into the queue to process (because the inclusion might not hold anymore)
                push_unique(new_inclusion, on_cycle);
            }
        }
        // before substituting, we need to push all variables that depend on the changed vars for processing
        push_dependent_metas(newly_substituted_vars, on_cycle);
        // we need to substitute the variables in all other inclusions/transducers
        substitute_vars(newly_substituted_vars);
        // some simple transducers could possibly become non-simple after substitution, we need to readd them for processing
        push_non_simple_transducers_to_processing();

        return newly_substituted_vars;
    }



    std::pair<std::vector<std::shared_ptr<Nfa>>,std::vector<std::vector<Term>>> solving_state::get_automata_and_division_of_concatenation(const std::vector<Term>& concatenation, bool group_non_length) {
        if (concatenation.empty()) {
            return std::make_pair<std::vector<std::shared_ptr<Nfa>>,std::vector<std::vector<Term>>>( {}, {});
        }
        std::vector<std::shared_ptr<Nfa>> automata_for_concatenation;
        std::vector<std::vector<Term>> divisions;

        Term cur_var = concatenation[0];
        
        std::shared_ptr<mata::nfa::Nfa> prev_aut = aut_ass.at(cur_var);
        std::vector<Term> prev_division{ cur_var };
        bool prev_is_length = length_sensitive_vars.contains(cur_var);
        for (std::vector<Term>::size_type i = 1; i < concatenation.size(); ++i) {
            cur_var = concatenation[i];
            std::shared_ptr<mata::nfa::Nfa> cur_var_aut = aut_ass.at(cur_var);

            bool cur_is_length = length_sensitive_vars.contains(cur_var);
            if (!group_non_length || prev_is_length || cur_is_length) {
                automata_for_concatenation.push_back(prev_aut);
                divisions.push_back(prev_division);
                prev_aut = cur_var_aut;
                prev_division = std::vector<Term>{ cur_var };
            } else {
                //mochata: prev_aut = std::make_shared<Nfa>(nfa_concatenation(*prev_aut, *cur_var_aut));
                prev_aut = std::make_shared<mata::nfa::Nfa>(mata::nfa::concatenate(*prev_aut, *cur_var_aut).trim());
                prev_division.push_back(cur_var);
            }

            prev_is_length = cur_is_length;
        }
        automata_for_concatenation.push_back(prev_aut);
        divisions.push_back(prev_division);
       return std::make_pair<std::vector<std::shared_ptr<mata::nfa::Nfa>>,std::vector<std::vector<Term>>>(std::move(automata_for_concatenation), std::move(divisions));
    }

    Term solving_state::add_fresh_var(std::shared_ptr<TermManager> term_manager,std::shared_ptr<Nfa> nfa, std::string var_prefix, bool is_length, bool optimize_literal) {
        if(nfa->alphabet == nullptr) {
            //todo: need check
            nfa->alphabet = new OnTheFlyAlphabet(create_alphabet(*nfa));
        }
        utils::mstring literal;
        if (optimize_literal && accpet_literal(*nfa, literal)) {
            Term new_literal = term_manager->make_literal(literal.encode(),core::types::kStringSortId,true,literal);
            aut_ass[new_literal] = nfa;
            return new_literal;
        } else {
            Term new_var = term_manager->mk_var(core::types::kStringSortId,var_prefix);
            aut_ass[new_var] = nfa;
            if (is_length) { length_sensitive_vars.insert(new_var); }
            return new_var;
        }
    }


    LenNode solving_state::get_lengths(const Term& var) const {
        if (aut_ass.count(var) > 0) {
            auto aut = *aut_ass.at(var);
            std::set<std::pair<int, int>> aut_constr = mata::applications::strings::get_word_lengths(aut);

            LenNode res(LenNodeType::FALSE, {});
            for(const auto& cns : aut_constr) { // for each (c1, c2) representing lengths of var
                LenNode c1(cns.first);
                LenNode c2(cns.second);
                TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(var.context()));
                LenNode k(term_manager->mk_var(core::types::kIntSortId,"k"));

                if(cns.second != 0) {
                    // c1 + k*c2
                    LenNode right(LenNodeType::PLUS, {c1, LenNode(LenNodeType::TIMES, {k, c2})});
                    // add (var = c1 + k*c2 && 0 <= k) to result
                    res = LenNode(LenNodeType::OR, 
                                    {res,
                                    LenNode(LenNodeType::AND,
                                                {LenNode(LenNodeType::EQ, {LenNode(var), LenNode(right)}),
                                                LenNode(LenNodeType::LEQ, {LenNode(0), LenNode(k)})
                                                })
                                    });
                } else {
                    // add (var = c1) to result
                    res = LenNode(LenNodeType::OR, {res, LenNode(LenNodeType::EQ, {var, c1})});
                }
            }

            // to be safe, var must be >= 0
            res = LenNode(LenNodeType::AND, {res, LenNode(LenNodeType::LEQ, {0, LenNode(var)})});
            return res;
        } else if (substitution_map.count(var) > 0) {
            // if var is substituted, i.e. state.substitution_map[var] = x_1 x_2 ... x_n, then we have to create length equation
            //      |var| = |x_1| + |x_2| + ... + |x_n|
            std::vector<LenNode> plus_operands;
            for (const auto& subst_var : substitution_map.at(var)) {
                plus_operands.emplace_back(subst_var);
            }
            LenNode result(LenNodeType::EQ, {var, LenNode(LenNodeType::PLUS, plus_operands)});
            // to be safe, we add |var| >= 0 (for the aut_ass case, it is done in aut_ass.get_lengths)
            return LenNode(LenNodeType::AND, {result, LenNode(LenNodeType::LEQ, {0, LenNode(var)})});
        } else {
            throw std::runtime_error("Variable was neither in automata assignment nor was substituted");
            // return LenNode(Term(TermType::Literal)); // return something to get rid of warnings
        }
    }



} // namespace  mocha::theories::strings