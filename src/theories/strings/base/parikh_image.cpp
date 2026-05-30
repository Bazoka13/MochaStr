#include "parikh_image.h"
#include "mocha/api/term.h"
#include "core/term/term_impl.h"
#include "theories/strings/length_manager.h"
#include <mata/nfa/nfa.hh>
#include <mata/nft/nft.hh>
#include <mata/applications/strings.hh>
#include <mata/nfa/builder.hh>

using namespace mata::nfa;
using namespace mata::nft;
using namespace mata::applications::strings;

using TermManager = mocha::core::term::TermManager;

namespace mocha::theories::strings::parikh
{

    LenNode ParikhImage::compute_phi_init()
    {
        LenNode phi_init(LenNodeType::AND);
        LenNode sum(LenNodeType::PLUS);
        for(size_t state = 0; state < this->nfa.num_of_states(); state++) {

            this->gamma_init.push_back(term_manager_->mk_var(core::types::kStringSortId,"gamma_init"));
            if(this->nfa.initial.contains(state))
            {

                sum.succ.emplace_back(gamma_init[state]);
                phi_init.succ.emplace_back( LenNode(LenNodeType::AND, {
                    LenNode(LenNodeType::LEQ, {LenNode(0),LenNode(this->gamma_init[state])}),
                    LenNode(LenNodeType::LEQ, {LenNode(this->gamma_init[state]), LenNode(1)})
                }) );
            } else
            {

                phi_init.succ.emplace_back( LenNode(LenNodeType::EQ, {LenNode(0), this->gamma_init[state]}) );
            }
        }

        
        phi_init.succ.emplace_back( LenNode(LenNodeType::EQ, {sum, 1}) );
        return phi_init;
    }

    LenNode ParikhImage::compute_phi_fin()
    {

        LenNode phi_fin(LenNodeType::AND);
        for(size_t state = 0; state < this->nfa.num_of_states(); state++) {

            this->gamma_fin.push_back(term_manager_->mk_var(core::types::kStringSortId, "gamma_fin"));
            if(this->nfa.final.contains(state))
            {

                phi_fin.succ.emplace_back( LenNode(LenNodeType::AND, {
                    LenNode(LenNodeType::LEQ, {LenNode(0), LenNode(this->gamma_fin[state])}),
                    LenNode(LenNodeType::LEQ, {LenNode(this->gamma_fin[state]), LenNode(1)})
                }) );
            } else
            {

                phi_fin.succ.emplace_back( LenNode(LenNodeType::EQ, {LenNode(0), LenNode(this->gamma_fin[state])}) );
            }
        }

        LenNode sum_of_gamma_fin (LenNodeType::PLUS, {});
        for (Term& gamma_fin : this->gamma_fin)
        {
            sum_of_gamma_fin.succ.push_back(gamma_fin);
        }
        LenNode max_one_final_state (LenNodeType::EQ, {sum_of_gamma_fin, 1});
        phi_fin.succ.push_back(max_one_final_state);

        return phi_fin;
    }

    LenNode ParikhImage::compute_phi_kirch(const TransitionStateVector& succ_trans, const TransitionStateVector& prev_trans)
    {
        LenNode phi_kirch(LenNodeType::AND);

        for (size_t state = 0; state < this->nfa.num_of_states(); state++) {
            LenNode sum_succ(LenNodeType::PLUS);
            LenNode sum_prev(LenNodeType::PLUS);

            for(const Transition& tr : succ_trans[state])
            {
                sum_succ.succ.push_back(this->trans.at(tr));
            }
            sum_succ.succ.push_back(this->gamma_fin[state]);

            for(const Transition& tr : prev_trans[state])
            {
                sum_prev.succ.push_back(this->trans.at(tr));
            }
            sum_prev.succ.push_back(this->gamma_init[state]);
            phi_kirch.succ.push_back(LenNode(LenNodeType::EQ, {
                sum_prev,
                sum_succ
            }));
        }
        return phi_kirch;
    }

    LenNode ParikhImage::compute_phi_span(const TransitionStateVector& succ_trans, const TransitionStateVector& prev_trans)
    {
       LenNode phi_span(LenNodeType::AND);

        for (size_t state = 0; state < this->nfa.num_of_states(); state++) {
            this->sigma.push_back(term_manager_->mk_var(core::types::kStringSortId,"sigma"));
        }

        for (size_t state = 0; state < this->nfa.num_of_states(); state++) {

            LenNode cl1(LenNodeType::AND, { 
                LenNode(LenNodeType::OR, {
                    LenNode(LenNodeType::NEQ, {this->sigma[state], 0}),
                    LenNode(LenNodeType::EQ, {this->gamma_init[state], 1}),
                }),
                LenNode(LenNodeType::OR, {
                    LenNode(LenNodeType::EQ, {this->sigma[state], 0}),
                    LenNode(LenNodeType::NEQ, {this->gamma_init[state], 1}),
                }),
            });

            
            LenNode conj_prev(LenNodeType::AND);
            for(const Transition& tr : prev_trans[state])
            {
                conj_prev.succ.push_back(LenNode(LenNodeType::EQ, {
                    this->trans.at(tr),
                    0
                }));
            }

            LenNode minus_sigma (LenNodeType::MINUS, {this->sigma[state]});
            LenNode cl2(LenNodeType::OR, { 
                LenNode(LenNodeType::LT, { minus_sigma, 1 }),  
                LenNode(LenNodeType::AND, {
                    LenNode(LenNodeType::EQ, { this->gamma_init[state], 0 }),
                    conj_prev,
                })
            });

            

            LenNode disj_prev(LenNodeType::OR);
            for(const Transition& tr : prev_trans[state])
            {
                disj_prev.succ.push_back(LenNode(LenNodeType::AND, {               
                    LenNode(LenNodeType::LT, {LenNode(0), LenNode(this->trans.at(tr))}),             
                    LenNode(LenNodeType::LEQ, {LenNode(0), LenNode(this->sigma[std::get<0>(tr)])}),  
                    LenNode(LenNodeType::EQ, {                                     
                        this->sigma[state],
                        LenNode(LenNodeType::PLUS, { LenNode(this->sigma[std::get<0>(tr)]), LenNode(1) }),
                    })
                }));
            }
            LenNode cl3(LenNodeType::OR, {  
                LenNode(LenNodeType::LEQ, {LenNode(this->sigma[state]), LenNode(0)}),
                disj_prev
            });

            phi_span.succ.push_back(LenNode(LenNodeType::AND, {
                cl1,
                cl2,
                cl3
            }));
        }
        return phi_span;
    }

    LenNode ParikhImage::compute_parikh_image()
    {
        this->gamma_init.clear();
        this->gamma_fin.clear();
        this->sigma.clear();
        this->trans.clear();

        LenNode phi_trans(LenNodeType::AND);
        TransitionStateVector succ_trans(nfa.num_of_states());
        TransitionStateVector prev_trans(nfa.num_of_states());
        for(const auto& tr : nfa.delta.transitions())
        {
            Transition tr_inst = {tr.source, tr.symbol, tr.target};
            trans.insert({tr_inst, term_manager_->mk_var(core::types::kStringSortId, "trans")});
            succ_trans[tr.source].push_back(tr_inst);
            prev_trans[tr.target].push_back(tr_inst);
            phi_trans.succ.push_back(LenNode(LenNodeType::LEQ, {LenNode(0), LenNode(trans.at(tr_inst))}));
        }

        LenNode phi_init = compute_phi_init();
        LenNode phi_fin = compute_phi_fin();
        LenNode phi_kirch = compute_phi_kirch(succ_trans, prev_trans);
        LenNode phi_span = compute_phi_span(succ_trans, prev_trans);
        return LenNode(LenNodeType::AND, {
            phi_init,
            phi_fin,
            phi_trans,
            phi_kirch,
            phi_span
        });
    }

    LenNode ParikhImageTransducer::compute_parikh_image()
    {
        LenNode parikhStruct = ParikhImage::compute_parikh_image();
        LenNode len_formula(LenNodeType::AND);

        std::vector<LenNode> sum_tapes(this->nft.levels.num_of_levels, LenNode(LenNodeType::PLUS));
        std::map<Term, std::map<mata::Symbol, std::vector<Term>>> tape_var_symbol_to_transition_vars;

        for(const auto& [trans, var] : trans)
        {

            if(std::get<1>(trans) == mata::nft::EPSILON) {
                continue;
            }
            auto srclvl = this->nft.levels[std::get<0>(trans)];
            sum_tapes[srclvl].succ.push_back(var);
            const Term& src_tape_var = tape_vars[srclvl];
            if (vars_that_need_symbol_mapping.find(src_tape_var)!=vars_that_need_symbol_mapping.end()) {
                tape_var_symbol_to_transition_vars[src_tape_var][std::get<1>(trans)].push_back(var);
            }
        }

        for(size_t i = 0; i < sum_tapes.size(); i++) {
            len_formula.succ.push_back(
            {
                LenNodeType::EQ, { this->tape_vars[i], sum_tapes[i] }
            });
        }

        for (const auto& [tape_var, symbol_to_transitions_vars] : tape_var_symbol_to_transition_vars)
        {
            for (const auto& [symbol, transition_vars] : symbol_to_transitions_vars)
            {
                LenNode transition_vars_sum{LenNodeType::PLUS};
                for (const Term& transition_var : transition_vars)
                {
                    transition_vars_sum.succ.emplace_back(transition_var);
                }
                Term tape_var_num_of_symbol = get_tape_var_for_symbol_mapping(tape_var, symbol);
                tape_var_used_symbols[tape_var].insert(symbol);
                len_formula.succ.push_back({LenNodeType::EQ, {tape_var_num_of_symbol, transition_vars_sum}});
            }
        }

        return LenNode{
            LenNodeType::AND, { parikhStruct, len_formula }
        };
    }

    LenNode ParikhImageDiseqTag::get_diseq_length(const Meta& diseq)
    {

        

        auto concat_len = [&](const std::vector<mocha::Term>& con) -> LenNode {
            LenNode sum_len(LenNodeType::PLUS);
            for(const mocha::Term& bt : con)
            {
                ca::AtomicSymbol as = ca::AtomicSymbol::create_l_symbol(bt); 
                if(this->tag_occurence_count_vars.contains(as))
                {
                    sum_len.succ.push_back(LenNode(this->tag_occurence_count_vars.at(as)));
                }
            }
            return sum_len;
        };

        return LenNode(LenNodeType::NEQ, {
            concat_len(diseq.get_left_side()),
            concat_len(diseq.get_right_side())
        });
    }

    LenNode ParikhImageDiseqTag::get_var_length(std::set<Term> vars) {
        LenNode lengths(LenNodeType::AND);

        for(Term bt : vars)
        {
            ca::AtomicSymbol as = ca::AtomicSymbol::create_l_symbol(bt); 

            if(!this->tag_occurence_count_vars.contains(as))
            {
                lengths.succ.push_back(LenNode(LenNodeType::FALSE));
            } else
            {
                Term tmp = this->tag_occurence_count_vars.at(as);
                TermManager* tm = static_cast<TermManager*>(const_cast<void*>(tmp.context()));
                lengths.succ.push_back(LenNode(LenNodeType::EQ, {
                    LenNode(tmp),
                    LenNode(bt),
                }));
            }
        }
        return lengths;
    }

    LenNode ParikhImageDiseqTag::get_all_mismatch_formula(const Meta& diseq)
    {

        LenNode mismatch(LenNodeType::OR);

        for(size_t i = 0; i < diseq.get_args(0).size(); i++) {
            for (size_t j = 0; j < diseq.get_args(1).size(); j++) {
                mismatch.succ.push_back(get_mismatch_formula(i, j, diseq));
            }
        }

        return mismatch;
    }

    LenNode ParikhImageDiseqTag::get_diseq_formula(const Meta& diseq)
    {
        LenNode parikh = compute_parikh_image();

        LenNode diseq_len = get_diseq_length(diseq);

        LenNode mismatch = get_all_mismatch_formula(diseq);

        LenNode force_new_vars_expressing_str_vars_length = get_var_length(diseq.get_set_all_args());

        LenNode diff_symbol = get_diff_symbol_formula();

        LenNode result = LenNode(LenNodeType::AND, {
            parikh,
            force_new_vars_expressing_str_vars_length,
            LenNode(LenNodeType::OR, {
                diseq_len,
                LenNode(LenNodeType::AND, {
                    mismatch,
                    diff_symbol
                })
            })
        });

        return result;
    }

    LenNode ParikhImageDiseqTag::get_formula_for_multiple_diseqs(const std::vector<Meta>& disequations) {
        this->predicates = disequations;
        init_mismatch_pos_inside_vars_per_diseq();

        LenNode parikh_image_formula = compute_parikh_image();

        

        

        LenNode all_disequations_have_samples = make_sure_every_disequation_has_symbols_sampled();

        LenNode all_register_variables_have_values = assert_register_values();

        std::set<Term> all_vars;  
        for (auto disequation : disequations)
        {
            auto left = disequation.get_left_side();
            auto right = disequation.get_right_side();
            all_vars.insert(left.begin(), left.end());
            all_vars.insert(right.begin(), right.end());
        }

        LenNode force_new_vars_expressing_str_vars_length = get_var_length(all_vars);

        LenNode all_copies_are_correct = assert_copy_transition_correctness();

        LenNode all_disequations_are_satisfied (LenNodeType::AND, {});
        for (int disequation_idx = 0; disequation_idx < static_cast<int>(disequations.size()); disequation_idx++) {
            LenNode disequation_contains_a_conflict = make_mismatch_existence_assertion_for_diseq(disequation_idx);
            LenNode disequation_sides_have_different_length = get_diseq_length(disequations.at(disequation_idx));

            LenNode either_different_lengths_or_conflict (LenNodeType::OR, {disequation_contains_a_conflict, disequation_sides_have_different_length });
            all_disequations_are_satisfied.succ.push_back(either_different_lengths_or_conflict);
        }

        LenNode resulting_formula (LenNodeType::AND,
        {
            parikh_image_formula,
            all_copies_are_correct,
            all_disequations_have_samples,
            all_register_variables_have_values,
            all_disequations_are_satisfied
        });

        return resulting_formula;
    }

    LenNode ParikhImageDiseqTag::symbol_count_formula()
    {
        this->tag_occurence_count_vars.clear();
        const std::map<Transition, Term>& trans_vars = trans;

        std::map<ca::AtomicSymbol, LenNode> sum_symb {};
        auto tm = this->term_manager_;
        for(ca::AtomicSymbol as : this->atomic_symbols)
        {
            Term tmp = tm->mk_var(core::types::kIntSortId, "symb");
            this->tag_occurence_count_vars[as]=tmp;
            sum_symb.insert( {as, LenNode(LenNodeType::PLUS)});
        }

        LenNode phi_cnt(LenNodeType::AND);
        for(const auto& [trans, var] : trans_vars)
        {

            auto symb = this->ca.alph.get_symbol(std::get<1>(trans));
            for(const ca::AtomicSymbol& as : symb)
            {
                sum_symb.at(as).succ.emplace_back(LenNode(var));
            }
        }

        
        for (const auto& [as, var] : this->tag_occurence_count_vars)
        {
            LenNode act = sum_symb.at(as);
            if(act.succ.size() > 0)
            {
                phi_cnt.succ.push_back(LenNode(LenNodeType::EQ, {
                    this->tag_occurence_count_vars.at(as),
                    act
                }));
            }
        }

        return phi_cnt;
    }

    LenNode ParikhImageDiseqTag::express_string_length_preceding_supposed_mismatch(const std::vector<Term>& predicate_side, size_t supposed_mismatch_pos) const {
        if (supposed_mismatch_pos == 0) {
            return LenNode(LenNodeType::PLUS, {LenNode(0)});  
        }

        LenNode sum_len(LenNodeType::PLUS);

        size_t last_term_pos_to_include = supposed_mismatch_pos - 1;
        size_t current_term_idx = 0;
        for (const Term& side_term : predicate_side)
        {
            if (current_term_idx > last_term_pos_to_include)
            {
                break;
            }

            ca::AtomicSymbol as = ca::AtomicSymbol::create_l_symbol(side_term); 
            sum_len.succ.push_back(LenNode(this->tag_occurence_count_vars.at(as)));
            ++current_term_idx;
        }

        return sum_len;
    }

    LenNode ParikhImageDiseqTag::count_register_stores_for_var_and_side(Term& var, int predicate_side_label) const
    {
        LenNode register_store_count (LenNodeType::PLUS);
        for (const ca::AtomicSymbol& atomic_symbol : this->atomic_symbols)
        {
            bool is_register_store = (atomic_symbol.type == ca::AtomicSymbol::TagType::REGISTER_STORE);
            bool matches_var  = (atomic_symbol.var == var);
            bool matches_side = (atomic_symbol.copy_idx == predicate_side_label);

            if (is_register_store && matches_var && matches_side)
            {
                const Term& symbol_count_var = this->tag_occurence_count_vars.at(atomic_symbol);
                register_store_count.succ.push_back(LenNode(symbol_count_var));
            }
        }
        return register_store_count;
    }

    std::pair<LenNode, LenNode> ParikhImageDiseqTag::express_mismatch_position(const std::vector<Term>& predicate_side, size_t mismatch_pos, size_t sample_order_label, const LenNode* offset_var) const {
        const Term& var = predicate_side[mismatch_pos];
        LenNode mismatch_pos_formula = express_string_length_preceding_supposed_mismatch(predicate_side, mismatch_pos);

        ca::AtomicSymbol mismatch_pos_sym = ca::AtomicSymbol::create_p_symbol(var, sample_order_label);
        auto mismatch_sym_var_it = this->tag_occurence_count_vars.find(mismatch_pos_sym);
        if (mismatch_sym_var_it == this->tag_occurence_count_vars.end()) {
            return std::make_pair(LenNode(LenNodeType::FALSE), 0);  
        }

        if (offset_var != nullptr) {
            mismatch_pos_formula.succ.push_back(*offset_var);
        }

        return std::make_pair(mismatch_pos_formula, LenNode(mismatch_sym_var_it->second));
    }

    LenNode make_guess_what_side_sees_mismatch_first(LenNode lhs_sum, LenNode lhs_mismatch_in_var, LenNode rhs_sum, LenNode rhs_mismatch_in_var, bool mismatch_pos_subsume_each_other = false) {
        LenNode mismatch_position_case_split (LenNodeType::OR, {});

        {
            LenNode lhs_sees_mismatch_sooner = lhs_sum;
            lhs_sees_mismatch_sooner.succ.push_back(lhs_mismatch_in_var);  

            LenNode rhs_sees_mismatch_later = rhs_sum;
            if (!mismatch_pos_subsume_each_other)
            {
                rhs_sees_mismatch_later.succ.push_back(lhs_mismatch_in_var);  
            }
            rhs_sees_mismatch_later.succ.push_back(rhs_mismatch_in_var);  

            LenNode branch(LenNodeType::EQ, {lhs_sees_mismatch_sooner, rhs_sees_mismatch_later});
            mismatch_position_case_split.succ.push_back(branch);
        }

        {

            
            LenNode lhs_sees_mismatch_later = lhs_sum;
            if (!mismatch_pos_subsume_each_other)
            {
                lhs_sees_mismatch_later.succ.push_back(lhs_mismatch_in_var); 
            }
            lhs_sees_mismatch_later.succ.push_back(rhs_mismatch_in_var); 

            LenNode rhs_sees_mismatch_sooner = rhs_sum;
            rhs_sees_mismatch_sooner.succ.push_back(lhs_mismatch_in_var); 

            LenNode branch(LenNodeType::EQ, {lhs_sees_mismatch_later, rhs_sees_mismatch_sooner});
            mismatch_position_case_split.succ.push_back(branch);
        }

        return mismatch_position_case_split;
    }

    LenNode ParikhImageDiseqTag::get_mismatch_formula(size_t left_mismatch_pos, size_t right_mismatch_pos, const Meta& diseq, LenNode rhs_offset)
    {

        int label_left = 1, label_right = 2;
        Term var_left  = diseq.get_args(0)[left_mismatch_pos];
        Term var_right = diseq.get_args(1)[right_mismatch_pos];

        auto left_var_order_pos  = std::find(this->ca.var_order.begin(), this->ca.var_order.end(), var_left);
        auto right_var_order_pos = std::find(this->ca.var_order.begin(), this->ca.var_order.end(), var_right);

        bool will_rhs_be_sampled_before_lhs = std::distance(this->ca.var_order.begin(), left_var_order_pos) > std::distance(this->ca.var_order.begin(), right_var_order_pos);

        if (will_rhs_be_sampled_before_lhs)
        {
            label_left  = 2;
            label_right = 1;
        }

        auto [lhs_mismatch_pos_expr, lhs_position_inside_var] = express_mismatch_position(diseq.get_args(0), left_mismatch_pos, label_left);
        if (lhs_mismatch_pos_expr.type == LenNodeType::FALSE) return lhs_mismatch_pos_expr;

        auto [rhs_mismatch_pos_expr, rhs_position_inside_var] = express_mismatch_position(diseq.get_args(1), right_mismatch_pos, label_right, &rhs_offset);
        if (rhs_mismatch_pos_expr.type == LenNodeType::FALSE) return rhs_mismatch_pos_expr;

        LenNode lhs_register_stores_cnt = count_register_stores_for_var_and_side(var_left, label_left);
        LenNode lhs_has_register_store(LenNodeType::LEQ, { 1, lhs_register_stores_cnt });

        LenNode rhs_register_stores_cnt = count_register_stores_for_var_and_side(var_right, label_right);
        LenNode rhs_has_register_store(LenNodeType::LEQ, { 1, rhs_register_stores_cnt });

        if (var_right != var_left) { 

            lhs_mismatch_pos_expr.succ.push_back(lhs_position_inside_var);
            rhs_mismatch_pos_expr.succ.push_back(rhs_position_inside_var);

            LenNode mismatch_position_is_same(LenNodeType::EQ, { lhs_mismatch_pos_expr, rhs_mismatch_pos_expr});

            return LenNode(LenNodeType::AND, {
                mismatch_position_is_same,
                lhs_has_register_store,
                rhs_has_register_store
            });
        }

        

        

        LenNode mismatch_position_case_split = make_guess_what_side_sees_mismatch_first(lhs_mismatch_pos_expr, lhs_position_inside_var,
                                                                                        rhs_mismatch_pos_expr, rhs_position_inside_var);

        return LenNode(LenNodeType::AND, {
            mismatch_position_case_split,
            lhs_has_register_store,
            rhs_has_register_store
        });
    }

    LenNode ParikhImageDiseqTag::ensure_symbol_uniqueness_using_total_sum(std::map<mata::Symbol, std::vector<LenNode>>& symbol_to_register_sample_vars) const {
        LenNode resulting_conjunction(LenNodeType::AND);
        resulting_conjunction.succ.reserve(symbol_to_register_sample_vars.size());

        for (auto [symbol, transitions_sampling_symbol] : symbol_to_register_sample_vars)
        {
            if (symbol==utils::max_char()+1) {

                continue;
            }

            LenNode total_sum(LenNodeType::PLUS, transitions_sampling_symbol);
            LenNode total_sum_bound(LenNodeType::LEQ, {total_sum, 1}); 
            resulting_conjunction.succ.push_back(total_sum_bound);
        }

        if (resulting_conjunction.succ.empty())
        {
            return LenNode(LenNodeType::TRUE);
        }

        return resulting_conjunction;
    }

    LenNode ParikhImageDiseqTag::ensure_symbol_uniqueness_using_implication(std::map<mata::Symbol, std::vector<LenNode>>& symbol_to_register_sample_vars) const {
        LenNode resulting_conjunction(LenNodeType::AND);
        for (const ca::AtomicSymbol& ats : this->atomic_symbols)
        {
            if (ats.type == ca::AtomicSymbol::TagType::REGISTER_STORE) { 

                

                std::vector<LenNode> register_store_vars_writing_same_symbol = symbol_to_register_sample_vars[ats.symbol];
                if (ats.symbol==utils::max_char()+1) {
                    register_store_vars_writing_same_symbol = { ats.var };
                }

                LenNode sum(LenNodeType::PLUS);
                for (LenNode var_node : register_store_vars_writing_same_symbol)
                {

                    ca::AtomicSymbol counterpart = ca::AtomicSymbol::create_r_symbol(var_node.get_term(), (ats.copy_idx == 1 ? char(2) : char(1)), ats.symbol);

                    auto iter = this->tag_occurence_count_vars.find(counterpart);

                    if (iter == this->tag_occurence_count_vars.end()) {
                        continue;
                    }
                    sum.succ.push_back(LenNode(iter->second));
                }

                Term atsVar = this->tag_occurence_count_vars.at(ats);
                resulting_conjunction.succ.push_back(LenNode(LenNodeType::OR, {
                    LenNode(LenNodeType::NOT, {
                        LenNode(LenNodeType::LEQ, {
                            LenNode(1),
                            LenNode(atsVar)
                        })
                    }),
                    LenNode(LenNodeType::EQ, {
                       LenNode(0),
                        LenNode(sum)
                    })
                }));
            }
        }

        return resulting_conjunction;
    }

    std::map<mata::Symbol, std::vector<LenNode>> ParikhImageDiseqTag::group_sampling_transition_vars_by_symbol() const {
        std::map<mata::Symbol, std::vector<LenNode>> sampling_transition_vars_by_symbol {};

        std::map<Transition, Term> transition_vars = this->trans;

        for (const auto& [transition, transition_var] : transition_vars)
        {
            mata::Symbol transition_symbol = std::get<1>(transition);

            const std::set<ca::AtomicSymbol>& transition_label = this->ca.alph.get_symbol(transition_symbol);

            for (const ca::AtomicSymbol& symbol_labeling_transition: transition_label)
            {
                if (symbol_labeling_transition.type != ca::AtomicSymbol::TagType::REGISTER_STORE) continue;

                sampling_transition_vars_by_symbol[symbol_labeling_transition.symbol].push_back(transition_var);
            }
        }

        return sampling_transition_vars_by_symbol;
    };

    LenNode ParikhImageDiseqTag::get_diff_symbol_formula()
    {
        std::map<mata::Symbol, std::vector<LenNode>> sampling_transition_vars_by_symbol = this->group_sampling_transition_vars_by_symbol();
        LenNode resulting_formula = ensure_symbol_uniqueness_using_total_sum(sampling_transition_vars_by_symbol);
        return resulting_formula;
    }

    LenNode ParikhImageDiseqTag::make_sure_every_disequation_has_symbols_sampled() const
    {

        

        

        std::unordered_map<std::pair<size_t, ca::AtomicSymbol::MetaSide>, std::vector<LenNode>> sampling_transitions_per_diseq_side;

        for (const auto& [transition, transition_var] : this->trans)
        {
            mata::nfa::State source_state  = std::get<0>(transition);
            mata::Symbol     symbol_handle = std::get<1>(transition);
            mata::nfa::State target_state  = std::get<2>(transition);

            size_t source_level = this->ca.metadata.levels[source_state];
            size_t target_level = this->ca.metadata.levels[target_state];

            bool is_sampling_transition = ((source_level+1) == target_level);
            if (!is_sampling_transition) continue;

            const ca::TagSet& tag_set = ca.alph.get_symbol(symbol_handle);

            std::pair<size_t, ca::AtomicSymbol::MetaSide> disequation_side;
            bool disequation_side_info_found = false;
            for (const auto& tag: tag_set)
            {
                if (tag.type == ca::AtomicSymbol::TagType::COPY_PREVIOUS || tag.type == ca::AtomicSymbol::TagType::REGISTER_STORE) {
                    disequation_side = std::make_pair(tag.predicate_idx, tag.predicate_side);
                    disequation_side_info_found = true;
                }
            }

            

            assert(disequation_side_info_found); 

            sampling_transitions_per_diseq_side[disequation_side].push_back(transition_var);
        }

        LenNode conjunction_across_all_disequations(LenNodeType::AND, {});
        for (const auto& [disequation_side, vars] : sampling_transitions_per_diseq_side)
        {
            LenNode sum (LenNodeType::PLUS, vars);
            LenNode equation_for_this_diseq_side (LenNodeType::EQ, {sum, 1});
            conjunction_across_all_disequations.succ.push_back(equation_for_this_diseq_side);
        }

        return conjunction_across_all_disequations;
    }

    LenNode ParikhImageDiseqTag::assert_register_values()
    {
        int predicate_count   = static_cast<int>(this->get_predicate_count());
        int register_count = 2*predicate_count; 
        int max_mismatch_sample = 2*predicate_count+1; 

        this->registers_in_sampling_order.clear();
        this->registers_in_sampling_order.reserve(register_count);

        for (int register_idx = 0; register_idx < register_count; register_idx++) {
            Term var = term_manager_->mk_var(core::types::kStringSortId,"reg_ord" + std::to_string(register_idx),false);
            LenNode var_node (var);
            this->registers_in_sampling_order.push_back(var_node);
        }

        this->registers_per_disequation_side.clear(); 

        for (int predicate_idx = 0; predicate_idx < predicate_count; predicate_idx++) {
            DiseqSide lhs = {predicate_idx, ca::AtomicSymbol::MetaSide::LEFT};
            DiseqSide rhs = {predicate_idx, ca::AtomicSymbol::MetaSide::RIGHT};

            Term lhs_var = term_manager_->mk_var(core::types::kStringSortId,"reg_diseq" + std::to_string(predicate_idx) + "_left",false);
            Term rhs_var = term_manager_->mk_var(core::types::kStringSortId,"reg_diseq" + std::to_string(predicate_idx) + "_right",false);

            this->registers_per_disequation_side.emplace(lhs, lhs_var);
            this->registers_per_disequation_side.emplace(rhs, rhs_var);
        }

        LenNode all_registers_have_value_conjunction (LenNodeType::AND, {});
        all_registers_have_value_conjunction.succ.reserve(register_count);

        for (int register_idx = 0; register_idx < register_count; register_idx++) {
            all_registers_have_value_conjunction.succ.push_back(LenNode(LenNodeType::AND, {}));
        }

        for (const auto& [transition, var] : this->trans)
        {
            mata::nfa::State source_state  = std::get<0>(transition);
            mata::Symbol     symbol_handle = std::get<1>(transition);
            mata::nfa::State target_state  = std::get<2>(transition);

            size_t source_level = ca.metadata.levels[source_state];
            size_t target_level = ca.metadata.levels[target_state];

            if (source_level == target_level) continue; 

            const ca::TagSet& tag_set = ca.alph.get_symbol(symbol_handle);

            ca::AtomicSymbol::TagType transition_type;
            DiseqSide diseq_side;
            int mismatch_level = -1;
            mata::Symbol sampled_symbol;

            for (const ca::AtomicSymbol& tag : tag_set)
            {
                if (tag.type == ca::AtomicSymbol::TagType::REGISTER_STORE) {
                    mismatch_level = static_cast<int>(tag.copy_idx);
                    diseq_side = {.predicate_idx = tag.predicate_idx, .side = tag.predicate_side};
                    transition_type = tag.type;
                    sampled_symbol = tag.symbol;
                }

                if (tag.type == ca::AtomicSymbol::TagType::COPY_PREVIOUS) {
                    mismatch_level = static_cast<int>(tag.copy_idx);
                    diseq_side = {.predicate_idx = tag.predicate_idx, .side = tag.predicate_side};
                    transition_type = tag.type;
                }
            }

            assert(mismatch_level >= 0);

            int mismatch_idx = mismatch_level - 1;

            LenNode& conjunction_for_this_mismatch_idx = all_registers_have_value_conjunction.succ[mismatch_idx];

            if (transition_type == ca::AtomicSymbol::TagType::COPY_PREVIOUS) {
                if (mismatch_idx == 0) {
                    std::cout << "Cannot have copy transitions from the first level - there is no register value to copy!\n";
                    assert (mismatch_idx != 0);  
                }

                

                LenNode implication_lhs (LenNodeType::LEQ, {var, 0});

                LenNode ith_register_var      = this->registers_in_sampling_order[mismatch_idx];
                LenNode previous_register_var = this->registers_in_sampling_order[mismatch_idx-1];

                LenNode diseq_side_register = this->registers_per_disequation_side.at(diseq_side);

                LenNode set_ith_register        (LenNodeType::EQ, {ith_register_var,    previous_register_var});
                LenNode set_diseq_side_register (LenNodeType::EQ, {diseq_side_register, previous_register_var});

                LenNode implication_rhs (LenNodeType::AND, {set_ith_register, set_diseq_side_register});
                LenNode disjunction_equiv_to_implication (LenNodeType::OR, {implication_lhs, implication_rhs});

                conjunction_for_this_mismatch_idx.succ.push_back(disjunction_equiv_to_implication);
                continue;
            }

            if (transition_type == ca::AtomicSymbol::TagType::REGISTER_STORE) {

                

                LenNode implication_lhs (LenNodeType::LEQ, {var, 0});

                LenNode ith_register_var    = this->registers_in_sampling_order[mismatch_idx];
                LenNode diseq_side_register = this->registers_per_disequation_side.at(diseq_side);

                LenNode sampled_symbol_node (sampled_symbol);

                LenNode set_ith_register        (LenNodeType::EQ, {ith_register_var,    sampled_symbol_node});
                LenNode set_diseq_side_register (LenNodeType::EQ, {diseq_side_register, sampled_symbol_node});

                LenNode implication_rhs (LenNodeType::AND, {set_ith_register, set_diseq_side_register});
                LenNode disjunction_equiv_to_implication (LenNodeType::OR, {implication_lhs, implication_rhs});

                conjunction_for_this_mismatch_idx.succ.push_back(disjunction_equiv_to_implication);
                continue;
            }
        }

        return all_registers_have_value_conjunction;
    }

    LenNode ParikhImageDiseqTag::make_formula_binding_mismatch_pos_with_implications(LenNode var_to_restrict, const std::vector<std::vector<LenNode>>& control_vars_per_level, const Term& var_containing_mismatch) const {
        std::vector<const Term*> mismatch_pos_transition_vars (2*this->get_predicate_count());

        for (const auto& [tag, tag_count_var] : this->tag_occurence_count_vars)
        {
            if (tag.type != ca::AtomicSymbol::TagType::MISMATCH_POS) continue;
            if (tag.var != var_containing_mismatch) continue;
            size_t target_level = tag.copy_idx - 1;
            mismatch_pos_transition_vars[target_level] = &tag_count_var;
        }

        LenNode conjunction_of_implications (LenNodeType::AND);

        for (size_t level_idx = 0; level_idx < control_vars_per_level.size(); level_idx++) {
            const std::vector<LenNode>& control_var_for_this_level = control_vars_per_level[level_idx];
            LenNode sum_of_control_vars (LenNodeType::PLUS, control_var_for_this_level);

            
            LenNode negated_antecedent (LenNodeType::LEQ, {sum_of_control_vars, 0});

            LenNode sum_of_pos_tags (LenNodeType::PLUS);
            for (size_t pos_tag_level_idx = 0; pos_tag_level_idx <= level_idx; pos_tag_level_idx++) {
                const Term* pos_tag_occurrence_count = mismatch_pos_transition_vars[pos_tag_level_idx];
                assert(pos_tag_occurrence_count != nullptr);
                sum_of_pos_tags.succ.push_back(*pos_tag_occurrence_count);
            }

            LenNode consequent (LenNodeType::EQ, {var_to_restrict, sum_of_pos_tags});

            
            LenNode implication (LenNodeType::OR, {negated_antecedent, consequent});
            conjunction_of_implications.succ.push_back(implication);
        }

        return conjunction_of_implications;
    }

    void ParikhImageDiseqTag::init_mismatch_pos_inside_vars_per_diseq()
    {
        for (size_t predicate_idx = 0; predicate_idx < this->get_predicate_count(); predicate_idx++) {
            Term lhs_mismatch_pos_var = term_manager_->mk_var(core::types::kStringSortId,"mismatch_pos_" + std::to_string(predicate_idx) + "_L",false);
            Term rhs_mismatch_pos_var = term_manager_->mk_var(core::types::kStringSortId,"mismatch_pos_" + std::to_string(predicate_idx) + "_R",false);

            this->mismatch_pos_inside_vars_per_diseq.emplace(predicate_idx, std::make_pair(lhs_mismatch_pos_var, rhs_mismatch_pos_var));
        }
    }

    LenNode ParikhImageDiseqTag::make_mismatch_pos_vars_assertion(int predicate_idx, const Term& left_var, const Term& right_var) const
    {

        std::vector<std::vector<LenNode>> control_vars_per_level_for_lhs, control_vars_per_level_for_rhs;
        control_vars_per_level_for_lhs.resize(2*this->get_predicate_count());
        control_vars_per_level_for_rhs.resize(2*this->get_predicate_count());

        for (const auto& [tag, tag_occurrence_count] : this->tag_occurence_count_vars)
        {
            if (!tag.is_mutating_registers())       continue;
            if (tag.predicate_idx != predicate_idx) continue;

            size_t control_level = tag.copy_idx - 1;
            if (tag.predicate_side == ca::AtomicSymbol::MetaSide::LEFT) {
                control_vars_per_level_for_lhs[control_level].push_back(tag_occurrence_count);
            } else
            {
                control_vars_per_level_for_rhs[control_level].push_back(tag_occurrence_count);
            }
        }

        const auto& predicate_mismatch_var_pair = this->mismatch_pos_inside_vars_per_diseq.at(predicate_idx);
        const Term& lhs_mismatch_pos_var = predicate_mismatch_var_pair.first;
        const Term& rhs_mismatch_pos_var = predicate_mismatch_var_pair.second;

        LenNode lhs_mismatch_pos_val_formula = make_formula_binding_mismatch_pos_with_implications(lhs_mismatch_pos_var, control_vars_per_level_for_lhs, left_var);
        LenNode rhs_mismatch_pos_val_formula = make_formula_binding_mismatch_pos_with_implications(rhs_mismatch_pos_var, control_vars_per_level_for_rhs, right_var);

        LenNode result (LenNodeType::AND, {lhs_mismatch_pos_val_formula, rhs_mismatch_pos_val_formula});

        return result;
    }

    std::vector<std::vector<LenNode>> ParikhImageDiseqTag::collect_sampling_transisions_for_diseq_and_var(const Term& var, int diseq_idx, ca::AtomicSymbol::MetaSide side) const {
        std::vector<std::vector<LenNode>> sampling_transitions_per_automaton_level;
        sampling_transitions_per_automaton_level.resize(2*this->get_predicate_count());

        for (const auto& [tag, tag_var] : this->tag_occurence_count_vars)
        {
            if (!tag.is_mutating_registers()) continue;

            if (tag.var != var || tag.predicate_idx != diseq_idx || tag.predicate_side != side) {
                continue;
            }

            sampling_transitions_per_automaton_level[tag.copy_idx - 1].push_back(tag_var);
        }

        return sampling_transitions_per_automaton_level;
    }

    LenNode make_register_contents_differ_formula(const std::map<DiseqSide, LenNode>& register_contents_vars, int predicate_idx) {
        DiseqSide lhs = {.predicate_idx = static_cast<int>(predicate_idx), .side = ca::AtomicSymbol::MetaSide::LEFT};
        LenNode lhs_symbol = register_contents_vars.at(lhs);

        DiseqSide rhs = {.predicate_idx = static_cast<int>(predicate_idx), .side = ca::AtomicSymbol::MetaSide::RIGHT};
        LenNode rhs_symbol = register_contents_vars.at(rhs);

        mata::Symbol dummy_symbol = utils::max_char()+1;
        LenNode lhs_symbol_is_dummy (LenNodeType::EQ, {lhs_symbol, static_cast<int>(dummy_symbol)});
        LenNode rhs_symbol_is_dummy (LenNodeType::EQ, {rhs_symbol, static_cast<int>(dummy_symbol)});

        LenNode symbols_differ (LenNodeType::NEQ, {lhs_symbol, rhs_symbol});

        LenNode symbols_must_differ_if_not_dummy (LenNodeType::OR,
        {
            lhs_symbol_is_dummy,
            rhs_symbol_is_dummy,
            symbols_differ
        });

        return symbols_must_differ_if_not_dummy;
    }

    LenNode assert_one_of_the_transitions_taken(const std::vector<std::vector<LenNode>>& transitions) {
        LenNode sum_of_all_transitions (LenNodeType::PLUS, {});

        for (auto& transition_list : transitions)
        {
            for (auto& var : transition_list)
            {
                sum_of_all_transitions.succ.push_back(var);
            }
        }

        return LenNode(LenNodeType::LT, {0, sum_of_all_transitions});
    }

    struct SamplingTransitionLists
    {
        std::vector<LenNode> register_stores;
        std::vector<LenNode> copies;
    };

    LenNode ParikhImageDiseqTag::assert_copy_transition_correctness() const
    {
        std::map<Term, std::vector<SamplingTransitionLists>> sampling_transitions_grouped_by_var;
        std::map<Term, std::vector<const Term*>> var_to_mismatch_pos_tag_counts;

        std::set<Term> all_vars;
        for (auto& diseq : this->predicates)
        {
            all_vars.insert(diseq.get_args(0).begin(), diseq.get_args(0).end());
            all_vars.insert(diseq.get_args(1).begin(), diseq.get_args(1).end());
        }

        for (const Term& var : all_vars)
        {
            sampling_transitions_grouped_by_var[var].resize(2*get_predicate_count());
            var_to_mismatch_pos_tag_counts[var].resize(2*get_predicate_count());
        }

        for (const auto& [tag, tag_var] : tag_occurence_count_vars)
        {

            if (tag.type == ca::AtomicSymbol::TagType::MISMATCH_POS) {
                var_to_mismatch_pos_tag_counts.at(tag.var)[tag.copy_idx-1] = &tag_var;
                continue;
            }

            if (!tag.is_mutating_registers()) continue;

            std::vector<SamplingTransitionLists>& transitions_for_this_var = sampling_transitions_grouped_by_var.at(tag.var);
            SamplingTransitionLists& this_level_transitions = transitions_for_this_var[tag.copy_idx-1];

            if (tag.type == ca::AtomicSymbol::TagType::REGISTER_STORE) {
                this_level_transitions.register_stores.push_back(tag_var);
            }

            if (tag.type == ca::AtomicSymbol::TagType::COPY_PREVIOUS) {
                this_level_transitions.copies.push_back(tag_var);
            }
        }

        LenNode copies_copy_register_values_from_the_sampled_var (LenNodeType::AND, {});  
        for (const auto& [var, sampling_transitions] : sampling_transitions_grouped_by_var)
        {
            LenNode copies_for_this_var_are_correct (LenNodeType::AND, {});

            for (size_t transition_level = 1; transition_level < sampling_transitions.size(); transition_level++) {
                const SamplingTransitionLists& previous_level = sampling_transitions[transition_level-1];
                const SamplingTransitionLists& current_level  = sampling_transitions[transition_level];

                LenNode sum_of_sampling_for_previous_level (LenNodeType::PLUS, previous_level.copies);
                for (auto& register_store : previous_level.register_stores)
                {
                   sum_of_sampling_for_previous_level.succ.push_back(register_store);
                }
                LenNode previous_level_has_no_value_to_copy (LenNodeType::NEQ, {sum_of_sampling_for_previous_level, 0}); 

                LenNode sum_of_copies_for_current_level (LenNodeType::PLUS, current_level.copies);
                LenNode current_level_performs_no_copies (LenNodeType::EQ, {sum_of_copies_for_current_level, 0});

                LenNode asserting_implication (LenNodeType::OR, {previous_level_has_no_value_to_copy, current_level_performs_no_copies});

                copies_for_this_var_are_correct.succ.push_back(asserting_implication);
            }
            copies_copy_register_values_from_the_sampled_var.succ.push_back(copies_for_this_var_are_correct);
        }

        LenNode cannot_take_normal_transitions_before_copying (LenNodeType::AND, {});
        for (const auto& [var, sampling_transitions] : sampling_transitions_grouped_by_var)
        {
            for (size_t level = 1; level < sampling_transitions.size(); level++) {
                const SamplingTransitionLists& level_mutating_transitions = sampling_transitions[level];

                LenNode sum_of_copies_from_this_level (LenNodeType::PLUS, level_mutating_transitions.copies);
                LenNode this_level_did_a_copy (LenNodeType::LEQ, {sum_of_copies_from_this_level, 0}); 

                const Term* transitions_at_this_level_var = var_to_mismatch_pos_tag_counts.at(var).at(level);
                LenNode tranistions_at_this_level_node (*transitions_at_this_level_var);
                LenNode no_ordinary_transitions_at_this_level (LenNodeType::EQ, {tranistions_at_this_level_node, 0});

                LenNode asserting_implication (LenNodeType::OR, {this_level_did_a_copy, no_ordinary_transitions_at_this_level});

                cannot_take_normal_transitions_before_copying.succ.push_back(asserting_implication);
            }
        }

        LenNode result (LenNodeType::AND, {copies_copy_register_values_from_the_sampled_var, cannot_take_normal_transitions_before_copying});
        return result;
    }

    LenNode ParikhImageDiseqTag::make_mismatch_existence_assertion_for_diseq(size_t predicate_idx) const
    {
        const Meta& disequation = this->predicates[predicate_idx];

        LenNode disjunction_across_all_var_pairs(LenNodeType::OR, {});

        for (size_t left_variable_idx = 0; left_variable_idx < disequation.get_args(0).size(); left_variable_idx++) {
            for (size_t right_variable_idx = 0; right_variable_idx < disequation.get_right_side().size(); right_variable_idx++) {

                LenNode lhs_mismatch_pos_sum = express_string_length_preceding_supposed_mismatch(disequation.get_args(0), left_variable_idx);
                LenNode rhs_mismatch_pos_sum = express_string_length_preceding_supposed_mismatch(disequation.get_right_side(), right_variable_idx);

                const Term& left_var  = disequation.get_args(0).at(left_variable_idx);
                const Term& right_var = disequation.get_right_side().at(right_variable_idx);

                const auto& [left_mismatch_pos_var, right_mismatch_pos_var] = this->mismatch_pos_inside_vars_per_diseq.at(predicate_idx);

                auto sampling_transitions_for_left_var = collect_sampling_transisions_for_diseq_and_var(left_var, predicate_idx, ca::AtomicSymbol::MetaSide::LEFT);
                LenNode left_mismatch_pos_is_correct = make_formula_binding_mismatch_pos_with_implications(left_mismatch_pos_var, sampling_transitions_for_left_var, left_var);

                auto sampling_transitions_for_right_var = collect_sampling_transisions_for_diseq_and_var(right_var, predicate_idx, ca::AtomicSymbol::MetaSide::RIGHT);
                LenNode right_mismatch_pos_is_correct = make_formula_binding_mismatch_pos_with_implications(right_mismatch_pos_var, sampling_transitions_for_right_var, right_var);

                LenNode symbols_differ = make_register_contents_differ_formula(this->registers_per_disequation_side, static_cast<int>(predicate_idx));

                LenNode mismatch_seen_in_lhs_var = assert_one_of_the_transitions_taken(sampling_transitions_for_left_var);
                LenNode mismatch_seen_in_rhs_var = assert_one_of_the_transitions_taken(sampling_transitions_for_right_var);

                LenNode mismatch_pos_equal_and_registers_differ (LenNodeType::AND,
                {
                    symbols_differ,           
                    mismatch_seen_in_lhs_var, 
                    mismatch_seen_in_rhs_var, 
                    left_mismatch_pos_is_correct, 
                    right_mismatch_pos_is_correct 
                });

                if (left_var != right_var) {

                    lhs_mismatch_pos_sum.succ.push_back(left_mismatch_pos_var);
                    rhs_mismatch_pos_sum.succ.push_back(right_mismatch_pos_var);

                    LenNode mismatch_positions_equal (LenNodeType::EQ, {lhs_mismatch_pos_sum, rhs_mismatch_pos_sum});

                    mismatch_pos_equal_and_registers_differ.succ.push_back(mismatch_positions_equal);
                    disjunction_across_all_var_pairs.succ.push_back(mismatch_pos_equal_and_registers_differ);
                } else
                {

                    LenNode mismatch_guess = make_guess_what_side_sees_mismatch_first(lhs_mismatch_pos_sum, left_mismatch_pos_var,
                                                                                      rhs_mismatch_pos_sum, right_mismatch_pos_var,
                                                                                      true);

                    mismatch_pos_equal_and_registers_differ.succ.push_back(mismatch_guess);
                    disjunction_across_all_var_pairs.succ.push_back(mismatch_pos_equal_and_registers_differ);
                }
            }
        }

        return disjunction_across_all_var_pairs;
    }

    LenNode ParikhImageNotContTag::get_nt_all_mismatch_formula(const Meta& not_cont)
    {
        LenNode mismatch(LenNodeType::OR);
        for(size_t i = 0; i < not_cont.get_haystack().size(); i++) {
            for (size_t j = 0; j < not_cont.get_needle().size(); j++) {
                mismatch.succ.push_back(get_mismatch_formula(i, j, not_cont, this->offset_var));
            }
        }
        return mismatch;
    }

    LenNode ParikhImageNotContTag::mk_rhs_longer_than_lhs_formula(const Meta& not_contains)
    {

        std::unordered_map<Term, int> lhs_var_occurence_occurence_diff;

        for (const Term& term: not_contains.get_haystack())
        {
            auto [old_map_entry, did_emplace_happen] = lhs_var_occurence_occurence_diff.emplace(term, 1);
            if (!did_emplace_happen)
            {
                old_map_entry->second += 1;
            }
        }

        for (const Term& term: not_contains.get_needle())
        {
            auto [old_map_entry, did_emplace_happen] = lhs_var_occurence_occurence_diff.emplace(term, -1);
            if (!did_emplace_happen)
            {
                old_map_entry->second -= 1;
            }
        }

        std::vector<LenNode> len_diff_expr;
        len_diff_expr.reserve(lhs_var_occurence_occurence_diff.size());  

        for (const auto& [var, var_occurence_diff] : lhs_var_occurence_occurence_diff)
        {
            len_diff_expr.push_back(LenNode(LenNodeType::TIMES, {LenNode(var_occurence_diff), var}));
        }

        LenNode len_diff_node = LenNode(LenNodeType::PLUS, len_diff_expr);
        LenNode rhs_longer_than_lhs =  LenNode(LenNodeType::LT, {len_diff_node, LenNode(this->offset_var)});

        return rhs_longer_than_lhs;
    }

    mata::nfa::State ParikhImageNotContTag::map_copy_state_into_its_origin(const mata::nfa::State state) const
    {
        return ca.metadata.where_is_state_copied_from[state];
    }

    std::unordered_map<StatePair, std::vector<LenNode>> ParikhImageNotContTag::group_isomorphic_transitions_across_copies(const std::map<Transition, Term>& parikh_image) const {
        std::unordered_map<StatePair, std::vector<LenNode>> isomorphic_transitions;

        for (auto& [transition, transition_var]: parikh_image)
        {
            size_t source_state = this->map_copy_state_into_its_origin(std::get<0>(transition));
            size_t target_state = this->map_copy_state_into_its_origin(std::get<2>(transition));

            StatePair state_pair = {source_state, target_state};
            std::vector<LenNode>& isomorphic_transition_vars = isomorphic_transitions[state_pair];
            isomorphic_transition_vars.push_back(transition_var);
        }

        return isomorphic_transitions;
    }

    LenNode ParikhImageNotContTag::mk_parikh_images_encode_same_word_formula(const std::map<Transition, Term>& parikh_image, const std::map<Transition, Term>& other_image) const {
        std::unordered_map<StatePair, std::vector<LenNode>> isomorphic_transitions = group_isomorphic_transitions_across_copies(parikh_image);
        std::unordered_map<StatePair, std::vector<LenNode>> other_isomorphic_transitions = group_isomorphic_transitions_across_copies(other_image);

        assert (isomorphic_transitions.size() == other_isomorphic_transitions.size()); 

        std::vector<LenNode> resulting_conjunction_atoms;

        for (auto& [state_pair, transition_vars] : isomorphic_transitions)
        {
            auto other_transition_vars_bucket = other_isomorphic_transitions.find(state_pair);

            assert (other_transition_vars_bucket != other_isomorphic_transitions.end());

            std::vector<LenNode>& other_transition_vars = other_transition_vars_bucket->second;

            LenNode lhs_vars = LenNode(LenNodeType::PLUS, transition_vars);
            LenNode rhs_vars = LenNode(LenNodeType::PLUS, other_transition_vars);
            LenNode equality = LenNode(LenNodeType::EQ, {lhs_vars, rhs_vars});

            resulting_conjunction_atoms.push_back(equality);
        }

        return LenNode(LenNodeType::AND, resulting_conjunction_atoms);
    }

    LenNode ParikhImageNotContTag::existentially_quantify_all_parikh_vars(LenNode& formula)
    {
        for (auto& [transition, transition_var] : this->trans)
        {
            formula = LenNode(LenNodeType::EXISTS,
                              {transition_var, formula});
        }

        for (auto& var : this->gamma_init)
        {
            formula = LenNode(LenNodeType::EXISTS,
                              {var, formula});
        }

        for (auto& var : this->gamma_fin)
        {
            formula = LenNode(LenNodeType::EXISTS,
                              {var, formula});
        }

        for (auto& var : this->sigma)
        {
            formula = LenNode(LenNodeType::EXISTS,
                              {var, formula});
        }

        for (auto& [tag, tag_var] : this->tag_occurence_count_vars)
        {
            formula = LenNode(LenNodeType::EXISTS,
                              {tag_var, formula});
        }

        return formula;
    }

    LenNode ParikhImageNotContTag::get_not_cont_formula(const Meta& not_contains)
    {
        LenNode top_level_parikh = compute_parikh_image();
        std::map<Transition, Term> top_level_parikh_vars = this->trans;

        LenNode second_level_parikh = compute_parikh_image(); 
        std::map<Transition, Term> second_level_parikh_vars = this->trans;

        LenNode rhs_with_offset_longer_than_lhs = mk_rhs_longer_than_lhs_formula(not_contains);

        LenNode mismatch = get_nt_all_mismatch_formula(not_contains);

        LenNode var_lengths_from_tag_count_formula = get_var_length(not_contains.get_set_all_args());

        LenNode diff_symbol = get_diff_symbol_formula();

        LenNode parikh_images_agree = mk_parikh_images_encode_same_word_formula(top_level_parikh_vars, second_level_parikh_vars);

        LenNode parikh_contains_conflict_for_offset(
            LenNodeType::OR, {
            rhs_with_offset_longer_than_lhs,
            LenNode(LenNodeType::AND, {
                mismatch,
                diff_symbol
            })}
        );

        LenNode exist_alternative_parikh_with_conflict(
            LenNodeType::AND, {
                second_level_parikh,
                parikh_images_agree,
                parikh_contains_conflict_for_offset
            }
        );
        exist_alternative_parikh_with_conflict = existentially_quantify_all_parikh_vars(exist_alternative_parikh_with_conflict);

        LenNode formula = LenNode(LenNodeType::AND, {
            top_level_parikh,
            var_lengths_from_tag_count_formula,
            LenNode(LenNodeType::FORALL, {
                this->offset_var,
                LenNode( 
                    LenNodeType::OR,
                    {
                        LenNode(LenNodeType::LT, {LenNode(this->offset_var), 0}),
                        exist_alternative_parikh_with_conflict
                    }
                )
            }),
        });
        return formula;
    }

    LenNode ParikhImageNotContTag::get_offset_var() const
    {
        return this->offset_var;
    }

}