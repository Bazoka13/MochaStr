#include "memb_checker.h"

#include <algorithm>
#include <queue>
#include <unordered_set>
#include <set>
#include <ctime>
#include <iostream>

using namespace mata::nfa;
using namespace mata::nfa::algorithms;
using namespace mata;
using namespace mata::nft;
using namespace mata::applications;
using namespace mata::applications::strings;

namespace mocha::theories::strings {

   int memb_checker::preprocess(bool underapprox){
        for(auto cst: cm_->membership_todo_){
            Term str = cst.args[0].term,re = cst.args[1].term;
            bool is_neg = cst.negative;
            memberships_mapper_[str].emplace_back(is_neg,re);
        }
        for(auto cst:cm_->str_eq_todo_){
            Term lhs = cst.args[0].term, rhs = cst.args[1].term;
            if(term_is_variable(rhs))std::swap(lhs,rhs);
            memberships_mapper_[lhs].emplace_back(false,rhs);
        }
        for(auto cst:cm_->str_diseq_todo_){
            Term lhs = cst.args[0].term, rhs = cst.args[1].term;
            if(term_is_variable(rhs))std::swap(lhs,rhs);
            memberships_mapper_[lhs].emplace_back(true,rhs);
        }
        return 10;
    }

    int memb_checker::check(core::theories::theory_conflict& out_conflict){
        start_check_timer();
        for(auto& pair:memberships_mapper_){
            if (should_abort_check()) {
                return 30;
            }
            Term str = pair.first;
            auto membs = pair.second;
            // auto evaluate = [&](const Term& term)-> int{
            //     int score = 0;
            //     std::stack<Term> to_check;
            //     to_check.push(term);
            //     while(!to_check.empty()){
            //         Term curr = to_check.top();
            //         to_check.pop();
            //         if(term_kind(curr) == Kind::RE_LOOP){
            //             score += 1;
            //             if(term_is_literal(term_children(curr)[1])){
            //                 score+=static_cast<int>(term_int_value(term_children(curr)[1]));
            //             }
            //         }
            //         auto children = term_children(curr);
            //         for(auto c: children){
            //             to_check.push(c);
            //         }
            //     }
            //     return score;
            // };
            
            std::vector<Term> pos_re, neg_re;

            //mochata: AlphabetPtr alphabet = std::make_shared<ExplicitAlphabet>();
            // EnumAlphabet* alphabet = new EnumAlphabet();
            // std::cout<<"Processing string variable: "<<term_to_string(str)<<"\n";
           
            for(auto m: membs){
                // mw_->build_alphabet(m.re,alphabet);
                if(m.is_neg){
                    neg_re.push_back(m.re);
                }else{
                    pos_re.push_back(m.re);
                }
            }
            // std::cout<<alphabet->get_number_of_symbols()<<"\n";
            // for(auto i:alphabet->get_alphabet_symbols()){
            //     std::cout<<i<<" ";
            // }
            // std::cout<<"\n";
            //todo: looks like sort is harmful
            // std::sort(pos_re.begin(), pos_re.end(), [&](const Term& a, const Term& b){
            //     return evaluate(a) < evaluate(b);
            // });
            // std::sort(neg_re.begin(), neg_re.end(), [&](const Term& a, const Term& b){
            //     return evaluate(a) < evaluate(b);
            // });
            // mw_->insert_dummy(alphabet);
            //mochata: NFA lhs = nfa_epsilon(alphabet);
            //mochata: auto start_state = *lhs.initial_states().begin();
            Nfa lhs = create_empty_string_nfa(); lhs.alphabet=alphabet;
            auto start_state = *lhs.initial.begin();
            //mochata:for(const auto& sym: alphabet->get_symbols()){
            //     lhs.add_transition(start_state, sym, start_state);
            // }
            for(const auto& sym: alphabet->get_alphabet_symbols()){
                lhs.delta.add(start_state, sym, start_state);
            }

            if(pos_re.empty()){
                // todo: check optimization, if we only have regex and alphabet is not full and no all in neg_re, then satisfied
                bool full_alph = false;
                if(alphabet->get_alphabet_symbols().contains(utils::max_char()+1)){
                    if(alphabet->get_number_of_symbols()==utils::max_char()+2){
                        full_alph = true;
                    }
                }else if(alphabet->get_number_of_symbols()==utils::max_char()+1){
                    full_alph = true;
                }
                if(!full_alph){
                    bool all_in_neg = false;
                    //todo: simply check now
                    std::stack<Term> to_check;
                    for(auto re: neg_re){
                        to_check.push(re);
                    }
                    while(!to_check.empty()){
                        Term curr = to_check.top();
                        to_check.pop();
                        if(term_kind(curr) == Kind::RE_ALL|| term_kind(curr) == Kind::RE_ALLCHAR){
                            all_in_neg = true;
                            break;
                        }
                        auto children = term_children(curr);
                        for(auto c: children){
                            to_check.push(c);
                        }
                    }
                    if(!all_in_neg){
                        return 10;
                    }
                }
            }

            bool first = true;
            for (auto& reg : pos_re) {
                if (should_abort_check()) {
                    return 30;
                }

           
                //mochata: Nfa tmp_nfa(alphabet);
                Nfa tmp_nfa = create_empty_string_nfa(); tmp_nfa.alphabet=alphabet;
                // std::cout<<"Building NFA for positive regex: "<<term_to_string(reg)<<"\n";
                mw_->build_nfa(reg, tmp_nfa, alphabet, false, false);
                tmp_nfa= tmp_nfa.trim();
                // std::cout<<"Building NFA for positive regex: "<<term_to_string(reg)<<"\n";
                // std::cout<<tmp_nfa.print_to_dot()<<"\n";
                //mochata: lhs = nfa_intersection(lhs,tmp_nfa);
                lhs = intersection(lhs,tmp_nfa).trim();
                // lhs = determinize(lhs);
                // std::cout<<"After intersection, NFA is: \n";
                // std::cout<<lhs.print_to_dot()<<"\n";
                //mochata: if (!first  && lhs.state_count() < mw_->RED_BOUND){
                //     lhs = mata::nfa::reduce(lhs);
                // }
                if (!first  && lhs.num_of_states() < mw_->RED_BOUND){
                    lhs = mata::nfa::reduce(lhs.trim());
                }
                first = false;
                if(lhs.is_lang_empty()) return 20;
                // if(is_empty(determinize(lhs))){
                //     return 20;
                // }
            }
            first = true;
            // lhs = determinize(lhs);
            // NFA rhs = nfa_empty(alphabet);
            Nfa rhs = create_empty_string_nfa(); rhs.alphabet=alphabet;
            for(auto&reg :neg_re){
                if (should_abort_check()) {
                    return 30;
                }
                // NFA tmp_nfa2(alphabet);
                Nfa tmp_nfa2 = create_empty_string_nfa(); tmp_nfa2.alphabet=alphabet;
                mw_->build_nfa(reg, tmp_nfa2, alphabet, false, false);
                tmp_nfa2 = tmp_nfa2.trim();
                // rhs = nfa_union(tmp_nfa2,rhs); 
                rhs.unite_nondet_with(tmp_nfa2);
                if(first) rhs = tmp_nfa2;
                if (!first  && rhs.num_of_states() < mw_->RED_BOUND){
                    rhs = reduce(rhs.trim());
                }
                first = false;  
                if (is_included_antichains(lhs, rhs, nullptr, nullptr)) {
                    return 20;
                }
                // if(is_subset(lhs,determinize(rhs))){
                //     return 20;
                // }
            }
        }
        return 10;
    }

    void memb_checker::init_computation(){
    }
} // namespace mocha::theories::strings
