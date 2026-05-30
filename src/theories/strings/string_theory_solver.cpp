#include "string_theory_solver.h"

#include "arrangement_graph.h"
#include "length_manager.h"
#include "mocha/theories/strings/string_constraint.h"
#include "constraint_manager.h"
#include "inclusion_graph.h"
#include "mocha/preprocessing/assertions.h"
#include "mocha/preprocessing/preprocessor.h"
#include "mocha/preprocessing/rewriter/th_rewriter.h"


#include "mocha/utils/cvc5_wrapper.h"
#include "checker/nielsen_checker.h"
#include "checker/memb_checker.h"
#include "checker/stabilization_checker.h"
#include "checker/length_unary_checker.h"
#include "checker/diseq_checker.h"
#include "checker/length_checker.h"
#include "mocha/theories/strings/mata_wrapper.h"
#include "mocha/theories/strings/string_utils.h"


#include "utils/trace/trace.h"

#include <iostream>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <tuple>
#include <unordered_set>

using TermManager = mocha::core::term::TermManager;
using Assertions = mocha::preprocessing::Assertions;

using namespace mata::nfa;
using namespace mata::nft;
using namespace mata::applications::strings;
using namespace mata::nfa::algorithms;
using namespace mata::nft::algorithms;

using ArithTheoryRewriter = mocha::theories::arith::ArithTheoryRewriter;

namespace mocha::theories::strings {

class string_theory_solver::impl {
public:
    struct ProcedureConfig {
        std::uint64_t membership_timeout_ms{1200000};
        std::uint64_t unary_timeout_ms{1200000};
        std::uint64_t nielsen_timeout_ms{1200000};
        std::uint64_t length_timeout_ms{1200000};
        std::uint64_t underapprox_timeout_ms{1200000};
        std::uint64_t stabilization_timeout_ms{1200000};
        
    };

    struct ProcedureController {
        ProcedureConfig config{};
        bool enable_membership{true};
        bool enable_unary{true};
        bool enable_diseq{true};
        bool enable_nielsen{true};
        bool enable_length{true};
        bool enable_under{true};
        bool enable_stabilization{true};
        std::set<int> acceptable_results{10,20,30}; 
    };

    impl(){
        arrangement_graph_ = new arrangement_graph();
        lm_ = new length_manager();
        cm_ = new constraint_manager(lm_);
        string_utils_ = std::make_unique<stringUtils>();
        // mw_ = mochata_wrapper::ptr();
        mw_ = mata_wrapper::ptr();
        propagation_count_ = 0;
        conflict_count_ = 0;

        if (const char* timeout_env = std::getenv("MOCHA_CHECK_TIMEOUT_MS"); timeout_env != nullptr) {
            char* end_ptr = nullptr;
            const auto parsed = std::strtoull(timeout_env, &end_ptr, 10);
            if (end_ptr != timeout_env && *end_ptr == '\0') {
                const auto timeout_ms = static_cast<std::uint64_t>(parsed);
                procedure_config_.membership_timeout_ms = timeout_ms;
                procedure_config_.unary_timeout_ms = timeout_ms;
                procedure_config_.nielsen_timeout_ms = timeout_ms;
                procedure_config_.stabilization_timeout_ms = timeout_ms;
            }
        }
    }

    
    arrangement_graph* arrangement_graph_;
    length_manager* lm_;
    constraint_manager* cm_;
    bool already_pre_check=false;
    EnumAlphabet* relevant_symbols;
    std::unique_ptr<stringUtils> string_utils_;
    std::unordered_set<int> core_literals_;
    std::unordered_set<int> ignore_literals_;
    std::unordered_set<int> tmp_lits;
    // mochata_wrapper* mw_;
    mata_wrapper* mw_;
    
    std::unordered_map<core::theories::literal_id, mocha::Term> literal_to_term_;  // Store Term objects
    core::sat::cnf_container* cnf_container_{nullptr};

    std::unordered_set<Term> built_terms_;
    std::unordered_set<int> ignore_terms_;

    size_t propagation_count_;
    size_t conflict_count_;

    void set_literal_mapping(const std::unordered_map<core::theories::literal_id, mocha::Term>& lit_to_term) {
        literal_to_term_ = lit_to_term;
        utils::Trace("str") << "StringTheorySolver: Set literal to term mapping with "
                            << literal_to_term_.size() << " entries.\n";
    }
    void set_cnf_container(core::sat::cnf_container* c_container){
        cnf_container_ = c_container;
        lm_->set_cnf_container(c_container);
    }

    bool is_theory_term(mocha::Term term) const {
        if (!term.valid()) {
            return false;
        }
        return term_theory(term) == TermTheory::String;
    }
    

    void pre_check_print(){
        std::cout << "Check string theory consistency for:\n";
        // add control
        std::cout << "str_eq ("<< cm_->str_eq_todo_.size() << "):\n";
        for(auto cst: cm_->str_eq_todo_){
            std::cout << term_to_string(cst.args[0].term) << " == " << term_to_string(cst.args[1].term) << "\n";
        }
        std::cout << "str_diseq ("<< cm_->str_diseq_todo_.size() << "):\n";
        for(auto cst: cm_->str_diseq_todo_){
            std::cout << term_to_string(cst.args[0].term) << " != " << term_to_string(cst.args[1].term) << "\n";
        }
        std::cout << "reglan_eq ("<< cm_->reglan_eq_todo_.size() << "):\n";
        for(auto cst: cm_->reglan_eq_todo_){
            std::cout << term_to_string(cst.args[0].term) << " == " << term_to_string(cst.args[1].term) << "\n";
        }
        std::cout << "reglan_diseq ("<< cm_->reglan_diseq_todo_.size() << "):\n";
        for(auto cst: cm_->reglan_diseq_todo_){
            std::cout << term_to_string(cst.args[0].term) << " != " << term_to_string(cst.args[1].term) << "\n";
        }
        std::cout << "membership ("<< cm_->membership_todo_.size() << "):\n";
        for(auto cst: cm_->membership_todo_){
            std::cout << term_to_string(cst.args[0].term) << (cst.negative?" not in ":" in ") << term_to_string(cst.args[1].term) << "\n";
        }
    }

    void length_imply(){
        auto length_implied_constraints = lm_->get_implied_constraints();
        std::sort(length_implied_constraints.begin(), length_implied_constraints.end(), [](const auto& a, const auto& b) {
            bool a_is_not = a.negative;
            bool b_is_not = b.negative;
            if(a_is_not == b_is_not)
                return a.root.id() < b.root.id(); 
            return a_is_not < b_is_not; 
        });
        for(auto cst:length_implied_constraints){
            if(cst.type==constraint_type::equality){
                handle_eq(cst);
                new_assertions.push_back(cst.root);
            }else if(cst.type==constraint_type::disequality){
                handle_diseq(cst);
                new_assertions.push_back(term_manager_->mk_not(cst.root));
            }else if(cst.type==constraint_type::membership){
                handle_membership(cst);
                new_assertions.push_back(cst.negative?term_manager_->mk_not(cst.root):cst.root);
            }else{
                throw std::runtime_error("Unsupported constraint type in implied constraints");
            }
        }
    }

    int term_to_literal(const Term& term){
        auto tmp = term;
        bool value = false;
        if(term_kind(tmp)==Kind::NOT){
            value = true;
            tmp = term_children(tmp)[0];
        }
        int lit_pre = -1;
        if(cnf_container_->get_cnf_mapper()->contains(tmp)){
            lit_pre = cnf_container_->get_or_create_literal(tmp);
        }
        // std::cout<<term_to_string(tmp)<<"\n";
        // std::cout<<lit_pre<<"\n";
        auto constraint = cm_->parse_string_constraint(lit_pre, tmp, value);
        tmp = value?term_manager_->mk_not(constraint.root):constraint.root;
        // std::cout<<term_to_string(tmp)<<"\n";
        int lit = cnf_container_->get_or_create_literal(tmp);
        // std::cout<<term_to_string(term)<<"\n";
        // std::cout<<lit<<"\n";
        return lit;
    }

    /* check the current consistency of string constraints
     * 10: T-consistent/ 20: T-inconsistent/ 30: unknown
    */
    int check_consistency(core::theories::theory_conflict& out_conflict) {
        mocha::preprocessing::Preprocessor preprocessor(term_manager_);
        // std::cout<<"====\n";
        extract_constraint();
       
        if(!lm_->is_empty){
            if(!already_pre_check){
                already_pre_check = true;
                auto to_atom_concat = [&](Term t) -> std::pair<std::vector<Term>, bool>{
                    std::vector<Term> tmp;
                    std::stack<Term> s;
                    if(term_is_string_literal(t)&&term_string_value(t).empty()){
                        return {{}, true};
                    }
                    s.push(t);
                    while(!s.empty()){
                        auto now = s.top(); s.pop();
                        if(term_is_variable(now)||term_is_string_literal(now)){
                            tmp.push_back(now);
                        }else if(term_kind(now)==Kind::STR_CONCAT){
                            auto children = term_children(now);
                            for(auto it = children.rbegin(); it!=children.rend(); it++){
                                if(term_is_string_literal(*it)&&term_string_value(*it).empty()){
                                    continue;
                                }
                                s.push(*it);
                            }
                        }else{
                            if(cm_->term_to_var.find(now)==cm_->term_to_var.end())
                                return {{}, false};
                            if(term_is_string_literal(cm_->term_to_var[now])&&term_string_value(cm_->term_to_var[now]).empty()){
                                continue;
                            }
                            tmp.push_back(cm_->term_to_var[now]);
                        }
                    }
                    return {tmp,true};
                };
                auto eds = cnf_container_->get_assertions();
                bool fl = false;
                LenNode tmp_node=LenNode(LenNodeType::AND,{});
                std::set<int> tmp;
                for(auto i:eds){
                    if(i<0){
                        continue;
                    }
                    Term term = cnf_container_->get_cnf_mapper()->operator[](abs(i));
                    if(term_kind(term)==Kind::ITE||term_kind(term)==Kind::OR){
                        fl = true;
                        break;
                    }
                    if(term_kind(term)==Kind::EQ){
                        Term lhs = term_children(term)[0],rhs = term_children(term)[1];
                        auto [lhs_concat, lhs_ok] = to_atom_concat(lhs);
                        auto [rhs_concat, rhs_ok] = to_atom_concat(rhs);
                        if(lhs_ok&&rhs_ok){
                            tmp.insert(i);
                            LenNode l_node = LenNode(LenNodeType::PLUS,{LenNode(0)});
                            for(auto t:lhs_concat){
                                //|t|>=0
                                tmp_node.succ.push_back(LenNode(LenNodeType::LEQ,{LenNode(0),LenNode(term_to_len_node(t)) }));
                                l_node.succ.push_back(term_to_len_node(t));
                            }
                            LenNode r_node = LenNode(LenNodeType::PLUS,{LenNode(0)});
                            for(auto t:rhs_concat){
                                tmp_node.succ.push_back(LenNode(LenNodeType::LEQ,{LenNode(0),LenNode(term_to_len_node(t))}));
                                r_node.succ.push_back(term_to_len_node(t));
                            }
                            tmp_node.succ.push_back(LenNode(LenNodeType::EQ,{l_node,r_node}));
                        }
                    }
                    if(contain_length(term)||term_theory(term) == mocha::TermTheory::Arith){
                        tmp.insert(i);
                        tmp_node.succ.push_back(term_to_len_node(term));
                    }
                }
                auto length_context = build_length_context(tmp_node);
                auto is_length_sat = lm_->check_len_sat(length_context);
                if(is_length_sat==20) {
                    for(auto i:tmp){
                        out_conflict.conflict_clause.push_back(i);
                    }
                    return 20;
                }
            }
        }
        for(auto i:tmp_lits){
            out_conflict.conflict_clause.push_back(i);
        }
         if(already_conflict){
            return 20;
        }

        int sz = cm_->str_eq_todo_.size();
        auto tmp_classes = arrangement_graph_->get_equivalence_class();
        for(auto clas:tmp_classes){
            if(clas.size()<=1) continue;
            for(int i=0;i<clas.size();i++){
                for(int j=i+1;j<clas.size();j++){
                    auto new_eqs = cm_->cut_eq_by_len_small(clas[i], clas[j]);
                    if(new_eqs.size()>1){
                        for(auto eq:new_eqs){
                            handle_eq(eq);
                        }
                    }
                }
            }
        }
        int sz2 = cm_->str_eq_todo_.size();
        if(!lm_->is_empty){
            explore_var_len();
        }
        if(cm_->str_eq_todo_.size()!=sz2){
            for(int i=sz2;i<cm_->str_eq_todo_.size();i++){
                auto cst = cm_->str_eq_todo_[i];
                Term root = cst.root;
                assertions.push_back(root);
                // std::cout<<term_to_string(root)<<" !\n";
                // new_assertions.push_back(root);
            }
            extract_constraint();
            if(already_conflict){
                return 20;
            }
            tmp_classes = arrangement_graph_->get_equivalence_class();
            for(auto clas:tmp_classes){
                if(clas.size()<=1) continue;
                for(int i=0;i<clas.size();i++){
                    for(int j=i+1;j<clas.size();j++){
                        auto new_eqs = cm_->cut_eq_by_len_small(clas[i], clas[j]);
                        if(new_eqs.size()>1){
                            for(auto eq:new_eqs){
                                handle_eq(eq,false);
                            }
                        }
                    }
                }
            }
            if(arrangement_graph_->check_conflict()){
                return 20;
            }
        }
        
        extract_constraint(true);
        if(already_conflict){
            return 20;
        }
        
        // std::cout<<"\n";
        tmp_lits.clear();
        if(lm_->length_propagate(out_conflict)==20){
            return 20;
        }

        if(already_conflict){
            return 20;
        }

        if(arrangement_graph_->check_conflict()){
            return 20;
        }
        // auto assert_length = lm_->get_lengths();
        // auto lengths = build_length_context(assert_length);
        // int is_lengths_sat = lm_->check_len_sat(lengths);
        // if(is_lengths_sat==20) return 20;
        int res = 30;
        auto pre_eq_check = only_nielsen_controller(3000);
        auto* pre_cm = cm_;
        auto* pre_lm = lm_;
        auto* tmp_cm = new constraint_manager(*cm_);
        auto* tmp_lm = new length_manager();
        tmp_cm->clear_except_str_eq();
        cm_ = tmp_cm;
        lm_ = tmp_lm;
        res = check_core(out_conflict, pre_eq_check);
        cm_ = pre_cm;
        lm_ = pre_lm;
        delete tmp_cm;
        delete tmp_lm;
        if(res==20){
             return 20;
        }
        if(lm_->have_bounds()){
            // auto assert_length = lm_->get_lengths();
            auto only_eq = only_nielsen_controller(10000);
            auto* orig_cm = cm_;
            auto* temp_cm = new constraint_manager(*cm_);
            temp_cm->clear_except_str_eq();
            cm_ = temp_cm;
            res = check_core(out_conflict, only_eq);
            cm_ = orig_cm;
            delete temp_cm;
            if(only_eq.acceptable_results.count(res)) return res;
        }

        length_imply();
        if(lm_->already_conflict)return 20;
        // assertions = new_assertions;
        std::vector<Term> tmp_a;
        for(auto i:new_assertions){
            tmp_a.push_back(i);
        }
        std::sort(tmp_a.begin(), tmp_a.end());
        tmp_a.erase(std::unique(tmp_a.begin(), tmp_a.end()), tmp_a.end());
        // assertions.clear();
        for(auto i:tmp_a){
            assertions.push_back(i);
        }
        
        
        extract_constraint();
        if(already_conflict){
            return 20;
        }


        for(auto i:cm_->keep_ori){
            Term t = cnf_container_->get_cnf_mapper()->operator[](i);
            if(term_kind(t)!=Kind::EQ) continue;
            Term var = term_is_variable(term_children(t)[0])?term_children(t)[0]:term_children(t)[1];
            // if(term_to_string(var).contains("_in_re")) continue;
            if(term_to_string(var).contains("substr")) continue;
            handle_eq(string_constraint{
                    constraint_type::equality, 
                    t, 
                    {term_children(t)[0], term_children(t)[1]},
                    false, 
                    -1
                });
            // tmp_a.push_back(t);
        }

        lm_->is_implied = false;
        bool is_lm_empty = lm_->is_empty;
        cm_to_lm();
        if(lm_->already_conflict){
            return 20;
        }
        auto assert_length = lm_->get_lengths();
        auto lengths = build_length_context(assert_length);
        int is_lengths_sat = lm_->check_len_sat(lengths);
        // std::cout<<assert_length.to_string()<<"\n";
        
        if(is_lengths_sat==20) {
            return 20;
        }
        if(is_lm_empty){ 
            lm_->reset();
        }
        lm_->is_implied = true;
        cm_->str_eq_todo_.clear();
        auto tmp_class = arrangement_graph_->get_equivalence_class();
        for(auto clas:tmp_class){
            if(clas.size()<=1) continue;
            if(clas.size()==2){
                Term eq = term_manager_->mk_eq(clas[0], clas[1]);
                string_constraint cst{constraint_type::equality, eq, {clas[0], clas[1]}, false, -1};
                handle_eq(cst);
                continue;
            }
            // int n = clas.size();
            
            Term rot = term_manager_->mk_var(core::types::kStringSortId, "_root_var");
            for(auto t:clas){
                if(term_is_variable(t)) rot = t;
            }
            for(auto t:clas){
                if(t!=rot){
                    string_constraint cst{constraint_type::equality, term_manager_->mk_eq(rot, t), {rot, t}, false, -1};
                    handle_eq(cst);
                }
            }
        }

        auto assert_length_2 = lm_->get_lengths();
        auto lengths_2 = build_length_context(assert_length_2);
        
        if(lm_->check_len_sat(lengths_2)==20) {
            return 20;
        }

        auto default_ctrl = default_controller();
        

        res = check_core(out_conflict, default_ctrl);
        return res;
    }
    void cm_to_lm(){
        auto to_atom_concat = [&](Term t) -> std::pair<std::vector<Term>, bool>{
            std::vector<Term> tmp;
            std::stack<Term> s;
            if(term_is_string_literal(t)&&term_string_value(t).empty()){
                return {{}, true};
            }
            s.push(t);
            while(!s.empty()){
                auto now = s.top(); s.pop();
                if(term_is_variable(now)||term_is_string_literal(now)){
                    tmp.push_back(now);
                }else if(term_kind(now)==Kind::STR_CONCAT){
                    auto children = term_children(now);
                    for(auto it = children.rbegin(); it!=children.rend(); it++){
                        if(term_is_string_literal(*it)&&term_string_value(*it).empty()){
                            continue;
                        }
                        s.push(*it);
                    }
                }else{
                    if(cm_->term_to_var.find(now)==cm_->term_to_var.end())
                        return {{}, false};
                    if(term_is_string_literal(cm_->term_to_var[now])&&term_string_value(cm_->term_to_var[now]).empty()){
                        continue;
                    }
                    tmp.push_back(cm_->term_to_var[now]);
                }
            }
            return {tmp,true};
        };
        
        for(auto eq:cm_->term_to_var){
            auto l = eq.first,r = eq.second;
            auto [l_concat, l_ok] = to_atom_concat(l);
            auto [r_concat, r_ok] = to_atom_concat(r);
            if(l_ok&&r_ok){
                auto l_symbol = string_utils_->get_symbol_count(l);
                auto r_symbol = string_utils_->get_symbol_count(r);
                int len = 0;
                for(auto& [sym, count]: l_symbol){
                    if(r_symbol.find(sym)==r_symbol.end()) r_symbol[sym]=count;
                    else r_symbol[sym]=std::max(r_symbol[sym], count);
                }
                for(auto& [sym, count]: r_symbol){
                    len+=count;
                }
                
                std::vector<Term> l_len_args, r_len_args;
                for(auto i:l_concat) {
                    l_len_args.push_back(term_manager_->mk_str_length(i));
                }
                for(auto i:r_concat) r_len_args.push_back(term_manager_->mk_str_length(i));
                Term l_len_sum = term_manager_->make_literal("0", core::types::kIntSortId, false);
                if(!l_len_args.empty()) l_len_sum = l_len_args.size()==1? l_len_args[0]:term_manager_->mk_add(l_len_args);
                Term r_len_sum  = term_manager_->make_literal("0", core::types::kIntSortId, false);
                if(!r_len_args.empty()) r_len_sum = r_len_args.size()==1? r_len_args[0]:term_manager_->mk_add(r_len_args);
                // std::cout<<len<<" "<<term_to_string(l_len_sum)<<" "<<term_to_string(r_len_sum)<<"\n";
                Term len_eq = term_manager_->mk_eq(l_len_sum, r_len_sum);
                string_constraint cst{constraint_type::equality, len_eq,{l_len_sum, r_len_sum}, false, -1};
                lm_->add(cst);

                Term min_len = term_manager_->make_literal(std::to_string(len), core::types::kIntSortId, false);
                Term len_geq = term_manager_->mk_geq(l_len_sum, min_len);
                string_constraint lcst{constraint_type::comparison, len_geq,{l_len_sum, min_len}, false, -1};
                lm_->add(lcst);

                Term r_len_geq = term_manager_->mk_geq(r_len_sum, min_len);
                string_constraint rcst{constraint_type::comparison, r_len_geq,{r_len_sum, min_len}, false, -1};
                lm_->add(rcst);
            }
        }

        for(auto eq: cm_->str_eq_todo_){
            auto l = eq.args[0].term, r = eq.args[1].term;
            auto [l_concat, l_ok] = to_atom_concat(l);
            auto [r_concat, r_ok] = to_atom_concat(r);
            if(l_ok&&r_ok){
                auto l_symbol = string_utils_->get_symbol_count(l);
                auto r_symbol = string_utils_->get_symbol_count(r);
                int len = 0;
                for(auto& [sym, count]: l_symbol){
                    if(r_symbol.find(sym)==r_symbol.end()) r_symbol[sym]=count;
                    else r_symbol[sym]=std::max(r_symbol[sym], count);
                }
                for(auto& [sym, count]: r_symbol){
                    len+=count;
                }
                
                std::vector<Term> l_len_args, r_len_args;
                for(auto i:l_concat) l_len_args.push_back(term_manager_->mk_str_length(i));
                for(auto i:r_concat) r_len_args.push_back(term_manager_->mk_str_length(i));
                Term l_len_sum = term_manager_->make_literal("0", core::types::kIntSortId, false);
                if(!l_len_args.empty()) l_len_sum = l_len_args.size()==1? l_len_args[0]:term_manager_->mk_add(l_len_args);
                Term r_len_sum  = term_manager_->make_literal("0", core::types::kIntSortId, false);
                if(!r_len_args.empty()) r_len_sum = r_len_args.size()==1? r_len_args[0]:term_manager_->mk_add(r_len_args);
                // std::cout<<len<<" "<<term_to_string(l_len_sum)<<" "<<term_to_string(r_len_sum)<<"\n";
                Term len_eq = term_manager_->mk_eq(l_len_sum, r_len_sum);
                string_constraint cst{constraint_type::equality, len_eq,{l_len_sum, r_len_sum}, false, -1};
                lm_->add(cst);

                Term min_len = term_manager_->make_literal(std::to_string(len), core::types::kIntSortId, false);
                Term len_geq = term_manager_->mk_geq(l_len_sum, min_len);
                string_constraint lcst{constraint_type::comparison, len_geq,{l_len_sum, min_len}, false, -1};
                lm_->add(lcst);

                Term r_len_geq = term_manager_->mk_geq(r_len_sum, min_len);
                string_constraint rcst{constraint_type::comparison, r_len_geq,{r_len_sum, min_len}, false, -1};
                lm_->add(rcst);
            }
        }
        
        persistent_vector<string_constraint> diseq_bak;
        for(auto eq: cm_->str_diseq_todo_){
            auto l = eq.args[0].term, r = eq.args[1].term;   
            auto [l_concat, l_ok] = to_atom_concat(l);
            auto [r_concat, r_ok] = to_atom_concat(r);
            if(l_ok&&r_ok){
                if(!r_concat.empty()&&!l_concat.empty()){
                    diseq_bak.push_back(eq);
                }
            }else diseq_bak.push_back(eq);
            if(l_ok&&r_ok&&(r_concat.empty()||l_concat.empty())){
                auto l_symbol = string_utils_->get_symbol_count(l);
                auto r_symbol = string_utils_->get_symbol_count(r);
                int len = 0;
                for(auto& [sym, count]: l_symbol){
                    if(r_symbol.find(sym)==r_symbol.end()) r_symbol[sym]=count;
                    else r_symbol[sym]=std::max(r_symbol[sym], count);
                }
                for(auto& [sym, count]: r_symbol){
                    len+=count;
                }
                
                std::vector<Term> l_len_args, r_len_args;
                for(auto i:l_concat) l_len_args.push_back(term_manager_->mk_str_length(i));
                for(auto i:r_concat) r_len_args.push_back(term_manager_->mk_str_length(i));
                Term l_len_sum = term_manager_->make_literal("0", core::types::kIntSortId, false);
                if(!l_len_args.empty()) l_len_sum = l_len_args.size()==1? l_len_args[0]:term_manager_->mk_add(l_len_args);
                Term r_len_sum  = term_manager_->make_literal("0", core::types::kIntSortId, false);
                if(!r_len_args.empty()) r_len_sum = r_len_args.size()==1? r_len_args[0]:term_manager_->mk_add(r_len_args);
                if(l_len_args.empty()||r_len_args.empty()){
                    Term len_eq = term_manager_->mk_eq(l_len_sum, r_len_sum);
                    string_constraint cst{constraint_type::equality, len_eq,{l_len_sum, r_len_sum}, true, -1};
                    lm_->add(cst);
                }
            }
        }
        cm_->str_diseq_todo_ = diseq_bak;

        for(auto eq: cm_->membership_todo_){
            auto str = eq.args[0].term, re = eq.args[1].term;
            auto [str_concat, str_ok] = to_atom_concat(str);
            if(eq.negative){
                bool is_empty = string_utils_->analyze_regex(re).is_empty;
                if(is_empty){
                    std::vector<Term> str_len_args;
                    for(auto i:str_concat) str_len_args.push_back(term_manager_->mk_str_length(i));
                    Term str_len_sum = str_len_args.size()==1? str_len_args[0]:term_manager_->mk_add(str_len_args);
                    Term zero = term_manager_->make_literal("0", core::types::kIntSortId, false);
                    Term len_eq = term_manager_->mk_gt(str_len_sum, zero);
                    string_constraint cst{constraint_type::comparison, len_eq,{str_len_sum, zero}, false, -1};
                    lm_->add(cst);
                }
                continue;
            }
            
            if(str_ok){
                std::vector<Term> str_len_args;
                for(auto i:str_concat) str_len_args.push_back(term_manager_->mk_str_length(i));
                Term str_len_sum = str_len_args.size()==1? str_len_args[0]:term_manager_->mk_add(str_len_args);
                int re_min_len = string_utils_->analyze_regex(re).min_length;
                if(re_min_len>0){
                    Term re_min_len_term = term_manager_->make_literal(std::to_string(re_min_len), core::types::kIntSortId, false);
                    Term len_eq = term_manager_->mk_geq(str_len_sum, re_min_len_term);
                    string_constraint cst{constraint_type::comparison, len_eq,{str_len_sum, re_min_len_term}, false, -1};
                    lm_->add(cst);
                }
            }
        }
    }
    int check_core(core::theories::theory_conflict& out_conflict) {
        //  pre_check_print();
        return check_core(out_conflict, default_controller());
    }

    int check_core(core::theories::theory_conflict& out_conflict, const ProcedureController& controller) {
        // pre_check_print();
        if(already_conflict){
            return 20;
        }
        // cm_->str_diseq_todo_.clear();
        mw_->clear_cache();
        term_to_nfa_.clear();
        if(!check_reglan_eq(out_conflict)){
            /*todo: Placeholder for conflict process*/
            return 20;
        }
        // todo:if(m_params.m_loop_protect) {
        if(cm_->empty()) {
            return 10;
        }
        if(cm_->only_one_memb()&&lm_->len_vars().empty()){
            auto constraint = cm_->membership_todo_.back();
            Term str = constraint.args[0].term,re = constraint.args[1].term;
            if(term_is_variable(str)){
                auto tup = string_utils_->analyze_regex(re);
                if(!constraint.negative){
                    int x = tup.is_empty;
                    if(x==1){
                        return 20;
                    }else if(x==-1) return 10;
                }else{
                    int x = tup.is_universal;
                    if(x==1){
                        return 20;
                    }else if(x==-1) return 10;
                }

                //mochata: EnumAlphabet* alphabet = std::make_shared<ExplicitAlphabet>();
                EnumAlphabet* alphabet = new EnumAlphabet();
                mw_->build_alphabet(re,alphabet);
                mw_->insert_dummy(alphabet);
                //mochata: Nfa nfa(alphabet);
                Nfa nfa=create_empty_string_nfa(); nfa.alphabet=alphabet;
                mw_->build_nfa(re,nfa,alphabet,false,false);
                if(!constraint.negative){
                    //mochata: if(!is_esty(determinize(nfa)))return 10;
                    if(nfa.is_lang_empty())return 20;
                    return 10;
                }else{
                    //mochata: if(!is_universal(determinize(nfa)))return 10;
                    // if(nfa.is_universal(*alphabet))return 10;
                    if(is_universal_antichains(nfa,*alphabet,nullptr))return 20;
                    return 10;
                }
            }
        }

        bool contains_word_equations = !cm_->str_eq_todo_.empty();
        bool contains_word_disequations = !cm_->str_diseq_todo_.empty();
        bool contains_conversions = !cm_->conversion_todo_.empty();
        bool contains_eqs_and_diseqs_only = cm_->not_contains_todo_.empty() && cm_->conversion_todo_.empty();
        if(contains_eqs_and_diseqs_only && cm_->str_eq_todo_.empty() && cm_->str_diseq_todo_.empty() && cm_->membership_todo_.empty() ) {
            return 10;
        }

        EnumAlphabet* alphabet = cm_->built_from_constraints();     
        
        if(controller.enable_membership && check_membership()){
            checker_ = std::make_shared<memb_checker>(cm_, lm_,arrangement_graph_,alphabet);
            checker_->set_check_timeout_ms(controller.config.membership_timeout_ms);
            checker_->preprocess();
            int res = checker_->check(out_conflict);
            if(res==10||res==20) return res;
        }
               
        cm_->build_transducer_constraints();

        auto tmp_classes = arrangement_graph_->get_equivalence_class();

        std::vector<Meta> new_eqs;
        int sz = cm_->metas.get_metas().size();
        for(int i = 0;i<sz;i++){
            for(int j = i+1;j<sz;j++){ 
                if(cm_->metas.get_metas()[i].is_transducer()&&cm_->metas.get_metas()[j].is_transducer()){
                    if(cm_->metas.get_metas()[i].get_input().size()==1&&cm_->metas.get_metas()[j].get_input().size()==1){
                        if(cm_->metas.get_metas()[i].get_output().size()==1&&cm_->metas.get_metas()[j].get_output().size()==1){
                            auto tr_l = cm_->metas.get_metas()[i].get_transducer_ptr();
                            auto tr_r = cm_->metas.get_metas()[j].get_transducer_ptr();
                            if(tr_l->is_identical(*tr_r)){
                                auto var_l = cm_->metas.get_metas()[i].get_input()[0];
                                auto var_r = cm_->metas.get_metas()[j].get_input()[0];
                                auto out_l = cm_->metas.get_metas()[i].get_output()[0];
                                auto out_r = cm_->metas.get_metas()[j].get_output()[0];
                                if(arrangement_graph_->find(var_l)==arrangement_graph_->find(var_r)){                        
                                    std::vector<Term> fm_l, fm_r;
                                    for(const auto& cls:tmp_classes){
                                        for(const auto& t:cls){
                                            if(t==out_l){
                                                fm_l=cls;
                                                break;
                                            }
                                            if(t==out_r){
                                                fm_r=cls;
                                                break;
                                            }
                                        }
                                        if(fm_l.size()>0&&fm_r.size()>0) break;
                                    }
                                    for(auto t_l:fm_l){
                                        for(auto t_r:fm_r){
                                            if(term_is_variable(t_l)&&term_is_variable(t_r)){
                                                new_eqs.emplace_back(Meta(meta_type::equality,{{t_l},{t_r}},-1));
                                                if(!lm_->is_empty){
                                                    Term len_l = term_manager_->mk_str_length(t_l);
                                                    Term len_r = term_manager_->mk_str_length(t_r);
                                                    Term len_eq = term_manager_->mk_eq(len_l, len_r);
                                                    string_constraint cst{constraint_type::equality, len_eq,{len_l, len_r}, false, -1};
                                                    lm_->add(cst);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    
                }
            }
        }
        for(auto i:new_eqs){
            cm_->metas.add_meta(i);
        }
        
        cm_->build_nfa_assignment(term_to_nfa_,alphabet);

        for (const auto& [var, nfa] : term_to_nfa_) {    
            if(nfa->is_lang_empty())return 20;
            // std::cout<<var.id()<<"\n";
            // std::cout<<term_to_string(var) << ":\n" << nfa->print_to_dot() << "\n";
        }
        
        
        bool contains_transducers=false;
        
        for(const auto& t:cm_->metas.get_metas()){
            if(t.is_transducer()){
                // std::cout<<t.get_transducer_ptr()->print_to_dot()<<"\n";
                contains_transducers=true;
                break;
            }
        }
        cm_->convert_conversions(term_to_nfa_,alphabet);

        for (const auto& [var, nfa] : term_to_nfa_) {    
            assert(nfa->alphabet != nullptr);
            cm_->variables_.insert(var);
        }

        auto init_len_vars=lm_->get_init_len_vars(term_to_nfa_);

        if(cm_->str_eq_todo_.empty()&&cm_->str_diseq_todo_.empty()&&!contains_transducers&&cm_->not_contains_todo_.empty()){
            // if we only have membership constraints
            checker_ = std::make_shared<memb_checker>(cm_, lm_,arrangement_graph_,alphabet);
            checker_->set_check_timeout_ms(controller.config.membership_timeout_ms);
            checker_->preprocess();
            int res = checker_->check(out_conflict);
            if(res==20){
                return 20;
            }else if(res==10){
                auto assert_length = lm_->get_lengths();
                LenNode len_node = {LenNodeType::AND, {assert_length}};
                for(auto [k,v]:term_to_nfa_){
                   auto tmp_len = mocha::theories::strings::get_lengths(*v, k);
                    len_node.succ.push_back(tmp_len);
                }  
                auto lengths = build_length_context(len_node);
                int is_lengths_sat = lm_->check_len_sat(lengths);
                if(is_lengths_sat==10) {
                    return 10;
                } else if(is_lengths_sat==20){
                    return 20;
                }
            }
        }
        

        // if(alphabet->size() == 2 && cm_->conversion_constraints.empty() && !contains_transducers && cm_->not_contains_todo_.size() == 0 && check_unary(term_to_nfa_,alphabet)) {
        if(controller.enable_unary && alphabet->get_number_of_symbols() == 2 && cm_->conversion_constraints.empty() && !contains_transducers && cm_->not_contains_todo_.size() == 0 && check_unary(term_to_nfa_,alphabet)) {
            checker_ = std::make_shared<length_unary_checker>(cm_, lm_,arrangement_graph_,init_len_vars,term_to_nfa_,alphabet);
            checker_->set_check_timeout_ms(controller.config.unary_timeout_ms);
            checker_->preprocess();
            //todo:
            // int res = checker_->check(out_conflict);
            auto lengths = build_length_context(checker_->get_lengths().first);
            if(lm_->check_len_sat(lengths) == 20) { 
                return 20;
            } else {
                return 10;
            }
        }

        if (controller.enable_diseq && !cm_->str_diseq_todo_.empty() && cm_->conversion_todo_.empty() && cm_->not_contains_todo_.empty()&& check_diseq(contains_transducers)) {
            checker_ = std::make_shared<diseq_checker>(cm_, lm_,arrangement_graph_,init_len_vars,term_to_nfa_);
            checker_->preprocess();
            int res = checker_->check(out_conflict);
            if(res==10) return res;
        }


        if(controller.enable_nielsen && check_nielsen(init_len_vars,contains_transducers)){
            checker_ = std::make_shared<nielsen_checker>(cm_, lm_,arrangement_graph_);
            checker_->set_term_manager(term_manager_);
            checker_->set_check_timeout_ms(controller.config.nielsen_timeout_ms);
            // todo: arrangement_graph_ propagate
            checker_->preprocess();
            int res = checker_->check(out_conflict);
            if(res==10||res==20) return res;
            // exit(0);
        }
        if(!controller.enable_stabilization) {
            return 30;
        }


        
                    
        bool check_len_sat_with_context = !init_len_vars.empty();
        
        if(check_len_sat_with_context) {
            LenNode init_len_node = LenNode(LenNodeType::AND, {lm_->get_lengths(), LenNode(LenNodeType::TRUE)});
            for(const auto& [var,nfa]:term_to_nfa_) {
                auto l_node = get_lengths(*nfa,var);
                init_len_node.succ.push_back(l_node);
            }
            // std::cout<<init_len_node.to_string()<<"\n";
            auto lengths = build_length_context(init_len_node);
            if(lm_->check_len_sat(lengths) == 20) { 
                return 20;
            }
        }
        if(controller.enable_length && contains_eqs_and_diseqs_only && !contains_transducers && check_length(cm_->metas, term_to_nfa_, alphabet)) {
            checker_ = std::make_shared<length_checker>(cm_, lm_,arrangement_graph_,alphabet,init_len_vars,term_to_nfa_);
            checker_->set_check_timeout_ms(controller.config.length_timeout_ms);
            checker_->set_term_manager(term_manager_);
            if(checker_->preprocess()==20){
                return 20;
            }
            checker_->init_computation();
            int res = checker_->check(out_conflict);            
            if(res==10){
                auto [checker_lengths, precision] = checker_->get_lengths();
                auto assert_length = lm_->get_lengths();
                LenNode len_node = {LenNodeType::AND, {assert_length, checker_lengths}};
                // LenNode len_node = checker_lengths;
                auto lengths = build_length_context(len_node);
                int is_lengths_sat = lm_->check_len_sat(lengths);
                if(is_lengths_sat==10) {
                    return 10;
                }
                else if(is_lengths_sat==20 && precision!=LenNodePrecision::UNDERAPPROX){
                    return 20;}
            }
        }


        if(check_underapprox(cm_->metas, term_to_nfa_, cm_->conversion_constraints, alphabet)) {  

            checker_ = std::make_shared<stabilization_checker>(cm_, lm_,arrangement_graph_,alphabet,init_len_vars,term_to_nfa_);
            checker_->set_check_timeout_ms(controller.config.underapprox_timeout_ms);
            checker_->set_term_manager(term_manager_);
            if(checker_->preprocess(true)==20){
                return 20;
            }
            checker_->init_computation();
            while (true){
                int res = checker_->check(out_conflict);
                if (res == 10) {
                    auto [checker_lengths, precision] = checker_->get_lengths();
                    auto assert_length = lm_->get_lengths();
                    LenNode len_node = {LenNodeType::AND, {assert_length, checker_lengths}};
                    auto lengths = build_length_context(len_node);
                    int is_lengths_sat = lm_->check_len_sat(lengths);
                    if (is_lengths_sat == 10) {
                        return 10;
                    } else if (is_lengths_sat == 20) {
                    } else {
                        std::cout<<"unknown\n";
                        exit(0);
                        return 30;
                    }
                }else break;
            }
        }

        
        cm_->propagate_var_eq(term_to_nfa_,init_len_vars);
        cm_->merge_transducers();

        // for(const auto& t:cm_->metas.get_metas()){
        //     std::cout<<t.to_string(true)<<" ?\n";
        // }

        // for(auto [k,v]:term_to_nfa_){
        //     std::cout<<term_to_string(k)<<":\n"<<v->print_to_dot()<<"\n";
        // }
        auto checker_2 = std::make_unique<stabilization_checker>(cm_, lm_,arrangement_graph_,alphabet,init_len_vars,term_to_nfa_);
        checker_2->set_check_timeout_ms(controller.config.stabilization_timeout_ms);
        checker_2->set_term_manager(term_manager_);

        auto assert_length = lm_->get_lengths();
        checker_2->set_context_length_formula(assert_length);

        if(checker_2->preprocess()==20){
            return 20;
        }

        LenNode lengths;

       
        checker_2->init_computation();
        while (true){
            int res = checker_2->check(out_conflict);
            
            if (res == 10) {
                auto [checker_lengths, precision] = checker_2->get_lengths();   
                // int is_lengths_sat = 10;    
                LenNode len_node = {LenNodeType::AND, {assert_length, checker_lengths}};
                // LenNode len_node = checker_lengths;
                
                // exit(0);
                auto lengths = build_length_context(len_node);
                int is_lengths_sat = lm_->check_len_sat(lengths);
                if (is_lengths_sat == 10) {
                    // exit(0);
                    // sat_handling(lengths);
                    return 10;
                } else if (is_lengths_sat == 20) {
                    // return 20;
                } else {
                    std::cout<<"unknown\n";
                    exit(0);
                    return 30;
                }
            } else if (res == 20) {
                return 20;
            }
        }
        
        

        // return res;
        std::cout<<"unknown\n";
        exit(1);
        return 30;
        // return 20; 
    }


    bool check_underapprox(const Formula& instance, const std::unordered_map<Term, std::shared_ptr<Nfa>>& aut_ass, const std::vector<conversion_constraint>& convs, EnumAlphabet* alphabet) const {
        if(!convs.empty() || instance.contains_transducer()) {
            return false;
        }
        auto is_singleton = [](Nfa aut)->bool {
            aut.trim();
            return aut.num_of_states() == aut.delta.num_of_transitions() + 1 && aut.initial.size() == 1 && aut.final.size() == 1;
        };
        auto is_co_finite = [alphabet](Nfa aut) {
            mata::nfa::Nfa cmp = mata::nfa::minimize(mata::nfa::complement(aut, *alphabet));
            return cmp.trim().is_acyclic();
        };
        for(const Meta& meta : instance.get_metas()) {
            if(!meta.is_eq()&&!meta.is_diseq()) {
                return false;
            }
            for(const Term& var : meta.get_vars()) {

                if(aut_ass.at(var)->num_of_states() <= 1) {
                    continue;
                }
                if(is_co_finite(*aut_ass.at(var))) {
                    continue;
                }
                if(is_singleton(*aut_ass.at(var))) {
                    continue;
                }
                return false;
            }
        }
        return true;
    }

    bool check_nielsen(const std::unordered_set<Term>& init_len_vars,bool contains_transducers){
        if(!cm_->membership_todo_.empty() || !cm_->not_contains_todo_.empty() || !cm_->conversion_todo_.empty() || !cm_->str_diseq_todo_.empty() || contains_transducers) {
            return false;
        }
        std::unordered_map<Term,int> occur;
        bool quadratic = true;
        for(const auto& cst: cm_->str_eq_todo_){
            Term lhs = cst.args[0].term, rhs = cst.args[1].term;
            auto lhs_terms = string_utils_->divide_str_term(lhs);
            auto rhs_terms = string_utils_->divide_str_term(rhs);
            for(const auto& t: lhs_terms){
                if(cm_->variables_.find(t)!=cm_->variables_.end()){
                    occur[t]++;
                }
            }
            for(const auto& t: rhs_terms){
                if(cm_->variables_.find(t)!=cm_->variables_.end()){
                    occur[t]++;
                }
            }
        }
        for(const auto& [var, count]: occur){
            if(count>2){
                quadratic = false;
                break;
            }
        }
        if(init_len_vars.size() > 0 && !quadratic) {
        // if(init_len_vars.size() > 0){
            //todo:
            return false;
        }
        return true;
        // InclusionGraph incl = build_inclusion_graph(cm_->metas,false);
        // return incl.is_cyclic();
    }
    bool check_diseq(bool contains_transducers){
        // only diseq
        if(!cm_->conversion_todo_.empty() || !cm_->not_contains_todo_.empty() || contains_transducers || !cm_->str_eq_todo_.empty()){
            return false;
        }
        if(cm_->str_diseq_todo_.empty())return false;
        return true;
    }

    bool check_length(Formula form, const std::unordered_map<Term, std::shared_ptr<Nfa>>& init_aut_ass,EnumAlphabet* alphabet){
        for (const Meta& meta : form.get_metas()) {
            if(!meta.is_eq()&&!meta.is_diseq()) {
                return false;
            }
        }
        for (const auto &it : init_aut_ass) {
            if(it.second->num_of_states() > 100) {
                return false;
            }
        }
        auto is_singleton = [](Nfa aut)->bool {
            aut.trim();
            return aut.num_of_states() == aut.delta.num_of_transitions() + 1 && aut.initial.size() == 1 && aut.final.size() == 1;
        };
        auto is_co_finite = [alphabet](Nfa aut) {
            mata::nfa::Nfa cmp = mata::nfa::minimize(mata::nfa::complement(aut, *alphabet));
            return cmp.trim().is_acyclic();
        };
        mata::nfa::Nfa sigma_star = nfa_sigma_star(alphabet);
        
        for (const Term& t : form.get_vars()) {
            if(are_equivalent(*init_aut_ass.at(t), sigma_star)) {
                continue;
            }
            if(is_co_finite(*init_aut_ass.at(t))) {
                continue;
            }
            if(is_singleton(*init_aut_ass.at(t))){
                continue;
            }
            return false;
        }
        return true;
    }

    bool check_unary(std::unordered_map<Term,std::shared_ptr<Nfa>>& term_to_nfa,EnumAlphabet* alphabet){
        bool only_eqs = cm_->str_diseq_todo_.empty();
        Nfa sigma_star = nfa_sigma_star(alphabet); // consider store nfa_sigma_star
        for(const auto& [term, nfa] : term_to_nfa) {
            if(only_eqs && (are_equivalent(*nfa, sigma_star))) {
                continue;
            }
            // SymbolSet used_symbols;
            auto used_symbols=nfa->delta.get_used_symbols();
            //mochata: for(int i=0;i<nfa->state_count();i++){
            //     auto k = nfa->get_transition_symbols(i);
            //     used_symbols.insert(k.begin(),k.end());
            // }
            // for(int i=0;i<nfa->num_of_states();i++){
            //     auto k = nfa->get_transition_symbols(i);
            //     used_symbols.insert(k.begin(),k.end());
            // }
            if(used_symbols.size() != 1 ||used_symbols.find(utils::max_char()+1) != used_symbols.end()) {
                return false;
            } 
        }
        return true;
    }

    bool check_membership(){
        if(cm_->conversion_todo_.empty() &&cm_->not_contains_todo_.empty()&&lm_->len_vars().empty()){
            for(auto cst: cm_->membership_todo_){
                Term str = cst.args[0].term,re = cst.args[1].term;
                if(!term_is_variable(str)) return false;
            }
            auto check_one_var_and_one_literal = [&](Term lhs, Term rhs)-> bool{
                if(term_is_variable(lhs)&&term_is_string_literal(rhs))
                    return true;
                if(term_is_variable(rhs)&&term_is_string_literal(lhs))
                    return true;
                return false;
            };
            for(auto cst:cm_->str_eq_todo_){
                Term lhs = cst.args[0].term, rhs = cst.args[1].term;
                if(!check_one_var_and_one_literal(lhs,rhs)){
                    return false;
                }
            }
            for(auto cst:cm_->str_diseq_todo_){
                Term lhs = cst.args[0].term, rhs = cst.args[1].term;
                if(!check_one_var_and_one_literal(lhs,rhs)){
                    return false;
                }
            }
            return true;
        }
        return false;
    }
    bool check_reglan_eq(core::theories::theory_conflict& out_conflict){
        std::vector<std::tuple<Term,Term, bool>> reglan_eqs;
        for(auto eq : cm_->reglan_eq_todo_) {
            Term left_side = eq.args[0].term, right_side = eq.args[1].term;
             reglan_eqs.push_back({left_side,right_side,true});
        }
        for(auto eq : cm_->reglan_diseq_todo_) {
            Term left_side = eq.args[0].term, right_side = eq.args[1].term;
             reglan_eqs.push_back({left_side,right_side,false});
        }
        for(auto eq : reglan_eqs) {
            Term left_side = std::get<0>(eq), right_side = std::get<1>(eq);
            bool is_equation = std::get<2>(eq);

            if (term_is_variable(left_side) || term_is_variable(right_side)) {
                throw std::runtime_error("unrestricted RegLan variables in disequations are not supported");
            }
            EnumAlphabet* alphabet = new EnumAlphabet();
            mata_wrapper* mw_ = mata_wrapper::ptr();
            mw_->build_alphabet(left_side,alphabet);
            mw_->build_alphabet(right_side,alphabet);
            bool full_alph = false;
            if(alphabet->get_alphabet_symbols().contains(utils::max_char())){
                full_alph = (alphabet->get_number_of_symbols()==utils::max_char()+2);
            }else full_alph = (alphabet->get_number_of_symbols()==utils::max_char()+1);
            if(!full_alph){
                alphabet->add_new_symbol(utils::dummy_char());
            }
            Nfa lhs, rhs;
            mw_->build_nfa(left_side,lhs,alphabet,false,false);
            mw_->build_nfa(right_side,rhs,alphabet,false,false);
            lhs.alphabet = alphabet; rhs.alphabet = alphabet;
            lhs.trim(); rhs.trim();
            bool are_equiv;
            if (lhs.num_of_states() == 0) {
                are_equiv = rhs.is_lang_empty();
            } else if (rhs.num_of_states() == 0) {
                are_equiv = lhs.is_lang_empty();
            } else {
                are_equiv = mata::nfa::are_equivalent(lhs, rhs);
            }
            if(!are_equiv && is_equation){
                return false;
            }
            if(are_equiv && !is_equation){
                return false;
            }
        }
        return true;
    }
    
    bool propagate(std::vector<core::theories::theory_lemma>& out_lemmas) {
        bool propagated = false;
        
        // // Propagate length bounds
        // auto length_props = lm_->propagate();
        // for (const auto& prop : length_props) {
        //     generate_length_lemma(prop, out_lemmas);
        //     propagated = true;
        //     propagation_count_++;
        // }
        
        return propagated;
    }
    

    void handle_eq(const string_constraint& constraint, bool push = true) {
        // std::cout<<term_to_string(constraint.args[0].term)<<" == "<<term_to_string(constraint.args[1].term)<<"\n";
        Term lhs = constraint.args[0].term, rhs = constraint.args[1].term;
        if(lhs==rhs)return;
        for(const auto& eq:cm_->str_eq_todo_){
            if(lhs==eq.args[0].term&&rhs==eq.args[1].term){
                return;
            }
             if(lhs==eq.args[1].term&&rhs==eq.args[0].term){
                return;
            }
        }
        // e-graph addition
        // if(!(term_is_variable(lhs)&&term_is_variable(rhs)&&term_to_string(lhs)[0]!='@'&&term_to_string(rhs).contains('@__rep_all'))){
        //     if(!(term_is_variable(rhs)&&term_is_variable(lhs)&&term_to_string(rhs)[0]!='@'&&term_to_string(lhs).contains('@__rep_all')))
                arrangement_graph_->add_equality(
                    constraint.args[0].term, 
                    constraint.args[1].term, 
                    constraint.source_literal
                );
        // }
        
        
        if(term_is_reglan(lhs)&&term_is_reglan(rhs)){
            cm_->reglan_eq_todo_.push_back(constraint);
        }else{
            if(term_is_variable(lhs)){
                auto l_symbol = string_utils_->get_symbol_count(rhs);
                int sum = 0;
                for(auto [k,v]:l_symbol) sum+=v;
                lm_->update_virtual_bound(lhs,sum);
            }
            if(term_is_variable(rhs)){
                auto l_symbol = string_utils_->get_symbol_count(lhs);
                int sum = 0;
                for(auto [k,v]:l_symbol) sum+=v;
                lm_->update_virtual_bound(rhs,sum);
            }
            if(push)
                cm_->str_eq_todo_.push_back(constraint);
            // lm_->infer_from_equality(
            //     constraint.args[0].term, 
            //     constraint.args[1].term
            // );
        }
    }

    void handle_diseq(const string_constraint& constraint) {
        Term lhs = constraint.args[0].term, rhs = constraint.args[1].term;
        if(term_is_reglan(lhs)&&term_is_reglan(rhs)){
            cm_->reglan_diseq_todo_.push_back(constraint);
        }else{
            int fl = 0;
            if(term_is_string_literal(constraint.args[0].term)||term_is_string_literal(constraint.args[1].term)){
                Term non_empty = term_is_string_literal(constraint.args[0].term)?constraint.args[1].term:constraint.args[0].term;
                Term str =  term_is_string_literal(constraint.args[0].term)?constraint.args[0].term:constraint.args[1].term;
                if(term_string_value(str).empty())fl =1;
                Term re = term_manager_->mk_str_to_re(str);
                if(term_is_variable(non_empty)){
                    Term str_in_re = term_manager_->mk_str_in_re(non_empty, re);
                    auto children = term_children(str_in_re);
                    std::vector<string_term> args;
                    for(auto& c: children) args.push_back(c);
                    handle_membership(string_constraint{
                        constraint_type::membership, 
                        str_in_re, 
                        args,
                        true, 
                        constraint.source_literal
                    });
                }else{
                    cm_->str_diseq_todo_.push_back(constraint);
                    return;
                    Term v = term_manager_->mk_var(core::types::kStringSortId, "__in_re");
                    // if(cm_->term_to_var.find(non_empty)!=cm_->term_to_var.end()){
                    //     v = cm_->term_to_var[non_empty];
                    // }else cm_->term_to_var[non_empty]=v;

                    Term eq_term = term_manager_->mk_eq(non_empty, v);
                    Term str_in_re = term_manager_->mk_str_in_re(v, re);
                    handle_eq(string_constraint{
                        constraint_type::equality, 
                        eq_term, 
                        {v, non_empty},
                        false, 
                        constraint.source_literal
                    });
                    auto children = term_children(str_in_re);
                    std::vector<string_term> args;
                    for(auto& c: children) args.push_back(c);
                    handle_membership(string_constraint{
                        constraint_type::membership, 
                        str_in_re, 
                        args,
                        true, 
                        constraint.source_literal
                    });
                }
            }
            if(!fl)
                cm_->str_diseq_todo_.push_back(constraint);

            // lm_->infer_from_equality(
            //     constraint.args[0].term, 
            //     constraint.args[1].term
            // );
        }
    }

    bool can_be_written_to_eq(Term& term){
        auto re = term_children(term)[1];
        std::vector<Term> tmp;
        if(term_kind(re)==Kind::RE_CONCAT){
            auto chlidren = term_children(re);
            for(auto c:chlidren){
                if(term_kind(c)==Kind::RE_ALL){
                    auto var = term_manager_->mk_var(core::types::kStringSortId, "__in_re_to_eq_var");
                    tmp.push_back(var);
                }else if(term_kind(c)==Kind::STR_TO_RE){
                    tmp.push_back(term_children(c)[0]);
                }else return false;
            }
        }else return false;
        term = term_manager_->mk_eq(term_children(term)[0], term_manager_->mk_str_concat(tmp));
        return true;
    }

    void handle_membership(const string_constraint& constraint) {
        if(!cm_->str_eq_todo_.empty()||!cm_->str_diseq_todo_.empty()||!cm_->conversion_todo_.empty()){
            Term tmp = constraint.root;
            if(!constraint.negative && can_be_written_to_eq(tmp)){
                handle_eq(string_constraint{
                    constraint_type::equality, 
                    tmp, 
                    {term_children(tmp)[0], term_children(tmp)[1]},
                    false, 
                    constraint.source_literal
                });
                return;
            }
        }
        if(!cm_->membership_todo_.contains(constraint)){
            cm_->membership_todo_.push_back(constraint);
        } 
    }
    void handle_contains(const string_constraint& constraint) {
        if(constraint.negative){
            Term haystack = term_children(constraint.root)[0];
            Term needle = term_children(constraint.root)[1];
            if(!term_is_string_literal(needle)&&!(term_is_string_literal(haystack)&&term_string_value(haystack).size()==1)){
                cm_->not_contains_todo_.push_back(constraint);
                return;
            }
            int x = cnf_container_->get_or_create_literal(constraint.root,true);
            if(x!=-1&&literals.contains(x)){
                already_conflict = true;
                return;
            }else{
                if(term_is_string_literal(needle)){
                     Term re_term = term_manager_->mk_re_concat({
                        term_manager_->mk_re_all(),
                        term_manager_->mk_str_to_re(needle),
                        term_manager_->mk_re_all()
                    }
                    );
                    Term arg = haystack;
                    if(!term_is_variable(arg)){
                        arg = term_manager_->mk_var(core::types::kStringSortId, "__contains_arg");
                        Term eq_term = term_manager_->mk_eq(arg, haystack);
                        handle_eq(string_constraint{
                            constraint_type::equality, 
                            eq_term, 
                            {arg, haystack},
                            false, 
                            constraint.source_literal
                        });
                    }
                    Term str_in_re = term_manager_->mk_str_in_re(arg, re_term);
                    auto children = term_children(str_in_re);
                    std::vector<string_term> args;
                    for(auto& c: children) args.push_back(c);
                    handle_membership(string_constraint{
                        constraint_type::membership, 
                        str_in_re, 
                        args,
                        true, 
                        constraint.source_literal
                    });
                }else{
                    Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
                    Term re_term = term_manager_->mk_re_union({
                        term_manager_->mk_str_to_re(empty),
                        term_manager_->mk_str_to_re(haystack)
                    }
                    );
                    Term arg = needle;
                    if(!term_is_variable(arg)){
                        arg = term_manager_->mk_var(core::types::kStringSortId, "__contains_arg");
                        Term eq_term = term_manager_->mk_eq(arg, needle);
                        handle_eq(string_constraint{
                            constraint_type::equality, 
                            eq_term, 
                            {arg, needle},
                            false, 
                            constraint.source_literal
                        });
                    }
                    Term str_in_re = term_manager_->mk_str_in_re(arg, term_manager_->mk_str_to_re(haystack));
                    // std::cout<<term_to_string(str_in_re)<<"\n";
                    auto children = term_children(str_in_re);
                    std::vector<string_term> args;
                    for(auto& c: children) args.push_back(c);
                    handle_membership(string_constraint{
                        constraint_type::membership, 
                        str_in_re, 
                        args,
                        true, 
                        constraint.source_literal
                    });
                }
            }

        }
        else{
            Term haystack = term_children(constraint.root)[0];
            Term needle = term_children(constraint.root)[1];
            if(term_is_string_literal(needle)){
                Term re_term = term_manager_->mk_re_concat({
                        term_manager_->mk_re_all(),
                        term_manager_->mk_str_to_re(needle),
                        term_manager_->mk_re_all()
                    }
                );
                Term arg = haystack;
                if(!term_is_variable(arg)){
                    arg = term_manager_->mk_var(core::types::kStringSortId, "__contains_arg");
                    Term eq_term = term_manager_->mk_eq(arg, haystack);
                    handle_eq(string_constraint{
                        constraint_type::equality, 
                        eq_term, 
                        {arg, haystack},
                        false, 
                        constraint.source_literal
                    });
                }
                Term str_in_re = term_manager_->mk_str_in_re(arg, re_term);
                auto children = term_children(str_in_re);
                std::vector<string_term> args;
                for(auto& c: children) args.push_back(c);
                handle_membership(string_constraint{
                    constraint_type::membership, 
                    str_in_re, 
                    args,
                    false, 
                    constraint.source_literal
                });
                return;
            }
            if(term_is_string_literal(haystack)&&term_string_value(haystack).size()==1){
                Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
                    Term re_term = term_manager_->mk_re_union({
                        term_manager_->mk_str_to_re(empty),
                        term_manager_->mk_str_to_re(haystack)
                    }
                    );
                    Term arg = needle;
                    if(!term_is_variable(arg)){
                        arg = term_manager_->mk_var(core::types::kStringSortId, "__contains_arg");
                        Term eq_term = term_manager_->mk_eq(arg, needle);
                        handle_eq(string_constraint{
                            constraint_type::equality, 
                            eq_term, 
                            {arg, needle},
                            false, 
                            constraint.source_literal
                        });
                    }
                    Term str_in_re = term_manager_->mk_str_in_re(arg, term_manager_->mk_str_to_re(haystack));
                    // std::cout<<term_to_string(str_in_re)<<"\n";
                    auto children = term_children(str_in_re);
                    std::vector<string_term> args;
                    for(auto& c: children) args.push_back(c);
                    handle_membership(string_constraint{
                        constraint_type::membership, 
                        str_in_re, 
                        args,
                        false, 
                        constraint.source_literal
                    });
            }
        }
    }



    void extract_constraint(bool use_new = false){
        cm_->clear_constraints();
        arrangement_graph_->reset();
        if(!use_new)
            lm_->reset();
        // std::cout<<"Enter Extraction\n";
        already_conflict = false;
        std::vector<Term> non_len_tmp;
        std::vector<Term> len_tmp;
        for(auto i:assertions.vector()){
            bool value = false;
            if(term_kind(i)==Kind::NOT){
                value = true;
                i = term_children(i)[0];
            }
            int lit = -1;
            if(cnf_container_->get_cnf_mapper()->contains(i)){
                lit = term_to_literal(i);
            }
            // std::cout<<"Extracting constraint from "<<term_to_string(i)<<" with literal "<<lit<<" assigned to "<<(value?"true":"false")<<"\n";
            auto constraint = cm_->parse_string_constraint(lit, i, value);
            if(lit!=-1&&!cnf_container_->get_cnf_mapper()->contains(constraint.root)){
                cnf_container_->get_cnf_mapper()->insert(constraint.root, lit);
                cnf_container_->get_cnf_mapper()->insert(term_manager_->mk_not(constraint.root), -lit);
            }
            i = value?term_manager_->mk_not(constraint.root):constraint.root;

            if(contain_length(i)||term_theory(i) == mocha::TermTheory::Arith){
                if(!ignore_literals_.contains(lit)){
                    if(!value) tmp_lits.insert(lit);
                    else tmp_lits.insert(-lit);
                }

                auto j = i;
                if(term_kind(i)==Kind::NOT){
                    j = term_children(i)[0];
                }
                if(cnf_container_->get_cnf_mapper()->contains(j)){
                    len_tmp.push_back(i);
                }
            }
            non_len_tmp.push_back(i);
        }


        for(auto i:assertions.vector()){
            bool fl = false;
            Term str,var;
            if(term_kind(i)==Kind::EQ){
                str= term_children(i)[0];
                var = term_children(i)[1];
                if(term_is_string_literal(str)&&term_is_variable(var)){
                    fl = true;
                }
                if(term_is_string_literal(var)&&term_is_variable(str)){
                    fl = true;
                    std::swap(str,var);
                }
            }
            if(fl){
                int val = term_string_value(str).to_int();
                for(auto conv: cm_->conversion_todo_){
                    // std::cout<<term_to_string(conv.str)<<" "<<term_to_string(conv.num)<<"\n";
                    if(conv.str==var){
                        // std::cout<<"Infer from equality and conversion: "<<term_to_string(conv.str)<<" == "<<term_to_string(conv.num)<<" with value "<<val<<"\n";
                        lm_->add(string_constraint{
                                constraint_type::equality, 
                                term_manager_->mk_eq(conv.num, term_manager_->mk_int(val)), 
                                {conv.num, term_manager_->mk_int(val)},
                                false, 
                                -1
                            });
                        }
                    }
                }
        }

        Assertions tmp(non_len_tmp);
        tmp.remove_duplicates();
        
        mocha::preprocessing::Preprocessor preprocessor(term_manager_);
        // for(auto i:tmp.view()){
        //     std::cout<<term_to_string(i)<<"\n"; 
        // }

        // std::cout<<"========\n";

        preprocessor.preprocess_assertions(tmp,true);        
        preprocessor.preprocess_assertions(tmp,true);
        //  for(auto i:tmp.view()){
        //     std::cout<<term_to_string(i)<<"\n"; 
        // }

        // std::cout<<"========\n";
        // exit(0);
        
        for(auto i:tmp.view()){
            if(i==term_manager_->kFalse()){
                tmp.markConflict();
                break;
            }   
        }
        if(tmp.inConflict()){
            already_conflict = true;
            return;
        }

       

        tmp.remove_duplicates();
        tmp.remove_true();
        
        tmp.sort();
        // for(auto i:tmp.view()){
        //     std::cout<<term_to_string(i)<<"\n"; 
        // }

        // std::cout<<"========\n";
        // exit(0);
        bool _built = false;
        for(auto i:len_tmp){
            bool value = false;
            if(term_kind(i)==Kind::NOT){
                value = true;
                i = term_children(i)[0];
            }
            int lit = -1;
            if(cnf_container_->get_cnf_mapper()->contains(i)){
                lit = term_to_literal(i);
            }
            assert(lit!=-1);
            auto constraint = cm_->parse_string_constraint(lit, i, value);
            lm_->add(constraint);
            if(lm_->already_conflict){
                already_conflict = true;
                break;
            }
        }
        // for(auto i:cm_->term_to_var){
        //     std::cout<<term_to_string(i.first)<<" -> "<<term_to_string(i.second)<<"\n";
        // }

        for(auto i:tmp.view()){
            bool value = false;
            if(term_kind(i)==Kind::NOT){
                value = true;
                i = term_children(i)[0];
            }
            int lit = -1;
            if(cnf_container_->get_cnf_mapper()->contains(i)){
                lit = term_to_literal(i);
            }
            auto constraint = cm_->parse_string_constraint(lit, i, value);
            if(contain_length(constraint.root)||term_theory(constraint.root) == mocha::TermTheory::Arith){
                // assert(lit != -1);
                constraint.source_literal=-1;
                lm_->add(constraint);
                if(lm_->already_conflict){
                    already_conflict = true;
                    break;
                }
                continue;
            }
            switch (constraint.type) {
                case constraint_type::equality:
                    handle_eq(constraint);
                    break;
                case constraint_type::disequality: {
                    if(!_built)arrangement_graph_->build_var_to_eq(), _built=true;
                    int res = arrangement_graph_->add_disequality(
                        constraint.args[0].term, 
                        constraint.args[1].term, 
                        constraint.source_literal
                    );
                    if(res==0){
                        handle_diseq(constraint);
                    }
                    if(res==20){
                        already_conflict = true;
                    }
                    break;
                }
                // case constraint_type::membership:
                //     handle_membership(constraint);
                //     break;
                case constraint_type::contains:
                    handle_contains(constraint);
                    break;
                default:
                    // Other constraint types not yet implemented
                    // std::cout<<term_to_string(i)<<" assigned to "<<(value?"true":"false")<<"\n";
                    // throw std::runtime_error("Unsupported constraint type in extract_constraint");           
                    break;
            }
        }

        for(auto i:tmp.view()){
            bool value = false;
            if(term_kind(i)==Kind::NOT){
                value = true;
                i = term_children(i)[0];
            }
            int lit = -1;
            if(cnf_container_->get_cnf_mapper()->contains(i)){
                lit = term_to_literal(i);
            }
            auto constraint = cm_->parse_string_constraint(lit, i, value);
            if(contain_length(constraint.root)||term_theory(constraint.root) == mocha::TermTheory::Arith){
                continue;
            }
            switch (constraint.type) {
                case constraint_type::membership:
                    handle_membership(constraint);
                    break;
                default:
                    // Other constraint types not yet implemented
                    // std::cout<<term_to_string(i)<<" assigned to "<<(value?"true":"false")<<"\n";
                    // throw std::runtime_error("Unsupported constraint type in extract_constraint");           
                    break;
            }
        }
        // cm_->cut_eq_by_len();
        
    }

    void len_light_check(Term var, int& lo, int& hi,LenNode pre_node){
        // std::cout<<pre_node.to_string()<<"\n";
        Term len_var = term_manager_->mk_str_length(var);
        // len_var > need_length_limit?
        Term len_constraint = term_manager_->mk_leq(term_manager_->mk_int(lo),len_var);
        Term len_constraint2 = term_manager_->mk_leq(len_var,term_manager_->mk_int(hi));
        // auto tmp_node = lm_->get_lengths();
        LenNode tmp = LenNode(LenNodeType::AND,{term_to_len_node(len_constraint),term_to_len_node(len_constraint2),pre_node});
        if(hi==-1){
            tmp = LenNode(LenNodeType::AND,{term_to_len_node(len_constraint),pre_node});
        }
        // std::cout<<tmp.to_string()<<"\n";
        auto length_constraint = build_length_context(tmp);
        // std::cout<<lo<<" "<<hi<<"\n";
        int res = lm_->check_len_sat(length_constraint);
        if(res==10){
            return;
        }else{
            lo = -1;
            hi = -1;
            return;
        }
    }

    void explore_var_len(){

        auto to_atom_concat = [&](Term t) -> std::pair<std::vector<Term>, bool>{
            std::vector<Term> tmp;
            std::stack<Term> s;
            if(term_is_string_literal(t)&&term_string_value(t).empty()){
                return {{}, true};
            }
            s.push(t);
            while(!s.empty()){
                auto now = s.top(); s.pop();
                if(term_is_variable(now)||term_is_string_literal(now)){
                    tmp.push_back(now);
                }else if(term_kind(now)==Kind::STR_CONCAT){
                    auto children = term_children(now);
                    for(auto it = children.rbegin(); it!=children.rend(); it++){
                        if(term_is_string_literal(*it)&&term_string_value(*it).empty()){
                            continue;
                        }
                        s.push(*it);
                    }
                }else{
                    if(cm_->term_to_var.find(now)==cm_->term_to_var.end())
                        return {{}, false};
                    if(term_is_string_literal(cm_->term_to_var[now])&&term_string_value(cm_->term_to_var[now]).empty()){
                        continue;
                    }
                    tmp.push_back(cm_->term_to_var[now]);
                }
            }
            return {tmp,true};
        };
        // we use binary to search to find possible range of vars

        auto eqs= cm_->str_eq_todo_;
        auto tmp_classes = arrangement_graph_->get_equivalence_class();
        LenNode pre_node = LenNode(LenNodeType::AND,{lm_->get_lengths()});
        for(auto clas:tmp_classes){
            if(clas.size()==1) continue;
            for(int i=0;i<clas.size();i++){
                int fl = 0;
                LenNode l_node = LenNode(LenNodeType::PLUS,{LenNode(0)});
                auto children_l = term_children(clas[i]);
                if(children_l.empty()){
                    if(term_is_variable(clas[i])){
                        Term len_var = term_manager_->mk_str_length(clas[i]);
                        l_node.succ.push_back(term_to_len_node(len_var));
                        Term len_geq_zero = term_manager_->mk_leq(term_manager_->mk_int(0), len_var);
                        pre_node.succ.push_back(term_to_len_node(len_geq_zero));
                    }else if(term_is_string_literal(clas[i])){
                        int tmp = term_string_value(clas[i]).size();
                        l_node.succ.push_back(LenNode(tmp));
                    }else{
                        fl = 1;
                    }
                }
                for(auto& c: children_l){
                    if(term_is_variable(c)){
                        Term len_var = term_manager_->mk_str_length(c);
                        l_node.succ.push_back(term_to_len_node(len_var));
                        Term len_geq_zero = term_manager_->mk_leq(term_manager_->mk_int(0), len_var);
                        pre_node.succ.push_back(term_to_len_node(len_geq_zero));
                    }else if(term_is_string_literal(c)){
                       int tmp = term_string_value(c).size();
                        l_node.succ.push_back(LenNode(tmp));
                    }else{
                        fl = 1;
                    }
                }
                if(fl) continue;
                for(int j=i+1;j<clas.size();j++){
                    LenNode r_node = LenNode(LenNodeType::PLUS,{LenNode(0)});
                    auto children_r = term_children(clas[j]);
                    if(children_r.empty()){
                        if(term_is_variable(clas[j])){
                            Term len_var = term_manager_->mk_str_length(clas[j]);
                            Term len_geq_zero = term_manager_->mk_leq(term_manager_->mk_int(0), len_var);
                            pre_node.succ.push_back(term_to_len_node(len_geq_zero));
                            r_node.succ.push_back(term_to_len_node(len_var));
                        }else if(term_is_string_literal(clas[j])){
                            int tmp = term_string_value(clas[j]).size();
                            r_node.succ.push_back(LenNode(tmp));
                        }else{
                            fl = 1;
                        }
                    }
                    for(auto& c: children_r){
                        if(term_is_variable(c)){
                            Term len_var = term_manager_->mk_str_length(c);
                            r_node.succ.push_back(term_to_len_node(len_var));
                            Term len_geq_zero = term_manager_->mk_leq(term_manager_->mk_int(0), len_var);
                            pre_node.succ.push_back(term_to_len_node(len_geq_zero));
                        }else if(term_is_string_literal(c)){
                        int tmp = term_string_value(c).size();
                            r_node.succ.push_back(LenNode(tmp));
                        }else{
                            fl = 1;
                        }
                    }
                    if(!fl){
                        LenNode eq_node = LenNode(LenNodeType::EQ, {l_node, r_node});
                        pre_node.succ.push_back(eq_node);
                    }
                }
            }
        }
        std::unordered_set<Term> visited;
        for(auto clas:tmp_classes){
            if(clas.size()==1) continue;
            for(int i=0;i<clas.size();i++){
                for(int j=i+1;j<clas.size();j++){
                    Term lhs = clas[i], rhs = clas[j];
                    auto [l_concat, l_ok] = to_atom_concat(lhs);
                    auto [r_concat, r_ok] = to_atom_concat(rhs);
                    if(l_ok&&r_ok&&!l_concat.empty()&&!r_concat.empty()){
                        for(const auto& tl:l_concat){
                            if(term_is_variable(tl)){
                                if(visited.contains(tl)) continue;
                                visited.insert(tl);
                                int mi = 1,hi = -1;
                                // len_light_check(tl, mi, hi,pre_node);
                                if(mi==-1){
                                    Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
                                    Term eq_term = term_manager_->mk_eq(tl, empty);
                                    handle_eq(string_constraint{
                                        constraint_type::equality, 
                                        eq_term, 
                                        {tl, empty},
                                        false, 
                                        -1
                                    });
                                }
                            }
                        }
                        for(const auto& tl:r_concat){
                            if(term_is_variable(tl)){
                                if(visited.contains(tl)) continue;
                                visited.insert(tl);
                                int mi = 1,hi = -1;
                                // len_light_check(tl, mi, hi,pre_node);
                                if(mi==-1){
                                    // std::cout<<term_to_string(tl)<<" can be empty\n";
                                    Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
                                    Term eq_term = term_manager_->mk_eq(tl, empty);
                                    handle_eq(string_constraint{
                                        constraint_type::equality, 
                                        eq_term, 
                                        {tl, empty},
                                        false, 
                                        -1
                                    });
                                }
                            }
                        }
                        if(term_is_string_literal(l_concat[0])){
                            std::swap(l_concat, r_concat);
                        }
                        if(term_is_variable(l_concat[0])&&term_is_string_literal(r_concat[0])){
                            int need_length_limit =std::min((int)term_string_value(r_concat[0]).size(),10);
                            Term var = l_concat[0];
                            int lo = need_length_limit, hi = 100000,mi = 0;
                            int lo2 = need_length_limit+1;
                            len_light_check(var, mi, lo,pre_node);
                            len_light_check(var,lo2,hi,pre_node);// here may need to be modified
                            if(mi!=-1&&lo2==-1){
                                std::vector<int> possible_length;
                                for(int i = 0;i<=need_length_limit;i++){
                                    int tmp_lo = i, tmp_hi = i;
                                    len_light_check(var, tmp_lo, tmp_hi,pre_node);
                                    if(tmp_lo!=-1){
                                        possible_length.push_back(i);
                                    }
                                }
                                if(possible_length.size()==1){
                                    // var = prefix with possible_length[0] of r_concat[0]
                                    auto prefix = term_string_value(r_concat[0]).substr(0, possible_length[0]);
                                    Term prefix_term = term_manager_->make_literal(prefix.encode(), core::types::kStringSortId, false, prefix);
                                    Term eq_term = term_manager_->mk_eq(var, prefix_term);
                                    handle_eq(string_constraint{
                                        constraint_type::equality, 
                                        eq_term, 
                                        {var, prefix_term},
                                        false, 
                                        -1
                                    });
                                }
                            }
                        }
                    }
                }
            }
            
        }
    }
    
    bool contain_length(Term term){
        if(term_is_int_literal(term)){
            return true;
        }
        if(term_is_variable(term)&&term_is_int(term)){
            return true;
        }
        if(term_kind(term)==Kind::STR_LENGTH){
            return true;
        }
        bool fl = false;
        for(const auto& c: term_children(term)){
            if(!contain_length(c)) return false;
            else fl = true;
        }
        return fl;
    }

    void notify_assignment(core::theories::literal_id lit, bool value) {
        if(!cnf_container_->get_cnf_mapper()->contains(lit)){
            return;
        }
        int lite = abs(lit);
        if(!value) lite= -lite;
        
        mocha::Term term = (*cnf_container_->get_cnf_mapper())[lit];
        if(core_literals_.contains(lit)||core_literals_.contains(-lit)){
            tmp_lits.insert(lite);
        }
        
        // if(term_is_variable(term)){
        //     tmp_lits.insert(lit);
        // }
        if(literals.contains(lite)){
            // std::cout<<"remove "<<tmp_lit<<"\n";
            return;
        }
        int tmp_lit = lit;
        if(!value) tmp_lit = -tmp_lit;
        if(ignore_terms_.find(tmp_lit)!=ignore_terms_.end()){
            // std::cout<<"Notify assignment: literal"<<lit<<" assigned to "<<(value?"true":"false")<<" for term "<<term_to_string(term)<<"\n";
            // std::cout<<"ignore "<<tmp_lit<<"\n";
            return;
        }
        // else{
            // std::cout<<"Notify assignment: literal"<<lit<<" assigned to "<<(value?"true":"false")<<" for term "<<term_to_string(term)<<"\n";
        //     std::cout<<"ignore "<<tmp_lit<<"\n";
        // }
        
        if(term_kind(term)==Kind::AND||term_kind(term)==Kind::OR||term_kind(term)==Kind::XOR||term_kind(term)==Kind::ITE||term_is_variable(term)){
            return;
        }
        // std::cout<<"Notify assignment: literal"<<lit<<" assigned to "<<(value?"true":"false")<<" for term "<<term_to_string(term)<<"\n";
        
        
        if(built_terms_.find(term)!=built_terms_.end()){
            if(term_kind(term)==Kind::STR_CONTAINS){
                // if(value) return;
            }else{
                return;
            }
        }
        
        literals.push_back(lite);
        mocha::Term assertion = value?term:term_manager_->mk_not(term);
        assertions.push_back(assertion);
        // std::cout<<term_to_string(term)<<" assigned to "<<(value?"true":"false")<<"\n";
    }
    
    void notify_backtrack(size_t new_level) {
        // cm_->backtrack(new_level);
        //todo:
        assertions.clear();
        new_assertions.clear();
        literals.clear();
        // assertions.backtrack(new_level);
        // literals.backtrack(new_level);

        // std::cout<<literals.size()<<" literals after backtrack\n";
        // for(auto i:literals){
        //     std::cout<<"still have "<<i<<"\n";
        // }
        // lm_->backtrack(new_level);
    }
    void notify_new_decision_level() {
        // cm_->new_decision_level();
        assertions.new_decision_level();
        // literals.new_decision_level();
        literals.clear();
        // lm_->new_decision_level();
    }
    void push() {/*will be deleted */}
    void pop() {/*will be deleted */}



    void build_contains(const Term& term) { 
        if(built_terms_.find(term)!=built_terms_.end()) return;
        built_terms_.insert(term);
        //todo:
        auto check_term = [&](Term& term) ->std::pair<bool, Term> {
            if(term_kind(term)==Kind::STR_SUBSTR){
                auto children = term_children(term);
                if(term_is_int_literal(children[1])&&term_int_value(children[1])==0){
                    if(term_kind(children[2])==Kind::STR_INDEXOF){
                        auto indexof_children = term_children(children[2]);
                        if(indexof_children[0]==children[0]){
                            if(term_is_int_literal(indexof_children[2])&&term_int_value(indexof_children[2])==0){
                                return {true, indexof_children[1]};
                            }
                        }
                    }
                }
            }
            return {false, term};
        };
        
        Term haystack = term_children(term)[0];
        Term needle = term_children(term)[1];
        Term str_len = term_manager_->mk_str_length(haystack);
        build_str_length(str_len);
        Term need_len = term_manager_->mk_str_length(needle);
        build_str_length(need_len);
        if(cm_->term_to_var.find(haystack)!=cm_->term_to_var.end()){
            haystack = cm_->term_to_var[haystack];
        }
        if(cm_->term_to_var.find(needle)!=cm_->term_to_var.end()){
            needle = cm_->term_to_var[needle];
        }
        TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(haystack.context()));

        Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
        Term haystacl_eq_empty = term_manager->mk_eq(haystack, empty);
        int lit_empty = term_to_literal(haystacl_eq_empty);
        core_literals_.insert(lit_empty);
        if(term_is_string_literal(haystack)&&!term_string_value(haystack).empty()){
            cnf_container_->add_cnf_clause({-lit_empty});
        }
        // ignore_terms_.insert(-lit_empty);
        int lit = term_to_literal(term);
        core_literals_.insert(lit);
        // true
        auto [success, idx_term] = check_term(haystack); 
        if(success&&term_is_string_literal(needle)&&term_string_value(needle).size()>=1){
            // (contains (str.substr value2 0 (str.indexof value2 A 0) B)
            if(term_is_string_literal(needle)&&term_is_string_literal(idx_term)){
                // contains(x,"a") => str.in_re x re.all (str.to_re "a") re.all
                Term re_all = term_manager->mk_re_all();
                Term in_re_term = term_manager->mk_str_in_re(term_children(haystack)[0], term_manager->mk_re_concat({re_all, term_manager->mk_str_to_re(needle),re_all,term_manager->mk_str_to_re(idx_term), re_all}));
                build_str_in_re(in_re_term);
                int lit_in_re = term_to_literal(in_re_term);
                ignore_terms_.insert(-lit_in_re);
                cnf_container_->add_cnf_clause({-term_to_literal(term), lit_in_re});
                cnf_container_->add_cnf_clause({term_to_literal(term), -lit_in_re});
                Term index_of_term = term_children(haystack)[2];
                build_str_indexof(index_of_term);
                Term index_var = cm_->term_to_var[index_of_term];
                Term neg_one = term_manager_->make_literal(std::to_string(-1), core::types::kIntSortId,false);
                Term index_eq_neg_one = term_manager->mk_eq(index_var, neg_one);
                int lit2 = term_to_literal(index_eq_neg_one);
                cnf_container_->add_cnf_clause({-term_to_literal(term), -lit2});
                cnf_container_->add_cnf_clause({-lit, -lit_empty});
                return;
            }
            // value2 = prefix_ ++ B ++ middle_ ++ A ++ suffix_
            Term prefix_ = term_manager->mk_var(core::types::kStringSortId, "__contains_p");
            Term middle_ = term_manager->mk_var(core::types::kStringSortId, "__contains_m");
            Term suffix_ = term_manager->mk_var(core::types::kStringSortId, "__contains_s");
            Term concat1 = term_manager->mk_str_concat({prefix_, needle, middle_, idx_term, suffix_});
            Term eq_term = term_manager->mk_eq(term_children(haystack)[0], concat1);
            int lit = term_to_literal(eq_term);
            // add clause contains_term <-> eq_term
            cnf_container_->add_cnf_clause({-term_to_literal(term), lit});
            cnf_container_->add_cnf_clause({term_to_literal(term), -lit});
            ignore_terms_.insert(-lit_empty);

        }else{
            if(term_is_string_literal(needle)&&term_string_value(needle).size()>=1){
                // contains(x,"a") => str.in_re x re.all (str.to_re "a") re.all
                Term re_all = term_manager->mk_re_all();
                Term in_re_term = term_manager->mk_str_in_re(haystack, term_manager->mk_re_concat({re_all, term_manager->mk_str_to_re(needle), re_all}));
                build_str_in_re(in_re_term);
                int lit = term_to_literal(in_re_term);
                cnf_container_->add_cnf_clause({-term_to_literal(term), lit});
                cnf_container_->add_cnf_clause({term_to_literal(term), -lit});
                cnf_container_->add_cnf_clause({-lit, -lit_empty});
                return;
            }
            //todo: str.at version
            Term prefix_ = term_manager->mk_var(core::types::kStringSortId, "__contains_l");
            Term suffix_ = term_manager->mk_var(core::types::kStringSortId, "__contains_r");
            Term concat1 = term_manager->mk_str_concat({prefix_, needle, suffix_});
            Term eq_term = term_manager->mk_eq(haystack, concat1);
            ignore_terms_.insert(-lit_empty);
            int lit = term_to_literal(eq_term);
            ignore_terms_.insert(-lit);
            // add clause contains_term <-> eq_term
            cnf_container_->add_cnf_clause({-term_to_literal(term), lit});
            cnf_container_->add_cnf_clause({term_to_literal(term), -lit});
        }
        
        Term need_len_le_hay_len = term_manager_->mk_leq(need_len, str_len);
        int lit_len = term_to_literal(need_len_le_hay_len);
        cnf_container_->add_cnf_clause({-lit, lit_len});
        
    }

    void build_not_contains(const Term& term) {
        built_terms_.insert(term_manager_->mk_not(term));
        Term haystack = term_children(term)[0];
        Term needle = term_children(term)[1];
        TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(haystack.context()));        

        //false
        if(term_is_string_literal(needle)){
            Term in_re_term = term_manager->mk_str_in_re(haystack,
                term_manager->mk_re_concat({term_manager->mk_re_all(),
                term_manager->mk_str_to_re(needle), term_manager->mk_re_all()})
            );
            build_str_in_re(in_re_term);
            int lit = term_to_literal(in_re_term);
            // add clause not contains_term <-> not in_re_term
            int ori_li = term_to_literal(term);
            core_literals_.insert(ori_li);
            ignore_terms_.insert(-ori_li);
            cnf_container_->add_cnf_clause({-ori_li, lit});
            cnf_container_->add_cnf_clause({ori_li, -lit});
        }else if(term_is_string_literal(haystack)&&term_string_value(haystack).size()==1){
            // todo: For more complex version, we build the SAM of string literal
            // not contains("a",t) => not t in_re "a"

            Term empty = term_manager->make_literal("", core::types::kStringSortId, false, utils::mstring{});
            Term re_term = term_manager->mk_re_union({
                term_manager->mk_str_to_re(empty),
                term_manager->mk_str_to_re(haystack)
            }
            );
            Term in_re_term = term_manager->mk_str_in_re(needle, re_term);
            build_str_in_re(in_re_term);
            int lit= term_to_literal(term_manager->mk_not(in_re_term));
            // add clause not contains_term -> not in_re_term
            int ori_li = term_to_literal(term);
            core_literals_.insert(ori_li);
            ignore_terms_.insert(-ori_li);
            cnf_container_->add_cnf_clause({ori_li, lit});
            cnf_container_->add_cnf_clause({-ori_li, -lit});
        }
    }

    void build_replace_all(const Term& term) {
        if(built_terms_.find(term)!=built_terms_.end()) return;
        built_terms_.insert(term);
        TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(term.context()));
        Term v = term_manager->mk_var(core::types::kStringSortId, "__rep_all");
        if(cm_->term_to_var.find(term)==cm_->term_to_var.end()){
            cm_->term_to_var[term]=v;
        }else v = cm_->term_to_var[term];
        Term eq_term = term_manager->mk_eq(v,term);
        // std::cout<<"build replace all for "<<term_to_string(term)<<"\n";
        // std::cout<<term_to_string(v)<<"\n";
        int lit = cnf_container_->get_or_create_literal(eq_term);
        cm_->keep_ori.insert(lit);
        core_literals_.insert(lit);
        cnf_container_->add_cnf_clause({lit});
    }

    void tightest_prefix(Term s, Term x, std::vector<int> neg_assumptions) {
        Term empty_term = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
        int x_eq_emp = term_to_literal(term_manager_->mk_eq(x, empty_term));

        if (term_is_string_literal(s)) {
            utils::mstring str = term_string_value(s);
            if (str.size() == 0) {
                neg_assumptions.push_back(x_eq_emp);
                cnf_container_->add_cnf_clause(neg_assumptions);
            } else {
                // s != epsilon, we only need 'not(s = eps) -> neg_assumptions || not(contains(x.s1, s))'
                // where s1=s[0:-2] and we know that not(s = eps) is true
                auto ss = str.substr(0,str.size()-1);
                Term s1 = term_manager_->make_literal(ss.encode(), core::types::kStringSortId, false, ss);
                auto cnt = term_manager_->mk_str_contains(term_manager_->mk_str_concat({x, s1}), s);
                // build_contains(cnt);
                build_not_contains(cnt);
                int lit = term_to_literal(cnt);
                neg_assumptions.push_back(-lit);
                cnf_container_->add_cnf_clause(neg_assumptions);
            }
        } else {
            // s is not string literal, we need to add all 4 theory axioms
            // we set (s = eps) for the first 3 theory axioms
            int s_eq_emp = term_to_literal(term_manager_->mk_eq(s, empty_term));
            neg_assumptions.push_back(s_eq_emp);

            // not(s = eps) -> neg_assumptions || s = s1.s2
            Term s1 = term_manager_->mk_var(core::types::kStringSortId, "tightest_prefix_first");
            Term s2 = term_manager_->mk_var(core::types::kStringSortId, "tightest_prefix_last");
            Term s1s2 = term_manager_->mk_str_concat({s1, s2});
            auto eq = term_manager_->mk_eq(s, s1s2);
            neg_assumptions.push_back(term_to_literal(eq));
            cnf_container_->add_cnf_clause(neg_assumptions);

            // not(s = eps) -> neg_assumptions || s2 in re.allchar (is a single character)
            Term re = term_manager_->mk_str_in_re(s2, term_manager_->mk_re_allchar());
            neg_assumptions.back() = term_to_literal(re);
            cnf_container_->add_cnf_clause(neg_assumptions);

            // not(s = eps) -> neg_assumptions || not(contains(x.s1, s))
            auto tmpcnt= term_manager_->mk_str_contains(term_manager_->mk_str_concat({x, s1}), s);
            // build_contains(tmpcnt);
            build_not_contains(tmpcnt);
            neg_assumptions.back() = -term_to_literal(tmpcnt);
            cnf_container_->add_cnf_clause(neg_assumptions);

            // (s = eps) && (x != eps) -> neg_assumptions
            // we need to change (s = eps) to not(s = eps)
            neg_assumptions[neg_assumptions.size() - 2] = -s_eq_emp;
            neg_assumptions.back() = x_eq_emp;
            cnf_container_->add_cnf_clause(neg_assumptions);
        }
    }

    void build_replace(const Term& term) {
        if(built_terms_.find(term)!=built_terms_.end()) return;
        built_terms_.insert(term);
        TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(term.context()));
        Term v = term_manager->mk_var(core::types::kStringSortId, "__rep");
        if(cm_->term_to_var.find(term)==cm_->term_to_var.end()){
            cm_->term_to_var[term]=v;
        }else v = cm_->term_to_var[term];

        Term eq_term = term_manager->mk_eq(v,term);
        int lit_eq = term_to_literal(eq_term);
        core_literals_.insert(lit_eq);
        // cm_->keep_ori.insert(lit_eq);
        ignore_terms_.insert(lit_eq);
        cnf_container_->add_cnf_clause({lit_eq});

        auto children = term_children(term);
        Term a = children[0];
        Term s = children[1];
        Term t = children[2];
        if(cm_->term_to_var.find(a)!=cm_->term_to_var.end()){
            a = cm_->term_to_var[a];
        }
        if(cm_->term_to_var.find(s)!=cm_->term_to_var.end()){
            s = cm_->term_to_var[s];
        }
        if(cm_->term_to_var.find(t)!=cm_->term_to_var.end()){
            t = cm_->term_to_var[t];
        }

        build_not_contains(term_manager->mk_str_contains(a, s));

        

        Term x =  term_manager->mk_var(core::types::kStringSortId, "replace_left");
        Term y = term_manager->mk_var(core::types::kStringSortId,"replace_right");
        Term xty = term_manager->mk_str_concat({x,t,y});
        Term xsy = term_manager->mk_str_concat({x,s,y});
        
        Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
        Term aeps = term_manager->mk_eq(a, empty);
        Term seps = term_manager->mk_eq(s, empty);
        Term teps = term_manager->mk_eq(t, empty);


        Term s_eq_t = term_manager->mk_eq(s,t);
        Term v_eq_a = term_manager->mk_eq(v,a);
        int s_t = term_to_literal(s_eq_t);
        if(term_is_string_literal(s)&&term_is_string_literal(t)){
            if(s!=t){
                cnf_container_->add_cnf_clause({-s_t});
                ignore_terms_.insert(-s_t);
            }else {
                cnf_container_->add_cnf_clause({s_t});
            }
        }else core_literals_.insert(s_t);
        
        int v_a = term_to_literal(v_eq_a);
        ignore_terms_.insert(-v_a);
        // cm_->keep_ori.insert(s_t); 
        // cm_->keep_ori.insert(v_a);
        // s = t -> v = a
        cnf_container_->add_cnf_clause({-s_t, v_a});

        
        int s_es = term_to_literal(seps);
        int t_es = term_to_literal(teps);
        if(term_is_string_literal(s)&&!term_string_value(s).empty()){
           cnf_container_->add_cnf_clause({-s_es});
        }
        if(term_is_string_literal(t)&&!term_string_value(t).empty()){
           cnf_container_->add_cnf_clause({-t_es});
        }
        
        core_literals_.insert(s_es);
        Term ta = term_manager->mk_str_concat({t,a});
        Term v_eq_t_a = term_manager->mk_eq(v,ta);
        //todo: add length
        int v_ta = term_to_literal(v_eq_t_a);
        if(term_is_string_literal(t)&&term_string_value(t).empty()){
            cnf_container_->add_cnf_clause({-v_ta,v_a});
            cnf_container_->add_cnf_clause({v_ta,-v_a});
            ignore_terms_.insert(-v_ta);
        }

        // ignore_terms_.insert(-v_ta);

        // cm_->keep_ori.insert(s_es); 
        // cm_->keep_ori.insert(v_ta);
        // s = "" -> v = t ++ a
        cnf_container_->add_cnf_clause({-s_es, v_ta});

        if(term_is_string_literal(t)&&!term_string_value(t).empty()){
            cnf_container_->add_cnf_clause({-v_ta,-v_a});
        }

        // if(term_is_string_literal(s)&&!term_string_value(s).empty())
        //     cnf_container_->add_cnf_clause({s_es, -v_ta});
        
        //todo: add specific

        // build_contains(term_manager->mk_str_contains(a, s)); // we do not need to buildthis

        // built_terms_.insert(term_manager->mk_str_contains(a, s));
        int cnt = term_to_literal(term_manager_->mk_str_contains(a, s));
        // cnf_container_->phase_literal(cnt, true);
        core_literals_.insert(cnt);
        int cnt2 = term_to_literal(term_manager_->mk_str_contains(v, t));
        core_literals_.insert(cnt2);

        // cnt->cnt2
        cnf_container_->add_cnf_clause({-cnt,cnt2});

        // s==t && cnt2 -> cnt
        cnf_container_->add_cnf_clause({-s_t, -cnt2, cnt});

        

        int a_es = term_to_literal(aeps);
        if(term_is_string_literal(a)&&!term_string_value(a).empty()){
           cnf_container_->add_cnf_clause({-a_es});
        }

        core_literals_.insert(a_es);
        // cm_->keep_ori.insert(a_es);


        // if both strings are explicit and cnt holds, extract exact lengths of the result.
        // if(m_util_s.str.is_string(s, str_a) && m_util_s.str.is_string(t, str_b) && str_a.length() >= str_b.length()) {
        //     cnf_container_->add_cnf_clause({~cnt, mk_literal(m.mk_eq(m_util_s.str.mk_length(v), m_util_a.mk_sub(m_util_s.str.mk_length(a), m_util_a.mk_int(str_a.length() - str_b.length()) )))});
        // }

        int cnt3 = term_to_literal(term_manager_->mk_str_contains(x, s));
        ignore_terms_.insert(cnt3);
        build_not_contains(term_manager_->mk_str_contains(x, s));
        core_literals_.erase(term_to_literal(term_manager_->mk_str_contains(x, s)));
        

        // a = x.s.y
        Term a_eq_xsy = term_manager->mk_eq(a, xsy);
        int a_xsy = term_to_literal(a_eq_xsy);
        cnf_container_->add_cnf_clause({-a_xsy,-cnt3});

        // cm_->keep_ori.insert(a_xsy);
        // v = x.t.y
        Term v_eq_xty = term_manager->mk_eq(v, xty);
        int v_xty = term_to_literal(v_eq_xty);
        // cm_->keep_ori.insert(v_xty);

        // contains(a,s) && a != eps && s != eps -> a = x.s.y
        cnf_container_->add_cnf_clause({-cnt, a_es, s_es, a_xsy});
        ignore_terms_.insert(-a_xsy);
        // contains(a,s) && a != eps && s != eps -> v = x.t.y
        cnf_container_->add_cnf_clause({-cnt, a_es, s_es, v_xty});
        ignore_terms_.insert(-v_xty);
        cnf_container_->add_cnf_clause({-v_xty,-cnt3});
        // s==t && a!=xsy -> v!=xty
        cnf_container_->add_cnf_clause({-s_t, a_xsy, -v_xty});
        //#Issue: slog_stranger_1830_sink.smt2
        cnf_container_->add_cnf_clause({-a_xsy, cnt});
        if(term_is_string_literal(s)&&term_is_string_literal(t)&&s!=t){
            // a = x.s.y -> v!=a
            cnf_container_->add_cnf_clause({-a_xsy, -v_a});
            cnf_container_->add_cnf_clause({-a_xsy, -v_ta});
        }
        cnf_container_->add_cnf_clause({-v_a, -v_ta,t_es});
        // (not s=t) and v=a -> (not a=x.s.y)
        cnf_container_->add_cnf_clause({s_t, -v_a, -a_xsy});

        // std::cout<<v_xty<<" "<<v_a<<" "<<a_xsy<<" "<<v_ta<<"\n";
        // arrangement_graph_->add_edge(a_xsy, -v_a);
        // arrangement_graph_->add_edge(a_xsy, -v_ta);
        arrangement_graph_->add_edge(v_xty, -v_a);
        arrangement_graph_->add_edge(v_xty, -v_ta);

        arrangement_graph_->add_edge(v_a, -v_ta);
        arrangement_graph_->add_edge(v_a, -v_xty);
        arrangement_graph_->add_edge(v_a, -a_xsy);

        arrangement_graph_->add_edge(v_ta, -v_a);
        arrangement_graph_->add_edge(v_ta, -v_xty);
        arrangement_graph_->add_edge(v_ta, -a_xsy);

        //todo: check correctness
        // contains(a,s) && a != eps && s != eps -> v!=a 
        cnf_container_->add_cnf_clause({-cnt, s_es, -v_a});
        cnf_container_->add_cnf_clause({-cnt, s_es, -v_ta});

        // v = a -> 
        // s=t OR (a==eps&&s!=eps) OR (not(contains(a,s))&&s!=eps)
        // add this since cadical may decide (v=a and s!=t)
        cnf_container_->add_cnf_clause({-v_a, s_t, a_es, -cnt, s_es});

        
        
        // a = eps && s != eps -> v = a
        cnf_container_->add_cnf_clause({-a_es, s_es, v_a });
        // (not(contains(a,s))) && s != eps -> v = a
        cnf_container_->add_cnf_clause({cnt, s_es, v_a});


        // todo: ctx.force_phase(cnt);
        // // tighttestprefix(s, x, not(contains(a,s) && a != eps && s != eps))
        // tightest_prefix(s, x, {-cnt, a_es, s_es});
    }


    void build_str_in_re(const Term& term,bool negative=false) {
        if(built_terms_.find(term)!=built_terms_.end()) return;
        // std::cout<<
        auto children = term_children(term);
        Term str = children[0];
        Term re = children[1];
        
        if(term_is_variable(str)){
            int ori_li = term_to_literal(term);
            core_literals_.insert(ori_li);
            return;
        }
        if(term_is_string_literal(str))return;
        
        built_terms_.insert(term);
        TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(term.context()));
        Term v = term_manager->mk_var(core::types::kStringSortId, "__in_re");
        if(cm_->term_to_var.find(str)!=cm_->term_to_var.end()){
            v = cm_->term_to_var[str];
        }else cm_->term_to_var[str]=v;

        Term eq_term = term_manager->mk_eq(v,str);
        int lit = cnf_container_->get_or_create_literal(eq_term);
        // std::cout<<term_to_string(eq_term)<<": "<<lit<<"\n";
        core_literals_.insert(lit);
        if(term_kind(str)!=Kind::STR_SUBSTR)
            cm_->keep_ori.insert(lit);
        cnf_container_->add_cnf_clause({lit});

        Term in_re_term = term_manager->mk_str_in_re(v,re);
        int in_re_lit = term_to_literal(in_re_term);
        core_literals_.insert(in_re_lit);
        // if str_in_re, then v in re
        int ori_li = term_to_literal(term);
        cnf_container_->add_cnf_clause({-ori_li, in_re_lit});
        // if not str_in_re, then v not in re
        // int not_in_re_lit = term_to_literal(term_manager->mk_not(in_re_term));
        cnf_container_->add_cnf_clause({ori_li, -in_re_lit});
        if(negative){
            cnf_container_->add_cnf_clause({-ori_li});
        }
    }
    void build_str_length(const Term& term) {
        if(built_terms_.find(term)!=built_terms_.end()) return;
        if(term_is_int_literal(term)) return;
        // we only wanna length of variables
        TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(term.context()));
        Term str = term_children(term)[0];
        // lm_->build_len_var(str);
        if(term_is_variable(str)) return;
        Term v = term_manager->mk_var(core::types::kStringSortId, "__in_len");
        if(cm_->term_to_var.find(str)==cm_->term_to_var.end()){
            cm_->term_to_var[str]=v;
        }else return;
        Term eq_term = term_manager->mk_eq(v,str);
        int lit = cnf_container_->get_or_create_literal(eq_term);
        core_literals_.insert(lit);
        cm_->keep_ori.insert(lit);
        cnf_container_->add_cnf_clause({lit});
        // lm_->build_len_var(v);
    }

    void build_replace_re_all(const Term& term) {
        if(built_terms_.find(term)!=built_terms_.end()) return;
        built_terms_.insert(term);
        TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(term.context()));
        Term v = term_manager->mk_var(core::types::kStringSortId, "__rep_re_all");
        if(cm_->term_to_var.find(term)==cm_->term_to_var.end()){
            cm_->term_to_var[term]=v;
        }else v = cm_->term_to_var[term];
        Term eq_term = term_manager->mk_eq(v,term);
        int lit = cnf_container_->get_or_create_literal(eq_term);
        core_literals_.insert(lit);
        cm_->keep_ori.insert(lit);
        cnf_container_->add_cnf_clause({lit});
    }
    void build_replace_re(const Term& term) {
        if(built_terms_.find(term)!=built_terms_.end()) return;
        built_terms_.insert(term);
        TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(term.context()));
        Term v = term_manager->mk_var(core::types::kStringSortId, "__rep_re");
        if(cm_->term_to_var.find(term)==cm_->term_to_var.end()){
            cm_->term_to_var[term]=v;
        }else v = cm_->term_to_var[term];
        Term str = term_children(term)[0];
        if(cm_->term_to_var.find(str)!=cm_->term_to_var.end()){
            str = cm_->term_to_var[str];
        }
        Term re = term_children(term)[1];
        Term target = term_children(term)[2];
        // check if re is in the form of str_const + re.all
        
        if(term_kind(re)==Kind::RE_CONCAT){
            // std::cout<<term_to_string(term)<<" !!!\n";
            auto re_children = term_children(re);
            if(re_children.size()==2&&term_kind(re_children[0])==Kind::STR_TO_RE&&term_kind(re_children[1])==Kind::RE_ALL){
                cm_->ignore_trans.insert(v);
                auto const_s = term_children(re_children[0])[0];
                Term str_contains_str_const = term_manager->mk_str_contains(str, const_s);
                build_contains(str_contains_str_const);build_not_contains(str_contains_str_const);
                int lit = term_to_literal(str_contains_str_const);
                core_literals_.insert(lit);
                Term prefix = term_manager->mk_var(core::types::kStringSortId, "__rep_re_prefix");
                Term suffix = term_manager->mk_var(core::types::kStringSortId, "__rep_re_suffix");
                Term concat = term_manager->mk_str_concat({prefix, const_s, suffix});
                Term eq_term = term_manager->mk_eq(str, concat);
                int eq_lit = term_to_literal(eq_term);
                Term prefix_target = term_manager->mk_str_concat({prefix, target});
                Term eq_prefix_target = term_manager->mk_eq(prefix_target, v);
                int eq_prefix_target_lit = term_to_literal(eq_prefix_target);
                Term str_v = term_manager->mk_eq(str, v);
                int str_v_lit = term_to_literal(str_v);
                ignore_terms_.insert(-str_v_lit);
                ignore_terms_.insert(-eq_prefix_target_lit);
                ignore_terms_.insert(-eq_lit);
                // str.contains -> eq_term && v = prefix+target
                cnf_container_->add_cnf_clause({-lit, eq_lit});
                cnf_container_->add_cnf_clause({-lit, eq_prefix_target_lit});
                cnf_container_->add_cnf_clause({lit, -eq_prefix_target_lit});
                cnf_container_->add_cnf_clause({lit, -eq_lit});
                cnf_container_->add_cnf_clause({lit, str_v_lit});
                return;
            }
        }

        Term eq_term = term_manager->mk_eq(v,term);
        int lit_2 = cnf_container_->get_or_create_literal(eq_term);
        core_literals_.insert(lit_2);
        cnf_container_->add_cnf_clause({lit_2});
        cm_->keep_ori.insert(lit_2);
       
    }
    void build_str_prefixof(const Term& term) {
        if(built_terms_.find(term)!=built_terms_.end()) return;
        built_terms_.insert(term);

        auto children = term_children(term);
        Term prefix = children[0];

        if(cm_->term_to_var.find(prefix)!=cm_->term_to_var.end()){
            prefix = cm_->term_to_var[prefix];
        }
        
        Term str = children[1];
        
        if(cm_->term_to_var.find(str)!=cm_->term_to_var.end()){
            str = cm_->term_to_var[str];
        }

        TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(term.context()));
        Term v = term_manager->mk_var(core::types::kStringSortId, "__prefixof");
        build_str_length(term_manager->mk_str_length(prefix));
        build_str_length(term_manager->mk_str_length(str));

        if(cm_->term_to_var.find(str)!=cm_->term_to_var.end()){
            str = cm_->term_to_var[str];
        }

        // if(cm_->term_to_var.find(term)==cm_->term_to_var.end()){
        //     cm_->term_to_var[term]=v;
        // }else v = cm_->term_to_var[term];

        Term new_term = term_manager->mk_str_concat({prefix, v});
        Term eq_term = term_manager->mk_eq(new_term,str);
        int lit = term_to_literal(term);
        core_literals_.insert(lit);
        int lit2 = cnf_container_->get_or_create_literal(eq_term);
        // cm_->keep_ori.insert(lit2);

        Term str_contains_prefix = term_manager->mk_str_contains(str, prefix);
        build_contains(str_contains_prefix); build_not_contains(str_contains_prefix);
        int contains_lit = term_to_literal(str_contains_prefix);
        //  prefixof_term -> str  contains prefix
        cnf_container_->add_cnf_clause({-lit, contains_lit});
        // cnf_container_->add_cnf_clause({lit, -contains_lit});

        // ignore_terms_.insert(lit);

        ignore_terms_.insert(-lit2);
        // true
        // add clause prefixof_term <-> eq_term
        cnf_container_->add_cnf_clause({-lit, lit2});
        cnf_container_->add_cnf_clause({lit, -lit2});

        ignore_terms_.insert(-lit);
        if(term_is_string_literal(prefix)){
            Term re = term_manager->mk_str_in_re(str, term_manager->mk_re_concat({term_manager->mk_str_to_re(prefix),term_manager->mk_re_all()}));
            build_str_in_re(re);
            int in_re_lit = term_to_literal(re);
            // not prefixof_term -> str not in re(prefix.*)
            cnf_container_->add_cnf_clause({-lit, in_re_lit});
            cnf_container_->add_cnf_clause({lit, -in_re_lit});
            ignore_terms_.insert(in_re_lit);
            return;
        }
        if(term_is_string_literal(str)){
            

            auto str_v = term_string_value(str);
            for(int i=0;i<=str_v.size();i++){
                Term s = term_manager->make_literal(str_v.substr(0,i).encode(), core::types::kStringSortId, false, str_v.substr(0,i));

                Term eq_term = term_manager->mk_eq(prefix, s);
                int eq_lit = term_to_literal(eq_term);
                ignore_terms_.insert(eq_lit);
                // not prefixof_term -> not prefix = s
                cnf_container_->add_cnf_clause({lit, -eq_lit});
            }
            return;
        }
        

        Term prefix_leq_str = term_manager->mk_leq(term_manager->mk_str_length(prefix), term_manager->mk_str_length(str));
        int prefix_leq_str_lit = term_to_literal(prefix_leq_str);
        
        Term head = term_manager->mk_var(core::types::kStringSortId, "__head");
        Term x_first_diff = term_manager->mk_var(core::types::kStringSortId, "__x_first_diff");
        Term y_first_diff = term_manager->mk_var(core::types::kStringSortId, "__y_first_diff");
        Term x_tail = term_manager->mk_var(core::types::kStringSortId, "__x_tail");
        Term y_tail = term_manager->mk_var(core::types::kStringSortId, "__y_tail");
        
        Term eq_x = term_manager->mk_eq(prefix, term_manager->mk_str_concat({head, x_first_diff, x_tail}));
        Term eq_y = term_manager->mk_eq(str, term_manager->mk_str_concat({head, y_first_diff, y_tail}));
        Term fd_in_allchar = term_manager->mk_str_in_re(x_first_diff, term_manager->mk_re_allchar());
        Term fd_in_allchar_y = term_manager->mk_str_in_re(y_first_diff, term_manager->mk_re_allchar());
        Term x_eq_y = term_manager->mk_eq(x_first_diff, y_first_diff);

        int eq_lit = term_to_literal(x_eq_y);
        int in_allchar_lit = term_to_literal(fd_in_allchar);
        int in_allchar_y_lit = term_to_literal(fd_in_allchar_y);
        
        int eq_x_lit = term_to_literal(eq_x);
        int eq_y_lit = term_to_literal(eq_y);
        ignore_terms_.insert(-eq_x_lit); ignore_terms_.insert(-eq_y_lit);
        ignore_terms_.insert(-in_allchar_lit); ignore_terms_.insert(-in_allchar_y_lit);
        // ignore_terms_.insert(-eq_lit);
        // not prefixof_term && prefix length <= str length -> eq_x
        cnf_container_->add_cnf_clause({-lit, prefix_leq_str_lit});
        cnf_container_->add_cnf_clause({-lit, -eq_x_lit, eq_lit});
        cnf_container_->add_cnf_clause({-lit, -eq_y_lit, eq_lit});

        cnf_container_->add_cnf_clause({lit, -prefix_leq_str_lit, eq_x_lit});
        cnf_container_->add_cnf_clause({lit, -prefix_leq_str_lit, eq_y_lit});
        cnf_container_->add_cnf_clause({lit, -prefix_leq_str_lit, in_allchar_lit});
        cnf_container_->add_cnf_clause({lit, -prefix_leq_str_lit, in_allchar_y_lit});
        cnf_container_->add_cnf_clause({lit, -prefix_leq_str_lit, -eq_lit});
    }
    void build_str_suffixof(const Term& term) {
        if(built_terms_.find(term)!=built_terms_.end()) return;
        built_terms_.insert(term);
        auto children = term_children(term);
        Term suffix = children[0];
        if(cm_->term_to_var.find(suffix)!=cm_->term_to_var.end()){
            suffix = cm_->term_to_var[suffix];
        }
        Term str = children[1];
        if(cm_->term_to_var.find(str)!=cm_->term_to_var.end()){
            str = cm_->term_to_var[str];
        }

        TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(term.context()));
        Term v = term_manager->mk_var(core::types::kStringSortId, "__suffixof");
        if(cm_->term_to_var.find(term)==cm_->term_to_var.end()){
            cm_->term_to_var[term]=v;
        }else v = cm_->term_to_var[term];

        build_str_length(term_manager->mk_str_length(suffix));
        build_str_length(term_manager->mk_str_length(str));
        if(cm_->term_to_var.find(str)!=cm_->term_to_var.end()){
            str = cm_->term_to_var[str];
        }

        Term new_term = term_manager->mk_str_concat({v, suffix});
        Term eq_term = term_manager->mk_eq(new_term,str);

        int lit = term_to_literal(term);
        core_literals_.insert(lit);
        int lit2 = cnf_container_->get_or_create_literal(eq_term);
        // cm_->keep_ori.insert(lit2);
        ignore_terms_.insert(lit);
        ignore_terms_.insert(-lit2);
        // true
        // add clause suffixof_term <-> eq_term
        cnf_container_->add_cnf_clause({-lit, lit2});
        cnf_container_->add_cnf_clause({lit, -lit2});

        Term str_contains_suffix = term_manager->mk_str_contains(str, suffix);
        build_contains(str_contains_suffix); build_not_contains(str_contains_suffix);
        int contains_lit = term_to_literal(str_contains_suffix);
        //  suffixof_term -> str  contains suffix
        cnf_container_->add_cnf_clause({-lit, contains_lit});
        // cnf_container_->add_cnf_clause({lit, -contains_lit});

        ignore_terms_.insert(-lit);
        if(term_is_string_literal(suffix)){
            Term re = term_manager->mk_str_in_re(str, term_manager->mk_re_concat({term_manager->mk_re_all(), term_manager->mk_str_to_re(suffix)}));
            build_str_in_re(re);
            int in_re_lit = term_to_literal(re);
            // not suffixof_term -> str not in re(suffix.*)
            cnf_container_->add_cnf_clause({-lit, in_re_lit});
            cnf_container_->add_cnf_clause({lit, -in_re_lit});
            ignore_terms_.insert(in_re_lit);
            return;
        }
        if(term_is_string_literal(str)){
           

            auto str_v = term_string_value(str);
            for(int i=0;i<=str_v.size();i++){
                Term s = term_manager->make_literal("", core::types::kStringSortId, false, utils::mstring{});
                if(i!=str_v.size()){
                    s = term_manager->make_literal(str_v.substr(i,str_v.size()-i).encode(), core::types::kStringSortId, false, str_v.substr(i,str_v.size()-i));
                }
                Term eq_term = term_manager->mk_eq(suffix, s);
                int eq_lit = term_to_literal(eq_term);
                ignore_terms_.insert(eq_lit);
                // not suffixof_term -> not suffix = s
                cnf_container_->add_cnf_clause({lit, -eq_lit});
            }
            return;
        }
       

        Term suffix_leq_str = term_manager->mk_leq(term_manager->mk_str_length(suffix), term_manager->mk_str_length(str));
        int suffix_leq_str_lit = term_to_literal(suffix_leq_str);
        
        Term tail = term_manager->mk_var(core::types::kStringSortId, "__tail");
        Term x_first_diff = term_manager->mk_var(core::types::kStringSortId, "__x_first_diff");
        Term y_first_diff = term_manager->mk_var(core::types::kStringSortId, "__y_first_diff");
        Term x_head = term_manager->mk_var(core::types::kStringSortId, "__x_head");
        Term y_head = term_manager->mk_var(core::types::kStringSortId, "__y_head");
        
        Term eq_x = term_manager->mk_eq(suffix, term_manager->mk_str_concat({x_head, x_first_diff,tail}));
        Term eq_y = term_manager->mk_eq(str, term_manager->mk_str_concat({y_head, y_first_diff, tail}));
        Term fd_in_allchar = term_manager->mk_str_in_re(x_first_diff, term_manager->mk_re_allchar());
        Term fd_in_allchar_y = term_manager->mk_str_in_re(y_first_diff, term_manager->mk_re_allchar());
        Term x_eq_y = term_manager->mk_eq(x_first_diff, y_first_diff);

        int eq_lit = term_to_literal(x_eq_y);
        int in_allchar_lit = term_to_literal(fd_in_allchar);
        int in_allchar_y_lit = term_to_literal(fd_in_allchar_y);
        
        int eq_x_lit = term_to_literal(eq_x);
        int eq_y_lit = term_to_literal(eq_y);
        ignore_terms_.insert(-eq_x_lit); ignore_terms_.insert(-eq_y_lit);
        ignore_terms_.insert(-in_allchar_lit); ignore_terms_.insert(-in_allchar_y_lit);
        // ignore_terms_.insert(-eq_lit);
        // not suffixof_term && suffix length <= str length -> eq_x
        cnf_container_->add_cnf_clause({-lit, suffix_leq_str_lit});
        cnf_container_->add_cnf_clause({lit, -suffix_leq_str_lit, eq_x_lit});
        cnf_container_->add_cnf_clause({lit, -suffix_leq_str_lit, eq_y_lit});
        cnf_container_->add_cnf_clause({lit, -suffix_leq_str_lit, in_allchar_lit});
        cnf_container_->add_cnf_clause({lit, -suffix_leq_str_lit, in_allchar_y_lit});
        cnf_container_->add_cnf_clause({lit, -suffix_leq_str_lit, -eq_lit});
    }
    void build_str_indexof(const Term& term) {
        if(built_terms_.find(term)!=built_terms_.end()) return;
        built_terms_.insert(term);
        auto children = term_children(term);
        Term s = children[0];
        Term t = children[1];

        if(cm_->term_to_var.find(s)!=cm_->term_to_var.end()){
            s = cm_->term_to_var[s];
        }
        if(cm_->term_to_var.find(t)!=cm_->term_to_var.end()){
            t = cm_->term_to_var[t];
        }

        Term len_s = term_manager_->mk_str_length(s);
        Term len_t = term_manager_->mk_str_length(t);
        Term start = children[2];
        Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});

        Term s_emp = term_manager_->mk_eq(s, empty);
        int s_emp_lit = term_to_literal(s_emp);
        core_literals_.insert(s_emp_lit);
        Term t_emp = term_manager_->mk_eq(t, empty);
        
        int t_emp_lit = term_to_literal(t_emp);
        if(term_is_string_literal(t)&&term_string_value(t).size()!=0){
            cnf_container_->add_cnf_clause({-t_emp_lit});
        }
        core_literals_.insert(t_emp_lit);

        if(term_is_string_literal(s)&&term_string_value(s).size()!=0){
            cnf_container_->add_cnf_clause({-s_emp_lit});
            ignore_terms_.insert(-s_emp_lit);
        }

        if(term_is_string_literal(t)&&term_string_value(t).size()!=0){
            cnf_container_->add_cnf_clause({-t_emp_lit});
            ignore_terms_.insert(-t_emp_lit);
        }

        Term zero = term_manager_->make_literal(std::to_string(0), core::types::kIntSortId,false);
        Term neg_one = term_manager_->make_literal(std::to_string(-1), core::types::kIntSortId,false);
        
        Term res_var = term_manager_->mk_var(core::types::kIntSortId, "__indexof");
        if(cm_->term_to_var.find(term)==cm_->term_to_var.end()){
            cm_->term_to_var[term]=res_var;
        }else res_var = cm_->term_to_var[term];

        Term res_ge_zero = term_manager_->mk_leq(zero, res_var);
        int res_ge_zero_lit = term_to_literal(res_ge_zero);
        ignore_literals_.insert(res_ge_zero_lit);

        Term res_eq_neg_one = term_manager_->mk_eq(res_var, neg_one);
        int res_eq_neg_one_lit = term_to_literal(res_eq_neg_one);
        ignore_terms_.insert(-res_eq_neg_one_lit);

        Term res_eq_zero = term_manager_->mk_eq(res_var, zero);
        int res_eq_zero_lit = term_to_literal(res_eq_zero);
        ignore_terms_.insert(-res_eq_zero_lit);

        cnf_container_->add_cnf_clause({-res_ge_zero_lit, -res_eq_neg_one_lit});
        cnf_container_->add_cnf_clause({-res_eq_zero_lit, -res_eq_neg_one_lit});

        Term s_contains_t = term_manager_->mk_str_contains(s, t);
        // build_contains(s_contains_t); build_not_contains(s_contains_t);
        int s_contains_t_lit = term_to_literal(s_contains_t);
        core_literals_.insert(s_contains_t_lit);

        cnf_container_->add_cnf_clause({s_contains_t_lit, res_eq_neg_one_lit});
        cnf_container_->add_cnf_clause({-s_emp_lit, t_emp_lit, res_eq_neg_one_lit});
        ignore_literals_.insert(res_eq_neg_one_lit);

        Term start_eq_zero = term_manager_->mk_eq(zero, start);
        int start_eq_zero_lit = term_to_literal(start_eq_zero);
        cnf_container_->add_cnf_clause({-start_eq_zero_lit,-s_contains_t_lit, -res_eq_neg_one_lit});

        if(term_is_int_literal(start)){
            int offset = term_int_value(start);
            if(offset!=0) cnf_container_->add_cnf_clause({-start_eq_zero_lit});
            if(offset==0){
                cnf_container_->add_cnf_clause({start_eq_zero_lit});
                Term s_prefix = term_manager_->mk_var(core::types::kStringSortId, "__s_prefix");
                Term s_suffix = term_manager_->mk_var(core::types::kStringSortId, "__s_suffix");
                Term s_prefix_contains_t = term_manager_->mk_str_contains(s_prefix, t);
                build_not_contains(s_prefix_contains_t);
                int s_prefix_contains_t_lit = term_to_literal(s_prefix_contains_t);
                ignore_terms_.insert(s_prefix_contains_t_lit);
                Term p_t_s = term_manager_->mk_str_concat({s_prefix, t, s_suffix});
                Term s_eq_p_t_s = term_manager_->mk_eq(s, p_t_s);
                int s_eq_p_t_s_lit = term_to_literal(s_eq_p_t_s);
                Term len_pre = term_manager_->mk_str_length(s_prefix);
                Term len_pre_eq_var = term_manager_->mk_eq(len_pre, res_var);
                int len_pre_eq_var_lit = term_to_literal(len_pre_eq_var);
                ignore_literals_.insert(len_pre_eq_var_lit);
                ignore_terms_.insert(-len_pre_eq_var_lit);
                cnf_container_->add_cnf_clause({-t_emp_lit, res_eq_zero_lit});
                cnf_container_->add_cnf_clause({-s_prefix_contains_t_lit});
                cnf_container_->add_cnf_clause({-s_contains_t_lit, res_ge_zero_lit});
                cnf_container_->add_cnf_clause({s_contains_t_lit,t_emp_lit,-s_eq_p_t_s_lit});
                cnf_container_->add_cnf_clause({-s_contains_t_lit,t_emp_lit,s_eq_p_t_s_lit});
                cnf_container_->add_cnf_clause({-s_contains_t_lit,t_emp_lit,len_pre_eq_var_lit});
                cnf_container_->add_cnf_clause({s_contains_t_lit,-len_pre_eq_var_lit});
            }else{
                cnf_container_->add_cnf_clause({-res_eq_zero_lit});

                int offset_le_len_s = term_to_literal(term_manager_->mk_leq(start, len_s));
                int offset_ge_len_s = term_to_literal(term_manager_->mk_leq(len_s, start));
                int offset_ge_zero = term_to_literal(term_manager_->mk_leq(zero, start));
                int res_var_eq_offset = term_to_literal(term_manager_->mk_eq(res_var, start));
                ignore_terms_.insert(-res_var_eq_offset);
                
                cnf_container_->add_cnf_clause({-offset_ge_len_s, t_emp_lit, res_eq_neg_one_lit});
                cnf_container_->add_cnf_clause({offset_le_len_s,res_eq_neg_one_lit });
                cnf_container_->add_cnf_clause({-offset_ge_len_s, -offset_le_len_s, -t_emp_lit, res_var_eq_offset});

                Term prefix = term_manager_->mk_var(core::types::kStringSortId, "__s_prefix");
                Term suffix = term_manager_->mk_var(core::types::kStringSortId, "__s_suffix");
                Term p_s = term_manager_->mk_str_concat({prefix, suffix});
                int s_eq_ps = term_to_literal(term_manager_->mk_eq(s, p_s));
                ignore_terms_.insert(-s_eq_ps);
                Term len_pre = term_manager_->mk_str_length(prefix);
                Term len_pre_eq_offset = term_manager_->mk_eq(len_pre, start);
                int len_pre_eq_offset_lit = term_to_literal(len_pre_eq_offset);
                ignore_terms_.insert(-len_pre_eq_offset_lit);
                ignore_literals_.insert(len_pre_eq_offset_lit);

                Term indexof_suffix_t_0 = term_manager_->mk_str_indexof(suffix, t, zero);
                build_str_indexof(indexof_suffix_t_0);
                int indexof_suffix_t_0_eq_neg_one = term_to_literal(term_manager_->mk_eq(indexof_suffix_t_0, neg_one));
                ignore_terms_.insert(-indexof_suffix_t_0_eq_neg_one);
                int indexof_suffix_t_0_ge_zero = term_to_literal(term_manager_->mk_leq(zero, indexof_suffix_t_0));
                
                cnf_container_->add_cnf_clause({-offset_ge_zero, offset_ge_len_s, s_eq_ps});
                cnf_container_->add_cnf_clause({-offset_ge_zero, offset_ge_len_s, len_pre_eq_offset_lit});
                cnf_container_->add_cnf_clause({-offset_ge_zero, offset_ge_len_s, -indexof_suffix_t_0_eq_neg_one, res_eq_neg_one_lit});
                Term offset_plus_indexof = term_manager_->mk_add(start, indexof_suffix_t_0);
                Term offset_plus_indexof_eq_res = term_manager_->mk_eq(offset_plus_indexof, res_var);
                int offset_plus_indexof_eq_res_lit = term_to_literal(offset_plus_indexof_eq_res);
                ignore_terms_.insert(-offset_plus_indexof_eq_res_lit);
                cnf_container_->add_cnf_clause({-offset_ge_zero, offset_ge_len_s, -indexof_suffix_t_0_ge_zero, offset_plus_indexof_eq_res_lit});
                cnf_container_->add_cnf_clause({offset_ge_zero, res_eq_neg_one_lit});
            }
        }else{
            //offset == 0
            Term s_prefix = term_manager_->mk_var(core::types::kStringSortId, "__s_prefix");
            Term s_suffix = term_manager_->mk_var(core::types::kStringSortId, "__s_suffix");
            Term s_prefix_contains_t = term_manager_->mk_str_contains(s_prefix, t);
            build_not_contains(s_prefix_contains_t);
            int s_prefix_contains_t_lit = term_to_literal(s_prefix_contains_t);
            ignore_terms_.insert(s_prefix_contains_t_lit);

            Term p_t_s = term_manager_->mk_str_concat({s_prefix, t, s_suffix});
            Term s_eq_p_t_s = term_manager_->mk_eq(s, p_t_s);
            int s_eq_p_t_s_lit = term_to_literal(s_eq_p_t_s);
            Term len_pre_e = term_manager_->mk_str_length(s_prefix);
            Term len_pre_eq_var = term_manager_->mk_eq(len_pre_e, res_var);
            int len_pre_eq_var_lit = term_to_literal(len_pre_eq_var);
            ignore_terms_.insert(-len_pre_eq_var_lit);

            cnf_container_->add_cnf_clause({-start_eq_zero_lit,-t_emp_lit, res_eq_zero_lit});
            cnf_container_->add_cnf_clause({-start_eq_zero_lit,-s_contains_t_lit, res_ge_zero_lit});
            cnf_container_->add_cnf_clause({-start_eq_zero_lit,-s_contains_t_lit,t_emp_lit,s_eq_p_t_s_lit});
            cnf_container_->add_cnf_clause({-start_eq_zero_lit, -s_prefix_contains_t_lit});
            cnf_container_->add_cnf_clause({-start_eq_zero_lit,-s_contains_t_lit,t_emp_lit,len_pre_eq_var_lit});
             cnf_container_->add_cnf_clause({s_contains_t_lit,-len_pre_eq_var_lit});
            // offset != 0
            int offset_le_len_s = term_to_literal(term_manager_->mk_leq(start, len_s));
            int offset_ge_len_s = term_to_literal(term_manager_->mk_leq(len_s, start));
            int offset_ge_zero = term_to_literal(term_manager_->mk_leq(zero, start));
            int res_var_eq_offset = term_to_literal(term_manager_->mk_eq(res_var, start));
            ignore_terms_.insert(-res_var_eq_offset);
            
            cnf_container_->add_cnf_clause({start_eq_zero_lit,-offset_ge_len_s, t_emp_lit, res_eq_neg_one_lit});
            cnf_container_->add_cnf_clause({start_eq_zero_lit,offset_le_len_s,res_eq_neg_one_lit });
            cnf_container_->add_cnf_clause({start_eq_zero_lit,-offset_ge_len_s, -offset_le_len_s, -t_emp_lit, res_var_eq_offset});

            Term prefix = term_manager_->mk_var(core::types::kStringSortId, "__s_prefix");
            lm_->build_len_var(prefix);
            Term suffix = term_manager_->mk_var(core::types::kStringSortId, "__s_suffix");
            Term p_s = term_manager_->mk_str_concat({prefix, suffix});
            int s_eq_ps = term_to_literal(term_manager_->mk_eq(s, p_s));
            ignore_terms_.insert(-s_eq_ps);
            Term len_pre = term_manager_->mk_str_length(prefix);
            Term len_pre_eq_offset = term_manager_->mk_eq(len_pre, start);
            int len_pre_eq_offset_lit = term_to_literal(len_pre_eq_offset);
            ignore_terms_.insert(-len_pre_eq_offset_lit);
 
            Term indexof_suffix_t_0 = term_manager_->mk_str_indexof(suffix, t, zero);
            build_str_indexof(indexof_suffix_t_0);
            int indexof_suffix_t_0_eq_neg_one = term_to_literal(term_manager_->mk_eq(indexof_suffix_t_0, neg_one));
            ignore_terms_.insert(-indexof_suffix_t_0_eq_neg_one);
            int indexof_suffix_t_0_ge_zero = term_to_literal(term_manager_->mk_leq(zero, indexof_suffix_t_0));
            
            cnf_container_->add_cnf_clause({start_eq_zero_lit,-offset_ge_zero, offset_ge_len_s, s_eq_ps});
            cnf_container_->add_cnf_clause({start_eq_zero_lit,-offset_ge_zero, offset_ge_len_s, len_pre_eq_offset_lit});
            cnf_container_->add_cnf_clause({start_eq_zero_lit,-offset_ge_zero, offset_ge_len_s, -indexof_suffix_t_0_eq_neg_one, res_eq_neg_one_lit});
            Term offset_plus_indexof = term_manager_->mk_add(start, indexof_suffix_t_0);
            Term offset_plus_indexof_eq_res = term_manager_->mk_eq(offset_plus_indexof, res_var);
            int offset_plus_indexof_eq_res_lit = term_to_literal(offset_plus_indexof_eq_res);
            ignore_terms_.insert(-offset_plus_indexof_eq_res_lit);
            cnf_container_->add_cnf_clause({start_eq_zero_lit,-offset_ge_zero, offset_ge_len_s, -indexof_suffix_t_0_ge_zero, offset_plus_indexof_eq_res_lit});
            cnf_container_->add_cnf_clause({start_eq_zero_lit, offset_ge_zero, res_eq_neg_one_lit});
            
        }


    }
    void build_str_substr(const Term& term) {
        // std::cout<<"build substr: "<<term_to_string(term)<<"\n";
        if(built_terms_.find(term)!=built_terms_.end()) return;
        built_terms_.insert(term);
        auto children = term_children(term);

        Term str = children[0];
        if(cm_->term_to_var.find(str)!=cm_->term_to_var.end()){
            str = cm_->term_to_var[str];
        }
        Term start = children[1];
        Term length = children[2];

        TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(term.context()));
        
        Term v = term_manager->mk_var(core::types::kStringSortId, "__substr");
        if(cm_->term_to_var.find(term)==cm_->term_to_var.end()){
            cm_->term_to_var[term]=v;
        }else v = cm_->term_to_var[term];
        Term eq_term = term_manager->mk_eq(v,term);
        int lit = term_to_literal(eq_term);
        core_literals_.insert(lit);
        ignore_terms_.insert(lit);
        cnf_container_->add_cnf_clause({lit});

        Term zero = term_manager->make_literal(std::to_string(0), core::types::kIntSortId,false);
        Term one = term_manager->make_literal(std::to_string(1), core::types::kIntSortId,false);
        Term allchar = term_manager->mk_re_allchar();
        Term emp_str = term_manager->make_literal("", core::types::kStringSortId, false, utils::mstring{});
        Term len_str = term_manager->mk_str_length(str);
        Term len_v = term_manager->mk_str_length(v);
        // len_str - start - length
        // Term remain_str = term_manager->mk_sub(term_manager->mk_sub(len_str, start), length);
        
        Term start_plus_length = term_manager->mk_add(start, length);
        auto a_rw = std::make_unique<ArithTheoryRewriter>(term_manager);
        start_plus_length = a_rw->pre_rewrite(start_plus_length).term;
        start_plus_length = a_rw->post_rewrite(start_plus_length).term;

        Term len_str_le_start_plus_length = term_manager->mk_leq(len_str, start_plus_length);
        int len_str_le_start_plus_length_lit = term_to_literal(len_str_le_start_plus_length);

        Term len_str_ge_start_plus_length = term_manager->mk_leq(start_plus_length, len_str);
        int len_str_ge_start_plus_length_lit = term_to_literal(len_str_ge_start_plus_length);
        if(start_plus_length==len_str){
            cnf_container_->add_cnf_clause({len_str_le_start_plus_length_lit});
            cnf_container_->add_cnf_clause({len_str_ge_start_plus_length_lit});
        }

        Term length_ge_zero = term_manager->mk_leq(zero, length);
        // length is in case of "str.len()+x" -> str.len()>=-x
        int nu = -1;
        Term str_term;
        if(is_str_len_plus_integer(length,str_term,nu)){
            length_ge_zero = term_manager->mk_leq(term_manager->mk_int(-nu),term_manager->mk_str_length(str_term));
            
        }


        int length_ge_zero_lit = term_to_literal(length_ge_zero);
        // std::cout<<term_to_string(length_ge_zero)<<"\n";
        // std::cout<<length_ge_zero_lit<<" !\n";

        Term start_eq_zero = term_manager_->mk_eq(zero, start);
        int start_eq_zero_lit = term_to_literal(start_eq_zero);
        ignore_terms_.insert(-start_eq_zero_lit);

        if(term_is_int_literal(length)&&term_int_value(length)>=0){
            cnf_container_->add_cnf_clause({length_ge_zero_lit});
            ignore_terms_.insert(length_ge_zero_lit);
        }
        Term start_ge_zero = term_manager->mk_leq(zero, start);
        int start_ge_zero_lit = term_to_literal(start_ge_zero);

        Term str_ge_zero = term_manager->mk_leq(zero, len_str);
        int str_ge_zero_lit = term_to_literal(str_ge_zero);
        cnf_container_->add_cnf_clause({str_ge_zero_lit});

        if(term_is_int_literal(start)&&term_int_value(start)>=0){
            cnf_container_->add_cnf_clause({start_ge_zero_lit});
            ignore_terms_.insert(start_ge_zero_lit);
        }
        if(term_is_int_literal(start)&&term_int_value(start)>0){
            cnf_container_->add_cnf_clause({-start_eq_zero_lit});
        }
        Term s_empty = term_manager->mk_eq(str, emp_str);
        int s_empty_lit = term_to_literal(s_empty);
        core_literals_.insert(s_empty_lit);
        ignore_terms_.insert(-s_empty_lit);
        if(term_is_string_literal(str)&&term_string_value(str).size()!=0){
            cnf_container_->add_cnf_clause({-s_empty_lit});
        }
        Term v_empty = term_manager->mk_eq(v, emp_str);
        int v_empty_lit = term_to_literal(v_empty);
        core_literals_.insert(v_empty_lit);
        // ignore_terms_.insert(-v_empty_lit);
        
        int start_le_len_lit = term_to_literal(term_manager->mk_leq(start, len_str));
        // ignore_terms_.insert(-v_empty_lit); 
        
        // the case where s is a string literal of length 1, i.e. (str.substr "A" i l)
        //   i != 0 -> v = eps
        //   l < 1 -> v = eps
        //   i = 0 && l >= 1 -> v = "A"
        if(term_is_string_literal(str)&&term_string_value(str).size()==1){
            int i_eq_zero_lit = term_to_literal(term_manager->mk_eq(start, zero));
            if(term_is_int_literal(start)&&term_int_value(start)==0){
                cnf_container_->add_cnf_clause({i_eq_zero_lit});
            }
            int l_le_one = term_to_literal(term_manager->mk_lt(length, one));
            int l_ge_one = term_to_literal(term_manager->mk_geq(length, one));
            int v_eq_char_lit = term_to_literal(term_manager->mk_eq(v, str));
            ignore_terms_.insert(-v_eq_char_lit);
            // not(i = 0) -> v = eps
            cnf_container_->add_cnf_clause({i_eq_zero_lit, v_empty_lit});
            // l < 1 -> v = eps
            cnf_container_->add_cnf_clause({-l_le_one, v_empty_lit});
            // i = 0 && l >= 1 -> v = "A"
            // std::cout<<-i_eq_zero_lit<<" "<<l_ge_one<<" "<<v_eq_char_lit<<"\n";
            cnf_container_->add_cnf_clause({-i_eq_zero_lit, l_le_one, v_eq_char_lit});
            cnf_container_->add_cnf_clause({-i_eq_zero_lit, -l_ge_one, v_eq_char_lit});
        }

        // todo:
        // the case (str.substr s 0 (1 + (str.indexof s t n))) with t a nonempty string literal
        //    - this case is very useful for pyex, try for example on QF_SLIA/20180523-Reynolds/pyex/peterc-pyex-doc-cav17-zz/httplib2/httplib2-entry-disposition/39783579d992a26f238877df4ca2ead6571ddafc66bf1b6d7fd58db0.smt2
        //    - if (str.indexof s t n) != -1 (i.e. t occurs somewhere in s starting from position n), then we can rewrite
        //           (str.substr s 0 (1 + (str.indexof s t n)))   to   (str.++ (str.substr s 0 (str.indexof s t n)) t[0])
        //    - we add axiom
        //         (str.indexof s t n) != -1 -> (str.substr s 0 (1 + (str.indexof s t n))) = (str.++ (str.substr s 0 (str.indexof s t n)) t[0])
        


        // todo:
        // the case (str.substr s 0 (|s|-1))
        //   s != eps -> s = vy
        //   s != eps -> y in re.allchar
        //   s != eps -> |y| = 1 (not completely neccessary, helps z3)
        //   s = eps -> v = eps

        // First the invalid cases
        // not(l>=0) -> v = eps
        cnf_container_->add_cnf_clause({length_ge_zero_lit, v_empty_lit});
        // not(i>=0) -> v = eps
        cnf_container_->add_cnf_clause({start_ge_zero_lit, v_empty_lit});
        // not(i<=|s|) -> v = eps
        cnf_container_->add_cnf_clause({start_le_len_lit, v_empty_lit});
        // s = eps -> v = eps
        cnf_container_->add_cnf_clause({-s_empty_lit, v_empty_lit});
        // cnf_container_->add_cnf_clause({s_empty_lit, -v_empty_lit});
        // s=eps <-> |s|=0
        Term len_str_eq_zero = term_manager->mk_eq(len_str, zero);
        int len_str_eq_zero_lit = term_to_literal(len_str_eq_zero);
        ignore_terms_.insert(-len_str_eq_zero_lit);
        cnf_container_->add_cnf_clause({s_empty_lit, -len_str_eq_zero_lit});
        cnf_container_->add_cnf_clause({-s_empty_lit, len_str_eq_zero_lit});


        if(term_is_int_literal(length)&&term_int_value(length)==1){
            // special str.at version
            if(term_is_int_literal(start)){
                // ignore_terms_.insert(-len_str_le_start_plus_length_lit);
                // ignore_terms_.insert(len_str_le_start_plus_length_lit);
                cnf_container_->add_cnf_clause({len_str_ge_start_plus_length_lit, len_str_le_start_plus_length_lit});

                int i_plus_l = term_int_value(start) + term_int_value(length);
                Term ipl = term_manager->make_literal(std::to_string(i_plus_l), core::types::kIntSortId,false);
                Term len_str_ge_ipl = term_manager->mk_leq(ipl, len_str);
                int len_str_ge_ipl_lit = term_to_literal(len_str_ge_ipl);
                // |s|>=i+l -> s!=eps
                // cnf_container_->add_cnf_clause({-len_str_ge_ipl_lit, -s_empty_lit});
                cnf_container_->add_cnf_clause({-len_str_ge_start_plus_length_lit, -s_empty_lit});
                // |s|<i+l -> v = eps
                // cnf_container_->add_cnf_clause({len_str_ge_ipl_lit, v_empty_lit});
                cnf_container_->add_cnf_clause({len_str_ge_start_plus_length_lit,v_empty_lit});
                // i>=0 && |s|>=i+l -> v in allchar
                if(term_int_value(start)>=0){
                    Term v_in_allchar = term_manager->mk_str_in_re(v, allchar);
                    build_str_in_re(v_in_allchar);
                    int v_in_allchar_lit = term_to_literal(v_in_allchar);
                    ignore_terms_.insert(-v_in_allchar_lit);
                    cnf_container_->add_cnf_clause({-len_str_ge_start_plus_length_lit, v_in_allchar_lit});
                    cnf_container_->add_cnf_clause({len_str_ge_start_plus_length_lit, -v_in_allchar_lit});
                    cnf_container_->add_cnf_clause({-len_str_ge_start_plus_length_lit, -v_empty_lit});
                    Term str_len_v_eq_one = term_manager->mk_eq(len_v, one);
                    int str_len_v_eq_one_lit = term_to_literal(str_len_v_eq_one);
                    ignore_terms_.insert(-str_len_v_eq_one_lit);
                    cnf_container_->add_cnf_clause({-len_str_ge_start_plus_length_lit, str_len_v_eq_one_lit});
                    cnf_container_->add_cnf_clause({len_str_ge_start_plus_length_lit, -str_len_v_eq_one_lit});

                    if(term_int_value(start)<20){
                        Term at_suffix = term_manager->mk_var(core::types::kStringSortId, "__at_suffix");
                        std::vector<Term> concat_terms = {};
                        for(int i=0;i<=term_int_value(start)-1;i++){
                            Term pos_i = term_manager->make_literal(std::to_string(i), core::types::kIntSortId,false);
                            Term substr_i_1 = term_manager->mk_substr(str, pos_i, one);
                            build_str_substr(substr_i_1);
                            concat_terms.push_back(substr_i_1);
                        }
                        concat_terms.push_back(v);
                        concat_terms.push_back(at_suffix);
                        Term concat = term_manager->mk_str_concat(concat_terms);

                        
                        int remain = term_int_value(start) + 1;
                        Term remain_len = term_manager->mk_sub(len_str, term_manager->make_literal(std::to_string(remain), core::types::kIntSortId,false));
                        Term len_suffix_eq_len_str_minus_remain = term_manager->mk_eq(term_manager->mk_str_length(at_suffix), remain_len);
                        int len_suffix_eq_len_str_minus_remain_lit = term_to_literal(len_suffix_eq_len_str_minus_remain);
                        ignore_terms_.insert(-len_suffix_eq_len_str_minus_remain_lit);
                        // |s|>=i+l  -> s = y
                        Term s_eq_concat = term_manager->mk_eq(str, concat);
                        // std::cout<<"concat: "<<term_to_string(s_eq_concat)<<std::endl;
                        int s_eq_concat_lit = term_to_literal(s_eq_concat);
                        ignore_terms_.insert(-s_eq_concat_lit);
                        cnf_container_->add_cnf_clause({-len_str_ge_start_plus_length_lit, s_eq_concat_lit});
                        cnf_container_->add_cnf_clause({len_str_ge_start_plus_length_lit, -s_eq_concat_lit});
                        cnf_container_->add_cnf_clause({-s_eq_concat_lit, len_suffix_eq_len_str_minus_remain_lit});
                         cnf_container_->add_cnf_clause({s_eq_concat_lit, -len_suffix_eq_len_str_minus_remain_lit});
                        return;
                    }

                    Term left = term_manager->mk_var(core::types::kStringSortId, "__left");
                    Term right = term_manager->mk_var(core::types::kStringSortId, "__right");
                    Term s_eq_left_v_right = term_manager->mk_eq(str, term_manager->mk_str_concat({left, v, right}));
                    int s_eq_left_v_right_lit = term_to_literal(s_eq_left_v_right);
                    Term left_len = term_manager->mk_str_length(left);
                    Term left_len_eq_start = term_manager->mk_eq(left_len, start);
                    int left_len_eq_start_lit = term_to_literal(left_len_eq_start);
                    ignore_terms_.insert(-s_eq_left_v_right_lit);
                    ignore_terms_.insert(-left_len_eq_start_lit);
                    // |s|>=i+l -> s = left v right && |left| = i -> v = s[i]
                    cnf_container_->add_cnf_clause({-len_str_ge_start_plus_length_lit,s_eq_left_v_right_lit});
                    cnf_container_->add_cnf_clause({len_str_ge_start_plus_length_lit,-s_eq_left_v_right_lit});
                    cnf_container_->add_cnf_clause({-len_str_ge_start_plus_length_lit,left_len_eq_start_lit});
                    cnf_container_->add_cnf_clause({len_str_ge_start_plus_length_lit,-left_len_eq_start_lit});
                }
                //i<0 -> v = eps
                if(term_int_value(start)<0){
                    cnf_container_->add_cnf_clause({ v_empty_lit});
                }
                return;
            } 
        
            Term str_term; int offset;
            if(is_str_len_plus_integer(start, str_term, offset)){
                offset *= -1;
                // substr(s, |s|-offset, 1)
                cnf_container_->add_cnf_clause({start_le_len_lit});
                if(str_term==str){
                    ignore_terms_.insert(start_eq_zero_lit);
                    if(offset<=0){
                        cnf_container_->add_cnf_clause({v_empty_lit});
                        return;
                    }else if(offset<20){
                        if(offset>=1){
                            cnf_container_->add_cnf_clause({len_str_ge_start_plus_length_lit});
                            if(offset==1){
                                cnf_container_->add_cnf_clause({len_str_le_start_plus_length_lit});
                            }else{
                                
                                cnf_container_->add_cnf_clause({-len_str_le_start_plus_length_lit});
                            }
                        }
                        cnf_container_->add_cnf_clause({-len_str_ge_start_plus_length_lit, -s_empty_lit});
                        cnf_container_->add_cnf_clause({len_str_ge_start_plus_length_lit,v_empty_lit});
                        

                        Term str_len_v_eq_one = term_manager->mk_eq(len_v, one);
                        int str_len_v_eq_one_lit = term_to_literal(str_len_v_eq_one);
                        ignore_terms_.insert(-str_len_v_eq_one_lit);
                        cnf_container_->add_cnf_clause({-len_str_ge_start_plus_length_lit, str_len_v_eq_one_lit});
                        cnf_container_->add_cnf_clause({len_str_ge_start_plus_length_lit, -str_len_v_eq_one_lit});

                        Term v_in_allchar = term_manager->mk_str_in_re(v, allchar);
                        build_str_in_re(v_in_allchar);
                        int v_in_allchar_lit = term_to_literal(v_in_allchar);
                        ignore_terms_.insert(-v_in_allchar_lit);
                        cnf_container_->add_cnf_clause({-len_str_ge_start_plus_length_lit, v_in_allchar_lit});
                        cnf_container_->add_cnf_clause({len_str_ge_start_plus_length_lit, -v_in_allchar_lit});
                        cnf_container_->add_cnf_clause({-len_str_ge_start_plus_length_lit, -v_empty_lit});


                        Term prefix = term_manager->mk_var(core::types::kStringSortId, "__at__prefix");
                        Term prefix_len_eq_len_str_offset = term_manager->mk_eq(term_manager->mk_str_length(prefix), start);
                        int prefix_len_eq_len_str_offset_lit = term_to_literal(prefix_len_eq_len_str_offset);
                        std::vector<Term> concat_terms = {};
                        for(int i=1;i<offset;i++){
                            Term num_i = term_manager->make_literal(std::to_string(-i), core::types::kIntSortId,false);
                            Term pos_l_minus_i = term_manager->mk_add(term_manager->mk_str_length(str), num_i);
                            Term substr_i_1 = term_manager->mk_substr(str, pos_l_minus_i, one);
                            build_str_substr(substr_i_1);
                            concat_terms.push_back(substr_i_1);
                        }
                        concat_terms.push_back(v);
                        concat_terms.push_back(prefix);
                        std::reverse(concat_terms.begin(), concat_terms.end());  
                        Term concat = term_manager->mk_str_concat(concat_terms);
                        Term eq_concat = term_manager->mk_eq(str, concat);
                        int eq_concat_lit = term_to_literal(eq_concat);
                        ignore_terms_.insert(-eq_concat_lit);
                        cnf_container_->add_cnf_clause({-len_str_ge_start_plus_length_lit, eq_concat_lit});
                        cnf_container_->add_cnf_clause({len_str_ge_start_plus_length_lit, -eq_concat_lit});
                        ignore_terms_.insert(-prefix_len_eq_len_str_offset_lit);
                        cnf_container_->add_cnf_clause({-eq_concat_lit,prefix_len_eq_len_str_offset_lit});
                        cnf_container_->add_cnf_clause({eq_concat_lit,-prefix_len_eq_len_str_offset_lit});
                        return;
                    }
                }
            }
        }
        
        

        Term prefix = emp_str;
        if(term_is_int_literal(start)&&term_int_value(start)==0){
            prefix = emp_str;   
        }else{
            prefix = term_manager->mk_var(core::types::kStringSortId, "__substr_prefix");
        }
        Term suffix = term_manager->mk_var(core::types::kStringSortId, "__substr_suffix");
        Term prefix_v_suffix = term_manager->mk_str_concat({prefix, v, suffix});
        Term eq_str = term_manager->mk_eq(prefix_v_suffix, str);
        int eq_str_lit = term_to_literal(eq_str);
        ignore_terms_.insert(-eq_str_lit);

        // i>=0 -> |prefix| = i
        Term prefix_len = term_manager->mk_str_length(prefix);
        int prefix_len_lit = term_to_literal(term_manager->mk_eq(prefix_len, start));
        ignore_terms_.insert(-prefix_len_lit); //mark
        if(prefix != emp_str){
            cnf_container_->add_cnf_clause({-start_ge_zero_lit, prefix_len_lit});
        }
        
        if(term_is_int_literal(start)&&term_int_value(start)<=50&&term_int_value(start)>0){
            // prefix in re_allchar^start
            Term prefix_in_re = term_manager->mk_str_in_re(prefix, term_manager->mk_re_loop(term_manager->mk_re_allchar(), term_int_value(start), term_int_value(start)));
            build_str_in_re(prefix_in_re);
            int prefix_in_re_lit = term_to_literal(prefix_in_re);
            // i>=0 -> prefix in re_allchar^i
            ignore_terms_.insert(-prefix_in_re_lit);
            ignore_terms_.insert(prefix_len_lit);
            cnf_container_->add_cnf_clause({-start_ge_zero_lit, prefix_in_re_lit, -eq_str_lit});    
        }

        // 0 <= i <= |s| && 0 <= l <= |s|-i -> |v| = l
        Term v_len_eq_length = term_manager->mk_eq(len_v, length);
        int v_len_eq_length_lit = term_to_literal(v_len_eq_length);
        ignore_terms_.insert(-v_len_eq_length_lit);
        cnf_container_->add_cnf_clause({-start_ge_zero_lit, -length_ge_zero_lit,-start_le_len_lit , -len_str_ge_start_plus_length_lit, v_len_eq_length_lit});
        // |v| = l && l > 0 -> v != eps
        if(term_is_int_literal(length)&&term_int_value(length)>0) cnf_container_->add_cnf_clause({-v_len_eq_length_lit, -v_empty_lit});

        // 0 <= i <= |s| && |s|-i <= l  -> |v| = |s|-i
        Term v_len_eq_sub_i = term_manager->mk_eq(len_v, term_manager->mk_sub(len_str, start));
        int v_len_eq_sub_i_lit = term_to_literal(v_len_eq_sub_i);
        ignore_terms_.insert(-v_len_eq_sub_i_lit);
        if(start_plus_length!=len_str){
            cnf_container_->add_cnf_clause({-start_ge_zero_lit, -start_le_len_lit, -len_str_le_start_plus_length_lit, v_len_eq_sub_i_lit});
        }
        // |v| = |s|-i ->  |s|-i <= l
        cnf_container_->add_cnf_clause({len_str_le_start_plus_length_lit, -v_len_eq_sub_i_lit});
        
        // |s|-i <= l -> suffix=""
        Term suffix_eq_emp = term_manager->mk_eq(suffix, emp_str);
        int suffix_eq_emp_lit = term_to_literal(suffix_eq_emp);
        ignore_terms_.insert(-suffix_eq_emp_lit);   
        
        cnf_container_->add_cnf_clause({-len_str_le_start_plus_length_lit, suffix_eq_emp_lit,-eq_str_lit});
        cnf_container_->add_cnf_clause({len_str_le_start_plus_length_lit, -suffix_eq_emp_lit,-eq_str_lit});

        // 0 <= i <= |s| -> prefix.v.suffix = s
        cnf_container_->add_cnf_clause({-start_ge_zero_lit,-start_le_len_lit, eq_str_lit});
        // s= eps -> prefix = eps && suffix = eps
        Term prefix_eq_emp = term_manager->mk_eq(prefix, emp_str);
        int prefix_eq_emp_lit = term_to_literal(prefix_eq_emp);
        ignore_terms_.insert(-prefix_eq_emp_lit);  
        cnf_container_->add_cnf_clause({-s_empty_lit, prefix_eq_emp_lit});
        cnf_container_->add_cnf_clause({-prefix_eq_emp_lit,start_eq_zero_lit});
        if(term_is_int_literal(start)&&term_int_value(start)!=0){
            cnf_container_->add_cnf_clause({-start_eq_zero_lit});
        }
        cnf_container_->add_cnf_clause({-s_empty_lit, suffix_eq_emp_lit});


    }

    Term term_in_num(){
        Term zero_str = term_manager_->make_literal("0", core::types::kStringSortId, false, utils::mstring::decode("0"));
        Term one_str = term_manager_->make_literal("1", core::types::kStringSortId, false, utils::mstring::decode("1"));
        Term nine_str = term_manager_->make_literal("9", core::types::kStringSortId, false, utils::mstring::decode("9"));
        Term range_one_to_nine = term_manager_->mk_re_range(one_str, nine_str);
        Term range_zero_to_nine = term_manager_->mk_re_range(zero_str, nine_str);
        Term num_re = term_manager_->mk_re_concat({range_one_to_nine,term_manager_->mk_re_star(range_zero_to_nine)});
        Term zero_or_num = term_manager_->mk_re_union({zero_str, num_re});
        return zero_or_num;
    }

    void build_conversion(const Term& term){
        built_terms_.insert(term);
        auto kind = term_kind(term);
        auto children = term_children(term);
        assert(children.size()==1);
        Term arg = children[0];
        Term zero_str = term_manager_->make_literal("0", core::types::kStringSortId, false, utils::mstring::decode("0"));
        Term one_str = term_manager_->make_literal("1", core::types::kStringSortId, false, utils::mstring::decode("1"));
        Term nine_str = term_manager_->make_literal("9", core::types::kStringSortId, false, utils::mstring::decode("9"));
        Term range_one_to_nine = term_manager_->mk_re_range(one_str, nine_str);
        Term range_zero_to_nine = term_manager_->mk_re_range(zero_str, nine_str);
        Term num_re = term_manager_->mk_re_concat({range_one_to_nine,term_manager_->mk_re_star(range_zero_to_nine)});
        Term zero_or_num = term_manager_->mk_re_union({zero_str, num_re});

        if(!term_is_variable(arg) && !term_is_literal(arg)){
            // for non-variable and non-literal argument, we rewrite it first
            Term new_arg = term_manager_->mk_var(core::types::kIntSortId, "__conversion_arg");
            if(cm_->term_to_var.find(arg)==cm_->term_to_var.end()){
                cm_->term_to_var[arg]=new_arg;
                Term eq_arg = term_manager_->mk_eq(new_arg, arg);
                int eq_arg_lit = cnf_container_->get_or_create_literal(eq_arg);
                cm_->keep_ori.insert(eq_arg_lit);
                cnf_container_->add_cnf_clause({eq_arg_lit});
            }else new_arg = cm_->term_to_var[arg];
            arg = new_arg;
        }

        bool is_from = (kind==Kind::STR_FROM_CODE||kind==Kind::STR_FROM_INT||kind==Kind::STR_FROM_REAL);
        if(is_from){
            Term v = term_manager_->mk_var(core::types::kStringSortId, "__conversion_from");
            if(cm_->term_to_var.find(term)==cm_->term_to_var.end()){
                cm_->term_to_var[term]=v;
            }else v = cm_->term_to_var[term];
            lm_->build_len_var(v);
            Term eq_term = term_manager_->mk_eq(v,term);
            int lit = term_to_literal(eq_term);
            cnf_container_->add_cnf_clause({lit});

            Term emp_str = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
            if(kind==Kind::STR_FROM_CODE){
                Term v_in_emp_or_allchar = term_manager_->mk_str_in_re(v, term_manager_->mk_re_union({term_manager_->mk_str_to_re(emp_str), term_manager_->mk_re_allchar()}));
                build_str_in_re(v_in_emp_or_allchar);
                int v_in_emp_or_allchar_lit = term_to_literal(v_in_emp_or_allchar);
                cnf_container_->add_cnf_clause({v_in_emp_or_allchar_lit});
            }else if(kind==Kind::STR_FROM_INT){
                // |from_int(x)| = 0 <-> x <= -1
                std::vector<std::vector<int>> bounds;
                Term len_v = term_manager_->mk_str_length(v);
                Term len_v_eq_zero = term_manager_->mk_eq(len_v, term_manager_->make_literal(std::to_string(0), core::types::kIntSortId,false));
                int len_v_eq_zero_lit = term_to_literal(len_v_eq_zero);
                Term x_le_neg_one = term_manager_->mk_leq(arg, term_manager_->make_literal(std::to_string(-1), core::types::kIntSortId,false));
                int x_le_neg_one_lit = term_to_literal(x_le_neg_one);
                cnf_container_->add_cnf_clause({-len_v_eq_zero_lit, x_le_neg_one_lit});
                cnf_container_->add_cnf_clause({len_v_eq_zero_lit, -x_le_neg_one_lit});
                bounds.push_back({x_le_neg_one_lit});
                long long lo = 0, hi = 10;
                for(int i=1;i<=8;i++){
                    //lo<=arg<hi <-> v in 位数为i的无前缀0数字
                    Term arg_ge_lo = term_manager_->mk_leq(term_manager_->make_literal(std::to_string(lo), core::types::kIntSortId,false), arg);
                    int arg_ge_lo_lit = term_to_literal(arg_ge_lo);
                    Term arg_lt_hi = term_manager_->mk_lt(arg, term_manager_->make_literal(std::to_string(hi), core::types::kIntSortId,false));
                    int arg_lt_hi_lit = term_to_literal(arg_lt_hi);
                    bounds.push_back({arg_ge_lo_lit, arg_lt_hi_lit});
                    if(i==1){
                        // v in zero or 1-9
                        Term v_in_num = term_manager_->mk_str_in_re(v, range_zero_to_nine);
                        build_str_in_re(v_in_num);
                        int v_in_num_lit = term_to_literal(v_in_num);
                        // arg_ge_lo_lit && arg_lt_hi_lit <-> v in num
                        cnf_container_->add_cnf_clause({-arg_ge_lo_lit, -arg_lt_hi_lit, v_in_num_lit});
                        cnf_container_->add_cnf_clause({arg_lt_hi_lit, -v_in_num_lit});
                        cnf_container_->add_cnf_clause({arg_ge_lo_lit, -v_in_num_lit});
                    }else{
                        // v in {1-9}.{0-9}^(i-1)
                        Term v_in_num = term_manager_->mk_str_in_re(v, term_manager_->mk_re_concat({range_one_to_nine, term_manager_->mk_re_loop(range_zero_to_nine, i-1, i-1)}));
                        build_str_in_re(v_in_num);
                        int v_in_num_lit = term_to_literal(v_in_num);
                        cnf_container_->add_cnf_clause({-arg_ge_lo_lit, -arg_lt_hi_lit, v_in_num_lit});
                        cnf_container_->add_cnf_clause({arg_lt_hi_lit, -v_in_num_lit});
                        cnf_container_->add_cnf_clause({arg_ge_lo_lit, -v_in_num_lit});
                    }
                    lo= hi;
                    if(hi<100000000)hi*=10;
                }
                // arg>=hi(now) -> v in num
                Term arg_ge_hi = term_manager_->mk_leq(term_manager_->make_literal(std::to_string(hi), core::types::kIntSortId,false), arg);
                int arg_ge_hi_lit = term_to_literal(arg_ge_hi);
                Term num_format = term_manager_->mk_str_in_re(v, term_manager_->mk_re_concat({range_one_to_nine, term_manager_->mk_re_star(range_zero_to_nine),term_manager_->mk_re_loop(range_zero_to_nine, 8, 8)}));
                build_str_in_re(num_format);
                int num_format_lit = term_to_literal(num_format);
                cnf_container_->add_cnf_clause({-arg_ge_hi_lit, num_format_lit});
                cnf_container_->add_cnf_clause({arg_ge_hi_lit, -num_format_lit});
                bounds.push_back({arg_ge_hi_lit});
                for(int i=0;i<(int)bounds.size();i++){
                    for(int j=i+1;j<(int)bounds.size();j++){
                        // auto t = cnf_container_->get_cnf_mapper()->operator[](bounds[i].back());
                        // auto t2 = cnf_container_->get_cnf_mapper()->operator[](bounds[j][0]);
                        cnf_container_->add_cnf_clause({-bounds[i].back(), -bounds[j][0]});
                        if(j-i==1)
                        cnf_container_->add_cnf_clause({bounds[i].back(), bounds[j][0]});
                    }
                }    

            }
            cm_->conversion_todo_.emplace_back(v,arg,term_kind(term));
        }else{
            lm_->build_len_var(arg);
            Term v = term_manager_->mk_var(core::types::kIntSortId, "__conversion_from");
            if(cm_->term_to_var.find(term)==cm_->term_to_var.end()){
                cm_->term_to_var[term]=v;
                Term eq_term = term_manager_->mk_eq(v,term);
                int lit = term_to_literal(eq_term);
                cnf_container_->add_cnf_clause({lit});
            }else v = cm_->term_to_var[term];
            cm_->conversion_todo_.emplace_back(arg,v,term_kind(term));
            if(kind==Kind::STR_TO_CODE){
                Term v_in_range = term_manager_->mk_leq(term_manager_->make_literal(std::to_string(-1), core::types::kIntSortId,false), v);
                int v_in_range_lit = term_to_literal(v_in_range);
                Term v_le_max_char = term_manager_->mk_leq(v, term_manager_->make_literal(std::to_string(utils::max_char()), core::types::kIntSortId,false));
                int v_le_max_char_lit = term_to_literal(v_le_max_char);
                cnf_container_->add_cnf_clause({v_in_range_lit});
                cnf_container_->add_cnf_clause({v_le_max_char_lit});
            }else if(kind==Kind::STR_TO_INT){
                // v can not be negative execpt -1
                Term v_in_range = term_manager_->mk_leq(term_manager_->make_literal(std::to_string(-1), core::types::kIntSortId,false), v);
                int v_in_range_lit = term_to_literal(v_in_range);
                cnf_container_->add_cnf_clause({v_in_range_lit});
                if(term_kind(children[0])==Kind::STR_AT){
                    // v<10
                    Term v_lt_10 = term_manager_->mk_leq(v, term_manager_->make_literal(std::to_string(9), core::types::kIntSortId,false));
                    int v_lt_10_lit = term_to_literal(v_lt_10);
                    cnf_container_->add_cnf_clause({v_lt_10_lit});
                }
                if(term_kind(children[0])==Kind::STR_SUBSTR){
                    if(term_is_int_literal(term_children(children[0])[2])){
                        int64_t len = term_int_value(term_children(children[0])[2]);
                        // v<=10^len-1
                        int64_t bound = 1;
                        for(auto i=0;i<len;i++) bound*=10;
                        bound-=1;
                        Term v_le_bound = term_manager_->mk_leq(v, term_manager_->make_literal(std::to_string(bound), core::types::kIntSortId,false));
                        int v_le_bound_lit = term_to_literal(v_le_bound);
                        cnf_container_->add_cnf_clause({v_le_bound_lit});
                    }
                }
                // arg in num <-> v>=0
                Term zero = term_manager_->make_literal(std::to_string(0), core::types::kIntSortId,false);
                Term nine = term_manager_->make_literal(std::to_string(9), core::types::kIntSortId,false);
                Term zero_str = term_manager_->make_literal("0", core::types::kStringSortId, false, utils::mstring::decode("0"));
                Term nine_str = term_manager_->make_literal("9", core::types::kStringSortId, false, utils::mstring::decode("9"));
                Term arg_in_num = term_manager_->mk_str_in_re(arg, term_manager_->mk_re_concat({term_manager_->mk_re_range(zero_str, nine_str), term_manager_->mk_re_star(term_manager_->mk_re_range(zero_str, nine_str))}));
                build_str_in_re(arg_in_num);
                int arg_in_num_lit = term_to_literal(arg_in_num);
                Term v_ge_zero = term_manager_->mk_leq(zero, v);
                int v_ge_zero_lit = term_to_literal(v_ge_zero);
                cnf_container_->add_cnf_clause({-arg_in_num_lit, v_ge_zero_lit});
                cnf_container_->add_cnf_clause({arg_in_num_lit, -v_ge_zero_lit});

                // v>=10 <-> arg in 0*(1-9)(0-9)+
                Term v_ge_ten = term_manager_->mk_leq(term_manager_->make_literal(std::to_string(10), core::types::kIntSortId,false), v);
                int v_ge_ten_lit = term_to_literal(v_ge_ten);
                cnf_container_->add_cnf_clause({-v_ge_ten_lit, v_ge_zero_lit});
                Term arg_in_term = term_manager_->mk_str_in_re(arg, term_manager_->mk_re_concat({term_manager_->mk_re_star(term_manager_->mk_str_to_re(zero_str)), term_manager_->mk_re_range(one_str, nine_str), term_manager_->mk_re_range(zero_str, nine_str),term_manager_->mk_re_star(term_manager_->mk_re_range(zero_str, nine_str))}));
                int arg_in_term_lit = term_to_literal(arg_in_term);
                build_str_in_re(arg_in_term);
                cnf_container_->add_cnf_clause({-v_ge_ten_lit, arg_in_term_lit});
                cnf_container_->add_cnf_clause({v_ge_ten_lit, -arg_in_term_lit});

                // 0<=v<10 <-> arg in 0*(0-9)
                Term v_lt_ten = term_manager_->mk_leq(v, term_manager_->make_literal(std::to_string(9), core::types::kIntSortId,false));
                int v_lt_ten_lit = term_to_literal(v_lt_ten);
                cnf_container_->add_cnf_clause({v_lt_ten_lit, v_ge_zero_lit});
                Term arg_in_zero_to_nine_plus = term_manager_->mk_str_in_re(arg, term_manager_->mk_re_concat({term_manager_->mk_re_star(term_manager_->mk_str_to_re(zero_str)), term_manager_->mk_re_range(zero_str, nine_str)}));
                int arg_in_zero_to_nine_plus_lit = term_to_literal(arg_in_zero_to_nine_plus);
                build_str_in_re(arg_in_zero_to_nine_plus);
                cnf_container_->add_cnf_clause({-v_lt_ten_lit, -v_ge_zero_lit, arg_in_zero_to_nine_plus_lit});
                cnf_container_->add_cnf_clause({v_lt_ten_lit, -arg_in_zero_to_nine_plus_lit});
                cnf_container_->add_cnf_clause({v_ge_zero_lit, -arg_in_zero_to_nine_plus_lit});


                // Term v_eq_zero = term_manager_->mk_eq(zero, v);
                // int v_eq_zero_lit = term_to_literal(v_eq_zero);
                // Term all_zero = term_manager_->mk_str_in_re(arg, term_manager_->mk_re_concat({term_manager_->mk_str_to_re(zero_str), term_manager_->mk_re_star(term_manager_->mk_str_to_re(zero_str))}));
                // build_str_in_re(all_zero);
                // int all_zero_lit = term_to_literal(all_zero);
                // cnf_container_->add_cnf_clause({-v_eq_zero_lit, all_zero_lit});
                // cnf_container_->add_cnf_clause({v_eq_zero_lit, -all_zero_lit});

                // cnf_container_->add_cnf_clause({v_eq_zero_lit,-v_ge_zero_lit});
                // cnf_container_->add_cnf_clause({-v_eq_zero_lit,v_ge_zero_lit});

            }
        }
    }

    void build_comparison(const Term& term){
        Term less = term_children(term)[0];
        Term more = term_children(term)[1];
        core_literals_.insert(term_to_literal(term));
        if(term_kind(term)==Kind::GT||term_kind(term)==Kind::GEQ){
            std::swap(less, more);
        }
        if(term_is_int_literal(less)){
            if(term_kind(more)==Kind::STR_LENGTH&&term_is_variable(term_children(more)[0])){
                int len = term_int_value(less);
                // |s| >(=) len
                if(len<10){
                    int lit = term_to_literal(term);
                    for(int i=0;i<len-1;i++){
                        Term i_term = term_manager_->make_literal(std::to_string(i), core::types::kIntSortId,false);
                        Term leq_term = term_manager_->mk_leq(i_term, more);
                        int leq_lit = term_to_literal(leq_term);
                        cnf_container_->add_cnf_clause({-lit, leq_lit});
                    }
                }
            }
        }
        if(term_kind(term)==Kind::GT||term_kind(term)==Kind::LT){
            Term eq_term = term_manager_->mk_eq(less, more);
            int lit = term_to_literal(eq_term);
            int self_lit = term_to_literal(term);
            cnf_container_->add_cnf_clause({-self_lit, -lit});
        }
    }

    void build_ite(const Term& term){
        // return;
        built_terms_.insert(term);
        if(cnf_container_->get_cnf_mapper()->contains(term)) return;
        Term condition = term_children(term)[0];
        Term then_term = term_children(term)[1];
        Term else_term = term_children(term)[2];
        if(term_is_int(then_term)&&term_is_int(else_term)){
            Term v = term_manager_->mk_var(core::types::kIntSortId, "__ite_int");
            if(cm_->term_to_var.find(term)==cm_->term_to_var.end()){
                cm_->term_to_var[term]=v;
            }else v = cm_->term_to_var[term];

            core_literals_.insert(term_to_literal(condition));
            Term eq_then = term_manager_->mk_eq(v, then_term);
            int eq_then_lit = term_to_literal(eq_then);
            Term eq_else = term_manager_->mk_eq(v, else_term);
            int eq_else_lit = term_to_literal(eq_else);

            // condition -> eq_then_lit 
            // -condition -> eq_else_lit
            cnf_container_->add_cnf_clause({eq_then_lit, -term_to_literal(condition)});
            cnf_container_->add_cnf_clause({eq_else_lit, term_to_literal(condition)});
            cnf_container_->add_cnf_clause({eq_then_lit, eq_else_lit});
            
        }
    }


    void build_axiom(mocha::Term term){
        // std::cout<<term_to_string(term)<<" !!\n";
        //todo:
        if(built_terms_.find(term)!=built_terms_.end()) return;
        TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(term.context()));
        Kind kind = term_kind(term);
        switch (kind){
        // case Kind::ITE:
        //     build_ite(term);
        //     break;
        case Kind::STR_LENGTH:
            build_str_length(term);
            break;
        case Kind::STR_CONTAINS:
            build_contains(term);
            build_not_contains(term);
            break;
        case Kind::STR_REP_ALL:
            build_replace_all(term);
            break;
        case Kind::STR_REP:
            build_replace(term);
            break;
        case Kind::STR_REP_RE_ALL:
            build_replace_re_all(term);
            break;
        case Kind::STR_REP_RE:
            build_replace_re(term);
            break;
        case Kind::STR_IN_RE:
            build_str_in_re(term);
            break;
        case Kind::STR_PREFIXOF:
            build_str_prefixof(term);
            break;
        case Kind::STR_SUFFIXOF:
            build_str_suffixof(term);
            break;
        case Kind::STR_INDEXOF:
            build_str_indexof(term);
            break;
        case Kind::STR_SUBSTR:
            build_str_substr(term);
            break;
        case Kind::STR_FROM_INT:
        case Kind::STR_FROM_CODE:
        // case Kind::STR_FROM_REAL:
        case Kind::STR_TO_INT:
        case Kind::STR_TO_CODE:
        // case Kind::STR_TO_REAL:
            build_conversion(term);
            break;
        case Kind::GEQ:
        case Kind::LEQ:
        case Kind::GT:
        case Kind::LT:
            build_comparison(term);
            break;
        case Kind::EQ:
            {
                int lit = term_to_literal(term);
                core_literals_.insert(lit);
                break;
            }
        case Kind::ITE:
            build_ite(term);
            break;
        default:
            break;
        }
        
    }
    void replace_axiom(Term& term){
        auto i = term; bool value = false;
        if(term_kind(i)==Kind::NOT){
            value = true;
            i = term_children(i)[0];
        }
        auto cst = cm_->parse_string_constraint(-1,i,value);
        term = value?term_manager_->mk_not(cst.root):cst.root;
    }

    void print_statistics() const {
        std::cout << "String Theory Statistics:\n";
        std::cout << "  Propagations: " << propagation_count_ << "\n";
        std::cout << "  Conflicts: " << conflict_count_ << "\n";
    }
    void set_term_manager(std::shared_ptr<TermManager> term_manager){
        term_manager_ = term_manager;
        lm_->set_term_manager(term_manager);
    }
    
private:

    std::unordered_map<Term, std::shared_ptr<Nfa>> term_to_nfa_;
    bool already_conflict = false; 
    void build_conflict_from_arrangement(const arrangement_graph::conflict_info& conflict,
                                        core::theories::theory_conflict& out) {
        out.conflict_clause.clear(); 
        // Add equality reasons
        for (int lit : conflict.equality_reasons) {
            out.conflict_clause.push_back(lit);
        }
        
        // Add disequality reasons
        for (int lit : conflict.disequality_reasons) {
            out.conflict_clause.push_back(lit);
        }
        
        out.reason = "String equality conflict";
    }


    std::shared_ptr<base_checker> checker_= nullptr;
    ProcedureConfig procedure_config_{};
    std::shared_ptr<TermManager> term_manager_= nullptr;
    persistent_vector<Term> assertions;
    persistent_vector<Term> new_assertions;
    
    persistent_vector<int> literals;

    ProcedureController default_controller() const {
        ProcedureController controller;
        controller.config = procedure_config_;
        return controller;
    }

    ProcedureController only_nielsen_controller(std::uint64_t timeout_) const {
        //todo: need to modify when add new procedure
        ProcedureController controller = {
            {0,0,timeout_,0},
            false,false,false,true,false,false,false,
            {20}
        };
        if(cm_->only_str_eq()){
            controller.acceptable_results.insert(10);
        }
        return controller;
    }
};

string_theory_solver::string_theory_solver() 
    : pimpl_(std::make_unique<impl>()) {}

string_theory_solver::~string_theory_solver() = default;

string_theory_solver::string_theory_solver(string_theory_solver&&) noexcept = default;
string_theory_solver& string_theory_solver::operator=(string_theory_solver&&) noexcept = default;

TermTheory string_theory_solver::id() const {
    return TermTheory::String;
}

std::string string_theory_solver::name() const {
    return "Strings";
}

void string_theory_solver::set_literal_mapping(const std::unordered_map<core::theories::literal_id, mocha::Term>& lit_to_term) {
    pimpl_->set_literal_mapping(lit_to_term);
}
void string_theory_solver::set_cnf_container(core::sat::cnf_container* c_container){
    pimpl_->set_cnf_container(c_container);
}

void string_theory_solver::explore_var_len(){
    pimpl_->explore_var_len();
}

bool string_theory_solver::is_theory_term(mocha::Term term) const {
    return pimpl_->is_theory_term(term);
}

bool string_theory_solver::propagate(std::vector<core::theories::theory_lemma>& out_lemmas) {
    return pimpl_->propagate(out_lemmas);
}

int string_theory_solver::check_consistency(core::theories::theory_conflict& out_conflict) {
    return pimpl_->check_consistency(out_conflict);
}

int string_theory_solver::check_core(core::theories::theory_conflict& out_conflict) {
    return pimpl_->check_core(out_conflict);
}
void string_theory_solver::set_term_manager(std::shared_ptr<TermManager> term_manager){
    pimpl_->set_term_manager(term_manager);
}

void string_theory_solver::push() {
    pimpl_->push();
}

void string_theory_solver::pop() {
    pimpl_->pop();
}

void string_theory_solver::length_imply(){
    pimpl_->length_imply();
}

void string_theory_solver::extract_constraints(bool use_new) {
    pimpl_->extract_constraint(use_new);
}


void string_theory_solver::notify_assignment(core::theories::literal_id lit, bool value) {
    pimpl_->notify_assignment(lit, value);
}

void string_theory_solver::notify_backtrack(uint32_t level) {
    pimpl_->notify_backtrack(level);
}

void string_theory_solver::notify_new_decision_level(){
    pimpl_->notify_new_decision_level();
}

void string_theory_solver::print_statistics() const {
    pimpl_->print_statistics();
}

void string_theory_solver::build_axiom(mocha::Term term){
    pimpl_->build_axiom(term);
}

void string_theory_solver::replace_axiom(mocha::Term& term){
    pimpl_->replace_axiom(term);
}

void string_theory_solver::build_contains(const Term& term){
    pimpl_->build_contains(term);
}

void string_theory_solver::build_conversion(const Term& term){
    pimpl_->build_conversion(term);
}
void string_theory_solver::build_ite(const Term& term){
    pimpl_->build_ite(term);
}

void string_theory_solver::build_comparison(const Term& term){
    pimpl_->build_comparison(term);
}

void string_theory_solver::build_not_contains(const Term& term){
    pimpl_->build_not_contains(term);
}
void string_theory_solver::build_replace_all(const Term& term){
    pimpl_->build_replace_all(term);
}
void string_theory_solver::build_replace(const Term& term){
    pimpl_->build_replace(term);
}
void string_theory_solver::build_replace_re(const Term& term){
    pimpl_->build_replace_re(term);
}
void string_theory_solver::build_replace_re_all(const Term& term){
    pimpl_->build_replace_re_all(term);
}
void string_theory_solver::build_str_in_re(const Term& term,bool negative){
    pimpl_->build_str_in_re(term, negative);
}
void string_theory_solver::build_str_length(const Term& term){
    pimpl_->build_str_length(term);
}
void string_theory_solver::build_str_prefixof(const Term& term){
    pimpl_->build_str_prefixof(term);
}
void string_theory_solver::build_str_suffixof(const Term& term){
    pimpl_->build_str_suffixof(term);
}
void string_theory_solver::build_str_indexof(const Term& term){
    pimpl_->build_str_indexof(term);
}
void string_theory_solver::build_str_substr(const Term& term){
    pimpl_->build_str_substr(term);
}
void string_theory_solver::tightest_prefix(const Term& s, const Term& x, std::vector<int> neg_assumptions){
    pimpl_->tightest_prefix(s, x, neg_assumptions);
}

std::unique_ptr<core::theories::theory_solver> make_string_theory_solver() {
    return std::make_unique<string_theory_solver>();
}

} // namespace mocha::theories::strings
