#include "nielsen_checker.h"

#include <algorithm>
#include <queue>
#include <unordered_set>
#include <set>
#include <iostream>

namespace mocha::theories::strings {

void nielsen_checker::propagate_eqs(){
    
}
/*
* @breif Estimate the alphabet of each variable and split equations according to alphabets
*/
void nielsen_checker::calc_alphabet_and_split(){
    
}
void nielsen_checker::remove_trivial(){
    std::vector<word_equation> new_equations;
    for(const auto& eq: equations_){
        if(eq.left==eq.right)continue;
        new_equations.push_back(eq);
    }
    equations_ = new_equations;
}

int nielsen_checker::preprocess(bool underapprox){
    for(auto constraint: cm_->metas.get_metas()){
        if(!constraint.is_eq())continue;
        //todo:use meta
        word_equation eq = normalize(constraint);
        equations_.push_back(eq);
    }
    separate_eqs();
    propagate_eqs();
    remove_trivial();
    calc_alphabet_and_split();
    return 10;
}
void nielsen_checker::init_computation(){ }
void nielsen_checker::group_equations_by_variable(){
    //to debug:
    equation_group group;
    for(size_t i=0;i<equations_.size();i++){
        group.add(equations_[i]);
    }
    equations_groups_.push_back(group);
    return;
    std::unordered_map<int,int> vis;
    for(size_t i=0;i<equations_.size();i++){
        if(!vis[i]){
            equation_group group;
            group.add(equations_[i]);
            vis[i]=1;
            for(size_t j = i+1;j<equations_.size();j++){
                if(!vis[j]){
                    auto lhs_vars_i = equations_[i].left.get_variable_counts();
                    auto rhs_vars_i = equations_[i].right.get_variable_counts();
                    auto lhs_vars_j = equations_[j].left.get_variable_counts();
                    auto rhs_vars_j = equations_[j].right.get_variable_counts();
                    bool connected = false;
                    for(const auto& var_count: lhs_vars_i){
                        if(lhs_vars_j.find(var_count.first)!=lhs_vars_j.end()||
                           rhs_vars_j.find(var_count.first)!=rhs_vars_j.end()){
                            connected = true;
                            break;
                        }
                    }
                    for(const auto& var_count: rhs_vars_i){
                        if(lhs_vars_j.find(var_count.first)!=lhs_vars_j.end()||
                            rhs_vars_j.find(var_count.first)!=rhs_vars_j.end()){
                            connected = true;
                            break;
                        }
                    }
                    if(connected){
                        group.add(equations_[j]);
                        vis[j]=1;
                    }
                }
            }
            equations_groups_.push_back(group);
        }
    }
}

int nielsen_checker::length_sat(equation_group eq_group){
    if(!lm_->is_empty){
        LenNode checker_lengths = eq_group.length_formula;
        auto assert_length = lm_->get_lengths();
       
        LenNode len_node = {LenNodeType::AND, {assert_length, checker_lengths}};
       
        auto lengths = build_length_context(len_node);
        int is_lengths_sat = lm_->check_len_sat(lengths);
        return is_lengths_sat;
    }
    return 10;
}

int nielsen_checker::check(core::theories::theory_conflict& out_conflict) {
    start_check_timer();
    group_equations_by_variable(); //todo:
    auto cmp = [](const auto& pr1, const auto& pr2) { return pr1.second.cost() > pr2.second.cost(); };
    for(auto group: equations_groups_){
        if (should_abort_check()) {
            return 30;
        }
        bool is_sat = false;
        std::set<equation_group> processed_groups;
        // todo: use pbds for priority queue, mac does not support it now
        // pair<now_idx, equation_group>
        std::priority_queue<std::pair<size_t, equation_group>, std::vector<std::pair<size_t, equation_group> >, decltype(cmp)> worklist(cmp);

        worklist.push({0, trim(group)}); 
        while(!worklist.empty()){
            // std::cout<<worklist.size()<<"\n";
            if (should_abort_check()) {
                return 30;
            }
            auto [idx, eq_group] = worklist.top();
            if(eq_group.equations.empty()){
                is_sat = true;
                break;
            }
            if(processed_groups.find(eq_group)!=processed_groups.end()){
                worklist.pop();
                continue;
            }
            if(length_sat(eq_group)==20){
                worklist.pop();
                continue;
            }
            // eq_group.equations[idx].print();
            // std::cout<<eq_group.length_formula.to_string()<<"\n";

           
            if(!eq_group.equations[idx].is_pred_sat()){
                processed_groups.insert(eq_group);
            }
            worklist.pop();
            if(eq_group.equations[idx].is_pred_unsat()||eq_group.equations[idx].is_length_unsat()){
                continue;
            }
            bool fl = false;
            for(auto& eq: eq_group.equations){
                if(eq.is_length_unsat()||eq.is_pred_unsat()){
                    fl =true; break;
                }
            }
            if(fl)continue;
            
            // todo: add one vars check
            for(; idx < eq_group.equations.size(); idx++) {
                if(!eq_group.equations[idx].is_pred_sat()) {
                    break;
                }
            }
            eq_group.remove_front(idx);
            
            idx = 0;
            if(idx >= eq_group.equations.size()) {
                is_sat = true;
                break;
            }
            
            std::vector<equation_group> nielsen_group = nielsen_rules(eq_group, idx);
            for(const auto& ng : nielsen_group) {
                equation_group rpl = trim(ng);
                rpl = trans(rpl);
                if(rpl.equations[idx].is_pred_unsat() || rpl.equations[idx].is_length_unsat()) {
                    continue;
                }
                // worklist.push({idx, rpl});
                if(processed_groups.find(rpl) == processed_groups.end()) {
                    // processed_groups.insert(rpl);
                    worklist.push({idx, rpl});
                }
            }
        }
        
        if(!is_sat){
            return 20;
        }
    }
    // todo: it looks like nielsen based checking keep length-consistent, is it neccessary to check length consistency?
    equations_.clear();
    return 10;
}

equation_group nielsen_checker::trans(equation_group group){
    equation_group res;
    res.coef = group.coef;
    res.var_to_len = group.var_to_len;
    res.length_formula = group.length_formula;
    std::vector<std::pair<std::vector<string_term>, std::vector<string_term>>> ret;
    for(const auto& eq: group.equations){
        auto left = eq.left,right = eq.right;
        size_t szl = left.size(),szr = right.size();
        auto occurLeft = left.get_variable_counts();
        auto occurRight = right.get_variable_counts();
        bool allLeft = true, allRight = true;
        auto s = left.get_variables(),s2 = right.get_variables();
        s.insert(s2.begin(),s2.end());
        size_t cnt = 0,cof = 0;
        std::vector<mocha::Term> vars;
        for(const auto& t : s) {
            if(occurLeft[t] > occurRight[t]) allLeft = false,vars.push_back(t),cof=occurLeft[t]-occurRight[t],cnt+=1;
            if(occurLeft[t] < occurRight[t]) allRight = false,vars.push_back(t),cof=occurRight[t]-occurLeft[t],cnt+=1;  
        }
        if(cnt==1&&cof){
            size_t var_len = allLeft?left.literal_sum_-right.literal_sum_:right.literal_sum_-left.literal_sum_;
            var_len/=cof;
            if(szl>=1&&term_is_variable(left[0].term) && occurLeft[left[0].term]!=occurRight[left[0].term]){
                std::vector<string_term> rep;
                if(szr>=var_len){
                    bool flag = true;
                    for(size_t i=0;i<var_len;i++){
                        rep.push_back(right[i]);
                        if(term_is_variable(right[i].term))flag = false;
                    }
                    if(flag){
                        ret.push_back({{left[0]}, rep});
                        break;
                    }
                }
            }
            if(szr>=1&&term_is_variable(right[0].term) && occurLeft[right[0].term]!=occurRight[right[0].term]){
                std::vector<string_term> rep;
                if(szl>=var_len){
                    bool flag = true;
                    for(size_t i=0;i<var_len;i++){
                        rep.push_back(left[i]);
                        if(term_is_variable(left[i].term))flag = false;
                    }
                    if(flag){
                        ret.push_back({{right[0]}, rep});
                        break;
                    }
                }
            }
            if(szl>=1&&term_is_variable(left[szl-1].term) && occurLeft[left[szl-1].term]!=occurRight[left[szl-1].term]){
                std::vector<string_term> rep;
                if(szr>=var_len){
                    bool flag = true;
                    for(size_t i=szr-1;i>szr-1-var_len;i--){
                        rep.push_back(right[i]);
                        if(term_is_variable(right[i].term))flag = false;
                    }
                    std::reverse(rep.begin(), rep.end());
                    if(flag){
                        ret.push_back({{left[szl-1]}, rep});
                        break;
                    }
                }
            }
            if(szr>=1&&term_is_variable(right[szr-1].term) && occurLeft[right[szr-1].term]!=occurRight[right[szr-1].term]){
                std::vector<string_term> rep;
                if(szl>=var_len){
                    bool flag = true;
                    for(size_t i=szl-1;i>szl-1-var_len;i--){
                        rep.push_back(left[i]);
                        if(term_is_variable(left[i].term))flag = false;
                    }
                    std::reverse(rep.begin(), rep.end());
                    if(flag){
                        ret.push_back({{right[szr-1]}, rep});
                        break;
                    }
                }
            }
        }
        
        if(left.literal_sum_ == right.literal_sum_) {
            if(allRight){
                for(auto& t : vars) {
                    ret.push_back({{string_term(t)},{}}); 
                }
            }
            if(allLeft){
                for(auto& t : vars) {
                    ret.push_back({{string_term(t)},{}}); 
                }
            }
        }
        }
        res = group;
        for(const auto& l : ret){
            equation_group new_group;
            new_group.var_to_len = res.var_to_len;
            new_group.coef = res.coef;
            new_group.length_formula = res.length_formula;
            assert(l.first.size()==1);
            if(!lm_->is_empty){
                if(l.second.empty()){
                    new_group.length_formula = LenNode(LenNodeType::AND,{new_group.length_formula,LenNode(LenNodeType::EQ,{new_group.var_to_len[l.first[0]], LenNode(0)})});
                    new_group.var_to_len[l.first[0]] = LenNode(0);
                }else{
                    LenNode right_len = LenNode(LenNodeType::PLUS, {});
                    int fl = 0;
                    for(const auto& term: l.second){
                        if(term==l.first[0]){
                            fl = 1;
                        }
                        assert(new_group.var_to_len.find(term)!=new_group.var_to_len.end());
                        right_len.succ.push_back(new_group.var_to_len[term]);
                    }
                    LenNode rep_len = LenNode(LenNodeType::EQ, {new_group.var_to_len[l.first[0]], right_len});
                    new_group.length_formula = LenNode(LenNodeType::AND,{new_group.length_formula,rep_len});
                    new_group.var_to_len[l.first[0]] = right_len;
                }
            }
            for(word_equation eq: res.equations){
                new_group.add(eq.apply(l.first, l.second));
            }
            res = new_group;
        }
        if(ret.empty())return group;
        return trim(res);
}

std::vector<equation_group> nielsen_checker::nielsen_rules(equation_group group, size_t idx){
    std::vector<equation_group> res;
    auto now_eq = group.equations[idx];
    auto left = now_eq.left;
    auto right = now_eq.right;
    // size_t szl = left.size(),szr = right.size();
    if(left.size() > 0 && right.size() > 0 && term_is_variable(left[0].term)) {
        bool fl = false;
        for(auto i:right.terms){
            if(term_is_variable(i.term)){
                if(i.term == left[0].term) fl = true; 
                break;
            }
        }
        if(fl&&!lm_->is_empty){
            // x.. = s.x..
            utils::mstring str{},circle{};
            for(int i=1;i<left.size();i++){
                if(term_is_variable(left[i].term)) break;
                str = str.concat(term_string_value(left[i].term));
            }
            std::vector<string_term> rep;
            LenNode zero = LenNode(LenNodeType::PLUS, {LenNode(0)});
            for(int i=0;i<right.size();i++){
                equation_group new_group;
                new_group.coef = -1;
                new_group.var_to_len = group.var_to_len;
                new_group.length_formula = group.length_formula;
                if(right[i].term == left[0].term){
                    break;
                }
                rep.push_back(right[i]);
                circle = circle.concat(term_string_value(right[i].term));
                zero.succ.push_back(new_group.var_to_len[right[i]]);
                if(!lm_->is_empty){
                    new_group.length_formula = LenNode(LenNodeType::AND,{new_group.length_formula,LenNode(LenNodeType::EQ,{zero, new_group.var_to_len[left[0]]})});
                    new_group.var_to_len[left[0]] = zero;
                }
                for(word_equation eq: group.equations){
                    new_group.add(eq.apply({left[0]}, rep));
                }
                res.push_back(new_group);
            }
            // x.. = sx.. -> y..=sy.. and |x|=k*s+|y| and |y|<|s|
            Term n_left = term_manager_->mk_var(core::types::kStringSortId,"__n_left");
            Term n_right = term_manager_->mk_var(core::types::kStringSortId,"__n_right");
            Term k = term_manager_->mk_var(core::types::kIntSortId,"__nielsen_coef");
            equation_group new_group;
            new_group.coef = -1;
            new_group.var_to_len = group.var_to_len;
            new_group.length_formula = group.length_formula;
            if(!lm_->is_empty){
                new_group.var_to_len[n_left] = LenNode(n_left);
                new_group.var_to_len[n_right] = LenNode(n_right);
                // |x|=k*s+|y|
                LenNode k_mul_s = LenNode(LenNodeType::PLUS,{LenNode(LenNodeType::TIMES, {zero,LenNode(k)}),LenNode(n_right)});
                new_group.length_formula = LenNode(LenNodeType::AND,{new_group.length_formula,LenNode(LenNodeType::EQ,{new_group.var_to_len[left[0]], k_mul_s})});
                new_group.length_formula = LenNode(LenNodeType::AND,{new_group.length_formula,LenNode(LenNodeType::LEQ,{LenNode(1),LenNode(k)})});
                // |y|<|s|
                new_group.length_formula = LenNode(LenNodeType::AND,{new_group.length_formula,LenNode(LenNodeType::LT,{new_group.var_to_len[n_right], zero})});
                new_group.length_formula = LenNode(LenNodeType::AND,{new_group.length_formula,LenNode(LenNodeType::LT,{ LenNode(0),new_group.var_to_len[n_right]})});
                // |x|=|n_left|+zero+|n_right|
                LenNode n_left_plus = LenNode(LenNodeType::PLUS,{new_group.var_to_len[n_left], zero, new_group.var_to_len[n_right]});
                new_group.length_formula = LenNode(LenNodeType::AND,{new_group.length_formula,LenNode(LenNodeType::EQ,{new_group.var_to_len[left[0]], n_left_plus})});
            }
            // std::vector<string_term> rep_new = {string_term(n_left)};
            // for(auto i:rep)rep_new.push_back(i);
            // rep_new.push_back(string_term(n_right));
            for(int i =0;i<group.equations.size();i++){
                if(i == idx){
                    word_sequence new_left = left;
                    new_left.terms[0] = string_term(n_right);
                    word_sequence new_right=right;
                    new_right.terms[rep.size()] = string_term(n_right);
                    new_group.add(word_equation(new_left, new_right));
                    continue;
                }
                new_group.add(group.equations[i]);
            }
            // x = n_right+s+n_left
            word_sequence new_left = word_sequence({left[0]});
            word_sequence new_right = word_sequence(rep);
            new_right.terms.insert(new_right.terms.begin(), n_left);
            new_right.terms.push_back(n_right);
            new_group.add(word_equation(new_left, new_right));
            if(is_circle_contain(circle, str)){
                res.push_back(new_group);
            }
        }else{
            equation_group new_group;
            new_group.var_to_len = group.var_to_len;
            new_group.length_formula = group.length_formula;
            // left[0] = right[0]left'[0] -> |left[0]|>=|right[0]| and |left'[0]|=|left[0]|-|right[0]|
            // update var_to_len and length_formula
            if(!lm_->is_empty){
                new_group.length_formula = LenNode(LenNodeType::AND,{new_group.length_formula,LenNode(LenNodeType::LEQ,{new_group.var_to_len[right[0]], new_group.var_to_len[left[0]]})});
                new_group.var_to_len[left[0]] = LenNode(LenNodeType::MINUS,{new_group.var_to_len[left[0]],new_group.var_to_len[right[0]]});  
            }
            for(word_equation eq: group.equations){
                new_group.add(eq.apply({left[0]}, {right[0], left[0]}));
            }
            res.push_back(new_group);
        }
        
       
        //todo:add alphabet check
    }
    if(left.size() > 0 && right.size() > 0 && term_is_variable(right[0].term) ) {
        bool fl = false;
        for(auto i:left.terms){
            if(term_is_variable(i.term)){
                if(i.term == right[0].term) fl = true; 
                break;
            }
        }
        if(fl&&!lm_->is_empty){
            // x.. = s.x..
            utils::mstring str{},circle{};
            for(int i=1;i<right.size();i++){
                if(term_is_variable(right[i].term)) break;
                str = str.concat(term_string_value(right[i].term));
            }
            std::vector<string_term> rep;
            LenNode zero = LenNode(LenNodeType::PLUS, {LenNode(0)});
            for(int i=0;i<left.size();i++){
                equation_group new_group;
                new_group.coef = -1;
                new_group.var_to_len = group.var_to_len;
                new_group.length_formula = group.length_formula;
                if(left[i].term == right[0].term){
                    break;
                }
                rep.push_back(left[i]);
                circle = circle.concat(term_string_value(left[i].term));
                zero.succ.push_back(new_group.var_to_len[left[i]]);
                 if(!lm_->is_empty){
                    new_group.length_formula = LenNode(LenNodeType::AND,{new_group.length_formula,LenNode(LenNodeType::EQ,{zero, new_group.var_to_len[right[0]]})});
                    new_group.var_to_len[right[0]] = zero;
                 }
                for(word_equation eq: group.equations){
                    new_group.add(eq.apply({right[0]}, rep));
                }
                res.push_back(new_group);
            }
            // x.. = sx.. -> y..=sy.. and |x|=k*s+|y| and |y|<|s|
            Term n_left = term_manager_->mk_var(core::types::kStringSortId,"__n_left");
            Term n_right = term_manager_->mk_var(core::types::kStringSortId,"__n_right");
            Term k = term_manager_->mk_var(core::types::kIntSortId,"__nielsen_coef");
            equation_group new_group;
            new_group.coef = -1;
            new_group.var_to_len = group.var_to_len;
            new_group.length_formula = group.length_formula;
            if(!lm_->is_empty){
                new_group.var_to_len[n_left] = LenNode(n_left);
                new_group.var_to_len[n_right] = LenNode(n_right);
                // |x|=k*s+|y|
                LenNode k_mul_s = LenNode(LenNodeType::PLUS,{LenNode(LenNodeType::TIMES, {zero,LenNode(k)}),LenNode(n_right)});
                new_group.length_formula = LenNode(LenNodeType::AND,{new_group.length_formula,LenNode(LenNodeType::EQ,{new_group.var_to_len[right[0]], k_mul_s})});
                // |y|<|s|
                new_group.length_formula = LenNode(LenNodeType::AND,{new_group.length_formula,LenNode(LenNodeType::LT,{new_group.var_to_len[n_right], zero})});
                // |x|=|n_left|+zero+|n_right|
                LenNode n_left_plus = LenNode(LenNodeType::PLUS,{new_group.var_to_len[n_left], zero, new_group.var_to_len[n_right]});
                new_group.length_formula = LenNode(LenNodeType::AND,{new_group.length_formula,LenNode(LenNodeType::EQ,{new_group.var_to_len[right[0]], n_left_plus})});
            }
            // std::vector<string_term> rep_new = {string_term(n_left)};
            // for(auto i:rep)rep_new.push_back(i);
            // rep_new.push_back(string_term(n_right));
            for(int i =0;i<group.equations.size();i++){
                if(i == idx){
                    word_sequence new_left = left;
                    word_sequence new_right=right;
                    new_right.terms[0] = string_term(n_right);
                    new_left.terms[rep.size()] = string_term(n_right);
                    new_group.add(word_equation(new_left, new_right));
                    continue;
                }
                new_group.add(group.equations[i]);
            }
            // x = n_right+s+n_left
            word_sequence new_left = word_sequence({right[0]});
            word_sequence new_right = word_sequence(rep);
            new_right.terms.insert(new_right.terms.begin(), n_left);
            new_right.terms.push_back(n_right);
            new_group.add(word_equation(new_left, new_right));
            if(is_circle_contain(circle, str)){
                res.push_back(new_group);
            }
        }else{
            equation_group new_group;
            new_group.var_to_len = group.var_to_len;
            new_group.length_formula = group.length_formula;
            //vice versa
            if(!lm_->is_empty){
                new_group.length_formula = LenNode(LenNodeType::AND,{new_group.length_formula,LenNode(LenNodeType::LEQ,{new_group.var_to_len[left[0]], new_group.var_to_len[right[0]]})});
                new_group.var_to_len[right[0]] = LenNode(LenNodeType::MINUS,{new_group.var_to_len[right[0]],new_group.var_to_len[left[0]]});
            }
            for(word_equation eq: group.equations){
                new_group.add(eq.apply({right[0]}, {left[0], right[0]}));
            }

            res.push_back(new_group);
        }
        
    }

    if(left.size() > 0 && term_is_variable(left[0].term)) {
        equation_group new_group;
        new_group.var_to_len = group.var_to_len;
        new_group.length_formula = group.length_formula;
        // |left[0]|=0
        if(!lm_->is_empty){
            new_group.length_formula = LenNode(LenNodeType::AND,{new_group.length_formula,LenNode(LenNodeType::EQ,{new_group.var_to_len[left[0]], LenNode(0)})});
            new_group.var_to_len[left[0]] = LenNode(0);
        }
        
        for(word_equation eq: group.equations){
            new_group.add(eq.apply({left[0]}, {}));
        }
        res.push_back(new_group);
        
    }
    if(right.size() > 0 && term_is_variable(right[0].term)) {
        equation_group new_group;
        new_group.var_to_len = group.var_to_len;
        new_group.length_formula = group.length_formula;
        // |right[0]|=0
        if(!lm_->is_empty){
            new_group.length_formula = LenNode(LenNodeType::AND,{new_group.length_formula,LenNode(LenNodeType::EQ,{new_group.var_to_len[right[0]], LenNode(0)})});
            new_group.var_to_len[right[0]] = LenNode(0);
        }
        
            for(word_equation eq: group.equations){
                new_group.add(eq.apply({right[0]}, {}));
            }
            res.push_back(new_group);
        
    }
    return res;
}



equation_group nielsen_checker::trim(equation_group group){
    equation_group res;
    res.var_to_len = group.var_to_len;
    res.coef = group.coef;
    res.length_formula = group.length_formula;
    // std::cout<<"========\n";
    // group.equations[0].print();
    // std::cout<<group.length_formula.to_string()<<"\n";
    // std::cout<<"----------\n";
    for(auto eq: group.equations){
        word_equation new_eq = eq;
        word_sequence left = eq.left;
        word_sequence right = eq.right;
        size_t len = std::min(left.terms.size(), right.terms.size());
        size_t i =0;
        for(; i < len; i++) {
            if(left.terms[i] != right.terms[i]) {
                break;
            }
        }
        int left_idx = left.terms.size() -1;
        int right_idx = right.terms.size() -1;
        for(; left_idx >=0 && right_idx >=0 && left_idx > (int)i && right_idx > (int)i; left_idx--, right_idx--) {
            if(left.terms[left_idx] != right.terms[right_idx]) {
                break;
            }
        }
        new_eq.left = word_sequence(std::vector<string_term>(left.terms.begin()+i, left.terms.begin() + left_idx + 1));
        new_eq.right = word_sequence(std::vector<string_term>(right.terms.begin()+i, right.terms.begin() + right_idx + 1));
        res.add(new_eq);
    }
    return res;
}

word_equation nielsen_checker::normalize(Meta meta) {
    //todo: simplified implementation now
    
    auto build_seq=[&](std::vector<Term> terms)-> std::vector<string_term>{
        std::vector<string_term> seq;
        // auto term_manager_ = static_cast<core::term::TermManager*>(const_cast<void*>(terms[0].context()));
        std::vector<Term> children=terms;

        for(const auto& child: children){
            string_term child_term;
            child_term.term = child;
            if(term_kind(child)==Kind::Literal){
                child_term.is_variable = false;
                auto val = term_string_value(child);
                for(auto cp : val.data()){
                    Term str_lit = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring({cp}));
                    child_term.term = str_lit;
                    seq.push_back(child_term);
                }
            }else{
                if(!term_is_variable(child)){
                    throw std::runtime_error("unsupported term in equation: "+term_to_string(child));
                }
                seq.push_back(child_term);
            }
        }
        return seq;
    };
    word_equation eq;
    if (meta.is_eq() && meta.get_all_args().size() >= 2) {
        eq.left=word_sequence(build_seq(meta.get_args(0)));
        eq.right=word_sequence(build_seq(meta.get_args(1))); 
    }
    
    return eq;
}

} // namespace mocha::theories::strings
