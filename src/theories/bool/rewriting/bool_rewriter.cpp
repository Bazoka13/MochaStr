#include "mocha/theories/bool/bool_rewriter.h"

#include <memory>
#include <string_view>
#include <unordered_set>
#include <algorithm>
#include <iostream>

#include "mocha/api/term.h"
#include "core/term/term_impl.h"
#include "mocha/preprocessing/rewriter/rewrite_rule.h"

using TermManager = mocha::core::term::TermManager;

namespace mocha::theories::bool_theory {

BoolTheoryRewriter::BoolTheoryRewriter(TermManager* tm)
    : ::mocha::theories::rewriting::TheoryRewriter(tm) {}

std::unique_ptr<rewriting::TheoryRewriter> make_bool_rewriter(TermManager* tm) {
    return std::make_unique<BoolTheoryRewriter>(tm);
}

RewriteResponse BoolTheoryRewriter::pre_rewrite(const Term& term) {
    // Pre-rewrite phase for early simplifications
    Kind k = term_kind(term);
    switch (k) {
        case Kind::NOT: {
            return rewrite_not(term);  
            break;
        }
        case Kind::OR: {
            return rewrite_or(term);  
            break;
        }
        default:
            break;
    }
    
    return RewriteResponse::done(term);
}

RewriteResponse BoolTheoryRewriter::post_rewrite(const Term& term) {
    Kind k = term_kind(term);  
    switch (k) {
        case Kind::AND:
            return rewrite_and(term,false);
        case Kind::OR:
            return rewrite_or(term,false);
        case Kind::NOT:
            return rewrite_not(term,false);
        case Kind::XOR:
            return rewrite_xor(term,false);
        case Kind::ITE:{
            auto res=  rewrite_ite(term,false);
            // std::cout<<"rewrite ite: "<<term_to_string(term)<<" -> "<<term_to_string(res.term)<<std::endl;
            return res;
        }
        case Kind::EQ:
            return rewrite_eq(term,false);
        default:
            break;
    }
    return RewriteResponse::done(term);
}

RewriteResponse BoolTheoryRewriter::rewrite_and(const Term& term, bool is_pre) {
    // std::cout<<"rewrite and: "<<term_to_string(term)<<" is_pre: "<<is_pre<<"\n";
    std::vector<Term> tmp_children = term_children(term);
    std::vector<Term> children;
    bool contain_or = false;
    for(auto child:tmp_children){
        if(term_is_variable(child)){
            if(term_reference_count(child)==1)continue;
        }
        if(term_kind(child)==Kind::OR){
            contain_or = true;
        }
        if(term_kind(child)==Kind::AND){
            std::vector<Term> grand_children = term_children(child);
            children.insert(children.end(), grand_children.begin(), grand_children.end());
        }
        children.push_back(child);
    }
    // Empty and -> true
    if (children.empty()) {
        return RewriteResponse::done(term_manager_->kTrue());
    }
    // todo: unique is low-efficiency, consider optimization in the future
    std::sort(children.begin(), children.end(),[&](const Term& a, const Term& b){
        return a.id() < b.id();
    });
    auto result2 = std::unique(children.begin(), children.end());
    children.resize(distance(children.begin(), result2));

    // Check for simplifications with true/false
    std::vector<TermId> non_trivial;
    std::unordered_set<TermId> child_ids;
    for (const auto& child : children) {
        child_ids.insert(child.id());
    }
    for (const auto& child : children) {
        if (child==term_manager_->kFalse()) {
            // and(false, ...) -> false
            return RewriteResponse::done(term_manager_->kFalse());
        }
        if (!is_true(child)) {
            non_trivial.push_back(child.id());
        }
        if (term_kind(child) == Kind::NOT) {
            std::vector<Term> not_children = term_children(child);
            if (!not_children.empty()) {
                TermId inner_id = not_children[0].id();
                if (child_ids.find(inner_id) != child_ids.end()) {   
                    // and(x, not(x),...) -> false   
                    return RewriteResponse::done(term_manager_->kFalse());
                }
            }
        }
    }
    
    // All children were true -> true
    if (non_trivial.empty()) {
        return RewriteResponse::done(term_manager_->kTrue());
    }
    
    // Single non-trivial child -> return that child
    if (non_trivial.size() == 1) {
        return RewriteResponse::done(make_term(non_trivial[0], term.context()));
    }
    std::vector<Term> result_children;
    for (auto id : non_trivial) {
        result_children.push_back(make_term(id, term.context()));
    }
    Term result = term_manager_->mk_and(result_children);
    // Check if we simplified anything
    if (non_trivial.size() < children.size()) {
        // Need to rebuild the term with only non-trivial children
        return RewriteResponse::again(result);
    }
    if(result_children.size()==2&&contain_or){
        int idx = -1;
        if(term_kind(result_children[0])!=Kind::OR){
            idx = 0;
        } else if(term_kind(result_children[1])!=Kind::OR){
            idx = 1;
        }
        if(idx!=-1){
            std::vector<Term> or_children;
            for(auto i:term_children(result_children[1-idx])){
                or_children.push_back(term_manager_->mk_and({i,result_children[idx]}));
            }
            result = term_manager_->mk_or(or_children);
        }

    }
    return RewriteResponse::done(result);
}

bool is_eq(Term l1,Term r1,Term l2,Term r2){
    return (l1==l2&&r1==r2)||(l1==r2&&r1==l2);
}

RewriteResponse BoolTheoryRewriter::rewrite_or(const Term& term, bool is_pre) {
    std::vector<Term> tmp_children = term_children(term);
    std::vector<Term> children;
    for(auto child:tmp_children){
        if(term_kind(child)==Kind::OR){
            std::vector<Term> grand_children = term_children(child);
            children.insert(children.end(), grand_children.begin(), grand_children.end());
        } else {
            children.push_back(child);
        }
    }
    // Empty or -> false
    if (children.empty()) {
        return RewriteResponse::done(term_manager_->kFalse());
    }

    // todo: unique is low-efficiency, consider optimization in the future
    std::sort(children.begin(), children.end(),[&](const Term& a, const Term& b){
        return a.id() < b.id();
    });
    auto result2 = std::unique(children.begin(), children.end());
    children.resize(std::distance(children.begin(), result2));

    // Check for simplifications with true/false
    std::vector<Term> non_trivial;
    std::unordered_set<TermId> child_ids;
    for (const auto& child : children) {
        child_ids.insert(child.id());
    }
    for (const auto& child : children) {
        if (is_true(child)) {
            // or(true, ...) -> true
            return RewriteResponse::done(term_manager_->kTrue());
        }
        if (!is_false(child)) {
            bool fl = false;
            if(term_kind(child)==Kind::EQ){
                for(const auto& j: non_trivial){
                    if(term_kind(j)==Kind::EQ){
                        if(is_eq(term_children(child)[0],term_children(child)[1],term_children(j)[0],term_children(j)[1])){
                            fl = true;
                            break;
                        }
                    }
                }
            }
            if(!fl){
                non_trivial.push_back(child);
            }
        }
        if (term_kind(child) == Kind::NOT) {
            std::vector<Term> not_children = term_children(child);
            if (!not_children.empty()) {
                TermId inner_id = not_children[0].id();
                if (child_ids.find(inner_id) != child_ids.end()) {   
                    // or(x, not(x),...) -> true   
                    return RewriteResponse::done(term_manager_->kTrue());
                }
            }
        }
    }

    // All children were false -> false
    if (non_trivial.empty()) {
        return RewriteResponse::done(term_manager_->kFalse());
    }
    // Single non-trivial child -> return that child
    if (non_trivial.size() == 1) {
        return RewriteResponse::again(non_trivial[0]);
    }
    std::vector<Term> result_children;
    for (auto id : non_trivial) {
        result_children.push_back(id);
    }
    Term result = term_manager_->mk_or(result_children);
    // Check if we simplified anything
    if (non_trivial.size() < children.size()) {
        // Need to rebuild the term with only non-trivial children
        return RewriteResponse::again(result);
    }
    return RewriteResponse::done(result);
}

RewriteResponse BoolTheoryRewriter::rewrite_not(const Term& term, bool is_pre) {
    // std::cout<<"rewrite not: "<<term_to_string(term)<<" is_pre: "<<is_pre<<"\n";
    std::vector<Term> children = term_children(term); 
    if (children.empty()) {
        return RewriteResponse::done(term);
    }
    Term child = children[0];
    if (is_true(child)) {
        return RewriteResponse::done(term_manager_->kFalse());
    }
    if (is_false(child)) {
        return RewriteResponse::done(term_manager_->kTrue());
    }
    if (!children.empty() && term_kind(children[0]) == Kind::NOT) {
        std::vector<Term> inner_children = term_children(children[0]);
        if (!inner_children.empty()) {
            return RewriteResponse::again(inner_children[0]);
        }
    }
    if (is_pre) {
        if(term_kind(child) == Kind::EQ) {
            std::vector<Term> eq_children = term_children(child);
            // (not (= x y)) -> (= (not (x)) y)
            if (term_is_bool(eq_children[0])&& eq_children.size() == 2) {
                Term not_lhs = term_manager_->mk_not(eq_children[0]);
                Term new_eq = term_manager_->mk_eq(not_lhs, eq_children[1]);
                return RewriteResponse::again(new_eq);
            }
            // // (not (= x y)) -> (or (< x y) (> x y)))
            // if((term_is_int(eq_children[0])||term_is_int(eq_children[1])) && eq_children.size() == 2){
            //     Term lt = term_manager_->mk_lt(eq_children[0], eq_children[1]);
            //     Term gt = term_manager_->mk_gt(eq_children[0], eq_children[1]);
            //     Term new_or = term_manager_->mk_or({lt, gt});
            //     return RewriteResponse::again_full(new_or);
            // }
        }
    }
    // not < -> >=
    if(term_kind(child) == Kind::LT) {
        std::vector<Term> lt_children = term_children(child);
        if (lt_children.size() == 2) {
            Term new_comp = term_manager_->mk_geq(lt_children[0], lt_children[1]);
            return RewriteResponse::again_full(new_comp);
        }
    }
    if(term_kind(child) == Kind::LEQ) {
        std::vector<Term> leq_children = term_children(child);
        if (leq_children.size() == 2) {
            Term new_comp = term_manager_->mk_gt(leq_children[0], leq_children[1]);
            return RewriteResponse::again_full(new_comp);
        }
    }
    if(term_kind(child) == Kind::GT) {
        std::vector<Term> gt_children = term_children(child);
        if (gt_children.size() == 2) {
            Term new_comp = term_manager_->mk_leq(gt_children[0], gt_children[1]);
            return RewriteResponse::again_full(new_comp);
        }
    }
    if(term_kind(child) == Kind::GEQ) {
        std::vector<Term> geq_children = term_children(child);
        if (geq_children.size() == 2) {
            Term new_comp = term_manager_->mk_lt(geq_children[0], geq_children[1]);
            return RewriteResponse::again_full(new_comp);
        }
    }
    if(term_kind(child)==Kind::OR){
        auto or_children = term_children(child);
        std::vector<Term> new_or;
        for(auto i:or_children){
            new_or.push_back(term_manager_->mk_not(i));
        }
        Term new_or_term = term_manager_->mk_and(new_or);
        return RewriteResponse::again_full(new_or_term);
    }
    if(term_kind(child) == Kind::AND) {
        auto and_children = term_children(child);
        for (auto i : and_children) {
            // std::cout<<term_to_string(i)<<"\n";
            // std::cout<<"is_false: "<<is_false(i)<<"\n";
            // std::cout<<term_is_bool(i)<<"\n";
            // std::cout<<term_is_literal(i)<<"\n";
            if (i == term_manager_->kFalse()) {
                return RewriteResponse::done(term_manager_->kTrue());
            }
        }  
    }
    return RewriteResponse::done(term);
}

RewriteResponse BoolTheoryRewriter::rewrite_xor(const Term& term, bool is_pre) {
    std::vector<Term> children = term_children(term);
    
    if (children.size() < 2) {
        return RewriteResponse::done(term);
    }
    
    // For binary xor
    if (children.size() == 2) {
        Term lhs = children[0];
        Term rhs = children[1];
        
        // xor(true, x) -> not(x)
        if (is_true(lhs)) {
            Term result = term_manager_->mk_not(rhs);
            return RewriteResponse::again(result);
        }
        
        // xor(x, true) -> not(x)
        if (is_true(rhs)) {
            Term result = term_manager_->mk_not(lhs);
            return RewriteResponse::again(result);
        }
        
        // xor(false, x) -> x
        if (is_false(lhs)) {
            return RewriteResponse::again(rhs);
        }
        
        // xor(x, false) -> x
        if (is_false(rhs)) {
            return RewriteResponse::again(lhs);
        }
        
        // xor(x, x) -> false
        if (lhs == rhs) {
            Term false_term = term_manager_->kFalse();
            return RewriteResponse::done(false_term);
        }
        // xor(x, not(x)) -> true
        if (term_kind(rhs) == Kind::NOT && lhs == term_children(rhs)[0]) {
            Term true_term = term_manager_->kTrue();
            return RewriteResponse::done(true_term);
        }  
        // xor(x,y) -> x=not(y)
        Term not_rhs = term_manager_->mk_not(rhs);
        Term eq = term_manager_->mk_eq(lhs, not_rhs);
        return RewriteResponse::again(eq);
    }
    
    return RewriteResponse::done(term);
}

RewriteResponse BoolTheoryRewriter::rewrite_ite(const Term& term, bool is_pre) {
    std::vector<Term> children = term_children(term);
    
    if (children.size() != 3) {
        return RewriteResponse::done(term);
    }
    
    Term condition = children[0];
    Term then_branch = children[1];
    Term else_branch = children[2];
    
    // ite(true, x, y) -> x
    if (is_true(condition)) {
        return RewriteResponse::again(then_branch);
    }
    
    // ite(false, x, y) -> y
    if (is_false(condition)) {
        return RewriteResponse::again(else_branch);
    }
    
    // ite(c, x, x) -> x
    if (then_branch == else_branch) {
        return RewriteResponse::again(then_branch);
    }
    
    // ite(c, true, false) -> c
    if (is_true(then_branch) && is_false(else_branch)) {
        return RewriteResponse::again(condition);
    }
    
    // ite(c, false, true) -> not(c)
    if (is_false(then_branch) && is_true(else_branch)) {
        Term result = term_manager_->mk_not(condition);
        return RewriteResponse::again(result);
    }
    // (ite (not c) x y) -> (ite c y x)
    if (term_kind(condition) == Kind::NOT) {
        std::vector<Term> not_children = term_children(condition);
        if (!not_children.empty()) {
            Term inner_cond = not_children[0];
            Term new_ite = term_manager_->mk_ite(inner_cond, else_branch, then_branch);
            return RewriteResponse::again(new_ite);
        }
    }
    // (ite c (ite c x y) z)  -> (ite c x z)
    if (term_kind(then_branch) == Kind::ITE) {
        std::vector<Term> then_children = term_children(then_branch);
        if (!then_children.empty() && then_children[0] == condition) {
            Term new_ite = term_manager_->mk_ite(condition, then_children[1], else_branch);
            return RewriteResponse::again(new_ite);
        }
    }
    // (ite c x (ite c2 x y)) -> (ite (or c c2) x y)
    if (term_kind(else_branch) == Kind::ITE) {
        std::vector<Term> else_children = term_children(else_branch);
        if (!else_children.empty() && else_children[1] == then_branch) {
            Term new_condition = term_manager_->mk_or({condition, else_children[0]});
            Term new_ite = term_manager_->mk_ite(new_condition, then_branch, else_children[2]);
            return RewriteResponse::again(new_ite);
        }
    }
    // (ite c x (ite c y z))  -> (ite c x z)
    if (term_kind(else_branch) == Kind::ITE) {
        std::vector<Term> else_children = term_children(else_branch);
        if (!else_children.empty() && else_children[0] == condition) {
            Term new_ite = term_manager_->mk_ite(condition, then_branch, else_children[2]);
            return RewriteResponse::again(new_ite);
        }
    }
    
    // (ite c x (not x))  -> c=x
    if (term_is_bool(then_branch) && else_branch == term_manager_->mk_not(then_branch)) {
        Term eq = term_manager_->mk_eq(condition, then_branch);
        return RewriteResponse::again(eq);
    }
    // (ite c (not x) x)  -> c=x
    if (term_is_bool(else_branch) && then_branch == term_manager_->mk_not(else_branch)) {
        Term eq = term_manager_->mk_eq(condition, else_branch);
        return RewriteResponse::again(eq);
    }
    // (ite c x not(c)) -> (ite c x true)
    if (else_branch == term_manager_->mk_not(condition)) {
        Term true_term = term_manager_->kTrue();
        Term new_ite = term_manager_->mk_ite(condition, then_branch, true_term);
        return RewriteResponse::done(new_ite);
    }
    // (ite c not(c) x) -> (ite c false x)
    if (then_branch == term_manager_->mk_not(condition)) {
        Term false_term = term_manager_->kFalse();
        Term new_ite = term_manager_->mk_ite(condition, false_term, else_branch);
        return RewriteResponse::done(new_ite);
    }
    return RewriteResponse::done(term);
}

bool BoolTheoryRewriter::rewrite_ite_eq(const Term& lhs, const Term& rhs, Term& result) {
    if (term_is_ite(lhs) && rhs == term_children(lhs)[1]&&rhs == term_children(lhs)[2]) {
        result = term_manager_->kTrue();
        return true;
    }
    //(ite x y z) = y -> x
    if (term_is_ite(lhs) && rhs == term_children(lhs)[1]) {
        std::vector<Term> ite_children = term_children(lhs);
        result = ite_children[0];
        return true;
    }
    //(ite x y z) = z -> not(x)
    if (term_is_ite(lhs) && rhs == term_children(lhs)[2]) {
        std::vector<Term> ite_children = term_children(lhs);
        result = term_manager_->mk_not(ite_children[0]);
        return true;
    }
    //(ite x y z) = a -> (and x=true y=a) or (and x=false z=a)
    if (term_is_ite(lhs)) {
        std::vector<Term> ite_children = term_children(lhs);
        if (rhs != ite_children[1] && rhs != ite_children[2]) {
            result = term_manager_->mk_or({term_manager_->mk_and({ite_children[0], term_manager_->mk_eq(ite_children[1], rhs)}), term_manager_->mk_and({term_manager_->mk_not(ite_children[0]), term_manager_->mk_eq(ite_children[2], rhs)})});
            return true;
        }
    }
    return false;
}

RewriteResponse BoolTheoryRewriter::rewrite_eq(const Term& term, bool is_pre) {
    std::vector<Term> children = term_children(term);
    // return RewriteResponse::done(term);
    
    if (children.size() != 2) {
        return RewriteResponse::done(term);
    }
    
    Term lhs = children[0];
    Term rhs = children[1];
    // std::cout<<term_to_string(lhs)<<" "<<term_to_string(rhs)<<"\n";
    // exit(0);

    // x = x -> true
    if (lhs == rhs) {
        Term true_term = term_manager_->kTrue();
        return RewriteResponse::done(true_term);
    }
    // not(x) = not(y) -> x=y
    if (term_is_not(lhs) && term_is_not(rhs)) {
        std::vector<Term> not_lhs_children = term_children(lhs);
        std::vector<Term> not_rhs_children = term_children(rhs);
        if (!not_lhs_children.empty() && !not_rhs_children.empty()) {
            Term new_eq = term_manager_->mk_eq(not_lhs_children[0], not_rhs_children[0]);
            return RewriteResponse::again(new_eq);
        }
    }
    //not(x) = x -> false
    if (term_is_not(lhs) && rhs == term_children(lhs)[0]) {
        return RewriteResponse::done(term_manager_->kFalse());
    }
    //x = not(x) -> false
    if (term_is_not(rhs) && lhs == term_children(rhs)[0]) {
        return RewriteResponse::done(term_manager_->kFalse());
    }
    
    // true = x -> x
    if (is_true(lhs)) {
        return RewriteResponse::again(rhs);
    }
    
    // x = true -> x
    if (is_true(rhs)) {
        return RewriteResponse::again(lhs);
    }
    
    // false = x -> not(x)
    if (is_false(lhs)) {
        Term result = term_manager_->mk_not(rhs);
        return RewriteResponse::again(result);
    }
    
    // x = false -> not(x)
    if (is_false(rhs)) {
        Term result = term_manager_->mk_not(lhs);
        return RewriteResponse::again(result);
    }
    // (= (= x y) (= not(x) y)) -> false
    if (term_is_equal(lhs) && term_is_equal(rhs)) {
        std::vector<Term> lhs_children = term_children(lhs);
        std::vector<Term> rhs_children = term_children(rhs);
        if (lhs_children.size() == 2 && rhs_children.size() == 2) {
            Term lhs_lhs = lhs_children[0];
            Term lhs_rhs = lhs_children[1];
            Term rhs_lhs = rhs_children[0];
            Term rhs_rhs = rhs_children[1];
            if (term_is_not(lhs_lhs) && term_children(lhs_lhs)[0] == rhs_lhs && lhs_rhs == rhs_rhs) {
                return RewriteResponse::done(term_manager_->kFalse());
            }
            if (term_is_not(rhs_lhs) && term_children(rhs_lhs)[0] == lhs_lhs && lhs_rhs == rhs_rhs) {
                return RewriteResponse::done(term_manager_->kFalse());
            }
        }
    }
    
    Term ite_eq_result;
    if (rewrite_ite_eq(lhs, rhs, ite_eq_result) || rewrite_ite_eq(rhs, lhs, ite_eq_result)) {
        return RewriteResponse::again_full(ite_eq_result);
    }

    return RewriteResponse::done(term);
}

bool BoolTheoryRewriter::is_true(const Term& term) {
    return term==static_cast<const TermManager*>(term.context())->kTrue();
}

bool BoolTheoryRewriter::is_false(const Term& term) {
    return term==static_cast<const TermManager*>(term.context())->kFalse();
}

} // namespace mocha::theories::bool_theory
