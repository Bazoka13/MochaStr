#include "mocha/theories/arith/arith_rewriter.h"

#include <memory>
#include <string_view>
#include <assert.h>
#include <algorithm>
#include <numeric>
#include <iostream>

#include "mocha/api/term.h"
#include "core/term/term_impl.h"
#include "mocha/preprocessing/rewriter/rewrite_rule.h"
#include "mocha/preprocessing/rewriter/rewrite_stack.h"
#include "core/types/type_system.h"
#include "utils/trace/trace.h"

using TermManager = mocha::core::term::TermManager;
using TermBuilder = mocha::preprocessing::rewriter::TermBuilder;
using Sum = std::unordered_map<mocha::TermId, int>;

namespace mocha::theories::arith {

namespace {
bool eval_int_relation(Kind k, std::int64_t l, std::int64_t r) {
    switch (k) {
        case Kind::LT:
            return l < r;
        case Kind::GT:
            return l > r;
        case Kind::LEQ:
            return l <= r;
        case Kind::GEQ:
            return l >= r;
        default:
            return false;
    }
}
} // namespace

ArithTheoryRewriter::ArithTheoryRewriter(TermManager* tm)
    : ::mocha::theories::rewriting::TheoryRewriter(tm) {}

std::unique_ptr<rewriting::TheoryRewriter> make_arith_rewriter(TermManager* tm) {
    return std::make_unique<ArithTheoryRewriter>(tm);
}

bool is_atom(Term term) {
    Kind k = term_kind(term);
    return k == Kind::EQ || k == Kind::DISTINCT || k == Kind::LT || k == Kind::LEQ || k == Kind::GT || k == Kind::GEQ;
}

RewriteResponse ArithTheoryRewriter::pre_rewrite_atom(const Term& term) {
    Kind k = term_kind(term);
    auto children = term_children(term);

    if (children.size() == 2 && children[0] == children[1]) {
        const bool is_true = (k == Kind::EQ || k == Kind::LEQ || k == Kind::GEQ);
        const bool is_false =
            (k == Kind::DISTINCT || k == Kind::LT || k == Kind::GT);
        if (is_true) {
            return RewriteResponse::done(term_manager_->kTrue());
        }
        if (is_false) {
            return RewriteResponse::done(term_manager_->kFalse());
        }
    }

    if (children.size() == 2 && is_int_literal(children[0]) && is_int_literal(children[1])) {
        const auto l = term_int_value(children[0]);
        const auto r = term_int_value(children[1]);
        switch (k) {
            case Kind::LT:
            case Kind::GT:
            case Kind::LEQ:
            case Kind::GEQ:
                return RewriteResponse::done(
                    eval_int_relation(k, l, r) ? term_manager_->kTrue()
                                              : term_manager_->kFalse());
            default:
                break;
        }
    }
    return RewriteResponse::done(term);
}

RewriteResponse ArithTheoryRewriter::post_rewrite_atom(const Term& term) {
    Kind k = term_kind(term);
    auto children = term_children(term);

    if (children.size() == 2 && children[0] == children[1]) {
        const bool is_true = (k == Kind::EQ || k == Kind::LEQ || k == Kind::GEQ);
        const bool is_false =
            (k == Kind::DISTINCT || k == Kind::LT || k == Kind::GT);
        if (is_true) {
            return RewriteResponse::done(term_manager_->kTrue());
        }
        if (is_false) {
            return RewriteResponse::done(term_manager_->kFalse());
        }
    }
    if (children.size() == 2 && is_int_literal(children[0]) && is_int_literal(children[1])) {
        const auto l = term_int_value(children[0]);
        const auto r = term_int_value(children[1]);
        switch (k) {
            case Kind::LT:
            case Kind::GT:
            case Kind::LEQ:
            case Kind::GEQ:
                return RewriteResponse::done(
                    eval_int_relation(k, l, r) ? term_manager_->kTrue()
                                              : term_manager_->kFalse());
            default:
                break;
        }
    }
    switch (k){
        case Kind::LT:
        case Kind::LEQ:
        case Kind::GT:
        case Kind::GEQ:
            return rewrite_comparison(term);
        case Kind::EQ:
            return rewrite_eq(term);
        default:
                break;
    }
    return RewriteResponse::done(term);
}


RewriteResponse ArithTheoryRewriter::pre_rewrite(const Term& term) {
    if(is_atom(term)) {
        return pre_rewrite_atom(term);
    }
    Kind k = term_kind(term);
    if(k == Kind::Literal||k == Kind::Symbol) {
        return RewriteResponse::done(term);
    }else{
       switch (k){
            case Kind::SUB:
                return rewrite_sub(term);
            case Kind::NEG:
                return rewrite_neg(term,true);
            case Kind::ADD:
                return pre_rewrite_add(term);
            case Kind::MUL:
                return pre_rewrite_mul(term);
            default:
                break;
       }
    }
    return RewriteResponse::done(term);
}

RewriteResponse ArithTheoryRewriter::post_rewrite(const Term& term) {
    if(is_atom(term)) {
        return post_rewrite_atom(term);
    }
    Kind k = term_kind(term);
    
    switch (k) {
        case Kind::ADD:
            return post_rewrite_add(term);
        case Kind::MUL:
            return post_rewrite_mul(term);
        case Kind::SUB:
            return rewrite_sub(term);
        case Kind::NEG:
            return rewrite_neg(term,false);
        case Kind::ITE:
            return rewrite_ite(term);
        default:
            break;
    }
    
    return RewriteResponse::done(term);
}

RewriteResponse ArithTheoryRewriter::rewrite_ite(const Term& term) {
    return RewriteResponse::done(term);
}

RewriteResponse ArithTheoryRewriter::rewrite_neg(const Term& term,bool is_pre) {
    auto children = term_children(term);
    assert(children.size() == 1);
    Term child = children[0];
    if(term_is_literal(child)){
        std::int64_t value = term_int_value(child);
        Term neg_term = term_manager_->make_literal(std::to_string(-value), core::types::kIntSortId, false);
        return RewriteResponse::done(neg_term);
    }
    Term result = term_manager_->mk_mul(term_manager_->make_literal("-1", core::types::kIntSortId, false), child);
    return is_pre? RewriteResponse::done(result):RewriteResponse::again(result);
}

void flatten_terms(const Term &term, std::vector<std::pair<TermId,int> >& flat_terms, Kind kind) {
    std::vector<Term> stack;
    stack.push_back(term);
    std::unordered_map<TermId,int> term_count;
    TermManager* term_manager_ = static_cast<TermManager*>(const_cast<void*>(term.context()));
    while (!stack.empty()) {
        Term current = stack.back();
        stack.pop_back();
        const Kind current_kind = term_kind(current);
        if(current_kind== Kind::MUL && kind == Kind::ADD){
            if(term_children(current).size()==2){
                Term left = term_children(current)[0];
                Term right = term_children(current)[1];
                if(term_is_int_literal(right))std::swap(left,right);
                if(term_is_int_literal(left)){
                    term_count[right.id()]+=term_int_value(left);
                    continue;
                }
            }
        }
        if (current_kind != kind) {
            term_count[current.id()]++;
            continue;
        }
        auto node = term_manager_->node(current);
        const auto& child_ids = node.children;
        for (auto it = child_ids.rbegin(); it != child_ids.rend(); ++it) {
            stack.emplace_back(make_term(*it, term_manager_));
        }
    }
    for(const auto& [term_id, count] : term_count) {
        flat_terms.emplace_back(term_id, count);
    }
}

RewriteResponse ArithTheoryRewriter::pre_rewrite_add(const Term& term) {
    std::vector<std::pair<TermId,int>> children;
    
    flatten_terms(term, children, Kind::ADD);
    
    TermManager* term_manager_ = static_cast<TermManager*>(const_cast<void*>(term.context()));
    TermBuilder builder(term_manager_);
    builder.set_kind(Kind::ADD);
    builder.set_symbol("+");
    builder.set_sort(term_manager_->node(term).sort);

    if (children.empty()) {
        return RewriteResponse::done(term);
    }

    std::vector<TermId> non_zero;
    std::int64_t constant_sum = 0;
    bool has_int_constants = false;
    int coeff =0;
    for (const auto& child : children) {
        if (term_is_int_literal(make_term(child.first, term_manager_))) {
            constant_sum += term_int_value(make_term(child.first, term_manager_))*child.second;
            has_int_constants = true;
        } else if (!is_zero(make_term(child.first, term_manager_))) {
            if(child.second == 0) continue;
            non_zero.push_back(child.first);
            Term count_term = term_manager_->make_literal(std::to_string(child.second), core::types::kIntSortId, false);
            coeff = child.second;
            if(child.second == 1){
                builder.add_child(child.first);
                continue;
            }
            Term child_term = make_term(child.first, term_manager_);
            builder.add_child(term_manager_->mk_mul(count_term, child_term).id());
        }
    }
    if(constant_sum)
        builder.add_child(term_manager_->make_literal(std::to_string(constant_sum), core::types::kIntSortId, false).id());

    if (non_zero.empty() && !has_int_constants) {
        Term zero = term_manager_->make_literal("0", core::types::kIntSortId, false);
        return RewriteResponse::done(zero);
    }
    
    if (non_zero.empty() && has_int_constants) {
        Term result = term_manager_->make_literal(std::to_string(constant_sum), core::types::kIntSortId, false);
        return RewriteResponse::done(result);
    }
    
    if (non_zero.size() == 1 && constant_sum == 0) {
        Term count_term = term_manager_->make_literal(std::to_string(coeff), core::types::kIntSortId, false);
        Term child_term = make_term(non_zero[0], term_manager_);
        return RewriteResponse::done(term_manager_->mk_mul(count_term, child_term));
    }
    Term result = builder.build();
    // utils::Trace("arith_rewriter")<< "Rewritten ADD"<<term_to_string(term)<<"\n to " << term_to_string(result) << std::endl;
    return RewriteResponse::done(result);
}

RewriteResponse ArithTheoryRewriter::pre_rewrite_mul(const Term& term) {
    std::vector<Term> children = term_children(term);
    
    if (children.empty()) {
        return RewriteResponse::done(term);
    }
    
    std::vector<TermId> factors;
    std::int64_t constant_product = 1;
    bool has_int_constants = false;
    
    for (const auto& child : children) {
        if (is_zero(child)) {
            return RewriteResponse::done(child);
        }
        if (is_int_literal(child)) {
            constant_product *= term_int_value(child);
            has_int_constants = true;
        } else{
            factors.push_back(child.id());
        }
    }

    // If only constants, return the product
    if (factors.empty() && has_int_constants) {
        Term result = term_manager_->make_literal(std::to_string(constant_product), core::types::kIntSortId, false);
        return RewriteResponse::done(result);
    }
    
    if (factors.size() == 1 && constant_product == 1) {
        return RewriteResponse::done(make_term(factors[0], term.context()));
    }
    
    if (has_int_constants && constant_product != 1) {
        Term const_term = term_manager_->make_literal(std::to_string(constant_product), core::types::kIntSortId, false);
        factors.insert(factors.begin(), const_term.id());
    }
    if (factors.size() < children.size() || has_int_constants) {
        if (factors.size() == 1) {
            return RewriteResponse::done(make_term(factors[0], term.context()));
        }
        std::vector<Term> factor_terms;
        for (const auto& fid : factors) {
            factor_terms.push_back(make_term(fid, term.context()));
        }
        Term result = term_manager_->mk_mul(factor_terms);
        return RewriteResponse::done(result);
    }
    return RewriteResponse::done(term);
}

RewriteResponse ArithTheoryRewriter::post_rewrite_add(const Term& term) {
    // here we just use the same as pre_rewrite_add
    // todo: need modified in the future
    return pre_rewrite_add(term);
    // return RewriteResponse::done(term);
}

Term multi_add_terms(TermManager* tm, const Term& term1, const Term& term2) {
    // distribute multiplication between two addition terms
    auto children1 = term_children(term1);
    auto children2 = term_children(term2);
    std::vector<Term> new_add_children;
    for (const auto& child1 : children1) {
        for (const auto& child2 : children2) {
            if(term_is_int_literal(child1)&&term_is_int_literal(child2)){
                std::int64_t value = term_int_value(child1)*term_int_value(child2);
                Term new_add = tm->make_literal(std::to_string(value), core::types::kIntSortId, false);
                new_add_children.push_back(new_add);
                continue;
            }
            Term new_mul = tm->mk_mul(child1, child2);
            new_add_children.push_back(new_mul);
        }
    }
    Term result = tm->mk_add(new_add_children);
    return result;
}

Term distribute_mul_over_add(TermManager* term_manager_, const std::vector<Term>& mul_terms, const std::vector<Term>& add_terms) {
    if(add_terms.empty()) {
        return term_manager_->mk_mul(mul_terms);
    }
    Term add_term = add_terms[0];
    for(Term t : add_terms){
        if(t.id() == add_term.id()) continue;
        add_term = multi_add_terms(term_manager_, add_term, t);
    }
    auto children = term_children(add_term);
    std::vector<Term> new_mul_terms;
    for (const auto& child : children) {
        std::vector<Term> current_mul_terms = mul_terms;
        current_mul_terms.push_back(child);
        // mul_terms have been flattened
        if(term_is_int_literal(child)&&mul_terms.size()==1&&term_is_int_literal(mul_terms[0])){
            std::int64_t value = term_int_value(child)*term_int_value(mul_terms[0]);
            Term new_mul = term_manager_->make_literal(std::to_string(value), core::types::kIntSortId, false);
            new_mul_terms.push_back(new_mul);
            continue;
        }
        Term new_mul = term_manager_->mk_mul(current_mul_terms);
       
        new_mul_terms.push_back(new_mul);
    }
    Term result = term_manager_->mk_add(new_mul_terms);
    return result;
}

RewriteResponse ArithTheoryRewriter::post_rewrite_mul(const Term& term) {
    // exist Kind::add child in term_children
    std::vector<std::pair<TermId,int>> count;
    flatten_terms(term, count, Kind::MUL);
    TermBuilder term_builder(term_manager_);
    term_builder.set_kind(Kind::MUL);
    term_builder.set_symbol("*");
    term_builder.set_sort(term_manager_->node(term).sort);
    for (const auto& child : count) {
        for(size_t i = 0; i < child.second; ++i){
            term_builder.add_child(child.first);
            continue;
        }
    }
    Term new_term = term_builder.build();
    std::vector<Term> children = term_children(new_term);
    if(std::any_of(children.begin(), children.end(), [](const Term& t){ return term_kind(t) == Kind::ADD; })){
        std::vector<Term> mul_terms;
        std::vector<Term> add_terms;
        for (const auto& child : children) {
            if(term_kind(child) == Kind::ADD){
                add_terms.push_back(child);
            }else{
                mul_terms.push_back(child);
            }
        }
        Term result = distribute_mul_over_add(term_manager_, mul_terms, add_terms);
        // todo: here may need modify in the future
        return RewriteResponse::again(result);
    }
    return pre_rewrite_mul(new_term);
}

RewriteResponse ArithTheoryRewriter::rewrite_sub(const Term& term) {
    std::vector<Term> children = term_children(term);
    
    assert(children.size() == 2);
    
    Term lhs = children[0];
    Term rhs = children[1];
    // x - 0 = x
    if (is_zero(rhs)) {
        return RewriteResponse::done(lhs);
    }
    
    // x - x = 0
    if (lhs == rhs) {
        Term zero = term_manager_->make_literal("0", core::types::kIntSortId, false);
        return RewriteResponse::done(zero);
    }
    
    // Constant folding: c1 - c2 = (c1-c2)
    if (is_int_literal(lhs) && is_int_literal(rhs)) {
        std::int64_t result = term_int_value(lhs) - term_int_value(rhs);
        Term result_term = term_manager_->make_literal(std::to_string(result), core::types::kIntSortId, false);
        return RewriteResponse::done(result_term);
    }
    // x-y = x+( * y (-1))
    Term new_rhs = term_manager_->mk_mul(rhs, term_manager_->make_literal("-1", core::types::kIntSortId, false));
    Term result = term_manager_->mk_add(lhs, new_rhs);
    return RewriteResponse::again_full(result);
}

// merge variables in addition comparison
// rhs is always constant finnally
bool comparison_merge_add(const Term &lhs, const Term &rhs, Kind k, Term &result,TermManager* term_manager_) {
    if(term_kind(lhs)!=Kind::ADD && term_kind(rhs)!=Kind::ADD){
        return false;
    }
    Sum sum; sum.clear();
    auto lhs_terms = std::vector<Term>();
    auto rhs_terms = std::vector<Term>();
    if(term_kind(lhs)==Kind::ADD)
        lhs_terms = term_children(lhs);
    else 
        lhs_terms.push_back(lhs);
    if(term_kind(rhs)==Kind::ADD)
        rhs_terms = term_children(rhs);
    else 
        rhs_terms.push_back(rhs);
    int constant =0;
    std::unordered_set<TermId> vars;
    for(const auto& child : lhs_terms){
        if(term_is_int_literal(child)){
            constant+=term_int_value(child);
            continue;
        }
        if(sum.find(child.id())==sum.end())
            sum[child.id()]=0;
        sum[child.id()]+=1;
        vars.insert(child.id());
    }
    for(const auto& child : rhs_terms){
        if(term_is_int_literal(child)){
            constant-=term_int_value(child);
            continue;
        }
        if(sum.find(child.id())==sum.end())
            sum[child.id()]=0;
        sum[child.id()]-=1;
        vars.insert(child.id());
    }
    bool has_var = false;
    for(const auto& term_id:vars){
        if(sum[term_id]!=0){
            has_var = true;
            break;
        }
    }
    if(!has_var){
        if(k==Kind::EQ)
            result = constant == 0 ? term_manager_->kTrue() : term_manager_->kFalse();
        else{
            result = term_manager_->kFalse();
            if(constant == 0&&(k==Kind::LEQ||k==Kind::GEQ))result = term_manager_->kTrue();
            if(constant > 0&&(k==Kind::GT||k==Kind::GEQ))result = term_manager_->kTrue();
            if(constant < 0&&(k==Kind::LT||k==Kind::LEQ))result = term_manager_->kTrue();  
        }
        return true;
    }else{
        bool all_negative_coeff = true;
        std::vector<Term> new_lhs_terms;
        Term new_rhs_term = term_manager_->make_literal(std::to_string(-constant), core::types::kIntSortId, false);
        for(const auto& term_id:vars){
            int coeff = sum[term_id];
            if(coeff == 0) continue;
            if(coeff > 0) all_negative_coeff = false;
            Term var_term = make_term(term_id, term_manager_);
            if(coeff != 1){
                Term coeff_term = term_manager_->make_literal(std::to_string(coeff), core::types::kIntSortId, false);
                Term mul_term = term_manager_->mk_mul(coeff_term, var_term);
                new_lhs_terms.push_back(mul_term);
            }else{
                new_lhs_terms.push_back(var_term);
            }
        }
        if(all_negative_coeff){
            // move all to rhs
            new_lhs_terms.clear();
            new_rhs_term = term_manager_->make_literal(std::to_string(constant), core::types::kIntSortId, false);
            for(const auto& term_id:vars){
                int coeff = sum[term_id];
                if(coeff == 0) continue;
                Term var_term = make_term(term_id, term_manager_);
                if(coeff != -1){
                    Term coeff_term = term_manager_->make_literal(std::to_string(-coeff), core::types::kIntSortId, false);
                    Term mul_term = term_manager_->mk_mul(coeff_term, var_term);
                    new_lhs_terms.push_back(mul_term);
                }else{
                    new_lhs_terms.push_back(var_term);
                }
            }
        }
        if(new_lhs_terms.empty()){
            if(k==Kind::LT ||k==Kind::GT)
                result = constant == 0 ? term_manager_->kFalse() : term_manager_->kTrue();
            else
                result = constant == 0 ? term_manager_->kTrue() : term_manager_->kFalse();
            return true;
        }
        Term new_lhs_term = term_manager_->mk_add(new_lhs_terms);
        if(new_lhs_terms.size()==1){
            new_lhs_term = new_lhs_terms[0];
        }
        if(k == Kind::LT){
            result = term_manager_->mk_lt(new_lhs_term, new_rhs_term);
            if(all_negative_coeff){
                //todo: need check
                result = term_manager_->mk_gt(new_lhs_term,new_rhs_term );
            }
        }else if(k == Kind::LEQ){
            result = term_manager_->mk_leq(new_lhs_term, new_rhs_term);
            if(all_negative_coeff){
                result = term_manager_->mk_geq(new_lhs_term,new_rhs_term );
            }
        }else if(k == Kind::GT){
            result = term_manager_->mk_gt(new_lhs_term, new_rhs_term);
            if(all_negative_coeff){
                result = term_manager_->mk_lt(new_lhs_term,new_rhs_term );
            }
        }else if(k == Kind::GEQ){
            result = term_manager_->mk_geq(new_lhs_term, new_rhs_term);
            if(all_negative_coeff){
                result = term_manager_->mk_leq(new_lhs_term,new_rhs_term);
            }
        }else{
            result = term_manager_->mk_eq(new_lhs_term, new_rhs_term);
        }
        return true;
    }
    return false;
}

bool comparison_merge_mul(const Term &lhs, const Term &rhs, Kind k, Term &result,TermManager* term_manager_) {
    // we just consider constant simplification here
    if(term_kind(lhs)!=Kind::MUL && term_kind(rhs)!=Kind::MUL){
        return false;
    }
    Sum product;
    auto lhs_terms = std::vector<Term>();
    auto rhs_terms = std::vector<Term>();
    auto new_lhs_terms = std::vector<Term>();
    auto new_rhs_terms = std::vector<Term>();
    if(term_kind(lhs)==Kind::MUL)
        lhs_terms = term_children(lhs);
    else 
        lhs_terms.push_back(lhs);
    if(term_kind(rhs)==Kind::MUL)
        rhs_terms = term_children(rhs);
    else
        rhs_terms.push_back(rhs);
    int constant_l =1, constant_r =1;
    std::unordered_set<TermId> vars;
    for(const auto& child : lhs_terms){
        if(term_is_int_literal(child)){
            constant_l*=term_int_value(child);
            continue;
        }else new_lhs_terms.push_back(child);
    }
    for(const auto& child : rhs_terms){
        if(term_is_int_literal(child)){
            constant_r*=term_int_value(child);
            continue;
        }else new_rhs_terms.push_back(child);
    }
    if(constant_l==0 && constant_r==0){
        bool eval = eval_int_relation(k, 0, 0);
        result = eval ? term_manager_->kTrue() : term_manager_->kFalse();
        return true;
    }
    
    if(constant_l && constant_r){
        auto g = std::gcd(constant_l, constant_r);
        constant_l /= g;
        constant_r /= g;
    }
    if(new_lhs_terms.empty() && new_rhs_terms.empty()){
        //only constant
        bool eval = eval_int_relation(k, constant_l, constant_r);
        result = eval ? term_manager_->kTrue() : term_manager_->kFalse();
        return true;
    }else{
        if(constant_r==1){
            if(new_rhs_terms.empty()){
                Term const_term = term_manager_->make_literal(std::to_string(constant_r), core::types::kIntSortId, false);
                new_rhs_terms.push_back(const_term);
            }
        }else{
            Term const_term = term_manager_->make_literal(std::to_string(constant_r), core::types::kIntSortId, false);
            new_rhs_terms.push_back(const_term);
             if(constant_r==0){
                new_rhs_terms.clear();
                new_rhs_terms.push_back(term_manager_->make_literal("0", core::types::kIntSortId, false));
            }
        }
        if(constant_l==1){
            if(new_lhs_terms.empty()){
                Term const_term = term_manager_->make_literal(std::to_string(constant_l), core::types::kIntSortId, false);
                new_lhs_terms.push_back(const_term);
            }
        }else{
            Term const_term = term_manager_->make_literal(std::to_string(constant_l), core::types::kIntSortId, false);
            new_lhs_terms.push_back(const_term);
            if(constant_l==0){
                new_lhs_terms.clear();
                new_lhs_terms.push_back(term_manager_->make_literal("0", core::types::kIntSortId, false));
            }
        }
        
        Term new_lhs_term = new_lhs_terms.size()==1? new_lhs_terms[0]:term_manager_->mk_mul(new_lhs_terms);
        Term new_rhs_term = new_rhs_terms.size()==1? new_rhs_terms[0]:term_manager_->mk_mul(new_rhs_terms);

        if(k == Kind::LT){
            result = term_manager_->mk_lt(new_lhs_term, new_rhs_term);
        }else if(k == Kind::LEQ){   
            result = term_manager_->mk_leq(new_lhs_term, new_rhs_term);
        }else if(k == Kind::GT){
            result = term_manager_->mk_gt(new_lhs_term, new_rhs_term);
        }else if(k == Kind::GEQ){
            result = term_manager_->mk_geq(new_lhs_term, new_rhs_term);
        }else{
            result = term_manager_->mk_eq(new_lhs_term, new_rhs_term);
        }
        return true;
    }
    return false;
}


bool approximate_bound_evaluation(Kind k, const Term &lhs, const Term &rhs,Term &result,TermManager* term_manager_) {
    if(term_kind(rhs)!=Kind::Literal)return false;
    std::vector<Term> lhs_terms;
    if(k!=Kind::GEQ)return false;
    if(term_kind(lhs)==Kind::ADD)
        lhs_terms = term_children(lhs);
    else
        lhs_terms.push_back(lhs);
    int constant_l =0,constant_r= term_int_value(rhs);
    bool has_bound = true;
    auto update_bound = [&](Term term_)-> int{
        //todo: add more term kinds
        if(term_kind(term_)==Kind::STR_LENGTH)
            return 0;
        if(term_kind(term_)==Kind::STR_INDEXOF)
            return -1;
        has_bound = false;
        return 0;
    };
    for(const auto& child : lhs_terms){
        if(term_is_int_literal(child)){
            constant_l+=term_int_value(child);
        }else{
            constant_l += update_bound(child);
            if(!has_bound) return false;
        }
    }
    if(!has_bound) return false;
    return constant_l >= constant_r;
}

RewriteResponse ArithTheoryRewriter::rewrite_comparison(const Term& term) {
    
    std::vector<Term> children = term_children(term);
    
    if (children.size() != 2) {
        return RewriteResponse::done(term);
    }
    
    Term lhs = children[0];
    Term rhs = children[1];
    Kind k = term_kind(term);

    Term ite_comparison_result;
    if(rewrite_ite_comparison(lhs, rhs, ite_comparison_result, k)){
        return RewriteResponse::again(ite_comparison_result);
    }

    // if()
    
    // Constant comparison
    if (is_int_literal(lhs) && is_int_literal(rhs)) {
        std::int64_t l = term_int_value(lhs);
        std::int64_t r = term_int_value(rhs);
        bool result = false;
        
        switch (k) {
            case Kind::LT:  result = l < r; break;
            case Kind::LEQ: result = l <= r; break;
            case Kind::GT:  result = l > r; break;
            case Kind::GEQ: result = l >= r; break;
            default: break;
        }
        
        Term result_term = term_manager_->make_literal(
            result ? "true" : "false", 
            core::types::kBoolSortId, 
            result);
        return RewriteResponse::done(result_term);
    }
    
    if(is_int_literal(lhs)){
        // constant on lhs, swap
        Term new_lhs = rhs;
        Term new_rhs = lhs;
        Kind new_k;
        if(k==Kind::LT) new_k = Kind::GT;
        else if(k==Kind::LEQ) new_k = Kind::GEQ;
        else if(k==Kind::GT) new_k = Kind::LT;
        else if(k==Kind::GEQ) new_k = Kind::LEQ;
        else new_k = k;
        Term new_term;
        if(new_k == Kind::LT){
            new_term = term_manager_->mk_lt(new_lhs, new_rhs);
        }else if(new_k == Kind::LEQ){
            new_term = term_manager_->mk_leq(new_lhs, new_rhs);
        }else if(new_k == Kind::GT){
            new_term = term_manager_->mk_gt(new_lhs, new_rhs);
        }else if(new_k == Kind::GEQ){
            new_term = term_manager_->mk_geq(new_lhs, new_rhs);
        }else{
            new_term = term_manager_->mk_eq(new_lhs, new_rhs);
        }
        return RewriteResponse::again(new_term);
    }
    if(k==Kind::LEQ)
    // x < x, x > x -> false
    // x <= x, x >= x -> true
    if (lhs == rhs) {
        bool result = (k == Kind::LEQ || k == Kind::GEQ);
        Term result_term = term_manager_->make_literal(
            result ? "true" : "false", 
            core::types::kBoolSortId, 
            result);
        return RewriteResponse::done(result_term);
    }
    
    Term comparison_merge_result;
    // and first because we can only have a* b*c |k| d+e
    // we do not have a*(b+c) |k| b+c here
    if (comparison_merge_add(lhs, rhs, k, comparison_merge_result,term_manager_)) {
        if(k==Kind::GEQ){
            Term approx_result;
            if(approximate_bound_evaluation(k, lhs, rhs, approx_result,term_manager_)){
                return RewriteResponse::done(term_manager_->kTrue());
            }
        }
        return RewriteResponse::done(comparison_merge_result);
    }
    if (comparison_merge_mul(lhs, rhs, k, comparison_merge_result,term_manager_)) {
        return RewriteResponse::done(comparison_merge_result);
    }

    Term less = lhs,more = rhs;
    if(k==Kind::GT || k==Kind::GEQ){
        less = rhs;
        more = lhs;
    }
    // indexof<0 -> indexof = -1
    if(term_kind(less)==Kind::STR_INDEXOF && term_is_int_literal(rhs)&&term_int_value(rhs)==0){
        Term new_term = term_manager_->mk_eq(less, term_manager_->make_literal("-1", core::types::kIntSortId, false));
        return RewriteResponse::again_full(new_term);
    }



    return RewriteResponse::done(term);
}

bool ArithTheoryRewriter::rewrite_ite_comparison(const Term& lhs, const Term& rhs,Term& result,Kind k) {
    if (term_is_ite(lhs)) {
        std::vector<Term> ite_children = term_children(lhs);
        if (rhs != ite_children[1] && rhs != ite_children[2]) {
            switch (k){
            case Kind::LT:
                result = term_manager_->mk_or({term_manager_->mk_and({ite_children[0], term_manager_->mk_lt(ite_children[1], rhs)}), term_manager_->mk_and({term_manager_->mk_not(ite_children[0]), term_manager_->mk_lt(ite_children[2], rhs)})});
                break;
            case Kind::LEQ:
                result = term_manager_->mk_or({term_manager_->mk_and({ite_children[0], term_manager_->mk_leq(ite_children[1], rhs)}), term_manager_->mk_and({term_manager_->mk_not(ite_children[0]), term_manager_->mk_leq(ite_children[2], rhs)})});
                break;
            case Kind::GT:
                result = term_manager_->mk_or({term_manager_->mk_and({ite_children[0], term_manager_->mk_gt(ite_children[1], rhs)}), term_manager_->mk_and({term_manager_->mk_not(ite_children[0]), term_manager_->mk_gt(ite_children[2], rhs)})});
                break;
            case Kind::GEQ:
                result = term_manager_->mk_or({term_manager_->mk_and({ite_children[0], term_manager_->mk_geq(ite_children[1], rhs)}), term_manager_->mk_and({term_manager_->mk_not(ite_children[0]), term_manager_->mk_geq(ite_children[2], rhs)})});
                break;
            default:
                return false;
                break;
            }
            return true;
        }
    }
    return false;
}

bool ArithTheoryRewriter::rewrite_ite_eq(const Term& lhs, const Term& rhs,Term& result) {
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
    if (term_is_ite(lhs)) {
        std::vector<Term> ite_children = term_children(lhs);
        if (rhs != ite_children[1] && rhs != ite_children[2]) {
            result = term_manager_->mk_or({term_manager_->mk_and({ite_children[0], term_manager_->mk_eq(ite_children[1], rhs)}), term_manager_->mk_and({term_manager_->mk_not(ite_children[0]), term_manager_->mk_eq(ite_children[2], rhs)})});
            return true;
        }
    }
    return false;
}

bool to_eq_rewrite(const Term& lhs, const Term& rhs, TermManager* term_manager_, Term& result){
    if(term_is_int_literal(lhs)){
        auto x = term_int_value(lhs);
        if(term_kind(rhs)==Kind::STR_TO_INT){
            if(x==-1){
                Term range_zero_nine = term_manager_->mk_re_range(term_manager_->make_literal("0",core::types::kStringSortId,false, utils::mstring::decode("0")), term_manager_->make_literal("9",core::types::kStringSortId,false, utils::mstring::decode("9")));
                Term num_re = term_manager_->mk_re_concat({range_zero_nine,term_manager_->mk_re_star(range_zero_nine)});
                Term re_term = term_manager_->mk_not(term_manager_->mk_str_in_re(term_children(rhs)[0], num_re));
                result = re_term;
                return true;
            }
            Term str_lhs = term_manager_->make_literal(std::to_string(term_int_value(lhs)),core::types::kStringSortId,false, utils::mstring::decode(std::to_string(term_int_value(lhs))));
            // Term eq_term = term_manager_->mk_eq(str_lhs, term_children(rhs)[0]);
            // term_children(rhs)[0] in_re 00000...str_lhs 
            Term zero_re_term = term_manager_->mk_re_concat({term_manager_->mk_re_star(term_manager_->mk_str_to_re(term_manager_->make_literal("0",core::types::kStringSortId,false, utils::mstring::decode("0")))), term_manager_->mk_str_to_re(str_lhs)});
            Term re_term = term_manager_->mk_str_in_re(term_children(rhs)[0], zero_re_term);
            result = re_term;
            return true;
        }
        if(term_kind(rhs)==Kind::STR_TO_CODE){
            if(x==-1){
                Term num_re = term_manager_->mk_re_allchar();
                Term re_term = term_manager_->mk_not(term_manager_->mk_str_in_re(term_children(rhs)[0], num_re));
                result = re_term;
                return true;
            }
            uint32_t code = static_cast<uint32_t>(term_int_value(lhs));
            auto s = utils::mstring({code});
            Term str_lhs = term_manager_->make_literal(s.encode(),core::types::kStringSortId,false, s);
            Term eq_term = term_manager_->mk_eq(str_lhs, term_children(rhs)[0]);
            result = eq_term;
            return true;
        }
    }
    return false;
}

RewriteResponse ArithTheoryRewriter::rewrite_eq(const Term& term) {
    std::vector<Term> children = term_children(term);
    
    if (children.size() != 2) {
        return RewriteResponse::done(term);
    }
    
    Term lhs = children[0];
    Term rhs = children[1];
    Term to_eq_result;
    if(to_eq_rewrite(lhs,rhs,term_manager_,to_eq_result)||to_eq_rewrite(rhs,lhs,term_manager_,to_eq_result)){
        // std::cout<<"to_eq rewrite applied: "<<term_to_string(term)<<" -> "<<term_to_string(to_eq_result)<<std::endl;
        
        return RewriteResponse::again_full(to_eq_result);
    }
    
    // x = x -> true
    if (lhs == rhs) {
        Term true_term = term_manager_->make_literal("true", core::types::kBoolSortId, true);
        return RewriteResponse::done(true_term);
    }
    
    // Constant equality: c1 = c2 -> (c1 == c2)
    if (is_int_literal(lhs) && is_int_literal(rhs)) {
        bool result = term_int_value(lhs) == term_int_value(rhs);
        Term result_term = term_manager_->make_literal(
            result ? "true" : "false", 
            core::types::kBoolSortId, 
            result);
        return RewriteResponse::done(result_term);
    }
    Term ite_eq_result;
    if (rewrite_ite_eq(lhs, rhs, ite_eq_result)) {
        return RewriteResponse::again_full(ite_eq_result);
    }
    if(rewrite_ite_eq(rhs, lhs, ite_eq_result)){
        return RewriteResponse::again_full(ite_eq_result);
    }
    
    Term comparison_merge_result;
    if (comparison_merge_add(lhs, rhs, Kind::EQ, comparison_merge_result,term_manager_)) {
        return RewriteResponse::done(comparison_merge_result);
    }
    if (comparison_merge_mul(lhs, rhs, Kind::EQ, comparison_merge_result,term_manager_)) {
        return RewriteResponse::done(comparison_merge_result);
    }
    return RewriteResponse::done(term);
}

bool ArithTheoryRewriter::is_zero(const Term& term) {
    if (term_is_int_literal(term)) {
        return term_int_value(term) == 0;
    }
    if (term_is_real_literal(term)) {
        return term_real_value(term) == 0.0;
    }
    return false;
}

bool ArithTheoryRewriter::is_one(const Term& term) {
    if (term_is_int_literal(term)) {
        return term_int_value(term) == 1;
    }
    if (term_is_real_literal(term)) {
        return term_real_value(term) == 1.0;
    }
    return false;
}

bool ArithTheoryRewriter::is_int_literal(const Term& term) {
    return term_is_int_literal(term);
}

bool ArithTheoryRewriter::is_real_literal(const Term& term) {
    return term_is_real_literal(term);
}

} // namespace mocha::theories::arith
