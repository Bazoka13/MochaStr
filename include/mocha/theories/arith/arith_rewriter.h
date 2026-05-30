#pragma once

#include <memory>

#include "mocha/theories/rewriting/theory_rewriter.h"
#include "mocha/api/term.h"
#include "core/term/term_impl.h"
#include "mocha/preprocessing/rewriter/rewrite_rule.h"


using TermManager = mocha::core::term::TermManager;
using RewriteResponse = mocha::preprocessing::rewriter::RewriteResponse;

namespace mocha::theories::arith {

namespace rewriting = ::mocha::theories::rewriting;

class ArithTheoryRewriter final : public ::mocha::theories::rewriting::TheoryRewriter {
public:
    explicit ArithTheoryRewriter(TermManager* tm);

    [[nodiscard]] std::string_view name() const override {
        return "theory.arith";
    }

    RewriteResponse pre_rewrite(const Term& term) override;
    RewriteResponse post_rewrite(const Term& term) override;
    
private:
    // Rewrite methods for arithmetic operators
    RewriteResponse pre_rewrite_atom(const Term& term);
    RewriteResponse post_rewrite_atom(const Term& term);
    RewriteResponse post_rewrite_add(const Term& term);
    RewriteResponse pre_rewrite_add(const Term& term);
    RewriteResponse post_rewrite_mul(const Term& term);
    RewriteResponse pre_rewrite_mul(const Term& term);
    RewriteResponse rewrite_sub(const Term& term);
    RewriteResponse rewrite_comparison(const Term& term);
    RewriteResponse rewrite_eq(const Term& term);
    RewriteResponse rewrite_ite(const Term& term);
    RewriteResponse rewrite_neg(const Term& term,bool is_pre);
    bool rewrite_ite_eq(const Term& lhs, const Term& rhs,Term& result);
    bool rewrite_ite_comparison(const Term& lhs, const Term& rhs,Term& result,Kind k);
    
    // Helper methods
    bool is_zero(const Term& term);
    bool is_one(const Term& term);
    bool is_int_literal(const Term& term);
    bool is_real_literal(const Term& term);
};

std::unique_ptr<rewriting::TheoryRewriter> make_arith_rewriter(TermManager* tm);

} // namespace mocha::theories::arith
