#pragma once

#include <memory>

#include "mocha/theories/rewriting/theory_rewriter.h"
#include "mocha/api/term.h"
#include "core/term/term_impl.h"
#include "mocha/preprocessing/rewriter/rewrite_rule.h"

using TermManager = mocha::core::term::TermManager;
using RewriteResponse = mocha::preprocessing::rewriter::RewriteResponse;

namespace mocha::theories::bool_theory {

namespace rewriting = ::mocha::theories::rewriting;

class BoolTheoryRewriter final : public ::mocha::theories::rewriting::TheoryRewriter {
public:
    explicit BoolTheoryRewriter(TermManager* tm);

    [[nodiscard]] std::string_view name() const override {
        return "theory.bool";
    }

    RewriteResponse pre_rewrite(const Term& term) override;
    RewriteResponse post_rewrite(const Term& term) override;
    
private:
    // Rewrite methods for boolean operators
    RewriteResponse rewrite_and(const Term& term,bool is_pre = true);
    RewriteResponse rewrite_or(const Term& term,bool is_pre = true);
    RewriteResponse rewrite_not(const Term& term,bool is_pre = true);
    RewriteResponse rewrite_xor(const Term& term,bool is_pre = true);
    RewriteResponse rewrite_ite(const Term& term,bool is_pre = true);
    RewriteResponse rewrite_eq(const Term& term,bool is_pre = true);
    bool rewrite_ite_eq(const Term& lhs, const Term& rhs,Term& result);
    
    // Helper methods
    bool is_true(const Term& term);
    bool is_false(const Term& term);
};

std::unique_ptr<rewriting::TheoryRewriter> make_bool_rewriter(TermManager* tm);

} // namespace mocha::theories::bool_theory
