#pragma once

#include <memory>

#include "mocha/theories/rewriting/theory_rewriter.h"
#include "mocha/api/term.h"
#include "core/term/term_impl.h"
#include "mocha/preprocessing/rewriter/rewrite_rule.h"
// #include "mocha/theories/strings/mochata_wrapper.h"
#include "mocha/theories/strings/mata_wrapper.h"

using TermManager = mocha::core::term::TermManager;
using RewriteResponse = mocha::preprocessing::rewriter::RewriteResponse;


namespace mocha::theories::strings {

namespace rewriting = ::mocha::theories::rewriting;
class stringUtils;

class StringTheoryRewriter final : public ::mocha::theories::rewriting::TheoryRewriter {
public:

    explicit StringTheoryRewriter(TermManager* tm);
    ~StringTheoryRewriter() override;
    [[nodiscard]] std::string_view name() const override {
        return "theory.strings";
    }

    RewriteResponse pre_rewrite(const Term& term) override;
    RewriteResponse post_rewrite(const Term& term) override;

private:
    // Rewrite methods for string operators
    RewriteResponse rewrite_str_concat(const Term& term);
    RewriteResponse rewrite_length(const Term& term);
    RewriteResponse rewrite_substr(const Term& term);
    RewriteResponse rewrite_comparison(const Term& term);
    RewriteResponse rewrite_at(const Term& term);
    RewriteResponse rewrite_contains(const Term& term);
    RewriteResponse rewrite_prefixof(const Term& term);
    RewriteResponse rewrite_suffixof(const Term& term);
    RewriteResponse rewrite_indexof(const Term& term);
    RewriteResponse rewrite_replace(const Term& term);
    RewriteResponse rewrite_replace_all(const Term& term);
    RewriteResponse rewrite_replace_re(const Term& term);
    RewriteResponse rewrite_replace_re_all(const Term& term);
    RewriteResponse rewrite_eq(const Term& term);
    RewriteResponse rewrite_re_concat(const Term& term);
    RewriteResponse rewrite_str_in_re(const Term& term);
    RewriteResponse rewrite_re_all(const Term& term);
    RewriteResponse rewrite_re_inter(const Term& term);
    RewriteResponse rewrite_re_union(const Term& term);
    RewriteResponse rewrite_re_diff(const Term& term);
    RewriteResponse rewrite_re_star(const Term& term);
    RewriteResponse rewrite_re_plus(const Term& term);
    RewriteResponse rewrite_re_opt(const Term& term);
    RewriteResponse rewrite_re_loop(const Term& term);
    RewriteResponse rewrite_re_range(const Term& term);
    RewriteResponse rewrite_re_power(const Term& term);
    RewriteResponse rewrite_str_to_int(const Term& term);
    RewriteResponse rewrite_str_from_int(const Term& term);
    RewriteResponse rewrite_str_to_real(const Term& term);
    RewriteResponse rewrite_str_from_real(const Term& term);
    RewriteResponse rewrite_str_to_code(const Term& term);
    RewriteResponse rewrite_str_from_code(const Term& term);

    bool rewrite_re_is_none(const Term& term,Term& result);
    Term flatten_concat(const Term& term,const Kind k=Kind::STR_CONCAT);
    bool rewrite_ite_eq(const Term& lhs, const Term& rhs,Term& result);
    // RewriteResponse flatten_concat(const Term& term,const Kind k=Kind::STR_CONCAT);
    
    std::unique_ptr<stringUtils> string_utils_;

    // Helper methods
    bool is_string_literal(Term term);
    bool is_empty_string(Term term);
};

std::unique_ptr<rewriting::TheoryRewriter> make_string_rewriter(TermManager* tm);

} // namespace mocha::theories::strings
