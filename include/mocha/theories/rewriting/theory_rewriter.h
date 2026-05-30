#pragma once

#include <string_view>

#include "mocha/api/term.h"
#include "core/term/term_impl.h"
#include "mocha/preprocessing/rewriter/rewrite_context.h"
#include "mocha/preprocessing/rewriter/rewrite_response.h"


namespace mocha::theories::rewriting {

using RewriteResponse = preprocessing::rewriter::RewriteResponse;
using TermManager = core::term::TermManager;

class TheoryRewriter {
public:
    explicit TheoryRewriter(TermManager* tm) : term_manager_(tm) {}
    virtual ~TheoryRewriter() = default;

    /**
     * Pre-rewrite: Called top-down before children are rewritten.
     * Use for:
     *   - Early simplifications (e.g., 0 * x → 0)
     *   - Operator elimination
     *   - Normalization that doesn't depend on children's form
     */
    virtual RewriteResponse pre_rewrite(const Term& term) = 0;

    /**
     * Post-rewrite: Called bottom-up after children are rewritten.
     * Use for:
     *   - Main simplification logic
     *   - Constant folding
     *   - Canonicalization
     */
    virtual RewriteResponse post_rewrite(const Term& term) = 0;

    /**
     * Extended equality rewriting. 
     * Can return non-equality conclusions (e.g., rewrite a=b to false).
     */
    // virtual Term rewrite_equality_ext(const Term& eq) {
    //     return eq;  
    // }


    [[nodiscard]] virtual std::string_view name() const = 0;
    
    TermManager* term_manager_{nullptr};
    
};

} // namespace mocha::theories::rewriting
