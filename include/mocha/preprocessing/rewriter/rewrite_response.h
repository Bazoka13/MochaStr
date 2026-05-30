#pragma once

#include "mocha/preprocessing/rewriter/rewrite_context.h"

namespace mocha::preprocessing::rewriter {
/**
 * Status codes indicating how rewriting should proceed. 
 */
enum class RewriteStatus {
    /// No rewrite was applied
    UNCHANGED,
    /// Rewrite complete, result is in normal form for this theory
    DONE,
    /// Top-level should be rewritten again, no changes on the children
    AGAIN,
    /// Full recursive rewrite needed (may change theories)
    AGAIN_FULL,
};

/**
 * Response from a rewrite operation. 
 */
struct RewriteResponse {
    RewriteStatus status;
    Term term;
    
    RewriteResponse(RewriteStatus s, Term n) 
        : status(s), term(std::move(n)) {}
    
    static RewriteResponse unchanged(Term n) {
        return RewriteResponse(RewriteStatus::UNCHANGED, std::move(n));
    }
    
    static RewriteResponse done(Term n) {
        return RewriteResponse(RewriteStatus::DONE, std::move(n));
    }
    
    static RewriteResponse again(Term n) {
        return RewriteResponse(RewriteStatus::AGAIN, std::move(n));
    }
    
    static RewriteResponse again_full(Term n) {
        return RewriteResponse(RewriteStatus::AGAIN_FULL, std::move(n));
    }
};

//todo: proofs later
// /**
//  * Response with proof support.
//  */
// struct TrustRewriteResponse {
//     RewriteStatus status;
//     TrustTerm term;  // Contains both result and proof generator
    
//     TrustRewriteResponse(RewriteStatus s, TrustTerm n)
//         : status(s), term(std::move(n)) {}
// };
}  // namespace mocha::preprocessing::rewriter