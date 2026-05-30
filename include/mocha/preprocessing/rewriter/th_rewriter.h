#pragma once

#include <memory>
#include <vector>
#include <unordered_map>

#include "mocha/preprocessing/rewriter/rewrite_context.h"
#include "mocha/preprocessing/rewriter/rewrite_response.h"
#include "mocha/preprocessing/rewriter/rewrite_stack.h"
#include "mocha/preprocessing/rewriter/rewrite_rule.h"
#include "mocha/theories/rewriting/theory_rewriter.h"
#include "mocha/theories/strings/string_rewriter.h"
#include "mocha/theories/arith/arith_rewriter.h"
#include "mocha/theories/bool/bool_rewriter.h"

using mocha::core::term::TermManager;

namespace mocha::preprocessing::rewriter {

class ThRewriter {
public:
    ThRewriter();
    explicit ThRewriter(RewriteOptions options, TermManager* term_manager = nullptr, RewriteContext* context = nullptr);

    void register_theory(TermTheory theory_id, theories::rewriting::TheoryRewriter* trw){
        theory_rewriters_[theory_id] = std::unique_ptr<theories::rewriting::TheoryRewriter>(trw);
    }
    theories::rewriting::TheoryRewriter* get_theory(TermTheory theory_id){
        auto it = theory_rewriters_.find(theory_id);
        if(it != theory_rewriters_.end()){
            return it->second.get();
        }
        return nullptr;
    }

    // Extended equality rewrite
    // Term rewriteEqualityExt(const Term& term);

    // Optional: rewrite via rule id (proof-oriented)
    // Term rewriteViaRule(unsigned rule_id, const Term& term);
    
    [[nodiscard]] Term rewrite(const Term& term) const;

    [[nodiscard]] const RewriteOptions& options() const noexcept { return options_; }

    struct Stats {
        size_t rewrite_steps = 0;
        size_t cache_hits = 0;
        size_t cache_misses = 0;
        size_t pre_rewrites = 0;
        size_t post_rewrites = 0;
    };
    const Stats& get_stats() const { return stats_; }
    // void reset_stats();

    /// Handle AC flattening for associative operators.
    /// Collects all children under the same associative operator into a flat list.
    /// Uses non-recursive (stack-based) traversal for high performance.
    /// @param term The term to flatten. Must be valid and associated with this rewriter's term manager.
    /// @param children Output vector where flattened children will be appended (not cleared).
    ///                 The vector should be properly initialized before calling.
    void flatten_associative(const Term& term, std::vector<Term>& children) const;
    
    // Check if a kind represents an associative operator.
    static bool is_associative_kind(Kind kind) noexcept;

private:
    RewriteOptions options_{};
    TermManager* term_manager_{nullptr};
    RewriteContext* context_{nullptr};
    std::vector<std::unique_ptr<RewriteRule>> rules_;
    std::unordered_map<TermTheory, std::unique_ptr<theories::rewriting::TheoryRewriter> > theory_rewriters_;

    //Core rewriting loop (non-recursive).
    //For now, we do not support proofs here.
    Term rewrite_loop(const Term& term) const;
    
    // Process a single stack frame.
    void process_frame(RewriteStackElement& frame, ResultStack& results);
    
    // Pre-rewrite phase. 
    RewriteResponse pre_rewrite(TermTheory tid, const Term& term) const;
    
    // Post-rewrite phase.
    RewriteResponse post_rewrite(TermTheory tid, const Term& term) const;
    
    // Should this node be cached?
    bool should_cache(const Term& term) const;

    mutable Stats stats_;
};

} // namespace mocha::preprocessing::rewriter
