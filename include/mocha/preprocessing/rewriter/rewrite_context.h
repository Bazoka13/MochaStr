#pragma once

#include <cstddef>
#include <functional>
#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

#include "mocha/api/term.h"
#include "core/term/term_impl.h"

namespace mocha::preprocessing::rewriter {

struct RewriteOptions {
    bool record_trace{false};
    bool enable_proofs = false;
    bool cache_results = true;
    bool flatten_associative = true;
    bool constant_folding = true;
    size_t max_steps = 0;  // 0 = unlimited
    size_t max_depth = 1000;
};

struct RewriteEvent {
    Term before{};
    Term after{};
    std::string rule_name;
};

using RewriteObserver = std::function<void(const RewriteEvent&)>;

struct TermHasher {
    std::size_t operator()(Term term) const noexcept {
        const auto id_hash = std::hash<TermId>{}(term.id());
        const auto ctx_hash = std::hash<const void*>{}(term.context());
        return id_hash ^ (ctx_hash + 0x9e3779b97f4a7c15ULL + (id_hash << 6U) + (id_hash >> 2U));
    }
};

class RewriteContext {
public:
    static RewriteContext& instance();
    static RewriteContext& instance(RewriteOptions options);

    RewriteContext(const RewriteContext&) = delete;
    RewriteContext& operator=(const RewriteContext&) = delete;
    RewriteContext(RewriteContext&&) = delete;
    RewriteContext& operator=(RewriteContext&&) = delete;

    void add_observer(RewriteObserver observer);
    void notify(const RewriteEvent& event) const;

    const RewriteOptions& options() const noexcept { return options_; }
    void set_options(RewriteOptions options);

    // Pre-rewrite cache (before applying rewrite rules).
    std::optional<Term> lookup_pre_rewritten(Term term) const;
    void cache_pre_rewritten(Term original, Term rewritten);

    // Post-rewrite cache (after applying rewrite rules).
    std::optional<Term> lookup_post_rewritten(Term term) const;
    void cache_post_rewritten(Term original, Term rewritten);

    void clear_rewrite_cache();

    struct Statistics {
        std::size_t pre_hits{0};
        std::size_t pre_misses{0};
        std::size_t post_hits{0};
        std::size_t post_misses{0};
    };

    [[nodiscard]] const Statistics& stats() const noexcept { return stats_; }

private:
    RewriteContext();
    explicit RewriteContext(RewriteOptions options);

    RewriteOptions options_{};
    std::vector<RewriteObserver> observers_;
    std::unordered_map<Term, Term, TermHasher> pre_rewritten_cache_;
    std::unordered_map<Term, Term, TermHasher> post_rewritten_cache_;
    mutable Statistics stats_{};
};

} // namespace mocha::preprocessing::rewriter
