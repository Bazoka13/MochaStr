#include "mocha/preprocessing/rewriter/rewrite_context.h"

#include <utility>
#include <iostream>

namespace mocha::preprocessing::rewriter {

RewriteContext& RewriteContext::instance() {
    static RewriteContext context;
    return context;
}

RewriteContext& RewriteContext::instance(RewriteOptions options) {
    RewriteContext& context = instance();
    context.set_options(options);
    return context;
}

// RewriteContext: default-initialize with standard options (no tracing).
RewriteContext::RewriteContext() = default;

// RewriteContext: capture explicit rewrite options for this context.
RewriteContext::RewriteContext(RewriteOptions options) : options_(options) {}

// add_observer: registers a callback to be notified of rewrite events.
void RewriteContext::add_observer(RewriteObserver observer) {
    observers_.push_back(std::move(observer));
}

// notify: emits a rewrite event to observers when tracing is enabled.
void RewriteContext::notify(const RewriteEvent& event) const {
    if (!options_.record_trace) {
        return;
    }
    for (const auto& observer : observers_) {
        if (observer) {
            observer(event);
        }
    }
}

// set_options: replaces the context configuration used by future rewrites.
void RewriteContext::set_options(RewriteOptions options) {
    options_ = options;
    clear_rewrite_cache();
}

std::optional<Term> RewriteContext::lookup_pre_rewritten(Term term) const {
    if (!term.valid()) {
        return std::nullopt;
    }
    const auto it = pre_rewritten_cache_.find(term);
    if (it == pre_rewritten_cache_.end()) {
        ++stats_.pre_misses;
        return std::nullopt;
    }
    ++stats_.pre_hits;
    return it->second;
}

void RewriteContext::cache_pre_rewritten(Term original, Term rewritten) {
    if (!original.valid()) {
        return;
    }
    pre_rewritten_cache_[original] = rewritten;
}

std::optional<Term> RewriteContext::lookup_post_rewritten(Term term) const {
    if (!term.valid()) {
        return std::nullopt;
    }
    const auto it = post_rewritten_cache_.find(term);
    
    if (it == post_rewritten_cache_.end()) {
        ++stats_.post_misses;
        return std::nullopt;
    }
    ++stats_.post_hits;
    return it->second;
}

void RewriteContext::cache_post_rewritten(Term original, Term rewritten) {
    if (!original.valid()) {
        return;
    }
    post_rewritten_cache_[original] = rewritten;
}

void RewriteContext::clear_rewrite_cache() {
    pre_rewritten_cache_.clear();
    post_rewritten_cache_.clear();
    stats_ = {};
}

} // namespace mocha::preprocessing::rewriter
