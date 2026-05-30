#include "mocha/preprocessing/rewriter/th_rewriter.h"

#include <cstddef>
#include <string>
#include <assert.h>
#include<iostream>

#include "core/term/term_impl.h"
#include "utils/trace/trace.h"

namespace mocha::preprocessing::rewriter {

using TermNode = core::term::TermNode;
using TheoryRewriter = theories::rewriting::TheoryRewriter;

// ThRewriter: builds an empty rule set with default iteration limits.
ThRewriter::ThRewriter() = default;

// ThRewriter: installs caller-provided rewrite options up front.
ThRewriter::ThRewriter(RewriteOptions options, TermManager* term_manager, RewriteContext* context)
    : options_(options),
      term_manager_(term_manager),
      context_(context != nullptr ? context : &RewriteContext::instance(options)) {
        register_theory(TermTheory::String, new theories::strings::StringTheoryRewriter(term_manager_));
        register_theory(TermTheory::Arith, new theories::arith::ArithTheoryRewriter(term_manager_));
        register_theory(TermTheory::Bool, new theories::bool_theory::BoolTheoryRewriter(term_manager_));
    }

Term ThRewriter::rewrite(const Term& term) const {
    if (!term.valid() || context_ == nullptr) {
        return term;
    }
    
    if (term_manager_ != nullptr && term_manager_->node(term).children.empty()) {
        return term;
    }
    // std::cout<<"Rewriting term: " << term_to_string(term) << "\n";
    Term res= rewrite_loop(term);
    // if(res==term_manager_->kFalse()){
    //     std::cout<<"Original term: "<<term_to_string(term)<<" "<<term.id()
    //     <<" -> Result term: "<<term_to_string(res)<<" "<<res.id()<<"\n";
    // }
    
    return res;
}

RewriteResponse ThRewriter::pre_rewrite(TermTheory tid, const Term& term) const {
    // utils::Trace("th_rewriter") << "Pre-rewriting term: " << term_to_string(term) << "\n";
    // utils::Trace("th_rewriter") << "Term theory: " << term_theory_to_string(tid) << "\n";
    // std::cout<<term_to_string(term)<<" "<<static_cast<int>(tid)<<"\n";
    assert(theory_rewriters_.find(tid) != theory_rewriters_.end());
    TheoryRewriter* tr = theory_rewriters_.find(tid)->second.get();
    return tr->pre_rewrite(term);
}

RewriteResponse ThRewriter::post_rewrite(TermTheory tid, const Term& term) const {
    assert(theory_rewriters_.find(tid) != theory_rewriters_.end());
    if(term_kind(term) == Kind::ITE){
        tid = TermTheory::Bool;
    }
    TheoryRewriter* tr = theory_rewriters_.find(tid)->second.get();
    // std::cout<<"Post-rewriting term: " << term_to_string(term) << "\n";
    // std::cout << "Term theory: " << term_theory_to_string(tid) << "\n";
    
    return tr->post_rewrite(term);
}

bool ThRewriter::should_cache(const Term& term) const {
    if (!options_.cache_results) return false;
    
    return term_manager_->node(term).reference_count > 1 
        && !term_manager_->node(term).children.empty();
}


Term ThRewriter::rewrite_loop(const Term& term) const {
    std::vector<RewriteStackElement> stack;
    ResultStack results;
    auto cached = context_->lookup_post_rewritten(term);
    if(cached.has_value()){
        stats_.cache_hits++;
        return *cached;
    }
    std::vector<Term> empty_children;
    Term original_term = term;
    TermTheory tid = term_theory(original_term);
    stack.emplace_back(original_term, tid);
    while (!stack.empty()) {
        stats_.rewrite_steps++;
        RewriteStackElement& frame = stack.back();
        // utils::Trace("rewriter") << "Processing: " << term_to_string(frame.term) 
        //                   << " state=" << static_cast<int>(frame.state) << "result_pos=" << frame.result_pos <<" "<<stats_.rewrite_steps<<"\n";
        // utils::Trace("rewriter") << "Term theory is " << term_theory_to_string(term_theory(frame.term)) << std::endl;
        // utils::Trace("rewriter") << "Term sort is" << term_is_string(frame.term) << std::endl;
        switch (frame.state) {
            case FrameState::PRE_REWRITE: {
                bool pre_cached = false;
                if (frame.cache_result) {
                    auto cached = context_->lookup_pre_rewritten(frame.term);
                    if (cached.has_value()) {
                        stats_.cache_hits++;
                        frame.term = *cached;
                        frame.state = FrameState::PROCESS_CHILDREN;
                        frame.result_pos = results.size();
                        pre_cached = true;
                    }
                    stats_.cache_misses++;
                }
                // Pre-rewrite
                if(!pre_cached){
                    RewriteResponse resp = pre_rewrite(frame.theory_id, frame.term);
                    stats_.pre_rewrites++;
                    if (resp.status == RewriteStatus::DONE) {
                        // if (frame.cache_result) {
                            context_->cache_pre_rewritten(frame.original, resp.term);
                        // }
                    }else{
                        frame.term = resp.term;
                        frame.theory_id = term_theory(resp.term);
                        continue; 
                    }
                    
                    // Move to processing children
                    frame.term = resp.term;
                    frame.state = FrameState::PROCESS_CHILDREN;
                    frame.result_pos = results.size();
                }
                // Initialize builder for result construction
                TermNode node = term_manager_->node(frame.term);
                if (node.children.size()>0) {
                    frame.builder.clear();
                    frame.builder.set_kind(term_kind(frame.term));
                    frame.builder.set_symbol(node.symbol);
                    frame.builder.set_sort(node.sort);
                }
                [[fallthrough]];
            }
            
            case FrameState::PROCESS_CHILDREN: {
                TermNode node = term_manager_->node(frame.term);
                size_t num_children = node.children.size();
                // Process each child
                if (frame.child_index < num_children) {
                    // assert(term_manager_ == frame.term.context());
                    TermId child_id=node.children[frame.child_index];
                    Term child = make_term(child_id, term_manager_);
                    frame.child_index++;
                    // Fast path: leaf nodes
                    if (term_manager_->node(child_id).children.empty()) {
                        results.push(child);
                        continue;
                    }
                    // Push child for processing
                    TermTheory child_tid = term_theory(child);
                    stack.push_back(RewriteStackElement(child, child_tid));
                    continue;  
                }  
                // All children processed - build result
                size_t num_results = results.size() - frame.result_pos;
                // Check if any child changed
                bool any_changed = false;
                for (size_t i = 0; i < num_results; i++) {
                    if (results.data()[frame.result_pos + i].id()!= node.children[i]) {
                        any_changed = true;
                        break;
                    }
                }
                
                Term reconstructed=frame.term;
                if (any_changed) {
                    for (size_t i = 0; i < num_results; i++) {
                        frame.builder.add_child(results.data()[frame.result_pos + i].id());
                    }
                    reconstructed = frame.builder.build();
                } else {
                    reconstructed = frame.term;
                }
                
                // Shrink result stack
                results.shrink_to(frame.result_pos);
                // Move to post-rewrite
                frame.term = reconstructed;
                frame.state = FrameState::POST_REWRITE;
                
                [[fallthrough]];
            }
            
            case FrameState::POST_REWRITE: {
                // Check cache
                
                // if (frame.cache_result) {
                auto cached = context_->lookup_post_rewritten(frame.term);
                if (cached.has_value()) {
                    stats_.cache_hits++;
                    results.push(*cached);
                    stack.pop_back();
                    continue;
                }
                // }
                // utils::Trace("debug") << "Processing: " << term_to_string(frame.term) 
                //           << " state=" << static_cast<int>(frame.state) << "result_pos=" << frame.result_pos <<" "<<stats_.rewrite_steps<<"\n";
        
                // Perform post-rewrite
                RewriteResponse resp = post_rewrite(frame.theory_id, frame.term);
                // utils::Trace("debug") << "finished\n";
        

                stats_.post_rewrites++;
                
                if (resp.status == RewriteStatus::AGAIN
                        &&!context_->lookup_post_rewritten(resp.term).has_value()) {
                    frame.term = resp.term;
                    continue;
                }
                if (resp.status == RewriteStatus::AGAIN_FULL
                            &&!context_->lookup_post_rewritten(resp.term).has_value()) {
                    // Full rewrite needed - push new frame
                    TermTheory new_tid = term_theory(resp.term);
                    frame.term = resp.term;
                    frame.cache_result = false;
                    frame.theory_id = new_tid;
                    frame.state = FrameState::PRE_REWRITE;
                    frame.child_index = 0;
                    continue;
                }
                
                // Done - push result
                // if (frame.cache_result) {
                    context_->cache_post_rewritten(frame.original, resp.term);
                // }
                results.push(resp.term);
                stack.pop_back();
                break;
            }
            
            // case FrameState::EXPAND_MACRO:
            // case FrameState::APPLY_RULE:
            // todo: Implement macro expansion and rule application
            
            default: {
                assert(false && "Unsupported state");
            }
        }
    }
    assert(results.size() == 1);
    return results.pop();
}


// Initial capacity for the traversal stack in flatten_associative.
// Chosen to handle typical nested expressions without reallocation.
constexpr size_t kFlattenStackInitialCapacity = 16;

// Initial capacity estimate for flattened children output.
// Most associative expressions have a moderate number of direct children.
constexpr size_t kFlattenChildrenInitialCapacity = 8;

bool ThRewriter::is_associative_kind(Kind kind) noexcept {
    switch (kind) {
        case Kind::AND:
        case Kind::OR:
        case Kind::ADD:
        case Kind::MUL:
        case Kind::STR_CONCAT:
        case Kind::RE_CONCAT:
        case Kind::RE_UNION:
        case Kind::RE_INTER:
            return true;
        default:
            return false;
    }
}

void ThRewriter::flatten_associative(const Term& term, std::vector<Term>& children) const {
    // Preconditions:
    // - children vector should be properly initialized (may be empty or contain existing elements)
    // - This function appends flattened children to the vector (does not clear it)
    
    if (!term.valid() || term_manager_ == nullptr) {
        return;
    }
    
    const Kind root_kind = term_kind(term);
    
    // If not an associative operator, just add immediate children
    if (!is_associative_kind(root_kind)) {
        auto node = term_manager_->node(term);
        children.reserve(children.size() + node.children.size());
        for (TermId child_id : node.children) {
            children.emplace_back(make_term(child_id, term_manager_));
        }
        return;
    }
    
    // Use a stack-based traversal to avoid recursion for high performance.
    // We process terms with the same associative kind, collecting leaf terms.
    std::vector<Term> stack;
    stack.reserve(kFlattenStackInitialCapacity);
    stack.push_back(term);
    
    // Pre-allocate children vector capacity based on initial estimate
    children.reserve(children.size() + kFlattenChildrenInitialCapacity);
    
    while (!stack.empty()) {
        Term current = stack.back();
        stack.pop_back();
        
        const Kind current_kind = term_kind(current);
        
        // If this term has a different kind than the root, it's a leaf for our purposes
        if (current_kind != root_kind) {
            children.push_back(current);
            continue;
        }
        
        // Same kind - flatten by pushing children onto the stack
        // We push in reverse order so that children are processed left-to-right
        auto node = term_manager_->node(current);
        const auto& child_ids = node.children;
        
        // Reserve additional stack space if needed
        if (stack.capacity() < stack.size() + child_ids.size()) {
            stack.reserve(stack.size() + child_ids.size());
        }
        
        // Push children in reverse order for left-to-right processing
        for (auto it = child_ids.rbegin(); it != child_ids.rend(); ++it) {
            stack.emplace_back(make_term(*it, term_manager_));
        }
    }
}

} // namespace mocha::preprocessing::rewriter
