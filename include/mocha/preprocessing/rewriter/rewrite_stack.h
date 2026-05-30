#pragma once

#include <unordered_set>

#include "mocha/preprocessing/rewriter/rewrite_context.h"
#include "mocha/api/term.h"
#include "core/types/type_system.h"


using SortId=mocha::core::types::SortId;
using TermManager=mocha::core::term::TermManager;


namespace mocha::preprocessing::rewriter {


class TermBuilder{
public:
    explicit TermBuilder(TermManager* tm) : term_manager_(tm) {}
    
    void set_kind(Kind kind){
        kind_ = kind;
    }
    void add_child(TermId child){
        children_.push_back(child);
    }
    void set_symbol(const std::string& symbol){
        symbol_ = symbol;
    }
    void set_sort(SortId sort){
        sort_ = sort;
    }
    
    Term build(){
        if(kind_ == Kind::Symbol){
            return term_manager_->make_symbol(symbol_);
        }
        else if(kind_ == Kind::Literal){
            bool bool_value = false;
            if (sort_ == core::types::kBoolSortId) {
                throw std::runtime_error("Boolean literal creation requires explicit bool value.");
                if (symbol_ == "true") {
                    bool_value = true;
                } else if (symbol_ == "false") {
                    bool_value = false;
                } 
            }
            utils::mstring string_value;
            std::string literal_str{symbol_};
            if (sort_ == core::types::kStringSortId) {
                // todo: seems that will introduce extra \" . Need to check later.
                string_value = utils::mstring::decode(symbol_);
                literal_str = string_value.encode();
            }
            return term_manager_->make_literal(symbol_,sort_,bool_value,string_value);
        }else{
            static const std::unordered_set<std::string_view> commutative_ops = {
                "+", "*", "=", "and", "or"
            };
            bool is_commutative = commutative_ops.contains(symbol_);
            return term_manager_->make_application(symbol_,children_,is_commutative,kind_);
        }
    }
    void clear(){
        children_.clear();
    }
private:
    Kind kind_;
    std::vector<TermId> children_;
    TermManager* term_manager_;
    std::string symbol_;
    SortId sort_;

};


/**
 * Processing state for each stack frame.
 */
enum class FrameState : uint8_t {
    PRE_REWRITE,       // About to pre-rewrite
    PROCESS_CHILDREN,  // Rewriting children
    POST_REWRITE,      // About to post-rewrite  
    EXPAND_MACRO,      // Expanding a macro/definition
    APPLY_RULE         // Applying a rewrite rule
};

/**
 * Stack element for non-recursive rewriting.
 * Optimized for cache locality. 
 */
struct RewriteStackElement {
    Term term;              // Current node being rewritten
    Term original;          // Original node (for caching)
    TermTheory theory_id;      // Theory handling this node
    TermTheory original_theory;// Original theory
    FrameState state;       // Current processing state
    unsigned child_index;    // Next child to process
    unsigned result_pos;     // Position in result stack
    bool cache_result;       // Whether to cache the result
    bool child_changed;      // Whether any child was rewritten
    TermBuilder builder;    // For constructing result
    
    RewriteStackElement(Term n, TermTheory tid);
    
    // Move-only for efficiency
    RewriteStackElement(RewriteStackElement&&) = default;
    RewriteStackElement& operator=(RewriteStackElement&&) = default;
    RewriteStackElement(const RewriteStackElement&) = delete;
};

/**
 * Result stack for collecting rewritten children.
 */
class ResultStack {
public:
    void push(Term n);
    // void push(Term n, Proof* pr);  // With proof
    Term pop();
    Term& top();
    size_t size() const;
    void shrink_to(size_t pos);
    Term* data();
    
private:
    std::vector<Term> terms_;
    // std::vector<Proof*> d_proofs;  // Parallel stack when proofs enabled
};


}  // namespace mocha::preprocessing::rewriter