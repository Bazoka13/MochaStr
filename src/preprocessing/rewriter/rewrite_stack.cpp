#include "mocha/preprocessing/rewriter/th_rewriter.h"

#include <cstddef>
#include <string>
#include <assert.h>

namespace mocha::preprocessing::rewriter {
RewriteStackElement::RewriteStackElement(Term n, TermTheory tid)
    : term(std::move(n))
    , original(term)  // Keep reference to original for caching
    , theory_id(tid)
    , original_theory(tid)
    , state(FrameState::PRE_REWRITE)
    , child_index(0)
    , result_pos(0)
    , cache_result(true)
    , child_changed(false)
    , builder(term.context() ? static_cast<TermManager*>(const_cast<void*>(term.context())) : nullptr)
{}

void ResultStack::push(Term n){
    terms_.emplace_back(std::move(n));
}

Term ResultStack::pop(){
    Term result = std::move(terms_.back());
    terms_.pop_back();
    return result;
}
Term& ResultStack::top(){
    return terms_.back();
}

size_t ResultStack::size() const{
    return terms_.size();
}
void ResultStack::shrink_to(size_t pos){
    terms_.resize(pos);
}
Term* ResultStack::data(){
    return terms_.data();
}


} // namespace mocha::preprocessing::rewriter