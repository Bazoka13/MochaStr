#include "term_impl.h"

#include <stdexcept>
#include <utility>

namespace mocha::core::term {

// TermArena: seeds the arena with an invalid sentinel node.
TermArena::TermArena() {
    nodes_.push_back(TermNode{}); // Reserve id 0 as invalid.
}

// allocate: assigns a fresh TermId to the provided node and stores it.
mocha::TermId TermArena::allocate(TermNode node) {
    node.id = static_cast<mocha::TermId>(nodes_.size());
    nodes_.push_back(std::move(node));
    return nodes_.back().id;
}

// rewind: truncates the arena back to a previous mark for backtracking.
void TermArena::rewind(Mark mark) noexcept {
    if (mark < nodes_.size()) {
        nodes_.resize(mark);
    }
}

// at: returns a reference to the stored node for the given id (with bounds checking).
TermNode TermArena::at(mocha::TermId id) const {
    if (id == mocha::kInvalidTermId || id >= nodes_.size()) {
        throw std::out_of_range("TermArena::at received invalid term id");
    }
    return nodes_[static_cast<std::size_t>(id)];
}

TermNode& TermArena::mutable_at(mocha::TermId id) {
    if (id == mocha::kInvalidTermId || id >= nodes_.size()) {
        throw std::out_of_range("TermArena::mutable_at received invalid term id");
    }
    return nodes_[static_cast<std::size_t>(id)];
}

} // namespace mocha::core::term
