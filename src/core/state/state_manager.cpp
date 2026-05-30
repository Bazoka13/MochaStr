#include "state_manager.h"

#include <utility>

namespace mocha::core::state {

// StateManager: primes the checkpoint stack with the base decision level.
StateManager::StateManager() {
    checkpoints_.push_back(0);
}

// push: records the current undo trail size as a new checkpoint.
void StateManager::push() {
    checkpoints_.push_back(trail_.size());
}

// pop: unwinds up to n checkpoints, restoring each recorded state.
void StateManager::pop(std::size_t n) {
    while (n-- > 0 && checkpoints_.size() > 1) {
        auto checkpoint = checkpoints_.back();
        checkpoints_.pop_back();
        unwind_to(checkpoint);
    }
}

// record: appends an undo action that will be executed on backtrack.
void StateManager::record(UndoAction action) {
    trail_.push_back(std::move(action));
}

// unwind_to: executes undo actions until the trail shrinks to the checkpoint.
void StateManager::unwind_to(std::size_t checkpoint) {
    while (trail_.size() > checkpoint) {
        auto action = std::move(trail_.back());
        trail_.pop_back();
        if (action) {
            action();
        }
    }
}

} // namespace mocha::core::state
