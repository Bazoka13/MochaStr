#pragma once

#include <cstddef>
#include <functional>
#include <vector>

namespace mocha::core::state {

using UndoAction = std::function<void()>;

class StateManager {
public:
    StateManager();

    void push();
    void pop(std::size_t n);
    [[nodiscard]] std::size_t level() const noexcept { return checkpoints_.size(); }

    void record(UndoAction action);

private:
    void unwind_to(std::size_t checkpoint);

    std::vector<UndoAction> trail_;
    std::vector<std::size_t> checkpoints_;
};

} // namespace mocha::core::state
