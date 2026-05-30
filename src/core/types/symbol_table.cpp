#include "core/types/type_system.h"

#include <algorithm>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>

namespace mocha::core::types {

// declare: registers a new symbol signature if it has not been seen at this scope.
bool SymbolTable::declare(std::string_view name, std::vector<SortId> domain, SortId range) {
    if (name.empty()) {
        throw std::invalid_argument("Cannot declare an empty symbol name");
    }
    if (range == kInvalidSortId) {
        throw std::invalid_argument("Symbol '" + std::string{name} + "' uses an unknown range sort");
    }
    if (std::any_of(domain.begin(), domain.end(), [](SortId id) { return id == kInvalidSortId; })) {
        throw std::invalid_argument("Symbol '" + std::string{name} + "' uses an unknown domain sort");
    }

    std::string key{name};
    if (table_.find(key) != table_.end()) {
        return false;
    }

    SymbolSignature signature{std::move(domain), range};
    auto [it, inserted] = table_.emplace(std::move(key), std::move(signature));
    if (!inserted) {
        return false;
    }
    insertion_trail_.push_back(it->first);
    return true;
}

// lookup: returns the signature for a symbol if present in the table.
const SymbolSignature* SymbolTable::lookup(std::string_view name) const {
    if (auto it = table_.find(name); it != table_.end()) {
        return &it->second;
    }
    return nullptr;
}

// contains: lightweight helper to check symbol presence.
bool SymbolTable::contains(std::string_view name) const {
    return lookup(name) != nullptr;
}

// push: records the current insertion count for later unwinding.
void SymbolTable::push() {
    scope_stack_.push_back(insertion_trail_.size());
}

// pop: pops scopes and removes any symbols declared after the saved marker.
void SymbolTable::pop(std::size_t levels) {
    while (levels-- > 0 && !scope_stack_.empty()) {
        auto marker = scope_stack_.back();
        scope_stack_.pop_back();
        unwind_to(marker);
    }
}

// unwind_to: erases entries until the insertion trail shrinks to the marker.
void SymbolTable::unwind_to(std::size_t marker) {
    while (insertion_trail_.size() > marker) {
        const auto& name = insertion_trail_.back();
        table_.erase(name);
        insertion_trail_.pop_back();
    }
}

} // namespace mocha::core::types
