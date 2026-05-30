#include "core/types/type_system.h"
#include "core/types/builtin_applications.h"

#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <array>

namespace mocha::core::types {

namespace {

constexpr void hash_combine(std::size_t& seed, std::size_t value) noexcept {
    seed ^= value + 0x9e3779b9 + (seed << 6U) + (seed >> 2U);
}

struct BuiltinSortDescriptor {
    std::string_view name;
    std::size_t arity;
    std::size_t index_arity;
    SortId fixed_id;
};

constexpr std::array<BuiltinSortDescriptor, 12> kBuiltinSorts{{
    {"Bool", 0, 0, kBoolSortId},
    {"Int", 0, 0, kIntSortId},
    {"Real", 0, 0, kRealSortId},
    {"String", 0, 0, kStringSortId},
    {"RegLan", 0, 0, kRegLanSortId},
    {"RoundingMode", 0, 0, kRoundingModeSortId},
    // to complete the builtin sorts in SMT-LIB standard
    {"Seq", 1, 0, kInvalidSortId},
    {"Set", 1, 0, kInvalidSortId},
    {"Bag", 1, 0, kInvalidSortId},
    {"Array", 2, 0, kInvalidSortId},
    {"BitVec", 0, 1, kInvalidSortId},
    {"FloatingPoint", 0, 2, kInvalidSortId},
}};

} // namespace

// SortKeyHasher::operator(): hashes and caches canonical sort descriptors.
std::size_t SortKeyHasher::operator()(const SortKey& key) const noexcept {
    // Use cached hash if available
    if (key.cached_hash != 0) [[likely]] {
        return key.cached_hash;
    }
    
    std::size_t seed = std::hash<std::string>{}(key.symbol);
    for (const auto arg : key.arguments) {
        hash_combine(seed, arg);
    }
    for (const auto idx : key.indices) {
        hash_combine(seed, idx);
    }
    
    key.cached_hash = seed;
    return seed;
}

// SortManager: seeds builtin constructors and reserve invalid slot.
SortManager::SortManager() {
    arena_.push_back(SortInfo{}); // Reserve invalid id.
    initialize_builtin_sorts();
    register_builtin_applications(*this);
}

// intern: resolves a high-level Sort descriptor into a canonical SortId.
SortId SortManager::intern(const mocha::Sort& descriptor) {
    if (!descriptor.valid()) {
        throw std::invalid_argument("Sort descriptor requires a symbol");
    }

    const auto& ctor = require_constructor(descriptor.symbol());
    if (descriptor.arguments().size() != ctor.arity) {
        throw std::invalid_argument("Sort '" + descriptor.symbol() + "' expects " +
                                    std::to_string(ctor.arity) + " arguments");
    }
    if (descriptor.indices().size() != ctor.index_arity) {
        throw std::invalid_argument("Sort '" + descriptor.symbol() + "' expects " +
                                    std::to_string(ctor.index_arity) + " indices");
    }

    std::vector<SortId> arguments;
    arguments.reserve(descriptor.arguments().size());
    for (const auto& child : descriptor.arguments()) {
        arguments.push_back(intern(child));
    }

    SortKey key;
    key.symbol = descriptor.symbol();
    key.arguments = std::move(arguments);
    key.indices = descriptor.indices();
    return intern_resolved(std::move(key), ctor.kind);
}

// at: returns details for an interned sort, enforcing range checks.
const SortInfo& SortManager::at(SortId id) const {
    if (id == kInvalidSortId || id >= arena_.size()) {
        throw std::out_of_range("Requested invalid sort id");
    }
    return arena_[static_cast<std::size_t>(id)];
}

// describe: reconstructs a Sort descriptor from an interned id.
mocha::Sort SortManager::describe(SortId id) const {
    const auto& info = at(id);
    std::vector<mocha::Sort> args;
    args.reserve(info.arguments.size());
    for (auto arg_id : info.arguments) {
        args.push_back(describe(arg_id));
    }
    return mocha::Sort(info.symbol, std::move(args), info.indices);
}

// declare_sort: registers a new uninterpreted sort constructor with the manager.
void SortManager::declare_sort(std::string_view name, std::size_t arity) {
    if (name.empty()) {
        throw std::invalid_argument("Cannot declare a sort without a name");
    }
    auto [it, inserted] = constructors_.emplace(std::string{name},
                                                ConstructorInfo{arity, 0, SortKind::Uninterpreted});
    if (!inserted) {
        throw std::invalid_argument("Sort constructor '" + std::string{name} + "' already declared");
    }
    if (arity == 0) {
        mocha::Sort descriptor{std::string{name}};
        static_cast<void>(intern(descriptor));
    }
}

// push: stores a marker for arena/cache state to support later backtracking.
void SortManager::push() {
    scope_stack_.push_back(ScopeMarker{arena_.size(), insertion_trail_.size()});
}

// pop: rewinds the intern tables the requested number of levels.
void SortManager::pop(std::size_t levels) {
    while (levels-- > 0 && !scope_stack_.empty()) {
        rewind_to(scope_stack_.back());
        scope_stack_.pop_back();
    }
}

// intern_resolved: looks up a fully-resolved sort key or inserts it if missing.
SortId SortManager::intern_resolved(SortKey key, SortKind kind) {
    if (auto it = cache_.find(key); it != cache_.end()) [[likely]] {
        return it->second;
    }
    return insert_sort(std::move(key), kind);
}

// insert_sort: materializes a new SortInfo entry and records it in the cache.
SortId SortManager::insert_sort(SortKey key, SortKind kind) {
    SortInfo info;
    info.id = static_cast<SortId>(arena_.size());
    info.symbol = key.symbol;
    info.arguments = key.arguments;
    info.indices = key.indices;
    info.kind = kind;
    arena_.push_back(info);
    cache_.emplace(key, info.id);
    insertion_trail_.push_back(std::move(key));
    return info.id;
}

// register_builtin: installs builtin constructors along with their arity metadata.
SortId SortManager::register_builtin(std::string_view name,
                                     std::size_t arity,
                                     std::size_t index_arity) {
    constructors_.emplace(std::string{name},
                          ConstructorInfo{arity, index_arity, SortKind::Builtin});
    if (arity == 0 && index_arity == 0) {
        mocha::Sort descriptor{std::string{name}};
        return intern(descriptor);
    }
    return kInvalidSortId;
}

// initialize_builtin_sorts: installs SMT-LIB builtins with fixed ids where applicable.
void SortManager::initialize_builtin_sorts() {
    for (const auto& entry : kBuiltinSorts) {
        auto id = register_builtin(entry.name, entry.arity, entry.index_arity);
        if (entry.fixed_id != kInvalidSortId && entry.arity == 0 && entry.index_arity == 0) {
            if (id == kInvalidSortId) {
                id = intern(mocha::Sort(std::string{entry.name}));
            }
            if (id != entry.fixed_id) {
                throw std::logic_error("Builtin sort id mismatch for '" + std::string{entry.name} +
                                       "'");
            }
        }
    }
}

// rewind_to: restores arena/cache state captured by a previous scope marker.
void SortManager::rewind_to(const ScopeMarker& marker) {
    if (marker.arena_mark < arena_.size()) {
        arena_.resize(marker.arena_mark);
    }
    while (insertion_trail_.size() > marker.trail_mark) {
        cache_.erase(insertion_trail_.back());
        insertion_trail_.pop_back();
    }
}

// require_constructor: fetches constructor metadata or throws if undeclared.
const SortManager::ConstructorInfo& SortManager::require_constructor(std::string_view name) const {
    // Use transparent lookup to avoid string conversion
    auto it = constructors_.find(name);
    if (it == constructors_.end()) {
        throw std::invalid_argument("Unknown sort constructor '" + std::string{name} + "'");
    }
    return it->second;
}

} // namespace mocha::core::types
