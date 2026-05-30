#pragma once

#include <cstddef>
#include <cstdint>
#include <functional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "mocha/api/sort.h"

namespace mocha::core::types {

using SortId = std::uint32_t;

constexpr SortId kInvalidSortId = 0;
constexpr SortId kBoolSortId = 1; // Bool
constexpr SortId kIntSortId = 2; // Int
constexpr SortId kRealSortId = 3; // Real
constexpr SortId kStringSortId = 4; // String
constexpr SortId kRegLanSortId = 5; // RegLan
constexpr SortId kRoundingModeSortId = 6; // RoundingMode

enum class SortKind {
    Builtin,
    Uninterpreted,
};

// Transparent hasher for heterogeneous lookup with string_view
struct StringHash {
    using is_transparent = void;
    
    [[nodiscard]] std::size_t operator()(std::string_view sv) const noexcept {
        return std::hash<std::string_view>{}(sv);
    }
    [[nodiscard]] std::size_t operator()(const std::string& s) const noexcept {
        return std::hash<std::string>{}(s);
    }
};

struct StringEqual {
    using is_transparent = void;
    
    [[nodiscard]] bool operator()(std::string_view lhs, std::string_view rhs) const noexcept {
        return lhs == rhs;
    }
};

struct SortInfo {
    SortId id{kInvalidSortId};
    std::string symbol;
    std::vector<SortId> arguments;
    std::vector<std::uint32_t> indices;
    SortKind kind{SortKind::Uninterpreted};
};

struct SortKey {
    std::string symbol;
    std::vector<SortId> arguments;
    std::vector<std::uint32_t> indices;
    mutable std::size_t cached_hash{0};  // Cache hash to avoid recomputation

    bool operator==(const SortKey& other) const noexcept {
        return symbol == other.symbol && arguments == other.arguments && indices == other.indices;
    }
};

struct SortKeyHasher {
    std::size_t operator()(const SortKey& key) const noexcept;
};

struct SymbolSignature {
    std::vector<SortId> domain;
    SortId range{kInvalidSortId};

    [[nodiscard]] bool is_function() const noexcept { return !domain.empty(); }
};

class SortManager {
public:
    SortManager();

    [[nodiscard]] SortId intern(const mocha::Sort& descriptor);
    [[nodiscard]] const SortInfo& at(SortId id) const;
    [[nodiscard]] mocha::Sort describe(SortId id) const;

    void declare_sort(std::string_view name, std::size_t arity);

    void push();
    void pop(std::size_t levels);

private:
    struct ScopeMarker {
        std::size_t arena_mark;
        std::size_t trail_mark;
    };

    struct ConstructorInfo {
        std::size_t arity{0};
        std::size_t index_arity{0};
        SortKind kind{SortKind::Uninterpreted};
    };

    SortId intern_resolved(SortKey key, SortKind kind);
    SortId insert_sort(SortKey key, SortKind kind);
    SortId register_builtin(std::string_view name, std::size_t arity, std::size_t index_arity);
    void initialize_builtin_sorts();
    void rewind_to(const ScopeMarker& marker);
    const ConstructorInfo& require_constructor(std::string_view name) const;

    std::vector<SortInfo> arena_;
    std::unordered_map<SortKey, SortId, SortKeyHasher> cache_;
    std::vector<SortKey> insertion_trail_;
    std::vector<ScopeMarker> scope_stack_;
    std::unordered_map<std::string, ConstructorInfo, StringHash, StringEqual> constructors_;
};

class SymbolTable {
public:
    SymbolTable() = default;

    bool declare(std::string_view name, std::vector<SortId> domain, SortId range);
    [[nodiscard]] const SymbolSignature* lookup(std::string_view name) const;
    [[nodiscard]] bool contains(std::string_view name) const;

    void push();
    void pop(std::size_t levels);

private:
    void unwind_to(std::size_t marker);

    std::unordered_map<std::string, SymbolSignature, StringHash, StringEqual> table_;
    std::vector<std::string> insertion_trail_;
    std::vector<std::size_t> scope_stack_;
};

} // namespace mocha::core::types
