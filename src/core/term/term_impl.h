#pragma once

#include <cstddef>
#include <cstdint>
#include <functional>
#include <string>
#include <unordered_map>
#include <vector>

#include "mocha/api/term.h"
#include "core/types/type_system.h"
#include "mocha/utils/mstring.h"

namespace mocha::core::term {

struct TermKey {
    Kind kind{Kind::Symbol};
    std::string symbol;
    std::vector<mocha::TermId> children;
    bool commutative{false};
    core::types::SortId sort{core::types::kInvalidSortId};
    utils::mstring string_value;
    bool has_string_value{false};
    mutable std::size_t cached_hash{0}; // Cache hash to avoid recomputation

    bool operator==(const TermKey& other) const noexcept {
        return kind == other.kind && commutative == other.commutative && symbol == other.symbol &&
               children == other.children && sort == other.sort &&
               has_string_value == other.has_string_value &&
               (!has_string_value || string_value == other.string_value);
    }
};

struct TermKeyHasher {
    std::size_t operator()(const TermKey& key) const noexcept;
};

struct TermNode {
    mocha::TermId id{mocha::kInvalidTermId};
    Kind kind{Kind::Symbol};
    std::string symbol;
    std::vector<mocha::TermId> children;
    bool commutative{false};
    std::size_t hash{0};
    core::types::SortId sort{core::types::kInvalidSortId};
    bool bool_value{false};
    utils::mstring string_value;
    bool has_string_value{false};
    std::size_t reference_count{0};
};

class TermArena {
public:
    using Mark = std::size_t;

    TermArena();

    [[nodiscard]] Mark mark() const noexcept { return nodes_.size(); }
    mocha::TermId allocate(TermNode node);
    void rewind(Mark mark) noexcept;
    [[nodiscard]] TermNode at(mocha::TermId id) const;
    [[nodiscard]] TermNode& mutable_at(mocha::TermId id);
    [[nodiscard]] std::size_t size() const noexcept { return nodes_.size(); }

private:
    std::vector<TermNode> nodes_;
};

class TermManager {
public:
    TermManager();
    explicit TermManager(core::types::SymbolTable* symbol_table);

    mocha::Term make_symbol(std::string symbol, core::types::SortId sort = core::types::kInvalidSortId);
    mocha::Term mk_var(core::types::SortId sort,std::string prefix="__tmp",bool fresh=true,bool use_at=true);
    mocha::Term make_literal(std::string literal_value,
                             core::types::SortId sort,
                             bool bool_value,
                             utils::mstring string_value = {});
    mocha::Term make_logic_application(LogicOp op,
                                       std::vector<mocha::TermId> children,
                                       bool commutative);
    mocha::Term make_application(std::string op,
                                 std::vector<mocha::TermId> children,
                                 bool commutative,
                                 Kind hint = Kind::Apply);
    void set_sort_manager(core::types::SortManager* manager) noexcept { sort_manager_ = manager; }
    [[nodiscard]] const core::types::SortManager* sort_manager() const noexcept {
        return sort_manager_;
    }
    void set_symbol_table(core::types::SymbolTable* table) noexcept { symbol_table_ = table; }
    [[nodiscard]] const core::types::SymbolTable* symbol_table() const noexcept {
        return symbol_table_;
    }
    [[nodiscard]] mocha::Sort describe_sort(core::types::SortId sort_id) const;

    void push();
    void pop(std::size_t n);

    [[nodiscard]] TermNode node(mocha::Term term) const;
    [[nodiscard]] TermNode node(mocha::TermId id) const;
    [[nodiscard]] mocha::Term kTrue() const noexcept;
    [[nodiscard]] mocha::Term kFalse() const noexcept;
    void recalculate_reference_counts();
    [[nodiscard]] std::string visualize_terms_as_dot(const std::vector<mocha::Term>& terms) const;

    // Logic helpers
    mocha::Term mk_int(int value);
    mocha::Term mk_term_with_kind(Kind kind,const std::vector<Term>& children);
    mocha::Term mk_and(const std::vector<mocha::Term>& children);
    mocha::Term mk_or(const std::vector<mocha::Term>& children);
    mocha::Term mk_not(mocha::Term child);
    mocha::Term mk_xor(const std::vector<mocha::Term>& children);
    mocha::Term mk_ite(mocha::Term condition, mocha::Term then_term, mocha::Term else_term);
    mocha::Term mk_eq(mocha::Term lhs, mocha::Term rhs);
    mocha::Term mk_lt(mocha::Term lhs, mocha::Term rhs);
    mocha::Term mk_gt(mocha::Term lhs, mocha::Term rhs);
    mocha::Term mk_leq(mocha::Term lhs, mocha::Term rhs);
    mocha::Term mk_geq(mocha::Term lhs, mocha::Term rhs);
    mocha::Term mk_add(mocha::Term lhs, mocha::Term rhs);
    mocha::Term mk_sub(mocha::Term lhs, mocha::Term rhs);
    mocha::Term mk_mul(mocha::Term lhs, mocha::Term rhs);
    mocha::Term mk_add(const std::vector<mocha::Term>& terms,bool sorted = true);
    mocha::Term mk_mul(const std::vector<mocha::Term>& terms,bool sorted = true);
    mocha::Term mk_str_concat(const std::vector<mocha::Term>& terms);
    mocha::Term mk_str_length(mocha::Term str);
    mocha::Term mk_substr(mocha::Term str, mocha::Term start, mocha::Term len);
    mocha::Term mk_char_at(mocha::Term str, mocha::Term index);
    mocha::Term mk_str_contains(mocha::Term haystack, mocha::Term needle);
    mocha::Term mk_str_prefixof(mocha::Term prefix, mocha::Term str);
    mocha::Term mk_str_suffixof(mocha::Term suffix, mocha::Term str);
    mocha::Term mk_str_indexof(mocha::Term haystack, mocha::Term needle);
    mocha::Term mk_str_indexof(mocha::Term haystack, mocha::Term needle, mocha::Term start);
    mocha::Term mk_str_replace(mocha::Term source, mocha::Term pattern, mocha::Term target);
    mocha::Term mk_str_replace_all(mocha::Term source, mocha::Term pattern, mocha::Term target);
    mocha::Term mk_str_in_re(mocha::Term str, mocha::Term re);
    mocha::Term mk_re_inter(const std::vector<mocha::Term>& inter);
    mocha::Term mk_re_union(const std::vector<mocha::Term>& union_terms);
    mocha::Term mk_re_concat(const std::vector<mocha::Term>& concat);
    mocha::Term mk_re_comp(mocha::Term re);
    mocha::Term mk_re_none();
    mocha::Term mk_str_to_re(mocha::Term str); 
    mocha::Term mk_re_star(mocha::Term re);
    mocha::Term mk_re_allchar();
    mocha::Term mk_re_loop(mocha::Term re, int low, int high){
        Term low_term = make_literal(std::to_string(low), core::types::kIntSortId, false);
        Term high_term = make_literal(std::to_string(high), core::types::kIntSortId, false);
        return make_application("re.loop", {low_term.id(), high_term.id(),re.id()}, false, Kind::RE_LOOP);
    };
    mocha::Term mk_re_range(mocha::Term lower, mocha::Term upper){
        return make_application("re.range", {lower.id(), upper.id()}, false, Kind::RE_RANGE);
    };
    mocha::Term mk_re_all(){
        return make_application("re.all", {}, false, Kind::RE_ALL);
    };
    int size() const { return arena_.size(); }
private:
    struct ScopeMarker {
        TermArena::Mark arena_mark;
        std::size_t table_mark;
    };

    mocha::TermId intern(TermKey key, TermNode node);
    void rewind_to_marker(const ScopeMarker& marker);

    TermArena arena_;
    std::unordered_map<TermKey, mocha::TermId, TermKeyHasher> hashcons_;
    std::vector<TermKey> insertion_trail_;
    std::vector<ScopeMarker> scope_stack_;
    core::types::SortManager* sort_manager_{nullptr};
    core::types::SymbolTable* symbol_table_{nullptr};
    mocha::Term true_term_{};
    mocha::Term false_term_{};
    std::unordered_map<std::string, std::size_t> temp_var_counter_{};

    void increment_child_references(const std::vector<mocha::TermId>& children);
    void decrement_child_references(const std::vector<mocha::TermId>& children);
};



} // namespace mocha::core::term
