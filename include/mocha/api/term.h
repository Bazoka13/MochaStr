#pragma once

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

#include "mocha/api/sort.h"
#include "mocha/utils/mstring.h"
#include "core/types/type_system.h"

namespace mocha {

using TermId = std::uint64_t;

constexpr TermId kInvalidTermId = 0;

enum class Kind {
    Symbol,
    Literal,
    DefinedFunc,
    Apply, // uninterpreted or unknown application
    EQ, // =
    DISTINCT, //distinct
    XOR,
    OR, 
    AND,
    NOT,
    ITE,
    ADD,
    SUB,
    NEG, // unary -
    MUL,
    DIV,
    INT_DIV, // int_div 2 3 -> 0
    MOD,
    ABS,
    LT, // <
    LEQ, // <=
    GT, // >
    GEQ, // >=
    
    // 2. For String
    STR_CONCAT, // str.++
    STR_LENGTH, // str.len
    STR_LT, // str.<
    STR_LEQ, // str.<=
    STR_SUBSTR, // str.substr
    STR_AT, // str.at
    STR_PREFIXOF, // str.prefixof
    STR_SUFFIXOF, // str.suffixof
    STR_CONTAINS, // str.contains
    STR_INDEXOF, // str.indexof
    STR_REP, // str.replace
    STR_REP_ALL, // str.replace_all
    STR_REP_RE, // str.replace_re
    STR_REP_RE_ALL, // str.replace_re_all
    STR_TO_INT, // str.to_int
    STR_FROM_INT, // str.from_int
    STR_TO_REAL, // str.to_real
    STR_FROM_REAL, // str.from_real
    STR_TO_CODE, // str.to_code
    STR_FROM_CODE, // str.from_code
    STR_IS_DIGIT, // str.is_digit
    STR_TO_RE, // str.to_re
    STR_IN_RE, // str.in_re
    RE_NONE, // re.none
    RE_ALL, // re.all
    RE_ALLCHAR, // re.allchar
    RE_CONCAT, // re.++
    RE_UNION, // re.union
    RE_INTER, // re.inter
    RE_STAR, // re.*
    RE_PLUS, // re.+
    RE_OPT, // re.opt
    RE_RANGE, // re.range
    RE_COMP, // re.comp
    RE_DIFF, // re.diff
    RE_LOOP, // re.loop
    RE_POW, // re.^
    // Addition string operations
    STR_TO_UPPER, 
    STR_TO_LOWER, 
    STR_REV,
};

enum class TermTheory {
    Core,
    Bool,
    Arith,
    String,
    Unknown,
};

[[nodiscard]] std::string_view term_theory_to_string(TermTheory theory);

class Term;

[[nodiscard]] Kind kind_from_symbol(std::string_view op);
[[nodiscard]] Kind resolve_application_kind(std::string_view op, Kind hint = Kind::Apply);
constexpr bool kind_is_application(Kind kind) {
    return kind != Kind::Symbol && kind != Kind::Literal;
}

enum class LogicOp {
    And,
    Or,
    Not,
    Xor,
    Ite,
    Eq,
};

[[nodiscard]] std::string_view logic_op_symbol(LogicOp op);
[[nodiscard]] bool term_is_and(Term term);
[[nodiscard]] bool term_is_or(Term term);
[[nodiscard]] bool term_is_not(Term term);
[[nodiscard]] bool term_is_xor(Term term);
[[nodiscard]] bool term_is_ite(Term term);
[[nodiscard]] bool term_is_equal(Term term);

class Term {
public:
    constexpr Term() = default;
    explicit constexpr Term(TermId id, const void* context = nullptr) : id_(id), context_(context) {}

    [[nodiscard]] constexpr bool valid() const { return id_ != kInvalidTermId; }
    [[nodiscard]] constexpr TermId id() const { return id_; }
    [[nodiscard]] constexpr const void* context() const { return context_; }

    friend constexpr bool operator==(Term lhs, Term rhs) {
        return lhs.id_ == rhs.id_ && lhs.context_ == rhs.context_;
    }
    friend constexpr bool operator<(Term lhs, Term rhs) {
        return lhs.id_<rhs.id_;
    }
    friend constexpr bool operator!=(Term lhs, Term rhs) {
        return !(lhs == rhs);
    }
    
private:
    TermId id_{kInvalidTermId};
    const void* context_{nullptr};
};

struct LiteralInfo {
    Sort sort{};
    core::types::SortId sort_id{core::types::kInvalidSortId};
    bool has_sort{false};
    bool has_string_value{false};
    bool bool_value{false};
    utils::mstring string_value{};
    std::string text;
};

struct TermView {
    Kind kind{Kind::Symbol};
    std::string symbol;
    std::vector<Term> children;
    bool commutative{false};
    core::types::SortId sort{core::types::kInvalidSortId};
    bool has_sort{false};
    Sort sort_descriptor{};
    LiteralInfo literal;
};

[[nodiscard]] Term make_term(TermId id, const void* context = nullptr);
[[nodiscard]] TermView describe_term(Term term);
[[nodiscard]] Kind term_kind(Term term);
[[nodiscard]] Sort term_sort(Term term);
[[nodiscard]] bool term_is_bool(Term term);
[[nodiscard]] bool term_is_int(Term term);
[[nodiscard]] bool term_is_real(Term term);
[[nodiscard]] bool term_is_string(Term term);
[[nodiscard]] bool term_is_reglan(Term term);
[[nodiscard]] std::string term_symbol(Term term);
[[nodiscard]] std::vector<Term> term_children(Term term);
[[nodiscard]] std::size_t term_reference_count(Term term);

[[nodiscard]] bool term_is_literal(Term term);
[[nodiscard]] bool term_is_variable(Term term);
[[nodiscard]] bool term_is_literal_of_sort(Term term, core::types::SortId sort_id);
[[nodiscard]] bool term_is_bool_literal(Term term);
[[nodiscard]] bool term_is_string_literal(Term term);
[[nodiscard]] bool term_is_reglan_literal(Term term);
[[nodiscard]] bool term_is_int_literal(Term term);
[[nodiscard]] bool term_is_real_literal(Term term);
[[nodiscard]] Sort term_literal_sort(Term term);
[[nodiscard]] bool term_bool_value(Term term);
[[nodiscard]] std::string_view term_literal_text(Term term);
[[nodiscard]] utils::mstring term_string_value(Term term);
[[nodiscard]] std::int64_t term_int_value(Term term);
[[nodiscard]] double term_real_value(Term term);
[[nodiscard]] std::string literal_to_string(Term term);
[[nodiscard]] std::string term_to_string(Term term);
[[nodiscard]] TermTheory term_theory(Term term);


} // namespace mocha

// Hash specialization for Term to support std::unordered_map
namespace std {
    template<>
    struct hash<mocha::Term> {
        std::size_t operator()(const mocha::Term& term) const noexcept {
            // Hash based on TermId and context pointer
            std::size_t h1 = std::hash<mocha::TermId>{}(term.id());
            std::size_t h2 = std::hash<const void*>{}(term.context());
            // Combine hashes
            return h1 ^ (h2 << 1);
        }
    };
    
    // Hash specialization for TermTheory to support std::unordered_map
    template<>
    struct hash<mocha::TermTheory> {
        std::size_t operator()(mocha::TermTheory theory) const noexcept {
            return static_cast<std::size_t>(theory);
        }
    };
} // namespace std
