#include "core/types/builtin_applications.h"

#include <unordered_map>

namespace {

using mocha::Kind;
using mocha::core::types::SortId;
using mocha::core::types::kBoolSortId;
using mocha::core::types::kIntSortId;
using mocha::core::types::kRealSortId;
using mocha::core::types::kStringSortId;
using mocha::core::types::kRegLanSortId;

struct BuiltinApplicationRegistry {
    std::unordered_map<Kind, SortId> result_sorts{};
};

BuiltinApplicationRegistry& registry() {
    static BuiltinApplicationRegistry instance{};
    return instance;
}

void register_application_sort(Kind kind, SortId sort) {
    registry().result_sorts.insert_or_assign(kind, sort);
}

} // namespace

namespace mocha::core::types {

void register_core_builtin_applications(SortManager&) {
    register_application_sort(Kind::EQ, kBoolSortId);
    register_application_sort(Kind::DISTINCT, kBoolSortId);
    register_application_sort(Kind::XOR, kBoolSortId);
    register_application_sort(Kind::OR, kBoolSortId);
    register_application_sort(Kind::AND, kBoolSortId);
    register_application_sort(Kind::NOT, kBoolSortId);
}

void register_arith_builtin_applications(SortManager&) {
    register_application_sort(Kind::ADD, kIntSortId);
    register_application_sort(Kind::SUB, kIntSortId);
    register_application_sort(Kind::NEG, kIntSortId);
    register_application_sort(Kind::MUL, kIntSortId);
    register_application_sort(Kind::DIV, kRealSortId);
    register_application_sort(Kind::INT_DIV, kIntSortId);
    register_application_sort(Kind::MOD, kIntSortId);
    register_application_sort(Kind::ABS, kIntSortId);
    register_application_sort(Kind::LT, kBoolSortId);
    register_application_sort(Kind::LEQ, kBoolSortId);
    register_application_sort(Kind::GT, kBoolSortId);
    register_application_sort(Kind::GEQ, kBoolSortId);
}

void register_string_builtin_applications(SortManager&) {
    register_application_sort(Kind::STR_CONCAT, kStringSortId);
    register_application_sort(Kind::STR_LENGTH, kIntSortId);
    register_application_sort(Kind::STR_LT, kBoolSortId);
    register_application_sort(Kind::STR_LEQ, kBoolSortId);
    register_application_sort(Kind::STR_SUBSTR, kStringSortId);
    register_application_sort(Kind::STR_AT, kStringSortId);
    register_application_sort(Kind::STR_PREFIXOF, kBoolSortId);
    register_application_sort(Kind::STR_SUFFIXOF, kBoolSortId);
    register_application_sort(Kind::STR_CONTAINS, kBoolSortId);
    register_application_sort(Kind::STR_INDEXOF, kIntSortId);
    register_application_sort(Kind::STR_REP, kStringSortId);
    register_application_sort(Kind::STR_REP_ALL, kStringSortId);
    register_application_sort(Kind::STR_REP_RE, kStringSortId);
    register_application_sort(Kind::STR_REP_RE_ALL, kStringSortId);
    register_application_sort(Kind::STR_TO_INT, kIntSortId);
    register_application_sort(Kind::STR_FROM_INT, kStringSortId);
    register_application_sort(Kind::STR_TO_REAL, kRealSortId);
    register_application_sort(Kind::STR_FROM_REAL, kStringSortId);
    register_application_sort(Kind::STR_TO_CODE, kIntSortId);
    register_application_sort(Kind::STR_FROM_CODE, kStringSortId);
    register_application_sort(Kind::STR_IS_DIGIT, kBoolSortId);
    register_application_sort(Kind::STR_TO_RE, kRegLanSortId);
    register_application_sort(Kind::STR_IN_RE, kBoolSortId);
    register_application_sort(Kind::RE_NONE, kRegLanSortId);
    register_application_sort(Kind::RE_ALL, kRegLanSortId);
    register_application_sort(Kind::RE_ALLCHAR, kRegLanSortId);
    register_application_sort(Kind::RE_CONCAT, kRegLanSortId);
    register_application_sort(Kind::RE_UNION, kRegLanSortId);
    register_application_sort(Kind::RE_INTER, kRegLanSortId);
    register_application_sort(Kind::RE_STAR, kRegLanSortId);
    register_application_sort(Kind::RE_PLUS, kRegLanSortId);
    register_application_sort(Kind::RE_OPT, kRegLanSortId);
    register_application_sort(Kind::RE_RANGE, kRegLanSortId);
    register_application_sort(Kind::RE_COMP, kRegLanSortId);
    register_application_sort(Kind::RE_DIFF, kRegLanSortId);
    register_application_sort(Kind::RE_LOOP, kRegLanSortId);
    register_application_sort(Kind::RE_POW, kRegLanSortId);
    register_application_sort(Kind::STR_TO_UPPER, kStringSortId);
    register_application_sort(Kind::STR_TO_LOWER, kStringSortId);
    register_application_sort(Kind::STR_REV, kStringSortId);
}

void register_builtin_applications(SortManager& manager) {
    registry().result_sorts.clear();
    register_core_builtin_applications(manager);
    register_arith_builtin_applications(manager);
    register_string_builtin_applications(manager);
}

std::optional<SortId> lookup_builtin_application_sort(Kind kind) {
    const auto& table = registry().result_sorts;
    if (auto it = table.find(kind); it != table.end()) {
        return it->second;
    }
    return std::nullopt;
}

} // namespace mocha::core::types
