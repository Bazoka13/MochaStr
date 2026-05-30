#pragma once

#include <string_view>

namespace mocha::core::constants {

// Common sort names used throughout the codebase
constexpr std::string_view kBoolSort = "Bool";
constexpr std::string_view kIntSort = "Int";
constexpr std::string_view kRealSort = "Real";
constexpr std::string_view kStringSort = "String";

// Common boolean literal values
constexpr std::string_view kTrueLiteral = "true";
constexpr std::string_view kFalseLiteral = "false";

} // namespace mocha::core::constants
