#pragma once

#include <functional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "mocha/api/term.h"

namespace mocha::preprocessing {

struct FunctionDefinition {
    std::string name;
    mocha::Term body;
    std::vector<mocha::TermId> placeholders;
};

struct TransparentStringHash {
    using is_transparent = void;
    std::size_t operator()(std::string_view value) const noexcept {
        return std::hash<std::string_view>{}(value);
    }
};

struct TransparentStringEqual {
    using is_transparent = void;
    bool operator()(std::string_view lhs, std::string_view rhs) const noexcept {
        return lhs == rhs;
    }
};

using FunctionDefinitionMap =
    std::unordered_map<std::string, FunctionDefinition, TransparentStringHash, TransparentStringEqual>;

} // namespace mocha::preprocessing::rewriter
