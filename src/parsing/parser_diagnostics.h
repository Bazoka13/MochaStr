#pragma once

#include <cstddef>
#include <string>

namespace mocha::parsing {

struct ParseError {
    std::size_t line{0};
    std::size_t column{0};
    std::string message;
};

std::string format_error(const ParseError& error);

} // namespace mocha::parsing
