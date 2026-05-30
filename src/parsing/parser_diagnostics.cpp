#include "parser_diagnostics.h"

#include <sstream>

namespace mocha::parsing {

std::string format_error(const ParseError& error) {
    std::ostringstream oss;
    oss << "Line " << error.line << ", Column " << error.column << ": " << error.message;
    return oss.str();
}

} // namespace mocha::parsing
