#pragma once

#include <string>
#include <string_view>
#include <vector>

#include "parser_diagnostics.h"

namespace mocha::parsing {

enum class TokenKind {
    LParen,
    RParen,
    Symbol,
    Numeral,
    Decimal,
    String,
    End,
};

struct Token {
    TokenKind kind{TokenKind::End};
    std::string lexeme;
    std::size_t line{0};
    std::size_t column{0};
};

std::vector<Token> lex(std::string_view input, std::vector<ParseError>& errors);

} // namespace mocha::parsing
