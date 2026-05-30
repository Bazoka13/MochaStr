#include "lexer.h"

#include <cctype>
#include <iostream>

namespace mocha::parsing {

namespace {

class LexerImpl {
public:
    LexerImpl(std::string_view input, std::vector<ParseError>& errors)
        : input_(input), errors_(errors) {}

    std::vector<Token> run() {
        std::vector<Token> tokens;
        Token token;
        do {
            token = next_token();
            tokens.push_back(token);
        } while (token.kind != TokenKind::End);
        return tokens;
    }

private:
    [[nodiscard]] bool at_end() const noexcept { return cursor_ >= input_.size(); }

    char advance() {
        char ch = input_[cursor_++];
        if (ch == '\n') {
            ++line_;
            column_ = 1;
        } else {
            ++column_;
        }
        return ch;
    }

    char peek() const noexcept {
        if (at_end()) {
            return '\0';
        }
        return input_[cursor_];
    }

    char peek_next() const noexcept {
        if (cursor_ + 1 >= input_.size()) {
            return '\0';
        }
        return input_[cursor_ + 1];
    }

    void skip_whitespace() {
        for (;;) {
            if (at_end()) {
                return;
            }
            char ch = peek();
            if (std::isspace(static_cast<unsigned char>(ch))) {
                advance();
                continue;
            }
            if (ch == ';') {
                while (!at_end() && peek() != '\n') {
                    advance();
                }
                continue;
            }
            break;
        }
    }

    Token make_token(TokenKind kind, std::string lexeme, std::size_t line, std::size_t column) const {
        return Token{kind, std::move(lexeme), line, column};
    }

    Token next_token() {
        skip_whitespace();
        if (at_end()) {
            return make_token(TokenKind::End, "", line_, column_);
        }

        std::size_t token_line = line_;
        std::size_t token_column = column_;
        char ch = advance();
        switch (ch) {
        case '(':
            return make_token(TokenKind::LParen, "(", token_line, token_column);
        case ')':
            return make_token(TokenKind::RParen, ")", token_line, token_column);
        case '|':
            return lex_quoted_symbol(token_line, token_column);
        case '"':
            return lex_string(token_line, token_column);
        default:
            if (std::isdigit(static_cast<unsigned char>(ch)) ||
                ((ch == '-' || ch == '+') && std::isdigit(static_cast<unsigned char>(peek())))) {
                return lex_numeral(ch, token_line, token_column);
            }
            return lex_symbol(ch, token_line, token_column);
        }
    }

    Token lex_string(std::size_t line, std::size_t column) {
        std::string value;
        while (!at_end()) {
            char ch = advance();
            if (ch == '"') {
                // In SMT-LIB v2.7, the only escape inside a string is a doubled quote ("")
                // which represents a literal quote character.
                if (!at_end() && peek() == '"') {
                    advance(); // consume the second quote
                    value.push_back('"');
                    continue;
                }
                return make_token(TokenKind::String, value, line, column);
            }
            value.push_back(ch);
        }
        
        errors_.push_back(ParseError{line, column, "Unterminated string literal"});
        return make_token(TokenKind::String, value, line, column);
    }

    Token lex_numeral(char first, std::size_t line, std::size_t column) {
        std::string value;
        value.push_back(first);
        bool has_dot = false;
        while (!at_end()) {
            char ch = peek();
            if (std::isdigit(static_cast<unsigned char>(ch))) {
                value.push_back(advance());
                continue;
            }
            if (ch == '.' && !has_dot) {
                has_dot = true;
                value.push_back(advance());
                continue;
            }
            break;
        }
        auto kind = has_dot ? TokenKind::Decimal : TokenKind::Numeral;
        return make_token(kind, value, line, column);
    }

    Token lex_quoted_symbol(std::size_t line, std::size_t column) {
        std::string value;
        while (!at_end()) {
            char ch = advance();
            if (ch == '|') {
                return make_token(TokenKind::Symbol, value, line, column);
            }
            value.push_back(ch);
        }
        errors_.push_back(ParseError{line, column, "Unterminated quoted symbol"});
        return make_token(TokenKind::Symbol, value, line, column);
    }

    Token lex_symbol(char first, std::size_t line, std::size_t column) {
        std::string value;
        value.push_back(first);
        while (!at_end()) {
            char ch = peek();
            if (std::isspace(static_cast<unsigned char>(ch)) || ch == '(' || ch == ')') {
                break;
            }
            value.push_back(advance());
        }
        return make_token(TokenKind::Symbol, value, line, column);
    }

    std::string_view input_;
    std::vector<ParseError>& errors_;
    std::size_t cursor_{0};
    std::size_t line_{1};
    std::size_t column_{1};
};

} // namespace

std::vector<Token> lex(std::string_view input, std::vector<ParseError>& errors) {
    LexerImpl lexer(input, errors);
    return lexer.run();
}

} // namespace mocha::parsing
