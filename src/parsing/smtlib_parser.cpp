#include "smtlib_parser.h"

#include <iostream>
#include <algorithm>
#include <optional>
#include <stdexcept>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>

#include "lexer.h"
#include "mocha/utils/parsing.h"

namespace mocha::parsing {

namespace {

bool is_commutative_symbol(std::string_view symbol) {
    static const std::unordered_set<std::string_view> commutative_ops = {
        "+", "*", "=", "and", "or"
    };
    return commutative_ops.contains(symbol);
}

CommandKind classify_command(std::string_view name) {
    static const std::unordered_map<std::string_view, CommandKind> command_map = {
        {"set-logic", CommandKind::SetLogic},
        {"declare-fun", CommandKind::DeclareFun},
        {"set-info", CommandKind::SetInfo},
        {"set-option", CommandKind::SetOption},
        {"define-fun", CommandKind::DefineFun},
        {"declare-const", CommandKind::DeclareConst},
        {"declare-sort", CommandKind::DeclareSort},
        {"assert", CommandKind::Assert},
        {"push", CommandKind::Push},
        {"pop", CommandKind::Pop},
        {"get-value", CommandKind::GetValue},
        {"check-sat", CommandKind::CheckSat},
        {"exit", CommandKind::Exit}
    };
    
    if (auto it = command_map.find(name); it != command_map.end()) {
        return it->second;
    }
    return CommandKind::Unknown;
}

mocha::Sort make_sort(std::string_view symbol) {
    return mocha::Sort(std::string{symbol});
}

using Kind = mocha::Kind;

struct ParsedIdentifier {
    std::string symbol;
    std::vector<std::uint32_t> indices;
};

struct ApplicationIdentifier {
    ParsedIdentifier identifier;
    std::string text;
    Token token;
};

class ParserImpl {
public:
    ParserImpl(std::vector<Token> tokens, mocha::Solver& solver, std::vector<ParseError>& errors)
        : tokens_(std::move(tokens)), solver_(solver), errors_(errors) {}

    struct MacroParameter {
        mocha::FunctionParameter signature;
        mocha::Term placeholder;
    };

    struct MacroDefinition {
        std::string name;
        std::vector<MacroParameter> parameters;
        mocha::Sort return_sort;
        mocha::Term body;
    };

    std::vector<Command> parse_commands() {
        std::vector<Command> commands;
        while (!at_end()) {
            if (check(TokenKind::End)) {
                break;
            }
            auto command = parse_command();
            // for(auto i:command.terms){
            //     std::cout<<i<<"\n";
            // }
            if (command.kind != CommandKind::Unknown) {
                commands.push_back(std::move(command));
            } else {
                synchronize();
            }
        }
        return commands;
    }

private:
    bool at_end() const { return peek().kind == TokenKind::End; }

    const Token& peek() const { return tokens_[current_]; }

    const Token& previous() const { return tokens_[current_ - 1]; }

    bool check(TokenKind kind) const {
        if (at_end()) {
            return false;
        }
        return peek().kind == kind;
    }

    const Token& advance() {
        if (!at_end()) {
            ++current_;
        }
        return previous();
    }

    bool match(TokenKind kind) {
        if (check(kind)) {
            advance();
            return true;
        }
        return false;
    }

    Command parse_command() {
        Command command;
        if (!match(TokenKind::LParen)) {
            report(peek(), "Expected '(' to start SMT-LIB command");
            return command;
        }

        if (!check(TokenKind::Symbol)) {
            report(peek(), "Expected command keyword");
            return command;
        }
        auto keyword = advance();
        command.identifier = keyword.lexeme;
        command.kind = classify_command(keyword.lexeme);

        switch (command.kind) {
        case CommandKind::SetLogic:
            parse_set_logic(command);
            break;
        case CommandKind::SetInfo:
            parse_set_info(command);
            break;
        case CommandKind::SetOption:
            parse_set_option(command);
            break;
        case CommandKind::DefineFun:
            parse_define_fun(command);
            break;
        case CommandKind::DeclareFun:
            parse_declare_fun(command);
            break;
        case CommandKind::DeclareConst:
            parse_declare_const(command);
            break;
        case CommandKind::DeclareSort:
            parse_declare_sort(command);
            break;
        case CommandKind::Assert:
            parse_assert(command);
            break;
        case CommandKind::Push:
        case CommandKind::Pop:
            parse_push_pop(command);
            break;
        case CommandKind::GetValue:
            parse_get_value(command);
            break;
        case CommandKind::CheckSat:
        case CommandKind::Exit:
            break;
        case CommandKind::Unknown:
            report(keyword, "Unknown command: " + keyword.lexeme);
            break;
        }

        if (!match(TokenKind::RParen)) {
            report(peek(), "Expected ')' to close command");
            synchronize();
        }
        return command;
    }

    void parse_set_logic(Command& command) {
        if (!check(TokenKind::Symbol)) {
            report(peek(), "Expected logic identifier");
            return;
        }
        auto token = advance();
        command.symbols.push_back(token.lexeme);
    }

    void parse_declare_fun(Command& command) {
        auto name = consume(TokenKind::Symbol, "Expected function name after declare-fun");
        command.fun_symbol = name.lexeme;
        command.identifier = command.fun_symbol;

        consume(TokenKind::LParen, "Expected '(' before parameter sort list");
        while (!check(TokenKind::RParen) && !at_end()) {
            auto sort = parse_sort_descriptor();
            if (sort) {
                command.fun_domain_sorts.push_back(std::move(*sort));
            } else {
                synchronize_until_rparen();
                break;
            }
        }
        consume(TokenKind::RParen, "Expected ')' after parameter sorts");

        auto range = parse_sort_descriptor();
        if (range) {
            command.fun_range_sort = std::move(range);
        }
    }

    // Parses (declare-const <symbol> <sort>) and records the name/sort.
    void parse_declare_const(Command& command) {
        auto name = consume(TokenKind::Symbol, "Expected symbol name after declare-const");
        command.const_symbol = name.lexeme;
        command.identifier = command.const_symbol;

        auto sort = parse_sort_descriptor();
        if (sort) {
            command.const_sort = std::move(*sort);
        }
    }

    void parse_declare_sort(Command& command) {
        auto name = consume(TokenKind::Symbol, "Expected sort name after declare-sort");
        command.sort_symbol = name.lexeme;
        command.identifier = command.sort_symbol;
        auto arity_token = consume(TokenKind::Numeral, "Expected arity after declare-sort");
        if (auto arity = parse_index(arity_token)) {
            command.sort_arity = *arity;
            command.has_sort_arity = true;
        }
    }

    std::optional<mocha::Sort> parse_sort_descriptor() {
        if (match(TokenKind::Symbol)) {
            return mocha::Sort(previous().lexeme);
        }

        if (!match(TokenKind::LParen)) {
            report(peek(), "Expected '(' to start sort expression");
            return std::nullopt;
        }

        auto identifier = parse_identifier_atom();
        if (!identifier) {
            synchronize_until_rparen();
            return std::nullopt;
        }

        std::vector<mocha::Sort> arguments;
        while (!check(TokenKind::RParen) && !at_end()) {
            auto arg = parse_sort_descriptor();
            if (arg) {
                arguments.push_back(std::move(*arg));
            } else {
                synchronize_until_rparen();
                break;
            }
        }
        consume(TokenKind::RParen, "Expected ')' to close sort expression");

        return mocha::Sort(std::move(identifier->symbol), std::move(arguments), identifier->indices);
    }

    std::optional<ParsedIdentifier> parse_identifier_atom(Token* base_token = nullptr) {
        if (!check(TokenKind::Symbol)) {
            report(peek(), "Expected identifier");
            return std::nullopt;
        }

        ParsedIdentifier identifier;
        auto symbol = advance();
        if (base_token) {
            *base_token = symbol;
        }
        if (symbol.lexeme == "_") {
            auto base = consume(TokenKind::Symbol, "Expected symbol after '_' in identifier");
            if (base_token) {
                *base_token = base;
            }
            identifier.symbol = base.lexeme;
            if (!check(TokenKind::Numeral)) {
                report(peek(), "Expected numeral in indexed identifier");
                return std::nullopt;
            }
            while (check(TokenKind::Numeral)) {
                auto numeral = advance();
                if (auto index = parse_index(numeral)) {
                    identifier.indices.push_back(*index);
                } else {
                    return std::nullopt;
                }
            }
        } else {
            identifier.symbol = symbol.lexeme;
        }
        return identifier;
    }

    std::string format_identifier(const ParsedIdentifier& identifier) {
        if (identifier.indices.empty()) {
            return identifier.symbol;
        }

        std::string text = "(_ " + identifier.symbol;
        for (auto index : identifier.indices) {
            text.push_back(' ');
            text += std::to_string(index);
        }
        text.push_back(')');
        return text;
    }

    std::optional<ApplicationIdentifier> parse_application_identifier() {
        if (check(TokenKind::Symbol)) {
            auto token = advance();
            ParsedIdentifier identifier;
            identifier.symbol = token.lexeme;
            auto text = format_identifier(identifier);
            return ApplicationIdentifier{std::move(identifier), std::move(text), token};
        }

        if (match(TokenKind::LParen)) {
            Token base_token;
            auto identifier = parse_identifier_atom(&base_token);
            if (!identifier) {
                return std::nullopt;
            }
            consume(TokenKind::RParen, "Expected ')' after indexed identifier");
            auto text = format_identifier(*identifier);
            return ApplicationIdentifier{std::move(*identifier), std::move(text), base_token};
        }

        report(peek(), "Expected identifier");
        return std::nullopt;
    }

    std::optional<std::uint32_t> parse_index(const Token& token) {
        auto value = mocha::utils::parsing::parse_unsigned<std::uint32_t>(token.lexeme);
        if (!value) {
            report(token, "Expected unsigned numeral");
        }
        return value;
    }

    void parse_assert(Command& command) {
        auto term = parse_term();
        if (term.valid()) {
            command.terms.push_back(term);
        }
    }

    void parse_get_value(Command& command) {
        if (!match(TokenKind::LParen)) {
            report(peek(), "Expected '(' to start term list in get-value");
            return;
        }

        bool saw_term = false;
        while (!check(TokenKind::RParen) && !at_end()) {
            auto term = parse_term();
            saw_term = true;
            if (term.valid()) {
                command.terms.push_back(term);
            }
        }

        if (!saw_term) {
            report(peek(), "get-value requires at least one term");
        }

        consume(TokenKind::RParen, "Expected ')' after get-value term list");
    }

    void parse_push_pop(Command& command) {
        if (check(TokenKind::Numeral)) {
            command.symbols.push_back(advance().lexeme);
        }
    }

    void parse_set_info(Command& command) {
        auto key = consume(TokenKind::Symbol, "Expected attribute keyword after set-info");
        command.attribute_key = key.lexeme;
        command.has_attribute = true;

        if (check(TokenKind::String) || check(TokenKind::Numeral) || check(TokenKind::Decimal) ||
            check(TokenKind::Symbol)) {
            command.attribute_value = advance().lexeme;
        } else {
            command.attribute_value.clear();
        }
    }

    std::optional<std::string> parse_s_expr_text() {
        if (match(TokenKind::LParen)) {
            std::string text = "(";
            bool first = true;
            while (!check(TokenKind::RParen) && !at_end()) {
                auto child = parse_s_expr_text();
                if (!child) {
                    synchronize_until_rparen();
                    return std::nullopt;
                }
                if (!first) {
                    text.push_back(' ');
                }
                first = false;
                text += *child;
            }
            consume(TokenKind::RParen, "Expected ')' to close option value");
            text.push_back(')');
            return text;
        }

        if (check(TokenKind::Symbol) || check(TokenKind::Numeral) || check(TokenKind::Decimal) ||
            check(TokenKind::String)) {
            return advance().lexeme;
        }

        report(peek(), "Expected symbolic expression as option value");
        return std::nullopt;
    }

    void parse_set_option(Command& command) {
        auto key = consume(TokenKind::Symbol, "Expected option keyword after set-option");
        if (key.lexeme.empty() || key.lexeme.front() != ':') {
            report(key, "Expected SMT-LIB option keyword starting with ':'");
            command.option_key = key.lexeme;
        } else {
            command.option_key = key.lexeme.substr(1);
        }

        if (check(TokenKind::RParen) || at_end()) {
            report(peek(), "Expected option value after set-option keyword");
            return;
        }

        auto value = parse_s_expr_text();
        if (value) {
            command.option_value = std::move(*value);
            command.has_option = true;
        }
    }

    void push_bindings(const std::vector<std::pair<std::string, mocha::Term>>& bindings) {
        std::unordered_map<std::string, mocha::Term> scope;
        for (const auto& entry : bindings) {
            scope.emplace(entry.first, entry.second);
        }
        binding_stack_.push_back(std::move(scope));
    }

    void pop_bindings() {
        if (!binding_stack_.empty()) {
            binding_stack_.pop_back();
        }
    }

    std::optional<mocha::Term> lookup_binding(std::string_view name) const {
        for (auto it = binding_stack_.rbegin(); it != binding_stack_.rend(); ++it) {
            auto found = it->find(std::string{name});
            if (found != it->end()) {
                return found->second;
            }
        }
        return std::nullopt;
    }

    const MacroDefinition* find_macro(std::string_view name) const {
        if (auto it = macros_.find(std::string{name}); it != macros_.end()) {
            return &it->second;
        }
        return nullptr;
    }

    [[maybe_unused]] mocha::Term instantiate_macro(const MacroDefinition& definition,
                                                   const std::vector<mocha::Term>& args) {
        if (definition.parameters.size() != args.size()) {
            throw std::invalid_argument("Arity mismatch for macro '" + definition.name + "'");
        }
        std::unordered_map<mocha::TermId, mocha::Term> substitution;
        for (std::size_t i = 0; i < args.size(); ++i) {
            substitution.emplace(definition.parameters[i].placeholder.id(), args[i]);
        }
        std::unordered_map<mocha::TermId, mocha::Term> memo;
        return clone_with_subst(definition.body, substitution, memo);
    }

    [[maybe_unused]] mocha::Term clone_with_subst(
        mocha::Term term,
        const std::unordered_map<mocha::TermId, mocha::Term>& subst,
        std::unordered_map<mocha::TermId, mocha::Term>& memo) {
        if (auto it = subst.find(term.id()); it != subst.end()) {
            return it->second;
        }
        if (auto it = memo.find(term.id()); it != memo.end()) {
            return it->second;
        }

        auto view = mocha::describe_term(term);
        mocha::Term cloned;
        switch (view.kind) {
        case mocha::Kind::Symbol:
            cloned = solver_.make_symbol(view.symbol);
            break;
        case mocha::Kind::Literal: {
            cloned = solver_.make_literal(view.literal.text, view.literal.sort);
            break;
        }
        default: {
            if (!mocha::kind_is_application(view.kind)) {
                break;
            }
            std::vector<mocha::Term> new_children;
            new_children.reserve(view.children.size());
            for (const auto& child : view.children) {
                new_children.push_back(clone_with_subst(child, subst, memo));
            }
            cloned = solver_.make_application(view.symbol, new_children, view.commutative, view.kind);
            break;
        }
        }

        memo.emplace(term.id(), cloned);
        return cloned;
    }

    std::optional<Kind> classify_indexed_regex(const ApplicationIdentifier& op,
                                               std::size_t arg_count) {
        auto check_unary = [&](std::string_view name) {
            if (arg_count != 1) {
                report(op.token, std::string{name} + " expects exactly one argument");
            }
        };

        if (op.identifier.symbol == "re.^") {
            if (op.identifier.indices.size() != 1) {
                report(op.token, "re.^ expects exactly one numeral index");
            }
            // check_unary("re.^");
            return Kind::RE_POW;
        }
        if (op.identifier.symbol == "re.loop") {
            if (op.identifier.indices.size() != 2) {
                report(op.token, "re.loop expects exactly two numeral indices");
            }
            // check_unary("re.loop");
            return Kind::RE_LOOP;
        }
        return std::nullopt;
    }

    std::string make_placeholder_symbol(std::string_view fun_name,
                                        std::string_view param_name,
                                        std::size_t index) {
        return "__dfun_" + std::to_string(placeholder_counter_++) + "_" + std::string(fun_name) + "_" +
               std::string(param_name) + "_" + std::to_string(index);
    }

    void parse_define_fun(Command& command) {
        auto name = consume(TokenKind::Symbol, "Expected function name after define-fun");
        command.define_fun_symbol = name.lexeme;
        command.identifier = command.define_fun_symbol;
        command.has_define_fun = true;

        MacroDefinition definition;
        definition.name = command.define_fun_symbol;

        consume(TokenKind::LParen, "Expected '(' before parameter list");
        std::vector<mocha::FunctionParameter> params;
        std::vector<std::pair<std::string, mocha::Term>> bindings;

        while (!check(TokenKind::RParen) && !at_end()) {
            consume(TokenKind::LParen, "Expected '(' to start parameter");
            auto param_name = consume(TokenKind::Symbol, "Expected parameter name");
            auto sort = parse_sort_descriptor();
            consume(TokenKind::RParen, "Expected ')' after parameter declaration");
            if (!sort) {
                synchronize_until_rparen();
                continue;
            }
            mocha::FunctionParameter param{param_name.lexeme, *sort};
            params.push_back(param);

            std::string placeholder_symbol =
                make_placeholder_symbol(definition.name, param.name, params.size());
            auto placeholder = solver_.make_symbol(placeholder_symbol);
            definition.parameters.push_back(MacroParameter{param, placeholder});
            bindings.emplace_back(param.name, placeholder);
        }
        consume(TokenKind::RParen, "Expected ')' after parameter list");

        auto return_sort = parse_sort_descriptor();
        if (!return_sort) {
            report(peek(), "Expected return sort in define-fun");
            return;
        }
        definition.return_sort = *return_sort;

        push_bindings(bindings);
        auto body = parse_term();
        pop_bindings();
        definition.body = body;

        if (macros_.find(definition.name) != macros_.end()) {
            report(name, "Function '" + definition.name + "' already defined");
        } else {
            macros_.emplace(definition.name, definition);
        }

        command.define_fun_params = params;
        command.define_fun_return_sort = definition.return_sort;
        command.define_fun_body = body;
    }

    mocha::Term parse_term() {
        if (match(TokenKind::LParen)) {
            auto op = parse_application_identifier();
            if (!op) {
                synchronize_until_rparen();
                return {};
            }

            if (op->identifier.indices.empty() && op->identifier.symbol == "let") {
                return parse_let_term(op->token);
            }
            std::vector<mocha::Term> args;
            //todo: for now, we add indices as part of args
            for (auto index : op->identifier.indices) {
                //todo: make literal with Int sort
                args.push_back(solver_.make_literal(std::to_string(index), make_sort("Int")));
            }
            while (!check(TokenKind::RParen) && !at_end()) {
                auto arg = parse_term();
                if (arg.valid()) {
                    args.push_back(arg);
                }
            }
            consume(TokenKind::RParen, "Expected ')' to close term");

            if (args.empty() && op->identifier.symbol == "true") {
                return solver_.make_symbol("true", make_sort("Bool"));
            }
            if (args.empty() && op->identifier.symbol == "false") {
                return solver_.make_symbol("false", make_sort("Bool"));
            }
            if (std::any_of(args.begin(), args.end(), [](const mocha::Term& t) { return !t.valid(); })) {
                return {};
            }
            Kind hint = Kind::Apply;
            if (op->identifier.symbol == "-" && args.size() == 1) {
                hint = Kind::NEG;
            }
            if (hint == Kind::Apply) {
                if (auto indexed = classify_indexed_regex(*op, args.size())) {
                    hint = *indexed;
                }
            }
            if (const auto* macro = find_macro(op->identifier.symbol)) {
                if (macro->parameters.size() != args.size()) {
                    report(op->token, "Incorrect number of arguments for defined function " + op->text);
                    return {};
                }
                hint = Kind::DefinedFunc;
            }

            const bool commutative =
                hint == Kind::Apply && is_commutative_symbol(op->identifier.symbol);
            return solver_.make_application(op->text, args, commutative, hint);
        }

        if (match(TokenKind::Symbol)) {
            auto symbol = previous().lexeme;
            if (auto bound = lookup_binding(symbol)) {
                return *bound;
            }
            if (const auto* macro = find_macro(symbol); macro && macro->parameters.empty()) {
                return solver_.make_application(symbol, {}, false, Kind::DefinedFunc);
            }
            return solver_.make_symbol(symbol);
        }
        if (match(TokenKind::String)) {
            return solver_.make_literal(previous().lexeme, make_sort("String"));
        }
        if (match(TokenKind::Numeral)) {
            return solver_.make_literal(previous().lexeme, make_sort("Int"));
        }
        if (match(TokenKind::Decimal)) {
            return solver_.make_literal(previous().lexeme, make_sort("Real"));
        }

        report(peek(), "Unexpected token in term");
        return {};
    }

    mocha::Term parse_let_term(const Token& let_token) {
        if (!match(TokenKind::LParen)) {
            report(peek(), "Expected '(' to start let binding list");
            synchronize_until_rparen();
            return {};
        }

        push_bindings({});
        bool scope_active = true;
        auto pop_scope = [&]() {
            if (scope_active) {
                pop_bindings();
                scope_active = false;
            }
        };

        bool saw_binding = false;

        while (!check(TokenKind::RParen) && !at_end()) {
            if (!match(TokenKind::LParen)) {
                report(peek(), "Expected '(' to start let binding");
                synchronize_until_rparen();
                pop_scope();
                return {};
            }
            saw_binding = true;
            auto name_token = consume(TokenKind::Symbol, "Expected symbol in let binding");
            auto bound_term = parse_term();
            consume(TokenKind::RParen, "Expected ')' after let binding");

            if (bound_term.valid()) {
                auto& scope = binding_stack_.back();
                if (scope.find(name_token.lexeme) != scope.end()) {
                    report(name_token, "Duplicate binding name in let: " + name_token.lexeme);
                } else {
                    scope.emplace(name_token.lexeme, bound_term);
                }
            }
        }

        if (!saw_binding) {
            report(peek(), "Let binding list must contain at least one binding");
        }

        consume(TokenKind::RParen, "Expected ')' after let bindings");

        auto body = parse_term();
        pop_scope();

        if (!match(TokenKind::RParen)) {
            report(peek(), "Expected ')' to close let term");
        }

        return body;
    }

    const Token& consume(TokenKind kind, const char* message) {
        if (check(kind)) {
            return advance();
        }
        report(peek(), message);
        return peek();
    }

    void report(const Token& token, std::string message) {
        errors_.push_back(ParseError{token.line, token.column, std::move(message)});
    }

    void synchronize() {
        while (!at_end()) {
            if (previous().kind == TokenKind::RParen) {
                return;
            }
            switch (peek().kind) {
            case TokenKind::LParen:
                return;
            default:
                advance();
                break;
            }
        }
    }

    void synchronize_until_rparen() {
        while (!at_end() && !check(TokenKind::RParen)) {
            advance();
        }
        if (check(TokenKind::RParen)) {
            advance();
        }
    }

    std::vector<Token> tokens_;
    mocha::Solver& solver_;
    std::vector<ParseError>& errors_;
    std::size_t current_{0};
    std::unordered_map<std::string, MacroDefinition> macros_;
    std::vector<std::unordered_map<std::string, mocha::Term>> binding_stack_;
    std::size_t placeholder_counter_{0};
};

} // namespace

ParseResult parse_smtlib(std::string_view input, mocha::Solver& solver) {
    ParseResult result;
    auto tokens = lex(input, result.errors);
    ParserImpl parser(std::move(tokens), solver, result.errors);
    result.commands = parser.parse_commands();
    return result;
}

} // namespace mocha::parsing
