#pragma once

#include <optional>
#include <string>
#include <string_view>
#include <vector>

#include "mocha/api/solver.h"
#include "mocha/api/sort.h"
#include "parser_diagnostics.h"

namespace mocha::parsing {

enum class CommandKind {
    SetLogic,
    SetInfo,
    SetOption,
    DefineFun,
    DeclareFun,
    DeclareConst,
    DeclareSort,
    Assert,
    Push,
    Pop,
    GetValue,
    CheckSat,
    Exit,
    Unknown,
};

struct Command {
    CommandKind kind{CommandKind::Unknown};
    std::string identifier;
    std::vector<std::string> symbols;
    std::vector<mocha::Term> terms;
    std::string sort_symbol;
    std::size_t sort_arity{0};
    bool has_sort_arity{false};
    std::string fun_symbol;
    std::vector<mocha::Sort> fun_domain_sorts;
    std::optional<mocha::Sort> fun_range_sort;
    std::string const_symbol;
    std::optional<mocha::Sort> const_sort;
    bool has_attribute{false};
    std::string attribute_key;
    std::string attribute_value;
    bool has_option{false};
    std::string option_key;
    std::string option_value;
    bool has_define_fun{false};
    std::string define_fun_symbol;
    std::vector<mocha::FunctionParameter> define_fun_params;
    mocha::Sort define_fun_return_sort;
    mocha::Term define_fun_body;
};

struct ParseResult {
    std::vector<Command> commands;
    std::vector<ParseError> errors;
};

ParseResult parse_smtlib(std::string_view input, mocha::Solver& solver);

} // namespace mocha::parsing
