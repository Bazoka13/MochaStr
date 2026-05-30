#include "command_dispatcher.h"

#include <stdexcept>
#include <string_view>

#include "mocha/utils/parsing.h"

namespace mocha::parsing {

namespace {

std::size_t parse_count(std::string_view value, std::size_t fallback) {
    return mocha::utils::parsing::parse_size_with_fallback(value, fallback);
}

} // namespace

void dispatch(const std::vector<Command>& commands,
              mocha::Solver& solver,
              CheckSatHandler check_sat_handler,
              bool execute_check_sat) {
    for (const auto& command : commands) {
        switch (command.kind) {
        case CommandKind::Assert:
            for (const auto& term : command.terms) {
                if (term.valid()) {
                    solver.assert_term(term);
                }
            }
            break;
        case CommandKind::Push: {
            auto count = command.symbols.empty() ? 1 : parse_count(command.symbols.front(), 1);
            for (std::size_t i = 0; i < count; ++i) {
                solver.push();
            }
            break;
        }
        case CommandKind::Pop: {
            auto count = command.symbols.empty() ? 1 : parse_count(command.symbols.front(), 1);
            solver.pop(count);
            break;
        }
        case CommandKind::CheckSat: {
            if (!execute_check_sat) {
                break;
            }
            bool first = false;
            bool result = solver.check_sat(first);
            if (check_sat_handler) {
                check_sat_handler(result);
            }
            break;
        }
        case CommandKind::GetValue:
            solver.get_value(command.terms);
            break;
        case CommandKind::DeclareFun: {
            if (!command.fun_symbol.empty() && command.fun_range_sort) {
                solver.declare_fun(command.fun_symbol,
                                   command.fun_domain_sorts,
                                   *command.fun_range_sort);
            }
            break;
        }
        case CommandKind::DeclareConst: {
            if (!command.const_symbol.empty() && command.const_sort) {
                solver.declare_const(command.const_symbol, *command.const_sort);
            }
            break;
        }
        case CommandKind::DeclareSort: {
            if (!command.sort_symbol.empty() && command.has_sort_arity) {
                solver.declare_sort(command.sort_symbol, command.sort_arity);
            }
            break;
        }
        case CommandKind::SetInfo: {
            if (command.has_attribute) {
                solver.set_info(command.attribute_key, command.attribute_value);
            }
            break;
        }
        case CommandKind::SetOption: {
            try {
                if (command.has_option && command.option_value == "true") {
                    solver.set_option(command.option_key, true);
                } else if (command.has_option && command.option_value == "false") {
                    solver.set_option(command.option_key, false);
                }
            } catch (const std::invalid_argument&) {
                // SMT-LIB allows standard/frontend options that the core solver may not own.
            }
            break;
        }
        case CommandKind::DefineFun: {
            if (command.has_define_fun) {
                solver.define_fun(command.define_fun_symbol,
                                   command.define_fun_params,
                                   command.define_fun_return_sort,
                                   command.define_fun_body);
            }
            break;
        }
        case CommandKind::Exit:
            return;
        default:
            break;
        }
    }
}

} // namespace mocha::parsing
