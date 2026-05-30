#pragma once

#include <functional>
#include <vector>

#include "mocha/api/solver.h"
#include "smtlib_parser.h"

namespace mocha::parsing {

using CheckSatHandler = std::function<void(bool result)>;

void dispatch(const std::vector<Command>& commands,
              mocha::Solver& solver,
              CheckSatHandler check_sat_handler = {},
              bool execute_check_sat = true);

} // namespace mocha::parsing
