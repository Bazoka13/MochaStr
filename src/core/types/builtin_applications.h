#pragma once

#include <optional>

#include "core/types/type_system.h"
#include "mocha/api/term.h"

namespace mocha::core::types {

class SortManager;

// Registers builtin application result sorts for the SMT-LIB Core/Bool set.
void register_core_builtin_applications(SortManager& manager);
// Registers Arith builtin application result sorts (Int/Real fragment).
void register_arith_builtin_applications(SortManager& manager);
// Registers string/regex builtin application result sorts.
void register_string_builtin_applications(SortManager& manager);
// Registers all builtin applications across supported logics.
void register_builtin_applications(SortManager& manager);

// Looks up the predefined result sort for a builtin application kind.
std::optional<SortId> lookup_builtin_application_sort(mocha::Kind kind);

} // namespace mocha::core::types
