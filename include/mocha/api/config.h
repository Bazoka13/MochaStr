#pragma once

#include <cstdint>
#include <string>

namespace mocha {

struct SolverConfig {
    std::string strategy_name{"default"};
    std::uint32_t seed{0};
    bool enable_logging{false};
};

} // namespace mocha
