#include <cstdint>

namespace mocha::utils {

std::uint64_t stats_counter() {
    static std::uint64_t counter = 0;
    return ++counter;
}

} // namespace mocha::utils
