#include <random>

namespace mocha::utils {

std::mt19937& rng() {
    static std::mt19937 gen{0};
    return gen;
}

} // namespace mocha::utils
