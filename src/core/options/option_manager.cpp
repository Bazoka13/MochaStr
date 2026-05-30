#include "mocha/core/options/option_manager.h"

#include <stdexcept>

namespace mocha::core::options {

void OptionManager::register_bool(std::string name, bool default_value) {
    options_[std::move(name)] = OptionValue{.bool_value = default_value, .is_bool = true};
}

void OptionManager::set_bool(std::string_view name, bool value) {
    auto it = options_.find(std::string{name});
    if (it == options_.end() || !it->second.is_bool) {
        throw std::invalid_argument("Unknown boolean option: " + std::string{name});
    }
    it->second.bool_value = value;
}

bool OptionManager::bool_value(std::string_view name) const {
    auto it = options_.find(std::string{name});
    if (it == options_.end() || !it->second.is_bool) {
        throw std::invalid_argument("Unknown boolean option: " + std::string{name});
    }
    return it->second.bool_value;
}

} // namespace mocha::core::options
