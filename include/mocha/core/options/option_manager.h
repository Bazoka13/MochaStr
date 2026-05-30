#pragma once

#include <string>
#include <string_view>
#include <unordered_map>

namespace mocha::core::options {

class OptionManager {
public:
    void register_bool(std::string name, bool default_value);
    void set_bool(std::string_view name, bool value);
    bool bool_value(std::string_view name) const;

private:
    struct OptionValue {
        bool bool_value{false};
        bool is_bool{true};
    };

    std::unordered_map<std::string, OptionValue> options_;
};

} // namespace mocha::core::options
