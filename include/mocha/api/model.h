#pragma once

#include <string>
#include <unordered_map>

namespace mocha {

class Model {
public:
    bool is_consistent() const noexcept { return consistent_; }
    void set_value(std::string symbol, std::string value);
    const std::unordered_map<std::string, std::string>& assignments() const noexcept { return assignments_; }

private:
    bool consistent_{true};
    std::unordered_map<std::string, std::string> assignments_;
};

} // namespace mocha
