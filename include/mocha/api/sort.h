#pragma once

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

namespace mocha {

class Sort {
public:
    Sort() = default;
    explicit Sort(std::string symbol) : symbol_(std::move(symbol)) {}
    Sort(std::string symbol, std::vector<Sort> arguments, std::vector<std::uint32_t> indices = {})
        : symbol_(std::move(symbol)), arguments_(std::move(arguments)), indices_(std::move(indices)) {}

    [[nodiscard]] bool valid() const noexcept { return !symbol_.empty(); }
    [[nodiscard]] const std::string& symbol() const noexcept { return symbol_; }
    [[nodiscard]] const std::vector<Sort>& arguments() const noexcept { return arguments_; }
    [[nodiscard]] const std::vector<std::uint32_t>& indices() const noexcept { return indices_; }

    friend bool operator==(const Sort& lhs, const Sort& rhs) noexcept {
        return lhs.symbol_ == rhs.symbol_ && lhs.arguments_ == rhs.arguments_ &&
               lhs.indices_ == rhs.indices_;
    }

private:
    std::string symbol_;
    std::vector<Sort> arguments_;
    std::vector<std::uint32_t> indices_;
};

} // namespace mocha
