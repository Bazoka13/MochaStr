#pragma once

#include <charconv>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <system_error>

namespace mocha::utils::parsing {

// Parse a string_view as an unsigned integer
// Returns std::nullopt if parsing fails
template<typename T = std::uint32_t>
std::optional<T> parse_unsigned(std::string_view text) {
    T value = 0;
    const char* begin = text.data();
    const char* end = begin + text.size();
    auto [ptr, ec] = std::from_chars(begin, end, value);
    if (ec != std::errc{} || ptr != end) {
        return std::nullopt;
    }
    return value;
}

// Parse a string_view as a signed integer
// Returns std::nullopt if parsing fails
template<typename T = std::int64_t>
std::optional<T> parse_signed(std::string_view text) {
    T value = 0;
    const char* begin = text.data();
    const char* end = begin + text.size();
    auto [ptr, ec] = std::from_chars(begin, end, value);
    if (ec != std::errc{} || ptr != end) {
        return std::nullopt;
    }
    return value;
}

// Parse a string as a signed 64-bit integer
// Throws std::invalid_argument if parsing fails
inline std::int64_t parse_int64(const std::string& text) {
    auto result = parse_signed<std::int64_t>(text);
    if (!result) {
        throw std::invalid_argument("Literal value is not a valid integer");
    }
    return *result;
}

// Parse a size_t with a fallback value
inline std::size_t parse_size_with_fallback(std::string_view value, std::size_t fallback) {
    auto result = parse_unsigned<std::size_t>(value);
    return result.value_or(fallback);
}

} // namespace mocha::utils::parsing
