#pragma once

#include <cstdint>
#include <optional>
#include <functional>
#include <string>
#include <string_view>
#include <vector>

namespace mocha::utils {
    std::uint32_t max_char();
    
    std::uint32_t dummy_char();

// mstring: lightweight Unicode-aware string that stores SMT-LIB characters
// as integer code points (up to plane 2 per the Strings theory). Provides
// decode/encode helpers between textual literals and internal representation.
class mstring {
public:
    using character = std::uint32_t;
    static constexpr std::size_t npos = static_cast<std::size_t>(-1);

    mstring() = default;
    explicit mstring(std::vector<character> data) : data_(std::move(data)) {}

    character& operator[](std::size_t index) noexcept { return data_[index]; }
    const character& operator[](std::size_t index) const noexcept { return data_[index]; }
    [[nodiscard]] std::size_t size() const noexcept { return data_.size(); }
    [[nodiscard]] const std::vector<character>& data() const noexcept { return data_; }
    [[nodiscard]] bool empty() const noexcept { return data_.empty(); }

    void push_back(character cp) { data_.push_back(cp); }

    // Element access - returns the code point at the given index.
    // Returns std::nullopt if index is out of bounds.
    [[nodiscard]] std::optional<character> at(std::size_t index) const noexcept;

    // Concatenation - returns a new mstring that is the concatenation of this and other.
    [[nodiscard]] mstring concat(const mstring& other) const;

    // Substring extraction - returns substring starting at index with given length.
    // If index >= size(), returns empty string.
    // If index + length > size(), returns substring from index to end.
    [[nodiscard]] mstring substr(std::size_t index, std::size_t length) const;

    // Checks if this string contains the given substring.
    [[nodiscard]] bool contains(const mstring& needle) const noexcept;

    // Returns the index of the first occurrence of needle starting from start_index.
    // Returns npos if not found or if start_index is invalid.
    [[nodiscard]] std::size_t indexOf(const mstring& needle, std::size_t start_index = 0) const noexcept;

    // Checks if this string starts with the given prefix.
    [[nodiscard]] bool prefixOf(const mstring& prefix) const noexcept;

    // Checks if this string ends with the given suffix.
    [[nodiscard]] bool suffixOf(const mstring& suffix) const noexcept;

    // Replaces the first occurrence of target with replacement.
    // Returns the original string if target is not found.
    [[nodiscard]] mstring replace(const mstring& target, const mstring& replacement) const;

    // Replaces all occurrences of target with replacement.
    // Returns the original string if target is not found or target is empty.
    [[nodiscard]] mstring replaceAll(const mstring& target, const mstring& replacement) const;

    // Decode an SMT-LIB string literal body (no surrounding quotes) into code points.
    static mstring decode(std::string_view literal);
    // Encode the mstring into an SMT-LIB literal body with appropriate escapes.
    [[nodiscard]] std::string encode() const;

    // Returns true if the string represents a decimal number (optional sign, digits, optional fractional part).
    [[nodiscard]] bool is_decimal_number() const noexcept;

    [[nodiscard]] bool only_digits() const noexcept;

    friend bool operator==(const mstring& lhs, const mstring& rhs) noexcept {
        return lhs.data_ == rhs.data_;
    }
    friend bool operator!=(const mstring& lhs, const mstring& rhs) noexcept {
        return !(lhs == rhs);
    }
    friend bool operator<(const mstring& lhs, const mstring& rhs) noexcept {
        return lhs.data_ < rhs.data_;
    }
    friend bool operator<=(const mstring& lhs, const mstring& rhs) noexcept {
        return lhs.data_ <= rhs.data_;
    }
    friend bool operator>(const mstring& lhs, const mstring& rhs) noexcept {
        return lhs.data_ > rhs.data_;
    }
    friend bool operator>=(const mstring& lhs, const mstring& rhs) noexcept {
        return lhs.data_ >= rhs.data_;
    }
    int to_int() const;
    void clear() { data_.clear(); }
    struct Hasher {
        std::size_t operator()(const mstring& value) const noexcept;
    };

private:
    std::vector<character> data_;
};


/*
    Do the following:
    - if |circle|>|str|, check if str is a substr of circle+circle
    - else, check if exists a rotation of circle that is a substr of str
        * a rotation is a substr of circle+circle with length |circle|
        * e.g., "abcde" is a rotation of "deabc" because "deabc" is a substr of "abcdeabcde"
*/
bool is_circle_contain(mstring circle, mstring str);

} // namespace mocha::utils
