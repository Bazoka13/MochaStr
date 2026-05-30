#include "mocha/utils/mstring.h"

#include <algorithm>
#include <cctype>
#include <stdexcept>

namespace {

constexpr std::uint32_t kMaxSupportedCodePoint = 0x2FFFF;

bool is_hex(char ch) noexcept {
    return (ch >= '0' && ch <= '9') || (ch >= 'a' && ch <= 'f') || (ch >= 'A' && ch <= 'F');
}

std::uint32_t hex_value(char ch) noexcept {
    if (ch >= '0' && ch <= '9') {
        return static_cast<std::uint32_t>(ch - '0');
    }
    if (ch >= 'a' && ch <= 'f') {
        return static_cast<std::uint32_t>(10 + (ch - 'a'));
    }
    return static_cast<std::uint32_t>(10 + (ch - 'A'));
}

std::uint32_t parse_fixed_escape(std::string_view text, std::size_t& cursor) {
    constexpr std::size_t kDigits = 4;
    if (cursor + kDigits > text.size()) {
        throw std::invalid_argument("Incomplete \\u escape in string literal");
    }

    std::uint32_t value = 0;
    for (std::size_t idx = 0; idx < kDigits; ++idx) {
        char ch = text[cursor + idx];
        if (!is_hex(ch)) {
            throw std::invalid_argument("Invalid hex digit in \\u escape");
        }
        value = (value << 4U) | hex_value(ch);
    }
    cursor += kDigits;
    return value;
}

std::uint32_t parse_braced_escape(std::string_view text, std::size_t& cursor) {
    // cursor currently points to the character after '{'
    std::uint32_t value = 0;
    std::size_t digits = 0;
    while (cursor < text.size() && text[cursor] != '}') {
        char ch = text[cursor++];
        if (!is_hex(ch)) {
            throw std::invalid_argument("Invalid hex digit in \\u{...} escape");
        }
        value = (value << 4U) | hex_value(ch);
        ++digits;
        if (digits > 5) {
            throw std::invalid_argument("Too many digits in \\u{...} escape");
        }
    }
    if (cursor >= text.size() || text[cursor] != '}') {
        throw std::invalid_argument("Unterminated \\u{...} escape");
    }
    if (digits == 0) {
        throw std::invalid_argument("Empty \\u{...} escape");
    }
    ++cursor; // consume '}'
    return value;
}

std::string to_upper_hex(std::uint32_t value, bool fixed_width) {
    std::string hex;
    if (value == 0 && fixed_width) {
        return "0000";
    }

    while (value > 0) {
        std::uint32_t nibble = value & 0xF;
        char digit = static_cast<char>(nibble < 10 ? ('0' + nibble) : ('A' + (nibble - 10)));
        hex.push_back(digit);
        value >>= 4U;
    }
    while (fixed_width && hex.size() < 4) {
        hex.push_back('0');
    }
    std::reverse(hex.begin(), hex.end());
    return hex;
}

bool is_valid_unicode_escape(std::string_view text, std::size_t cursor) noexcept {
    if (cursor >= text.size() || text[cursor] != 'u') {
        return false;
    }
    ++cursor; // consume 'u'
    if (cursor >= text.size()) {
        return false;
    }

    if (text[cursor] == '{') {
        ++cursor; // consume '{'
        std::size_t digits = 0;
        std::size_t first_digit_index = cursor;
        while (cursor < text.size() && text[cursor] != '}') {
            if (!is_hex(text[cursor])) {
                return false;
            }
            ++digits;
            if (digits > 5) {
                return false;
            }
            ++cursor;
        }
        if (cursor >= text.size() || text[cursor] != '}') {
            return false;
        }
        if (digits == 0) {
            return false;
        }
        if (digits == 5 && hex_value(text[first_digit_index]) > 2U) {
            return false;
        }
        return true;
    }

    if (cursor + 4 > text.size()) {
        return false;
    }
    for (std::size_t idx = 0; idx < 4; ++idx) {
        if (!is_hex(text[cursor + idx])) {
            return false;
        }
    }
    return true;
}

} // namespace

namespace mocha::utils {

std::uint32_t max_char() {
    // Planes 0 to 2 of Unicode, ranging from 0x00000 to 0x2FFFF (0 to 196607).
    return 196607;
}
std::uint32_t dummy_char() {
    return max_char()+1;
}

mstring mstring::decode(std::string_view literal) {
    std::vector<character> storage;
    storage.reserve(literal.size());

    for (std::size_t cursor = 0; cursor < literal.size();) {
        char ch = literal[cursor++];
        if (ch == '"') {
            // has already been replaced in lexer
            // if (cursor < literal.size() && literal[cursor] == '"') {
            //     ++cursor; // consume the escape partner
            // }
            storage.push_back(static_cast<character>(static_cast<unsigned char>('"')));
            continue;
        }
        if (ch != '\\') {
            storage.push_back(static_cast<character>(static_cast<unsigned char>(ch)));
            continue;
        }

        if (!is_valid_unicode_escape(literal, cursor)) {
            storage.push_back(static_cast<character>(static_cast<unsigned char>('\\')));
            continue;
        }

        // We know a valid escape follows.
        ++cursor; // consume 'u'
        if (cursor >= literal.size()) {
            throw std::invalid_argument("Incomplete \\u escape in string literal");
        }

        std::uint32_t code = 0;
        if (literal[cursor] == '{') {
            ++cursor; // consume '{'
            code = parse_braced_escape(literal, cursor);
        } else {
            code = parse_fixed_escape(literal, cursor);
        }
        if (code > kMaxSupportedCodePoint) {
            throw std::invalid_argument("Unicode code point exceeds supported range");
        }
        storage.push_back(code);
    }

    return mstring{std::move(storage)};
}

std::string mstring::encode() const {
    std::string encoded;
    encoded.reserve(data_.size() * 2 + 2);

    for (auto cp : data_) {
        if (cp == static_cast<character>('"')) {
            encoded.append("\"\"");
            continue;
        }
        if (cp >= 0x20 && cp <= 0x7E && cp != static_cast<character>('\\')) {
            encoded.push_back(static_cast<char>(cp));
            continue;
        }
        if (cp == static_cast<character>('\\')) {
            // encoded.append("\\u005C");
            encoded.append("\\");
            continue;
        }
        if (cp <= 0xFFFF) {
            encoded.append("\\u");
            encoded.append(to_upper_hex(cp, /*fixed_width=*/true));
        } else {
            encoded.append("\\u{");
            encoded.append(to_upper_hex(cp, /*fixed_width=*/false));
            encoded.push_back('}');
        }
    }

    return encoded;
}

bool mstring::only_digits() const noexcept {
    if(data_.empty()){
        return false;
    }
    for (character cp : data_) {
        if (cp < static_cast<character>('0') || cp > static_cast<character>('9')) {
            return false;
        }
    }
    return true;
}

int mstring::to_int() const {
    if (!only_digits()) {
        return -1;
    }
    int result = 0;
    for (character cp : data_) {
        result = result * 10 + (cp - static_cast<character>('0'));
    }
    return result;
}

bool mstring::is_decimal_number() const noexcept {
    if (data_.empty()) {
        return false;
    }

    std::size_t idx = 0;
    if (data_[idx] == static_cast<character>('-') || data_[idx] == static_cast<character>('+')) {
        ++idx;
        if (idx == data_.size()) {
            return false;
        }
    }

    bool seen_dot = false;
    std::size_t digits_before_dot = 0;
    std::size_t digits_after_dot = 0;

    for (; idx < data_.size(); ++idx) {
        character cp = data_[idx];
        if (cp == static_cast<character>('.')) {
            if (seen_dot) {
                return false;
            }
            seen_dot = true;
            continue;
        }
        if (cp >= static_cast<character>('0') && cp <= static_cast<character>('9')) {
            if (seen_dot) {
                ++digits_after_dot;
            } else {
                ++digits_before_dot;
            }
            continue;
        }
        return false;
    }

    if (digits_before_dot == 0 && digits_after_dot == 0) {
        return false;
    }
    if (seen_dot && (digits_before_dot == 0 || digits_after_dot == 0)) {
        return false;
    }
    return true;
}

std::size_t mstring::Hasher::operator()(const mstring& value) const noexcept {
    std::size_t seed = 0;
    for (auto cp : value.data_) {
        seed ^= cp + 0x9e3779b9 + (seed << 6U) + (seed >> 2U);
    }
    return seed;
}

std::optional<mstring::character> mstring::at(std::size_t index) const noexcept {
    if (index >= data_.size()) {
        return std::nullopt;
    }
    return data_[index];
}

mstring mstring::concat(const mstring& other) const {
    std::vector<character> result;
    result.reserve(data_.size() + other.data_.size());
    result.insert(result.end(), data_.begin(), data_.end());
    result.insert(result.end(), other.data_.begin(), other.data_.end());
    return mstring{std::move(result)};
}

mstring mstring::substr(std::size_t index, std::size_t length) const {
    if (index >= data_.size()) {
        return mstring{};
    }
    std::size_t actual_length = std::min(length, data_.size() - index);
    std::vector<character> result(data_.begin() + static_cast<std::ptrdiff_t>(index),
                                   data_.begin() + static_cast<std::ptrdiff_t>(index + actual_length));
    return mstring{std::move(result)};
}

bool mstring::contains(const mstring& needle) const noexcept {
    return indexOf(needle, 0) != npos;
}

std::size_t mstring::indexOf(const mstring& needle, std::size_t start_index) const noexcept {
    if (needle.empty()) {
        return start_index <= data_.size() ? start_index : npos;
    }
    if (start_index >= data_.size() || needle.size() > data_.size() - start_index) {
        return npos;
    }

    // Use std::search for efficient substring matching (typically uses optimized algorithm)
    auto it = std::search(data_.begin() + static_cast<std::ptrdiff_t>(start_index), data_.end(),
                          std::boyer_moore_searcher(needle.data_.begin(), needle.data_.end()));
    if (it == data_.end()) {
        return npos;
    }
    return static_cast<std::size_t>(it - data_.begin());
}

bool mstring::prefixOf(const mstring& prefix) const noexcept {
    if (prefix.size() > data_.size()) {
        return false;
    }
    return std::equal(prefix.data_.begin(), prefix.data_.end(), data_.begin());
}

bool mstring::suffixOf(const mstring& suffix) const noexcept {
    if (suffix.size() > data_.size()) {
        return false;
    }
    return std::equal(suffix.data_.rbegin(), suffix.data_.rend(), data_.rbegin());
}

mstring mstring::replace(const mstring& target, const mstring& replacement) const {
    if (target.empty()) {
        return *this;
    }

    std::size_t pos = indexOf(target, 0);
    if (pos == npos) {
        return *this;
    }

    std::vector<character> result;
    result.reserve(data_.size() - target.size() + replacement.size());
    result.insert(result.end(), data_.begin(), data_.begin() + static_cast<std::ptrdiff_t>(pos));
    result.insert(result.end(), replacement.data_.begin(), replacement.data_.end());
    result.insert(result.end(), data_.begin() + static_cast<std::ptrdiff_t>(pos + target.size()), data_.end());
    return mstring{std::move(result)};
}

mstring mstring::replaceAll(const mstring& target, const mstring& replacement) const {
    if (target.empty()) {
        return *this;
    }

    std::vector<character> result;
    result.reserve(data_.size());

    std::size_t current_pos = 0;
    while (current_pos < data_.size()) {
        std::size_t found_pos = indexOf(target, current_pos);
        if (found_pos == npos) {
            result.insert(result.end(),
                          data_.begin() + static_cast<std::ptrdiff_t>(current_pos),
                          data_.end());
            break;
        }
        result.insert(result.end(),
                      data_.begin() + static_cast<std::ptrdiff_t>(current_pos),
                      data_.begin() + static_cast<std::ptrdiff_t>(found_pos));
        result.insert(result.end(), replacement.data_.begin(), replacement.data_.end());
        current_pos = found_pos + target.size();
    }
    return mstring{std::move(result)};
}

bool is_circle_contain(mstring circle, mstring str){
    if (circle.size() > str.size()) {
        mstring doubled_circle = circle.concat(circle);
        return doubled_circle.contains(str);
    } else {
        // Check if any rotation of circle is a substring of str.
        // A rotation of circle is a substring of circle+circle with length equal to circle.size().
        mstring doubled_circle = circle.concat(circle);
        for (std::size_t start = 0; start < circle.size(); ++start) {
            mstring rotation = doubled_circle.substr(start, circle.size());
            if (str.contains(rotation)) {
                return true;
            }
        }
        return false;
    }
}

} // namespace mocha::utils
