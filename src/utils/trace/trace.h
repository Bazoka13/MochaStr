#pragma once

#include <iosfwd>
#include <ostream>
#include <string>
#include <string_view>

namespace mocha::utils {

class Trace {
public:
    explicit Trace(std::string channel);

    template <typename T>
    Trace& operator<<(const T& value) {
        if (is_enabled(channel_) && stream_ != nullptr) {
            (*stream_) << value;
        }
        return *this;
    }

    Trace& operator<<(std::ostream& (*manip)(std::ostream&));

    static void enable(std::string channel);
    static bool is_enabled(std::string_view channel);
    static void set_stream(std::ostream& stream);

private:
    std::string channel_;
    std::ostream* stream_{nullptr};
};

} // namespace mocha::utils
