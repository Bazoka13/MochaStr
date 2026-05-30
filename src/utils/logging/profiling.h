#pragma once

#include <chrono>
#include <iosfwd>
#include <string>
#include <string_view>
#include <vector>

namespace mocha::utils::logging {

struct FunctionTiming {
    std::string name;
    double total_ms{0.0};
    double max_ms{0.0};
    std::size_t calls{0};
};

/// Returns true when runtime visualization is compiled in (debug mode).
bool runtime_visualization_enabled() noexcept;

/// Clears all collected function timing information.
void reset_function_timings();

/// Returns the current snapshot of collected function timings.
std::vector<FunctionTiming> get_function_timings();

/// Prints a human-readable summary of collected function timings.
void print_function_timings(std::ostream& os);

/// RAII helper that records the duration of a function scope.
class ScopedFunctionTimer {
public:
    explicit ScopedFunctionTimer(std::string_view function_name);
    ~ScopedFunctionTimer();

private:
    std::string function_name_;
    std::chrono::steady_clock::time_point start_;
};

} // namespace mocha::utils::logging

#if defined(__COUNTER__)
#define MOCHA_PROFILE_UNIQUE_NAME(base) base##__COUNTER__
#else
#define MOCHA_PROFILE_UNIQUE_NAME(base) base##__LINE__
#endif

#if defined(MOCHA_ENABLE_RUNTIME_VISUALIZATION)
#define MOCHA_PROFILE_FUNCTION(name_literal)                                                      \
    ::mocha::utils::logging::ScopedFunctionTimer MOCHA_PROFILE_UNIQUE_NAME(mocha_profile_timer_){ \
        name_literal                                                                             \
    }
#if defined(_MSC_VER)
#define MOCHA_PROFILE_THIS_FUNCTION() MOCHA_PROFILE_FUNCTION(__FUNCTION__)
#else
#define MOCHA_PROFILE_THIS_FUNCTION() MOCHA_PROFILE_FUNCTION(__func__)
#endif
#else
#define MOCHA_PROFILE_FUNCTION(name_literal) (void)0
#define MOCHA_PROFILE_THIS_FUNCTION() (void)0
#endif
