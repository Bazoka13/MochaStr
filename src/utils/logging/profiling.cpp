#include "utils/logging/profiling.h"
#include "utils/logging/jsonl_logger.h"

#include <algorithm>
#include <chrono>
#include <iomanip>
#include <mutex>
#include <ostream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

#if defined(MOCHA_ENABLE_RUNTIME_VISUALIZATION)

namespace {

struct TimingData {
    double total_ms{0.0};
    double max_ms{0.0};
    std::size_t calls{0};
};

std::mutex g_timing_mutex;
std::unordered_map<std::string, TimingData> g_timings;

void record_duration(std::string_view function_name, double duration_ms) {
    std::lock_guard<std::mutex> lock(g_timing_mutex);
    auto& slot = g_timings[std::string(function_name)];
    slot.calls += 1;
    slot.total_ms += duration_ms;
    if (duration_ms > slot.max_ms) {
        slot.max_ms = duration_ms;
    }
}

} // namespace

namespace mocha::utils::logging {

ScopedFunctionTimer::ScopedFunctionTimer(std::string_view function_name)
    : function_name_(function_name), start_(std::chrono::steady_clock::now()) {}

ScopedFunctionTimer::~ScopedFunctionTimer() {
    const auto end = std::chrono::steady_clock::now();
    const double duration_ms = std::chrono::duration<double, std::milli>(end - start_).count();
    record_duration(function_name_, duration_ms);
    if (logging_enabled()) {
        std::vector<Field> fields;
        fields.reserve(2);
        fields.emplace_back("function", function_name_);
        fields.emplace_back("duration_ms", std::to_string(duration_ms));
        log_event("perf", fields);
    }
}

bool runtime_visualization_enabled() noexcept { return true; }

void reset_function_timings() {
    std::lock_guard<std::mutex> lock(g_timing_mutex);
    g_timings.clear();
}

std::vector<FunctionTiming> get_function_timings() {
    std::lock_guard<std::mutex> lock(g_timing_mutex);
    std::vector<FunctionTiming> snapshot;
    snapshot.reserve(g_timings.size());
    for (const auto& [name, data] : g_timings) {
        snapshot.push_back(FunctionTiming{name, data.total_ms, data.max_ms, data.calls});
    }
    std::sort(snapshot.begin(), snapshot.end(),
              [](const FunctionTiming& lhs, const FunctionTiming& rhs) { return lhs.total_ms > rhs.total_ms; });
    return snapshot;
}

void print_function_timings(std::ostream& os) {
    auto snapshot = get_function_timings();
    if (snapshot.empty()) {
        os << "No function timing data collected.\n";
        return;
    }

    os << "Function runtime profile (ms):\n";
    os << std::left << std::setw(32) << "function" << std::right << std::setw(12) << "total"
       << std::setw(12) << "calls" << std::setw(12) << "avg" << std::setw(12) << "max" << '\n';
    for (const auto& entry : snapshot) {
        const double avg = entry.total_ms / static_cast<double>(entry.calls);
        os << std::left << std::setw(32) << entry.name << std::right << std::setw(12) << std::fixed
           << std::setprecision(3) << entry.total_ms << std::setw(12) << entry.calls << std::setw(12) << avg
           << std::setw(12) << entry.max_ms << '\n';
    }
}

} // namespace mocha::utils::logging

#else

namespace mocha::utils::logging {

ScopedFunctionTimer::ScopedFunctionTimer(std::string_view function_name)
    : function_name_(function_name), start_(std::chrono::steady_clock::time_point{}) {}

ScopedFunctionTimer::~ScopedFunctionTimer() = default;

bool runtime_visualization_enabled() noexcept { return false; }

void reset_function_timings() {}

std::vector<FunctionTiming> get_function_timings() { return {}; }

void print_function_timings(std::ostream&) {}

} // namespace mocha::utils::logging

#endif
