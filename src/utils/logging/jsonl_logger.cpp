#include "jsonl_logger.h"

#include <atomic>
#include <chrono>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <vector>

namespace {

std::string escape_json(std::string_view value) {
    // Reserve space to reduce allocations (estimate ~10% overhead for escapes)
    std::string result;
    result.reserve(value.size() + value.size() / 10);
    
    for (char ch : value) {
        switch (ch) {
        case '"':
            result += "\\\"";
            break;
        case '\\':
            result += "\\\\";
            break;
        case '\n':
            result += "\\n";
            break;
        case '\t':
            result += "\\t";
            break;
        default:
            result += ch;
            break;
        }
    }
    return result;
}

double current_timestamp() {
    using clock = std::chrono::system_clock;
    auto now = clock::now().time_since_epoch();
    return static_cast<double>(std::chrono::duration_cast<std::chrono::milliseconds>(now).count()) / 1000.0;
}

template <typename Range>
void emit_jsonl(std::string_view phase, const Range& fields) {
    std::ostringstream oss;
    oss << "{\"ts\":" << std::fixed << std::setprecision(3) << current_timestamp()
        << ",\"phase\":\"" << escape_json(phase) << "\"";
    for (const auto& [key, value] : fields) {
        oss << ",\"" << escape_json(key) << "\":\"" << escape_json(value) << "\"";
    }
    oss << "}";
    std::cout << oss.str() << '\n';
}

} // namespace

namespace {

std::atomic<bool> g_logging_enabled{true};

} // namespace

namespace mocha::utils::logging {

bool logging_enabled() noexcept {
    return g_logging_enabled.load(std::memory_order_relaxed);
}

void set_logging_enabled(bool enabled) {
    g_logging_enabled.store(enabled, std::memory_order_relaxed);
}

void log_event(std::string_view phase, std::initializer_list<FieldView> fields) {
    if (!logging_enabled()) {
        return;
    }
    std::vector<Field> owned;
    owned.reserve(fields.size());
    for (auto [key, value] : fields) {
        owned.emplace_back(std::string{key}, std::string{value});
    }
    emit_jsonl(phase, owned);
}

void log_event(std::string_view phase, const std::vector<Field>& fields) {
    if (!logging_enabled()) {
        return;
    }
    emit_jsonl(phase, fields);
}

} // namespace mocha::utils::logging
