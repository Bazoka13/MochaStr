#include "utils/trace/trace.h"

#include <iostream>
#include <mutex>
#include <string>
#include <unordered_set>

namespace mocha::utils {

namespace {

std::ostream* g_trace_stream = &std::cerr;
std::mutex g_trace_mutex;
std::unordered_set<std::string> g_trace_channels;

} // namespace

Trace::Trace(std::string channel) : channel_(std::move(channel)) {
    std::lock_guard<std::mutex> lock(g_trace_mutex);
    stream_ = g_trace_stream;
}

Trace& Trace::operator<<(std::ostream& (*manip)(std::ostream&)) {
    if (is_enabled(channel_) && stream_ != nullptr) {
        manip(*stream_);
    }
    return *this;
}

void Trace::enable(std::string channel) {
    std::lock_guard<std::mutex> lock(g_trace_mutex);
    g_trace_channels.insert(std::move(channel));
}

bool Trace::is_enabled(std::string_view channel) {
    std::lock_guard<std::mutex> lock(g_trace_mutex);
    return g_trace_channels.find(std::string(channel)) != g_trace_channels.end();
}

void Trace::set_stream(std::ostream& stream) {
    std::lock_guard<std::mutex> lock(g_trace_mutex);
    g_trace_stream = &stream;
}

} // namespace mocha::utils
