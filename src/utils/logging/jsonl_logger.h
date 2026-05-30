#pragma once

#include <initializer_list>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace mocha::utils::logging {

using Field = std::pair<std::string, std::string>;
using FieldView = std::pair<std::string_view, std::string_view>;

void log_event(std::string_view phase, std::initializer_list<FieldView> fields);
void log_event(std::string_view phase, const std::vector<Field>& fields);
void set_logging_enabled(bool enabled);
bool logging_enabled() noexcept;

} // namespace mocha::utils::logging
