#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

#include "mocha/api/solver.h"
#include "mocha/core/version.h"
#include "utils/trace/trace.h"
#include "parsing/command_dispatcher.h"
#include "parsing/parser_diagnostics.h"
#include "parsing/smtlib_parser.h"
#include "utils/logging/jsonl_logger.h"
#include "utils/logging/profiling.h"

namespace {

constexpr std::string_view kLogo = R"(┏┳┓┏━┓┏━╸╻ ╻┏━┓
┃┃┃┃ ┃┃  ┣━┫┣━┫
╹ ╹┗━┛┗━╸╹ ╹╹ ╹)";

struct CliOptions {
    bool logging_enabled{false};// Default to logging off
    bool show_help{false};
    bool show_version{false};
    bool parse_only{false};
    bool preprocess_only{false};
    std::vector<std::string> trace_channels;
    std::string input_path;
};

CliOptions parse_cli(int argc, char** argv) {
    CliOptions options;
    for (int i = 1; i < argc; ++i) {
        std::string_view arg = argv[i];
        if (arg == "-h" || arg == "--help") {
            // options.show_help = true;
            continue;
        }
        if (arg == "-v") {
            // options.show_version = true;
            continue;
        }
        if (arg == "-parse-only") {
            if (options.preprocess_only) {
                throw std::runtime_error("Choose either -parse-only or -parse-preprocess-only, not both");
            }
            options.parse_only = true;
            continue;
        }
        if (arg == "-parse-preprocess-only") {
            if (options.parse_only) {
                throw std::runtime_error("Choose either -parse-only or -parse-preprocess-only, not both");
            }
            options.preprocess_only = true;
            continue;
        }
        if (arg == "-log:on") {
            // options.logging_enabled = true;
            continue;
        }
        if (arg == "-log:off") {
            options.logging_enabled = false;
            continue;
        }
        if (arg.rfind("-trace:", 0) == 0) {
            auto channel = arg.substr(std::string_view("-trace:").size());
            if (channel.empty()) {
                throw std::runtime_error("Expected trace channel name after -trace:");
            }
            // options.trace_channels.emplace_back(channel);
            continue;
        }
        if (arg.rfind("-log:", 0) == 0) {
            throw std::runtime_error("Unknown logging flag: " + std::string{arg});
        }
        if (options.input_path.empty()) {
            options.input_path = std::string{arg};
        } else {
            throw std::runtime_error("Unexpected argument: " + std::string{arg});
        }
    }
    return options;
}

std::string read_entire_input(const CliOptions& options) {
    if (!options.input_path.empty()) {
        std::ifstream file(options.input_path);
        if (!file) {
            throw std::runtime_error("Failed to open input file: " + options.input_path);
        }
        std::ostringstream oss;
        oss << file.rdbuf();
        return oss.str();
    }

    std::ostringstream oss;
    oss << std::cin.rdbuf();
    return oss.str();
}

// Returns a human-readable description of the compiler used for this build.
std::string compiler_version() {
#if defined(__clang__)
    return std::string("Clang ") + __clang_version__;
#elif defined(__GNUC__)
    return std::string("GCC ") + __VERSION__;
#elif defined(_MSC_VER)
    return std::string("MSVC ") + std::to_string(_MSC_VER);
#else
    return "unknown";
#endif
}

// Prints the ASCII logo and basic build/version metadata.
void print_version_info() {
    std::cout << kLogo << "\n\n";
    std::cout << "mocha version " << mocha::core::version_string() << '\n';
    std::cout << "components: "
              << MOCHA_VERSION_MAJOR << '.'
              << MOCHA_VERSION_MINOR << '.'
              << MOCHA_VERSION_PATCH << '\n';
    std::cout << "build: " << __DATE__ << ' ' << __TIME__ << '\n';
    std::cout << "compiler: " << compiler_version() << '\n';
}

void print_help() {
    std::cout << "Usage: mocha [options] [file]\n"
              << "Options:\n"
              << "  -h, --help                 Show this help message and exit\n"
              << "  -v                         Print version/build information and exit\n"
              << "  -parse-only                Parse input only (no solving)\n"
              << "  -parse-preprocess-only     Parse and preprocess assertions (no solving)\n"
              << "  -log:on | -log:off         Enable or disable JSONL logging (default off)\n"
              << "  -trace:<channel>           Enable trace channel (can be repeated, e.g., -trace:rv)\n"
              << "  file                       SMT-LIB input file (reads stdin if omitted)\n";
}

} // namespace

int main(int argc, char** argv) {
    try {
        auto cli = parse_cli(argc, argv);
        if (cli.show_help) {
            print_help();
            return 0;
        }
        if (cli.show_version) {
            print_version_info();
            return 0;
        }
        for (const auto& channel : cli.trace_channels) {
            mocha::utils::Trace::enable(channel);
        }
        mocha::utils::logging::set_logging_enabled(cli.logging_enabled);
        auto input = read_entire_input(cli);
        mocha::utils::Trace trace_cli("cli");
        trace_cli << "mocha start input="
                  << (cli.input_path.empty() ? "<stdin>" : cli.input_path)
                  << " logging=" << (cli.logging_enabled ? "on" : "off") << std::endl;
        mocha::Solver solver;
        auto parse_result = mocha::parsing::parse_smtlib(input, solver);
        mocha::utils::Trace("cli") << "parsed " << parse_result.commands.size() << " commands" << std::endl;
        if (!parse_result.errors.empty()) {
            for (const auto& error : parse_result.errors) {
                std::cerr << mocha::parsing::format_error(error) << '\n';
            }
            return 1;
        }

        if (cli.parse_only) {
            std::cout << "sat" << std::endl;
            // std::cout << "parsed " << parse_result.commands.size() << " commands" << std::endl;
            return 0;
        }

        if (cli.preprocess_only) {
            mocha::parsing::dispatch(parse_result.commands, solver, {}, /*execute_check_sat=*/false);
            auto preprocessed = solver.preprocess_current_assertions();
            mocha::utils::Trace("cli") << "preprocessed " << preprocessed.size()
                                       << " assertions (no solve)" << std::endl;
            std::cout << "; preprocessed assertions (" << preprocessed.size() << ")\n";
            for (const auto& term : preprocessed) {
                std::cout << "(assert " << mocha::term_to_string(term) << ")\n";
            }
            if (preprocessed.empty()) {
                std::cerr << "warning: no assertions to preprocess\n";
            }
            return 0;
        }

        bool emitted_result = false;
        try{
            mocha::parsing::dispatch(
            parse_result.commands,
            solver,
            [&](bool result) {
                emitted_result = true;
                std::cout << (result ? "sat" : "unsat") << std::endl;
                mocha::utils::Trace("cli") << "check-sat -> " << (result ? "sat" : "unsat") << std::endl;
            });
        }catch(const std::exception& e){
            std::cerr << "unknown\n";
            return 1;
        }catch(...){
            std::cerr << "unknown\n";
            return 1;
        }

        if (!emitted_result) {
            std::cerr << "warning: parsed input without a check-sat command\n";
        }
#if defined(MOCHA_ENABLE_RUNTIME_VISUALIZATION)
        if (mocha::utils::Trace::is_enabled("rv")) {
            std::cout << "\n[debug] Runtime visualization summary\n";
            mocha::utils::logging::print_function_timings(std::cout);
        }
#endif
    } catch (...){
        std::cerr << "unknown\n";
        return 1;
    }
    return 0;
}
