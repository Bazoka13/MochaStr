#pragma once

#include <vector>
#include <string>
#include <optional>
#include <memory>
#include <chrono>
#include <cstdint>

#include "mocha/theories/strings/string_constraint.h"
#include "mocha/api/term.h"
#include "core/theories/theory_interface.h"
#include "theories/strings/constraint_manager.h"
#include "theories/strings/length_manager.h"
#include "theories/strings/arrangement_graph.h"

namespace mocha::theories::strings {
    // Base class for string constraint checkers
    // different checkers contains diffrent decision procedures
    class base_checker {
    public:
        base_checker(constraint_manager* cm,length_manager* lm, arrangement_graph* ag)
            : cm_(cm), lm_(lm), ag_(ag) {}
        virtual ~base_checker(){};
        
        // Non-copyable, movable
        base_checker(const base_checker&) = delete;
        base_checker& operator=(const base_checker&) = delete;
        base_checker(base_checker&&) noexcept = default;
        base_checker& operator=(base_checker&&) noexcept = default;

        virtual int check(core::theories::theory_conflict& out_conflict) = 0;
        virtual int preprocess(bool underapprox=false) = 0;
        virtual void init_computation()=0;
        virtual std::pair<LenNode, LenNodePrecision> get_lengths() = 0;
        void set_check_timeout_ms(std::uint64_t timeout_ms) {
            check_timeout_ms_ = timeout_ms;
        }
        void set_term_manager(std::shared_ptr<TermManager> term_manager){
            term_manager_ = term_manager;
        }
    protected:
        void start_check_timer() {
            timeout_poll_counter_ = 0;
            if (check_timeout_ms_ == 0) {
                check_deadline_.reset();
                return;
            }
            check_deadline_ = std::chrono::steady_clock::now() + std::chrono::milliseconds(check_timeout_ms_);
        }
        bool should_abort_check() {
            // if (!check_deadline_.has_value()) {
            //     return false;
            // }
            // // Poll the clock only periodically to keep overhead low in hot loops.
            // if ((++timeout_poll_counter_ & kTimeoutPollMask) != 0) {
            //     return false;
            // }
            return std::chrono::steady_clock::now() >= *check_deadline_;
        }
        bool is_check_timed_out_now() const {
            return check_deadline_.has_value() &&
                   std::chrono::steady_clock::now() >= *check_deadline_;
        }

        constraint_manager* cm_;
        length_manager* lm_;
        arrangement_graph* ag_;
        std::shared_ptr<TermManager> term_manager_= nullptr;
        std::uint64_t check_timeout_ms_{0};

    private:
        static constexpr std::uint32_t kTimeoutPollMask = 0x3FFU;
        std::optional<std::chrono::steady_clock::time_point> check_deadline_;
        std::uint32_t timeout_poll_counter_{0};
    };
} // namespace mocha::theories::strings
