#include "cdclt_solver.h"


#include <stdexcept>
#include <iostream>
#include "utils/logging/jsonl_logger.h"
#include "utils/logging/profiling.h"
#include "core/theories/theory_interface.h"
#include <cadical.hpp>

namespace mocha::core::sat {

class cdclt_solver::impl {
public:
    explicit impl(CaDiCaL::Solver* solver_,core::theories::theory_propagator* propagator,std::shared_ptr<TermManager> term_manager)
        : sat_solver_(solver_)
        , theory_propagator_(propagator)
        , term_manager_(term_manager)
        , stats_{}
    {
        sat_solver_->connect_fixed_listener(theory_propagator_);
        sat_solver_->connect_external_propagator(theory_propagator_);
        last_result_ = result::unknown;
    }
    int new_boolean_variable() {
        max_variable_++;
        // int var=sat_solver_->declare_one_more_variable();
        // int var=sat_solver_->declare_one_more_variable();
        sat_solver_->reserve(max_variable_);
        // std::cout<<max_variable_<<" variables declared\n";
        sat_solver_->add_observed_var(max_variable_);
        return max_variable_;
    }
    void add_clause(const std::vector<int>& literals) {
        for (int lit : literals) {
            // std::cout<<lit<<" ";
            sat_solver_->add(lit);
        }
        // std::cout<<"\n";
        sat_solver_->add(0);
        last_result_ = result::unknown;
    }
    result solve() {
        MOCHA_PROFILE_THIS_FUNCTION();
        utils::logging::log_event("cdclt",
                                  {{"event", "solve_start"},
                                   {"theory_enabled", theory_propagator_ ? "true" : "false"}});
        auto res = sat_solver_->solve();

        if (res == 10) {
            last_result_ = result::sat;
        } else if (res == 20) {
            last_result_ = result::unsat;
        } else {
            last_result_ = result::unknown;
        }
        
        return last_result_;
    }
    
    bool is_true(int literal) const {
        if (last_result_ != result::sat) {
            throw std::logic_error("Cannot query model when result is not SAT");
        }
        return sat_solver_->val(abs(literal))>0;
    }

    void phase_literal(int lit, bool phase){
        lit = phase ? abs(lit) : -abs(lit);
        sat_solver_->phase(lit);
    }
    
    statistics get_statistics() const {
        statistics stats;
        // stats.sat_stats = theory_propagator_->get_statistics();
        // stats.theory_checks = stats_.theory_checks;
        // stats.theory_propagations = stats_.theory_propagations;
        // stats.theory_conflicts = stats_.theory_conflicts;
        // stats.theory_lemmas = stats_.theory_lemmas;
        return stats;
    }
    int get_max_variable() const {
        return max_variable_;
    }
    
private:
    // cadical_wrapper* sat_solver_;
    CaDiCaL::Solver* sat_solver_;
    config config_;
    core::theories::theory_propagator* theory_propagator_;
    std::shared_ptr<TermManager> term_manager_;
    result last_result_;
    
    struct internal_stats {
        uint64_t theory_checks = 0;
        uint64_t theory_propagations = 0;
        uint64_t theory_conflicts = 0;
        uint64_t theory_lemmas = 0;
    };
    internal_stats stats_;
    int max_variable_ = 1;
};



cdclt_solver::cdclt_solver(CaDiCaL::Solver* solver_,core::theories::theory_propagator* propagator,std::shared_ptr<TermManager> term_manager)
    : pimpl_(std::make_unique<impl>(solver_, propagator, term_manager)) {}

cdclt_solver::~cdclt_solver() = default;

int cdclt_solver::new_boolean_variable() {
    return pimpl_->new_boolean_variable();
}

void cdclt_solver::add_clause(const std::vector<int>& literals) {
    pimpl_->add_clause(literals);
}


cdclt_solver::result cdclt_solver::solve() {
    return pimpl_->solve();
}

bool cdclt_solver::is_true(int literal) const {
    return pimpl_->is_true(literal);
}
void cdclt_solver::phase_literal(int lit, bool phase){
    pimpl_->phase_literal(lit, phase);
}

cdclt_solver::statistics cdclt_solver::get_statistics() const {
    return pimpl_->get_statistics();
}
int cdclt_solver::get_max_variable() const {
    return pimpl_->get_max_variable();
}


} // namespace mocha::core::sat
