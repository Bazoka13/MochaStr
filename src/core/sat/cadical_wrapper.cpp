#include "cadical_wrapper.h"

#include <cadical.hpp>
#include <stdexcept>
#include "utils/trace/trace.h"
#include "core/theories/theory_interface.h"

namespace mocha::core::sat {

class cadical_wrapper::impl {
public:
    explicit impl(const config& cfg) : solver_(new CaDiCaL::Solver()), theory_propagator_(nullptr) {
        if (!cfg.enable_preprocessing) {
            solver_->set("preprocessing", 0);
        }
        if (!cfg.enable_inprocessing) {
            solver_->set("inprocessing", 0);
        }
        solver_->set("verbose", cfg.verbosity);
        
        max_variable_ = 0;
        last_result_ = result::unknown;
        last_assumptions_.clear();
    }
    
    ~impl() {
        delete solver_;
    }
    
    int new_variable() {
        return ++max_variable_;
    }
    
    int num_variables() const {
        return max_variable_;
    }
    
    void add_clause(const std::vector<int>& literals) {
        if (literals.empty()) {
            throw std::invalid_argument("Cannot add empty clause");
        }
        for (int lit : literals) {
            solver_->add(lit);
        }
        solver_->add(0);  // Terminate clause
        last_result_ = result::unknown;  // Adding clause invalidates previous result
    }
    
    void add_binary_clause(int lit1, int lit2) {
        solver_->add(lit1);
        solver_->add(lit2);
        solver_->add(0);
        last_result_ = result::unknown;
    }
    
    void add_unit_clause(int lit) {
        solver_->add(lit);
        solver_->add(0);
        last_result_ = result::unknown;
    }
    
    result solve() {
        int res = solver_->solve();
        last_assumptions_.clear();
        
        if (res == 10) {
            last_result_ = result::sat;
            
            // Notify theory propagator of assignments if available
            if (theory_propagator_ != nullptr) {
                notify_theory_of_assignments();
            }
        } else if (res == 20) {
            last_result_ = result::unsat;
        } else {
            last_result_ = result::unknown;
        }
        
        return last_result_;
    }
    
    result solve_with_assumptions(const std::vector<int>& assumptions) {
        // Store assumptions for potential failed assumption extraction
        last_assumptions_ = assumptions;
        
        // Add assumptions to solver
        for (int lit : assumptions) {
            solver_->assume(lit);
        }
        
        // Solve
        int res = solver_->solve();
        
        if (res == 10) {
            last_result_ = result::sat;
            
            // Notify theory propagator of assignments if available
            if (theory_propagator_ != nullptr) {
                notify_theory_of_assignments();
            }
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
        return solver_->val(literal) > 0;
    }
    
    int literal_value(int literal) const {
        if (last_result_ != result::sat) {
            throw std::logic_error("Cannot query model when result is not SAT");
        }
        int val = solver_->val(literal);
        if (val > 0) return 1;
        if (val < 0) return -1;
        return 0;
    }
    
    std::vector<int> get_model() const {
        if (last_result_ != result::sat) {
            throw std::logic_error("Cannot extract model when result is not SAT");
        }
        
        std::vector<int> model;
        model.reserve(max_variable_);
        
        for (int var = 1; var <= max_variable_; ++var) {
            int val = solver_->val(var);
            model.push_back(val);
        }
        
        return model;
    }
    
    std::vector<int> get_failed_assumptions() const {
        if (last_result_ != result::unsat) {
            throw std::logic_error("Cannot extract failed assumptions when result is not UNSAT");
        }
        
        std::vector<int> failed;
        for (int lit : last_assumptions_) {
            if (solver_->failed(lit)) {
                failed.push_back(lit);
            }
        }
        
        return failed;
    }
    
    void push() {
        // CaDiCaL doesn't support push/pop directly
        // We'll maintain a stack of assumptions for incremental solving
        // This is a simplified implementation - real incremental solving
        // would require maintaining clauses added at each level
        push_levels_.push_back(push_level{});
    }
    
    void pop() {
        if (!push_levels_.empty()) {
            push_levels_.pop_back();
        }
    }
    
    statistics get_statistics() const {
        statistics stats;
        
        // CaDiCaL doesn't provide direct accessors for individual statistics
        // We can only get basic counts from the active() method
        // For detailed statistics, use print_statistics()
        stats.conflicts = 0;  // Not directly accessible
        stats.decisions = 0;  // Not directly accessible
        stats.propagations = 0;  // Not directly accessible
        stats.restarts = 0;  // Not directly accessible
        stats.time_seconds = 0.0;  // Not directly accessible
        
        return stats;
    }
    
    void print_statistics() const {
        solver_->statistics();
    }
    
    void set_option(const std::string& name, int value) {
        solver_->set(name.c_str(), value);
    }
    
    void set_theory_propagator(mocha::core::theories::theory_propagator* propagator) {
        theory_propagator_ = propagator;
    }
    
private:
    void notify_theory_of_assignments() {
        if (theory_propagator_ == nullptr) {
            return;
        }
        for (int var = 1; var <= max_variable_; ++var) {
            int val = solver_->val(var);
            if (val != 0) {
                int literal = (val > 0) ? var : -var;
                bool value = (val > 0);
                // theory_propagator_->notify_assignment(literal, value);
            }
        }
    }
    
    CaDiCaL::Solver* solver_;
    int max_variable_;
    result last_result_;
    std::vector<int> last_assumptions_;
    mocha::core::theories::theory_propagator* theory_propagator_;
    
    struct push_level {
        // Future: store clauses added at this level for proper pop
    };
    std::vector<push_level> push_levels_;
};

// Wrapper implementation delegating to pimpl

cadical_wrapper::cadical_wrapper(const config& cfg)
    : pimpl_(std::make_unique<impl>(cfg)) {}

cadical_wrapper::~cadical_wrapper() = default;

int cadical_wrapper::new_variable() {
    return pimpl_->new_variable();
}

int cadical_wrapper::num_variables() const {
    return pimpl_->num_variables();
}

void cadical_wrapper::add_clause(const std::vector<int>& literals) {
    pimpl_->add_clause(literals);
}

void cadical_wrapper::add_binary_clause(int lit1, int lit2) {
    pimpl_->add_binary_clause(lit1, lit2);
}

void cadical_wrapper::add_unit_clause(int lit) {
    pimpl_->add_unit_clause(lit);
}

cadical_wrapper::result cadical_wrapper::solve() {
    return pimpl_->solve();
}

cadical_wrapper::result cadical_wrapper::solve_with_assumptions(const std::vector<int>& assumptions) {
    return pimpl_->solve_with_assumptions(assumptions);
}

bool cadical_wrapper::is_true(int literal) const {
    return pimpl_->is_true(literal);
}

int cadical_wrapper::literal_value(int literal) const {
    return pimpl_->literal_value(literal);
}

std::vector<int> cadical_wrapper::get_model() const {
    return pimpl_->get_model();
}

std::vector<int> cadical_wrapper::get_failed_assumptions() const {
    return pimpl_->get_failed_assumptions();
}

void cadical_wrapper::push() {
    pimpl_->push();
}

void cadical_wrapper::pop() {
    pimpl_->pop();
}

cadical_wrapper::statistics cadical_wrapper::get_statistics() const {
    return pimpl_->get_statistics();
}

void cadical_wrapper::print_statistics() const {
    pimpl_->print_statistics();
}

void cadical_wrapper::set_option(const std::string& name, int value) {
    pimpl_->set_option(name, value);
}

void cadical_wrapper::set_theory_propagator(mocha::core::theories::theory_propagator* propagator) {
    pimpl_->set_theory_propagator(propagator);
}

} // namespace mocha::core::sat
