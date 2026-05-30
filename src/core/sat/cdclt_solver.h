#pragma once

#include <cstdint>
#include <memory>
#include <vector>

#include "cadical_wrapper.h"
#include "core/theories/theory_interface.h"

namespace mocha::core::sat {

/// Main CDCL(T) solver that coordinates SAT solving with theory reasoning
/// Implements the DPLL(T) / CDCL(T) architecture where a SAT solver
/// is augmented with theory solvers for specific domains
class cdclt_solver {
public:
    /// Result of solving
    enum class result {
        sat,      ///< Formula is satisfiable
        unsat,    ///< Formula is unsatisfiable
        unknown   ///< Solving was interrupted or inconclusive
    };
    
    /// Configuration for the CDCL(T) solver
    struct config {
        cadical_wrapper::config sat_config;          ///< Configuration for underlying SAT solver
        bool enable_theory_propagation;              ///< Enable theory propagation
        bool enable_theory_learning;                 ///< Enable learning clauses from theory
        int theory_check_frequency;                  ///< Check theory every N decisions (1 = every decision)
        
    };
    
    /// Construct a CDCL(T) solver with the given configuration
    explicit cdclt_solver(CaDiCaL::Solver* solver_,core::theories::theory_propagator* propagator,std::shared_ptr<TermManager> term_manager);
    
    /// Destructor
    ~cdclt_solver();
    
    // Non-copyable, non-movable
    cdclt_solver(const cdclt_solver&) = delete;
    cdclt_solver& operator=(const cdclt_solver&) = delete;
    cdclt_solver(cdclt_solver&&) = delete;
    cdclt_solver& operator=(cdclt_solver&&) = delete;
    
    /// Create a new Boolean variable
    /// @return Variable ID (positive integer)
    int new_boolean_variable();
    
    /// Add a clause to the solver
    /// @param literals Vector of literals forming the clause
    void add_clause(const std::vector<int>& literals);
    
    /// Solve the current formula
    /// @return Result indicating SAT, UNSAT, or UNKNOWN
    result solve();
    
    /// Check if a literal is true in the current model
    /// @param literal The literal to query
    /// @return true if the literal is true in the model
    /// @note Can only be called after solve() returns SAT
    bool is_true(int literal) const;

    void phase_literal(int lit, bool phase);
    
    /// Statistics collected during solving
    struct statistics {
        cadical_wrapper::statistics sat_stats;  ///< SAT solver statistics
        uint64_t theory_checks = 0;             ///< Number of theory consistency checks
        uint64_t theory_propagations = 0;       ///< Number of theory propagations
        uint64_t theory_conflicts = 0;          ///< Number of theory conflicts detected
        uint64_t theory_lemmas = 0;             ///< Number of theory lemmas learned
    };
    
    /// Get statistics about the solving process
    /// @return Statistics structure
    statistics get_statistics() const;
    int get_max_variable() const;
private:
    class impl;
    std::unique_ptr<impl> pimpl_;
};

} // namespace mocha::core::sat
