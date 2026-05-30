#pragma once

#include <cstdint>
#include <memory>
#include <string>
#include <vector>

namespace mocha::core::sat {

// Forward declaration
}

namespace mocha::core::theories {
    class theory_propagator;
}

namespace mocha::core::sat {

/// Wrapper around the CaDiCaL SAT solver
/// Provides RAII semantics and a clean interface for incremental SAT solving
class cadical_wrapper {
public:
    /// Result of a solve call
    enum class result {
        sat,      ///< Formula is satisfiable
        unsat,    ///< Formula is unsatisfiable
        unknown   ///< Solving was interrupted or timeout
    };
    
    /// Configuration for the SAT solver
    struct config {
        bool enable_preprocessing;   ///< Enable preprocessing (simplification before solving)
        bool enable_inprocessing;    ///< Enable inprocessing (simplification during solving)
        int verbosity;               ///< Verbosity level (0 = quiet, higher = more verbose)
        
        // Default constructor with default values
        config() : enable_preprocessing(true), enable_inprocessing(true), verbosity(0) {}
    };
    
    /// Statistics collected during solving
    struct statistics {
        uint64_t conflicts = 0;      ///< Number of conflicts encountered
        uint64_t decisions = 0;      ///< Number of decisions made
        uint64_t propagations = 0;   ///< Number of unit propagations
        uint64_t restarts = 0;       ///< Number of restarts performed
        double time_seconds = 0.0;   ///< Total solving time in seconds
    };
    
    /// Construct a new CaDiCaL wrapper with the given configuration
    explicit cadical_wrapper(const config& cfg = {});
    
    /// Destructor - cleans up CaDiCaL solver instance
    ~cadical_wrapper();
    
    // Non-copyable, non-movable (CaDiCaL solver is tied to this object)
    cadical_wrapper(const cadical_wrapper&) = delete;
    cadical_wrapper& operator=(const cadical_wrapper&) = delete;
    cadical_wrapper(cadical_wrapper&&) = delete;
    cadical_wrapper& operator=(cadical_wrapper&&) = delete;
    
    /// Create a new Boolean variable and return its positive literal
    /// @return A fresh variable ID (positive integer)
    int new_variable();
    
    /// Get the number of variables currently allocated
    /// @return Number of variables
    int num_variables() const;
    
    /// Add a clause to the solver
    /// @param literals Vector of literals forming the clause (non-empty)
    /// @note A literal is a signed integer: positive for the variable, negative for its negation
    void add_clause(const std::vector<int>& literals);
    
    /// Add a binary clause (optimization for common case)
    /// @param lit1 First literal
    /// @param lit2 Second literal
    void add_binary_clause(int lit1, int lit2);
    
    /// Add a unit clause (single literal)
    /// @param lit The literal to assert
    void add_unit_clause(int lit);
    
    /// Solve the current formula
    /// @return Result indicating SAT, UNSAT, or UNKNOWN
    result solve();
    
    /// Solve the current formula under the given assumptions
    /// @param assumptions Vector of literals to assume true during this solve call
    /// @return Result indicating SAT, UNSAT, or UNKNOWN
    /// @note Assumptions are temporary and only apply to this solve call
    result solve_with_assumptions(const std::vector<int>& assumptions);
    
    /// Check if a literal is true in the current model
    /// @param literal The literal to query
    /// @return true if the literal is satisfied in the model, false otherwise
    /// @note Can only be called when the last solve() returned SAT
    bool is_true(int literal) const;
    
    /// Get the truth value of a literal in the current model
    /// @param literal The literal to query
    /// @return -1 (false), 0 (undefined), or 1 (true)
    /// @note Can only be called when the last solve() returned SAT
    int literal_value(int literal) const;
    
    /// Extract the complete model (assignment for all variables)
    /// @return Vector where index i contains the value of variable i+1
    /// @note Can only be called when the last solve() returned SAT
    std::vector<int> get_model() const;
    
    /// Get the subset of assumptions that caused unsatisfiability
    /// @return Vector of literals from the assumptions that are in the unsat core
    /// @note Can only be called when the last solve_with_assumptions() returned UNSAT
    std::vector<int> get_failed_assumptions() const;
    
    /// Push a new assumption level (for incremental solving)
    /// @note CaDiCaL doesn't support push/pop directly, this is implemented via assumptions
    void push();
    
    /// Pop the last assumption level
    /// @note This is a no-op in the current implementation as assumptions are temporary
    void pop();
    
    /// Get statistics about the solving process
    /// @return Statistics structure with counters and timing information
    statistics get_statistics() const;
    
    /// Print statistics to stdout
    void print_statistics() const;
    
    /// Set a CaDiCaL option
    /// @param name Option name (e.g., "verbose")
    /// @param value Option value
    void set_option(const std::string& name, int value);
    
    /// Set the theory propagator for theory integration
    /// @param propagator Pointer to theory propagator (must remain valid)
    void set_theory_propagator(mocha::core::theories::theory_propagator* propagator);
    
private:
    class impl;
    std::unique_ptr<impl> pimpl_;
};

} // namespace mocha::core::sat
