#pragma once

#include <cstdint>
#include <memory>
#include <string>
#include <vector>
#include <set>
#include <cadical.hpp>
// #include <tracer.hpp>

#include "mocha/api/term.h"
#include "core/sat/cnf_container.h"
#include "core/sat/cnf_mapper.h"
#include "core/term/term_impl.h"

using TermManager = mocha::core::term::TermManager;
namespace mocha::core::sat {
class cnf_container;
}

namespace mocha::core::theories {

// Forward declarations for theory integration
using literal_id = int;

/// Theory lemma: clause learned from theory reasoning
struct theory_lemma {
    std::vector<literal_id> clause;   ///< The learned clause
    std::string explanation;          ///< Human-readable explanation for debugging
};

/// Theory conflict: explanation for inconsistency detected by theory
struct theory_conflict {
    std::vector<literal_id> conflict_clause;  ///< Clause explaining the conflict
    std::string reason;                       ///< Human-readable reason for debugging
};

/// Abstract interface for theory solvers
/// Theory solvers implement domain-specific reasoning (e.g., strings, arithmetic)
class theory_solver {
public:
    virtual ~theory_solver() = default;
    
    /// Get unique identifier for this theory
    /// @return Theory ID
    virtual TermTheory id() const = 0;
    
    /// Get human-readable name of this theory
    /// @return Theory name (e.g., "strings", "linear_arithmetic")
    virtual std::string name() const = 0;
    
    /// Check if this theory handles the given term
    /// @param term Term to check
    /// @return true if this theory is responsible for reasoning about this term
    virtual bool is_theory_term(mocha::Term term) const = 0;
    /// Perform theory propagation
    /// @param out_lemmas Output vector for theory lemmas to be added
    /// @return true if propagation succeeded, false if a conflict was detected
    virtual bool propagate(std::vector<theory_lemma>& out_lemmas) = 0;
    
    /// Check theory consistency
    /// @param out_conflict Output conflict explanation if inconsistent
    /// @return true if consistent, false if inconsistent
    virtual int check_consistency(theory_conflict& out_conflict) = 0;

    /// Core consistency check after any pre-check logic
    /// @param out_conflict Output conflict explanation if inconsistent
    /// @return true if consistent, false if inconsistent
    virtual int check_core(theory_conflict& out_conflict) = 0;
    
    
    /// Push a new reasoning context
    virtual void push() = 0;
    
    /// Pop the last reasoning context
    virtual void pop() = 0;
    
    /// Notify theory of a literal assignment from the SAT solver
    /// @param lit Literal that was assigned
    /// @param value Truth value assigned
    virtual void notify_assignment(literal_id lit, bool value) = 0;
    
    /// Notify theory that backtracking occurred
    /// @param level Decision level backtracked to
    virtual void notify_backtrack(uint32_t level) = 0;

    virtual void notify_new_decision_level()=0;

    virtual void build_axiom(Term term)=0;
    virtual void replace_axiom(Term& term)=0;
    
    /// Print theory-specific statistics
    virtual void print_statistics() const {}
    virtual void set_literal_mapping(const std::unordered_map<core::theories::literal_id, mocha::Term>& lit_to_term) {}
    virtual void set_cnf_container(core::sat::cnf_container* c_container){}
    virtual void set_term_manager(std::shared_ptr<TermManager> term_manager){}
};

/// Theory propagator: manages communication between SAT solver and theory solvers
class theory_propagator: public CaDiCaL::ExternalPropagator, public CaDiCaL::FixedAssignmentListener{
public:
    theory_propagator(CaDiCaL::Solver* solver_,std::shared_ptr<TermManager> term_manager);
    ~theory_propagator();
    
    void build_axiom(mocha::Term term);
    void replace_axiom(mocha::Term& term);
    void register_theory(std::unique_ptr<theory_solver> solver);
    void register_cnf_container(core::sat::cnf_container* cnf_container);
    Term get_term(literal_id lit) const;
    literal_id get_literal(mocha::Term term) const;
    // void set_literal_mapping(const std::unordered_map<literal_id, mocha::Term>& lit_to_term,
    //                          const std::unordered_map<mocha::Term, literal_id>& term_to_lit);
    void set_cnf_mapper();
    void notify_assignment (const std::vector<int> &lits) override;
    void notify_fixed_assignment (int) override;
    void notify_new_decision_level ()override;
    void notify_backtrack (size_t new_level) override;
    bool cb_check_found_model (const std::vector<int> &model) override;
    int cb_decide () override;
    int cb_propagate () override;
    int cb_add_reason_clause_lit (int propagated_lit) override;
    bool cb_has_external_clause (bool &is_forgettable) override;
    int cb_add_external_clause_lit () override;
    struct statistics {
        uint64_t propagations = 0;     
        uint64_t conflicts = 0;         
        uint64_t theory_checks = 0;  
        uint64_t notifys = 0; 
    };
    statistics get_statistics() const;
    
private:
    class impl;
    std::unique_ptr<impl> pimpl_;
};

} // namespace mocha::core::theories
