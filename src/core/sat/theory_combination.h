#pragma once

#include <cstdint>
#include <memory>
#include <vector>

#include "mocha/api/term.h"
#include "core/theories/theory_interface.h"

namespace mocha::core::sat {

// Type aliases for compatibility
using literal_id = core::theories::literal_id;
using theory_solver = core::theories::theory_solver;
using theory_lemma = core::theories::theory_lemma;
using theory_conflict = core::theories::theory_conflict;

/// Shared term manager for Nelson-Oppen style theory combination
/// Tracks terms that are shared between multiple theories
class shared_term_manager {
public:
    shared_term_manager();
    ~shared_term_manager();
    
    // Non-copyable, non-movable
    shared_term_manager(const shared_term_manager&) = delete;
    shared_term_manager& operator=(const shared_term_manager&) = delete;
    shared_term_manager(shared_term_manager&&) = delete;
    shared_term_manager& operator=(shared_term_manager&&) = delete;
    
    /// Register a term as being handled by a specific theory
    /// @param term The term to register
    /// @param theory The theory ID that handles this term
    void register_shared_term(mocha::Term term, TermTheory theory);
    
    /// Get all theories that share a particular term
    /// @param term The term to query
    /// @return Vector of theory IDs that handle this term
    std::vector<TermTheory> get_sharing_theories(mocha::Term term) const;
    
    /// Check if a term is shared between multiple theories
    /// @param term The term to check
    /// @return true if the term is handled by more than one theory
    bool is_shared(mocha::Term term) const;
    
    /// Get all shared terms
    /// @return Vector of all terms shared between theories
    std::vector<mocha::Term> get_shared_terms() const;
    
private:
    class impl;
    std::unique_ptr<impl> pimpl_;
};

/// Equality propagator for Nelson-Oppen
/// Maintains equivalence classes and propagates equalities between theories
class equality_propagator {
public:
    equality_propagator();
    ~equality_propagator();
    
    // Non-copyable, non-movable
    equality_propagator(const equality_propagator&) = delete;
    equality_propagator& operator=(const equality_propagator&) = delete;
    equality_propagator(equality_propagator&&) = delete;
    equality_propagator& operator=(equality_propagator&&) = delete;
    
    /// Register an equality derived by a theory
    /// @param lhs Left-hand side term
    /// @param rhs Right-hand side term
    /// @param source Theory ID that derived this equality
    void add_equality(mocha::Term lhs, mocha::Term rhs, TermTheory source);
    
    /// Propagate equalities to other theories
    /// @param shared_terms Manager tracking shared terms
    /// @param out_lemmas Output vector for theory lemmas encoding equalities
    void propagate_equalities(
        shared_term_manager& shared_terms,
        std::vector<theory_lemma>& out_lemmas
    );
    
    /// Find the representative of a term's equivalence class (union-find)
    /// @param term The term to find
    /// @return The representative term of the equivalence class
    mocha::Term find_representative(mocha::Term term);
    
    /// Merge two equivalence classes
    /// @param lhs First term
    /// @param rhs Second term
    void merge(mocha::Term lhs, mocha::Term rhs);
    
private:
    class impl;
    std::unique_ptr<impl> pimpl_;
};

/// Main theory combination coordinator
/// Implements Nelson-Oppen style theory combination
class theory_combiner {
public:
    theory_combiner();
    ~theory_combiner();
    
    // Non-copyable, non-movable
    theory_combiner(const theory_combiner&) = delete;
    theory_combiner& operator=(const theory_combiner&) = delete;
    theory_combiner(theory_combiner&&) = delete;
    theory_combiner& operator=(theory_combiner&&) = delete;
    
    /// Set the shared term manager
    /// @param manager Pointer to shared term manager (must remain valid)
    void set_shared_term_manager(shared_term_manager* manager);
    
    /// Set the equality propagator
    /// @param propagator Pointer to equality propagator (must remain valid)
    void set_equality_propagator(equality_propagator* propagator);
    
    /// Combine theories using Nelson-Oppen approach
    /// @param theories Vector of theory solvers to combine
    /// @param out_lemmas Output vector for theory lemmas
    /// @param out_conflict Output conflict if theories are incompatible
    /// @return true if theories are compatible, false if conflict detected
    bool combine(
        const std::vector<theory_solver*>& theories,
        std::vector<theory_lemma>& out_lemmas,
        theory_conflict& out_conflict
    );
    
private:
    class impl;
    std::unique_ptr<impl> pimpl_;
};

} // namespace mocha::core::sat
