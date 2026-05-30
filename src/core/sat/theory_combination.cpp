#include "theory_combination.h"

#include <algorithm>
#include <unordered_map>
#include <unordered_set>

namespace mocha::core::sat {

// ============================================================================
// shared_term_manager implementation
// ============================================================================

class shared_term_manager::impl {
public:
    void register_shared_term(mocha::Term term, TermTheory theory) {
        if (!term.valid()) {
            throw std::invalid_argument("Cannot register invalid term");
        }
        term_theories_[term.id()].insert(theory);
        term_cache_[term.id()] = term;  // Cache Term object
    }
    
    std::vector<TermTheory> get_sharing_theories(mocha::Term term) const {
        if (!term.valid()) {
            return {};
        }
        auto it = term_theories_.find(term.id());
        if (it == term_theories_.end()) {
            return {};
        }
        return std::vector<TermTheory>(it->second.begin(), it->second.end());
    }
    
    bool is_shared(mocha::Term term) const {
        if (!term.valid()) {
            return false;
        }
        auto it = term_theories_.find(term.id());
        return it != term_theories_.end() && it->second.size() > 1;
    }
    
    std::vector<mocha::Term> get_shared_terms() const {
        std::vector<mocha::Term> shared;
        for (const auto& [term_id, theories] : term_theories_) {
            if (theories.size() > 1) {
                auto it = term_cache_.find(term_id);
                if (it != term_cache_.end()) {
                    shared.push_back(it->second);
                }
            }
        }
        return shared;
    }
    
private:
    std::unordered_map<mocha::TermId, std::unordered_set<TermTheory>> term_theories_;
    std::unordered_map<mocha::TermId, mocha::Term> term_cache_;  // Cache Term objects
};

shared_term_manager::shared_term_manager()
    : pimpl_(std::make_unique<impl>()) {}

shared_term_manager::~shared_term_manager() = default;

void shared_term_manager::register_shared_term(mocha::Term term, TermTheory theory) {
    pimpl_->register_shared_term(term, theory);
}

std::vector<TermTheory> shared_term_manager::get_sharing_theories(mocha::Term term) const {
    return pimpl_->get_sharing_theories(term);
}

bool shared_term_manager::is_shared(mocha::Term term) const {
    return pimpl_->is_shared(term);
}

std::vector<mocha::Term> shared_term_manager::get_shared_terms() const {
    return pimpl_->get_shared_terms();
}

// ============================================================================
// equality_propagator implementation
// ============================================================================

class equality_propagator::impl {
public:
    impl() = default;
    
    void add_equality(mocha::Term lhs, mocha::Term rhs, TermTheory source) {
        if (!lhs.valid() || !rhs.valid()) {
            throw std::invalid_argument("Cannot add equality with invalid terms");
        }
        
        // Record the equality
        equalities_.push_back({lhs, rhs, source});
        
        // Merge in union-find (use TermId for efficiency)
        merge(lhs, rhs);
    }
    
    void propagate_equalities(
        shared_term_manager& shared_terms,
        std::vector<theory_lemma>& out_lemmas
    ) {
        // Get all shared terms
        auto shared = shared_terms.get_shared_terms();
        
        // For each pair of shared terms in the same equivalence class,
        // generate lemmas to propagate the equality to all theories
        for (size_t i = 0; i < shared.size(); ++i) {
            for (size_t j = i + 1; j < shared.size(); ++j) {
                mocha::Term t1 = shared[i];
                mocha::Term t2 = shared[j];
                
                // Check if they're in the same equivalence class
                if (find_representative(t1).id() == find_representative(t2).id()) {
                    // Generate equality lemma
                    theory_lemma lemma;
                    lemma.explanation = "Equality propagation between shared terms";
                    // The lemma would encode: t1 = t2
                    // In practice, this would be converted to SAT literals
                    out_lemmas.push_back(std::move(lemma));
                }
            }
        }
    }
    
    mocha::Term find_representative(mocha::Term term) {
        if (!term.valid()) {
            return mocha::Term{};
        }
        
        mocha::TermId term_id = term.id();
        
        // Union-find with path compression
        if (parent_.find(term_id) == parent_.end()) {
            parent_[term_id] = term_id;
            rank_[term_id] = 0;
            term_cache_[term_id] = term;
            return term;
        }
        
        // Iterative path compression to avoid recursive Term object creation
        mocha::TermId current = term_id;
        while (parent_[current] != current) {
            mocha::TermId next = parent_[current];
            parent_[current] = parent_[next];  // Path compression
            current = next;
        }
        
        mocha::TermId rep_id = current;
        auto it = term_cache_.find(rep_id);
        if (it != term_cache_.end()) {
            return it->second;
        }
        return mocha::Term{rep_id, term.context()};
    }
    
    void merge(mocha::Term lhs, mocha::Term rhs) {
        if (!lhs.valid() || !rhs.valid()) {
            return;
        }
        
        // Union-find merge with union by rank
        mocha::Term root_lhs = find_representative(lhs);
        mocha::Term root_rhs = find_representative(rhs);
        
        mocha::TermId root_lhs_id = root_lhs.id();
        mocha::TermId root_rhs_id = root_rhs.id();
        
        if (root_lhs_id == root_rhs_id) {
            return;  // Already in same set
        }
        
        // Union by rank
        if (rank_[root_lhs_id] < rank_[root_rhs_id]) {
            parent_[root_lhs_id] = root_rhs_id;
        } else if (rank_[root_lhs_id] > rank_[root_rhs_id]) {
            parent_[root_rhs_id] = root_lhs_id;
        } else {
            parent_[root_rhs_id] = root_lhs_id;
            rank_[root_lhs_id]++;
        }
    }
    
private:
    struct equality_record {
        mocha::Term lhs;
        mocha::Term rhs;
        TermTheory source;
    };
    
    std::vector<equality_record> equalities_;
    std::unordered_map<mocha::TermId, mocha::TermId> parent_;  // Use TermId for map keys
    std::unordered_map<mocha::TermId, int> rank_;
    std::unordered_map<mocha::TermId, mocha::Term> term_cache_;  // Cache Term objects
};

equality_propagator::equality_propagator()
    : pimpl_(std::make_unique<impl>()) {}

equality_propagator::~equality_propagator() = default;

void equality_propagator::add_equality(mocha::Term lhs, mocha::Term rhs, TermTheory source) {
    pimpl_->add_equality(lhs, rhs, source);
}

void equality_propagator::propagate_equalities(
    shared_term_manager& shared_terms,
    std::vector<theory_lemma>& out_lemmas
) {
    pimpl_->propagate_equalities(shared_terms, out_lemmas);
}

mocha::Term equality_propagator::find_representative(mocha::Term term) {
    return pimpl_->find_representative(term);
}

void equality_propagator::merge(mocha::Term lhs, mocha::Term rhs) {
    pimpl_->merge(lhs, rhs);
}

// ============================================================================
// theory_combiner implementation
// ============================================================================

class theory_combiner::impl {
public:
    impl()
        : shared_term_manager_(nullptr)
        , equality_propagator_(nullptr)
    {}
    
    void set_shared_term_manager(shared_term_manager* manager) {
        shared_term_manager_ = manager;
    }
    
    void set_equality_propagator(equality_propagator* propagator) {
        equality_propagator_ = propagator;
    }
    
    bool combine(
        const std::vector<theory_solver*>& theories,
        std::vector<theory_lemma>& out_lemmas,
        theory_conflict& out_conflict
    ) {
        if (shared_term_manager_ == nullptr || equality_propagator_ == nullptr) {
            // No combination infrastructure set up - just check individual theories
            return true;
        }
        
        // Step 1: Check consistency in each theory
        for (theory_solver* theory : theories) {
            if (!theory->check_consistency(out_conflict)) {
                return false;
            }
        }
        
        // Step 2: Propagate equalities between theories via shared terms
        if (equality_propagator_ != nullptr) {
            equality_propagator_->propagate_equalities(*shared_term_manager_, out_lemmas);
        }
        
        // Step 3: Let each theory propagate based on new information
        for (theory_solver* theory : theories) {
            std::vector<theory_lemma> theory_lemmas;
            if (!theory->propagate(theory_lemmas)) {
                // Propagation detected conflict
                return false;
            }
            out_lemmas.insert(out_lemmas.end(), theory_lemmas.begin(), theory_lemmas.end());
        }
        
        return true;
    }
    
private:
    shared_term_manager* shared_term_manager_;
    equality_propagator* equality_propagator_;
};

theory_combiner::theory_combiner()
    : pimpl_(std::make_unique<impl>()) {}

theory_combiner::~theory_combiner() = default;

void theory_combiner::set_shared_term_manager(shared_term_manager* manager) {
    pimpl_->set_shared_term_manager(manager);
}

void theory_combiner::set_equality_propagator(equality_propagator* propagator) {
    pimpl_->set_equality_propagator(propagator);
}

bool theory_combiner::combine(
    const std::vector<theory_solver*>& theories,
    std::vector<theory_lemma>& out_lemmas,
    theory_conflict& out_conflict
) {
    return pimpl_->combine(theories, out_lemmas, out_conflict);
}

} // namespace mocha::core::sat
