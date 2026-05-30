#pragma once

#include <vector>
#include <unordered_map>
#include <optional>
#include <memory>

#include "mocha/api/term.h"
#include "mocha/theories/strings/string_constraint.h"

namespace mocha::theories::strings {

// Union-find based equality graph for string terms
class arrangement_graph {
public:
    arrangement_graph();
    ~arrangement_graph();
    
    // Non-copyable, movable
    arrangement_graph(const arrangement_graph&) = delete;
    arrangement_graph& operator=(const arrangement_graph&) = delete;
    arrangement_graph(arrangement_graph&&) noexcept;
    arrangement_graph& operator=(arrangement_graph&&) noexcept;
    
    // Add equality constraint
    void add_equality(mocha::Term lhs, mocha::Term rhs, int source_literal);
    
    std::vector<std::vector<Term>> get_equivalence_class();

    // Add disequality constraint
    int add_disequality(mocha::Term lhs, mocha::Term rhs, int source_literal);
    // 0: can be add 20: confilict 10: satisified already
    
    // Find representative (union-find)
    mocha::Term find(mocha::Term term);
    
    void build_var_to_eq();
    // Merge equivalence classes
    void merge(mocha::Term lhs, mocha::Term rhs);
    
    // Check if two terms are equal
    bool are_equal(mocha::Term lhs, mocha::Term rhs);
    
    // Detect conflicts (equality + disequality for same terms)
    struct conflict_info {
        mocha::Term lhs;
        mocha::Term rhs;
        std::vector<int> equality_reasons;
        std::vector<int> disequality_reasons;
    };
    std::optional<conflict_info> find_conflict();
    
    bool check_conflict();

    // Get all equalities in current arrangement
    std::vector<std::pair<mocha::Term, mocha::Term>> get_equalities() const;

    
    
    // Backtracking support
    void push();
    void pop();

    void reset();
    void add_edge(int u, int v);
private:
    class impl;
    std::unique_ptr<impl> pimpl_;
};

} // namespace mocha::theories::strings