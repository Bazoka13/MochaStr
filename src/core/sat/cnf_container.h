#pragma once

#include <cstdint>
#include <memory>
#include <vector>
#include <set>
#include <unordered_set>

#include "mocha/api/term.h"

namespace mocha::core::term {
class TermManager;
}

namespace mocha::core::sat {

// Forward declarations to break circular dependency
class cdclt_solver;
class cnf_mapper;

using Clause = std::vector<int>;
using Literal = int;

class cnf_container {
public:
    cnf_container(cdclt_solver* solver, mocha::core::term::TermManager* term_manager);
    ~cnf_container();

    // Non-copyable, non-movable
    cnf_container(const cnf_container&) = delete;
    cnf_container& operator=(const cnf_container&) = delete;
    cnf_container(cnf_container&&) = delete;
    cnf_container& operator=(cnf_container&&) = delete;

    int get_or_create_literal(Term term, bool check_cached = false);

    bool contains_literal(Term term) const;
    std::unordered_set<Term> get_comp();
    void and_literal( Term term);
    void or_literal( Term term);
    void xor_literal( Term term);
    void eq_literal( Term term);
    void ite_literal( Term term);
    void atom_literal( Term term);

    Literal build_cnf_literal( Term term, bool is_neg);

    void convert_and(Term term, bool is_neg);
    void convert_or(Term term, bool is_neg);
    void convert_ite(Term term, bool is_neg);
    void convert_xor(Term term, bool is_neg);
    void convert_eq(Term term, bool is_neg);

    void phase_literal(Literal lit, bool phase);

    void add_clause(const Clause& clause);
    void convert_to_cnf(Term term, bool is_neg = false,bool is_assertion = false);
    void add_cnf_clause(const std::vector<int>& clause);
    cnf_mapper* get_cnf_mapper();
    bool satisfiable(std::vector<int>& model_);
    std::vector<Clause> data();
    bool is_assertion_literal(int lit);
    std::vector<int> get_edges(int lit);
    void add_edge(int parent, int child);
    std::set<int> get_assertions();
    void insert_assertion(int lit);
    void observe_literal(int lit);// for now we only care about the relevancy of initial assertions
    bool is_observed(int lit);
private:
    class impl;
    std::unique_ptr<impl> pimpl_;
};

} // namespace mocha::core::sat
