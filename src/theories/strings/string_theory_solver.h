#pragma once

#include <memory>
#include <string>
#include <vector>
#include <unordered_map>

#include "mocha/api/term.h"
#include "core/theories/theory_interface.h"
#include "core/term/term_impl.h"
#include "mocha/preprocessing/rewriter/rewrite_rule.h"


namespace mocha::theories::strings {

class string_theory_solver : public core::theories::theory_solver {
public:
    string_theory_solver();
    ~string_theory_solver() override;
    
    // Non-copyable, movable
    string_theory_solver(const string_theory_solver&) = delete;
    string_theory_solver& operator=(const string_theory_solver&) = delete;
    string_theory_solver(string_theory_solver&&) noexcept;
    string_theory_solver& operator=(string_theory_solver&&) noexcept;
    
    // Theory identification
    TermTheory id() const override;
    std::string name() const override;
    
    bool is_theory_term(mocha::Term term) const override;
    
    // Theory reasoning callbacks
    bool propagate(std::vector<core::theories::theory_lemma>& out_lemmas) override;
    int check_consistency(core::theories::theory_conflict& out_conflict) override;
    int check_core(core::theories::theory_conflict& out_conflict) override;
    
    // Incremental solving
    void push() override;
    void pop() override;
    
    void extract_constraints(bool use_new = false);
    void explore_var_len();
    // Notify theory of literal assignments (from SAT solver)
    void notify_assignment(core::theories::literal_id lit, bool value) override;
    void notify_backtrack(uint32_t level) override;
    void notify_new_decision_level() override;
    void set_literal_mapping(const std::unordered_map<core::theories::literal_id, mocha::Term>& lit_to_term) override;
    void set_cnf_container(core::sat::cnf_container* c_container) override;
    // Statistics
    void print_statistics() const override;
    void build_axiom(mocha::Term term) override;
    void replace_axiom(mocha::Term& term) override;
    void build_contains(const Term& term);
    void build_not_contains(const Term& term);
    void build_replace_all(const Term& term);
    void build_replace_re(const Term& term);
    void build_replace_re_all(const Term& term);
    void build_replace(const Term& term);
    void build_str_in_re(const Term& term,bool negative=false);
    void build_str_length(const Term& term);
    void build_str_indexof(const Term& term);
    void build_str_substr(const Term& term);
    void build_str_prefixof(const Term& term);
    void build_str_suffixof(const Term& term);
    void build_conversion(const Term& term);
    void build_comparison(const Term& term);
    void build_ite(const Term& term);
    void tightest_prefix(const Term& s, const Term& x, std::vector<int> neg_assumptions);
    void set_term_manager(std::shared_ptr<TermManager> term_manager) override;
    void length_imply();
private:
    class impl;
    std::unique_ptr<impl> pimpl_;
};

// Factory function
std::unique_ptr<core::theories::theory_solver> make_string_theory_solver();

} // namespace mocha::theories::strings
