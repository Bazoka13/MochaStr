#pragma once

#include <memory>
#include <string>
#include <vector>
#include <unordered_map>

#include "mocha/api/term.h"
#include "core/theories/theory_interface.h"
#include "core/term/term_impl.h"
#include "mocha/preprocessing/rewriter/rewrite_rule.h"


namespace mocha::theories::arith {

class arith_theory_solver : public core::theories::theory_solver {
    public:
        arith_theory_solver() = default;
        ~arith_theory_solver() override = default;
        
        // Non-copyable, movable
        arith_theory_solver(const arith_theory_solver&) = delete;
        arith_theory_solver& operator=(const arith_theory_solver&) = delete;
        arith_theory_solver(arith_theory_solver&&) noexcept;
        arith_theory_solver& operator=(arith_theory_solver&&) noexcept;
        
        // Theory identification
        TermTheory id() const override{
            return TermTheory::Arith;
        }
        std::string name() const override{
            return "Arith";
        }
        
        bool is_theory_term(mocha::Term term) const override{
            return term_theory(term) == TermTheory::Arith;
        }
        bool propagate(std::vector<core::theories::theory_lemma>& out_lemmas) override{
            return false;
        }
        
        void set_term_manager(std::shared_ptr<TermManager> term_manager) override{
            term_manager_ = term_manager;
        }
        void notify_assignment(core::theories::literal_id lit, bool value) override;
        void notify_backtrack(uint32_t level) override;
        void notify_new_decision_level() override;
        int check_consistency(core::theories::theory_conflict& out_conflict) override;
        int check_core(core::theories::theory_conflict& out_conflict) override { return 0; }
        void push() override {}
        void pop() override {}
        void build_axiom(mocha::Term term) override;
        void build_ite(mocha::Term term);
        void replace_axiom(mocha::Term& term) override;
        void build_comparison(mocha::Term term);
        void set_cnf_container(core::sat::cnf_container* c_container) override{
            cnf_container_ = c_container;
        }
    private:
        std::shared_ptr<TermManager> term_manager_= nullptr;
        std::set<int> ignore_terms;
        std::set<Term> built_terms_;
        core::sat::cnf_container* cnf_container_{nullptr};
        
    };

    std::unique_ptr<core::theories::theory_solver> make_arith_theory_solver();
}