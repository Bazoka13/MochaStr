#include "arith_solver.h"


#include "mocha/preprocessing/assertions.h"
#include "mocha/preprocessing/preprocessor.h"

#include "utils/trace/trace.h"

#include <iostream>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <tuple>
#include <unordered_set>

using TermManager = mocha::core::term::TermManager;
using Assertions = mocha::preprocessing::Assertions;

namespace mocha::theories::arith {

void arith_theory_solver::notify_assignment(core::theories::literal_id lit, bool value) {
    // No-op for now
}
void arith_theory_solver::notify_backtrack(uint32_t level) {
    // No-op for now
}
void arith_theory_solver::notify_new_decision_level() {
    // No-op for now
}
int arith_theory_solver::check_consistency(core::theories::theory_conflict& out_conflict) {
    // For now, we assume the arithmetic constraints are always consistent.
    // In a full implementation, this would involve checking the current set of arithmetic assertions for consistency.
    return 10; // T-consistent
}

void arith_theory_solver::build_comparison(mocha::Term term) {
    // built_terms_.insert(term);
    // auto children = term_children(term);
    // Term less = children[0];
    // Term more = children[1];
    // if(term_kind(term)==Kind::GEQ||term_kind(term)==Kind::GT){
    //     std::swap(less, more);
    // }
    // if(term_kind(term)==Kind::GT||term_kind(term)==Kind::LT){
    //     Term eq_term = term_manager_->mk_eq(less, more);
    //     int lit = cnf_container_->get_or_create_literal(eq_term);
    //     int self_lit = cnf_container_->get_or_create_literal(term);
    //     cnf_container_->add_cnf_clause({-self_lit, -lit});
    // }
    
}

void arith_theory_solver::replace_axiom(mocha::Term& term) {
    // No-op for now since we don't have any axioms to replace
}

void arith_theory_solver::build_ite(mocha::Term term) {
    // built_terms_.insert(term);
    // auto children = term_children(term);
    // Term condition = children[0];
    // Term then_term = children[1];
    // Term else_term = children[2];
    // if(term_is_bool_literal(condition)){
    //     Term replacement = term_bool_value(condition) ? then_term : else_term;
    //     cnf_container_->replace_literal(term, replacement);
    // }
}

void arith_theory_solver::build_axiom(mocha::Term term) {
    if(built_terms_.find(term)!=built_terms_.end()) return;
    TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(term.context()));
    Kind kind = term_kind(term);
    
    switch (kind) {
        case Kind::LEQ:
        case Kind::LT:
        case Kind::GEQ:
        case Kind::GT:
            build_comparison(term);
            break;
        case Kind::ITE:
            build_ite(term);
            break;
        default:
            break; // Ignore non-arithmetic terms
    }
}

    std::unique_ptr<core::theories::theory_solver> make_arith_theory_solver(){
        return std::make_unique<arith_theory_solver>();
    }
} // namespace mocha::theories::arith
