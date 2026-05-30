#include "cnf_container.h"

#include <cstdint>
#include <memory>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <iostream>
#include <vector>
#include <algorithm>

#include "cnf_mapper.h"
#include "cadical.hpp"
#include "cdclt_solver.h"
#include "core/term/term_impl.h"
#include "core/types/type_system.h"
#include "mocha/api/term.h"
#include "utils/logging/jsonl_logger.h"
#include "utils/trace/trace.h"

namespace mocha::core::sat {

class cnf_container::impl {
public:
    impl(cdclt_solver* solver, TermManager* term_manager)
        : cdclt_solver_(solver),
          term_manager_(term_manager),
          mapper_(std::make_unique<cnf_mapper>()) {}

    ~impl() = default;


    int get_or_create_literal(Term term, bool check_cached) {
        if(term_kind(term) == Kind::NOT){
            return -get_or_create_literal(mocha::term_children(term)[0], check_cached);
        }
        if(term_kind(term)==Kind::LEQ){
            comp.insert(term);
            Term geq = term_manager_->mk_geq(term_children(term)[1],term_children(term)[0]);

            if (mapper_->contains(geq)) {
                return (*mapper_)[geq];
            }
            // Term gt = term_manager_->mk_gt(term_children(term)[0],term_children(term)[1]);
            // if (mapper_->contains(gt)) {
            //     return (*mapper_)[gt];
            // }
        }
        if(term_kind(term)==Kind::LT){
            comp.insert(term);
            Term geq = term_manager_->mk_gt(term_children(term)[1],term_children(term)[0]);
             if (mapper_->contains(geq)) {
                return (*mapper_)[geq];
            }
        }
        if(term_kind(term)==Kind::GT){
            comp.insert(term);
            Term geq = term_manager_->mk_lt(term_children(term)[1],term_children(term)[0]);
             if (mapper_->contains(geq)) {
                return (*mapper_)[geq];
            }
        }
        if(term_kind(term)==Kind::GEQ){
            comp.insert(term);
            Term geq = term_manager_->mk_leq(term_children(term)[1],term_children(term)[0]);
             if (mapper_->contains(geq)) {
                return (*mapper_)[geq];
            }
        }
        if(term_kind(term) == Kind::EQ){
            // std::cout<<"Getting literal for EQ term: " << term_to_string(term) << "\n";
            if (mapper_->contains(term)) {
                return (*mapper_)[term];
            }
            Term rev = term_manager_->mk_eq(mocha::term_children(term)[1],mocha::term_children(term)[0]);
            // std::cout<<"Getting literal for reversed EQ term: " << term_to_string(rev) << "\n";
            if (mapper_->contains(rev)) {
                return (*mapper_)[rev];
            }
        }else{
            if (mapper_->contains(term)) {
                return (*mapper_)[term];
            }
        }
        if (check_cached) {
            return -1;
            // std::cout<<"Literal for term not found in cache: " << term_to_string(term) << "\n";
            // throw std::invalid_argument("cnf_container: Literal for term not found in cache");
        }

        // Create new literal
        // std::cout<<"Creating new literal for term: " << term_to_string(term) << "\n";
        int lit = cdclt_solver_->new_boolean_variable();
        mapper_->insert(term, lit);
        if(term_kind(term) == Kind::EQ){
            Term rev = term_manager_->mk_eq(mocha::term_children(term)[1],mocha::term_children(term)[0]);
            mapper_->insert(rev, lit);
        }
        // auto neg_term = term_kind(term) == Kind::NOT
        //                     ? mocha::term_children(term)[0]
        //                     : term_manager_->mk_not(term);
        // if (!mapper_->contains(neg_term)) {
        //     int neg_lit = -lit;
        //     mapper_->insert(neg_term, neg_lit);
        // }
        auto node = term_manager_->node(term.id());
        if (term == term_manager_->kTrue()) {
            cdclt_solver_->add_clause({lit});
        }
        if (term == term_manager_->kFalse()) {
            cdclt_solver_->add_clause({-lit});
        }
        return lit;
    }

    void and_literal(Term term) {
        int term_lit = get_or_create_literal(term, false);
        auto term_children = mocha::term_children(term);
        for (const auto& child : term_children) {
            int child_lit = get_or_create_literal(child, true);
            // -term_lit | child_lit
            Clause clause;
            clause.push_back(-term_lit);
            clause.push_back(child_lit);
            add_clause(clause);
        }
        // term_lit | -child_lit_1 | -child_lit_2 | ...
        Clause clause;
        for (const auto& child : term_children) {
            int child_lit = get_or_create_literal(child, true);
            clause.push_back(-child_lit);
        }
        clause.push_back(term_lit);
        add_clause(clause);
    }

    void or_literal(Term term) {
        int term_lit = get_or_create_literal(term, false);
        auto term_children = mocha::term_children(term);
        for (const auto& child : term_children) {
            int child_lit = get_or_create_literal(child, true);
            // term_lit | -child_lit
            Clause clause;
            clause.push_back(term_lit);
            clause.push_back(-child_lit);
            add_clause(clause);
        }
        // -term_lit | child_lit_1 | child_lit_2 | ...
        Clause clause;
        for (const auto& child : term_children) {
            int child_lit = get_or_create_literal(child, true);
            clause.push_back(child_lit);
        }
        clause.push_back(-term_lit);
        add_clause(clause);
    }

    void xor_literal(Term term) {
        int term_lit = get_or_create_literal(term, false);
        auto term_children = mocha::term_children(term);
        if (term_children.size() != 2) {
            throw std::invalid_argument("XOR term must have exactly two children");
        }
        int child_lit_1 = get_or_create_literal(term_children[0], true);
        int child_lit_2 = get_or_create_literal(term_children[1], true);
        add_clause({-term_lit, child_lit_1, child_lit_2});
        add_clause({-term_lit, -child_lit_1, -child_lit_2});
        add_clause({term_lit, -child_lit_1, child_lit_2});
        add_clause({term_lit, child_lit_1, -child_lit_2});
    }

    void eq_literal( Term term) {
        int term_lit = get_or_create_literal(term, false);
        auto term_children = mocha::term_children(term);
        if (term_children.size() != 2)
            throw std::invalid_argument("EQ term must have exactly two children");
        int child_lit_1 = get_or_create_literal(term_children[0], true);
        int child_lit_2 = get_or_create_literal(term_children[1], true);
        add_clause({-term_lit, child_lit_1, -child_lit_2});
        add_clause({-term_lit, -child_lit_1, child_lit_2});
        add_clause({term_lit, child_lit_1, child_lit_2});
        add_clause({term_lit, -child_lit_1, -child_lit_2});
    }

    void ite_literal( Term term) {
        int term_lit = get_or_create_literal(term, false);
        auto term_children = mocha::term_children(term);
        if (term_children.size() != 3) {
            throw std::invalid_argument("ITE term must have exactly three children");
        }
        int cond_lit = get_or_create_literal(term_children[0], true);
        int then_lit = get_or_create_literal(term_children[1], true);
        int else_lit = get_or_create_literal(term_children[2], true);
        add_clause({-term_lit, then_lit, else_lit});
        add_clause({-term_lit, -cond_lit, then_lit});
        add_clause({-term_lit, cond_lit, else_lit});

        add_clause({term_lit, -then_lit, -else_lit});
        add_clause({term_lit, -cond_lit, -then_lit});
        add_clause({term_lit, cond_lit, -else_lit});
    }

    void atom_literal( Term term) { get_or_create_literal(term, false); }

    // recursively convert term to clauses
    Literal build_cnf_literal(Term term, bool is_neg) {
        // utils::Trace("cnf") << "Building CNF literal for term " << term_to_string(term)
        //                     << (is_neg ? " (negated)" : "") << "\n";
        // cache for recursively
        std::vector<Term> stack;
        stack.push_back(term);
        std::unordered_map<Term, bool> is_built;
        while (!stack.empty()) {
            auto current = stack.back();
            // todo:
            if (mapper_->contains(current)) {
                is_built[current] = true;
                stack.pop_back();
                continue;
            }
            if (is_built.find(current) == is_built.end()) {
                is_built[current] = false; // mark as visiting, check children first
                auto children = mocha::term_children(current);
                Kind k = mocha::term_kind(current);
                if (k == Kind::NOT || k == Kind::XOR || k == Kind::ITE ||
                    k == Kind::OR || k == Kind::AND ||
                    (k == Kind::EQ &&
                     mocha::term_theory(current) == mocha::TermTheory::Bool)) {
                    for (auto it = children.rbegin(); it != children.rend(); ++it) {
                        stack.push_back(*it);
                    }
                }
                continue;
            } else if (!is_built[current]) {
                Kind k = mocha::term_kind(current);
                is_built[current] = true; // mark as built
                switch (k) {
                case Kind::AND:
                    and_literal(current);
                    break;
                case Kind::OR:
                    or_literal(current);
                    break;
                case Kind::ITE:
                    ite_literal(current);
                    break;
                case Kind::XOR:
                    xor_literal(current);
                    break;
                case Kind::NOT:
                    if (!is_built[mocha::term_children(current)[0]]) {
                        throw std::invalid_argument("Child term not built before NOT");
                    }
                    break;
                default:
                    // eq with bool theory
                    if (k == Kind::EQ &&
                        mocha::term_theory(current) == mocha::TermTheory::Bool) {
                        eq_literal(current);
                    } else {
                        // atom
                        atom_literal(current);
                    }
                    break;
                }
            }
            // not end and already built
            stack.pop_back();
        }

        // Return the literal for the term
        int lit = get_or_create_literal(term, true);
        // utils::Trace("cnf") << "Term " << term_to_string(term) << " mapped to literal "
        //                     << lit << (is_neg ? " (negated)" : "") << "\n";
        return is_neg ? -lit : lit;
    }

    void convert_and(Term term, bool is_neg) {
        if (!is_neg) {
            // conjunction
            auto term_children = mocha::term_children(term);
            for (const auto& child : term_children) {
                convert_to_cnf(child, is_neg);
            }
        } else {
            // disjunction
            auto term_children = mocha::term_children(term);
            Clause disj_clauses;
            for (const auto& child : term_children) {
                disj_clauses.push_back(build_cnf_literal(child, is_neg));
            }
            add_clause(disj_clauses);
        }
    }

    void convert_or(Term term, bool is_neg) {
        if (!is_neg) {
            auto term_children = mocha::term_children(term);
            Clause clauses;
            for (const auto& child : term_children) {
                clauses.push_back(build_cnf_literal(child, false));
            }
            add_clause(clauses);
        } else {
            auto term_children = mocha::term_children(term);
            for (const auto& child : term_children) {
                convert_to_cnf(child, is_neg);
            }
        }
    }

    void convert_ite(Term term, bool is_neg) {
        auto term_children = mocha::term_children(term);
        if (term_children.size() != 3)
            throw std::invalid_argument("ITE term must have exactly three children");
        Literal p = build_cnf_literal(term_children[0], false);
        Literal q = build_cnf_literal(term_children[1], is_neg);
        Literal r = build_cnf_literal(term_children[2], is_neg);
        add_clause({-p, q});
        add_clause({p, r});
    }

    void convert_xor(Term term, bool is_neg) {
        auto term_children = mocha::term_children(term);
        if (term_children.size() != 2) {
            throw std::invalid_argument("XOR term must have exactly two children");
        }
        int child_lit_1 = build_cnf_literal(term_children[0], false);
        int child_lit_2 = build_cnf_literal(term_children[1], false);
        if (!is_neg) {
            add_clause({-child_lit_1, -child_lit_2});
            add_clause({child_lit_1, child_lit_2});
        } else {
            add_clause({-child_lit_1, child_lit_2});
            add_clause({child_lit_1, -child_lit_2});
        }
    }

    void convert_eq(Term term, bool is_neg) {

        auto term_children = mocha::term_children(term);
        if (term_children.size() != 2)
            throw std::invalid_argument("EQ term must have exactly two children");
        int child_lit_1 = build_cnf_literal(term_children[0], false);
        int child_lit_2 = build_cnf_literal(term_children[1], false);
        if (!is_neg) {
            add_clause({-child_lit_1, child_lit_2});
            add_clause({child_lit_1, -child_lit_2});
        } else {
            add_clause({-child_lit_1, -child_lit_2});
            add_clause({child_lit_1, child_lit_2});
        }
    }

    void add_clause(const Clause& clause) { 
        // for(int lit:clause){
        //     std::cout<<lit<<" ";
        // }
        // std::cout<<"\n";
        cnf_clauses_.push_back(clause); 
    }

    void convert_to_cnf(Term term, bool is_neg= false,bool is_assertion= false) {
        if (!term.valid()) {
            throw std::invalid_argument("Cannot convert invalid term to CNF");
        }
        int root = get_or_create_literal(term,false);
        if(!is_neg)
            add_clause({root});
        else{
            add_clause({-root});
        }
        auto node = term_manager_->node(term.id());
        Kind kind = node.kind;
        switch (kind) {
        case Kind::AND:
            convert_and(term, is_neg);
            break;
        case Kind::OR:
            convert_or(term, is_neg);
            // for(const auto& child:mocha::term_children(term)){
            //     if(is_assertion){
            //         int child_lit = build_cnf_literal(child, false);
            //         assertion_literals_.insert(child_lit);
            //     }
            // }
            break;
        case Kind::XOR:
            convert_xor(term, is_neg);
            break;
        case Kind::ITE:
            convert_ite(term, is_neg);
            break;
        case Kind::NOT:
            convert_to_cnf(term_children(term)[0], !is_neg,is_assertion);
            return;
        case Kind::EQ:
            // if (mocha::term_theory(term) == mocha::TermTheory::Bool) {
            if (mocha::term_is_bool(mocha::term_children(term)[0])) {
                convert_eq(term, is_neg);
                break;
            }
            [[fallthrough]];
        default:
            Literal lit = build_cnf_literal(term, is_neg);
            
            // if(is_assertion){
            //     int term_lit = get_or_create_literal(term, true);
            //     if(is_neg)term_lit = -term_lit;
            //     add_clause({term_lit});
            // }   
            add_clause({lit});
            break;
        }
    }
    void add_cnf_clause(const std::vector<int>& clause) {
        cnf_clauses_.push_back(clause);
        cdclt_solver_->add_clause(clause);
    }
    void phase_literal(Literal lit, bool phase) {
        cdclt_solver_->phase_literal(lit, phase);
    }

    std::vector<Clause> data() { return cnf_clauses_; }
    cnf_mapper* get_cnf_mapper() { return mapper_.get(); }

    bool satisfiable(std::vector<int>& model_) {
        //model: a model consists of literals are true
        //return true if all clauses are satisfied by the model
        // maybe not complete, but we only check the literals in the model, if any clause is not satisfied by the model, return false, otherwise return true
        std::unordered_set<int> model(model_.begin(), model_.end());
        std::vector<int> new_model_;
        auto print_clause = [&](const Clause& clause){
            std::cout << "(";
            for (size_t i = 0; i < clause.size(); ++i) {
                Term term =mapper_->operator[](abs(clause[i]));
                if(clause[i] < 0){
                    term = term_manager_->mk_not(term);
                }
                std::cout << term_to_string(term);
                if (i < clause.size() - 1) {
                    std::cout << " ";
                }
            }
            std::cout << ")\n";
        };
        for (const auto& clause : cnf_clauses_) {
            // print_clause(clause);
            bool clause_satisfied = false;
            auto tmp = clause;
            std::sort(tmp.begin(), tmp.end());
            for (int lit : tmp) {
                if (model.count(lit)) {
                    new_model_.push_back(lit);
                    clause_satisfied = true;
                    break;
                }
            }
            if (!clause_satisfied) {
                print_clause(clause);
                return false;
            }
        }
        // for(auto i:new_model_){
        //     std::cout<<"Model literal: "<<i<<" term: "<<term_to_string(mapper_->operator[](abs(i)))<<"\n";
        // }
        model_ = new_model_;
        return true;
    }
    bool is_assertion_literal(int lit){
        return assertion_literals_.count(abs(lit)) > 0;
    }

    void add_edge(int parent, int child){
        clause_tree[parent].push_back(child);
    }

    std::vector<int> get_edges(int lit){
        return clause_tree[lit];
    }

    void observe_literal(int lit){
        observed_literals_.insert(abs(lit));
    }
    bool is_observed(int lit){
        return observed_literals_.find(abs(lit))!=observed_literals_.end();
    }

    bool contains_literal(Term term) const {
        if(term_kind(term) == Kind::NOT){
            return mapper_->contains(mocha::term_children(term)[0]);
        }
        return mapper_->contains(term);
    }
    std::set<int> get_assertions(){
        return assertions_;
    }
    void insert_assertion(int lit){
        assertions_.insert(lit);
    }
    std::unordered_set<Term> get_comp(){
        return comp;
    }
private:
    cdclt_solver* cdclt_solver_;
    std::unordered_set<Term> comp;
    std::unique_ptr<cnf_mapper> mapper_;
    std::vector<Clause> cnf_clauses_;
    TermManager* term_manager_;
    std::vector<Clause> assertion_clauses_;
    std::unordered_set<int> assertion_literals_;
     std::set<int> assertions_;
    std::unordered_map<int,std::vector<int>> clause_tree;
    std::unordered_set<int> observed_literals_;
    
};

// cnf_container wrapper implementation

cnf_container::cnf_container(cdclt_solver* solver,
                             mocha::core::term::TermManager* term_manager)
    : pimpl_(std::make_unique<impl>(solver, term_manager)) {}

cnf_container::~cnf_container() = default;

int cnf_container::get_or_create_literal(Term term, bool check_cached) {
    return pimpl_->get_or_create_literal(term, check_cached);
}

void cnf_container::and_literal( Term term) { pimpl_->and_literal(term); }

void cnf_container::or_literal( Term term) { pimpl_->or_literal(term); }

void cnf_container::xor_literal( Term term) { pimpl_->xor_literal(term); }

void cnf_container::eq_literal( Term term) { pimpl_->eq_literal(term); }

void cnf_container::ite_literal( Term term) { pimpl_->ite_literal(term); }

void cnf_container::atom_literal( Term term) { pimpl_->atom_literal(term); }


bool cnf_container::is_assertion_literal(int lit){
    return pimpl_->is_assertion_literal(lit);
}

Literal cnf_container::build_cnf_literal( Term term, bool is_neg) {
    return pimpl_->build_cnf_literal(term, is_neg);
}

void cnf_container::add_edge(int parent, int child){
    pimpl_->add_edge(parent, child);
}

std::vector<int> cnf_container::get_edges(int lit){
    return pimpl_->get_edges(lit);
}


std::unordered_set<Term> cnf_container::get_comp(){
    return pimpl_->get_comp();
}

void cnf_container::observe_literal(int lit){
    pimpl_->observe_literal(lit);
}

bool cnf_container::is_observed(int lit){
    return pimpl_->is_observed(lit);
}
std::set<int> cnf_container::get_assertions(){
    return pimpl_->get_assertions();
}

void cnf_container::insert_assertion(int lit){
    pimpl_->insert_assertion(lit);
}

void cnf_container::convert_and(Term term, bool is_neg) {
    pimpl_->convert_and(term, is_neg);
}

void cnf_container::convert_or(Term term, bool is_neg) {
    pimpl_->convert_or(term, is_neg);
}

void cnf_container::convert_ite(Term term, bool is_neg) {
    pimpl_->convert_ite(term, is_neg);
}

void cnf_container::convert_xor(Term term, bool is_neg) {
    pimpl_->convert_xor(term, is_neg);
}

void cnf_container::convert_eq(Term term, bool is_neg) {
    pimpl_->convert_eq(term, is_neg);
}

void cnf_container::add_clause(const Clause& clause) { pimpl_->add_clause(clause); }

void cnf_container::convert_to_cnf(Term term, bool is_neg,bool is_assertion) {
    pimpl_->convert_to_cnf(term, is_neg,is_assertion);
}

void cnf_container::add_cnf_clause(const std::vector<int>& clause) {
    pimpl_->add_cnf_clause(clause);
}

bool cnf_container::contains_literal(Term term) const {
    return pimpl_->contains_literal(term);
}

cnf_mapper* cnf_container::get_cnf_mapper() { return pimpl_->get_cnf_mapper(); }

bool cnf_container::satisfiable(std::vector<int>& model_) { return pimpl_->satisfiable(model_); }

void cnf_container::phase_literal(Literal lit, bool phase) {
    pimpl_->phase_literal(lit, phase);
}

std::vector<Clause> cnf_container::data() { return pimpl_->data(); }

} // namespace mocha::core::sat
