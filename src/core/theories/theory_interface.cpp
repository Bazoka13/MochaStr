#include "theory_interface.h"

#include <algorithm>
#include <stdexcept>
#include <unordered_map>
#include <map>
#include <iostream>
#include <deque>
#include <assert.h> 

#include "utils/logging/jsonl_logger.h"
#include "utils/trace/trace.h"
#include "core/sat/cadical_wrapper.h"
#include "core/sat/cnf_container.h"
#include "core/term/term_impl.h"

using TermManager = mocha::core::term::TermManager;

namespace mocha::core::theories {

namespace {
    inline literal_id abs_literal(literal_id lit) {
        return (lit < 0) ? -lit : lit;
    }
}

using Clause = std::vector<int>; // maybe need to change later
using Literal = int;    // maybe need to change later

/// Implementation of theory propagator
class theory_propagator::impl {
public:
    impl(CaDiCaL::Solver* solver,std::shared_ptr<TermManager> term_manager) : solver_(solver), next_literal_(1), cnf_container_(nullptr), term_manager_(term_manager) {}
    
    void register_theory(std::unique_ptr<theory_solver> solver) {
        TermTheory id = solver->id();
        if (theories_.find(id) != theories_.end()) {
            throw std::logic_error("Theory with this ID already registered");
        }
        theories_[id] = std::move(solver);
    }
    void register_cnf_container(core::sat::cnf_container* cnf_container){ 
        cnf_container_ = cnf_container; 
        set_cnf_mapper();
    }
    // void set_literal_mapping(const std::unordered_map<literal_id, mocha::Term>& lit_to_term,
    //                         const std::unordered_map<mocha::Term, literal_id>& term_to_lit) {
    //     literal_to_term_ = lit_to_term;
    //     term_to_literal_ = term_to_lit;
    //     for(const auto& pair:theories_){
    //         pair.second->set_literal_mapping(lit_to_term);
    //     }
    // }
    void set_cnf_mapper(){
        for(const auto& pair:theories_){
            pair.second->set_cnf_container(cnf_container_);
        }
    }
    
    // literal_id register_theory_term(mocha::Term term, TermTheory theory) {
    //     if (!term.valid()) {
    //         throw std::invalid_argument("Cannot register invalid term");
    //     }
        
    //     auto it = term_to_literal_.find(term.id());
    //     if (it != term_to_literal_.end()) {
    //         return it->second;
    //     }
        
    //     literal_id lit = next_literal_++;
    //     term_to_literal_[term.id()] = lit;
    //     literal_to_term_[lit] = term;
        
    //     return lit;
    // }
    
    mocha::Term get_term(literal_id lit) const {
        literal_id abs_lit = abs_literal(lit);
        if(cnf_container_->get_cnf_mapper()->contains(abs_lit)){
            return (*cnf_container_->get_cnf_mapper())[abs_lit];
        }else{
            throw std::invalid_argument("Term for literal not found in cache");
        }
        // auto it = literal_to_term_.find(abs_lit);
        // if (it != literal_to_term_.end()) {
        //     return it->second;
        // }
        // return mocha::Term{}; 
    }
    
    literal_id get_literal(mocha::Term term) const {
        if (!term.valid()) {
            return 0;  
        }
        if(cnf_container_->get_cnf_mapper()->contains(term)){
            return (*cnf_container_->get_cnf_mapper())[term];
        }else{
            throw std::invalid_argument("Literal for term not found in cache");
        }
        // auto it = term_to_literal_.find(term);
        // if (it != term_to_literal_.end()) {
        //     return it->second;
        // }
        // return 0;
    }

    void notify_assignment (const std::vector<int> &lits) {
        //todo
        stats_.notifys++;
        if(solved_)return;
        for (int lit : lits) {
            // std::cout<<lit<<" ";
            int var = abs_literal(lit);
            // Term term = get_term(var);
            // std::cout<<"Notify assignment: "<<term_to_string(term)<<" "<<lit<<" "<<(lit>0?"assigned true":"assigned false")<<"\n";
            bool is_decision = solver_->is_decision(lit);
            if(is_decision){
                lit_decisions_.back()=lit;
            }
            if(is_assigned_.find(var) != is_assigned_.end()){
                continue;
            }
            is_assigned_[var] = lit>0;
            assignments_.push_back(lit);
            // for (auto& [id, theory] : theories_) {
            //     Term term = get_term(var);
            //     bool value = (lit > 0);
            //     theory->notify_assignment(var, value);
            // }
        }
    }

    void notify_fixed_assignment (int lit){
        //todo:maybe polished
        notify_assignment({lit});
    }
    void notify_backtrack(size_t new_level){
        if(new_level>=lit_decisions_.size()){
            return;
        }
        solved_ = false;
        while(lit_decisions_.size()>new_level){
            literal_id decision_lit = lit_decisions_.back();
            lit_decisions_.pop_back();
            size_t pop_to = assignments_tracer_.back();
            assignments_tracer_.pop_back();
            while(assignments_.size()>pop_to){
                literal_id lit = assignments_.back();
                assignments_.pop_back();
                literal_id var = abs_literal(lit);
                is_assigned_.erase(var);
                // std::cout<<"Backtracking lit: "<<lit<<"\n";
            }
        }
        for (auto& [id, theory] : theories_) {
            theory->notify_backtrack(new_level);
        }
    }
    void notify_new_decision_level(){
        assignments_tracer_.push_back(assignments_.size());
        lit_decisions_.push_back(0); 
        for (auto& [id, theory] : theories_) {
            theory->notify_new_decision_level();
        }
    }

    inline void dfs(int now,std::set<literal_id>& relevancy){
        if(now==-1){
            auto edges = cnf_container_->get_edges(now);
             relevancy.insert(now);
             std::reverse(edges.begin(), edges.end());
            for(int i=0;i<edges.size();i++){
                int edge = edges[i];
                Term term = cnf_container_->get_cnf_mapper()->operator[](abs(edge));
                if(relevancy.find(edge)==relevancy.end()){
                    relevancy.insert(edge);
                    dfs(edge,relevancy);
                }
            }
            return;
        } 
        now = abs(now);
        auto edges = cnf_container_->get_edges(now);
        relevancy.insert(now);
        std::reverse(edges.begin(), edges.end());
        Term term = cnf_container_->get_cnf_mapper()->operator[](now);
        
        if(is_assigned_.find(abs_literal(now))==is_assigned_.end()){
            return;
        }
        bool val = is_assigned_[now];
        if(term_kind(term)==Kind::ITE){
            Term condition = term_children(term)[0];
            Term true_branch = term_children(term)[1];
            Term false_branch = term_children(term)[2];
            int cond = cnf_container_->get_or_create_literal(condition,true);
            int true_b = cnf_container_->get_or_create_literal(true_branch,true);
            int false_b = cnf_container_->get_or_create_literal(false_branch,true);
            if(is_assigned_.find(abs(cond))!=is_assigned_.end()){
                if((is_assigned_[cond]&&cond>0)||(is_assigned_[cond]==false&&cond<0)){
                    //ite is true, so only the true branch is relevant
                    if(relevancy.find(true_b)==relevancy.end()){
                        relevancy.insert(true_b);
                        dfs(true_b,relevancy);
                    }
                }else{
                    if(relevancy.find(false_b)==relevancy.end()){
                        relevancy.insert(false_b);
                        dfs(false_b,relevancy);
                    }
                }
            }else 
                throw std::logic_error("Condition of an ite term should be assigned for the ite term to be assigned");
        }else if(term_kind(term)==Kind::AND){
            if(val){
                // and is true, so all children are relevant
                for(int i=0;i<edges.size();i++){
                    int edge = abs(edges[i]);
                    if(relevancy.find(edge)==relevancy.end()){
                        relevancy.insert(edge);
                        dfs(edge,relevancy);
                    }
                }
            }else{
                // and is false, so only the first false children is relevant
                for(int i=0;i<edges.size();i++){
                    int edge = edges[i];
                    if(is_assigned_.find(abs(edge))!=is_assigned_.end()){
                        if((is_assigned_[abs(edge)]==false&&edge>0)||(is_assigned_[abs(edge)]==true&&edge<0)){
                            edge = abs(edge);
                            if(relevancy.find(edge)==relevancy.end()){
                                relevancy.insert(edge);
                                dfs(edge,relevancy);
                            }
                            return;
                        }
                    }
                }
                throw std::logic_error("At least one child should be false for an and term to be false");
            }
        }else if(term_kind(term)==Kind::OR){
            // or is true, so only the first true children is relevant
            if(val){
                for(int i=0;i<edges.size();i++){
                    int edge = edges[i];
                    if(is_assigned_.find(abs(edge))!=is_assigned_.end()){
                        if((is_assigned_[abs(edge)]==true&&edge>0)||(is_assigned_[abs(edge)]==false&&edge<0)){
                            edge =abs(edge);
                            if(relevancy.find(edge)==relevancy.end()){
                                relevancy.insert(edge);
                                dfs(edge,relevancy);
                            }
                            return;
                        }
                    }
                }
                throw std::logic_error("At least one child should be true for an or term to be true");
            }else{
                for(int i=0;i<edges.size();i++){
                    int edge = abs(edges[i]);
                    if(relevancy.find(edge)==relevancy.end()){
                        relevancy.insert(edge);
                        dfs(edge,relevancy);
                    }
                }
            }
        }else{
            for(int i=0;i<edges.size();i++){
                int edge = abs(edges[i]);
                if(relevancy.find(edge)==relevancy.end()){
                    relevancy.insert(edge);
                    dfs(edge,relevancy);
                }
            }
        }
    }

    bool cb_check_found_model(const std::vector<int> &model){
        stats_.theory_checks++;
        if(solved_) return true;
        if(!new_clauses_.empty()){
            new_clauses_.push_back(1);
            new_clauses_.push_back(-1);
            new_clauses_.push_back(0);
            return false;
        }

        std::vector<literal_id> tmp_assignments{};
        std::set<literal_id> relevancy;
        dfs(-1,relevancy);
        
        for(auto i:assignments_){
            if(cnf_container_->is_observed(i)){
                if(relevancy.find(abs(i))==relevancy.end()){
                    continue;
                }
                // solver_->bump_theory_variable(abs(i));
            }
            Term term = get_term(abs(i));
            if(term_is_variable(term)){
                continue;//todo: here need to check, since the bool variable will be passed to the atomic theory literal
            }

            tmp_assignments.push_back(i);
            // std::cout<<i<<" ";
            // if(i>0) tmp_assignments.push_back(i);
            // else if(cnf_container_->is_assertion_literal(i)){
            //     continue;
            // }else tmp_assignments.push_back(i);
        }
        // std::cout<<"\n";
        std::sort(tmp_assignments.begin(), tmp_assignments.end());
        tmp_assignments.erase(std::unique(tmp_assignments.begin(), tmp_assignments.end()), tmp_assignments.end());

        //  todo: need check
        // if(!cnf_container_->satisfiable(tmp_assignments)) tmp_assignments = assignments_;
        // exit(0);
        int same_with_last_round = 0;
        if(is_assigned_bak.find(tmp_assignments)!=is_assigned_bak.end()){
            Clause cl;
            for(auto i:tmp_assignments){
                cl.push_back(-i);
            }
            add_clause(cl);
            // std::cout<<"No change from last round, adding clause to block this assignment\n";
            return false;
        }
        for(auto lit:tmp_assignments){
            int var = abs_literal(lit);
            Term term = get_term(var);
            int fl = 0;
            // if all the children of the term are encoded, we add them instead of the term itself, since the children are more fine-grained and can be more helpful for theory solvers. 
            for(const auto&child:term_children(term)){
                if(!cnf_container_->contains_literal(child)){
                    fl = 1;
                    break;
                }
            }
            if(!fl){
                continue;
            }
            
            // if(is_assigned_bak.find(var)==is_assigned_bak.end()||is_assigned_.find(var)==is_assigned_.end()||is_assigned_bak[var]!=is_assigned_[var]){
            //     same_with_last_round=1;
            // }
            bool value = (lit > 0);
            for (auto& [id, theory] : theories_) {
                theory->notify_assignment(var, value);
            }
        }
        
        is_assigned_bak[tmp_assignments] = true;
        // is_assigned_bak = is_assigned_;
        bool all_consistent = true;
        bool has_conflict = false;

        for (auto& [id, theory] : theories_) {
            theory_conflict conflict;
            conflict.conflict_clause.clear();
            int consistent = theory->check_consistency(conflict);// 10:sat/20:unsat/other:unknown
            if (consistent==20) {
                has_conflict = true;
                stats_.conflicts++;
                // todo: add conflict clause
                Clause cl;
                for(auto i:conflict.conflict_clause){
                    // if(!cnf_container_->is_observed(i))continue;
                    int var = abs_literal(i);
                    Term term = get_term(var);
                    // std::cout<<"Conflict term: "<<term_to_string(term)<<" "<<i;
                    // std::cout<<(i>0?"assigned true":"assigned false")<<"\n";
                    // std::cout<<-i<<" ";
                    cl.push_back(-i);
                    // solver_->add(-i);
                }
                // std::cout<<"\n===================================\n";
                // exit(0);
                add_clause(cl);
                // solver_->add(0);
                // add_clause(conflict.conflict_clause);
            }
            all_consistent = all_consistent && (consistent==10);
            //todo: handle new_var
        }
        if (all_consistent){
            return true;
        }
        if(!has_conflict){
            new_clauses_.push_back(1);
            new_clauses_.push_back(-1);
            new_clauses_.push_back(0);
        }
        return false;
    }

    int cb_decide (){
        if(solved_)return 0;
        // auto tmp_assignments = assignments_;
        // if(cnf_container_->satisfiable(tmp_assignments)){
        //     // std::cout<<"!";
        //     // exit(0);
        //     solved_ = cb_check_found_model({});
        //     return 0;
        // }
        // bool stopSearch = false;
        // bool requirePhase = false;
        // Literal lit = d_proxy->getNextDecisionRequest(requirePhase, stopSearch);
        // if (stopSearch){
        //     solved_ = cb_check_found_model({});
        //     if (!solved_){
        //         lit = d_proxy->getNextDecisionRequest(requirePhase, stopSearch);
        //     }
        // }
        return 0;//return 0 now, since "todo"
    }
    int cb_propagate (){
        if(solved_)return 0;
        // todo: for now, we use the same way like noodler, where propagation is only for theory_solver.
        return 0;
    }
    int cb_add_reason_clause_lit (int propagated_lit){
        // todo: implement later
        return 0;
    }
    bool cb_has_external_clause (bool &is_forgettable){
        is_forgettable = false;
        return !new_clauses_.empty();
    }
    int cb_add_external_clause_lit (){
        auto lit = new_clauses_.front();
        new_clauses_.pop_front();
        // std::cout<<"Adding external clause lit: "<<lit<<"\n";
        return lit;
    }
    void add_clause(const Clause &clause){
        if(!clause.empty()){
            // for(auto i:clause){
            //     std::cout<<i<<" ";
            // }
            // std::cout<<"\n";
            new_clauses_.insert(new_clauses_.end(), clause.begin(), clause.end());
            new_clauses_.push_back(0);
        }
    }
    void build_axiom(Term term){
        auto children = term_children(term);
        for (const auto& child : children) {
            build_axiom(child);
        }
        for (auto& [id, theory] : theories_) {
            // if (theory->is_theory_term(term)) {
                theory->build_axiom(term);
            // }
        }
        
    }
    void replace_axiom(Term& term){
        for (auto& [id, theory] : theories_) {
            // if (theory->is_theory_term(term)) {
                theory->replace_axiom(term);
            // }
        }
    }
    statistics get_statistics() const {
        return stats_;
    }
private:
    std::unordered_map<TermTheory, std::unique_ptr<theory_solver>> theories_;
    std::unordered_map<mocha::Term, literal_id> term_to_literal_;
    std::unordered_map<literal_id, mocha::Term> literal_to_term_;
    core::sat::cnf_container* cnf_container_;
    std::shared_ptr<TermManager> term_manager_;
    
    literal_id next_literal_;
    statistics stats_;
    std::vector<literal_id> lit_decisions_;

    //for level tracking
    int current_decision_level_ = 0;
    std::unordered_map<literal_id, bool> is_assigned_;

    std::map<std::vector<int>, bool> is_assigned_bak;

    std::vector<literal_id> assignments_;
    std::vector<size_t> assignments_tracer_;
    bool solved_ = false;
    CaDiCaL::Solver* solver_;
    std::deque<Literal> new_clauses_;// Using deque<literal> since cadical add clause literal-by-literal

};

// theory_propagator wrapper implementation

theory_propagator::theory_propagator(CaDiCaL::Solver* solver,std::shared_ptr<TermManager> term_manager)
    : pimpl_(std::make_unique<impl>(solver,term_manager)) {}

theory_propagator::~theory_propagator() = default;

void theory_propagator::register_theory(std::unique_ptr<theory_solver> solver) {
    pimpl_->register_theory(std::move(solver));
}

void theory_propagator::register_cnf_container(core::sat::cnf_container* cnf_container) {
    pimpl_->register_cnf_container(cnf_container);
}

// void theory_propagator::set_literal_mapping(const std::unordered_map<literal_id, mocha::Term>& lit_to_term,
//                                         const std::unordered_map<mocha::Term, literal_id>& term_to_lit) {
//     pimpl_->set_literal_mapping(lit_to_term, term_to_lit);
// }
void theory_propagator::set_cnf_mapper(){
    pimpl_->set_cnf_mapper();
}

mocha::Term theory_propagator::get_term(literal_id lit) const {
    return pimpl_->get_term(lit);
}

void theory_propagator::build_axiom(mocha::Term term){
    pimpl_->build_axiom(term);
}
void theory_propagator::replace_axiom(mocha::Term& term){
    pimpl_->replace_axiom(term);
}

literal_id theory_propagator::get_literal(mocha::Term term) const {
    return pimpl_->get_literal(term);
}

// for remaining methods, delegate to pimpl_
void theory_propagator::notify_assignment (const std::vector<int> &lits){
    pimpl_->notify_assignment(lits);
}
void theory_propagator::notify_fixed_assignment (int lit){
    pimpl_->notify_fixed_assignment(lit);
}
void theory_propagator::notify_new_decision_level (){
    pimpl_->notify_new_decision_level();
}
void theory_propagator::notify_backtrack (size_t new_level){
    pimpl_->notify_backtrack(new_level);
}
bool theory_propagator::cb_check_found_model (const std::vector<int> &model){
    return pimpl_->cb_check_found_model(model); 
}
int theory_propagator::cb_decide (){
    return pimpl_->cb_decide();
}
int theory_propagator::cb_propagate (){
    return pimpl_->cb_propagate();
}
int theory_propagator::cb_add_reason_clause_lit (int propagated_lit){
    return pimpl_->cb_add_reason_clause_lit(propagated_lit);
}
bool theory_propagator::cb_has_external_clause (bool &is_forgettable){
    return pimpl_->cb_has_external_clause(is_forgettable);
}
int theory_propagator::cb_add_external_clause_lit (){
    return pimpl_->cb_add_external_clause_lit();
}
theory_propagator::statistics theory_propagator::get_statistics() const {
    return pimpl_->get_statistics();
}

} // namespace mocha::core::theories
