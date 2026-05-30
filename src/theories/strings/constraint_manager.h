#pragma once

#include <vector>
#include <unordered_map>
#include <cstdint>
#include <climits>
#include <optional>
#include <memory>
#include <vector>
#include <iostream>

#include "mocha/api/term.h"
#include "mocha/theories/strings/string_constraint.h"
#include "mocha/utils/persistent_vector.h"
// #include "mochata/api.hpp"
// #include "mocha/theories/strings/mochata_wrapper.h"
#include "mocha/theories/strings/mata_wrapper.h"
#include "length_manager.h"

using namespace mata;
using namespace mata::nfa;
using namespace mata::nft;

using namespace mocha::utils;

namespace mocha::theories::strings {


// Length abstraction: extract integer constraints from string constraints
class constraint_manager {
public:
    constraint_manager(length_manager* length_manager): length_manager_(length_manager){};
    constraint_manager(const constraint_manager& other) = default;
    ~constraint_manager(){};
    bool operator==(const constraint_manager& other) const{
        return reglan_eq_todo_ == other.reglan_eq_todo_
            && str_eq_todo_ == other.str_eq_todo_
            && reglan_diseq_todo_ == other.reglan_diseq_todo_
            && str_diseq_todo_ == other.str_diseq_todo_
            && membership_todo_ == other.membership_todo_
            && conversion_todo_ == other.conversion_todo_
            && not_contains_todo_ == other.not_contains_todo_
            && substitution_map == other.substitution_map
            && metas == other.metas;
    }
    string_constraint parse_string_constraint(int literal_id,mocha::Term term, bool negative);
    void new_decision_level(){
        reglan_eq_todo_.new_decision_level();
        str_eq_todo_.new_decision_level();
        reglan_diseq_todo_.new_decision_level();
        str_diseq_todo_.new_decision_level();
        membership_todo_.new_decision_level();
        // conversion_todo_.new_decision_level();
        not_contains_todo_.new_decision_level();
    }
    

    bool only_str_eq(){
        return str_eq_todo_.size()>0
            &&reglan_eq_todo_.empty()&&reglan_diseq_todo_.empty()&&str_diseq_todo_.empty()
            &&membership_todo_.empty()&&conversion_todo_.empty()&&not_contains_todo_.empty();
    }
    bool empty(){
        //todo 
        return str_eq_todo_.empty()&&str_diseq_todo_.empty()&&membership_todo_.empty()
            &&conversion_todo_.empty()&&not_contains_todo_.empty();
    }
    bool only_one_memb(){
        return membership_todo_.size()==1
            &&str_eq_todo_.empty()&&str_diseq_todo_.empty()&&conversion_todo_.empty()
            &&not_contains_todo_.empty();
    }
    
    void backtrack(size_t level){
        reglan_eq_todo_.backtrack(level);
        str_eq_todo_.backtrack(level);
        reglan_diseq_todo_.backtrack(level);
        str_diseq_todo_.backtrack(level);
        membership_todo_.backtrack(level);
        // conversion_todo_.backtrack(level);
        not_contains_todo_.backtrack(level);
    }
    void clear_constraints(){
        reglan_eq_todo_.clear();
        str_eq_todo_.clear();
        reglan_diseq_todo_.clear();
        str_diseq_todo_.clear();
        membership_todo_.clear();
        // conversion_todo_.clear();
        not_contains_todo_.clear();
    }
    void extract_transducer(Term term);

    void build_transducer_constraints();

    EnumAlphabet* built_from_constraints();

    void build_nfa_assignment(std::unordered_map<Term, std::shared_ptr<Nfa>>& term_to_nfa,EnumAlphabet* alphabet);
    void convert_conversions(std::unordered_map<Term, std::shared_ptr<Nfa>>& term_to_nfa,EnumAlphabet* alphabet);
    
    void print_transducers(){
        for(const auto& t: metas.get_metas()){
            if(t.is_transducer())
            // std::cout<<t.get_transducer()->to_dot()<<"\n";
            std::cout<<t.get_transducer()->print_to_dot()<<"\n";
        }
    }
    void merge_transducers();
    void propagate_var_eq(std::unordered_map<Term, std::shared_ptr<Nfa>>& term_to_nfa,std::unordered_set<mocha::Term>& len_vars);
    void replace_var_map(const Term& old_var, const std::vector<Term>& new_var);
    void cut_eq_by_len();
    std::vector<string_constraint> cut_eq_by_len_small(Term lhs, Term rhs);

    void clear_except_str_eq(){
        reglan_eq_todo_.clear();
        reglan_diseq_todo_.clear();
        str_diseq_todo_.clear();
        membership_todo_.clear();
        // conversion_todo_.clear();
        not_contains_todo_.clear();
    }

    persistent_vector<string_constraint> reglan_eq_todo_;
    persistent_vector<string_constraint> str_eq_todo_;
    persistent_vector<string_constraint> reglan_diseq_todo_;
    persistent_vector<string_constraint> str_diseq_todo_;
    persistent_vector<string_constraint> membership_todo_;
    std::vector<conversion_constraint> conversion_todo_;
    persistent_vector<string_constraint> not_contains_todo_;

    // std::vector<transducer_constraint> transducer_constraints;
    std::vector<conversion_constraint> conversion_constraints;
    std::unordered_set<Term> variables_;

    std::unordered_map<Term,Term> term_to_var;

    std::unordered_map<Term, std::vector<Term>> substitution_map;
    
    std::unordered_set<int> keep_ori;
    std::unordered_set<Term> ignore_trans;
    Formula metas;

private:
    length_manager* length_manager_;
};

} // namespace mocha::theories::strings
