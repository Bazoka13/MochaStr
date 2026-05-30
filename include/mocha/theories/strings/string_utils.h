#pragma once

#include <vector>
#include <unordered_map>

#include "mocha/api/term.h"
// #include "mochata_wrapper.h"
#include "mata_wrapper.h"
#include "string_constraint.h"

// using namespace mochata;
// using namespace mochata::algorithms;
using namespace mata;
using namespace mata::nfa;

namespace mocha::theories::strings {

struct regex_tuple{
    int is_universal; // -1:not 0:unknown 1:yes
    int is_empty;
    int min_length;
};
// Utility helpers that operate on string terms and vectors with efficient implementations.
class stringUtils {
public:
    std::vector<Term> divide_str_term(const Term& term) const;
    int estimate_length_order(const Term& lhs,const Term& rhs) const;
    bool evaluate_symbol_count(const Term& lhs,const Term& rhs) const;
    std::vector<Term> extract_subvector(size_t length, const Term* it) const;
    std::vector<TermId> extract_subvector_id(size_t length, const Term* it) const;
    std::vector<Term> find_minimal_loop(const std::vector<Term>& terms) const;
    int is_sub_vector(const std::vector<Term>& pattern,const std::vector<Term>& source) const;
    std::unordered_map<Term,int> get_symbol_count(const Term& term) const;
    regex_tuple analyze_regex(Term re_term);
};


bool contains_epsilon(const Term& term, const std::unordered_map<Term, std::shared_ptr<Nfa>>& term_to_nfa);
Nfa get_automaton_concat(const std::vector<Term>& concat, const std::unordered_map<Term, std::shared_ptr<Nfa>>& term_to_nfa, EnumAlphabet* alphabet_);
Nfa nfa_sigma_eps(EnumAlphabet* alphabet);

bool accpet_literal(const Nfa& nfa, utils::mstring& found_literal);

std::vector<Meta> create_inclusions(const std::vector<std::vector<Term>>& left_sides, const std::vector<std::vector<Term>>& right_sides);

bool is_concatenation_of_literals(const std::vector<Term>& concatenation, utils::mstring& literal);

bool is_sat(const std::unordered_map<Term, std::shared_ptr<Nfa> >& term_to_nfa);
bool is_flat(const std::unordered_map<Term, std::shared_ptr<Nfa> >& term_to_nfa, const Term& t);

bool divide_length_term(Term root, std::vector<Term>& concats);
bool extract_str_len_eq(Term root, std::vector<Term>& concats,int& num);
bool extract_str_len_compare(Term root, std::vector<Term>& concats,int& num,bool& is_larger);
Term rewrite_str_len_comp(Term root);

template<typename T>
bool set_disjoint(const std::set<T>& t1, const std::set<T>& t2) {
    if (t1.size() < t2.size()) {
        for(const auto& t : t1) {
            if(t2.contains(t))
                return false;
        }
    } else {
        for(const auto& t : t2) {
            if(t1.contains(t))
                return false;
        }
    }
    return true;
}

// Term replace_children(Term root,const Term& old_term, const Term& new_term);


/////////////////////////////////Case Check///////////////////////////////////
bool is_str_len_plus_integer(const Term& term, Term& str_term, int& num);
int contains_trans_identity(const mata::nft::Nft& transducer, unsigned length);




}  // namespace mocha::theories::strings
