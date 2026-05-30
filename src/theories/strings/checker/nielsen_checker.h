#pragma once

#include <vector>
#include <string>
#include <optional>
#include <memory>
#include <unordered_map>
#include <map>
#include <unordered_set>
#include <set>
#include <iostream>
#include <queue>
#include <numeric>
#include <algorithm>

#include "mocha/theories/strings/string_constraint.h"
#include "base_checker.h"

namespace mocha::theories::strings {

class word_sequence{
public:
    word_sequence(){};
    word_sequence(std::vector<string_term> terms) : terms(std::move(terms)) {count_terms();};
    ~word_sequence(){};
    std::vector<string_term> terms;
    bool operator==(const word_sequence& other) const {
        return terms == other.terms;
    }
    bool operator<(const word_sequence& other) const {
        return terms < other.terms;
    }
    void print() const {
        for(const auto& term: terms){
            std::cout << term_to_string(term.term) << " ";
        }
    }
    size_t size() const {
        return terms.size();
    }
    bool empty() const {
        return terms.empty();
    }
    string_term back() const {
        if(terms.empty()){
            throw std::out_of_range("word_sequence is empty, no back element");
        }
        return terms.back();
    }
    bool is_single_literal() const {
        return terms.size() == 1 && term_is_literal(terms[0].term);
    }
    string_term operator[]( size_t index){
        if(index>=terms.size())
            throw std::out_of_range("Index out of range in word_sequence");
        return terms[index];
    }
    void count_terms(){
        variable_counts_.clear();
        literal_counts_.clear();
        for(const auto& term: terms){
            if(term_is_literal(term.term)){
                literal_sum_++;
                literal_counts_[term.term]++;
            }else if(term_is_variable(term.term)){
                variable_counts_[term.term]++;
                variable_.insert(term.term);
            }
        }
    }
    std::unordered_map<mocha::Term, int> get_variable_counts(){
        return variable_counts_;
    }
    std::unordered_map<mocha::Term, int> get_literal_counts(){
        return literal_counts_;
    }
    std::unordered_set<mocha::Term> get_variables(){
        return variable_;
    }
    word_sequence apply(const std::vector<string_term>& from, const std::vector<string_term>& to){
        std::vector<string_term> new_terms;
        for(auto it = terms.begin(); it != terms.end(); ) {
            for(size_t i = 0; i < from.size(); i++) {
                if(std::equal(it, it + from.size(), from.begin(), from.end())) {
                    new_terms.insert(new_terms.end(), to.begin(), to.end());
                    it += from.size();
                }else{
                    new_terms.push_back(*it);
                    it++;
                }
            }
        }
        return word_sequence(new_terms);
    }
    int literal_sum_{0};
private:
    std::unordered_map<mocha::Term, int> variable_counts_;
    std::unordered_map<mocha::Term, int> literal_counts_;
    std::unordered_set<mocha::Term> variable_;
};

class word_equation {
    public:
        word_equation(){};
        ~word_equation(){};
        word_sequence left;
        word_sequence right;
        word_equation(const word_sequence& left, const word_sequence& right) : left(left), right(right) {};
        bool operator==(const word_equation& other) const {
            return left.terms == other.left.terms && right.terms == other.right.terms;
        }
        bool operator<(const word_equation& other) const {
            if(left.terms != other.left.terms) {
                return left.terms < other.left.terms;
            }
            return right.terms < other.right.terms;
        }
        int source_literal{0};
        int cost() const{
            return left.terms.size() + right.terms.size();
        }
        bool is_pred_sat() {
            return left.empty()&&right.empty();
        }
        bool is_pred_unsat() {
            if(left.size() == 0 && right.size() > 0 && term_is_literal(right[0].term)) {
                return true;
            }
            if(right.size() == 0 && left.size() > 0 && term_is_literal(left[0].term)) {
                return true;
            }
            if(left.size() > 0 && right.size() > 0 && term_is_literal(right[0].term) && term_is_literal(left[0].term) && right[0] != left[0]) {
                return true;
            }
            if(left.size() > 0 && right.size() > 0 && term_is_literal(right[right.size() - 1].term) && term_is_literal(left[left.size() - 1].term) && right[right.size() - 1] != left[left.size() - 1]) {
                return true;
            }
            
            size_t szl = left.size(),szr = right.size();
            std::unordered_map<mocha::Term, unsigned> mpl,mpr;
            size_t constl = 0,constr = 0;
            for(size_t i =0;i<std::min(szl,szr);i++){
                if(term_is_literal(left[i].term)&&term_is_literal(right[i].term)&&left[i]!=right[i]
                    &&constl==constr&&mpl==mpr)return true;
                if(term_is_variable(left[i].term))mpl[left[i].term]++;
                if(term_is_variable(right[i].term))mpr[right[i].term]++;
                if(term_is_literal(left[i].term))constl++;
                if(term_is_literal(right[i].term))constr++;
            }
            mpl.clear();mpr.clear(); constl=0;constr=0;
            for(size_t i =0;i<std::min(szl,szr);i++){
                if(term_is_literal(left[szl-1-i].term)&&term_is_literal(right[szr-1-i].term)&&left[szl-1-i]!=right[szr-1-i]
                    &&constl==constr&&mpl==mpr)return true;
                if(term_is_variable(left[szl-1-i].term))mpl[left[szl-1-i].term]++;
                if(term_is_variable(right[szr-1-i].term))mpr[right[szr-1-i].term]++;
                if(term_is_literal(left[szl-1-i].term))constl++;
                if(term_is_literal(right[szr-1-i].term))constr++;
            }
            return false;
        }
        bool is_length_unsat() {
            auto occurLeft = left.get_variable_counts();
            auto occurRight = right.get_variable_counts();
            bool allLeft = true;
            bool allRight = true;
            std::vector<size_t> tmp;
            auto s = left.get_variables(),s2 = right.get_variables();
            s.insert(s2.begin(),s2.end());
            size_t cnt = 0;
            for(const auto& t : s) {
                if(occurLeft[t] > occurRight[t]) allLeft = false,tmp.push_back(occurLeft[t]-occurRight[t]),cnt+=1;
                if(occurLeft[t] < occurRight[t]) allRight = false,tmp.push_back(occurRight[t]-occurLeft[t]),cnt+=1;  
            }
            if(allLeft && left.literal_sum_ < right.literal_sum_) {
                return true;
            }
            if(allRight && right.literal_sum_ < left.literal_sum_) {
                return true;
            }
            for(size_t pos = 1;pos<tmp.size();pos++){
                tmp[0]=std::gcd(tmp[0],tmp[pos]);
            }
            auto symbolLeft = left.get_literal_counts();
            auto symbolRight = right.get_literal_counts();
            std::unordered_set<mocha::Term> s3;
            for(const auto& p:symbolLeft)   s3.insert(p.first);
            for(const auto& p:symbolRight)  s3.insert(p.first);
            // todo: add check on each symbol maybe better
            for(const auto& t : s3) {
                if(allLeft && symbolLeft[t] < symbolRight[t]) {
                    return true;
                }
                if(allRight && symbolRight[t] < symbolLeft[t]) {
                    return true;
                }
            }

            //Bézout's lemma
            if(!tmp.empty()){
                size_t num = std::abs(int(left.literal_sum_)-int(right.literal_sum_));
                if(num%tmp[0]){
                    return true;
                }
            }
            return false;
        }

        word_equation apply(const std::vector<string_term>& from, const std::vector<string_term>& to){
            word_equation new_eq;
            new_eq.left = left.apply(from, to);
            new_eq.right = right.apply(from, to);
            new_eq.source_literal = source_literal;
            return new_eq;
        }
        void print()const{
            left.print();
            std::cout << " = ";
            right.print();
            std::cout<<"\n";
        }
};

class equation_group {
    public:
        equation_group(){};
        ~equation_group(){};
        std::map<string_term, LenNode> var_to_len;
        LenNode length_formula{LenNodeType::AND,{LenNodeType::TRUE,LenNodeType::TRUE}};
        std::vector<word_equation> equations;
        int coef = 1;
        void remove_front(size_t new_size){
            if(new_size>equations.size()) return;
            if(new_size==equations.size()){
                equations.clear();
                return;
            }
            equations.erase(equations.begin(), equations.begin()+new_size);
        }
        void add(word_equation eq){
            equations.push_back(eq);
            for(const auto& str: eq.left.terms){
                if(term_is_variable(str.term)){
                    var_to_len.emplace(str, LenNode(str.term));
                }else if(term_is_literal(str.term)){
                    var_to_len.emplace(str, LenNode(term_string_value(str.term).size()));
                }
            }
            for(const auto& str: eq.right.terms){
                if(term_is_variable(str.term)){
                    var_to_len.emplace(str, LenNode(str.term));
                }else if(term_is_literal(str.term)){
                    var_to_len.emplace(str, LenNode(term_string_value(str.term).size()));
                }
            }
        }
        double cost() const{
            if(equations.empty()) return 0;
            
            double total = equations[0].cost();;
            for(int i = 1;i<equations.size();i++){
                total += equations[i].cost()*0.5;
            }
            return total;
        }
        bool operator==(const equation_group& other) const {
            // return equations == other.equations;
            return equations == other.equations&& length_formula == other.length_formula;
        }
        bool operator<(const equation_group& other) const {
            // return equations < other.equations;
            if(equations != other.equations) return equations < other.equations;
            return length_formula < other.length_formula;
        }
};

class nielsen_checker : public base_checker {
public:
    nielsen_checker(constraint_manager* cm,length_manager* lm, arrangement_graph* ag)
        : base_checker(cm, lm, ag) {};
    ~nielsen_checker(){};
    
    int check(core::theories::theory_conflict& out_conflict) override;
    int preprocess(bool underapprox=false) override;
    void propagate_eqs();
    int length_sat(equation_group eq_group);
    void calc_alphabet_and_split();
    equation_group trim(equation_group group);
    equation_group trans(equation_group group);
    std::vector<equation_group> nielsen_rules(equation_group group, size_t idx);
    void separate_eqs(){
        std::vector<word_equation> new_equations;

        for(auto eq: equations_){
            std::unordered_map<mocha::Term, int> term_count_lhs,term_count_rhs;
            int len_l = 0, len_r = 0;
            size_t size =std::min(eq.left.terms.size(), eq.right.terms.size());
            size_t i=-1;
            auto left_begin = eq.left.terms.begin(),right_begin = eq.right.terms.begin();
            for(i=0;i<size;i++){
                if(term_is_string_literal(eq.left.terms[i].term)){
                    len_l += term_string_value(eq.left.terms[i].term).size();
                }else term_count_lhs[eq.left.terms[i].term]++;
                if(term_is_string_literal(eq.right.terms[i].term)){
                    len_r += term_string_value(eq.right.terms[i].term).size();
                }else term_count_rhs[eq.right.terms[i].term]++;
                if(term_count_lhs==term_count_rhs&&len_l==len_r){
                    word_equation new_eq;
                    word_sequence left_seq(std::vector<string_term>(left_begin, eq.left.terms.begin()+i+1));
                    word_sequence right_seq(std::vector<string_term>(right_begin, eq.right.terms.begin()+i+1));
                    new_eq.left = left_seq; new_eq.right = right_seq;
                    new_eq.source_literal = eq.source_literal;
                    new_equations.push_back(new_eq);
                    left_begin = eq.left.terms.begin()+i+1;
                    right_begin = eq.right.terms.begin()+i+1;
                }
            }
            if(left_begin!=eq.left.terms.end()|| right_begin!=eq.right.terms.end()){
                word_equation new_eq;
                word_sequence left_seq=word_sequence(std::vector<string_term>());
                word_sequence right_seq=word_sequence(std::vector<string_term>());
                if(left_begin!=eq.left.terms.end())
                    left_seq = word_sequence(std::vector<string_term>(left_begin, eq.left.terms.end()));
                if(right_begin!=eq.right.terms.end())
                    right_seq = word_sequence(std::vector<string_term>(right_begin,  eq.right.terms.end()));
                new_eq.left = left_seq; new_eq.right = right_seq;
                new_eq.source_literal = eq.source_literal;
                new_equations.push_back(new_eq);
            }
        }

        equations_ = new_equations;
    }

    void group_equations_by_variable();

    void remove_trivial();

    void init_computation() override;

    std::pair<LenNode, LenNodePrecision> get_lengths() override{
        return {LenNode(LenNodeType::TRUE), LenNodePrecision::PRECISE};
    }

    word_equation normalize(Meta meta);

private:
    std::vector<word_equation> equations_;
    std::unordered_map<mocha::Term, mocha::Term> alphabet_of_vars_;
    std::vector<equation_group> equations_groups_;
};

} // namespace mocha::theories::strings
