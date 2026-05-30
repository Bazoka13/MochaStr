#pragma once

#include <vector>
#include <unordered_map>
#include <cstdint>
#include <climits>
#include <optional>
#include <memory>
#include <unordered_set>
#include <vector>

#include "mocha/utils/cvc5_wrapper.h"
#include "core/theories/theory_interface.h"
#include "mocha/api/term.h"
// #include "mocha/theories/strings/mata_wrapper.h"
// #include "mochata/api.hpp"
#include "mocha/theories/strings/string_constraint.h"
#include "mocha/theories/strings/string_utils.h"
using namespace mata;
using namespace mata::nfa;
using namespace mata::nft;

// using namespace mochata;
// using namespace mochata::algorithms;
using TermManager = mocha::core::term::TermManager;

namespace mocha::theories::strings {

struct LengthContext{
    // for now, we use external lia solver
    std::shared_ptr<cvc5::TermManager> tm;
    std::shared_ptr<cvc5::Solver> solver;
    std::vector<cvc5::Term> assertions; // current context of length constraints, to be passed to cvc5 for checking satisfiability of length constraints with context
    
    std::map<std::string, unsigned> quantified_vars{};
    std::map<std::string, cvc5::Term> built{};
    std::map<Term, cvc5::Term> known_terms{};
    int current_quantif_depth = 0;  

};

struct LengthInfo {
    // Term have two kinds: var or str_concat
    LengthInfo() = default;
    LengthInfo(Term less, Term more, bool is_num_less,bool is_eq) : less(less), more(more), is_num_less(is_num_less), is_eq(is_eq) {}
    Term less; 
    Term more;
    bool is_num_less{false};
    bool is_eq{false};
};

// Length abstraction: extract integer constraints from string constraints
class length_manager {
public:
    length_manager()=default;
    ~length_manager()=default;
    length_manager(const length_manager& other) = default;
    length_manager(std::shared_ptr<TermManager> tm): tm(tm) {std::cout<<tm<<"\n";}

    std::vector<LengthInfo> get_length_info() const{
        return length_info;
    }
    
    std::unordered_set<mocha::Term> len_vars() {
        return len_vars_;
    }
    void insert_len_var(Term term){
        if(term_is_variable(term)&&term_is_string(term)){
            len_vars_.insert(term);
        }
        auto children = term_children(term);
        for(auto c: children){
            insert_len_var(c);
        }
    }

    std::vector<string_constraint> get_implied_constraints(){
        is_implied = true;
        std::vector<string_constraint> constraints;
        for(auto info: length_info){
            if(info.is_eq){
                if(term_is_variable(info.less)) continue; // we handle this later
                else{
                    Term var = tm->mk_var(core::types::kStringSortId, "__len_var");
                    int lp = 0;
                    for(auto i:term_children(info.less)){
                        if(term_is_variable(i)){
                            lp+=virtual_bound.find(i)!=virtual_bound.end()?virtual_bound[i]:0;
                        }
                    }
                    int v = term_int_value(info.more);
                    if(lp>v) {
                        already_conflict = true;
                        continue;
                    }
                    if(info_to_var_.find(info.less)==info_to_var_.end()){
                        info_to_var_[info.less] = var;
                        Term eq_term = tm->mk_eq(var, info.less);
                        string_constraint cst{constraint_type::equality, eq_term, {var,info.less}, false, -1};
                        constraints.push_back(cst); 
                    }else{
                        var = info_to_var_[info.less];
                    }
                    if(v==0){
                        Term emp = tm->make_literal("", core::types::kStringSortId, false, utils::mstring{});
                        Term eq_term_2 = tm->mk_eq(var, emp);
                        string_constraint cst2{constraint_type::equality, eq_term_2, {var,emp}, false, -1};
                        constraints.push_back(cst2);
                        continue;
                    }
                    Term re_term = v==1?tm->mk_re_allchar():tm->mk_re_loop(tm->mk_re_allchar(),v,v);
                    Term in_re_term = tm->mk_str_in_re(var, re_term);
                    string_constraint cst2{constraint_type::membership, in_re_term, {var,re_term}, false, -1};
                    constraints.push_back(cst2);
                }
            }else if(info.is_num_less){
                if(term_is_variable(info.more)) continue; // we handle this later
                int v = term_int_value(info.less);
                int lp = 0;
                for(auto i:term_children(info.more)){
                    if(term_is_variable(i)){
                        lp+=virtual_bound.find(i)!=virtual_bound.end()?virtual_bound[i]:0;
                    }
                }
                if(lp>=v) continue;
                Term var = tm->mk_var(core::types::kStringSortId, "__len_var");
                if(info_to_var_.find(info.more)==info_to_var_.end()){
                    info_to_var_[info.more] = var;
                    Term eq_term = tm->mk_eq(var, info.more);
                    string_constraint cst{constraint_type::equality, eq_term, {var,info.more}, false, -1};
                    constraints.push_back(cst); 
                }else{
                    var = info_to_var_[info.more];
                }
                // |v1|+|v2| >= v -> var in re.loop(allchar,v,v) + var in re.all
                Term re_term = tm->mk_re_concat({tm->mk_re_loop(tm->mk_re_allchar(),v,v),tm->mk_re_all()});
                Term in_re_term = tm->mk_str_in_re(var, re_term);
                string_constraint cst2{constraint_type::membership, in_re_term, {var,re_term}, false, -1};
                constraints.push_back(cst2);
                // Term re_term2 = tm->mk_re_all();
                // Term in_re_term2 = tm->mk_str_in_re(var, re_term2);
                // string_constraint cst3{constraint_type::membership, in_re_term2, {var,re_term2}, false, -1};
                // constraints.push_back(cst3);
            }else{
                if(term_is_variable(info.less)) continue; // we handle this later
                int v = term_int_value(info.more);
                if(v==0){
                    std::unordered_set<Term> empty_set;
                    for(auto c: term_children(info.less)){
                        if(term_is_variable(c)){
                            empty_set.insert(c);
                        }
                    }
                    for(auto var: empty_set){
                        auto emp = tm->make_literal("", core::types::kStringSortId, false, utils::mstring{});
                        Term eq_term = tm->mk_eq(var, emp);
                        string_constraint cst{constraint_type::equality, eq_term, {var,emp}, false, -1};
                        constraints.push_back(cst); 
                    }
                }
                Term var = tm->mk_var(core::types::kStringSortId, "__len_var");
                if(info_to_var_.find(info.less)==info_to_var_.end()){
                    info_to_var_[info.less] = var;
                    Term eq_term = tm->mk_eq(var, info.less);
                    string_constraint cst{constraint_type::equality, eq_term, {var,info.less}, false, -1};
                    constraints.push_back(cst); 
                }else{
                    var = info_to_var_[info.less];
                }
                // |v1|+|v2| <= v -> var in re.loop(allchar,0,v)
                Term re_term = tm->mk_re_loop(tm->mk_re_allchar(),0,v);
                Term in_re_term = tm->mk_str_in_re(var, re_term);
                string_constraint cst2{constraint_type::membership, in_re_term, {var,re_term}, false, -1};
                constraints.push_back(cst2);
            }
        }
        // not eq
        for(auto eq:not_eqs){
            int v = term_int_value(eq.more);
            Term concat = eq.less;
            Term var = concat;
            if(!term_is_variable(concat)){

                int lp = 0;
                for(auto i:term_children(concat)){
                    if(term_is_variable(i)){
                        lp+=virtual_bound.find(i)!=virtual_bound.end()?virtual_bound[i]:0;
                    }
                }
                if(lp>v) continue;

                var = tm->mk_var(core::types::kStringSortId, "__len_var");
                if(info_to_var_.find(concat)==info_to_var_.end()){
                    info_to_var_[concat] = var;
                    Term eq_term = tm->mk_eq(var, concat);
                    string_constraint cst{constraint_type::equality, eq_term, {var,concat}, false, -1};
                    constraints.push_back(cst);
                }else{
                    var = info_to_var_[concat];
                }

                // Term new_eq = tm->mk_eq(var, concat);
                // string_constraint cst{constraint_type::equality, new_eq, {var,concat}, false, -1};
                // constraints.push_back(cst);
            }
            // var not in re.loop(allchar,v,v)
            Term re_term = tm->mk_re_loop(tm->mk_re_allchar(),v,v);
            Term in_re_term = tm->mk_str_in_re(var, re_term);
            string_constraint cst{constraint_type::membership, in_re_term, {var,re_term}, true, -1};
            constraints.push_back(cst);   
        }
        // handle single var
        for(auto [var, bound]: length_bound){
                
            if(bound.first==bound.second){
                // |var| = bound.first
                int v = bound.first;
                if(v==0){
                    Term emp = tm->make_literal("", core::types::kStringSortId, false, utils::mstring{});
                    Term eq_term = tm->mk_eq(var, emp);
                    string_constraint cst{constraint_type::equality, eq_term, {var,emp}, false, -1};
                    constraints.push_back(cst);
                    continue;
                }
                Term re_term = v==1?tm->mk_re_allchar():tm->mk_re_loop(tm->mk_re_allchar(),v,v);
                Term in_re_term = tm->mk_str_in_re(var, re_term);
                string_constraint cst2{constraint_type::membership, in_re_term, {var,re_term}, false, -1};
                constraints.push_back(cst2);
            }else if(bound.second!=INT_MAX){
                // bound.first <= |var| <= bound.second
                // var in re.loop(allchar,bound.first,bound.second)
                Term re_term = tm->mk_re_loop(tm->mk_re_allchar(),bound.first,bound.second);
                Term in_re_term = tm->mk_str_in_re(var, re_term);
                string_constraint cst{constraint_type::membership, in_re_term, {var,re_term}, false, -1};
                constraints.push_back(cst); 
            }else{
                // |var| >= bound.first -> var in re.loop(allchar,bound.first,bound.first) + re.all
                int v = bound.first;
                Term re_term = tm->mk_re_concat({tm->mk_re_loop(tm->mk_re_allchar(),v,v),tm->mk_re_all()});
                Term in_re_term = tm->mk_str_in_re(var, re_term);
                string_constraint cst{constraint_type::membership, in_re_term, {var,re_term}, false, -1};
                constraints.push_back(cst); 
                // Term re_term2 = tm->mk_re_all();
                // Term in_re_term2 = tm->mk_str_in_re(var, re_term2);
                // string_constraint cst2{constraint_type::membership, in_re_term2, {var,re_term2}, false, -1};
                // constraints.push_back(cst2);
            }
        }
        return constraints;
    }
    int gcd(int a, int b){
        if(b==0) return a;
        return gcd(b, a%b);
    }

    bool is_var_eq_rep_all(Term lhs,Term rhs){
        if(term_kind(lhs)==Kind::STR_LENGTH&&term_kind(rhs)==Kind::STR_LENGTH){
            lhs= term_children(lhs)[0];
            rhs= term_children(rhs)[0];
            if(term_is_variable(lhs)&&term_is_variable(rhs)&&term_to_string(lhs)[0]!='@'&&term_to_string(rhs).contains('@__rep_all')){
                return true;
            }
            std::swap(lhs,rhs);
            if(term_is_variable(lhs)&&term_is_variable(rhs)&&term_to_string(lhs)[0]!='@'&&term_to_string(rhs).contains('@__rep_all')){
                return true;
            }
        }
        return false;
    }

    // Add length constraint for a string term
    int add(string_constraint cst){
        if(!cst.negative && term_kind(cst.root)==Kind::EQ){
            auto eq_children = term_children(cst.root);
            if(eq_children.size()==2){
                if(eq_children[0]==eq_children[1])return 0;
                if(is_var_eq_rep_all(eq_children[0], eq_children[1])){
                    return 0;
                }
                Term lhs;
                Term rhs;
                if(try_get_eq_class_key(eq_children[0], lhs) && try_get_eq_class_key(eq_children[1], rhs)){
                    uf_merge(lhs, rhs);
                    // std::cout<<"Merging "<<term_to_string(lhs)<<" and "<<term_to_string(rhs)<<" in length manager\n";
                    // insert_len_var(lhs);
                    // insert_len_var(rhs);
                }
            }
        }
        if(cst.source_literal>0){
            Term tmp = cst.root;
            if(cst.negative) tmp = tm->mk_not(cst.root);
            added_assertions.push_back(tmp);
            literal_mapper[tmp] = cst.negative? -cst.source_literal : cst.source_literal;
            return 0;
        }
        // std::cout<<"Added length constraint: "<<term_to_string(cst.root)<<"\n";
        is_empty = false;
        auto children = term_children(cst.root);
        if(children.size()!=2){
            std::cout<<term_to_string(cst.root)<<" has unexpected number of children: "<<children.size()<<"\n";
            throw std::runtime_error("unexpected number of children for length constraint");
        }
        int nu=0;
        bool is_larger=false;
        std::vector<Term> concats;
        Term term = cst.root;
        Term for_compare = term;
        if(cst.negative) {
            if(term_kind(term)==Kind::LT)for_compare = tm->mk_geq(children[0], children[1]);
            else if(term_kind(term)==Kind::LEQ) for_compare = tm->mk_gt(children[0], children[1]);
            else if(term_kind(term)==Kind::GT) for_compare = tm->mk_leq(children[0], children[1]);
            else if(term_kind(term)==Kind::GEQ) for_compare = tm->mk_lt(children[0], children[1]);
        }
        if(extract_str_len_eq(cst.root, concats, nu)){
            std::unordered_map<Term, int> count_mp;
            for(auto i:concats){
                count_mp[i]+=1;
                // std::cout<<"Extracted length constraint: |"<<term_to_string(i)<<"| = "<<nu<<"\n";
            }
            int g = count_mp[concats[0]];
            for(auto& [k,v]: count_mp){
                g = gcd(g,v);
            }
            if(g>1){
                nu/=g;
            }
            concats.clear();
            for(auto& [k,v]: count_mp){
                for(int i=0;i<v/g;i++){
                    concats.push_back(k);
                }
            }
            sort(concats.begin(), concats.end(), [](const Term& a, const Term& b){
                return a.id() < b.id();
            });
            // for(auto i:concats){
            //     std::cout<<"Extracted length constraint: |"<<term_to_string(i)<<"| = "<<nu<<"\n";
            // }
            Term num = tm->make_literal(std::to_string(nu), core::types::kIntSortId, false);
            if(cst.negative){
                if(nu<0)return 0;
                Term tmp = concats.size()==1?concats[0]:tm->mk_str_concat(concats);
                not_eqs.emplace_back(tmp, num,false, true);
                return 10;
            }else{
                if(nu<0){
                    already_conflict = true;
                    return 0;
                }
               
                if(concats.size()==1){
                    // |v| = t
                    // length_info.emplace_back(concats[0], term, false, true);
                    if(!update_bound(concats[0], nu, nu)){
                        already_conflict = true;
                    }
                }else{
                    // have_other_length_constraints = true;
                    // |v1| + |v2| + ... = t
                    length_info.emplace_back(tm->mk_str_concat(concats), num, false, true);
                }
            }
            return 10;
        }else if(extract_str_len_compare(for_compare, concats, nu,is_larger)){
            // std::cout<<term_to_string(cst.root)<<" implies length constraint: ";
            // std::cout<<tm<<"\n";
            std::unordered_map<Term, int> count_mp;
            for(auto i:concats){
                count_mp[i]+=1;
                // std::cout<<"Extracted length constraint: |"<<term_to_string(i)<<"| = "<<nu<<"\n";
            }
            int g = count_mp[concats[0]];
            for(auto& [k,v]: count_mp){
                g = gcd(g,v);
            }
            if(g>1){
                nu/=g;
            }
            concats.clear();
            for(auto& [k,v]: count_mp){
                for(int i=0;i<v/g;i++){
                    concats.push_back(k);
                }
            }
            sort(concats.begin(), concats.end(), [](const Term& a, const Term& b){
                return a.id() < b.id();
            });
            // for(auto i:concats){
            //     std::cout<<"Extracted length constraint: |"<<term_to_string(i)<<"| = "<<nu<<"\n";
            // }
            // exit(0);
            // sort(concats.begin(), concats.end(), [](const Term& a, const Term& b){
            //     return a.id() < b.id();
            // });
            // std::cout<<nu<<"\n";

            Term num = tm->make_literal(std::to_string(nu), core::types::kIntSortId, false,{});
            if(is_larger){
                // num >= |v1| + |v2| + ...
                if(nu<0){
                    already_conflict = true;
                    return 0;
                }
                if(concats.size()==1&&!update_bound(concats[0], 0, nu)){
                    already_conflict = true;
                    // length_info.emplace_back(concats[0],term, false, false);
                }else{
                    length_info.emplace_back(tm->mk_str_concat(concats), num, false, false);
                }  
                return 10;         
            }else{
                // num <= |v1| + |v2| + ...
                if(nu<=0){
                    return 0;
                }
                // std::cout<<"Adding length constraint: "<<term_to_string(cst.root)<<" implies |";
                if(concats.size()==1&&!update_bound(concats[0],  nu,INT_MAX)){
                    already_conflict = true;
                    // length_info.emplace_back(term, concats[0],true, false);
                }else{
                    // have_other_length_constraints = true;
                    // if(cst.negative) term = tm->mk_not(cst.root);
                    // length_constraints.push_back(term);
                    // insert_len_var(cst.root);
                    // return;
                    length_info.emplace_back(num,tm->mk_str_concat(concats), true, false);      
                }
                return 10;    
            }
        }else{
            have_other_length_constraints = true;
            if(cst.negative) term = tm->mk_not(cst.root);
            length_constraints.push_back(term);
            insert_len_var(cst.root);
            // std::cout<<"Added length constraint: "<<term_to_string(term)<<"\n";
            return 0;
        }
    }
    
    std::unordered_set<mocha::Term> get_init_len_vars(std::unordered_map<mocha::Term, std::shared_ptr<Nfa>>& term_to_nfa) {
        std::unordered_set<mocha::Term> init_len_vars;
        for (const auto& var : len_vars_) {
            if (term_to_nfa.find(var) != term_to_nfa.end()) {
                init_len_vars.insert(var);
            }
        }
        return init_len_vars;
    }
   
    std::pair<int64_t, int64_t> get_length_bounds(mocha::Term term) const{
        Term rep = uf_find(term);
        auto it = length_bound.find(rep);
        if(it!=length_bound.end()){
            return it->second;
        }else{
            return {0, INT_MAX}; // default length bounds: [0, +inf)
        }
    }
    bool are_length_equivalent(Term lhs, Term rhs) const {
        Term lhs_key;
        Term rhs_key;
        if(!try_get_eq_class_key(lhs, lhs_key) || !try_get_eq_class_key(rhs, rhs_key)){
            return false;
        }
        if(uf_find(lhs_key) == uf_find(rhs_key)){
            return true;
        }
        
        return false;
    }
    void build_len_var(mocha::Term v){
        built_len_vars_.insert(v);
    }

    int check_len_sat( LengthContext ctx) ;
    
    void reset(){
        len_vars_.clear();
        info_to_var_.clear();
        for(auto i:built_len_vars_){
            len_vars_.insert(i);
        }
        eq_parent_.clear();
        eq_rank_.clear();
        eq_id_to_term_.clear();
        length_info.clear();
        length_bound.clear();
        virtual_bound.clear();
        length_constraints.clear();
        already_conflict = false;
        have_other_length_constraints = false;
        not_eqs.clear();
        is_empty = true;
        is_implied = false;
        added_assertions.clear();
        literal_mapper.clear();
    }
    
    bool update_bound(Term var, int lo, int hi){
        // std::cout<<"Updating length bound for "<<term_to_string(var)<<": "<<lo<<" <= |var| <= "<<hi<<"\n";
        // Term rep = uf_find(var);
        auto it = length_bound.find(var);
        if(it==length_bound.end()){
            length_bound[var] = {lo, hi};
            return true;
        }else{
            auto& [current_lower, current_upper] = it->second;
            if(hi<current_lower||lo>current_upper){
                return false;
            }
            current_lower = std::max(current_lower, lo);
            current_upper = std::min(current_upper, hi);
            return true;
        }
    }
    int length_propagate(core::theories::theory_conflict& out_conflict);
    bool already_conflict{false};
    bool have_other_length_constraints{false};
    bool is_empty{true};
    void set_term_manager(std::shared_ptr<TermManager> term_manager){
        tm = term_manager;
    }
    LenNode get_lengths();
    bool have_bounds() const{
        return !length_bound.empty();
    }
    bool is_implied{false};
    void set_cnf_container(core::sat::cnf_container* c_container){
        cnf_container_ = c_container;
    }
    void update_virtual_bound(Term var, int bound){
        if(virtual_bound.find(var)==virtual_bound.end()){
            virtual_bound[var] = bound;
        }else{
            virtual_bound[var] = std::max(bound, virtual_bound[var]);
        }
    }

private:
    bool try_get_eq_class_key(Term term, Term& key) const {
        if(term_is_variable(term)){
            key = term;
            return true;
        }
        if(term_kind(term)!=Kind::STR_LENGTH){
            return false;
        }
        auto children = term_children(term);
        if(children.size()!=1 || !term_is_variable(children[0])){
            return false;
        }
        key = children[0];
        return true;
    }

    TermId uf_find_id(Term term){
        if(!term.valid()){
            return kInvalidTermId;
        }
        TermId id = term.id();
        auto it = eq_parent_.find(id);
        if(it==eq_parent_.end()){
            eq_parent_[id] = id;
            eq_rank_[id] = 0;
            eq_id_to_term_[id] = term;
            return id;
        }

        TermId current = id;
        while(eq_parent_[current] != current){
            current = eq_parent_[current];
        }
        TermId root = current;

        current = id;
        while(eq_parent_[current] != current){
            TermId next = eq_parent_[current];
            eq_parent_[current] = root;
            current = next;
        }
        return root;
    }

    Term uf_find(Term term) const{
        if(!term.valid()){
            return term;
        }
        auto it = eq_parent_.find(term.id());
        if(it==eq_parent_.end()){
            return term;
        }
        TermId current = term.id();
        while(eq_parent_.at(current) != current){
            current = eq_parent_.at(current);
        }
        auto rep_it = eq_id_to_term_.find(current);
        if(rep_it!=eq_id_to_term_.end()){
            return rep_it->second;
        }
        return Term(current, term.context());
    }

    void merge_bounds_after_union(TermId keep_root, TermId merged_root){
        auto keep_term_it = eq_id_to_term_.find(keep_root);
        auto merged_term_it = eq_id_to_term_.find(merged_root);
        if(keep_term_it==eq_id_to_term_.end() || merged_term_it==eq_id_to_term_.end()){
            return;
        }

        Term keep_term = keep_term_it->second;
        Term merged_term = merged_term_it->second;
        auto keep_bound_it = length_bound.find(keep_term);
        auto merged_bound_it = length_bound.find(merged_term);
        if(merged_bound_it==length_bound.end()){
            return;
        }
        if(keep_bound_it==length_bound.end()){
            length_bound[keep_term] = merged_bound_it->second;
            length_bound.erase(merged_bound_it);
            return;
        }

        int new_lo = std::max(keep_bound_it->second.first, merged_bound_it->second.first);
        int new_hi = std::min(keep_bound_it->second.second, merged_bound_it->second.second);
        if(new_hi < new_lo){
            already_conflict = true;
        }
        keep_bound_it->second = {new_lo, new_hi};
        length_bound.erase(merged_bound_it);
    }

    void uf_merge(Term lhs, Term rhs){
        if(!lhs.valid() || !rhs.valid()){
            return;
        }
        TermId root_lhs = uf_find_id(lhs);
        TermId root_rhs = uf_find_id(rhs);
        if(root_lhs == root_rhs){
            return;
        }

        std::uint8_t rank_lhs = eq_rank_[root_lhs];
        std::uint8_t rank_rhs = eq_rank_[root_rhs];
        if(rank_lhs < rank_rhs){
            std::swap(root_lhs, root_rhs);
            std::swap(rank_lhs, rank_rhs);
        }

        eq_parent_[root_rhs] = root_lhs;
        if(rank_lhs == rank_rhs){
            ++eq_rank_[root_lhs];
        }
        // merge_bounds_after_union(root_lhs, root_rhs);
    }

    std::unordered_set<Term> len_vars_;
    std::unordered_set<Term> built_len_vars_;
    std::unordered_map<TermId, TermId> eq_parent_;
    std::unordered_map<TermId, std::uint8_t> eq_rank_;
    std::unordered_map<TermId, Term> eq_id_to_term_;

    std::unordered_map<Term, Term> info_to_var_;
    std::vector<LengthInfo> length_info;
    std::vector<LengthInfo> not_eqs;
    std::unordered_map<Term, std::pair<int,int>> length_bound; // use -1 to represent infinity
    std::vector<Term> length_constraints; // these constraints are solved as IntegerArith constraints
    std::shared_ptr<TermManager> tm;
    std::set<int> literals;
    std::vector<Term> added_assertions;
    std::unordered_map<Term, int> literal_mapper;
    core::sat::cnf_container* cnf_container_{nullptr};

    std::unordered_map<Term, int> virtual_bound; // 估计字符长度
    
    

};


LenNode get_lengths(const mata::nfa::Nfa& aut, const Term& var);
LenNodePrecision get_resulting_precision_for_conjunction(const LenNodePrecision& p0, const LenNodePrecision& p1);

LengthContext build_length_context(LenNode len_node);

LenNode term_to_len_node(const Term& term);

cvc5::Term dfs_convert_len_node(LenNode len_node,LengthContext& ctx);

cvc5::Term construct_z3_expr_for_len_node_quantifier(LenNode node,cvc5::Kind kind,LengthContext& ctx);

cvc5::Term convert_len_node_leaf(LenNode node,LengthContext& ctx) ;

} // namespace mocha::theories::strings
