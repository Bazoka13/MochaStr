#include "arrangement_graph.h"
#include "mocha/theories/strings/string_utils.h"

#include <algorithm>
#include <unordered_set>

namespace mocha::theories::strings {

// Hash function for pairs
struct pair_hash {
    std::size_t operator()(const std::pair<mocha::Term, mocha::Term>& p) const {
        return std::hash<mocha::Term>{}(p.first) ^ 
               (std::hash<mocha::Term>{}(p.second) << 1);
    }
};

// Union-find with path compression implementation
class arrangement_graph::impl {
public:
    impl() = default;
    bool has_conflict = false;

    std::unordered_map<int, int> vis;
    // more diseq will cause more time in conflict check, so we can use vis to skip some diseq that is not relevant
    // z3 is really fast in cdcl-t :(
    std::unordered_map<int, std::vector<int>> adj;

    // Union-find parent map
    std::unordered_map<mocha::Term, mocha::Term> parent_;

    std::unordered_map<mocha::Term, int> min_length_;

    // for each variable, maintain a list of terms that are equal to it
    std::unordered_map<mocha::Term, std::vector<mocha::Term>> var_to_eq;
    
    // Equality reasons: which literals caused this equality
    std::unordered_map<std::pair<mocha::Term, mocha::Term>, std::vector<int>, 
                       pair_hash> equality_reasons_;
    
    // Disequality constraints
    std::unordered_map<std::pair<mocha::Term, mocha::Term>, std::vector<int>,
                       pair_hash> disequality_reasons_;
    
    // Trail for backtracking
    struct trail_entry {
        enum class type { merge, equality, disequality } entry_type;
        mocha::Term lhs;
        mocha::Term rhs;
    };
    std::vector<trail_entry> trail_;
    std::vector<size_t> trail_markers_;
    bool check_conflict(){
        auto ut = new stringUtils();
        std::vector<Term> terms;
        for(const auto& [t,par]:parent_){
            terms.push_back(t);
        }
        for(const auto& t:terms){
            find_internal(t);
        }
        for(const auto& [t,par]:parent_){
            for(const auto& [t2,par2]:parent_){ 
                if(t!=t2&&par==par2){
                    // std::cout<<"check conflict between "<<term_to_string(t)<<" and "<<term_to_string(t2)<<"\n";
                    // std::cout<<"their parents are "<<term_to_string(par)<<" and "<<term_to_string(par2)<<"\n";
                    auto t_c = ut->divide_str_term(t);
                    auto t2_c = ut->divide_str_term(t2);
                    int x =ut->estimate_length_order(t, t2);

                    if(x==-1||x==1){
                        // std::cout<<"Conflict detected between "<<term_to_string(t)<<" and "<<term_to_string(t2)<<"\n";
                            
                        has_conflict = true;
                        return has_conflict;
                    }
                    if(t_c.size()<t2_c.size()){
                        std::swap(t_c, t2_c);
                    }
                    int i = 0;
                    for(i = 0; i < t_c.size() && i < t2_c.size(); ++i){
                        if(term_is_string_literal(t_c[i])&&term_is_string_literal(t2_c[i])&&t_c[i]!=t2_c[i]){
                            // std::cout<<"Conflict detected between "<<term_to_string(t)<<" and "<<term_to_string(t2)<<"\n";
                            has_conflict = true;
                            return has_conflict;
                        }else if(find_internal(t_c[i])==find_internal(t2_c[i])){
                            continue;
                        }else{
                            break;
                        }
                    }
                    if(i==t_c.size()){
                        for(size_t j = i; j < t2_c.size(); ++j){
                            if(term_is_string_literal(t2_c[j])){
                                // std::cout<<"Conflict detected between "<<term_to_string(t)<<" and "<<term_to_string(t2)<<"\n";
                            
                                has_conflict = true;
                                return has_conflict;
                            }
                        }
                    }
                    if(i==t2_c.size()){
                        for(size_t j = i; j < t_c.size(); ++j){
                            if(term_is_string_literal(t_c[j])){
                                // std::cout<<"Conflict detected between "<<term_to_string(t)<<" and "<<term_to_string(t2)<<"\n";
                            
                                has_conflict = true;
                                return has_conflict;
                            }
                        }
                    }
                    // check if t_c contains t2_c and other literal with size > 0
                    if(std::find(t_c.begin(), t_c.end(), t2) != t_c.end()){
                        int pos = std::find(t_c.begin(), t_c.end(), t2) - t_c.begin();
                        for(size_t j = 0; j < pos; ++j){
                            if(term_is_string_literal(t_c[j])){
                                // std::cout<<"Conflict detected between "<<term_to_string(t)<<" and "<<term_to_string(t2)<<"\n";
                            
                                has_conflict = true;
                                return has_conflict;
                            }
                        } 
                        for(size_t j = pos+t2_c.size(); j < t_c.size(); ++j){
                            if(term_is_string_literal(t_c[j])){
                                // std::cout<<"Conflict detected between "<<term_to_string(t)<<" and "<<term_to_string(t2)<<"\n";
                            
                                has_conflict = true;
                                return has_conflict;
                            }
                        }
                    }

                }
            
            }
        }
        return has_conflict;
    }
    void reset(){
        vis.clear();
        has_conflict = false;
        parent_.clear();
        min_length_.clear();
        equality_reasons_.clear();
        disequality_reasons_.clear();
        trail_.clear();
        trail_markers_.clear();
    }

    std::vector<std::vector<Term>> get_equivalence_class(){
        std::unordered_map<mocha::Term, std::vector<mocha::Term>> classes;
        for (const auto& [term, parent] : parent_) {
            auto p = find_internal(term);
            classes[p].push_back(term);
        }
        std::vector<std::vector<Term>> result;
        for (const auto& [parent, members] : classes) {
            result.push_back(members);
        }
        return result;
    }

    mocha::Term find_internal(mocha::Term term) {
        if (parent_.find(term) == parent_.end()) {
            parent_[term] = term;
            return term;
        }
        if (parent_[term] != term) {
            parent_[term] = find_internal(parent_[term]);
        }
        return parent_[term];
    }
    void add_edge(int u, int v){
        adj[u].push_back(v);
    }
    void bfs(int source_literal){
        std::queue<int> q;
        q.push(source_literal);
        vis[source_literal] = 1;
        while(!q.empty()){
            int u = q.front();
            q.pop();
            for(int v:adj[u]){
                if(vis[v]==0){
                    vis[v]=1;
                    q.push(v);
                }
            }
        }
    }
    
    void add_equality(mocha::Term lhs, mocha::Term rhs, int source_literal) {
        stringUtils ut;
        if(min_length_.find(lhs)==min_length_.end()){
            auto tmp = ut.get_symbol_count(lhs);
            int len = 0;
            for(const auto& [sym, count]: tmp) len+=count;
            min_length_[lhs] = len;
        }
        if(min_length_.find(rhs)==min_length_.end()){
            auto tmp = ut.get_symbol_count(rhs);
            int len = 0;
            for(const auto& [sym, count]: tmp) len+=count;
            min_length_[rhs] = len;
        }
        if(lhs==rhs)return;

        bfs(abs(source_literal));
        if(vis[-abs(source_literal)]==1){
            has_conflict = true;
            return;
        }

        auto root_lhs = find_internal(lhs);
        auto root_rhs = find_internal(rhs);
        
        auto key = root_lhs.id() < root_rhs.id() ? 
                   std::make_pair(root_lhs, root_rhs) : 
                   std::make_pair(root_rhs, root_lhs);
        equality_reasons_[key].push_back(source_literal);
        
        trail_.push_back({trail_entry::type::equality, root_lhs, root_rhs});
        
        if (root_lhs != root_rhs) {
            merge_internal(root_lhs, root_rhs);
        }
    }
    
    int add_disequality(mocha::Term lhs, mocha::Term rhs, int source_literal) {
        if(vis[-abs(source_literal)]==1){
            return 10;
        }
        if(term_is_string_literal(lhs)){
            if(min_length_.find(rhs)!=min_length_.end()&&min_length_[rhs]>term_string_value(lhs).size()){
                return 10;
            }   
        }
        if(term_is_string_literal(rhs)){
            if(min_length_.find(lhs)!=min_length_.end()&&min_length_[lhs]>term_string_value(rhs).size()){
                return 10;
            }   
        }
        auto root_lhs = find_internal(lhs);
        auto root_rhs = find_internal(rhs);
        if(root_lhs == root_rhs) {
            has_conflict = true;
            return 20; // conflict
        }
        if(term_is_variable(rhs)&&!term_is_variable(lhs)){
            std::swap(lhs, rhs);
            std::swap(root_lhs, root_rhs);
        }

        auto ut = new stringUtils();
        if(term_is_variable(lhs)&&var_to_eq.find(lhs)!=var_to_eq.end()){
            for(const auto& eq_term:var_to_eq[lhs]){
                auto eq_div = ut->divide_str_term(eq_term);
                auto rhs_div = ut->divide_str_term(rhs);
                if(term_is_string_literal(rhs)){
                    int sz = 0;
                    for(const auto&i: eq_div){
                        if(term_is_string_literal(i)){
                            sz++;
                        }
                    }
                    if(sz>rhs_div.size()){
                        return 10; // disequality holds
                    }
                }
                int x =ut->estimate_length_order(eq_term, rhs);
                if(x==-1||x==1){
                    return 10; // disequality holds
                }
                for(size_t i = 0; i < eq_div.size() && i < rhs_div.size(); ++i){
                    if(term_is_string_literal(eq_div[i])&&term_is_string_literal(rhs_div[i])&&eq_div[i]!=rhs_div[i]){
                        return 10; // disequality holds
                    }else if(find_internal(eq_div[i])==find_internal(rhs_div[i])){
                        continue;
                    }else{
                        break;
                    }
                }
                // reverse the order
                for(size_t i = 0; i < eq_div.size() && i < rhs_div.size(); ++i){
                    if(term_is_string_literal(eq_div[eq_div.size()-1-i])&&term_is_string_literal(rhs_div[rhs_div.size()-1-i])&&eq_div[eq_div.size()-1-i]!=rhs_div[rhs_div.size()-1-i]){
                        return 10; // disequality holds
                    }else if(find_internal(eq_div[eq_div.size()-1-i])==find_internal(rhs_div[rhs_div.size()-1-i])){
                        continue;
                    }else{
                        break;
                    }
                }
            }
        }

        auto key = root_lhs.id() < root_rhs.id() ? 
                   std::make_pair(root_lhs, root_rhs) : 
                   std::make_pair(root_rhs, root_lhs);
        disequality_reasons_[key].push_back(source_literal);
        
        trail_.push_back({trail_entry::type::disequality, root_lhs, root_rhs});
        return 0; // success
    }
    
    void merge_internal(mocha::Term lhs, mocha::Term rhs) {
        auto root_lhs = find_internal(lhs);
        auto root_rhs = find_internal(rhs);
        if(term_is_string_literal(root_lhs)&&term_is_string_literal(root_rhs)){
            if(term_string_value(root_lhs)!=term_string_value(root_rhs)){
                has_conflict = true;
            }
        }
        if (root_lhs != root_rhs) {
            if(term_is_string_literal(root_rhs)){
                parent_[root_lhs] = root_rhs;
                min_length_[root_rhs] = std::max(min_length_[root_lhs], min_length_[root_rhs]);
            }
            else{
                parent_[root_rhs] = root_lhs;
                min_length_[root_lhs] = std::max(min_length_[root_lhs], min_length_[root_rhs]);
            }
            trail_.push_back({trail_entry::type::merge, root_lhs, root_rhs});
        }
    }
    
    bool are_equal(mocha::Term lhs, mocha::Term rhs) {
        return find_internal(lhs) == find_internal(rhs);
    }
    
    void build_var_to_eq(){
        var_to_eq.clear();
        std::vector<Term> terms;
        for(const auto& [t,par]:parent_){
            terms.push_back(t);
        }
        for(const auto& t:terms){
            find_internal(t);
        }
        for(const auto& [t,par]:parent_){
            for(const auto& [t2,par2]:parent_){ 
                if(t!=t2&&par==par2){
                    if(term_is_variable(t)){
                        var_to_eq[t].push_back(t2);
                    }
                    if(term_is_variable(t2)){
                        var_to_eq[t2].push_back(t);
                    }
                }
            }
        }
    }

    std::optional<arrangement_graph::conflict_info> find_conflict() {
        for (const auto& [pair, diseq_reasons] : disequality_reasons_) {
            if (are_equal(pair.first, pair.second)) {
                conflict_info conflict;
                conflict.lhs = pair.first;
                conflict.rhs = pair.second;
                conflict.disequality_reasons = diseq_reasons;
                auto key = pair.first.id() < pair.second.id() ?
                          std::make_pair(pair.first, pair.second) :
                          std::make_pair(pair.second, pair.first);
                if (equality_reasons_.find(key) != equality_reasons_.end()) {
                    conflict.equality_reasons = equality_reasons_[key];
                }
                
                return conflict;
            }
        }
        return std::nullopt;
    }
    
    std::vector<std::pair<mocha::Term, mocha::Term>> get_equalities() const {
        std::vector<std::pair<mocha::Term, mocha::Term>> result;
        for (const auto& [pair, _] : equality_reasons_) {
            result.push_back(pair);
        }
        return result;
    }
    
    void push() {
        trail_markers_.push_back(trail_.size());
    }
    
    void pop() {
        if (trail_markers_.empty()) {
            return;
        }
        
        size_t marker = trail_markers_.back();
        trail_markers_.pop_back();
        
        // Undo operations in reverse order
        while (trail_.size() > marker) {
            auto& entry = trail_.back();
            
            switch (entry.entry_type) {
                case trail_entry::type::merge:
                    // Undo merge by resetting parent
                    parent_[entry.rhs] = entry.rhs;
                    break;
                    
                case trail_entry::type::equality: {
                    auto key = entry.lhs.id() < entry.rhs.id() ?
                              std::make_pair(entry.lhs, entry.rhs) :
                              std::make_pair(entry.rhs, entry.lhs);
                    if (!equality_reasons_[key].empty()) {
                        equality_reasons_[key].pop_back();
                        if (equality_reasons_[key].empty()) {
                            equality_reasons_.erase(key);
                        }
                    }
                    break;
                }
                    
                case trail_entry::type::disequality: {
                    auto key = entry.lhs.id() < entry.rhs.id() ?
                              std::make_pair(entry.lhs, entry.rhs) :
                              std::make_pair(entry.rhs, entry.lhs);
                    if (!disequality_reasons_[key].empty()) {
                        disequality_reasons_[key].pop_back();
                        if (disequality_reasons_[key].empty()) {
                            disequality_reasons_.erase(key);
                        }
                    }
                    break;
                }
            }
            
            trail_.pop_back();
        }
    }
};

arrangement_graph::arrangement_graph() : pimpl_(std::make_unique<impl>()) {}
arrangement_graph::~arrangement_graph() = default;
arrangement_graph::arrangement_graph(arrangement_graph&&) noexcept = default;
arrangement_graph& arrangement_graph::operator=(arrangement_graph&&) noexcept = default;

void arrangement_graph::add_equality(mocha::Term lhs, mocha::Term rhs, int source_literal) {
    pimpl_->add_equality(lhs, rhs, source_literal);
}

int arrangement_graph::add_disequality(mocha::Term lhs, mocha::Term rhs, int source_literal) {
    return pimpl_->add_disequality(lhs, rhs, source_literal);
}

mocha::Term arrangement_graph::find(mocha::Term term) {
    return pimpl_->find_internal(term);
}

void arrangement_graph::merge(mocha::Term lhs, mocha::Term rhs) {
    pimpl_->merge_internal(lhs, rhs);
}

bool arrangement_graph::are_equal(mocha::Term lhs, mocha::Term rhs) {
    return pimpl_->are_equal(lhs, rhs);
}

std::optional<arrangement_graph::conflict_info> arrangement_graph::find_conflict() {
    return pimpl_->find_conflict();
}

std::vector<std::pair<mocha::Term, mocha::Term>> arrangement_graph::get_equalities() const {
    return pimpl_->get_equalities();
}

bool arrangement_graph::check_conflict() {
    return pimpl_->check_conflict();
}

void arrangement_graph::reset() {
    pimpl_->reset();
}
void arrangement_graph::build_var_to_eq(){
    pimpl_->build_var_to_eq();
}


void arrangement_graph::push() {
    pimpl_->push();
}

std::vector<std::vector<Term>> arrangement_graph::get_equivalence_class(){
    return pimpl_->get_equivalence_class();
}

void arrangement_graph::pop() {
    pimpl_->pop();
}

void arrangement_graph::add_edge(int u, int v){
    pimpl_->add_edge(u, v);
}

}