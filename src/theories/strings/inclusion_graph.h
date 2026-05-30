#pragma once

#include <vector>
#include <tuple>
#include <map>
#include <unordered_set>
#include <set>

#include "mocha/api/term.h"
#include "mocha/theories/strings/string_constraint.h"

namespace mocha::theories::strings {

class Node{
    public:
        Node(Meta meta_term_,bool rev): meta_term(meta_term_), reversed(rev) {}
        Node() = default;
        ~Node() = default;
        bool is_reversed() const { return reversed; }
        bool is_reverse_of(const Node& other) const {
            return meta_term == other.meta_term && reversed != other.reversed;
        }
        Node get_reversed() const {
            return Node(meta_term, !reversed);
        }
        std::string to_string() const {
            return meta_term.to_string(reversed);
        }
        std::vector<Term> get_left() const {
            if (meta_term.is_transducer()) {
                if (!is_reversed()) {
                    return meta_term.get_output();
                } else {
                    return meta_term.get_input();
                }
            } else {
                if (!is_reversed()) {
                    return meta_term.get_left_side();
                } else {
                    return meta_term.get_right_side();
                }
            }
        }
        std::vector<Term> get_right() const {
            if (meta_term.is_transducer()) {
                if (!is_reversed()) {
                    return meta_term.get_input();
                } else {
                    return meta_term.get_output();
                }
            } else {
                if (!is_reversed()) {
                    return meta_term.get_right_side();
                } else {
                    return meta_term.get_left_side();
                }
            }
        }
        Meta get_real_meta() const {
            if (!is_reversed()) {
                return meta_term;
            } else {
                return meta_term.get_switched_sides_meta();
            }
        }

        auto operator<=>(const Node& other) const = default;
        Meta meta_term;
    private:
        
        bool reversed;
};

class InclusionGraph {
    public:
        InclusionGraph() = default;
        ~InclusionGraph() = default;
        
        void add_node(Node& node){
            if(mem.find(node)!=mem.end()){
                return;
            }
            nodes_.push_back(node);
            mem.insert(node);
        }
        void remove_all_edges(const Node& node){
            for(const auto& t: g[node]){
                g_inv[t].erase(node);
            }
            g[node].clear();
        }
        void remove_edge(const Node& s, const Node& t){
            g[s].erase(t);
            g_inv[t].erase(s);
        }
        void add_edge(const Node& s, const Node& t){
            g[s].insert(t);
            g_inv[t].insert(s);
        }
        void calc_cycles();
        bool is_cyclic(){
            return have_cycles;
        }
        bool empty() const {
            return nodes_.empty();
        }
        const std::vector<Node>& get_nodes() const {
            return nodes_;
        }
        bool is_on_cycle(const Node& node) const {
            if(mem.count(node) == 0) throw std::out_of_range("Node not found in graph");
            return (on_cycle.find(node) ==  on_cycle.end()) ? false : on_cycle.at(node);
        }
        const std::vector<Node>& get_sorted_nodes() const {
            //todo:
            return nodes_;
        }
        std::string to_dot() const{
            std::string output = "digraph inclusionGraph {\nnode [shape=none];\n";
            for (const auto& s: nodes_) {
                output += "\"" + s.to_string() + "\" -> {";
                if(g.find(s)==g.end()) {
                    output += "}\n";
                    continue;
                }
                for (const auto& t : g.at(s)) {
                    output += "\"" + t.to_string() + "\" ";
                }
                output += "} [label=\"\"]\n";
            }
            output += "}\n";
            return output;
        }
        void add_inclusion_graph_edges();
        std::map<Node, std::set<Node>> g, g_inv;  // use size_t graph now
    private:
        std::map<Node, bool> on_cycle;
        std::map<Node, size_t> scc;
        bool have_cycles{false};
        std::vector<Node> nodes_;
        std::set<Node> mem;
};

InclusionGraph build_initial_inclusion_graph(const Formula& metas, bool sort_);
InclusionGraph build_inclusion_graph(const Formula& metas, bool sort_); 
InclusionGraph build_inclusion_graph(InclusionGraph& graph,bool sort_);



} //namespace mocha::theories::strings
