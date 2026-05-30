#include <algorithm>
#include <functional>
#include <iostream>
#include "inclusion_graph.h"

namespace mocha::theories::strings {
    bool have_same_var(std::vector<Term> l, std::vector<Term> r) {
        // todo: infer better way
        std::unordered_map<Term, bool> terms_in_l;
        for (const auto& term: l) {
            if(term_is_variable(term)) terms_in_l[term] = true;
        }
        for (const auto& term: r) {
            if(term_is_variable(term)&&terms_in_l.find(term)!=terms_in_l.end()) {
                return true;
            }
        }
        return false;
    }

    void InclusionGraph::add_inclusion_graph_edges() {
        for (auto& source_node: get_nodes() ) {
            for (auto& target_node: get_nodes()) {
                if (source_node == target_node) continue;
                if (have_same_var(source_node.get_left(), target_node.get_right())) {
                    add_edge(source_node, target_node);
                }
            }
        }
    }

    bool have_some_var_twice(const std::vector<Term>& terms) {
        std::unordered_map<Term, bool> terms_in_l;
        for (const Term& term : terms) {
            if (term_is_variable(term)) {
                if (terms_in_l.find(term) != terms_in_l.end()) {
                    return true;
                }
                terms_in_l[term] = true;
            }
        }
        return false;
    }
    void InclusionGraph::calc_cycles(){
        on_cycle.clear();
        scc.clear();

        std::map<Node, size_t> index, lowlink;
        std::map<Node, bool> in_stack;
        std::vector<Node> stack;
        size_t idx = 0;
        size_t scc_id = 0;

        std::function<void(const Node&)> dfs = [&](const Node& v) {
            index[v] = lowlink[v] = idx++;
            stack.push_back(v);
            in_stack[v] = true;

            auto it = g.find(v);
            if (it != g.end()) {
                for (const Node& to : it->second) {
                    if (index.find(to) == index.end()) {
                        dfs(to);
                        lowlink[v] = std::min(lowlink[v], lowlink[to]);
                    } else if (in_stack[to]) {
                        lowlink[v] = std::min(lowlink[v], index[to]);
                    }
                }
            }

            if (lowlink[v] == index[v]) {
                std::vector<Node> component;
                do {
                    Node w = stack.back();
                    stack.pop_back();
                    in_stack[w] = false;
                    scc[w] = scc_id;
                    component.push_back(w);
                } while (component.back() != v);

                bool cycle = component.size() > 1;
                if(cycle) have_cycles = true;
                for (const Node& n : component) {
                    on_cycle[n] = cycle;
                }
                ++scc_id;
            }
        };

        for (const Node& n : nodes_) {
            if (index.find(n) == index.end()) {
                dfs(n);
            }
        }
    }

    InclusionGraph build_initial_inclusion_graph(const Formula& metas, bool sort_){
        InclusionGraph graph;
        for (const auto& mt: metas.get_metas()) {
            if(mt.is_eq() && mt.get_args(0) == mt.get_args(1)) {
                continue;
            }
            Node node_false(mt, false);
            Node node_true(mt, true);
            graph.add_node(node_false);
            graph.add_node(node_true);
        }
        if (graph.empty()) return InclusionGraph{};
        auto g = graph.get_nodes();
        if(sort_){
            g = graph.get_sorted_nodes();
        }
        for (Node s: g) {
            for (Node t: g) {
                if (have_same_var(s.get_left(), t.get_right()) && !(t.is_reverse_of(s) && !have_some_var_twice(s.get_left()))){
                        graph.add_edge(s, t);
                }
            }
        }
        return graph;   
    }
    InclusionGraph build_inclusion_graph(const Formula& metas, bool sort_){
        InclusionGraph ini= build_initial_inclusion_graph(metas, sort_);
        
        return build_inclusion_graph(ini,sort_);
    }
    InclusionGraph build_inclusion_graph(InclusionGraph& graph, bool sort_){
        InclusionGraph inclusion_graph{};

        std::set<Node> erased_nodes;
        bool splitting_graph_changed{ true };
        auto g = graph.get_nodes();
        if(sort_) g= graph.get_sorted_nodes();
        while (splitting_graph_changed) {
            splitting_graph_changed = false;
            for (const Node& node: g) {
                if (erased_nodes.find(node)==erased_nodes.end() && graph.g_inv[node].empty()) { // if node is initial (has no transitions going into it)
                    Node tmp = node;
                    inclusion_graph.add_node(tmp);
                    Node reversed_node=tmp.get_reversed();
                    erased_nodes.insert(node);
                    graph.remove_all_edges(node);
                    erased_nodes.insert(reversed_node);
                    graph.remove_all_edges(reversed_node);
                    splitting_graph_changed = true;
                    break;
                }
            }
        }
        for (auto& node: graph.get_nodes()) {
            if (erased_nodes.find(node) == erased_nodes.end()) {
                Node tmp = node;
                inclusion_graph.add_node(tmp);
            }
        }
        inclusion_graph.add_inclusion_graph_edges();
        inclusion_graph.calc_cycles();
        return inclusion_graph;
    }

}
