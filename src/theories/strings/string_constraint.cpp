#include "mocha/theories/strings/string_constraint.h"

namespace mocha::theories::strings {

void Meta::replace_term(const std::vector<Term>& var, const std::vector<Term>& rep){
    for(auto &arg:args){
        auto it = arg.begin();
        std::vector<Term> tmp;  
        while(it!=arg.end()){
            if(!term_is_variable(*it)&& !term_is_literal(*it)) throw std::runtime_error("predicate term found when replace.");
            if(std::equal(it,it+var.size(),var.begin(),var.end())){
                tmp.insert(tmp.end(),rep.begin(),rep.end());
            }else tmp.push_back(*it);
            it++;
        }
        arg = tmp;
    }
}

void extract_meta(const Term& term, std::vector<mocha::Term>& terms,std::unordered_map<Term, Term>& rep_map){
    if(term_is_string_literal(term)){
        terms.push_back(term);
        return;
    }else if(term_is_variable(term)){
        terms.push_back(term);
        return;
    }else if(term_kind(term)==Kind::STR_CONCAT){
        auto children = term_children(term);
        for(const auto& c: children){
            extract_meta(c, terms,rep_map);
        }
    }else{
        if(rep_map.find(term)!=rep_map.end()){
            extract_meta(rep_map[term], terms,rep_map);
        }else{
            throw std::runtime_error(term_to_string(term)+" is not a supported term in contains constraints");
        }
    }
}
void collect_free_vars_rec(const LenNode& root, std::set<Term>& free_vars, std::set<Term>& quantified_vars) {
    switch (root.type) {
        case LenNodeType::TRUE:
        case LenNodeType::FALSE:
            return;
        case LenNodeType::LEAF: {
            if (root.is_term()) {
                const Term& var = root.get_term();
                if (!quantified_vars.contains(var)) {
                    free_vars.insert(var);
                }
            }
            return;
        }
        case LenNodeType::NOT:
            collect_free_vars_rec(root.succ.at(0), free_vars, quantified_vars);
            return;
        case LenNodeType::LEQ:
        case LenNodeType::LT:
        case LenNodeType::EQ:
        case LenNodeType::NEQ:
            collect_free_vars_rec(root.succ.at(0), free_vars, quantified_vars);
            collect_free_vars_rec(root.succ.at(1), free_vars, quantified_vars);
            return;
        case LenNodeType::PLUS:
        case LenNodeType::MINUS:
        case LenNodeType::TIMES:
        case LenNodeType::AND:
        case LenNodeType::OR: {
            for (const auto& child : root.succ) {
                collect_free_vars_rec(child, free_vars, quantified_vars);
            }
            return;
        }
        case LenNodeType::FORALL:
        case LenNodeType::EXISTS: {
            auto children_iterator = root.succ.begin();
            const LenNode& quantified_var_node = *children_iterator;
            const Term quantified_var = quantified_var_node.get_term();
            children_iterator++;

            auto [target_bucket, did_emplace_happen] = quantified_vars.emplace(quantified_var);
            assert (did_emplace_happen);  // We want all quantified vars to be unique, at least for now

            for (; children_iterator != root.succ.end(); children_iterator++) {
                collect_free_vars_rec(*children_iterator, free_vars, quantified_vars);
            }

            quantified_vars.erase(quantified_var);

            return;
        }
        default:
            break;
            // UNREACHABLE();
    }
}
std::set<Term> collect_free_vars(const LenNode& len_node) {
    std::set<Term> free_vars;
    std::set<Term> quantified_vars;

    collect_free_vars_rec(len_node, free_vars, quantified_vars);

    return free_vars;
}

} // namespace mocha::theories::strings