#include "mocha/preprocessing/pass/propagate_pass.h"

#include <memory>
#include <vector>
#include <stack>

#include "mocha/preprocessing/rewriter/th_rewriter.h"
#include "mocha/preprocessing/rewriter/rewrite_stack.h"

using TermBuilder = mocha::preprocessing::rewriter::TermBuilder;
using TermManager = mocha::core::term::TermManager;
using TermNode = mocha::core::term::TermNode;

namespace mocha::preprocessing::pass {

std::string_view PropagatePass::name() const {
    return "propagate";
}

void PropagatePass::add_substitution(const Term& term, const Assertions& assertions) {
     auto term_manager_ = static_cast<core::term::TermManager*>(const_cast<void*>(term.context()));
    // equation with form: s=t and t is literal
    // replace rep with t
    auto check_var = [&](const Term& t,const Term& rep) -> bool {
        // if(term_to_string(t)[0]=='@'&&!term_is_string_literal(rep))
        if(term_to_string(t)[0]=='@'&&!term_is_literal(rep))
            return true;
        // if(term_to_string(rep)[0]=='@'&&!term_is_string_literal(t))
        if(term_to_string(rep)[0]=='@'&&!term_is_literal(t))
            return true;
        std::stack<Term> to_visit;
        to_visit.push(t);
        while(!to_visit.empty()){
            Term current = to_visit.top();
            to_visit.pop();
            auto children = term_children(current);
            for(const auto & child : children){
                if(term_is_variable(child)){
                    if(substitution_map_.find(child)!=substitution_map_.end()||child==rep)
                        return true;
                }
                to_visit.push(child);
            }
        }
        return false;
    };
    auto check_vl = [&](const Term& t) -> bool {
        // if(only_eq) return term_is_variable(t)||term_is_string_literal(t);
        if(only_eq) return term_is_variable(t)||term_is_literal(t);
        return term_kind(t)!=Kind::STR_CONCAT;
        // return term_is_variable(t)||term_is_string_literal(t)||term_kind(t)==Kind::STR_REP_ALL;
    };
    
    auto occure_in_pred = [&](const Term& t)->bool{
        bool no_occur_in_predicate = true;
        for(const auto& assertion: assertions.view()){
            std::stack<Term> to_visit;
            to_visit.push(assertion);
            while(!to_visit.empty()){
                Term current = to_visit.top();
                to_visit.pop();
                auto current_children = term_children(current);
                for(const auto & child : current_children){
                    if(child==t){
                        // if(term_kind(current)!=Kind::EQ&&term_kind(current)!=Kind::STR_CONCAT&&term_kind(current)!=Kind::STR_LENGTH){
                        if(term_kind(current)!=Kind::EQ&&term_kind(current)!=Kind::STR_CONCAT){
                            no_occur_in_predicate = false;
                            break;
                        }
                    }
                    to_visit.push(child);
                }
                if(!no_occur_in_predicate) break;
            }    
            if(!no_occur_in_predicate) break;
        } 
        return !no_occur_in_predicate;
    };
    
    auto contains_pred = [&](const Term& t)->bool{
        std::stack<Term> to_visit;
        to_visit.push(t);
        while(!to_visit.empty()){
            Term current = to_visit.top();
            to_visit.pop();
            auto current_children = term_children(current);
            for(const auto & child : current_children){
                if(term_kind(child)==Kind::STR_SUBSTR){
                    return true;
                }
                to_visit.push(child);
            }
        }
        return false;
    };

    if(term_kind(term)==Kind::EQ){
        auto children = term_children(term);
        if(children[0].id()>children[1].id()){
            std::swap(children[0], children[1]);
        }
        // if(term_is_variable(children[0])&&term_is_string_literal(children[1])){
        if(term_is_variable(children[0])&&term_is_literal(children[1])){
            if(term_to_string(children[0])[0]=='@'&&term_is_int(children[1]))return;
            substitution_map_.emplace(children[0], children[1]);
            return;
        }
        if(term_kind(children[0])==Kind::STR_LENGTH&&term_is_variable(term_children(children[0])[0])&&term_is_int_literal(children[1])){
            substitution_map_.emplace(children[0], children[1]);
            return;
        }
        // if(term_is_variable(children[1])&&term_is_string_literal(children[0])){
        if(term_is_variable(children[1])&&term_is_literal(children[0])){
            if(term_to_string(children[1])[0]=='@'&&term_is_int(children[0]))return;
            substitution_map_.emplace(children[1], children[0]);
            return;
        }
        if(term_kind(children[1])==Kind::STR_LENGTH&&term_is_variable(term_children(children[1])[0])&&term_is_int_literal(children[0])){
            substitution_map_.emplace(children[1], children[0]);
            return;
        }
        
        if(children[0]==children[1])return;
        if(!only_eq){
             if(term_is_variable(children[1])&&term_is_variable(children[0])){
                    substitution_map_.emplace(children[1], children[0]);
            } else if(term_is_variable(children[1])){
                if(!check_var(children[0], children[1])){
                    if(!check_vl(children[0]) && !contains_pred(children[0]))is_v_to_c = true;
                    substitution_map_.emplace(children[1], children[0]);
                }
            } else if(term_is_variable(children[0])){
                if(!check_var(children[1], children[0])){
                    if(!check_vl(children[1]) && !contains_pred(children[1]))is_v_to_c = true;
                    substitution_map_.emplace(children[0], children[1]);
                }
            }
        }else{
            // std::cout<<"propagate found eq: "<<term_to_string(children[0])<<" = "<<term_to_string(children[1])<<"\n";
            if(term_is_variable(children[1])&&term_is_variable(children[0])){
                if(!occure_in_pred(children[1]))
                if(term_to_string(children[0])[0]!='@'&&term_to_string(children[1])[0]!='@')
                    substitution_map_.emplace(children[1], children[0]);

                if(term_to_string(children[0])[0]=='@'&&term_to_string(children[1])[0]!='@'){
                    if(!occure_in_pred(children[1]))
                    // std::cout<<"propagate found var to var substitution: "<<term_to_string(children[0])<<" to "<<term_to_string(children[1])<<"\n";
                    substitution_map_.emplace(children[1], children[0]);
                }
                
                if(term_to_string(children[0])[0]!='@'&&term_to_string(children[1])[0]=='@'){
                    if(!occure_in_pred(children[0]))
                    // std::cout<<"propagate found var to var substitution: "<<term_to_string(children[1])<<" to "<<term_to_string(children[0])<<"\n";
                    substitution_map_.emplace(children[0], children[1]);
                }
            }
            if(term_is_variable(children[1])){
                // if(term_is_string_literal(children[0])){
                if(term_is_literal(children[0])){
                    if(!check_var(children[0], children[1])){
                        if(!check_vl(children[0]))is_v_to_c = true;
                        substitution_map_.emplace(children[1], children[0]);
                    }
                }else{
                    if(!occure_in_pred(children[1])){
                        if(!check_var(children[0], children[1])){
                            if(!check_vl(children[0]))is_v_to_c = true;
                            substitution_map_.emplace(children[1], children[0]);
                        }
                    }
                }
            } else if(term_is_variable(children[0])){
                // if(term_is_string_literal(children[1])){
                if(term_is_literal(children[1])){
                    if(!check_var(children[1], children[0]))
                        substitution_map_.emplace(children[0], children[1]);
                }else{
                    if(!occure_in_pred(children[0])){
                        if(!check_var(children[1], children[0])){
                             if(!check_vl(children[1])) is_v_to_c = true;
                            substitution_map_.emplace(children[0], children[1]);
                        }
                    }
                }
            }
        }
    }
    //todo: other forms
    else if(term_kind(term)==Kind::NOT){
        // if(only_var_to_var)return;
        if(term_is_variable(term_children(term)[0])||term_is_string(term_children(term)[0]))
            substitution_map_.emplace(term_children(term)[0], term_manager_->kFalse());
    }else{
        // std::cout<<"propagate pass found non eq term: "<<term_to_string(term)<<"\n";
        if(term_is_variable(term)||
        (term_is_bool(term)&&term_kind(term)!=Kind::OR&&term_kind(term)!=Kind::AND&&term_kind(term)!=Kind::ITE
        &&term_kind(term)!=Kind::LT&&term_kind(term)!=Kind::LEQ&&term_kind(term)!=Kind::GT&&term_kind(term)!=Kind::GEQ
        &&term_kind(term)!=Kind::STR_IN_RE&&term_kind(term)!=Kind::STR_CONTAINS)){
            if(term!=term_manager_->kFalse()&&term!=term_manager_->kTrue())
        // if(only_var_to_var)return;  
                substitution_map_.emplace(term, term_manager_->kTrue());
        }
    }
}

Term PropagatePass::propagate(const Term& term,bool& replaced) {
    if(is_v_to_c){
        if(only_eq){
            if(!term_is_variable(term)&&term_kind(term)!=Kind::STR_CONCAT&&term_kind(term)!=Kind::EQ&&(term_kind(term)!=Kind::NOT)){
                return term;
            }
        }else{
            // todo: weird iteration, need optimized
            if(term_is_string(term))
            if(term_kind(term)!=Kind::STR_LENGTH
                &&!term_is_variable(term)&&term_kind(term)!=Kind::STR_CONCAT&&term_kind(term)!=Kind::EQ&&(term_kind(term)!=Kind::NOT)){
                // std::cout<<"propagate only var to const, but found var to var substitution: "<<term_to_string(term)<<" "<<only_eq<<"\n";
                return term;
            }
        }
    }
    TermManager* term_manager_ = static_cast<TermManager*>(const_cast<void*>(term.context()));
    if(substitution_map_.find(term)!=substitution_map_.end()){
        replaced = true;
        return substitution_map_[term];
    }
    auto children = term_children(term);
    if(children.empty()){
        return term;
    }
    TermBuilder builder(term_manager_);
    TermNode node = term_manager_->node(term);
    builder.clear();
    builder.set_kind(term_kind(term));
    builder.set_symbol(node.symbol);
    builder.set_sort(node.sort);
    for(auto& child: children){
        bool child_replaced = false;
        Term new_child = propagate(child, child_replaced);
        if(child_replaced) {
            replaced = true;
        }
        builder.add_child(new_child.id());
    }
    auto tt =  builder.build();
    // if(replaced)
    // // std::cout<<"propagate "<<term_to_string(term)<<" to "<<term_to_string(tt)<<"\n";
    return tt;
}

void PropagatePass::apply(Assertions& assertions) {
    std::unordered_set<Term> added;
    std::unordered_set<Term> bakup;
    while(true){
        bool changed = false;
        substitution_map_.clear();
        std::vector<size_t> to_remove_indices;
        is_v_to_c = false;
        int index = 0;
        for (index = 0; index < assertions.size(); ++index) {
            if(added.find(assertions.at(index))!=added.end()){
                continue;
            }
            size_t old_size = substitution_map_.size();
            add_substitution(assertions.at(index),assertions);
            if(substitution_map_.size()>old_size){
                to_remove_indices.push_back(index);
                added.insert(assertions.at(index));
                
                // std::cout<<"propagate found substitution in "<<term_to_string(assertions.at(index))<<std::endl;
                //todo: it seems that processing multiple assertion at the same time can cause some problems, need to investigate more
                break;
            }
        }
        for(const auto& [k,v]: substitution_map_){
            auto term_manager_ = static_cast<core::term::TermManager*>(const_cast<void*>(k.context()));
            if(v==term_manager_->kTrue()){
                bakup.insert(k);
            }
            if(term_kind(k)==Kind::STR_LENGTH&&term_is_variable(term_children(k)[0])&&term_is_int_literal(v)){
                bakup.insert(term_manager_->mk_eq(k,v));
            }
        
        }
        
        for (size_t i = 0; i < assertions.size(); ++i) {
            if(std::find(to_remove_indices.begin(), to_remove_indices.end(), i)!=to_remove_indices.end()){
                continue;
            }
            bool replaced = false;
            Term it = propagate(assertions.at(i), replaced);
            if(!replaced) {
                continue;
            }
            
            changed = true;
            assertions.set_changed(true);
            assertions.replace(i, it);
        }
        
        for(auto it = to_remove_indices.rbegin(); it!=to_remove_indices.rend(); ++it){
            if(changed){
                assertions.remove(*it);
            }else{
                if(term_kind(assertions.at(*it))!=Kind::EQ){
                    assertions.remove(*it);
                }
            }
        }
        
        if (!changed && index == assertions.size()) {
            break;
        }
    }
    for(auto i:bakup){
        assertions.push(i);
    }
    
}

std::unique_ptr<TemplatePass> make_propagate_pass(bool var_to_var,bool only_eq) {
    auto pass = std::make_unique<PropagatePass>();
    pass->only_var_to_var = var_to_var;
    pass->only_eq = only_eq;
    return pass;
}

} // namespace mocha::preprocessing::pass
