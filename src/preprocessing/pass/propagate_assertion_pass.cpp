#include "mocha/preprocessing/pass/propagate_assertion_pass.h"

#include <cstddef>
#include <unordered_map>
#include <vector>
#include <iostream>

#include "core/term/term_impl.h"

using TermManager = mocha::core::term::TermManager;

namespace mocha::preprocessing::pass {


std::string_view PropagateAssertionPass::name() const {
    return "PropagateAssertion";
}

Term PropagateAssertionPass::dfs(const Term& term){
    if(replace_map.find(term)!=replace_map.end()){
        return replace_map[term];
    }
    // str.replace((str.++ left_x b), "a", "b") -> left_of_x+"b"
    if(term_kind(term)==Kind::STR_REP){
        if(term_kind(term_children(term)[0])==Kind::STR_CONCAT&&term_is_string_literal(term_children(term)[1])&&term_is_string_literal(term_children(term)[2])){
            auto concat_children = term_children(term_children(term)[0]);
            if(concat_children[1]==term_children(term)[1]){
                if(not_contains_map.find(concat_children[0])!=not_contains_map.end()&&not_contains_map[concat_children[0]].find(concat_children[1])!=not_contains_map[concat_children[0]].end()){
                    return tm->mk_str_concat({concat_children[0], term_children(term)[2]});
                }
            }
        }
    }
    // str.replace(x, "a", "b") -> lr_map[x][a].first+"b"+lr_map[x][a].second
    if(term_kind(term)==Kind::STR_REP){
        auto children = term_children(term);
        if(term_is_string_literal(children[1])){
            if(lr_map.find(children[0])!=lr_map.end()&&lr_map[children[0]].find(children[1])!=lr_map[children[0]].end()){
                return tm->mk_str_concat({lr_map[children[0]][children[1]].first, children[2], lr_map[children[0]][children[1]].second});
            }
        }
    }

    if(term_kind(term)==Kind::STR_INDEXOF){
        auto children = term_children(term);
        if(term_is_string_literal(children[1])){
            if(not_contains_map.find(children[0])!=not_contains_map.end()&&not_contains_map[children[0]].find(children[1])!=not_contains_map[children[0]].end()){
                return tm->mk_int(-1);
            }
        }
        if(term_kind(children[0])==Kind::STR_CONCAT&&term_is_string_literal(children[1])){
            auto concat_children = term_children(children[0]);
            if(concat_children[1]==children[1]&&term_is_int_literal(children[2])&&term_int_value(children[2])==0){
                if(not_contains_map.find(concat_children[0])!=not_contains_map.end()&&not_contains_map[concat_children[0]].find(concat_children[1])!=not_contains_map[concat_children[0]].end()){
                    return tm->mk_str_length(concat_children[0]);
                }
            }
        }
    }
    
    std::vector<Term> new_children;
    for(auto i:term_children(term)){
        new_children.push_back(dfs(i));
    }
    if(new_children.size()>=1){
        auto t = tm->mk_term_with_kind(term_kind(term), new_children);
        if(replace_map.find(t)!=replace_map.end()){
            return replace_map[t];
        }
        return t;
    }
    return term;
}


void PropagateAssertionPass::apply(Assertions& assertions) {
    if(assertions.empty())return;
    Assertions tmp_ass = assertions;
    tm = static_cast<TermManager*>(const_cast<void*>(assertions[0].context()));

    bool abort = false;
    bool changed = false;
    while(1){
        if(abort)break;
        abort = true;
        // 1. build contains map
        for(const auto &term:assertions.view()){
            // std::cout<<term_to_string(term)<<" !!!\n";
            if(term_kind(term)==Kind::STR_CONTAINS){
                auto children = term_children(term);
                bool fl = false;
                if(term_is_variable(children[0]))fl=true;
                if(term_kind(children[0])==Kind::STR_CONCAT){
                    fl = true;
                    for(auto i:term_children(children[0])){
                        if(!term_is_variable(i))fl =false;
                    }
                }
                if(term_kind(children[0])==Kind::STR_SUBSTR){
                    // str.contains(str.substr(x+"c"+..., 0, 1),"a") -> str.contains(x,"a")
                    if(term_is_string_literal(children[1])&&term_string_value(children[1]).size()==1){
                        auto substr_children = term_children(children[0]);
                        if(term_is_int_literal(substr_children[2])&&term_int_value(substr_children[2])==0&&term_is_int_literal(substr_children[3])&&term_int_value(substr_children[3])==1){
                            if(term_kind(substr_children[0])==Kind::STR_CONCAT){
                                auto concat_children = term_children(substr_children[0]);
                                if(term_is_variable(concat_children[0])&&term_is_string_literal(concat_children[1])&&term_string_value(concat_children[1]).size()==1&&concat_children[1]!=children[1]){
                                    Term tmp_contains = tm->mk_str_contains(concat_children[0], children[1]);
                                    
                                }
                            }
                        }
                    }
                }



                if(fl){
                if(term_is_string_literal(children[1])&&term_string_value(children[1]).size()==1){
                    if(contains_map.find(children[0]) == contains_map.end()||contains_map[children[0]].find(children[1]) == contains_map[children[0]].end()){
                        if(not_contains_map.find(children[0]) != not_contains_map.end()&&not_contains_map[children[0]].find(children[1]) != not_contains_map[children[0]].end()){
                            new_eq.insert(tm->kFalse());
                            continue;
                        }
                        contains_map[children[0]].insert(children[1]);
                        Term left_var = tm->mk_var(core::types::kStringSortId, "_left_var");
                        Term right_var = tm->mk_var(core::types::kStringSortId, "_right_var");
                        lr_map[children[0]][children[1]] = {left_var, right_var};
                        new_eq.insert(tm->mk_eq(children[0], tm->mk_str_concat({left_var, children[1], right_var})));
                        new_eq.insert(tm->mk_not(tm->mk_str_contains(left_var, children[1])));
                        not_contains_map[left_var].insert(children[1]);
                        abort = false;
                        // 1.2 add replace_map
                        // str.substr(x, 0, str.indexof(x,"a",0))-> left_of_x
                        Term idx = tm->mk_str_indexof(children[0], children[1], tm->mk_int(0));
                        replace_map[tm->mk_substr(children[0], tm->mk_int(0), idx)] = left_var;
                        // str.substr(x, str.indexof(x,"a",0)+1, len(x)+(str.indexof(x,"a",0)*-1)+(-1))-> right_of_x
                        Term tmp = tm->mk_substr(children[0], tm->mk_add(idx, tm->mk_int(1)), tm->mk_add({tm->mk_str_length(children[0]), tm->mk_mul(tm->mk_int(-1),idx), tm->mk_int(-1)},false));
                        replace_map[tmp] = right_var;
                        // std::cout<<term_to_string(tmp)<<" "<<tmp.id()<<"\n";

                        replace_map[idx] = tm->mk_str_length(left_var);
                        // str.indexof((left_var+"a"),"a",0)-> str.len(left_var)
                        auto tt=tm->mk_str_indexof(tm->mk_str_concat({left_var, children[1]}), children[1], tm->mk_int(0));
                        replace_map[tt] = tm->mk_str_length(left_var);
                        // str.substr(x, 0, str.indexof(x,"a",0)+1) -> left_of_x+"a"
                        replace_map[tm->mk_substr(children[0], tm->mk_int(0), tm->mk_add(idx, tm->mk_int(1)))] = tm->mk_str_concat({left_var, children[1]});
                        replace_map[tm->mk_substr(children[0], tm->mk_int(0), tm->mk_add({tm->mk_int(1),idx},false))] = tm->mk_str_concat({left_var, children[1]});
                        Term tmp2 = tm->mk_substr(children[0], tm->mk_add(tm->mk_int(1),tm->mk_str_length(left_var)), tm->mk_add({tm->mk_int(-1),tm->mk_str_length(children[0]), tm->mk_mul({tm->mk_int(-1),tm->mk_str_length(left_var)},false)},false));
                        // std::cout<<term_to_string(tmp2)<<" ?\n";
                        replace_map[tmp2] = right_var;
                    }
                }
            }
            }
            if(term_kind(term)==Kind::NOT&&term_kind(term_children(term)[0])==Kind::STR_CONTAINS){
                // std::cout<<term_to_string(term)<<" !!\n";
                auto children = term_children(term_children(term)[0]);
                if(contains_map.find(children[0]) != contains_map.end()&&contains_map[children[0]].find(children[1]) != contains_map[children[0]].end()){
                    new_eq.insert(tm->kFalse());
                    continue;
                }
                if(term_is_string_literal(children[1])&&term_string_value(children[1]).size()==1){
                    if(not_contains_map.find(children[0]) == not_contains_map.end()||not_contains_map[children[0]].find(children[1]) == not_contains_map[children[0]].end()){
                        not_contains_map[children[0]].insert(children[1]);
                    }
                }
            }
        }
        if(contains_map.empty()&&not_contains_map.empty()) return;
        // 2. propagate
        while(1){
            bool stop = true;
            std::vector<Term> to_add;
            for(const auto& term:assertions.view()){
                auto t = dfs(term);
                if(t!=term){
                    changed = true;
                    stop = false;
                    abort = false;
                }
                to_add.push_back(t);
            }
            if(stop)break;
            assertions = Assertions(to_add);
        }
    }
    if(changed){
        for(const auto& eq:new_eq){
            assertions.push(eq);
        }
    }
}

std::unique_ptr<TemplatePass> make_propagate_assertion_pass() {
    return std::make_unique<PropagateAssertionPass>();
}

} // namespace mocha::preprocessing::pass
