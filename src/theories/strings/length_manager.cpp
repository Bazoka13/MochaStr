#include "length_manager.h"

#include <algorithm>
#include <limits>

using namespace mata::nfa;

namespace mocha::theories::strings {
    int length_manager::check_len_sat(LengthContext ctx)  {
        // todo: add context, original length constraints, and inferred length constraints to cvc5 and check satisfiability
        auto solver=ctx.solver;
        // solver.setLogic("QF_LIA");
        // solver->setOption("produce-models", "true");
        // solver->setOption("produce-unsat-cores","true");
        std::set<cvc5::Term> all_terms;
        for (auto assertion : ctx.assertions) {
            solver->assertFormula(assertion);
        }
        auto result = solver->checkSat();
        if (result.isUnsat()) {
            // auto tmp = solver->getUnsatCore();
            // for(auto i:tmp){
            //     std::cout<<"Unsat core term: "<<i<<std::endl;
            // }
            return 20; // unsat
        }
        // std::cout<<ctx.built.size()<<"\n";
        // for(auto [k,v]: ctx.built){
        //     std::cout<<"Built term for "<<k<<": "<<solver->getValue(v)<<std::endl;
        // }

        return 10; // sat
    }
    

    LenNode term_to_len_node(const Term& term) {
        if(term_is_string_literal(term)){
            return LenNode(term_string_value(term).size());
        }else if (term_is_int_literal(term)) {
            return LenNode(term_int_value(term));
        // }else if (term_is_variable(term) && term_is_int(term)) {
        }else if (term_is_variable(term)) { // a bit confusing now, since we also call term_to_len_node on other containers now
            return LenNode(term);
        } else if (term_kind(term)==Kind::STR_LENGTH){
            auto child = term_children(term);
            assert(child.size() == 1);
            if(term_is_variable(child[0])){
                return LenNode(child[0]);
            }else if(term_kind(child[0])==Kind::STR_CONCAT){
                LenNode res(LenNodeType::PLUS, {});
                for(auto c: term_children(child[0])){
                    res.succ.push_back(term_to_len_node(Term(c)));
                }
                return res;
            }else{
                throw std::runtime_error("Unsupported term in term_to_len_node: " + term_to_string(term));
            }    
        }else{
            Kind k =term_kind(term);
            bool is_reversed = false;
            LenNode res(LenNodeType::AND, {});
            switch (k){
            case Kind::MUL:
                res.type = LenNodeType::TIMES;
                break;
            case Kind::ADD:
            case Kind::STR_CONCAT:
                res.type = LenNodeType::PLUS;
                break;
            case Kind::SUB:
                res.type = LenNodeType::MINUS;
                break;
            case Kind::EQ:
                res.type = LenNodeType::EQ;
                break;
            case Kind::NOT:
                res.type = LenNodeType::NOT;
                break;
            case Kind::LEQ:
                res.type = LenNodeType::LEQ;
                break;
            case Kind::LT:
                res.type = LenNodeType::LT;
                break;
            case Kind::GEQ:
                res.type = LenNodeType::LEQ;
                is_reversed = true;
                break;
            case Kind::GT:
                res.type = LenNodeType::LT;
                is_reversed = true;
                break;
            default:
                throw std::runtime_error("Unsupported term kind in term_to_len_node: " + term_to_string(term));
                break;
            }
            auto children = term_children(term);
            if(is_reversed) std::reverse(children.begin(), children.end());
            for(auto c: children){
                res.succ.push_back(term_to_len_node(c));
            }
            return res;
        }
    }

    void get_vars(Term term, std::set<Term>& result){
        if(term_is_variable(term)){
            result.insert(term);
        }else{
            for(auto c: term_children(term)){
                get_vars(c, result);
            }
        }
        return;
    }

    int length_manager::length_propagate(core::theories::theory_conflict& out_conflict){
        core::theories::theory_conflict tmpc = out_conflict;
        out_conflict.conflict_clause.clear();
        std::vector<std::set<Term>> var_groups;
        for(auto i:added_assertions){
            std::set<Term> vars;
            get_vars(i, vars);
            var_groups.push_back(vars);
        }
        std::unordered_set<int> vis;
        for(int i=0;i<added_assertions.size();i++){
            if(vis.find(i)!=vis.end()) continue;
            std::vector<Term> to_process{added_assertions[i]};
            vis.insert(i);
            for(int j=i+1;j<added_assertions.size();j++){
                if(vis.find(j)!=vis.end()) continue;
                std::vector<Term> tmp;
                std::set_intersection(var_groups[i].begin(), var_groups[i].end(), var_groups[j].begin(), var_groups[j].end(), std::back_inserter(tmp));
                if(!tmp.empty()){
                    to_process.push_back(added_assertions[j]);
                    vis.insert(j);
                }
            }
            LenNode res(LenNodeType::AND, {LenNodeType::TRUE});
            std::vector<Term> tmp_process;
            for(auto var: to_process){
                auto node = term_to_len_node(var);
                res.succ.push_back(node);
                tmp_process.push_back(var);

                auto lengths = build_length_context(res);
                int is_lengths_sat = check_len_sat(lengths);
                if(is_lengths_sat==20){
                    if(!out_conflict.conflict_clause.empty()){
                        out_conflict.conflict_clause.push_back(0);
                        out_conflict.conflict_clause.push_back(1);
                        out_conflict.conflict_clause.push_back(-1);
                    }
                    assert(!tmp_process.empty());
                    for(auto assertion: tmp_process){
                        int lit = literal_mapper[assertion];;
                        out_conflict.conflict_clause.push_back(lit);
                    }
                    return 20;
                }
            }    
            
        }
        
        added_assertions.clear();
        if(!out_conflict.conflict_clause.empty()){
            return 20;
        }
        out_conflict = tmpc;
        return 10;
    }

    LenNode length_manager::get_lengths(){
        LenNode res(LenNodeType::AND, {LenNodeType::TRUE});
        for(auto var: length_constraints){
            auto node = term_to_len_node(var);
            res.succ.push_back(node);
        }
        if(!is_implied){
            for(auto info:not_eqs){
                auto node = term_to_len_node(info.less);
                auto node2 = term_to_len_node(info.more);
                res.succ.push_back(LenNode(LenNodeType::NOT, {LenNode(LenNodeType::EQ, {node, node2})}));
            }
            for(auto [var, bound]: length_bound){
                auto node = term_to_len_node(var);
                int lo = bound.first;
                int hi = bound.second;
                if(hi!=INT_MAX){
                    res.succ.push_back(LenNode(LenNodeType::LEQ, {node, LenNode(hi)}));
                    res.succ.push_back(LenNode(LenNodeType::LEQ, {LenNode(lo), node})); 
                }else{
                    res.succ.push_back(LenNode(LenNodeType::LEQ, {LenNode(0), node})); 
                }
            }
            for(auto info: length_info){
                auto node = term_to_len_node(info.less);
                auto node2 = term_to_len_node(info.more);
                if(info.is_eq){
                    res.succ.push_back(LenNode(LenNodeType::EQ, {node, node2}));
                }else {
                    res.succ.push_back(LenNode(LenNodeType::LEQ, {node, node2}));
                }

            }
        }
        std::stack<LenNode> stk;
        stk.push(res);
        LenNode tmp(LenNodeType::AND, {LenNodeType::TRUE});
        while(!stk.empty()){
            auto node = stk.top();
            stk.pop();
            if(node.is_term()){
                if(term_is_string(node.get_term())){
                    if(term_is_variable(node.get_term())){
                        //should be non-negative
                        tmp.succ.push_back(LenNode(LenNodeType::LEQ, {LenNode(0), node}));
                    } 
                }
            }
            for(auto i:node.succ){
                stk.push(i);
            }
        }
        res.succ.push_back(tmp);
        return res;
    }

    LenNodePrecision get_resulting_precision_for_conjunction(const LenNodePrecision& p0, const LenNodePrecision& p1) {
        if ((p0 == LenNodePrecision::UNDERAPPROX && p1 == LenNodePrecision::OVERAPPROX) || (p0 == LenNodePrecision::OVERAPPROX && p1 == LenNodePrecision::UNDERAPPROX)) {
            throw std::runtime_error("Attempting to compute precision of a conjunction of an underapproximation an an overapproximation - impossible.");
        }
        if (p0 == LenNodePrecision::PRECISE) {
            return p1;
        }
        if (p0 == LenNodePrecision::OVERAPPROX) {
            return LenNodePrecision::OVERAPPROX;
        }
        return LenNodePrecision::UNDERAPPROX; 
    }

    LenNode get_lengths(const mata::nfa::Nfa& aut, const Term& var) {
        // each (c1, c2) from following set represents the lengths of automaton for var
        // where we take c1 + k*c2 for each k >= 0
        std::set<std::pair<int, int>> aut_constr = mata::applications::strings::get_word_lengths(aut);
        // std::cout<<term_to_string(var)<<": possible lengths from automaton: ";

        // std::cout<<aut.print_to_dot()<<"\n";
        // std::cout<<aut_constr.size()<<"\n";
        LenNode res(LenNodeType::FALSE, {});
        for(const auto& cns : aut_constr) { // for each (c1, c2) representing lengths of var
            LenNode c1(cns.first);
            LenNode c2(cns.second);
            TermManager* tm = static_cast<TermManager*>(const_cast<void*>(var.context()));
            LenNode k(tm->mk_var(core::types::kIntSortId, "k"));

            if(cns.second != 0) {
                // c1 + k*c2
                LenNode right(LenNodeType::PLUS, {c1, LenNode(LenNodeType::TIMES, {k, c2})});
                // add (var = c1 + k*c2 && 0 <= k) to result
                res = LenNode(LenNodeType::OR, 
                                {res,
                                LenNode(LenNodeType::AND,
                                            {LenNode(LenNodeType::EQ, {var, right}),
                                            LenNode(LenNodeType::LEQ, {LenNode(0), k})
                                            })
                                });
            } else {
                // add (var = c1) to result
                res = LenNode(LenNodeType::OR, {res, LenNode(LenNodeType::EQ, {var, c1})});
            }
        }

        // to be safe, var must be >= 0
        if(aut_constr.empty())  res = LenNode(LenNodeType::LEQ, {0, var});
        else res = LenNode(LenNodeType::AND, {res, LenNode(LenNodeType::LEQ, {0, var})});
        return res;
    }


    cvc5::Term convert_len_node_leaf(LenNode node,LengthContext& ctx) {
        auto tm = ctx.tm;
        auto solver = ctx.solver;
        if(node.is_constant()){
            // todo:real
            int val = node.get_constant();
            return tm->mkInteger(val);
        }

        Term term = node.get_term();

        std::string var_name = term_to_string(term);
        auto it = ctx.quantified_vars.find(var_name);
        bool is_quantified = (it != ctx.quantified_vars.end());

        if (is_quantified) {
            if(ctx.built.find(var_name) != ctx.built.end()) {
                return ctx.built[var_name];
            }
            int quantifier_node_height = it->second;
            int de_brujin_index = ctx.current_quantif_depth - (quantifier_node_height + 1);
            // auto int_term = tm->mkVar(tm->getIntegerSort(),"brujin_"+std::to_string(de_brujin_index));
            auto int_term = tm->mkVar(tm->getIntegerSort(),var_name);
            ctx.built[var_name] = int_term;
            return int_term;
        }

        if(term_is_string_literal(term)){
            int sz = term_string_value(term).size();
            return tm->mkInteger(sz);
        }
        if(term_is_int(term)){
            auto name = term_to_string(term);
            // cvc5::Term int_term = tm->mkConstHelper(tm->getIntegerSort(),name,false);
            auto int_term = solver->declareFun(name, {}, tm->getIntegerSort(),false);
            return int_term;
        }else if(term_is_string(term)){
            auto name = term_to_string(term);
            //todo: here may cause bug
            // cvc5::Term len_term = tm->mkTerm(cvc5::Kind::STRING_LENGTH, {cvc5::Term(term, tm.get())});
            auto str_term = solver->declareFun(name, {}, tm->getIntegerSort(),false);
            
            return str_term;
        }else{
            throw std::runtime_error("Unsupported term type in length manager leaf node");
        }
    }


    cvc5::Term construct_z3_expr_for_len_node_quantifier(LenNode node,cvc5::Kind kind,LengthContext& ctx) {
        // add existentially  quantified variable to the map (if not present)
        assert(node.succ[0].is_term());
        std::string quantif_var_name = term_to_string(node.succ[0].get_term());

        auto tm = ctx.tm;
        auto solver = ctx.solver;

        int this_quantifier_depth = ctx.current_quantif_depth;
        ctx.current_quantif_depth += 1;

        auto [dest_bucket_it, did_emplace_happen] = ctx.quantified_vars.emplace(quantif_var_name, this_quantifier_depth);
        
        cvc5::Term bodyref = dfs_convert_len_node(node.succ[1], ctx);
        cvc5::Term quantif_var =dfs_convert_len_node(node.succ[0], ctx);

        ctx.current_quantif_depth -= 1;

        auto this_quantif_bucket_it = ctx.quantified_vars.find(quantif_var_name);
        ctx.quantified_vars.erase(this_quantif_bucket_it);
        
        cvc5::Term var_list = tm->mkTerm(cvc5::Kind::VARIABLE_LIST,{quantif_var});
        auto res= tm->mkTerm(kind, {var_list, bodyref});
        
        return res;
    }


    cvc5::Term dfs_convert_len_node(LenNode len_node,LengthContext& ctx) {
        auto tm = ctx.tm;
        auto solver = ctx.solver;
        switch(len_node.type) {
            case LenNodeType::LEAF: {
                return convert_len_node_leaf(len_node,ctx);
            }

            case LenNodeType::PLUS: {
                if (len_node.succ.size() == 0)
                    return tm->mkInteger(0);
                cvc5::Term plus = dfs_convert_len_node(len_node.succ[0], ctx);
                
                for(size_t i = 1; i < len_node.succ.size(); i++) {
                    plus = tm->mkTerm(cvc5::Kind::ADD, {plus, dfs_convert_len_node(len_node.succ[i], ctx)});
                }
                return plus;
            }

            case LenNodeType::MINUS: {
                if (len_node.succ.size() == 0)
                    return tm->mkInteger(0);
                if (len_node.succ.size() == 1) {  // Unary minus (- x)
                    cvc5::Term child_expr = dfs_convert_len_node(len_node.succ[0], ctx);
                    child_expr = tm->mkTerm(cvc5::Kind::NEG, {child_expr});
                    return child_expr;
                }
                cvc5::Term minus = dfs_convert_len_node(len_node.succ[0], ctx);
                assert(len_node.succ.size()==2);
                for(size_t i = 1; i < len_node.succ.size(); i++) {
                    // minus = m_util_a.mk_sub(minus, convert_len_node_to_z3_formula(ctx, len_node.succ[i]));
                    minus = tm->mkTerm(cvc5::Kind::SUB, {minus, dfs_convert_len_node(len_node.succ[i], ctx)});
                }
                return minus;
            }

            case LenNodeType::TIMES: {
                if (len_node.succ.size() == 0)
                    return tm->mkInteger(1);
                cvc5::Term times = dfs_convert_len_node(len_node.succ[0], ctx);
                for(size_t i = 1; i < len_node.succ.size(); i++) {
                    times = tm->mkTerm(cvc5::Kind::MULT, {times, dfs_convert_len_node(len_node.succ[i], ctx)});
                }
                return times;
            }

            case LenNodeType::EQ: {
                assert(len_node.succ.size() == 2);
                cvc5::Term left = dfs_convert_len_node(len_node.succ[0], ctx);
                cvc5::Term right = dfs_convert_len_node(len_node.succ[1], ctx);

                cvc5::Term eq(tm->mkTerm(cvc5::Kind::EQUAL, {left, right}));
                return eq;
            }

            case LenNodeType::NEQ: {
                assert(len_node.succ.size() == 2);
                cvc5::Term left = dfs_convert_len_node(len_node.succ[0], ctx);
                cvc5::Term right = dfs_convert_len_node(len_node.succ[1], ctx);
                cvc5::Term neq(tm->mkTerm(cvc5::Kind::NOT, {tm->mkTerm(cvc5::Kind::EQUAL, {left, right})}));
                return neq;
            }

            case LenNodeType::LEQ: {
                assert(len_node.succ.size() == 2);
                cvc5::Term left = dfs_convert_len_node(len_node.succ[0], ctx);
                cvc5::Term right = dfs_convert_len_node(len_node.succ[1], ctx);
                cvc5::Term leq(tm->mkTerm(cvc5::Kind::LEQ, {left, right}));
                return leq;
            }

            case LenNodeType::LT: {
                assert(len_node.succ.size() == 2);
                cvc5::Term left = dfs_convert_len_node(len_node.succ[0], ctx);
                cvc5::Term right = dfs_convert_len_node(len_node.succ[1], ctx);
                // LIA solver fails if we use "L < R" for some reason (it cannot be internalized in smt::theory_lra::imp::internalize_atom, as it expects only <= or >=); we use "!(R <= L)" instead
                cvc5::Term lt(tm->mkTerm(cvc5::Kind::NOT, {tm->mkTerm(cvc5::Kind::LEQ, {right, left})}));
                return lt;
            }

            case LenNodeType::NOT: {
                assert(len_node.succ.size() == 1);
                cvc5::Term no(tm->mkTerm(cvc5::Kind::NOT, {dfs_convert_len_node(len_node.succ[0], ctx)}));
                return no;
            }

            case LenNodeType::AND: {
                if(len_node.succ.size() == 0)
                    return tm->mkTrue();
                cvc5::Term andref = dfs_convert_len_node(len_node.succ[0], ctx);
                for(size_t i = 1; i < len_node.succ.size(); i++) {
                    andref = tm->mkTerm(cvc5::Kind::AND, {andref, dfs_convert_len_node(len_node.succ[i], ctx)});
                }
                return andref;
            }

            case LenNodeType::OR: {
                if(len_node.succ.size() == 0)
                    return tm->mkFalse();
                cvc5::Term orref = dfs_convert_len_node(len_node.succ[0], ctx);
                for(size_t i = 1; i < len_node.succ.size(); i++) {
                    orref = tm->mkTerm(cvc5::Kind::OR, {orref, dfs_convert_len_node(len_node.succ[i], ctx)});
                }
                return orref;
            }

            case LenNodeType::FORALL: {
                // throw std::runtime_error("FORALL quantifier not implemented yet in length manager");
                cvc5::Term forall = construct_z3_expr_for_len_node_quantifier(len_node, cvc5::Kind::FORALL,ctx);
                return forall;
            }

            case LenNodeType::EXISTS: {
                // throw std::runtime_error("EXISTS quantifier not implemented yet in length manager");
                cvc5::Term exists = construct_z3_expr_for_len_node_quantifier(len_node, cvc5::Kind::EXISTS,ctx);
                return exists;
            }

            case LenNodeType::TRUE: {
                return tm->mkTrue();
            }

            case LenNodeType::FALSE: {
                return tm->mkFalse();
            }

            default:
                throw std::runtime_error("Unexpected length formula type");
                // return {{}, manager};
            }
    }

    LengthContext build_length_context(LenNode len_node){
        auto tm = std::make_shared<cvc5::TermManager>();
        auto solver = std::make_shared<cvc5::Solver>(*tm);
        LengthContext ctx{tm, solver, {}};
        auto trans = dfs_convert_len_node(len_node, ctx);
        ctx.assertions.push_back(trans);
        return ctx;
    }




} // namespace mocha::theories::strings