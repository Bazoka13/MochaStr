#include "constraint_manager.h"
#include <variant>
#include <vector>
#include "mocha/utils/mstring.h"
#include "length_manager.h"
#include "mocha/preprocessing/rewriter/rewrite_stack.h"

using namespace mata::nfa;
using namespace mata::nft;
using namespace mata::applications::strings;
using namespace mata::applications::strings::replace;
using namespace mata::nfa::algorithms;
using namespace mata::nft::algorithms;

namespace mocha::theories::strings {

using TermBuilder = mocha::preprocessing::rewriter::TermBuilder;

EnumAlphabet* constraint_manager::built_from_constraints(){
    //mochata: EnumAlphabet* alphabet = std::make_shared<ExplicitAlphabet>();
    EnumAlphabet* alphabet = new EnumAlphabet();
    mata_wrapper* mw_ = mata_wrapper::ptr();
    for(const auto&memb:membership_todo_){
        // Term re = memb.args[1].term;
        mw_->build_alphabet(memb.root,alphabet);
    }
    for(const auto&eq:str_eq_todo_) mw_->build_alphabet(eq.root,alphabet);
    for(const auto&eq:str_diseq_todo_) mw_->build_alphabet(eq.root,alphabet);
    for(const auto&eq:not_contains_todo_) mw_->build_alphabet(eq.root,alphabet);
    for(const auto&eq:conversion_todo_) mw_->build_alphabet(eq.str,alphabet);
    if(conversion_todo_.size()>0){
        for(int i=48;i<=57;i++) alphabet->add_new_symbol(i);
    }
    bool full_alph = false;
    //mochata: if(alphabet->contains(utils::max_char())){
    if(alphabet->get_alphabet_symbols().contains(utils::max_char())){
        full_alph = (alphabet->get_number_of_symbols()==utils::max_char()+2);
    }else full_alph = (alphabet->get_number_of_symbols()==utils::max_char()+1);
    if(!full_alph){
        alphabet->add_new_symbol(utils::dummy_char());
    }
    return alphabet;
}

inline Term dfs(Term term,bool kept, std::unordered_map<Term, Term>& term_to_var) {
    
    if(kept)return term;
    if(term_to_var.find(term)!=term_to_var.end()) return term_to_var[term];
    
    TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(term.context()));
    auto children = term_children(term);
    if(children.empty()) {
        return term;
    }
    TermBuilder builder(term_manager);
    
    builder.set_kind(term_kind(term));
    builder.set_symbol(std::string(term_symbol(term)));
    builder.set_sort(term_manager->node(term).sort);
    for(auto it:children){
        auto t = dfs(it, false, term_to_var);
        builder.add_child(t.id());
    }
    Term new_term = builder.build();
    return new_term;


    // if(term_kind(term)==Kind::STR_CONCAT){
    //     auto children = term_children(term);
    //     std::vector<Term> new_children;
    //     for (auto child : children) {
    //         new_children.push_back(dfs(child, false, term_to_var));
    //     }
    //     Term new_term = term_manager->mk_str_concat(new_children);
    //     return new_term;
    // }
    
    // return term;
}

string_constraint constraint_manager::parse_string_constraint(int literal_id,mocha::Term term, bool negative) {
        string_constraint constraint;
        constraint.negative = negative;
        constraint.source_literal = literal_id;  
        
        constraint.type = constraint_type::unknown;
        switch (term_kind(term)){
            case Kind::LEQ:
            case Kind::LT:
            case Kind::GEQ:
            case Kind::GT:
                constraint.type = constraint_type::comparison;
                break;
            case Kind::STR_CONTAINS:
                constraint.type = constraint_type::contains;
                break;
            case Kind::EQ:
                constraint.type = negative ? constraint_type::disequality:constraint_type::equality;
                break;
            case Kind::STR_IN_RE:
                constraint.type = constraint_type::membership;
                break;
            default:
                break;
        }
        constraint.args.clear();
        // constraint.root = term;
        constraint.root = dfs(term, keep_ori.find(literal_id)!=keep_ori.end(), term_to_var);
        auto children = term_children(constraint.root);
        for (auto child : children) {
            string_term child_st;
            // child_st.term = dfs(child, keep_ori.find(literal_id)!=keep_ori.end(), term_to_var);
            // if(keep_ori.find(literal_id)!=keep_ori.end()){
                child_st.term = child;
            // }
            child_st.is_variable = term_kind(child) == Kind::Symbol; // Simplified assumption
            constraint.args.push_back(child_st);
        }
        return constraint;
    }


void constraint_manager::extract_transducer(Term term){
    if(ignore_trans.contains(term))return;
    
    // std::cout<<"Extracting transducer for term: "<<term_to_string(term)<<"\n";
    if(term_is_string_literal(term))return;
    if(term_is_variable(term)){
        for(const auto& item:term_to_var){
            if(item.second==term){
                extract_transducer(item.first);
            }
        }
    }
    Kind kind = term_kind(term);
    if(kind==Kind::STR_CONCAT){
        auto children = term_children(term);
        for (auto child : children) {
            extract_transducer(child);
        }
        return;
    }
    if(kind!=Kind::STR_REP_RE_ALL&&kind!=Kind::STR_REP_ALL&&kind!=Kind::STR_REP_RE)return;
    if(term_to_var.find(term)==term_to_var.end()) {
        throw std::runtime_error("Term"+term_to_string(term)+" not found in term_to_var map in extract_transducer");
    }
    // std::cout<<"Extracting transducer for term: "<<term_to_string(term)<<"\n";
    Term var_term = term_to_var[term];
    for (Meta trans_pred : metas.get_metas()) {
        if (trans_pred.is_transducer() && trans_pred.get_output().size() == 1 && trans_pred.get_output()[0] == var_term) {
            return;
        }
    }

    std::vector<std::pair< std::pair<std::variant<utils::mstring, Nfa>,utils::mstring>,bool>> todo_;
    Term current_term = term;
    // mochata_wrapper* mw_ = mochata_wrapper::ptr();
    mata_wrapper* mw_ = mata_wrapper::ptr();
    EnumAlphabet* alphabet = built_from_constraints();//todo optimize
    while(true){
        if(term_kind(current_term)==Kind::STR_REP_ALL){
            auto children = term_children(current_term);
            Term a1 = children[0];
            Term a2 = children[1];
            Term a3 = children[2];
            if(term_is_string_literal(a2)&&term_is_string_literal(a3)){
                utils::mstring pattern = term_string_value(a2), target = term_string_value(a3);
                current_term = a1;
                todo_.emplace_back(std::make_pair(pattern, target), true);
                continue;
            }
        }else if(term_kind(current_term)==Kind::STR_REP_RE_ALL){
            auto children = term_children(current_term);
            Term a1 = children[0];
            Term a2 = children[1];
            Term a3 = children[2];
            if(term_is_string_literal(a3)){
                utils::mstring target = term_string_value(a3);
                Nfa re_nfa; re_nfa.alphabet=alphabet;
                mw_->build_nfa(a2,re_nfa,alphabet,false,false);
                current_term = a1;
                todo_.emplace_back(std::make_pair(re_nfa, target), true);
                continue;
            }
        }else if(term_kind(current_term)==Kind::STR_REP_RE){
            auto children = term_children(current_term);
            Term a1 = children[0];
            Term a2 = children[1];
            Term a3 = children[2];
            if(term_is_string_literal(a3)){
                utils::mstring target = term_string_value(a3);
                Nfa re_nfa; re_nfa.alphabet=alphabet;
                mw_->build_nfa(a2,re_nfa,alphabet,false,false);
                current_term = a1;
                todo_.emplace_back(std::make_pair(re_nfa, target), false);
                continue;
            }else throw std::runtime_error("Currently only supports str.replace_re with concrete regex pattern, but got "+term_to_string(a2));
        }else break;
    }
    if(todo_.empty()) return;

    auto backward_iterator = todo_.rbegin();
    auto backward_iterator_end = todo_.rend();
    auto get_next_transducer = [&alphabet, &backward_iterator, &backward_iterator_end]() {
        auto backward_iterator_old = backward_iterator;
        prefix_automaton pa;
        while (backward_iterator != backward_iterator_end
            && std::holds_alternative<utils::mstring>(backward_iterator->first.first)
            && pa.add(std::get<utils::mstring>(backward_iterator->first.first), backward_iterator->first.second)) {
                ++backward_iterator;
        }
        if (backward_iterator != backward_iterator_old) {
            Nft nft;
            // auto st = nft.add_state();
            // nft.set_initial(st,true); nft.set_final(st,true);
            // nft.set_final(nft.add_state(),true);
            pa.build_nft(nft,alphabet);
            return reduce(nft.trim());
            // return nft.trim();
        } else {

            auto& find = backward_iterator->first.first;
            utils::mstring& replace = backward_iterator->first.second;
            // mochata_wrapper* mw_ = mochata_wrapper::ptr();
            mata_wrapper* mw_ = mata_wrapper::ptr();
            Nfa tmp_nfa;
            Nft result;
            replace::ReplaceMode mode = backward_iterator->second ? replace::ReplaceMode::All : replace::ReplaceMode::Single;
            if(std::holds_alternative<utils::mstring>(find)){
                mw_->build_word_nfa(std::get<utils::mstring>(find),tmp_nfa);
                result = replace_reluctant_literal(std::get<utils::mstring>(find).data(), replace.data(), alphabet,mode);
            }else{
                tmp_nfa = determinize(std::get<Nfa>(find));
                result = replace_reluctant_regex(tmp_nfa, replace.data(), alphabet,mode);
            }       
            // Nft result = replace_re_all_transducer(tmp_nfa, replace.data(), alphabet);
            ++backward_iterator;
            // return (result.remove_epsilon()).trim();
            return reduce((remove_epsilon(result)).trim()).trim();
        }
    };

    
    Nft transducer = get_next_transducer();
    
    while (backward_iterator != backward_iterator_end) {
        Nft next_transducer = get_next_transducer();
        transducer = compose(transducer, next_transducer, 1, 0,true, mata::nft::JumpMode::NoJump);
        //mochata: transducer = nft_compose(transducer, next_transducer);
        // transducer = transducer.remove_epsilon().trim();
        transducer = reduce(remove_epsilon(transducer).trim()).trim();
    }
    std::vector<mocha::Term> input;
    extract_meta(current_term,input,term_to_var);
    std::vector<mocha::Term> output = {var_term};
    // std::cout<<term_to_string(input[0])<<" "<<term_to_string(var_term)<<"\n";
    metas.add_meta(meta_type::transducer,{input,output},std::make_shared<Nft>(transducer),-1);
    return;
}
void constraint_manager::build_transducer_constraints(){
    metas.clear();
    for(auto& t: str_eq_todo_){
        std::vector<mocha::Term> left,right;
        // extract_meta(term_children(t.root)[0],left,term_to_var);
        // extract_meta(term_children(t.root)[1],right,term_to_var);
        extract_meta(t.args[0].term,left,term_to_var);
        extract_meta(t.args[1].term,right,term_to_var);
        metas.add_meta(meta_type::equality,std::vector<std::vector<mocha::Term>>{left,right},t.source_literal);
        Term lhs = t.args[0].term, rhs = t.args[1].term;
        if(term_kind(lhs)==Kind::STR_REP_ALL||term_kind(lhs)==Kind::STR_REP_RE_ALL||term_kind(lhs)==Kind::STR_REP_RE){
            if(term_to_var.find(lhs)!=term_to_var.end()&&term_to_var[lhs]==rhs){
                continue;
            }
        }
        std::swap(lhs,rhs);
        if(term_kind(lhs)==Kind::STR_REP_ALL||term_kind(lhs)==Kind::STR_REP_RE_ALL||term_kind(lhs)==Kind::STR_REP_RE){
            if(term_to_var.find(lhs)!=term_to_var.end()&&term_to_var[lhs]==rhs){
                continue;
            }
        }
        extract_transducer(t.args[0].term);
        extract_transducer(t.args[1].term);
    }
    for(auto& t: str_diseq_todo_){
        extract_transducer(t.args[0].term);
        extract_transducer(t.args[1].term);
        std::vector<mocha::Term> left,right;
        // extract_meta(term_children(t.root)[0],left,term_to_var);
        // extract_meta(term_children(t.root)[1],right,term_to_var);
        extract_meta(t.args[0].term,left,term_to_var);
        extract_meta(t.args[1].term,right,term_to_var);
        metas.add_meta(meta_type::disequality,std::vector<std::vector<mocha::Term>>{left,right},t.source_literal);
    }
    for(auto& t: not_contains_todo_){
        extract_transducer(t.args[0].term);
        extract_transducer(t.args[1].term);
        std::vector<mocha::Term> left,right;
        // extract_meta(term_children(t.root)[0],left,term_to_var);
        // extract_meta(term_children(t.root)[1],right,term_to_var);
        extract_meta(t.args[0].term,left,term_to_var);
        extract_meta(t.args[1].term,right,term_to_var);
        metas.add_meta(meta_type::notcontains,std::vector<std::vector<mocha::Term>>{left,right},t.source_literal);
    }
    for(auto& t: conversion_todo_){
        extract_transducer(t.str);
    }
}

void constraint_manager::build_nfa_assignment(std::unordered_map<Term, std::shared_ptr<Nfa>>& term_to_nfa,EnumAlphabet* alphabet){
    for(const auto& memb:membership_todo_){
        Term str = memb.args[0].term;
        if(!term_is_variable(str)){
            throw std::runtime_error("Membership term is not variable "+term_to_string(str));
        }
        Term re = memb.args[1].term;
        bool make_complement = memb.negative;
        // std::shared_ptr<Nfa> nfa = new Nfa(alphabet);
        // std::shared_ptr<Nfa> nfa = std::make_shared<Nfa>(Nfa{});
        Nfa nfa; 
        nfa.alphabet = alphabet;
        // mochata_wrapper* mw_ = mochata_wrapper::ptr();
        mata_wrapper* mw_ = mata_wrapper::ptr();
        // for(auto i:alphabet->get_alphabet_symbols()){
        //     std::cout<<(int)i<<" ";
        // }
        // std::cout<<term_to_string(str)<<"\n";
        mw_->build_nfa(re,nfa,alphabet,false,false);
        
        if(make_complement){
            nfa = complement(nfa,*alphabet,{{"algorithm", "classical"}});
        }
        nfa = nfa.trim();
       
        // exit(0);
        //todo: check if nfa is changed
        if(term_to_nfa.find(str)==term_to_nfa.end()){
            term_to_nfa[str] = std::make_shared<Nfa>(nfa);
            term_to_nfa[str]->alphabet = alphabet;
        }else {
            // term_to_nfa[str] = std::make_shared<Nfa>(nfa_intersection(*term_to_nfa[str],*nfa)).get();
            term_to_nfa[str] = std::make_shared<Nfa>(intersection(*term_to_nfa[str],nfa).trim());
            term_to_nfa[str]->alphabet = alphabet;
        }
        extract_transducer(str);
    }
     

    for(const auto& eq: str_eq_todo_){
        Term str = term_is_variable(eq.args[0].term) ? eq.args[0].term : eq.args[1].term;
        Term re = term_is_variable(eq.args[0].term) ? eq.args[1].term : eq.args[0].term;
        TermManager* term_manager = static_cast<TermManager*>(const_cast<void*>(str.context()));
        if(term_is_variable(str)&&term_is_string_literal(re)){
            Nfa nfa; nfa.alphabet = alphabet;
            // mochata_wrapper* mw_ = mochata_wrapper::ptr();
            mata_wrapper* mw_ = mata_wrapper::ptr();
            mw_->build_nfa(term_manager->mk_str_to_re(re),nfa,alphabet,false,false);
            nfa = nfa.trim();
            if(term_to_nfa.find(str)==term_to_nfa.end()){
                term_to_nfa[str] = std::make_shared<Nfa>(nfa);
                term_to_nfa[str]->alphabet = alphabet;
            }else {
                term_to_nfa[str] = std::make_shared<Nfa>(intersection(*term_to_nfa[str],nfa).trim());
                term_to_nfa[str]->alphabet = alphabet;
            }
        }
    }
    // mochata: auto nfa_sigma_star_ptr = std::make_shared<Nfa>(nfa_sigma_star(alphabet));
    std::shared_ptr<Nfa> nfa_sigma_star_ptr = std::make_shared<Nfa>(nfa_sigma_star(alphabet));

    for(const auto&c: metas.get_metas()){
        for(const auto& t: c.get_all_args()){
            for(const auto& term: t){
                if(term_is_variable(term)&&term_to_nfa.find(term)==term_to_nfa.end()){
                    term_to_nfa[term] = nfa_sigma_star_ptr;
                    term_to_nfa[term]->alphabet = alphabet;
                }else if(term_is_string_literal(term)){
                    std::shared_ptr<Nfa> nfa =  std::make_shared<Nfa>(Nfa{});
                    // mochata_wrapper* mw_ = mochata_wrapper::ptr();
                    mata_wrapper* mw_ = mata_wrapper::ptr();
                    mw_->build_word_nfa(term_string_value(term),*nfa);
                    term_to_nfa[term] = nfa;
                    term_to_nfa[term]->alphabet = alphabet;
                }
            }

        }
    }
    
}

void constraint_manager::convert_conversions(std::unordered_map<Term, std::shared_ptr<Nfa>>& term_to_nfa,EnumAlphabet* alphabet){
    conversion_constraints.clear();
    // mochata_wrapper* mw_ = mochata_wrapper::ptr();
    mata_wrapper* mw_ = mata_wrapper::ptr();
    std::shared_ptr<Nfa> nfa_sigma_star_ptr = std::make_shared<Nfa>(nfa_sigma_star(alphabet));
    for (auto conv : conversion_todo_) {
        if(term_to_nfa.find(conv.str) == term_to_nfa.end()) {
            term_to_nfa[conv.str] = nfa_sigma_star_ptr;
            term_to_nfa[conv.str]->alphabet = alphabet;
        }
        conversion_constraints.push_back(conv);
    }
}

void constraint_manager::merge_transducers(){
    Formula simplified_metas;

    for(Meta meta: metas.get_metas()){
        if(meta.is_transducer()){
            auto nft1 = *meta.get_transducer_ptr();
            bool found = false;
            for(int i=0;i<simplified_metas.size();i++){
                if(simplified_metas[i].is_transducer()){
                    Meta tmp = simplified_metas[i];
                    if(tmp.get_input()==meta.get_input()&&tmp.get_output()==meta.get_output()){
                        found = true;
                        auto new_nft = std::make_shared<Nft>(intersection(*simplified_metas[i].get_transducer_ptr(),*meta.get_transducer_ptr()).trim());
                        simplified_metas[i] = Meta(tmp.get_type(), {tmp.get_input(), tmp.get_output()}, new_nft,-1);
                        break;
                    }
                }
            }
            if(!found) simplified_metas.add_meta(meta);
        }else{
            simplified_metas.add_meta(meta);
        }
    }
    
    this->metas = simplified_metas;
}

void constraint_manager::cut_eq_by_len(){
    if(str_eq_todo_.empty() || length_manager_==nullptr){
        return;
    }

    std::vector<string_constraint> rewritten;
    rewritten.reserve(str_eq_todo_.size() * 2);

    for(const auto& eq: str_eq_todo_){
        if(eq.args.size()!=2){
            rewritten.push_back(eq);
            continue;
        }

        auto new_eqs = cut_eq_by_len_small(eq.args[0].term, eq.args[1].term);
        if(new_eqs.size()==1 && new_eqs[0].args.size()==2 && new_eqs[0].args[0].term==eq.args[0].term && new_eqs[0].args[1].term==eq.args[1].term){
            rewritten.push_back(eq);
            continue;
        }
        for(auto& new_eq : new_eqs){
            new_eq.source_literal = eq.source_literal;
            rewritten.push_back(std::move(new_eq));
        }
    }

    auto& vec = str_eq_todo_.vector();
    vec.clear();
    vec.reserve(rewritten.size());
    for(auto& c : rewritten){
        vec.push_back(std::move(c));
    }
}

std::vector<string_constraint> constraint_manager::cut_eq_by_len_small(Term lhs, Term rhs){
    std::vector<string_constraint> result;
    if(length_manager_==nullptr){
        TermManager* tm = static_cast<TermManager*>(const_cast<void*>(lhs.context()));
        string_constraint eq;
        eq.type = constraint_type::equality;
        eq.root = tm->mk_eq(lhs, rhs);
        eq.args = {lhs, rhs};
        eq.negative = false;
        eq.source_literal = -1;
        result.push_back(std::move(eq));
        return result;
    }

    auto flatten_concat_terms = [](Term root, std::vector<Term>& out){
        out.clear();
        std::vector<Term> stack;
        stack.push_back(root);
        while(!stack.empty()){
            Term now = stack.back();
            stack.pop_back();
            if(term_kind(now)==Kind::STR_CONCAT){
                auto children = term_children(now);
                for(auto it = children.rbegin(); it != children.rend(); ++it){
                    stack.push_back(*it);
                }
                continue;
            }
            if(term_is_string_literal(now) && term_string_value(now).empty()){
                continue;
            }
            out.push_back(now);
        }
    };

    auto build_concat = [](const std::vector<Term>& terms, std::size_t start, TermManager* tm){
        if(start >= terms.size()){
            return tm->make_literal("", core::types::kStringSortId, false, utils::mstring{});
        }
        if(start + 1 == terms.size()){
            return terms[start];
        }
        std::vector<Term> tail;
        tail.reserve(terms.size() - start);
        for(std::size_t i = start; i < terms.size(); ++i){
            tail.push_back(terms[i]);
        }
        return tm->mk_str_concat(tail);
    };

    std::vector<Term> lhs_terms;
    std::vector<Term> rhs_terms;
    flatten_concat_terms(lhs, lhs_terms);
    flatten_concat_terms(rhs, rhs_terms);

    std::size_t li = 0;
    std::size_t ri = 0;
    while(li < lhs_terms.size() && ri < rhs_terms.size() && length_manager_->are_length_equivalent(lhs_terms[li], rhs_terms[ri])){
        Term a = lhs_terms[li];
        Term b = rhs_terms[ri];
        if(a != b){
            string_constraint atom_eq;
            atom_eq.type = constraint_type::equality;
            atom_eq.root = static_cast<TermManager*>(const_cast<void*>(a.context()))->mk_eq(a, b);
            atom_eq.args = {a, b};
            atom_eq.negative = false;
            atom_eq.source_literal = -1;
            result.push_back(std::move(atom_eq));
        }
        ++li;
        ++ri;
    }

    if(li==0 && ri==0){
        TermManager* tm = static_cast<TermManager*>(const_cast<void*>(lhs.context()));
        string_constraint eq;
        eq.type = constraint_type::equality;
        eq.root = tm->mk_eq(lhs, rhs);
        eq.args = {lhs, rhs};
        eq.negative = false;
        eq.source_literal = -1;
        result.push_back(std::move(eq));
        return result;
    }

    TermManager* tm = static_cast<TermManager*>(const_cast<void*>(lhs.context()));
    Term lhs_tail = build_concat(lhs_terms, li, tm);
    Term rhs_tail = build_concat(rhs_terms, ri, tm);
    if(lhs_tail != rhs_tail){
        string_constraint tail_eq;
        tail_eq.type = constraint_type::equality;
        tail_eq.root = tm->mk_eq(lhs_tail, rhs_tail);
        tail_eq.args = {lhs_tail, rhs_tail};
        tail_eq.negative = false;
        tail_eq.source_literal = -1;
        result.push_back(std::move(tail_eq));
    }
    return result;
}

void constraint_manager::propagate_var_eq(std::unordered_map<Term, std::shared_ptr<Nfa>>& term_to_nfa,std::unordered_set<mocha::Term>& len_vars){
    //todo: add literal
    bool is_changed = false;
    std::vector<int> rep_eq;
    std::deque<int> worklist;
    std::unordered_set<int> ignore;
    for(int i=0;i<metas.size();i++){
        auto meta = metas[i];
        if(meta.is_eq()){
            if(meta.get_left_side().size()==1&&meta.get_right_side().size()==1){
                if(term_is_variable(meta.get_left_side()[0])&&term_is_variable(meta.get_right_side()[0])){
                    if(meta.get_left_side()[0]!=meta.get_right_side()[0]){
                        rep_eq.push_back(i);
                        worklist.push_back(i);
                    }
                }
            }
        }
    }

    while(!worklist.empty()) {
        int idx = worklist.front();
        worklist.pop_front();
        Meta eq = metas[idx];
        if(!term_is_variable(eq.get_left_side()[0])) {
            continue;
        }
        assert(eq.get_left_side().size() == 1 && eq.get_right_side().size() == 1);
        Term x = eq.get_left_side()[0]; 
        Term y = eq.get_right_side()[0];
        bool fl = false;
        for(const auto& conv:this->conversion_todo_){
            if(conv.str==y){
                fl = true;
                break;
            }
        }
        if(fl)continue;
        if(x.id()>y.id()) std::swap(x,y);
        if(term_to_nfa.find(x)==term_to_nfa.end()){
            if(term_to_nfa.find(y)==term_to_nfa.end()) throw std::runtime_error("Both sides of equality have no NFA assigned");
            term_to_nfa[x] = term_to_nfa[y];
        }else{
            if(term_to_nfa.find(y)!=term_to_nfa.end()){
                term_to_nfa[x] = std::make_shared<Nfa>(intersection(*term_to_nfa[x],*term_to_nfa[y]).trim());
                term_to_nfa[x]->alphabet = term_to_nfa[y]->alphabet;
            }
        }
        if(len_vars.find(y)!=len_vars.end()){
            len_vars.insert(x);
        }
        metas.replace_term({y},{x});
        //todo if(this->conversion_vars.find(y) != this->conversion_vars.end()) {
        //     this->conversion_vars.insert(x);
        // }
        replace_var_map(y, {x});
        // for(auto conv:convers)
        // for(const auto& pr : this->formula.get_predicates()) {
        //     map_set_insert(this->dependency, pr.first, index);
        // }
        }
    }

    void constraint_manager::replace_var_map(const Term& old_var, const std::vector<Term>& new_vars){
        for(auto& [var,rep]:substitution_map){
            std::vector<Term> tmp;
            for (const auto& term : rep) {
                if (old_var == term) {
                    tmp.insert(tmp.end(),new_vars.begin(), new_vars.end());
                } else {
                    tmp.push_back(term);
                }
            }
            rep = tmp;
        }
        substitution_map[old_var]=new_vars;
    }

} // namespace mocha::theories::strings
