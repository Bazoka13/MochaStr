#include "preprocessor.h"
#include "mocha/theories/strings/string_utils.h"
#include <set>

using namespace mata::nfa;
using namespace mata::nft;
using namespace mata::applications::strings;

namespace mocha::theories::strings
{
    bool FormulaPreprocessor::replace_not_contains()
    {
        std::set<size_t> rem_ids;
        auto is_singleton = [](Nfa aut)->bool {
            aut.trim();
            return aut.num_of_states() == aut.delta.num_of_transitions() + 1 && aut.initial.size() == 1 && aut.final.size() == 1;
        };
        auto metas = this->m_formula.get_metas();
        for(const auto& [id, meta] : metas)
        {
            if(!meta.is_notcontains()) continue;
            auto haystack = meta.get_haystack();
            auto needle = meta.get_needle();
            if(haystack.size() == 1 && needle.size() == 1 && !this->m_autAssignment.at(haystack[0])->delta.get_used_symbols().contains(utils::max_char()+1)) {
                if(is_singleton(*this->m_autAssignment.at(haystack[0])) && is_singleton(*this->m_autAssignment.at(needle[0])))
                {
                    if(are_equivalent(*this->m_autAssignment.at(haystack[0]), *this->m_autAssignment.at(needle[0])))
                    {
                        return false;
                    }
                }
                if(is_singleton(*this->m_autAssignment.at(haystack[0])) && term_is_variable(needle[0]))
                {
                    Nfa nfa_copy = *this->m_autAssignment.at(haystack[0]);
                    for(unsigned i = 0; i < nfa_copy.num_of_states(); i++) {
                        nfa_copy.initial.insert(i);
                        nfa_copy.final.insert(i);
                    }

                    Nfa complement_ = complement(nfa_copy,*nfa_copy.alphabet);

                    this->m_autAssignment[needle[0]] = std::make_shared<Nfa>(intersection(complement_, *this->m_autAssignment.at(needle[0])).trim());
                    rem_ids.insert(id);
                    continue;
                }
            }

            if(needle.size() == 1 && is_lang_eps(*this->m_autAssignment.at(needle[0]))) {
                return false;
            }
        }  
        for(auto i:rem_ids)
        {
            this->m_formula.remove_meta(i);
        }
        return true;
    }

    std::map<Term, std::set<std::vector<Term>>> FormulaPreprocessor::construct_replace_map() const{
        std::map<Term, std::set<std::vector<Term>>> replace_map {};
        for(const auto& [id, meta] : this->m_formula.get_metas())
        {
            if(!meta.is_eq()) continue;
            if(meta.get_left_side().size() != 1) continue;
            const Term &var = meta.get_left_side()[0];
            replace_map[var].insert(meta.get_right_side());
        }
        return replace_map;
    }
    bool FormulaPreprocessor::can_unify(const std::vector<Term>& left, const std::vector<Term>& right, std::function<bool(const std::vector<Term>&, const std::vector<Term>&)> check) const {
        std::map<Term, std::set<std::vector<Term>>> replace_map = construct_replace_map();

        
        int max_unifs = 4;
        std::vector<Term> tmp1 = left;
        std::vector<Term> tmp2 = right;
        for(int i = 0; i < max_unifs; i++) {
            tmp2 = right;
            for(int j = 0; j < max_unifs; j++) {
                if(check(tmp1, tmp2))
                {
                    return true;
                }
                tmp2 = flatten_concat(tmp2, replace_map);
            }
            tmp1 = flatten_concat(tmp1, replace_map);
        }
        return false;
    }

    void FormulaPreprocessor::skip_len_sat()
    {
        std::set<size_t> rem_ids;
        auto is_sigma_star = [&](const std::set<Term>& bts) {
            for(const Term& bt : bts)
            {
                auto nfa = *this->m_autAssignment.at(bt);
                Nfa sigma_star = nfa_sigma_star(m_alpha);
                if(!mata::nfa::are_equivalent(sigma_star, nfa))
                {
                    return false;
                }
            }
            return true;
        };
        for(const auto& [id, meta] : this->m_formula.get_metas())
        {
            if(!meta.is_eq())
                continue;

            if(this->m_formula.single_occurr(meta.get_left_set())&& set_disjoint(this->m_conversionVars, meta.get_left_vars()))
            {
                auto left_set = meta.get_left_set();
                if(left_set.size() > 0 && is_sigma_star(left_set))
                {
                    rem_ids.insert(id);
                    this->add_to_len_formula(meta.get_formula_eq());
                    continue; 
                }
            }

            if(this->m_formula.single_occurr(meta.get_right_set())&& set_disjoint(this->m_conversionVars, meta.get_right_vars()))
            {
                auto right_set = meta.get_right_set();
                if(right_set.size() > 0 && is_sigma_star(right_set))
                {
                    rem_ids.insert(id);
                    this->add_to_len_formula(meta.get_formula_eq());
                }               
            }
        }
        for(const size_t & i : rem_ids)
        {
            this->m_formula.remove_meta(i);
        }
    }

    void FormulaPreprocessor::underapprox_var_language(const Term& var, EnumAlphabet* alphabet)
    {
        Nfa aut_compl = complement(*this->m_autAssignment.at(var),*alphabet);
        LenNode lengths = mocha::theories::strings::get_lengths(aut_compl, var);
        this->add_to_len_formula(LenNode(LenNodeType::NOT, {lengths}));
        this->m_autAssignment[var] = std::make_shared<Nfa>(nfa_sigma_star(alphabet));
        this->m_lenVars.insert(var);
    }

    bool FormulaPreprocessor::contains_unsat_eqs_or_diseqs()
    {
        auto check = [](const Concat& c1, const Concat& c2) -> bool {
            return c1 == c2;
        };
        for(const auto& pr : this->m_formula.get_metas())
        {
            if (pr.second.is_diseq() && can_unify(pr.second.get_left_side(), pr.second.get_right_side(), check))
            {
                return true;
            }
            if (pr.second.is_eq())
            {
                for(const auto& pr2 : this->m_formula.get_metas())
                {
                    if(pr2.second.is_diseq())
                    {
                        if(can_unify(pr.second.get_left_side(), pr2.second.get_left_side(), check) && can_unify(pr.second.get_right_side(), pr2.second.get_right_side(), check))
                        {
                            return true;
                        }
                         if(can_unify(pr.second.get_left_side(), pr2.second.get_right_side(), check) && can_unify(pr.second.get_right_side(), pr2.second.get_left_side(), check))
                         {
                            return true;
                        }
                    }
                }
            }

            

            

            

            

            

        }
        return false;
    }

    void FormulaPreprocessor::underapprox_languages()
    {
        auto is_co_finite = [](Nfa aut, EnumAlphabet* alphabet)->bool {
            Nfa cmp = minimize(complement(aut, *alphabet));
            return cmp.trim().is_acyclic();
        };
        for(const auto& [id, meta] : this->m_formula.get_metas())
        {
            for(const Term& var : meta.get_vars())
            {
                if(is_co_finite(*this->m_autAssignment.at(var),m_alpha))
                {
                    underapprox_var_language(var,m_alpha);
                }
            }
        }
    } 

    void FormulaPreprocessor::reduce_disequalities()
    {
        std::set<size_t> rem_ids;

        assert(m_alpha != nullptr);
        auto metas = this->m_formula.get_metas();
        for(auto [id, meta] : metas)
        {
            if(!meta.is_diseq())
                continue;

            Nfa aut_left = get_automaton_concat(meta.get_left_side(),this->m_autAssignment,m_alpha);
            Nfa aut_right = get_automaton_concat(meta.get_right_side(),this->m_autAssignment,m_alpha);

            if(intersection(aut_left, aut_right).trim().is_lang_empty()) { 
                rem_ids.insert(id);
                continue;
            }

            if(meta.get_left_side().size() == 1 && term_is_variable(meta.get_left_side()[0])) {
                Term var = meta.get_left_side()[0];
                Nfa other = aut_right;
                if(intersection(*this->m_autAssignment.at(var), other).trim().is_lang_empty())
                {
                    rem_ids.insert(id);
                    continue;
                }
                if(meta.get_right_side().size() < 1 || (meta.get_right_side().size() == 1 && term_is_string_literal(meta.get_right_side()[0]))) {
                    this->m_autAssignment[var] = std::make_shared<Nfa>(intersection(*this->m_autAssignment.at(var), complement(other,*m_alpha).trim()).trim());
                    rem_ids.insert(id);
                    continue;
                }
            }
            if(meta.get_right_side().size() == 1 && term_is_variable(meta.get_right_side()[0])) {
                Term var = meta.get_right_side()[0];
                Nfa other = aut_left;
                if(intersection(*this->m_autAssignment.at(var), other).trim().is_lang_empty())
                {
                    rem_ids.insert(id);
                    continue;
                }
                if(meta.get_left_side().size() < 1 || (meta.get_left_side().size() == 1 && term_is_string_literal(meta.get_left_side()[0]))) {
                    this->m_autAssignment[var] = std::make_shared<Nfa>(intersection(*this->m_autAssignment.at(var), complement(other,*m_alpha).trim()).trim());
                    rem_ids.insert(id);
                    continue;
                }
            }
        }
        for(auto i:rem_ids)
        {
            this->m_formula.remove_meta(i);
        }
    }

    void FormulaPreprocessor::update_reg_constr(const Term& var, const std::vector<Term>& upd) {

        Nfa concat = get_automaton_concat(upd,this->m_autAssignment, m_alpha);
        auto iter = this->m_autAssignment.find(var);
        if(iter != this->m_autAssignment.end()) {
            Nfa inters = intersection(*(iter->second), concat);
            inters.trim();
            this->m_autAssignment[var] = std::make_shared<Nfa>(inters);
        } else
        {
            this->m_autAssignment[var] = std::make_shared<Nfa>(concat);
        }
    }

    void FormulaPreprocessor::simplify_not_contains_to_equations()
    {
        bool something_changed = true;
        while (something_changed)
        {
            something_changed = false;
            for(const auto& [id, pred] : this->m_formula.get_metas())
            {
                if(!pred.is_notcontains()) continue;
                Concat needle = pred.get_needle();
                if (needle.size() != 1) continue; 
                Term needle_var = needle[0]; 
                if (term_is_variable(needle_var) && !m_lenVars.contains(needle_var) && !m_conversionVars.contains(needle_var))
                {
                    bool occurs_only_in_not_contains_as_needle = true;
                    std::set<size_t> rem_ids; 
                    std::vector<Term> haystacks; 
                    for (const auto& occur : this->m_formula.get_var_occurr(needle_var))
                    {
                        const Meta& pred = this->m_formula.operator[](occur.meta_index);

                        if (!pred.is_notcontains() || pred.get_needle().size() != 1 || occur.position != 1) {
                            occurs_only_in_not_contains_as_needle = false;
                            break;
                        }

                        for (const Term& haystack_var : pred.get_haystack())
                        {
                            haystacks.emplace_back(haystack_var);
                        }
                        rem_ids.insert(occur.meta_index);
                    }
                     std::shared_ptr<Nfa> sigma_star_automaton = std::make_shared<Nfa>(nfa_sigma_star(m_alpha));
                    if (occurs_only_in_not_contains_as_needle && are_equivalent(*this->m_autAssignment.at(needle_var), *sigma_star_automaton))
                    {
                        for(const size_t & i : rem_ids)
                        {
                            this->m_formula.remove_meta(i);
                        }

                        haystacks.emplace_back(m_termMgr->make_literal("a", core::types::kStringSortId,false,utils::mstring::decode("a")));

                        

                        mata::EnumAlphabet alph = *m_alpha;
                        alph.add_new_symbol(mata::Symbol('a'));
                        mata::nfa::Nfa sigma_star_with_a = mata::nfa::builder::create_sigma_star_nfa(&alph);
                        sigma_star_with_a.alphabet = nullptr; 
                        m_autAssignment[needle_var] = std::make_shared<mata::nfa::Nfa>(sigma_star_with_a);
                        something_changed = true;
                        break;
                    }
                }
            }
        }
    }

    void FormulaPreprocessor::propagate_variables()
    {
        bool is_changed = false;
        std::vector<int> rep_eq;
        std::deque<int> worklist;
        std::unordered_set<int> ignore;
        auto metas = this->m_formula.get_metas();
        for(const auto& [id, meta] : metas)
        {
            if(meta.is_eq())
            {
                if(meta.get_left_side().size()==1&&meta.get_right_side().size()==1){
                    if(term_is_variable(meta.get_left_side()[0])&&term_is_variable(meta.get_right_side()[0]))
                    {
                        if(meta.get_left_side()[0]!=meta.get_right_side()[0]){
                            rep_eq.push_back(id);
                            worklist.push_back(id);
                        }
                    }
                }
            }
        }

        while(!worklist.empty())
        {
            int idx = worklist.front();
            worklist.pop_front();
            Meta eq = this->m_formula[idx];
            if(!term_is_variable(eq.get_left_side()[0]))
            {
                continue;
            }
            assert(eq.get_left_side().size() == 1 && eq.get_right_side().size() == 1);
            Term x = eq.get_left_side()[0]; 
            Term y = eq.get_right_side()[0];
            if(x.id()>y.id()) std::swap(x,y);
            if(m_autAssignment.find(x)==m_autAssignment.end()){
                if(m_autAssignment.find(y)==m_autAssignment.end()) throw std::runtime_error("Both sides of equality have no NFA assigned");
                m_autAssignment[x] = m_autAssignment[y];
            }else
            {
                if(m_autAssignment.find(y)!=m_autAssignment.end()){
                    m_autAssignment[x] = std::make_shared<Nfa>(intersection(*m_autAssignment[x],*m_autAssignment[y]).trim());
                    m_autAssignment[x]->alphabet = m_autAssignment[y]->alphabet;
                }
            }
            if(m_lenVars.find(y)!=m_lenVars.end()){
                m_lenVars.insert(x);
            }
            this->m_formula.replace({y}, {x});
            if(this->m_conversionVars.find(y) != this->m_conversionVars.end()) {
                this->m_conversionVars.insert(x);
            }
            for(auto& [var,rep]:m_substitutionMap)
            {
                std::vector<Term> tmp;
                for (const auto& term : rep)
                {
                    if (y == term) {
                        tmp.push_back(x);
                    } else
                    {
                        tmp.push_back(term);
                    }
                }
                rep = tmp;
            }
            m_substitutionMap[y]= {x};

            

        }
    }
    void FormulaPreprocessor::merge_transducers()
    {
        std::set<int> rem_ids;
        for(const auto& [id, pred] : this->m_formula.get_metas())
        {
            if(!pred.is_transducer())
            {
                continue;
            }
            if(pred.get_output().size() != 1) {
                continue;
            }

            Term output_var = pred.get_output()[0];
            if(!term_is_variable(output_var) || m_lenVars.contains(output_var)||m_conversionVars.contains(output_var)
                                ||m_substitutionMap.contains(output_var))
                                {
                continue;
            }
            bool is_mid = true;
            for(const auto& [id2, pred2] : this->m_formula.get_metas())
            {
                if(pred==pred2)continue;
                if(!pred2.is_transducer())
                {
                    auto vars = pred2.get_vars();
                    if(vars.contains(output_var))
                    {
                        is_mid = true;
                        is_mid = false;
                        break;
                    }
                    continue;
                }
                auto tmp = pred2.get_output();
                for(auto tmp_v:tmp)
                {
                    if(tmp_v==output_var){
                        is_mid = false;
                        break;
                    }
                }
                tmp = pred2.get_input();
                for(auto tmp_v:tmp)
                {
                    if(tmp_v==output_var&&tmp.size()!=1){
                        is_mid = false;
                        break;
                    }
                }
            }
            if(is_mid)
            {
                auto tmp_mp = this->m_formula.get_metas();
                for(const auto& [id2, pred2] :tmp_mp )
                {
                    if(pred2.is_transducer())
                    {
                        if(pred2.get_input().size() == 1 && pred2.get_input()[0] == output_var) {
                            rem_ids.insert(id);
                            auto new_transducer = std::make_shared<mata::nft::Nft>(mata::nft::compose(*pred.get_transducer_ptr(), *pred2.get_transducer_ptr(), 1, 0, true, mata::nft::JumpMode::NoJump).trim());
                            auto new_meta = Meta(meta_type::transducer, {pred.get_input(), pred2.get_output()}, new_transducer,-1);
                            this->m_formula.add_meta(new_meta);
                            rem_ids.insert(id2);
                        }
                    }
                }
            }
        }
        for(auto id:rem_ids)
        {
            this->m_formula.remove_meta(id);
        }
    }

    void FormulaPreprocessor::conversions_validity(const std::vector<conversion_constraint>& conversions) {
        mata::nfa::Nfa sigma_aut = sigma_automaton(m_alpha);
        mata::nfa::Nfa only_digits_aut = mata_wrapper::instance().digit_automaton();
        mata::nfa::Nfa only_digits_or_with_decimal_aut = mata_wrapper::instance().decimal_automaton();
        only_digits_or_with_decimal_aut.final.insert(0);

        for (const auto& conv : conversions)
        {
            Term subst_var = conv.str;
            if (m_substitutionMap.contains(conv.str))
            {
                const Concat& substituted_vars = m_substitutionMap.at(conv.str);
                if (substituted_vars.size() != 1) { continue; }
                else { subst_var = substituted_vars.at(0); }
            }

            if ((conv.type == conversion_type::to_code && mata::nfa::reduce(mata::nfa::intersection(sigma_aut,                       *m_autAssignment.at(subst_var))).is_lang_empty()) ||
                (conv.type == conversion_type::to_int  && mata::nfa::reduce(mata::nfa::intersection(only_digits_aut,                 *m_autAssignment.at(subst_var))).is_lang_empty()) ||
                (conv.type == conversion_type::to_real && mata::nfa::reduce(mata::nfa::intersection(only_digits_or_with_decimal_aut, *m_autAssignment.at(subst_var))).is_lang_empty()))
            {
                m_lenFormula.succ.emplace_back(LenNodeType::EQ, std::vector<LenNode>{conv.num, -1});
            }
        }
    }

    bool FormulaPreprocessor::has_unsat_transducers()
    {

        std::map<Meta, std::vector<std::shared_ptr<mata::nft::Nft>>> transducers_by_io{};
        std::set<size_t> rem_ids {};

        for(const auto& [id, pred] : this->m_formula.get_metas())
        {
            if(!pred.is_transducer())
            {
                continue;
            }
            transducers_by_io[Meta(meta_type::equality,{pred.get_input(), pred.get_output()},-1)].push_back(pred.get_transducer_ptr());
        }

        for(const auto& [pred, trans] : transducers_by_io)
        {
            if(trans.size() == 1) {
                continue;
            }

            
            if(pred.get_left_side().size() > 1 || pred.get_left_side().empty())
            {
                continue;
            }

            

            
            mata::nft::Nft nft_for_y_tapes(*(this->m_autAssignment.at(pred.get_left_side()[0])));
            for(size_t i = 0; i < trans.size()-1; i++) {
                nft_for_y_tapes = mata::nft::compose(nft_for_y_tapes, *trans[i], 0, 0, false, mata::nft::JumpMode::NoJump);
            }

            nft_for_y_tapes = mata::nft::compose(nft_for_y_tapes, *trans.back(), 0, 0, true, mata::nft::JumpMode::NoJump);

            if(contains_trans_identity(nft_for_y_tapes, 4) == 20) {
                return true;
            }
        }
        return false;
    }

    void FormulaPreprocessor::refine_languages()
    {
        std::set<Term> ineq_vars;
        auto metas = this->m_formula.get_metas();
        for(const auto& [id, meta] : metas)
        {
            if(!meta.is_diseq())
                continue;
            if(meta.get_all_args().size() != 2)
                continue;
            if(meta.get_left_side().size() == 1 && term_is_variable(meta.get_left_side()[0])) {
                ineq_vars.insert(meta.get_left_side()[0]);
            }
            if(meta.get_right_side().size() == 1 && term_is_variable(meta.get_right_side()[0])) {
                ineq_vars.insert(meta.get_right_side()[0]);
            }
        }

        std::vector<Meta> trans;

        for(const auto& [id, meta] : metas)
        {
            if(!meta.is_transducer())
                continue;
            trans.push_back(meta);
        }

        for(const auto& [id, meta] : metas)
        {
            if(!meta.is_eq())
                continue;
            if(meta.get_all_args().size() != 2)
                continue;
            if(meta.get_left_side().size() == 1) {
                Term var = meta.get_left_side()[0];
                if(term_is_variable(var))
                {
                    if(meta.get_right_side().size()>3)
                    {
                        continue;
                    }
                    for(const auto& i:trans)
                    {
                        if(i.get_output().size()==1 && i.get_output()[0]==var){
                            auto tr = invert_levels(*i.get_transducer_ptr());
                            Nfa nfa = m_autAssignment[meta.get_right_side()[0]]->trim();
                            for(int j=1;j<meta.get_right_side().size();j++){
                                nfa = intersection(nfa, m_autAssignment[meta.get_right_side()[j]]->trim());
                            }
                            auto new_nft = tr.apply(nfa).trim();
                            if(new_nft.is_lang_empty())
                            {
                                Nfa emp = create_empty_string_nfa(); emp.alphabet=m_alpha;
                                m_autAssignment[var] = std::make_shared<Nfa>(emp);
                            }
                        }
                    }
                }

                    

                

            }
            if(meta.get_right_side().size() == 1) {
                Term var = meta.get_right_side()[0];

                if(ineq_vars.find(var) != ineq_vars.end()) {
                    update_reg_constr(var, meta.get_left_side());
                } else if(meta.get_left_side().size() == 1) {
                    update_reg_constr(var, meta.get_left_side());
                }
            }
        }

        

        mata_wrapper* mw = mata_wrapper::ptr();
        for(const auto& pr : this->m_autAssignment)
        {
            if(term_is_string_literal(pr.first))
            {
                Nfa word_aut;
                mw->build_word_nfa(term_string_value(pr.first), word_aut);
                Nfa inters = intersection(*(pr.second), word_aut);
                inters.trim();
                this->m_autAssignment[pr.first] = std::make_shared<Nfa>(reduce(inters));
            }
        }
    }

    std::vector<Term> FormulaPreprocessor::flatten_concat(const std::vector<Term>& con, std::map<Term, std::set<std::vector<Term>>>& replace_map) const {
        std::vector<Term> ret {};
        for(const Term& bt : con)
        {
            if(replace_map[bt].size() == 1) {
                const std::vector<Term>& rpl = *replace_map[bt].begin();
                ret.insert(ret.end(), rpl.begin(), rpl.end());
            } else
            {
                ret.push_back(bt);
            }
        }

        return ret;
    }

    bool FormulaPreprocessor::can_unify_contain(const std::vector<Term>& left, const std::vector<Term>& right) const {
        auto check = [](const std::vector<Term>& c1, const std::vector<Term>& c2) -> bool {
            for(size_t i = 0; i < c1.size(); i++) {
                auto c1_end = c1.begin() + i + c2.size();
                if (i + c2.size() >= c1.size()) {
                    c1_end = c1.end();
                }
                if(std::equal(c1.begin() + i, c1_end, c2.begin(), c2.end()))
                {
                    return true;
                }
            }
            return false;
        };
        if (left == right) {
            return true;
        }
        return can_unify(left, right, check);
    }

    bool FormulaPreprocessor::can_unify_not_contains()
    {
        for(const auto& [id, pred] : this->m_formula.get_metas())
        {
            if(!pred.is_notcontains()) continue;
            if(can_unify_contain(pred.get_haystack(), pred.get_needle()))
            {
                return true;
            }
        }
        return false;
    }

    void FormulaPreprocessor::reduce_automata()
    {
        for (auto& [var, aut] : this->m_autAssignment)
        {
            if (m_lenVars.contains(var) || m_conversionVars.contains(var) || this->m_formula.var_occurs(var))
            {
                aut = std::make_shared<mata::nfa::Nfa>(mata::nfa::reduce(*aut));
            }
        }
    }

    bool FormulaPreprocessor::add_var_separator(const Concat& side, std::map<Term, std::set<Term>>& container) {
        if(side.size() < 2)
        {
            return false;
        }
        if(!term_is_literal(side[1]))
        {
            return false;
        }
        if(mata::nfa::intersection(*this->m_autAssignment.at(side[0]), *this->m_autAssignment.at(side[1])).is_lang_empty())
        {
            if(container[side[1]].contains(side[0]))
            {
                return false;
            }
            container[side[1]].insert(side[0]);
            return true;
        }
        return false;
    }
    bool FormulaPreprocessor::propagate_var_separators(const Term& dest, const Term& src, std::map<Term, std::map<Term, std::set<Term>>>& separators) {
        bool changed = false;
        for(const auto& var_sep: separators[src])
        {
            std::set<Term>& st = separators[dest][var_sep.first];
            size_t before = st.size();
            st.insert(var_sep.second.begin(), var_sep.second.end());
            changed = changed || st.size() != before;
        }
        return changed;
    }

    void FormulaPreprocessor::infer_alignment()
    {
        using VarSeparator = std::map<Term, std::set<Term>>;
        std::map<Term, VarSeparator> separators {};

        bool changed = true;
        while(changed)
        {
            changed = false;
            for(const auto& pr : this->m_formula.get_metas())
            {
                if(!pr.second.is_eq()) continue;
                if(pr.second.get_left_side().size() != 1) continue;
                const Concat& side = pr.second.get_right_side();
                const Term& left_var = pr.second.get_left_side()[0];
                if(pr.second.get_left_side().size() == 1) {
                    changed = changed || add_var_separator(side, separators[left_var]);
                }
                if(side.size() > 0 && side[0] != left_var) {
                    changed = changed || propagate_var_separators(left_var, side[0], separators);
                }
            }
        }
        for(const auto& pr : separators)
        {
            for(const auto& a : pr.second)
            {
                if(a.second.size() <=  1) continue;
                Term fst = *a.second.begin();
                for(const Term& dest : a.second)
                {
                    if(dest != fst) {
                        this->m_formula.add_meta(Meta(meta_type::equality,{{fst}, {dest}},-1));
                    }
                }
            }
        }
    }

    void FormulaPreprocessor::get_eps_terms(std::set<Term>& res) const {
        for(const auto& [id, meta] : this->m_formula.get_metas())
        {
            for(const auto& var : meta.get_set_all_args())
            {
                if(term_is_variable(var) && is_lang_eps(*(this->m_autAssignment.at(var))))
                {
                    res.insert(var);
                }
                if(term_is_string_literal(var) && term_string_value(var).empty())
                {
                    res.insert(var);
                }
                if(term_is_string_literal(var) && is_lang_eps(*(this->m_autAssignment.at(var))) )
                {
                    res.insert(var);
                }

            }
        }
    }

    void FormulaPlus::replace(const Concat& old_con, const Concat& new_con)
    {
        for(auto& [id, meta] : this->m_metaStorage)
        {
            meta.replace_term(old_con, new_con);
        }
    }

    void FormulaPlus::clean_metas()
    {
        std::vector<size_t> rem_ids;
        auto metas = this->get_metas();
        for(const auto& [id, meta] : metas)
        {
            if(!meta.is_eq())
                continue;
            if(meta.get_args(0).size() == 0 && meta.get_args(1).size() == 0)
                rem_ids.push_back(id);
        }
        for(size_t id : rem_ids)
        {
            remove_meta(id);
        }
    }

    void FormulaPreprocessor::remove_trivial()
    {
        std::vector<size_t> rem_ids;
        auto metas = this->m_formula.get_metas();
        for(const auto& [id, meta] : metas)
        {
            if(meta.is_eq() && meta.get_args(0) == meta.get_args(1)) {
                rem_ids.push_back(id);
            }
        }
        for(size_t id : rem_ids)
        {
            this->m_formula.remove_meta(id);
        }
    }

    void FormulaPreprocessor::propagate_eps()
    {
        std::set<Term> eps_set;
        get_eps_terms(eps_set);
        std::deque<size_t> worklist;
        std::set<size_t> eps_eq_id;

        for(const Term& t : eps_set)
        {
            for(const auto& [id, meta] : this->m_formula.get_metas())
            {
                if(meta.get_set_all_args().contains(t))
                {
                    worklist.push_back(id);
                }
            }
        }

        while(!worklist.empty())
        {
            size_t index = worklist.front();
            worklist.pop_front();
            if(eps_eq_id.find(index) != eps_eq_id.end())
                continue;

            std::set<Term> new_eps; 
            Meta eq = this->m_formula[index];
            if(!eq.is_eq())
                continue;

            std::set<Term> left = eq.get_left_set();
            std::set<Term> right = eq.get_right_set();
            if(is_subset(left, eps_set))
            {
                new_eps = set_difference(eq.get_right_vars(), eps_set);
                eps_eq_id.insert(index);
            } else if(is_subset(right, eps_set))
            {
                new_eps = set_difference(eq.get_left_vars(), eps_set);
                eps_eq_id.insert(index);
            }

            for(const Term& t : new_eps)
            {
                eps_set.insert(t);
                for(const auto& [id, meta] : this->m_formula.get_metas())
                {
                    if(meta.get_set_all_args().contains(t))
                    {
                        worklist.push_back(id);
                    }
                }
            }
        }

        for(const Term& t : eps_set)
        {
            if(term_is_variable(t))
            {
                update_reg_constr(t, std::vector<Term>()); 
            }
            this->m_formula.replace({t}, {});
            this->add_to_len_formula(LenNode(LenNodeType::EQ, {LenNode(t),LenNode(0)}));
        }
        this->m_formula.clean_metas();

        

        

    }

    bool FormulaPlus::is_side_regular(const Meta& p, Meta& out) const
    {
        std::vector<Term> side;
        if(!p.is_eq())
        {
            return false;
        }
        if(p.get_left_side().size() == 1 && single_occurr(p.get_right_vars())) {
            out = p;
            return true;
        } else if (p.get_right_side().size() == 1 && single_occurr(p.get_left_vars())) {
            out = p.get_switched_sides_meta();
            return true;
        }
        return false;
    }

    void FormulaPlus::get_side_regulars(std::vector<std::pair<size_t, Meta>>& out) const {
        for(const auto& item : this->get_metas())
        {
            Meta regular;
            if(is_side_regular(item.second, regular)) out.push_back({item.first, regular});
        }
    }

    void FormulaPreprocessor::remove_regular()
    {
        return;
        std::vector<std::pair<size_t, Meta>> regs;
        this->m_formula.get_side_regulars(regs);
        std::deque<std::pair<size_t, Meta>> worklist(regs.begin(), regs.end());
        std::set<size_t> removed;
        while(!worklist.empty())
        {
            std::pair<size_t, Meta> pr = worklist.front();
            worklist.pop_front();
            if (removed.contains(pr.first)) continue; 
            assert(pr.second.get_left_side().size() == 1);
            std::set<Term> tmp_set;
            tmp_set.insert(this->m_lenVars.begin(), this->m_lenVars.end());
            bool is_right_side_len = !set_disjoint(tmp_set, pr.second.get_right_vars());
            if(is_right_side_len && pr.second.get_right_vars().size() > 1)
            {
                continue;
            }
            bool is_right_side_conv = !set_disjoint(this->m_conversionVars, pr.second.get_right_vars());
            if(is_right_side_conv && pr.second.get_right_side().size() > 1)
            {
                continue;
            }

            Term left_var = pr.second.get_left_side()[0];
            update_reg_constr(left_var, pr.second.get_right_side());

            if(is_right_side_len)
            {
                this->m_lenVars.insert(left_var);
                this->add_to_len_formula(pr.second.get_formula_eq());
            }

            this->m_formula.remove_meta(pr.first);
            removed.insert(pr.first);

            if(is_right_side_conv)
            {
                this->m_conversionVars.insert(left_var);
                Term var = pr.second.get_right_side()[0];
                Concat replace = {left_var};
                 for (auto& [subst_var, subst_replace] : m_substitutionMap)
                 {
                    Concat new_replace;
                    for (const Term& bt : subst_replace)
                    {
                        if (bt == var) {
                            new_replace.insert(new_replace.end(), replace.begin(), replace.end());
                        } else
                        {
                            new_replace.push_back(bt);
                        }
                    }
                    subst_replace = std::move(new_replace);
                }
                m_substitutionMap[var] = replace;
            }
            std::set<VarNode> occurrs = this->m_formula.get_var_occurr(left_var);
            if(occurrs.size() == 1) {
                Meta reg_pred;
                if(this->m_formula.is_side_regular(this->m_formula.operator[](occurrs.begin()->meta_index), reg_pred))
                {
                    worklist.emplace_back(occurrs.begin()->meta_index, reg_pred);
                }
            }
        }
    }

    

    

    

    

    

    

    

    

    

}