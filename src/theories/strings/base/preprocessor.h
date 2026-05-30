#pragma once

#include <set>
#include <vector>
#include <unordered_set>
#include <unordered_map>

#include "core/term/term_impl.h"
#include "theories/strings/length_manager.h"
#include "mocha/api/term.h"
#include "mocha/theories/strings/mata_wrapper.h"
#include "mocha/theories/strings/string_constraint.h"
#include "mocha/theories/strings/string_utils.h"

using namespace mata::nfa;
using namespace mata::nft;
using namespace mata::applications::strings;

namespace mocha::theories::strings
{

using TermManager = mocha::core::term::TermManager;
using Concat = std::vector<Term>;

template< typename T >
bool is_subset(const std::set<T>& a, const std::set<T>& b)
{
    for (const T& elem : a)
    {
        if (b.find(elem) == b.end())
        {
            return false;
        }
    }
    return true;
}

template< typename T >
std::set<T> set_difference(const std::set<T>& a, const std::set<T>& b)
{
    std::set<T> result;
    for (const T& elem : a)
    {
        if (b.find(elem) == b.end())
        {
            result.insert(elem);
        }
    }
    return result;
}

struct VarNode
{
    Term term;
    size_t meta_index;
    int position;

    VarNode(Term term, const size_t eq_index, const int position)
        : term{ std::move(term) }
        , meta_index{ eq_index }
        , position{ position }
    {}

    VarNode(const VarNode& other) = default;
    VarNode(VarNode &&) = default;

    VarNode& operator=(const VarNode&) = default;

    bool operator==(const VarNode& other) const
    {
        return term == other.term
            && meta_index == other.meta_index
            && position == other.position;
    }

    bool operator<(const VarNode& other) const
    {
        if (position == other.position)
        {
            if (meta_index == other.meta_index)
            {
                if (term == other.term)
                    return false;
                return term < other.term;
            }
            return meta_index < other.meta_index;
        }
        return position < other.position;
    }
};

using VarMap = std::map<Term, std::set<VarNode>>;
using VarNodeSymDiff = std::pair<std::set<VarNode>, std::set<VarNode>>;

template< typename T, typename P >
void remove_if(T& st, P meta)
{
    for (auto it{st.begin()}; it != st.end(); )
    {
        if (meta(*it))
            it = st.erase(it);
        else
            it++;
    }
}

class FormulaPlus
{
public:
    explicit FormulaPlus(const Formula& formula)
    {
        auto metas = formula.get_metas();
        for (int i = 0; i < metas.size(); i++)
        {
            m_metaStorage[m_metaCounter] = metas[i];
            update_var_map(metas[i], m_metaCounter);
            m_metaCounter++;
        }
    }

    std::set<VarNode> get_var_occurr(const Term& var) const
    {
        if (m_variableOccurrences.find(var) == m_variableOccurrences.end())
        {
            return {};
        }
        return m_variableOccurrences.at(var);
    }

    void update_var_positions_side(
        const std::vector<Term>& side,
        std::set<VarNode>& res,
        size_t index,
        bool incl_lit,
        int mult) const
    {
        for (size_t i = 0; i < side.size(); i++)
        {
            if (incl_lit || term_is_variable(side[i]))
            {
                VarNode new_item = { side[i], index, mult * int(i + 1) };
                res.insert(new_item);
            }
        }
    }

    std::set<VarNode> get_var_positions(const Meta& pred, size_t index, bool incl_lit) const
    {
        std::set<VarNode> ret;
        int mult = -1;
        for (const std::vector<Term>& side : pred.get_all_args())
        {
            update_var_positions_side(side, ret, index, incl_lit, mult);
            mult *= -1;
        }
        return ret;
    }

    bool var_occurs(const Term& var) const
    {
        return (m_variableOccurrences.find(var) != m_variableOccurrences.end()
             && m_variableOccurrences.at(var).size() > 0);
    }

    void update_var_map(const Meta& meta, int idx)
    {
        for (const VarNode& vr : get_var_positions(meta, idx, true))
        {
            auto iter = m_variableOccurrences.find(vr.term);
            if (iter != m_variableOccurrences.end())
            {
                iter->second.insert(vr);
            }
            else
            {
                m_variableOccurrences[vr.term] = std::set<VarNode>({vr});
            }
        }
    }

    void get_side_regulars(std::vector<std::pair<size_t, Meta>>& out) const;
    bool is_side_regular(const Meta& p, Meta& out) const;

    std::vector<std::pair<int, Meta>> get_metas() const
    {
        std::vector<std::pair<int, Meta>> metas;
        for (const auto& [id, meta] : m_metaStorage)
        {
            metas.push_back({id, meta});
        }
        return metas;
    }

    Formula to_formula() const
    {
        std::vector<Meta> metas;
        for (const auto& [id, meta] : m_metaStorage)
        {
            metas.push_back(meta);
        }
        return Formula(metas);
    }

    void remove_meta(int idx)
    {
        if (m_metaStorage.find(idx) == m_metaStorage.end())
        {
            throw std::out_of_range("Index out of range in remove_meta");
        }

        auto meta = m_metaStorage[idx];
        const auto& filter = [&idx](const VarNode& n) { return n.meta_index == idx; };
        for (const auto& var : meta.get_vars())
        {
            std::set<VarNode>& occurr = m_variableOccurrences[var];
            remove_if(occurr, filter);
        }
        m_metaStorage.erase(idx);
    }

    Meta& operator[](int idx)
    {
        if (m_metaStorage.find(idx) == m_metaStorage.end())
        {
            throw std::out_of_range("Index out of range in operator[]");
        }
        return m_metaStorage[idx];
    }

    void add_meta(Meta meta)
    {
        m_metaStorage[m_metaCounter] = meta;
        update_var_map(meta, m_metaCounter);
        m_metaCounter++;
    }

    bool single_occurr(const std::set<Term>& items) const
    {
        for (const auto& t : items)
        {
            if (!term_is_variable(t))
                continue;
            if (m_variableOccurrences.at(t).size() > 1)
            {
                return false;
            }
        }
        return true;
    }

    void clean_metas();
    void replace(const Concat& old_con, const Concat& new_con);

private:
    std::unordered_map<int, Meta> m_metaStorage;
    int m_metaCounter = 0;
    std::map<Term, std::set<VarNode>> m_variableOccurrences;
};

class FormulaPreprocessor
{
public:
    FormulaPreprocessor(
        Formula form,
        std::unordered_map<Term, std::shared_ptr<Nfa>> ass,
        std::unordered_set<Term> len_variables,
        std::set<Term> conversion_vars,
        TermManager* term_manager,
        EnumAlphabet* alphabet)
        : m_formula(FormulaPlus(form))
        , m_autAssignment(ass)
        , m_lenFormula(LenNodeType::AND, {LenNode(LenNodeType::TRUE, {})})
        , m_lenVars(len_variables)
        , m_conversionVars(conversion_vars)
        , m_termMgr(term_manager)
        , m_alpha(alphabet)
    {}

    std::unordered_map<Term, std::vector<Term>> get_substitution_map() const
    {
        return m_substitutionMap;
    }

    std::unordered_map<Term, std::shared_ptr<Nfa>> get_aut_assignment() const
    {
        return m_autAssignment;
    }

    Formula get_formula() const
    {
        return m_formula.to_formula();
    }

    void add_to_len_formula(const LenNode& node)
    {
        m_lenFormula.succ.push_back(node);
    }

    std::unordered_set<Term> get_len_vars() const
    {
        return m_lenVars;
    }

    LenNode get_len_formula() const
    {
        return m_lenFormula;
    }

    void get_eps_terms(std::set<Term>& res) const;
    void propagate_eps();
    void remove_trivial();
    void simplify_not_contains_to_equations();
    void skip_len_sat();
    void reduce_automata();
    void infer_alignment();
    bool add_var_separator(const Concat& side, std::map<Term, std::set<Term>>& container);
    bool propagate_var_separators(const Term& dest, const Term& src, std::map<Term, std::map<Term, std::set<Term>>>& separators);
    std::map<Term, std::set<std::vector<Term>>> construct_replace_map() const;
    std::vector<Term> flatten_concat(const std::vector<Term>& con, std::map<Term, std::set<std::vector<Term>>>& replace_map) const;
    void reduce_disequalities();
    bool has_unsat_transducers();
    void merge_transducers();
    void conversions_validity(const std::vector<conversion_constraint>& conversions);
    void underapprox_languages();
    void underapprox_var_language(const Term& var, EnumAlphabet* alphabet);
    void reduce_regular_sequence(unsigned mn);
    void remove_regular();
    bool contains_unsat_eqs_or_diseqs();
    bool contains_unsat_literals() { return false; }
    bool replace_not_contains();
    void propagate_variables();
    bool can_unify_not_contains();
    void refine_languages();
    void update_reg_constr(const Term& var, const std::vector<Term>& upd);
    bool can_unify(const std::vector<Term>& left, const std::vector<Term>& right, std::function<bool(const std::vector<Term>&, const std::vector<Term>&)> check) const;
    bool can_unify_contain(const std::vector<Term>& left, const std::vector<Term>& right) const;
    EnumAlphabet* m_alpha;
private:
    FormulaPlus m_formula;
    std::unordered_map<Term, std::shared_ptr<Nfa>> m_autAssignment;
    std::unordered_map<Term, std::vector<Term>> m_substitutionMap;
    LenNode m_lenFormula;
    std::unordered_set<Term> m_lenVars;
    std::set<Term> m_conversionVars;
    TermManager* m_termMgr;
    
};

} 
