#pragma once

#include <memory>
#include <optional>
#include <string>
#include <unordered_set>
#include <vector>

#include "base_checker.h"
#include "mocha/theories/strings/mata_wrapper.h"
#include "mocha/theories/strings/string_constraint.h"
#include "theories/strings/conversion_handler.h"
#include "theories/strings/solving_state.h"
#include "utils/trace/trace.h"

using namespace mata;

namespace mocha::theories::strings
{

const unsigned m_underapprox_length = 6;

struct TransducerParikhInformation
{
    mata::nft::Nft nft;
    std::vector<Term> vars_on_tapes;
    std::map<mata::nft::State, Term> state_to_gamma_init;

    std::map<mata::nft::Transition, Term> transition_to_var;
};

class stabilization_checker : public base_checker
{
public:

    stabilization_checker(
        constraint_manager* cm,
        length_manager* lm,
        arrangement_graph* ag,
        EnumAlphabet* alphabet,
        std::unordered_set<Term> init_len_vars,
        std::unordered_map<Term, std::shared_ptr<Nfa>> term_to_nfa)
        : base_checker(cm, lm, ag)
        , alphabet_(alphabet)
        , init_len_vars_(init_len_vars)
        , term_to_nfa_(term_to_nfa)
        , ch_(cm_->conversion_constraints, m_underapprox_length)
    {
        mw_ = mata_wrapper::ptr();
    }

    ~stabilization_checker()
    {
    }

    int preprocess(bool underapprox = false) override;

    int check(core::theories::theory_conflict& out_conflict) override;

    std::pair<int, bool> check_len(
        core::theories::theory_conflict& out_conflict,
        std::function<int(bool)> check_lens);

    void init_computation() override;

    void set_initial_variables(const Formula& f, const solving_state& state);

    void push_to_worklist(solving_state solving_stat, bool to_back)
    {
        std::string prev_name = solving_stat.DOT_name;
        solving_stat.set_new_DOT_name();

        if (solving_stat.metas_to_process.empty())
        {
            possible_solutions.push_back(std::move(solving_stat));
            return;
        }

        if (to_back)
        {
            worklist.push_back(std::move(solving_stat));
        }
        else
        {
            worklist.push_front(std::move(solving_stat));
        }
    }

    bool is_worklist_empty()
    {
        return worklist.empty() && possible_solutions.empty();
    }

    unsigned num_of_popped_elements = 0;

    solving_state pop_from_worklist()
    {
        solving_state result;

        if (!possible_solutions.empty())
        {
            result = std::move(possible_solutions.back());
            possible_solutions.pop_back();
        }
        else
        {
            result = std::move(worklist.front());
            worklist.pop_front();
        }

        ++num_of_popped_elements;
        return result;
    }

    void process_inclusion(const Meta& inclusion_to_process, solving_state& solving_state);

    void process_transducer(const Meta& transducer_to_process, solving_state& solving_state);

    std::pair<LenNode, LenNodePrecision> get_lengths() override;

    LenNode get_formula_for_transducers();

    LenNode get_formula_for_len_vars();

    LenNode get_formula_for_ca_diseqs();

    std::pair<LenNode, LenNodePrecision> get_formula_for_not_contains();

    void init_ca_diseq(const Meta& diseq);

    solving_state solution;

    void set_context_length_formula(LenNode formula)
    {
        context_length_formula = formula;
    }

private:

    unsigned noodlification_no = 0;

    mata_wrapper* mw_;

    EnumAlphabet* alphabet_;

    std::unordered_set<Term> init_len_vars_;

    std::unordered_map<Term, std::shared_ptr<Nfa>> term_to_nfa_;

    conversion_handler ch_;

    Formula not_contains;

    Formula disequations;

    Formula not_contains_tag;

    Formula metas;

    LenNode context_length_formula = LenNode(LenNodeType::TRUE, {});

    std::vector<LenNode> disequations_len_formula_conjuncts;

    LenNode preprocessing_len_formula = LenNode(LenNodeType::TRUE, {});

    std::set<Term> length_vars_with_transducers;

    std::set<Term> code_subst_vars_handled_by_parikh;

    std::vector<TransducerParikhInformation> transducers_with_parikh_information;

    std::set<Term> initial_variables;

    std::vector<Meta> inclusions_from_preprocessing;

    std::unordered_map<Term, std::vector<Term>> init_substitution_map;

    std::deque<solving_state> worklist;

    std::vector<solving_state> possible_solutions;

    bool m_postpone_diseqs_stabilization = true;

    bool m_ca_constr = false;

    bool input_contains_disequations = false;
};

} 
