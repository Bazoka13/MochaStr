#pragma once

#include <compare>
#include <concepts>
#include <iostream>
#include <map>
#include <memory>
#include <queue>
#include <set>
#include <string>

#include <mata/applications/strings.hh>
#include <mata/nfa/builder.hh>
#include <mata/nfa/nfa.hh>
#include <mata/nft/nft.hh>

#include "counter_automaton.h"
#include "core/term/term_impl.h"
#include "mocha/api/term.h"
#include "theories/strings/length_manager.h"

using namespace mata;
using namespace mata::nfa;
using namespace mata::nft;
using namespace mata::applications::strings;

using TermManager = mocha::core::term::TermManager;

namespace mocha::theories::strings::parikh
{

struct DiseqSide
{
    int predicate_idx;
    ca::AtomicSymbol::MetaSide side;

    bool operator<(const DiseqSide& other) const
    {
        if (predicate_idx < other.predicate_idx)
            return true;
        if (predicate_idx > other.predicate_idx)
            return false;
        return side < other.side;
    }

    bool operator>(const DiseqSide& other) const
    {
        if (predicate_idx > other.predicate_idx)
            return true;
        if (predicate_idx < other.predicate_idx)
            return false;
        return side > other.side;
    }

    bool operator==(const DiseqSide& other) const = default;
};

struct DiseqSideWithLevelInfo
{
    DiseqSide side;
    size_t    level;

    bool operator<(const DiseqSideWithLevelInfo& other) const
    {
        if (level < other.level)
            return true;
        if (level > other.level)
            return false;
        return this->side < other.side;
    }

    bool operator==(const DiseqSideWithLevelInfo& other) const = default;
};

using Transition = std::tuple<State, Symbol, State>;
using TransitionStateVector = std::vector<std::vector<Transition>>;

class ParikhImage
{
    public:

        TermManager* term_manager_;

        Nfa nfa;

        std::vector<Term> gamma_init {};

        std::vector<Term> gamma_fin {};

        std::vector<Term> sigma {};

        std::map<Transition, Term> trans {};

        ParikhImage(const Nfa& nfa, TermManager* term_manager)
            : nfa(nfa)
            , term_manager_(term_manager)
        {
        }

        virtual ~ParikhImage()
        {
        }

        LenNode compute_phi_init();

        LenNode compute_phi_fin();

        LenNode compute_phi_kirch(
            const TransitionStateVector& succ_trans,
            const TransitionStateVector& prev_trans);

        LenNode compute_phi_span(
            const TransitionStateVector& succ_trans,
            const TransitionStateVector& prev_trans);

        virtual LenNode compute_parikh_image();
};

class ParikhImageTransducer : ParikhImage
{
    public:

        mata::nft::Nft nft;

        std::vector<Term> tape_vars {};

        std::set<Term> vars_that_need_symbol_mapping {};

        std::map<Term, std::set<mata::Symbol>> tape_var_used_symbols;

        ParikhImageTransducer(
            const mata::nft::Nft& nft,
            std::vector<Term> tape_vars,
            std::set<Term> vars_that_need_symbol_mapping,
            TermManager* term_manager)
            : ParikhImage(nft.to_nfa_copy(), term_manager)
            , nft(nft)
            , tape_vars(tape_vars)
            , vars_that_need_symbol_mapping(vars_that_need_symbol_mapping)
        {
            term_manager_ = term_manager;

        }

        Term get_tape_var_for_symbol_mapping(const Term& tape_var, mata::Symbol symbol) const
        {

            
            return term_manager_->mk_var(
                core::types::kStringSortId,
                std::string(term_symbol(tape_var)) + "symbolmappingfor" + std::to_string(symbol),
                false);
        }

        const std::map<Term, std::set<mata::Symbol>>& get_tape_var_used_symbols() const
        {
            return tape_var_used_symbols;
        }

        LenNode compute_parikh_image() override;
};

class ParikhImageDiseqTag : public ParikhImage
{

    public:

        size_t number_of_states_in_row;

        ca::TagAut ca;

        std::map<ca::AtomicSymbol, Term> tag_occurence_count_vars {};

        std::set<ca::AtomicSymbol> atomic_symbols {};

        std::vector<Meta> predicates;

        std::vector<LenNode> registers_in_sampling_order;

        std::map<DiseqSide, LenNode> registers_per_disequation_side;

        std::map<size_t, std::pair<Term, Term>> mismatch_pos_inside_vars_per_diseq;

        ParikhImageDiseqTag(
            const ca::TagAut& caa,
            const std::set<ca::AtomicSymbol>& atomic_symbols,
            size_t number_of_states_in_row,
            TermManager* term_manager)
            : ParikhImage(caa.nfa, term_manager)
            , number_of_states_in_row(number_of_states_in_row)
            , ca(caa)
            , tag_occurence_count_vars()
            , atomic_symbols(atomic_symbols)
        {
        }

        LenNode get_diseq_length(const Meta& diseq);

        LenNode get_var_length(std::set<Term> vars);

        LenNode get_all_mismatch_formula(const Meta& diseq);

        LenNode get_mismatch_formula(size_t i, size_t j, const Meta& diseq, LenNode add_right = 0);

        LenNode get_diff_symbol_formula();

        LenNode compute_parikh_image() override
        {
            LenNode pi = ParikhImage::compute_parikh_image();
            LenNode sc = symbol_count_formula();

            return LenNode(LenNodeType::AND, {
                pi,
                sc
            });
        };

        size_t get_predicate_count() const
        {
            return this->predicates.size();
        }

        LenNode symbol_count_formula();

        LenNode get_diseq_formula(const Meta& diseq);

        std::map<mata::Symbol, std::vector<LenNode>> group_sampling_transition_vars_by_symbol() const;

        LenNode express_string_length_preceding_supposed_mismatch(
            const std::vector<Term>& predicate_side,
            size_t supposed_mismatch_pos) const;

        std::pair<LenNode, LenNode> express_mismatch_position(
            const std::vector<Term>& predicate_side,
            size_t mismatch_pos,
            size_t sample_order_label,
            const LenNode* offset_var = nullptr) const;

        LenNode count_register_stores_for_var_and_side(Term& var, int predicate_side_label) const;

        LenNode ensure_symbol_uniqueness_using_total_sum(
            std::map<mata::Symbol, std::vector<LenNode>>& symbol_to_register_sample_vars) const;

        LenNode ensure_symbol_uniqueness_using_implication(
            std::map<mata::Symbol, std::vector<LenNode>>& symbol_to_register_sample_vars) const;

        LenNode make_sure_every_disequation_has_symbols_sampled() const;

        LenNode assert_register_values();

        LenNode establish_positions_inside_vars_based_on_sampling_order();

        LenNode make_mismatch_pos_vars_assertion(
            int predicate_idx,
            const Term& left_var,
            const Term& right_var) const;

        LenNode make_formula_binding_mismatch_pos_with_implications(
            LenNode var_to_restrict,
            const std::vector<std::vector<LenNode>>& control_vars_per_level,
            const Term& var_containing_mismatch) const;

        LenNode make_mismatch_existence_assertion_for_diseq(size_t predicate_idx) const;

        void init_mismatch_pos_inside_vars_per_diseq();

        std::vector<std::vector<LenNode>> collect_sampling_transisions_for_diseq_and_var(
            const Term& var,
            int diseq_idx,
            ca::AtomicSymbol::MetaSide side) const;

        LenNode get_formula_for_multiple_diseqs(const std::vector<Meta>& disequations);

        LenNode assert_copy_transition_correctness() const;
};

typedef std::pair<mata::nfa::State, mata::nfa::State> StatePair;

class ParikhImageNotContTag : public ParikhImageDiseqTag
{

    public:

        LenNode offset_var;

        ParikhImageNotContTag(
            const ca::TagAut& ca,
            const std::set<ca::AtomicSymbol>& atomic_symbols,
            size_t number_of_states_in_copy,
            TermManager* term_manager)
            : ParikhImageDiseqTag(ca, atomic_symbols, number_of_states_in_copy, term_manager)
            , offset_var(term_manager->mk_var(core::types::kIntSortId, "offset_var"))
        {
        }

        LenNode get_nt_all_mismatch_formula(const Meta& not_cont);

        LenNode mk_rhs_longer_than_lhs_formula(const Meta& notContains);

        mata::nfa::State map_copy_state_into_its_origin(const mata::nfa::State state) const;

        std::unordered_map<StatePair, std::vector<LenNode>> group_isomorphic_transitions_across_copies(
            const std::map<Transition, Term>& parikh_image) const;

        LenNode mk_parikh_images_encode_same_word_formula(
            const std::map<Transition, Term>& parikh_image,
            const std::map<Transition, Term>& other_image) const;

        LenNode get_not_cont_formula(const Meta& not_cont);

        LenNode get_offset_var() const;

        LenNode existentially_quantify_all_parikh_vars(LenNode& formula);
};

} 
