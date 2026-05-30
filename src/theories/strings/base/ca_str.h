#pragma once

#include "parikh_image.h"
#include "counter_automaton.h"

namespace mocha::theories::strings::ca
{

using AutMatrix = std::vector<std::vector<mata::nfa::Nfa>>;

struct AutMatrixUnionResult
{
	mata::nfa::Nfa      nfa;
	TagAutStateMetadata metadata;
};

class DiseqAutMatrix
{

private:

	AutMatrix aut_matrix {};

	std::vector<Term> var_order {};

	std::vector<size_t> var_aut_init_states_in_copy {};

	size_t number_of_states_in_row;

protected:
	void create_aut_matrix(
		const std::vector<Meta>& disequations,
		const std::unordered_map<Term, std::shared_ptr<Nfa>>& aut_ass
	);

	void recompute_var_aut_init_state_positions();

	size_t get_var_aut_init_state_pos(size_t copy, size_t var) const
	{
		return this->var_aut_init_states_in_copy[copy * this->var_order.size() + var];
	}

public:
	DiseqAutMatrix(
		const std::vector<Meta>& disequations,
		const std::unordered_map<Term, std::shared_ptr<Nfa>>& aut_ass
	)
		: aut_matrix()
		, var_order()
		, var_aut_init_states_in_copy()
	{
		create_aut_matrix(disequations, aut_ass);
	}

	DiseqAutMatrix(
		const Meta& diseq,
		const std::unordered_map<Term, std::shared_ptr<Nfa>>& aut_ass
	)
		: aut_matrix()
		, var_order()
		, var_aut_init_states_in_copy()
	{
		std::vector disequations {diseq};
		create_aut_matrix(disequations, aut_ass);
	}

	size_t get_copy_cnt() const
	{
		return this->aut_matrix.size();
	}

	mata::nfa::State get_union_state(size_t copy, size_t var, mata::nfa::State state) const
	{
		return get_var_aut_init_state_pos(copy, var) + state;
	}

	std::vector<size_t>& get_var_init_states_pos_in_copies()
	{
		return this->var_aut_init_states_in_copy;
	}

	AutMatrixUnionResult union_matrix() const;

	const std::vector<Term>& get_var_order() const
	{
		return this->var_order;
	}

	void set_aut(size_t copy, size_t var, const mata::nfa::Nfa& aut, bool recomp_offset = false)
	{
		this->aut_matrix[copy][var] = aut;
		if (recomp_offset)
		{
			recompute_var_aut_init_state_positions();
		}
	}

	const std::vector<mata::nfa::Nfa>& get_matrix_row(size_t row_idx) const
	{
		return this->aut_matrix[row_idx];
	}

	const mata::nfa::Nfa& get_aut(size_t copy, size_t var) const
	{
		return this->aut_matrix[copy][var];
	}

	size_t get_number_of_states_in_row() const
	{
		return number_of_states_in_row;
	}
};

class TagDiseqGen
{

private:
	DiseqAutMatrix aut_matrix;
	std::unordered_map<Term, std::shared_ptr<Nfa>> aut_ass;
	std::vector<Meta> predicates;
	ca::CounterAlphabet alph {};

protected:

	void replace_symbols(char copy, size_t var);

	void add_connection_for_multiple_predicates(
		char copy_start, size_t var, mata::nfa::Nfa& aut_union
	);

	void add_connection_single_predicate(
		char copy_start, size_t var, mata::nfa::Nfa& aut_union
	);

	void add_sampling_transitions_for_predicate_idx(
		size_t copy_start,
		size_t var_idx,
		std::map<mata::Symbol, mata::Symbol>& register_store_symbol_cache,
		mata::nfa::Nfa& nfa
	);

	inline size_t get_copy_idx_labeling_transition(
		size_t source_copy_idx, size_t target_copy_idx
	)
	{
		return target_copy_idx;
	}

public:

	ca::TagAut construct_tag_aut();

	const DiseqAutMatrix& get_aut_matrix() const
	{
		return this->aut_matrix;
	}

	const std::vector<Meta>& get_underlying_predicates() const
	{
		return this->predicates;
	};

	const size_t get_copy_cnt() const
	{
		return 2 * this->predicates.size() + 1;
	}

	TagDiseqGen(
		const Meta& diseq,
		const std::unordered_map<Term, std::shared_ptr<Nfa>>& aut_ass
	)
		: aut_matrix(diseq, aut_ass)
		, aut_ass(aut_ass)
		, predicates({diseq})
		, alph()
	{
	}

	TagDiseqGen(
		const std::vector<Meta>& disequations,
		const std::unordered_map<Term, std::shared_ptr<Nfa>>& aut_ass
	)
		: aut_matrix(disequations, aut_ass)
		, aut_ass(aut_ass)
		, predicates(disequations)
		, alph()
	{
	}
};

LenNode get_lia_for_disequations(
	const Formula& diseqs,
	const std::unordered_map<Term, std::shared_ptr<Nfa>>& autass
);

LenNode make_lia_rhs_longer_than_lhs(
	const Meta& not_contains,
	const DiseqAutMatrix& automaton_matrix,
	const parikh::ParikhImage& parikh_image
);

std::pair<LenNode, LenNodePrecision> get_lia_for_not_contains(
	const Formula& not_conts,
	const std::unordered_map<Term, std::shared_ptr<Nfa>>& autass,
	bool use_tag_proc,
	std::shared_ptr<TermManager> tm = nullptr
);

}
