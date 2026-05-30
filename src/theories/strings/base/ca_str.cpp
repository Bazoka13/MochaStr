#include "ca_str.h"

#include <mata/nfa/delta.hh>
#include <mata/nfa/nfa.hh>
#include <mata/applications/strings.hh>
#include <unordered_map>
#include <mata/parser/re2parser.hh>
#include "preprocessor.h"
#include "mocha/theories/strings/string_utils.h"

using namespace mata;
using namespace mata::nfa;
using namespace mata::nft;
using namespace mata::applications::strings;

using TermManager = mocha::core::term::TermManager;

namespace mocha::theories::strings::ca
{
    void DiseqAutMatrix::create_aut_matrix(const std::vector<Meta>& disequations, const std::unordered_map<Term, std::shared_ptr<Nfa>>& aut_ass) {

        std::set<Term> var_set;
        for (Meta predicate : disequations)
        {
            for (Term var : predicate.get_vars())
            {
                var_set.insert(var);
            }
        }

        for (Term var : var_set)
        {
            this->var_order.push_back(var);
        }

        const size_t total_copies = 2*disequations.size() + 1;

        
        this->var_aut_init_states_in_copy.resize(total_copies*var_set.size() + 1);

        this->aut_matrix.resize(total_copies);
        for (size_t level_idx = 0; level_idx < total_copies; level_idx++) {
            this->aut_matrix[level_idx] = std::vector<Nfa>(var_set.size());
            for (size_t variable_idx = 0; variable_idx < this->var_order.size(); variable_idx++) {

                this->aut_matrix[level_idx][variable_idx] = *aut_ass.at(this->var_order[variable_idx]);
            }
        }

        number_of_states_in_row = 0;
        for (size_t var_id = 0; var_id < this->var_order.size(); var_id++) {
            number_of_states_in_row += this->aut_matrix[0][var_id].num_of_states();
        }

        recompute_var_aut_init_state_positions();
    }

    void DiseqAutMatrix::recompute_var_aut_init_state_positions()
    {
        this->var_aut_init_states_in_copy[0] = 0;

        for(size_t copy = 0; copy < this->get_copy_cnt(); copy++) {
            for(size_t var = 0; var < this->var_order.size(); var++) {
                size_t index = copy*this->var_order.size() + var;
                this->var_aut_init_states_in_copy[index + 1] = this->var_aut_init_states_in_copy[index] + this->aut_matrix[copy][var].num_of_states();
            }
        }
    }

    Nfa eps_concatenate_matrix_row(const AutMatrix& matrix, size_t row_idx, std::vector<size_t>& state_var_info) {
        const std::vector<Nfa>& row_elements = matrix[row_idx];
        auto elements_it = row_elements.begin();

        Nfa result = *elements_it;
        elements_it++;

        for (size_t state = 0; state < result.num_of_states(); state++) {
            state_var_info[state] = 0;
        }

        size_t variable_idx = 1;
        for (; elements_it != row_elements.end(); elements_it++) {
            size_t old_size = result.num_of_states();
            result = mata::nfa::concatenate(result, *elements_it, true);

            for (size_t state = old_size; state < result.num_of_states(); state++) {
                state_var_info[state] = variable_idx;
            }

            variable_idx += 1;
        }

        return result;
    }

    AutMatrixUnionResult DiseqAutMatrix::union_matrix() const
    {
        const size_t total_copy_count = this->get_copy_cnt();

        
        const size_t copy_to_use_as_a_template = 0;

        size_t copy_states_cnt = 0;
        for (size_t var_id = 0; var_id < this->var_order.size(); var_id++) {
            copy_states_cnt += this->aut_matrix[copy_to_use_as_a_template][var_id].num_of_states();
        }

        std::vector<size_t> state_var_info;
        state_var_info.resize(copy_states_cnt*total_copy_count);

        Nfa result_nfa = eps_concatenate_matrix_row(this->aut_matrix, 0, state_var_info);
        Nfa latest_constructed_row_nfa;

        for (size_t level_idx = 1; level_idx < total_copy_count; level_idx++) {
            latest_constructed_row_nfa = eps_concatenate_matrix_row(this->aut_matrix, level_idx, state_var_info);
            result_nfa = mata::nfa::union_nondet(result_nfa, latest_constructed_row_nfa);
        }

        for (size_t level_idx = 1; level_idx < total_copy_count; level_idx++) {
            for (mata::nfa::State state = 0; state < copy_states_cnt; state++) {
                state_var_info[level_idx*copy_states_cnt + state] = state_var_info[state];
            }
        }

        result_nfa.initial = this->aut_matrix[0][0].initial;  

        result_nfa.final.clear();

        if (total_copy_count == 3) { 

            for (mata::nfa::State final_state : latest_constructed_row_nfa.final)
            {
                result_nfa.final.insert(final_state);
            }

            size_t last_row_offset = (total_copy_count - 1) * copy_states_cnt;
            for (mata::nfa::State final_state : latest_constructed_row_nfa.final)
            {
                mata::nfa::State result_final_state = last_row_offset + final_state;
                result_nfa.final.insert(result_final_state);
            }
        } else { 
            for (size_t level_idx = 0; level_idx < total_copy_count; level_idx++) {
                for (mata::nfa::State final_state : latest_constructed_row_nfa.final)
                {
                    mata::nfa::State final_state_for_this_copy = (level_idx * copy_states_cnt) + final_state;
                    result_nfa.final.insert(final_state_for_this_copy);
                }
            }
        }

        std::vector<size_t> where_is_state_copied_from(result_nfa.num_of_states());
        std::vector<size_t> state_levels(result_nfa.num_of_states());
        for (size_t level_idx = 0; level_idx < total_copy_count; level_idx++) {
            const size_t template_num_states = latest_constructed_row_nfa.num_of_states();
            for (mata::nfa::State template_state = 0; template_state < template_num_states; template_state++) {
                mata::nfa::State union_state = template_state + level_idx*template_num_states;
                where_is_state_copied_from[union_state] = template_state;
                state_levels[union_state] = level_idx;
            }
        }

        TagAutStateMetadata metadata {
            .var_info = state_var_info,
            .levels   = state_levels,
            .where_is_state_copied_from = where_is_state_copied_from,
        };

        AutMatrixUnionResult result = {
            .nfa = result_nfa,
            .metadata = metadata,
        };

        return result;
    }

    void TagDiseqGen::replace_symbols(char level_idx, size_t var)
    {
        Term bt = this->aut_matrix.get_var_order()[var];

        TagSet nonsampling_transition ({ ca::AtomicSymbol::create_l_symbol(bt)});
        size_t last_level_idx = this->get_copy_cnt() - 1;
        if (level_idx != last_level_idx) {

            size_t level_idx_labeling_tag = this->get_copy_idx_labeling_transition(level_idx, level_idx+1);
            nonsampling_transition.insert(ca::AtomicSymbol::create_p_symbol(bt, level_idx_labeling_tag));
        }

        mata::Symbol new_symbol = this->alph.add_symbol(nonsampling_transition);
        Nfa aut = this->aut_matrix.get_aut(level_idx, var);
        Nfa res = aut.get_one_letter_aut(new_symbol);
        this->aut_matrix.set_aut(level_idx, var, res, false);
    }

    void TagDiseqGen::add_connection_single_predicate(char copy_start, size_t variable_idx, Nfa& aut_union)
    {

        
        std::map<mata::Symbol, mata::Symbol> original_to_tag_symbols;

        Term var = this->aut_matrix.get_var_order()[variable_idx];

        
        Nfa& original_automaton = *this->aut_ass.at(var);

        const size_t level_idx_to_label_symbols_with = copy_start + 1;  

        for (mata::nfa::State source_state = 0; source_state < original_automaton.num_of_states(); source_state++) {
            for (const mata::nfa::SymbolPost& symbol_post : original_automaton.delta[source_state])
            {

                auto original_sym_mapping_bucket = original_to_tag_symbols.find(symbol_post.symbol);

                mata::Symbol new_symbol;
                if (original_sym_mapping_bucket != original_to_tag_symbols.end()) {
                    new_symbol = original_sym_mapping_bucket->second;
                } else
                {
                    TagSet new_tag_set({ca::AtomicSymbol::create_l_symbol(var),
                                        ca::AtomicSymbol::create_p_symbol(var, level_idx_to_label_symbols_with),
                                        ca::AtomicSymbol::create_r_symbol(var, level_idx_to_label_symbols_with, symbol_post.symbol)});
                    new_symbol = this->alph.add_symbol(new_tag_set);
                    original_to_tag_symbols[symbol_post.symbol] = new_symbol;
                }

                for (const mata::nfa::State& target : symbol_post.targets)
                {
                    mata::nfa::State source_in_tag_aut = this->aut_matrix.get_union_state(copy_start, variable_idx, source_state);
                    mata::nfa::State target_in_tag_aut = this->aut_matrix.get_union_state(copy_start+1, variable_idx, target);

                    aut_union.delta.add(source_in_tag_aut, new_symbol, target_in_tag_aut);
                }
            }
        }
    }

    void TagDiseqGen::add_connection_for_multiple_predicates(char copy_start, size_t variable_idx, Nfa& aut_union)
    {
        Term var = this->aut_matrix.get_var_order()[variable_idx];

        
        Nfa& original_automaton = *this->aut_ass.at(var);

        const size_t level_idx_to_label_symbols_with = this->get_copy_idx_labeling_transition(copy_start, copy_start+1);

        for (mata::nfa::State source_state = 0; source_state < original_automaton.num_of_states(); source_state++) {
            for (const mata::nfa::SymbolPost& symbol_post : original_automaton.delta[source_state])
            {

                AtomicSymbol var_length   = AtomicSymbol::create_l_symbol(var);
                AtomicSymbol mismatch_pos = AtomicSymbol::create_p_symbol(var, level_idx_to_label_symbols_with);

                for (size_t predicate_idx = 0; predicate_idx < this->predicates.size(); predicate_idx++) {
                    AtomicSymbol register_store_lhs = ca::AtomicSymbol::create_r_symbol_with_predicate_info(predicate_idx,
                                                                                                            var,
                                                                                                            AtomicSymbol::MetaSide::LEFT,
                                                                                                            level_idx_to_label_symbols_with,
                                                                                                            symbol_post.symbol);
                    TagSet lhs_transition_tag_set ({var_length, mismatch_pos, register_store_lhs});
                    mata::Symbol lhs_reg_store_handle = this->alph.add_symbol(lhs_transition_tag_set);

                    AtomicSymbol register_store_rhs = ca::AtomicSymbol::create_r_symbol_with_predicate_info(predicate_idx,
                                                                                                            var,
                                                                                                            AtomicSymbol::MetaSide::RIGHT,
                                                                                                            level_idx_to_label_symbols_with,
                                                                                                            symbol_post.symbol);
                    TagSet rhs_transition_tag_set ({var_length, mismatch_pos, register_store_rhs});
                    mata::Symbol rhs_reg_store_handle = this->alph.add_symbol(rhs_transition_tag_set);

                    for (const mata::nfa::State& target : symbol_post.targets)
                    {
                        mata::nfa::State source_in_tag_aut = this->aut_matrix.get_union_state(copy_start, variable_idx, source_state);
                        mata::nfa::State target_in_tag_aut = this->aut_matrix.get_union_state(copy_start+1, variable_idx, target);

                        aut_union.delta.add(source_in_tag_aut, rhs_reg_store_handle, target_in_tag_aut);
                        aut_union.delta.add(source_in_tag_aut, lhs_reg_store_handle, target_in_tag_aut);
                    }
                }
            }
        }

        if (this->predicates.size() == 1) return;  
        if (copy_start == 0) return;

        for (size_t predicate_idx = 0; predicate_idx < this->predicates.size(); predicate_idx++) {
            ca::AtomicSymbol copy_for_lhs = ca::AtomicSymbol::create_c_symbol(var, predicate_idx, ca::AtomicSymbol::MetaSide::LEFT,  level_idx_to_label_symbols_with);
            ca::AtomicSymbol copy_for_rhs = ca::AtomicSymbol::create_c_symbol(var, predicate_idx, ca::AtomicSymbol::MetaSide::RIGHT, level_idx_to_label_symbols_with);

            mata::Symbol sym_handle_for_lhs = this->alph.add_symbol({copy_for_lhs});
            mata::Symbol sym_handle_for_rhs = this->alph.add_symbol({copy_for_rhs});

            for (mata::nfa::State source_state_rel = 0; source_state_rel < original_automaton.num_of_states(); source_state_rel++) {
                mata::nfa::State source_state_abs = this->aut_matrix.get_union_state(copy_start,   variable_idx, source_state_rel);
                mata::nfa::State dest_state_abs   = this->aut_matrix.get_union_state(copy_start+1, variable_idx, source_state_rel);

                aut_union.delta.add(source_state_abs, sym_handle_for_lhs, dest_state_abs);
                aut_union.delta.add(source_state_abs, sym_handle_for_rhs, dest_state_abs);
            }
        }
    }

    ca::TagAut TagDiseqGen::construct_tag_aut()
    {
        const std::vector<Term>& var_order = this->aut_matrix.get_var_order();
        const size_t total_copies = this->get_copy_cnt();

        for (char copy = 0; copy < total_copies; copy++) {
            for (size_t var = 0; var < var_order.size(); var++) {

                replace_symbols(copy, var);
            }
        }

        AutMatrixUnionResult nfa_with_metadata = this->aut_matrix.union_matrix();

        this->alph.insert(mata::nfa::EPSILON, {});

        if (this->predicates.size() == 1) {
            for (char level_idx = 0; static_cast<size_t>(level_idx) < total_copies - 1; level_idx++) {
                for (size_t variable_idx = 0; variable_idx < var_order.size(); variable_idx++) {
                    this->add_connection_single_predicate(level_idx, variable_idx, nfa_with_metadata.nfa);
                }
            }
        } else
        {
            for (char level_idx = 0; static_cast<size_t>(level_idx) < total_copies - 1; level_idx++) {
                for (size_t variable_idx = 0; variable_idx < var_order.size(); variable_idx++) {
                    this->add_connection_for_multiple_predicates(level_idx, variable_idx, nfa_with_metadata.nfa);
                }
            }
        }

        if (this->predicates.size() == 1) {
            size_t original_nfa_size = nfa_with_metadata.nfa.num_of_states();

            std::unordered_map<mata::nfa::State, mata::nfa::State> state_renaming; 

            nfa_with_metadata.nfa.trim(&state_renaming);  

            size_t new_nfa_size = nfa_with_metadata.nfa.num_of_states();

            TagAutStateMetadata new_metadata;
            new_metadata.levels.resize(new_nfa_size);
            new_metadata.var_info.resize(new_nfa_size);
            new_metadata.where_is_state_copied_from.resize(new_nfa_size);

            for (mata::nfa::State original_state = 0; original_state < original_nfa_size; original_state++) {
                auto rename_entry_it = state_renaming.find(original_state);
                if (rename_entry_it == state_renaming.end()) {
                    continue; 
                }

                mata::nfa::State new_state = rename_entry_it->second;

                new_metadata.levels[new_state]   = nfa_with_metadata.metadata.levels[original_state];
                new_metadata.var_info[new_state] = nfa_with_metadata.metadata.var_info[original_state];
                new_metadata.where_is_state_copied_from[new_state] = nfa_with_metadata.metadata.where_is_state_copied_from[original_state];
            }

            nfa_with_metadata.metadata = std::move(new_metadata);
        }

        TagAut result = {
            nfa_with_metadata.nfa,
            this->alph,
            var_order,
            nfa_with_metadata.metadata
        };

        return result;
    }

    std::vector<Term> replace_literals_in_concat(const std::vector<Term>& concat, std::map<Term, Term>& literal_table, std::unordered_map<Term, std::shared_ptr<Nfa>>& assignment) {
        std::vector<Term> new_concat;
        for (const Term& concat_term : concat)
        {
            if (term_is_literal(concat_term))
            {

                auto literal_handle_it = literal_table.find(concat_term);
                if (literal_handle_it == literal_table.end()) {
                    TermManager* tm = static_cast<TermManager*>(const_cast<void*>(concat_term.context()));
                    Term literal_handle = tm->mk_var(core::types::kStringSortId,"literal");  
                    literal_table.emplace(concat_term, literal_handle);
                    new_concat.push_back(literal_handle);
                    mata_wrapper* mw_ = mata_wrapper::ptr();
                    Nfa tmp_nfa;
                    mw_->build_word_nfa(term_string_value(concat_term),tmp_nfa);
                    assignment[literal_handle] = std::make_shared<Nfa>(tmp_nfa);
                }
            } else
            {
                new_concat.push_back(concat_term);
            }
        }
        return new_concat;
    }

    Meta replace_literals_in_predicate(const Meta& predicate, std::map<Term, Term>& literal_table, std::unordered_map<Term, std::shared_ptr<Nfa>>& aut_assignment) {
        std::vector<Term> new_lhs = replace_literals_in_concat(predicate.get_haystack(), literal_table, aut_assignment);
        std::vector<Term> new_rhs = replace_literals_in_concat(predicate.get_needle(), literal_table, aut_assignment);
        Meta new_predicate(predicate.get_type(), {new_lhs, new_rhs},-1);
        return new_predicate;
    }

    std::vector<Meta> replace_literals_with_fresh_vars(const std::vector<Meta>& predicates, std::map<Term, Term>& literal_table, std::unordered_map<Term, std::shared_ptr<Nfa>>& aut_assignment) {
        std::vector<Meta> new_predicates;
        for (const Meta& predicate : predicates)
        {
            Meta new_predicate = replace_literals_in_predicate(predicate, literal_table, aut_assignment);
            new_predicates.push_back(new_predicate);
        }
        return new_predicates;
    }

    LenNode get_lia_for_disequations(const Formula& diseqs, const std::unordered_map<Term, std::shared_ptr<Nfa>>& autass) {

        if (diseqs.get_metas().size() == 0) {
            return LenNode(LenNodeType::TRUE);
        }

        Term first_var = autass.begin()->first; 
        TermManager* tm = static_cast<TermManager*>(const_cast<void*>(first_var.context()));

        FormulaPreprocessor prep_handler{diseqs, autass, {}, {}, tm, nullptr};
        prep_handler.propagate_eps();
        prep_handler.remove_trivial();

        

        
        if (prep_handler.get_formula().get_metas().size() == 0) {
            if (is_sat(prep_handler.get_aut_assignment()))
            {
                return LenNode(LenNodeType::TRUE);
            }
            return LenNode(LenNodeType::FALSE);
        }

        if (autass.empty())
        {
            assert(!autass.empty());
        }

        std::vector<Meta> disequations_with_literals = prep_handler.get_formula().get_metas();

        

        

        std::map<Term, Term> literal_table;
        std::unordered_map<Term, std::shared_ptr<Nfa>> workspace_aut_assignment = prep_handler.get_aut_assignment(); 
        std::vector<Meta> disequations = replace_literals_with_fresh_vars(disequations_with_literals, literal_table, workspace_aut_assignment);

        TagDiseqGen tag_automaton_generator(disequations, workspace_aut_assignment);
        ca::TagAut tag_aut = tag_automaton_generator.construct_tag_aut();

        

        const std::vector<Term>& all_vars = tag_automaton_generator.get_aut_matrix().get_var_order();

        TagSet all_used_tags;
        for (const auto& trans : tag_aut.nfa.delta.transitions())
        {
            const TagSet& tag_set = tag_aut.alph.get_symbol(trans.symbol);
            all_used_tags.insert(tag_set.begin(), tag_set.end());
        }
        assert(!autass.empty());

        

        parikh::ParikhImageDiseqTag diseq_lia_formula_generator(tag_aut, all_used_tags, 0, tm);

        LenNode pi_formula (LenNodeType::FALSE, {});
        if (disequations.size() == 1) { 

            Meta diseq = disequations[0];
            pi_formula = diseq_lia_formula_generator.get_diseq_formula(diseq);
        } else
        {
            pi_formula = diseq_lia_formula_generator.get_formula_for_multiple_diseqs(disequations);
        }

        return pi_formula;
    }

    struct WordChoice
    {
        const Term& var;   
        const std::set<mata::Word>& language;
        std::set<mata::Word>::const_iterator current_word;
    };

    struct WordChoicesForFiniteLanguages
    {
        std::vector<WordChoice> slots;
        bool exhausted = false;
    };

    bool are_choices_exhausted(const WordChoicesForFiniteLanguages& choices)
    {
        return choices.exhausted;
    }

    void try_next_word_choice(WordChoicesForFiniteLanguages& choices)
    {
        bool previous_choices_were_reset = false;
        size_t num_of_slot_overflows = 0;
        for (auto current_slot = choices.slots.begin(); current_slot != choices.slots.end(); current_slot++) {
            WordChoice& current_choice = *current_slot;

            current_choice.current_word++;
            if (current_choice.current_word == current_choice.language.end()) {
                current_choice.current_word = current_choice.language.begin();
                previous_choices_were_reset = true;
                num_of_slot_overflows += 1;
            }

            if (!previous_choices_were_reset)
            {
                break;
            }
        }

        if (num_of_slot_overflows == choices.slots.size()) {
            choices.exhausted = true;
        }
    }

    

    

    

    

    struct SharedMetas
    {
        std::vector<const Meta*> predicates;
        std::set<Term> all_lhs_variables;
    };

    Nfa prune_subword_from_automaton(const Nfa& automaton, const mata::Word& word)
    {

        assert(word.size() == 1);

        mata::Symbol symbol_to_remove = word.at(0);

        if (symbol_to_remove==utils::max_char()+1) {

            

            
            return automaton;
        }

        Nfa new_automaton;
        new_automaton.delta.allocate(automaton.num_of_states());

        for (mata::nfa::State source_state = 0; source_state < automaton.num_of_states(); source_state++) {
            for (const auto& symbol_post : automaton.delta[source_state])
            {
                if (symbol_post.symbol == symbol_to_remove) continue;

                for (mata::nfa::State target_state : symbol_post.targets)
                {
                    new_automaton.delta.add(source_state, symbol_post.symbol, target_state);
                }
            }
        }

        return new_automaton;
    }

    std::optional<LenNode> try_solving_notcontains_with_finite_rhs(const std::vector<Meta>& not_contains_predicates, const std::unordered_map<Term, std::shared_ptr<Nfa>>& aut_assignment) {

        
        bool can_apply_heuristic = true;

        std::map<Term, std::set<mata::Word>> rhs_var_words;
        for (Meta not_contains : not_contains_predicates)
        {
            if (not_contains.get_needle().size() > 1)
            {
                can_apply_heuristic = false;
                break;
            }

            Term rhs_var = not_contains.get_needle().at(0);
            std::shared_ptr<Nfa> rhs_var_automaton = aut_assignment.at(rhs_var);

            bool is_finite = rhs_var_automaton->is_acyclic();
            if (!is_finite)
            {
                can_apply_heuristic = false;
                break;
            }

            std::set<mata::Word> words = rhs_var_automaton->get_words(rhs_var_automaton->num_of_states());

            bool are_all_words_have_length_one = true;  
            for (const mata::Word& word : words)
            {
                if (word.size() != 1) {
                    are_all_words_have_length_one = false;
                    break;
                }
            }

            rhs_var_words.emplace(rhs_var, std::move(words));

            if (!are_all_words_have_length_one)
            {
                can_apply_heuristic = false;
                break;
            }
        }

        if (!can_apply_heuristic) return std::nullopt;

        std::map<Term, SharedMetas> predicates_sharing_rhs_var;
        for (auto not_contains : not_contains_predicates)
        {
            Term rhs_var = not_contains.get_needle().at(0);
            SharedMetas& shared_predicates_info = predicates_sharing_rhs_var[rhs_var];
            shared_predicates_info.predicates.push_back(&not_contains);
            for (Term lhs_var : not_contains.get_haystack())
            {
                shared_predicates_info.all_lhs_variables.insert(lhs_var);
            }
        }

        WordChoicesForFiniteLanguages word_choices;
        for (const auto& [var, var_words] : rhs_var_words)
        {
            WordChoice initial_choice = {.var = var, .language = var_words, .current_word = var_words.begin() };
            word_choices.slots.emplace_back(initial_choice);
        }

        LenNode lengths_of_all_solutions (LenNodeType::OR, {});

        for (; !word_choices.exhausted; try_next_word_choice(word_choices))
        {
            std::unordered_map<Term, std::shared_ptr<Nfa>> assignment_for_this_word_choice = aut_assignment; 

            int variable_idx = 0;
            for (const auto& [rhs_var, var_predicates] : predicates_sharing_rhs_var)
            {
                const WordChoice& word_choice_for_var = word_choices.slots[variable_idx];

                for (const Term& lhs_var : var_predicates.all_lhs_variables)
                {
                    assignment_for_this_word_choice[lhs_var] = std::make_shared<Nfa>(prune_subword_from_automaton(*assignment_for_this_word_choice[lhs_var], *word_choice_for_var.current_word));
                }

                variable_idx += 1;
            }

            LenNode lengths_of_solutions (LenNodeType::AND, {});
            for (const auto& [var, var_language] : assignment_for_this_word_choice)
            {
                TermManager* tm = static_cast<TermManager*>(const_cast<void*>(var.context()));
                parikh::ParikhImage parikh_image_generator ((*var_language),tm);
                LenNode parikh_image = parikh_image_generator.compute_parikh_image();

                LenNode word_length_expr = LenNode(LenNodeType::PLUS, {});
                for (const auto& [transition, transition_var] : parikh_image_generator.trans)
                {
                    mata::Symbol transition_symbol = std::get<1>(transition);
                    if (transition_symbol == mata::nfa::EPSILON) continue;

                    word_length_expr.succ.push_back(transition_var);
                }

                LenNode lengths_of_var_words = LenNode(LenNodeType::EQ, {var, word_length_expr});

                lengths_of_solutions.succ.push_back(parikh_image);
                lengths_of_solutions.succ.push_back(lengths_of_var_words);
            }

            lengths_of_all_solutions.succ.push_back(lengths_of_solutions);
        }

        return std::make_optional(lengths_of_all_solutions);
    }

    LenNode convert_loop_representation_of_var_word_lengths_into_formula(const std::set<std::pair<int, int>>& loop_repr, const Term& var) {
        LenNode disjunction_across_all_loops (LenNodeType::OR, {});
        TermManager* tm = static_cast<TermManager*>(const_cast<void*>(var.context()));
        Term loop_rep_var = tm->mk_var(core::types::kStringSortId,term_to_string(var) + "_loop_rep");

        for (const auto& [stem_size, loop_size] : loop_repr)
        {
            LenNode repeated_loop_length (LenNodeType::TIMES, {loop_size, loop_rep_var});
            LenNode word_length (LenNodeType::PLUS, {repeated_loop_length, stem_size});
            LenNode length (LenNodeType::EQ, {word_length, var});

            if (loop_repr.size() == 1) {
                return length;
            }

            disjunction_across_all_loops.succ.push_back(length);
        }

        return disjunction_across_all_loops;
    }

    LenNode try_making_rhs_longer_than_lhs(const std::vector<Meta>& not_contains_predicates, const std::unordered_map<Term, std::shared_ptr<Nfa>>& aut_assignment) {
        std::set<Term> used_variables;

        for (Meta not_contains : not_contains_predicates)
        {

            auto haystack_vars = not_contains.get_haystack();
            auto needle_vars = not_contains.get_needle();

            used_variables.insert(haystack_vars.begin(), haystack_vars.end());
            used_variables.insert(needle_vars.begin(), needle_vars.end());
        }

        LenNode variable_lengths_are_correct (LenNodeType::TRUE, {});
        if (0) { 
            variable_lengths_are_correct.type = LenNodeType::AND;

            for (const Term& used_var : used_variables)
            {
                std::shared_ptr<Nfa> var_automaton = aut_assignment.at(used_var);

                std::set<std::pair<int, int>> lengths_of_words_in_var_lang = mata::applications::strings::get_word_lengths(*var_automaton);
                LenNode formula_describing_word_lengths = convert_loop_representation_of_var_word_lengths_into_formula(lengths_of_words_in_var_lang, used_var);
                variable_lengths_are_correct.succ.push_back(formula_describing_word_lengths);
            }
        }

        LenNode all_predicates_have_rhs_longer_than_lhs (LenNodeType::AND, {});
        for (const Meta& not_contains : not_contains_predicates)
        {
            LenNode rhs_minus_lhs_lengths (LenNodeType::PLUS, {});

            for (const Term& rhs_var : not_contains.get_needle())
            {
                rhs_minus_lhs_lengths.succ.push_back(rhs_var);
            }

            for (const Term& lhs_var : not_contains.get_haystack())
            {
                LenNode minus_lhs_var (LenNodeType::MINUS, {lhs_var});
                rhs_minus_lhs_lengths.succ.push_back(minus_lhs_var);
            }

            LenNode rhs_is_longer_than_lhs (LenNodeType::LT, {0, rhs_minus_lhs_lengths});
            all_predicates_have_rhs_longer_than_lhs.succ.push_back(rhs_is_longer_than_lhs);
        }

        LenNode result (LenNodeType::AND, {variable_lengths_are_correct, all_predicates_have_rhs_longer_than_lhs});
        return result;
    }

    std::pair<LenNode, LenNodePrecision> get_lia_for_not_contains(const Formula& formula, const std::unordered_map<Term, std::shared_ptr<Nfa>>& var_assignment, bool use_tag_proc,  std::shared_ptr<TermManager> tm) {
        if (formula.get_metas().empty())
        {
            return { LenNode(LenNodeType::TRUE), LenNodePrecision::PRECISE };
        }
        if(!tm)
        {
            Term first_var = var_assignment.begin()->first; 
            tm = std::shared_ptr<TermManager>(static_cast<TermManager*>(const_cast<void*>(first_var.context())));
        }

        FormulaPreprocessor prep_handler{formula, var_assignment, {}, {}, tm.get(),nullptr};

        prep_handler.propagate_eps();

        bool is_not_contains_obviously_false = !prep_handler.replace_not_contains();
        bool is_not_contains_syntactically_false = prep_handler.can_unify_not_contains();

        if (is_not_contains_obviously_false || is_not_contains_syntactically_false)
        {
            return { LenNode(LenNodeType::FALSE), LenNodePrecision::PRECISE };
        }

        std::unordered_map<Term, std::shared_ptr<Nfa>> actual_var_assignment = prep_handler.get_aut_assignment();
        Meta not_contains_with_literals = formula.get_metas().at(0);

        bool can_construct_lia = true;

        { 
            std::optional<LenNode> heuristic_solution = try_solving_notcontains_with_finite_rhs({not_contains_with_literals}, actual_var_assignment);
            if (heuristic_solution.has_value())
            {
                return { heuristic_solution.value(), LenNodePrecision::PRECISE };
            }
        }

        if(!use_tag_proc)
        {
            return { LenNode(LenNodeType::FALSE), LenNodePrecision::UNDERAPPROX };
        }

        if (formula.get_metas().size() > 1)
        {

            can_construct_lia = false;
        }

        std::map<Term, Term> literal_table;
        std::unordered_map<Term, std::shared_ptr<Nfa>> workspace_aut_assignment = actual_var_assignment;
        Meta not_contains = replace_literals_in_predicate(not_contains_with_literals, literal_table, workspace_aut_assignment);

        const std::set<Term> vars = not_contains.get_set_all_args();
        if (can_construct_lia)
        {
            for (const Term& var : vars)
            {
                if (!is_flat(workspace_aut_assignment, var))
                {
                    can_construct_lia = false;
                    break;
                };
            }
        }

        if (!can_construct_lia)
        {

            LenNode rhs_is_longer_than_lhs = try_making_rhs_longer_than_lhs({not_contains}, workspace_aut_assignment);
            return { rhs_is_longer_than_lhs, LenNodePrecision::UNDERAPPROX }; 
        }

        for (auto it = workspace_aut_assignment.begin(); it != workspace_aut_assignment.end(); it++) {
            Nfa reduced_nfa = mata::nfa::reduce(*it->second);
            Nfa reduced_dfa = mata::nfa::determinize(reduced_nfa);
            it->second = std::make_shared<Nfa>(reduced_dfa);
        }

        ca::TagDiseqGen tag_automaton_generator(not_contains, workspace_aut_assignment);

        ca::TagAut tag_automaton = tag_automaton_generator.construct_tag_aut();
        std::set<AtomicSymbol> atomic_symbols = tag_automaton.gather_used_symbols();

        size_t num_of_states_in_row = tag_automaton_generator.get_aut_matrix().get_number_of_states_in_row();
        assert(!var_assignment.empty());
        parikh::ParikhImageNotContTag not_contains_generator(tag_automaton,
                                                             atomic_symbols,
                                                             num_of_states_in_row,
                                                            tm.get());

        LenNode not_contains_formula = not_contains_generator.get_not_cont_formula(not_contains);

        return { not_contains_formula, LenNodePrecision::PRECISE };
    }

}