#include "stabilization_checker.h"

#include "mocha/theories/strings/string_constraint.h"
#include "mocha/theories/strings/mata_wrapper.h"
#include "theories/strings/inclusion_graph.h"
#include "mocha/theories/strings/string_utils.h"
#include "utils/trace/trace.h"
#include "theories/strings/base/parikh_image.h"

#include "theories/strings/base/counter_automaton.h"
#include "theories/strings/base/ca_str.h"
#include "theories/strings/base/preprocessor.h"

#include <vector>
#include <queue>
#include <utility>
#include <algorithm>
#include <functional>
#include <ranges>
#include <numeric> 

using namespace mata;
using namespace mata::nfa;
using namespace mata::nft;
using namespace mata::applications::strings;
using namespace mata::nfa::algorithms;
using namespace mata::nft::algorithms;

using TermManager = mocha::core::term::TermManager;
namespace mocha::theories::strings
{
    int stabilization_checker::preprocess(bool underapprox)
    {
        std::set<Term> conv_vars = ch_.get_string_vars_in_conversions();

        FormulaPreprocessor preprocessor{cm_->metas, term_to_nfa_, init_len_vars_, conv_vars, term_manager_.get(),alphabet_};

        

        if(preprocessor.can_unify_not_contains())
        {
            return 20;
        }

        preprocessor.propagate_eps();
        preprocessor.propagate_variables();
        preprocessor.remove_trivial();

        if(preprocessor.contains_unsat_eqs_or_diseqs())
        {
            return 20;
        }

        preprocessor.replace_not_contains();
        preprocessor.reduce_disequalities();  
        if (underapprox)
        {
            preprocessor.underapprox_languages();
        }
        preprocessor.propagate_eps();

        preprocessor.refine_languages();
        preprocessor.refine_languages();
        preprocessor.propagate_variables();
        preprocessor.propagate_eps();

        preprocessor.propagate_variables();
        preprocessor.propagate_eps();
        preprocessor.infer_alignment();
        preprocessor.remove_regular();

        if(underapprox)
        {
            preprocessor.underapprox_languages();
            preprocessor.skip_len_sat(); 
            preprocessor.remove_regular();
            preprocessor.skip_len_sat(); 
        }

        preprocessor.propagate_variables();
        preprocessor.refine_languages();
        preprocessor.reduce_disequalities();
        preprocessor.remove_trivial();
        preprocessor.merge_transducers();
        if(preprocessor.has_unsat_transducers())
        {
            return 20;
        }
        preprocessor.propagate_variables();
        preprocessor.remove_regular();
        preprocessor.propagate_variables();
        preprocessor.propagate_variables();
        preprocessor.remove_regular();
        preprocessor.conversions_validity(ch_.get_conversions());
        preprocessor.simplify_not_contains_to_equations();

        if(!preprocessor.replace_not_contains() || preprocessor.can_unify_not_contains())
        {
            return 20;
        }
        if(preprocessor.contains_unsat_eqs_or_diseqs())
        {
            return 20;
        }
        preprocessor.reduce_automata();

        metas = preprocessor.get_formula().get_metas();
        Formula tmp;
        for(auto meta:metas.get_metas())
        {
            if(meta.is_notcontains())this->not_contains.add_meta(meta);
            else tmp.add_meta(meta);
        }

        metas = tmp;
        this->term_to_nfa_ = preprocessor.get_aut_assignment();

        this->init_len_vars_ = preprocessor.get_len_vars();
        this->preprocessing_len_formula = preprocessor.get_len_formula();
        for(const auto& meta:metas.get_metas())
        {
            if(meta.is_eq())
            {
                Nfa left = create_empty_string_nfa(),right = create_empty_string_nfa();
                for(const auto& t:meta.get_left_side())
                {
                    Nfa t_n = *term_to_nfa_[t];
                    left = concatenate(left, t_n);
                }
                for(const auto& t:meta.get_right_side())
                {
                    Nfa t_n = *term_to_nfa_[t];
                    right = concatenate(right, t_n);
                }
                auto tmp = intersection(left, right).trim();
                if(tmp.is_lang_empty())
                {
                    return 20;
                }
            }
            if(meta.is_transducer())
            {
                if(meta.get_transducer_ptr()->is_lang_empty())
                {
                    return 20;
                }
                if(meta.get_input().size()==1){
                    if(term_is_variable(meta.get_input()[0]) && term_to_nfa_.find(meta.get_input()[0])!=term_to_nfa_.end()){
                        auto nfa = this->term_to_nfa_[meta.get_input()[0]];
                        if(meta.get_transducer_ptr()->apply(*nfa).is_lang_empty())
                        {
                            return 20;
                        }
                    }
                }
            }
        }

        return 10;
    }

    void stabilization_checker::init_ca_diseq(const Meta& diseq)
    {
        this->disequations.add_meta(diseq);
        for (const Term& var : diseq.get_vars())
        {
            this->init_len_vars_.insert(var);
        }
    }

    void stabilization_checker::init_computation()
    {
        Formula equations_and_transducers;
        bool some_diseq_handled_by_ca = false;
        bool has_transducers = false;
        std::vector<Meta> disequalities_to_replace;
        this->input_contains_disequations = false;
        for (auto meta : metas.get_metas())
        {
            if (meta.is_eq())
            {
                equations_and_transducers.add_meta(meta);
            } else if (meta.is_diseq())
            {
                this->input_contains_disequations = true;
                if (this->m_ca_constr || this->m_postpone_diseqs_stabilization)
                {
                    init_ca_diseq(meta);
                } else
                {
                    disequalities_to_replace.push_back(meta);
                }
            } else if (meta.is_transducer())
            {
                if(meta.get_output().size()==1){
                    int cnt = 0;
                    Term output_var = meta.get_output()[0];
                    bool skip = true;
                    for(auto j:metas.get_metas())
                    {
                        if(j.is_eq()||j.is_diseq())
                        {
                            for(Term t:j.get_vars())
                            {
                                if(t==output_var){
                                    skip = false;
                                    break;
                                }
                            }
                        }else if (meta.is_transducer())
                        {
                            auto tmp = meta.get_input();
                            for(const auto& t:tmp)
                            {
                                if(t==output_var){
                                    skip = false;
                                    break;
                                }
                            }
                            tmp = meta.get_output();
                            for(const auto& t:tmp)
                            {
                                if(t==output_var){
                                    cnt+=1;
                                }
                            }
                            if(cnt>1)
                            {
                                skip = false;
                                break;
                            }
                        }
                    }
                    if(skip)continue;
                }
                has_transducers = true;
                equations_and_transducers.add_meta(meta);
            } else
            {
                throw std::runtime_error("Unsupported constraint in the decision procedure:\n" + meta.to_string(true));
            }
        }

        solving_state init_solving_state;
        init_solving_state.length_sensitive_vars = this->init_len_vars_;
        init_solving_state.aut_ass = this->term_to_nfa_;
        for (const auto& subs : init_substitution_map)
        {
            init_solving_state.aut_ass.erase(subs.first);
        }
        init_solving_state.substitution_map = std::move(this->init_substitution_map);
        init_solving_state.postponed_disequations = this->disequations;
        init_solving_state.conversions = this->ch_.get_conversions();
        init_solving_state.alphabet_ = alphabet_;

        for (const Meta& diseq : disequalities_to_replace)
        {
            for (const Meta& eq_from_diseq : init_solving_state.replace_disequality(diseq))
            {
                equations_and_transducers.add_meta(eq_from_diseq);
            }
        }

        if (has_transducers && this->not_contains.get_metas().size() > 0)
        {
            throw std::runtime_error("Transducers cannot be used with counter automata solving"); 
        }
        for(Meta nt : this->not_contains.get_metas())
        {
            for(Term var : nt.get_vars())
            {
                this->init_len_vars_.insert(var);
            }
        }

        set_initial_variables(equations_and_transducers,init_solving_state);
        if (!equations_and_transducers.get_metas().empty())
        {
            InclusionGraph incl_graph = build_inclusion_graph(equations_and_transducers,false);
            for (const Node &node : incl_graph.get_nodes())
            {
                Meta node_pred = node.get_real_meta();
                if (node_pred.is_eq())
                {
                    init_solving_state.inclusions.insert(node_pred);
                } else
                {
                    if (incl_graph.is_on_cycle(node))
                    {
                        throw std::runtime_error("We cannot handle non-chain free constraints with transducers");
                    }
                    init_solving_state.transducers.insert(node_pred);
                }

                if (!incl_graph.is_on_cycle(node))
                {
                    init_solving_state.metas_not_on_cycle.insert(node_pred);
                }

                init_solving_state.metas_to_process.push_back(node_pred);
            }
        }
        init_solving_state.flatten_substition_map();
        push_to_worklist(std::move(init_solving_state), true);

    }

    void stabilization_checker::set_initial_variables(const Formula& f, const solving_state& state)
    {

        initial_variables = f.get_vars();
        for (const auto& [var,_aut] : state.aut_ass)
        {
            initial_variables.insert(var);
        }
        for (const auto& var : state.length_sensitive_vars)
        {
            initial_variables.insert(var);
        }
        for (const conversion_constraint& conv_string_var : ch_.get_conversions())
        {
            initial_variables.insert(conv_string_var.str);
        }
        for (const auto& conv : state.conversions)
        {
            initial_variables.insert(conv.str);
        }
        for (const auto& incl : inclusions_from_preprocessing)
        {
            for (const auto& var : incl.get_vars())
            {
                initial_variables.insert(var);
            }
        }

        
    }
    std::pair<int,bool> stabilization_checker::check_len(core::theories::theory_conflict& out_conflict,std::function<int(bool)> check_lens){

        bool len_checks_enabled = check_lens != nullptr &&
                                  !ch_.are_there_any_conversions() &&

                                  not_contains.get_metas().empty() &&
                                  (!this->m_postpone_diseqs_stabilization || !this->input_contains_disequations);;
        bool some_skipped = false;
        while (!is_worklist_empty())
        {
            if (should_abort_check())
            {
                return {30, some_skipped};
            }
            solving_state element_to_process = pop_from_worklist();

            if (len_checks_enabled &&
                !element_to_process.metas_to_process.empty() &&
                element_to_process.transducers.empty() &&
                element_to_process.has_siblings)
                {
                this->solution = element_to_process;
                auto lens_sat = check_lens(true);
                if (lens_sat == 20) {
                    some_skipped = true;
                    continue;
                }
            }
            if (element_to_process.metas_to_process.empty())
            {
                if (this->m_postpone_diseqs_stabilization && !element_to_process.postponed_disequations.get_metas().empty())
                {

                    this->solution = element_to_process;
                    auto tmp = get_lengths();
                    int underapprox_sat = check_lens(false);
                    if (underapprox_sat == 20) {
                        if (element_to_process.preprocess_disequations_for_unsat() == 20) {
                            continue;
                        }
                        element_to_process.translate_postponed_disequations_to_equations();
                    } else if (underapprox_sat == 10) {
                        solution = std::move(element_to_process);
                        return { 10, false };
                    } else
                    {
                        element_to_process.translate_postponed_disequations_to_equations();
                    }
                    push_to_worklist(element_to_process, true);
                    continue;
                }

                solution = std::move(element_to_process);
                return { 10, some_skipped };
            }

            Meta meta_to_process = element_to_process.metas_to_process.front();
            element_to_process.metas_to_process.pop_front();

            if (meta_to_process.is_eq())
            {
                process_inclusion(meta_to_process, element_to_process);
            } else
            {
                assert(meta_to_process.is_transducer());
                process_transducer(meta_to_process, element_to_process);
            }
        }
        return {20, some_skipped};
    }

    int stabilization_checker::check(core::theories::theory_conflict& out_conflict)
    {
        start_check_timer();
        auto check_lens_with_precision = [this]() {
            auto [lengths, precision] = get_lengths();
            lengths = LenNode{LenNodeType::AND, {context_length_formula, lengths}};
            auto lens_info = build_length_context(lengths);
            int is_lengths_sat = this->lm_->check_len_sat(lens_info);
            return std::pair<int, LenNodePrecision>(is_lengths_sat, precision);
        };
        auto check_lens = [this,&check_lens_with_precision](bool add_to_block) {
            auto [lengths, precision] = get_lengths();
            lengths = LenNode{LenNodeType::AND, {context_length_formula, lengths}};
            auto lens_info = build_length_context(lengths);
            int is_lengths_sat = this->lm_->check_len_sat(lens_info);
            return is_lengths_sat;
        };
        auto res=  check_len(out_conflict, check_lens).first;
        return res;
    }

    void stabilization_checker::process_inclusion(const Meta& inclusion_to_process, solving_state& solving_state_)
    {

        bool is_inclusion_to_process_on_cycle = solving_state_.is_meta_on_cycle(inclusion_to_process);

        const auto &left_side_vars = inclusion_to_process.get_left_side();
        const auto &right_side_vars = inclusion_to_process.get_right_side();
        if (right_side_vars.empty() || left_side_vars.empty())
        {
             auto const non_empty_side_vars = right_side_vars.empty() ?
                                                    inclusion_to_process.get_left_set()
                                                    : inclusion_to_process.get_right_set();
            bool non_empty_side_contains_empty_word = true;
            for (const auto &var : non_empty_side_vars)
            {
                if (contains_epsilon(var, solving_state_.aut_ass))
                {
                    solving_state_.substitution_map[var] = {};
                    solving_state_.aut_ass.erase(var);
                } else
                {
                    non_empty_side_contains_empty_word = false;
                    break;
                }
            }
            if (!non_empty_side_contains_empty_word)
            {
                return;
            }

            solving_state_.remove_meta(inclusion_to_process);
            if (right_side_vars.empty())
            {

                solving_state_.push_dependent_metas(non_empty_side_vars, is_inclusion_to_process_on_cycle);
            }
            solving_state_.substitute_vars(non_empty_side_vars);
            solving_state_.remove_vars(non_empty_side_vars, initial_variables);

            solving_state_.push_non_simple_transducers_to_processing();
            push_to_worklist(std::move(solving_state_), is_inclusion_to_process_on_cycle);
            return;
        }

        
        auto [left_side_automata, left_side_division] = solving_state_.get_automata_and_division_of_concatenation(left_side_vars, false);

        

        

        

        assert(left_side_division.size() == left_side_vars.size()); 
        assert(left_side_automata.size() == left_side_division.size()); 

        auto [right_side_automata, right_side_division] = solving_state_.get_automata_and_division_of_concatenation(right_side_vars, true);

        

        

        

        assert(right_side_automata.size() == right_side_division.size()); 

        if (!solving_state_.contains_length_var(right_side_vars))
        {
            assert(right_side_automata.size() == 1); 
            if (is_inclusion_to_process_on_cycle 
                && is_included(get_automaton_concat(left_side_vars,solving_state_.aut_ass, alphabet_), *right_side_automata[0]))
                {
                push_to_worklist(std::move(solving_state_), false);
                return;
            }
        }

        solving_state_.remove_meta(inclusion_to_process);

        auto noodles = mata::applications::strings::seg_nfa::noodlify_for_equation(left_side_automata,right_side_automata,false, {{"reduce", "forward"}});

        bool more_than_one_noodle = noodles.size() > 1;
        for (const auto &noodle : noodles)
        {
            solving_state new_element = solving_state_;

            std::vector<std::vector<Term>> left_side_vars_to_new_vars(left_side_vars.size());
            std::vector<std::vector<Term>> right_side_divisions_to_new_vars(right_side_division.size());
            for (unsigned i = 0; i < noodle.size(); ++i) {
                Term new_var = new_element.add_fresh_var(
                                                term_manager_,
                                                noodle[i].first, 
                                                std::string("align_") + std::to_string(noodlification_no),
                                                 new_element.length_sensitive_vars.find(left_side_vars[noodle[i].second[0]])!=new_element.length_sensitive_vars.end()
                                                    || new_element.contains_length_var(right_side_division[noodle[i].second[1]]),
                                                true);
                left_side_vars_to_new_vars[noodle[i].second[0]].push_back(new_var);
                right_side_divisions_to_new_vars[noodle[i].second[1]].push_back(new_var);
            }
            std::vector<Meta> right_side_inclusions = create_inclusions(right_side_divisions_to_new_vars, right_side_division);
            std::set<Term> newly_substituted_vars_from_right = new_element.process_substituting_inclusions_from_right(right_side_inclusions, is_inclusion_to_process_on_cycle);
            std::vector<Meta> left_side_inclusions = create_inclusions(left_side_division, left_side_vars_to_new_vars);
            std::set<Term> newly_substituted_vars_from_left = new_element.process_substituting_inclusions_from_left(left_side_inclusions, is_inclusion_to_process_on_cycle);
            new_element.remove_vars(newly_substituted_vars_from_right, initial_variables); 
            new_element.remove_vars(newly_substituted_vars_from_left, initial_variables); 
            new_element.has_siblings = more_than_one_noodle;
            push_to_worklist(std::move(new_element), is_inclusion_to_process_on_cycle);
        }

        ++noodlification_no; 

    }

    
    void stabilization_checker::process_transducer(const Meta& transducer_to_process, solving_state& solving_state_)
    {

        assert(!solving_state_.is_meta_on_cycle(transducer_to_process));

        solving_state_.remove_meta(transducer_to_process);

        const std::vector<Term>& input_vars = transducer_to_process.get_input();
        const std::vector<Term>& output_vars = transducer_to_process.get_output();

        

        

        
        utils::mstring literal;
        bool one_side_is_literal = false;
        bool input_is_literal = false;
        mata::nft::Level level_of_literal_side;
        if (is_concatenation_of_literals(input_vars, literal))
        {
            input_is_literal = true;
            one_side_is_literal = true;
            level_of_literal_side = 0;
        } else if (is_concatenation_of_literals(output_vars, literal))
        {
            input_is_literal = false;
            one_side_is_literal = true;
            level_of_literal_side = 1;
        } else
        {
            one_side_is_literal = false;
        }

        if (one_side_is_literal)
        {

            mata::nfa::Nfa application_to_literal = transducer_to_process.get_transducer()->apply(literal.data(), level_of_literal_side).to_nfa_move();
            application_to_literal = mata::nfa::reduce(mata::nfa::remove_epsilon(application_to_literal.trim()));

            if (application_to_literal.is_lang_empty())
            {

                return;
            }

            const std::vector<Term>& non_literal_side = input_is_literal ? output_vars : input_vars;

            if (non_literal_side.empty())
            {

                if (application_to_literal.is_in_lang(mata::Word{})) {

                    push_to_worklist(std::move(solving_state_), false);
                }
                return;
            }

            Meta new_inclusion = input_is_literal ? Meta(meta_type::equality,{non_literal_side, {}},-1) : Meta(meta_type::equality,{{}, non_literal_side},-1);
            if (!mata::applications::strings::is_lang_eps(application_to_literal))
            {

                Term fresh_var = solving_state_.add_fresh_var(term_manager_,std::make_shared<mata::nfa::Nfa>(application_to_literal), std::string("literalsideapp_") + std::to_string(noodlification_no), false, true);
                if (input_is_literal)
                {
                    new_inclusion.set_right_side({fresh_var});
                } else
                {
                    new_inclusion.set_left_side({fresh_var});
                }
            }
            solving_state_.add_meta(new_inclusion, false);
            solving_state_.push_front_unique(new_inclusion);
            push_to_worklist(std::move(solving_state_), false);
            return;
        }

        auto [input_vars_automata, input_vars_divisions] = solving_state_.get_automata_and_division_of_concatenation(input_vars, true);
        assert(input_vars_automata.size() == input_vars_divisions.size());

        

        

        

        

        if (input_vars_automata.size() == 1 && !solving_state_.contains_length_var(input_vars)) {
            Nfa application_to_input_automaton = transducer_to_process.get_transducer()->apply(*input_vars_automata[0], 0).to_nfa_move();
            application_to_input_automaton = mata::nfa::reduce(mata::nfa::remove_epsilon(application_to_input_automaton.trim()));

            if (application_to_input_automaton.is_lang_empty())
            {

                return;
            }

            Term fresh_var = solving_state_.add_fresh_var(term_manager_,std::make_shared<mata::nfa::Nfa>(application_to_input_automaton), std::string("onevarapp_") + std::to_string(noodlification_no), false, true);

            solving_state_.add_transducer(transducer_to_process.get_transducer_ptr(), input_vars, {fresh_var}, false);

            Meta new_inclusion = Meta(meta_type::equality,{output_vars, {fresh_var}},-1);
            solving_state_.add_meta(new_inclusion, false);
            solving_state_.push_front_unique(new_inclusion); 
            push_to_worklist(std::move(solving_state_), false);
            return;
        }

        auto [output_vars_automata, output_vars_divisions] = solving_state_.get_automata_and_division_of_concatenation(output_vars, false);
        assert(output_vars_automata.size() == output_vars_divisions.size());
        assert(output_vars_divisions.size() == output_vars.size());

        std::vector<mata::applications::strings::seg_nfa::TransducerNoodle> noodles = mata::applications::strings::seg_nfa::noodlify_for_transducer(transducer_to_process.get_transducer_ptr(), input_vars_automata, output_vars_automata, true, true);
        for (const auto& noodle : noodles)
        {

            

            

            

            

            solving_state new_element = solving_state_;

            std::vector<std::vector<Term>> input_vars_to_new_input_vars(input_vars_divisions.size());
            std::vector<std::vector<Term>> output_vars_to_new_output_vars(output_vars.size());
            for (unsigned i = 0; i < noodle.size(); ++i) {

                Term new_input_var = new_element.add_fresh_var(
                                                            term_manager_,
                                                            noodle[i].input_aut, 
                                                            std::string("input_") + std::to_string(noodlification_no),
                                                            new_element.contains_length_var(input_vars_divisions[noodle[i].input_index]),
                                                            true
                                                        ); 
                input_vars_to_new_input_vars[noodle[i].input_index].push_back(new_input_var);

                Term new_output_var = new_element.add_fresh_var(
                                                            term_manager_,
                                                            noodle[i].output_aut, 
                                                            std::string("output_") + std::to_string(noodlification_no),

                                                            new_element.contains_length_var(input_vars_divisions[noodle[i].input_index])
                                                                || new_element.length_sensitive_vars.find(output_vars[noodle[i].output_index])!=new_element.length_sensitive_vars.end(),
                                                            true
                                                        ); 
                output_vars_to_new_output_vars[noodle[i].output_index].push_back(new_output_var);

                Meta new_trans = new_element.add_transducer(noodle[i].transducer, {new_input_var}, {new_output_var}, false);

            }

            std::vector<Meta> input_inclusions = create_inclusions(input_vars_to_new_input_vars, input_vars_divisions);
            std::set<Term> newly_substituted_vars_from_right = new_element.process_substituting_inclusions_from_right(input_inclusions, false);

            std::vector<Meta> output_inclusions = create_inclusions(output_vars_divisions, output_vars_to_new_output_vars);
            std::set<Term> newly_substituted_vars_from_left = new_element.process_substituting_inclusions_from_left(output_inclusions, false);

            new_element.remove_vars(newly_substituted_vars_from_right, initial_variables);
            new_element.remove_vars(newly_substituted_vars_from_left, initial_variables);

            push_to_worklist(std::move(new_element), false);
        }
        ++noodlification_no;
    }

    LenNode stabilization_checker::get_formula_for_transducers()
    {
        LenNode result(LenNodeType::AND);

        length_vars_with_transducers = {};
        code_subst_vars_handled_by_parikh = {};
        transducers_with_parikh_information = {};

        

        

        std::map<Term, std::vector<Meta>> output_var_to_its_transducers;
        std::set<Term> length_input_vars;
        for (auto trans_iter = solution.transducers.begin(); trans_iter != solution.transducers.end();) {

            assert(trans_iter->get_input().size() == 1);
            assert(trans_iter->get_output().size() == 1);

            Term input_var = trans_iter->get_input()[0];
            Term output_var = trans_iter->get_output()[0];

            if (solution.length_sensitive_vars.find(input_var)!=solution.length_sensitive_vars.end()) {
                assert(solution.length_sensitive_vars.find(output_var)!=solution.length_sensitive_vars.end());
                output_var_to_its_transducers[output_var].push_back(*trans_iter);
                length_input_vars.insert(input_var);

                trans_iter = solution.transducers.erase(trans_iter);
            } else
            {
                ++trans_iter;
            }
        }

        

        
        std::function<std::pair<mata::nft::Nft,std::vector<Term>>(Term)> get_composed_trans_with_tapes;
        get_composed_trans_with_tapes = [&output_var_to_its_transducers, &get_composed_trans_with_tapes, this](Term output_var) {

            mata::nft::Nft final_trans{*this->solution.aut_ass.at(output_var)};
            std::vector<Term> vars_on_tapes{output_var};

            if (output_var_to_its_transducers.find(output_var)!=output_var_to_its_transducers.end()) {
                const auto& transducers = output_var_to_its_transducers.at(output_var);
                for (std::vector<Meta>::size_type i = 0; i < transducers.size(); ++i) {

                    mata::nft::Nft invert_trans = mata::nft::invert_levels(*transducers[i].get_transducer()); 

                    auto [input_trans, vars_on_tapes_of_input_trans] = get_composed_trans_with_tapes(transducers[i].get_input()[0]);
                    assert(!vars_on_tapes_of_input_trans.empty() && vars_on_tapes_of_input_trans[0] == transducers[i].get_input()[0]);

                    mata::nft::Nft composed_input = mata::nft::compose(invert_trans, input_trans, 1, 0, false, mata::nft::JumpMode::NoJump).trim();
                    assert(!composed_input.contains_jump_transitions());
                    assert(composed_input.num_of_states() > 0);

                    
                    final_trans = mata::nft::compose(final_trans, composed_input, 0, 0, false, mata::nft::JumpMode::NoJump).trim();
                    assert(!final_trans.contains_jump_transitions());
                    assert(final_trans.num_of_states() > 0);

                    
                    vars_on_tapes.insert(vars_on_tapes.end(), vars_on_tapes_of_input_trans.begin(), vars_on_tapes_of_input_trans.end());
                }
            }
            return std::make_pair(final_trans, vars_on_tapes);
        };

        
        for (const auto& [output_var,transducers] : output_var_to_its_transducers | std::views::filter([&length_input_vars](const auto& item){ return !length_input_vars.contains(item.first); })) {

            
            auto [combined_transducer, vars_on_tapes] = get_composed_trans_with_tapes(output_var);
            assert(combined_transducer.levels.num_of_levels == vars_on_tapes.size());

            

            

            
            std::set<mata::nft::Level> levels_of_code_subst_vars;
            std::set<Term> code_subst_vars = ch_.get_code_subst_vars();
            for (size_t i = 0; i < vars_on_tapes.size(); ++i) {
                const Term& var = vars_on_tapes[i];
                length_vars_with_transducers.insert(var);
                if (code_subst_vars.find(var)!=code_subst_vars.end()) {
                    code_subst_vars_handled_by_parikh.insert(var);
                    levels_of_code_subst_vars.insert(i);
                }
                if (ch_.get_int_subst_vars().find(var)!=ch_.get_int_subst_vars().end()
                     || ch_.get_real_subst_vars().find(var)!=ch_.get_real_subst_vars().end()) {

                    throw std::runtime_error("Integer/real conversions with transducers are not supported yet");
                }
            }

            

            const mata::Symbol ONE_LETTER_SYMBOL = utils::max_char() + 2;
            mata::nft::Nft one_symbol_transducer = combined_transducer.get_one_letter_aut(levels_of_code_subst_vars, ONE_LETTER_SYMBOL);

            mata::nft::StateRenaming state_renaming; 

            auto combine_state_renamings = [](mata::nft::StateRenaming& sr_l, const mata::nft::StateRenaming& sr_r) {
                for (auto it = sr_l.begin(); it != sr_l.end(); ) {
                    if (sr_r.find(it->second)==sr_r.end()) {
                        it = sr_l.erase(it);
                    } else
                    {
                        it->second = sr_r.at(it->second);
                        ++it;
                    }
                }
            };

            

            

            

            one_symbol_transducer = mata::nft::reduce(mata::nft::remove_epsilon(one_symbol_transducer).trim()).trim();

            parikh::ParikhImageTransducer parikh_transducer{one_symbol_transducer, vars_on_tapes, code_subst_vars,term_manager_.get()};
            LenNode parikh_of_transducer = parikh_transducer.compute_parikh_image();
            result.succ.push_back(parikh_of_transducer); 

            for (const Term& var : vars_on_tapes)
            {
                if (code_subst_vars.find(var)!=code_subst_vars.end()) {
                    if (parikh_transducer.tape_var_used_symbols.find(var) == parikh_transducer.tape_var_used_symbols.end()) {

                        
                        result.succ.emplace_back(LenNodeType::EQ, std::vector<LenNode>{ch_.code_version_of(var),-1});
                    } else
                    {

                        

                        

                        
                        LenNode non_char_case(LenNodeType::AND, { {LenNodeType::NEQ, std::vector<LenNode>{var, 1}}, {LenNodeType::EQ, std::vector<LenNode>{ch_.code_version_of(var),-1}} });

                        
                        LenNode char_case(LenNodeType::AND, { {LenNodeType::EQ, std::vector<LenNode>{var, 1}},  });

                        

                        for (mata::Symbol s : parikh_transducer.get_tape_var_used_symbols().at(var))
                        {
                            if (s==utils::max_char()+1) {

                                
                                throw std::runtime_error("We cannot handle dummy symbols in tocode conversions with transducers");
                            }

                            Term num_of_s_in_var = parikh_transducer.get_tape_var_for_symbol_mapping(var, s);

                            LenNode num_of_s_in_var_is_one{ LenNodeType::NEQ, std::vector<LenNode>{num_of_s_in_var, 1} };

                            LenNode code_version_is_equal_to_s(LenNodeType::EQ, {ch_.code_version_of(var), s});

                            
                            char_case.succ.push_back({LenNodeType::OR, {num_of_s_in_var_is_one, code_version_is_equal_to_s}});
                        }

                        result.succ.emplace_back(LenNodeType::OR, std::vector<LenNode>{
                            non_char_case,
                            char_case
                        });
                    }
                }
            }
        }

        return result;
    }

    LenNode stabilization_checker::get_formula_for_len_vars()
    {
        LenNode result(LenNodeType::AND);

        for (Term len_var : solution.length_sensitive_vars)
        {
            if (length_vars_with_transducers.find(len_var)==length_vars_with_transducers.end()) {
                result.succ.push_back(solution.get_lengths(len_var));
            }
        }
        return result;
    }
    std::pair<LenNode, LenNodePrecision> stabilization_checker::get_formula_for_not_contains() {
        Formula proj_not_cont {};
        auto proj_concat = [&](std::vector<Term> con) -> std::vector<Term> {
            std::vector<Term> ret {};
            for(Term bt : con)
            {
                std::vector<Term> subst = this->solution.get_substituted_vars(bt);
                ret.insert(ret.end(), subst.begin(), subst.end());
            }
            return ret;
        };

        

        for(Meta not_cont : this->not_contains.get_metas())
        {
            auto h = not_cont.get_haystack();
            auto n = not_cont.get_needle();
            h = proj_concat(h);
            n = proj_concat(n);
            proj_not_cont.add_meta(meta_type::notcontains,{h,n},-1);
        }
        auto res=  ca::get_lia_for_not_contains(proj_not_cont, this->solution.aut_ass, true,term_manager_);

        return res;
    }

    LenNode stabilization_checker::get_formula_for_ca_diseqs()
    {

        Formula proj_diseqs = this->solution.postponed_disequations;
        return ca::get_lia_for_disequations(proj_diseqs, this->solution.aut_ass);

        

        

        

        

        

        

        

        
    }

    std::pair<LenNode, LenNodePrecision> stabilization_checker::get_lengths() {
        LenNodePrecision precision = LenNodePrecision::PRECISE;
        if (solution.length_sensitive_vars.empty() && this->not_contains.get_metas().empty()
                && this->solution.postponed_disequations.get_metas().empty())
                {
            return {LenNode(LenNodeType::TRUE), precision};
        }

        ch_.initialize_solution(solution,alphabet_);

        std::vector<LenNode> conjuncts(solution.disequations_len_formula_conjuncts.begin(), solution.disequations_len_formula_conjuncts.end());

        conjuncts.push_back(this->preprocessing_len_formula);
        conjuncts.push_back(get_formula_for_transducers());
        conjuncts.push_back(get_formula_for_len_vars());

        auto [conversion_formula, conversion_precision] = ch_.get_formula_encoding_conversions(code_subst_vars_handled_by_parikh);
        conjuncts.push_back(conversion_formula);
        precision = get_resulting_precision_for_conjunction(precision, conversion_precision);

        
        if(this->m_ca_constr)
        {
            conjuncts.push_back(get_formula_for_ca_diseqs());
        }
        if (!solution.postponed_disequations.get_metas().empty())
        {
            conjuncts.push_back(solution.get_disequations_underapprox_length_formula());

            

            precision = get_resulting_precision_for_conjunction(precision, LenNodePrecision::UNDERAPPROX);
        }
        auto [not_cont_formula, not_cont_precicions] = get_formula_for_not_contains();
        conjuncts.push_back(not_cont_formula);
        precision = get_resulting_precision_for_conjunction(precision, not_cont_precicions);

        LenNode result(LenNodeType::AND, conjuncts);
        return {result, precision};
    }

}
