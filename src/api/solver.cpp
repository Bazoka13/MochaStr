#include "mocha/api/solver.h"


#include <algorithm>
#include <memory>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>
#include <iostream>

#include "cadical.hpp"
#include "core/sat/cdclt_solver.h"
#include "core/sat/cnf_container.h"
#include "core/state/state_manager.h"
#include "core/term/term_impl.h"
#include "core/types/type_system.h"
#include "core/theories/theory_interface.h"
#include "mocha/core/options/option_manager.h"
#include "mocha/core/constants.h"
#include "mocha/preprocessing/preprocessor.h"
#include "mocha/preprocessing/function_definition.h"
#include "mocha/utils/parsing.h"
#include "mocha/utils/mstring.h"
#include "mocha/api/term.h"
#include "utils/logging/jsonl_logger.h"
#include "utils/logging/profiling.h"
#include "utils/trace/trace.h"

#include "theories/strings/string_theory_solver.h"
#include "theories/arith/arith_solver.h"



namespace mocha {

namespace {

using mocha::core::constants::kTrueLiteral;
using mocha::core::constants::kFalseLiteral;
using mocha::core::constants::kBoolSort;
constexpr std::string_view kPreprocessOption = "solver.preprocess";

using Kind = mocha::Kind;
using Sort = mocha::Sort;
using TermManager = core::term::TermManager;
using TermNode = core::term::TermNode;
using Clause = std::vector<int>; // maybe need to change later
using Literal = int;    // maybe need to change later

bool parse_placeholder_index(std::string_view symbol, std::size_t& index) {
    constexpr std::string_view kPrefix = "__dfun_";
    if (!symbol.starts_with(kPrefix)) {
        return false;
    }
    auto separator = symbol.rfind('_');
    if (separator == std::string_view::npos || separator + 1 >= symbol.size()) {
        return false;
    }
    auto suffix = symbol.substr(separator + 1);
    auto value_opt = mocha::utils::parsing::parse_unsigned<std::size_t>(suffix);
    if (!value_opt || *value_opt == 0) {
        return false;
    }
    index = *value_opt - 1;
    return true;
}

std::vector<mocha::TermId> collect_placeholder_ids(mocha::Term body, std::size_t param_count) {
    std::vector<mocha::TermId> placeholders(param_count, mocha::kInvalidTermId);
    if (!body.valid() || param_count == 0) {
        return placeholders;
    }

    std::vector<mocha::Term> stack;
    stack.push_back(body);
    std::unordered_set<mocha::TermId> visited;

    while (!stack.empty()) {
        auto current = stack.back();
        stack.pop_back();
        if (!visited.insert(current.id()).second) {
            continue;
        }
        auto view = mocha::describe_term(current);
        if (view.kind == Kind::Symbol) {
            std::size_t idx = 0;
            if (parse_placeholder_index(view.symbol, idx) && idx < param_count) {
                auto& slot = placeholders[idx];
                if (slot == mocha::kInvalidTermId) {
                    slot = current.id();
                }
            }
            continue;
        }
        if (!mocha::kind_is_application(view.kind)) {
            continue;
        }
        for (const auto& child : view.children) {
            if (child.valid()) {
                stack.push_back(child);
            }
        }
    }

    return placeholders;
}

} // namespace

class Solver::Impl {
public:
    Impl() : 
        sort_manager_(std::make_unique<core::types::SortManager>()),
        symbol_table_(std::make_unique<core::types::SymbolTable>()),
        term_manager_(std::make_shared<TermManager>(symbol_table_.get())) {
        options_.register_bool(std::string(kPreprocessOption), true);
        term_manager_->set_sort_manager(sort_manager_.get());
        term_manager_->set_symbol_table(symbol_table_.get());
        
        // todo: here we only register predefined symbols for string theory here, need to generalize later
        predefined_symbols_["re.all"] = Kind::RE_ALL;
        predefined_symbols_["re.none"] = Kind::RE_NONE;
        predefined_symbols_["re.allchar"] = Kind::RE_ALLCHAR;

        // cadical_solver_ = std::make_unique<CaDiCaL::Solver>();
        // cadical_solver_->set("walk", 0);
        // cadical_solver_->set("lucky", 0);
        // cadical_solver_->set("ilb", 0);
        // cadical_solver_->set("ilbassumptions", 0);
        // cadical_solver_->set("score", 0);
        // // Initialize theory propagator
        // theory_propagator_ = std::make_unique<core::theories::theory_propagator>(cadical_solver_.get(),term_manager_);
        
        // auto string_solver = theories::strings::make_string_theory_solver();
        // string_solver->set_term_manager(term_manager_);
        // theory_propagator_->register_theory(std::move(string_solver));

        // auto arith_solver = theories::arith::make_arith_theory_solver();
        // arith_solver->set_term_manager(term_manager_);
        // theory_propagator_->register_theory(std::move(arith_solver));

        // cdclt_solver_ = std::make_unique<core::sat::cdclt_solver>(cadical_solver_.get(),theory_propagator_.get(),term_manager_);
        
        // cnf_container_ = std::make_unique<core::sat::cnf_container>(cdclt_solver_.get(),term_manager_.get());
        
        // theory_propagator_->register_cnf_container(cnf_container_.get());
    }
    bool is_predef_symbol(std::string_view name) const {
        return predefined_symbols_.find(std::string(name)) != predefined_symbols_.end();
    }

    // make_symbol: interns a symbol node and returns a Term handle.
    Term make_symbol(std::string_view name, const Sort& sort = Sort()) {
        std::string name_str{name};
        core::types::SortId sort_id = core::types::kInvalidSortId;
        if (sort.valid()) {
            sort_id = sort_manager_->intern(sort);
        }
        utils::logging::log_event("term", {{"op", "symbol"}, {"name", name_str}});
        if(is_predef_symbol(name)){
            return make_application(name,{},false,predefined_symbols_.at(std::string(name)));
        }
        return term_manager_->make_symbol(std::move(name_str), sort_id);
    }

    // make_literal: constructs a literal term with the provided textual payload.
    Term make_literal(std::string_view literal, const Sort& literal_sort) {
        auto sort_id = sort_manager_->intern(literal_sort);

        bool bool_value = false;
        if (sort_id == core::types::kBoolSortId) {
            if (literal == kTrueLiteral) {
                bool_value = true;
            } else if (literal == kFalseLiteral) {
                bool_value = false;
            } else {
                throw std::invalid_argument("Boolean literals must be 'true' or 'false'");
            }
        }

        utils::mstring string_value;
        std::string literal_str{literal};
        if (sort_id == core::types::kStringSortId) {
            string_value = utils::mstring::decode(literal);
            literal_str = string_value.encode();
        }

        utils::logging::log_event("term",
                                  {{"op", "literal"},
                                   {"value", literal_str},
                                   {"sort", literal_sort.symbol()}});
        return term_manager_->make_literal(
            std::move(literal_str), sort_id, bool_value, std::move(string_value));
    }

    // make_application: builds an application node and records it in the arena/hashcons.
    Term make_application(std::string_view op,
                          const std::vector<Term>& args,
                          bool commutative,
                          Kind hint = Kind::Apply) {
        std::vector<TermId> children;
        children.reserve(args.size());
        for (const auto& arg : args) {
            if (!arg.valid()) {
                throw std::invalid_argument("Attempted to build an application with an invalid term id");
            }
            children.push_back(arg.id());
        }

        Kind effective_hint = hint;
        if (effective_hint == Kind::Apply && op == "-" && children.size() == 1) {
            effective_hint = Kind::NEG;
        }
        
        // Convert to string only once
        std::string op_str{op};
        utils::logging::log_event("term",
                                  {{"op", op_str},
                                   {"commutative", commutative ? "true" : "false"},
                                   {"arity", std::to_string(children.size())}});
        return term_manager_->make_application(
            std::move(op_str), std::move(children), commutative, effective_hint);
    }

    // make_true: convenience helper for the Boolean true literal.
    Term make_true() {
        return make_symbol(kTrueLiteral, Sort(std::string(kBoolSort)));
    }
    // make_false: convenience helper for the Boolean false literal.
    Term make_false() {
        return make_symbol(kFalseLiteral, Sort(std::string(kBoolSort)));
    }

    // declare_fun: registers a function symbol with its domain/range sorts.
    void declare_fun(std::string_view name,
                     const std::vector<Sort>& domain_sorts,
                     const Sort& range_sort) {
        if (name.empty()) {
            throw std::invalid_argument("Cannot declare a symbol without a name");
        }

        std::vector<core::types::SortId> domain;
        domain.reserve(domain_sorts.size());
        for (const auto& sort_name : domain_sorts) {
            domain.push_back(sort_manager_->intern(sort_name));
        }
        auto range = sort_manager_->intern(range_sort);
        
        // Create string once for both symbol table and logging
        std::string name_str{name};
        if (!symbol_table_->declare(name_str, std::move(domain), range)) {
            throw std::invalid_argument("Symbol '" + name_str + "' already declared");
        }
        // todo: may should be modified in the future
        if(domain.empty()) {      
            variables_[term_manager_->make_symbol(name_str,range).id()] = true;
        }
        // utils::Trace("preprocess") << "Declared function: " << variables_.back() << "\n";
        utils::logging::log_event("solver",
                                  {{"event", "declare_fun"},
                                   {"name", std::move(name_str)},
                                   {"arity", std::to_string(domain_sorts.size())}});
    }

    // Reuses declare_fun with an empty domain to register constants.
    void declare_const(std::string_view name, const Sort& sort) {
        static const std::vector<Sort> kEmptyDomain;
        declare_fun(name, kEmptyDomain, sort);
    }

    void set_option(std::string_view name, bool value) {
        // options_.set_bool(name, value);
    }

    // declare_sort: exposes new sort constructors to the SMT environment.
    void declare_sort(std::string_view name, std::size_t arity) {
        std::string name_str{name};
        sort_manager_->declare_sort(name_str, arity);
        utils::logging::log_event("solver",
                                  {{"event", "declare_sort"},
                                   {"name", std::move(name_str)},
                                   {"arity", std::to_string(arity)}});
    }

    // set_info: tracks solver metadata (like :source or :status) for diagnostics.
    void set_info(std::string_view key, std::string_view value) {
        if (key.empty()) {
            throw std::invalid_argument("set-info requires a keyword");
        }
        std::string key_str{key};
        std::string value_str{value};
        metadata_[key_str] = value_str;
        utils::logging::log_event("solver",
                                  {{"event", "set_info"},
                                   {"key", std::move(key_str)},
                                   {"value", std::move(value_str)}});
    }

    // define_fun: records a macro definition that expands during parsing.
    void define_fun(std::string_view name,
                    const std::vector<FunctionParameter>& params,
                    const Sort& return_sort,
                    Term body) {
        if (name.empty()) {
            throw std::invalid_argument("define-fun requires a function name");
        }
        std::string name_str{name};
        DefinedFunction def;
        def.params = params;
        def.return_sort = return_sort;
        def.body = body;
        def.placeholders = collect_placeholder_ids(body, params.size());
        defined_functions_[name_str] = std::move(def);
        utils::logging::log_event("solver",
                                  {{"event", "define_fun"},
                                   {"name", std::move(name_str)},
                                   {"params", std::to_string(params.size())}});
    }

    void get_value(const std::vector<Term>& /*terms*/) {
        // Placeholder until model queries are implemented.
    }

    // configure: applies runtime configuration such as strategy and seed.
    void configure(const SolverConfig& cfg) {
        config_ = cfg;
        utils::logging::log_event("solver",
                                  {{"event", "configure"},
                                   {"strategy", cfg.strategy_name},
                                   {"logging", cfg.enable_logging ? "true" : "false"},
                                   {"seed", std::to_string(cfg.seed)}});
    }

    // assert_term: pushes a term onto the assertion stack and logs the event.
    void assert_term(Term term) {
        MOCHA_PROFILE_THIS_FUNCTION();
        if (!term.valid()) {
            throw std::invalid_argument("Cannot assert an invalid term");
        }
        assertions_.push(term);
        original_assertions_.push(term);
    }

    // push: increments the solver decision level and snapshots mutable state.
    void push() {
        MOCHA_PROFILE_THIS_FUNCTION();
        state_.push();
        term_manager_->push();
        sort_manager_->push();
        symbol_table_->push();
        
        // Push CDCL solver state
        // cdclt_solver_->push();
        // theory_propagator_->push();
        
        utils::logging::log_event("solver",
                                  {{"event", "push"}, {"level", std::to_string(current_level())}});
    }

    // pop: backtracks n levels, restoring state and logging the operation.
    void pop(std::size_t n) {
        MOCHA_PROFILE_THIS_FUNCTION();
        state_.pop(n);
        term_manager_->pop(n);
        sort_manager_->pop(n);
        symbol_table_->pop(n);
        
        // Pop CDCL solver state
        for (std::size_t i = 0; i < n; ++i) {
            // cdclt_solver_->pop();
            // theory_propagator_->pop();
        }
        
        utils::logging::log_event("solver",
                                  {{"event", "pop"},
                                   {"n", std::to_string(n)},
                                   {"level", std::to_string(current_level())}});
    }

    bool contain_length(Term term){
        if(term_is_int_literal(term)){
            return true;
        }
        if(term_is_variable(term)&&term_is_int(term)){
            return true;
        }
        if(term_kind(term)==Kind::STR_LENGTH){
            return true;
        }
        bool fl = false;
        for(const auto& c: term_children(term)){
            if(!contain_length(c)) return false;
            else fl = true;
        }
        return fl;
    }

    int randint(int n){
        return (rand() << 15 | rand()) % n;
    }

    // check_sat: uses CDCL(T) solver for satisfiability checking
    bool check_sat(bool& ignore_or) {
        MOCHA_PROFILE_THIS_FUNCTION();
        
        preprocess_assertions_in_place();

        

        preprocess_assertions_in_place();
        // std::cout<<"After preprocessing:\n";
        // for(auto i:assertions_.view()){
        //     std::cout<<term_to_string(i)<<"\n";
        // }
        // exit(-1);


        // preprocess_assertions_in_place();
        

        
        std::unordered_map<Term,std::pair<int,int>> mp;
        std::vector<Term> to_remove;

        auto update_bound = [&](Term term,int lo, int hi)-> bool{
            // std::cout<<"Updating bound for "<<term_to_string(term)<<": ["<<lo<<","<<hi<<"]\n";
            if(mp.find(term)==mp.end()){
                mp[term] = {lo,hi};
                return true;
            }
            if(lo>mp[term].second&&mp[term].first>hi){
                return false;
            }
            int new_lo = std::max(lo,mp[term].first);
            int new_hi = std::min(hi,mp[term].second);
            mp[term] = {new_lo,new_hi};
            return true;
        };

    
        for(auto i:assertions_.view()){
            if(term_kind(i)==Kind::NOT){
                if(term_kind(term_children(i)[0])==Kind::EQ){
                    auto eq_children = term_children(term_children(i)[0]);
                    // s = ""
                    if(term_is_string_literal(eq_children[1])&&term_string_value(eq_children[1]).empty()&&term_is_variable(eq_children[0])){
                        if(!update_bound(term_manager_->mk_str_length(eq_children[0]),1,INT_MAX)){
                            return false;
                        }
                    }
                    if(term_is_string_literal(eq_children[0])&&term_string_value(eq_children[0]).empty()&&term_is_variable(eq_children[1])){
                        if(!update_bound(term_manager_->mk_str_length(eq_children[1]),1,INT_MAX)){
                            return false;
                        }
                    }
                }
            }
            if(term_kind(i)==Kind::LT||term_kind(i)==Kind::LEQ||term_kind(i)==Kind::GT||term_kind(i)==Kind::GEQ||term_kind(i)==Kind::EQ){
                auto children = term_children(i);
                Term less = children[0];
                Term more = children[1];
                if(term_kind(i)==Kind::GEQ||term_kind(i)==Kind::GT){
                    std::swap(less,more);
                }
                if(term_is_int_literal(less)){
                    // if(term_kind(more)==Kind::STR_LENGTH&&term_is_variable(term_children(more)[0]))more = term_children(more)[0];
                    // std::cout<<"Found length constraint: "<<term_to_string(i)<<"\n";
                    int val = term_int_value(less);
                    if(term_kind(i)==Kind::LT||term_kind(i)==Kind::GT){
                        val+=1;
                    }
                    int mx = INT_MAX;
                    if(term_kind(i)==Kind::EQ){
                        mx = val;
                    }
                    if(term_kind(more)==Kind::STR_TO_INT){
                        to_remove.push_back(i);
                        continue;
                    }
                    if(!update_bound(more,val,mx)){
                        return false;
                    }
                }else if(term_is_int_literal(more)){
                    // if(term_kind(less)==Kind::STR_LENGTH&&term_is_variable(term_children(less)[0]))less = term_children(less)[0];
                    int val = term_int_value(more);
                    if(term_kind(i)==Kind::LT||term_kind(i)==Kind::GT){
                        val-=1;
                    }
                    int mn = 0;
                    if(term_kind(less)!=Kind::STR_LENGTH){
                        mn = INT16_MIN;
                    }
                    if(term_kind(less)==Kind::STR_TO_INT){
                        to_remove.push_back(i);
                        continue;
                    }
                    if(term_kind(i)==Kind::EQ){
                        mn = val;
                    }
                    if(!update_bound(less,mn,val)){
                        return false;
                    }
                }else{
                    to_remove.push_back(i);
                }
            }else to_remove.push_back(i);
        }

        // std::cout<<"After preprocessing:\n";
        

        for(auto [k,v]:mp){
            // if(term_kind(k)!=Kind::STR_LENGTH&&!term_is_variable(k))continue;
            if(v.first==v.second){
                Term str_len_k_eq_v = term_manager_->mk_eq(k,term_manager_->mk_int(v.first));
                to_remove.push_back(str_len_k_eq_v);
            }else{
                Term first_leq_str_len_k = term_manager_->mk_leq(term_manager_->mk_int(v.first),k);
                to_remove.push_back(first_leq_str_len_k);
                Term last_geq_str_len_k = term_manager_->mk_leq(k,term_manager_->mk_int(v.second));
                if(v.second!=INT_MAX){
                    to_remove.push_back(last_geq_str_len_k);
                }
            }
        }
        
        // for(auto i:to_remove){
        //     std::cout<<term_to_string(i)<<"\n";
        // }
        // exit(-1);

        if(to_remove.size()!=assertions_.size()){
            assertions_ = preprocessing::Assertions(to_remove);
            preprocess_assertions_in_place();
        }
        
        
        for (const auto& term : assertions_.view()) {
            theory_propagator_->build_axiom(term);    
        }
        // exit(0);
        std::vector<Term> tmp_ass{};
        for (auto term : assertions_.view()) {
            theory_propagator_->replace_axiom(term);
            tmp_ass.push_back(term);
        }
        assertions_ = preprocessing::Assertions(tmp_ass);
        // exit(-1);


        // std::cout<<"After preprocessing:\n";
        // for(auto i:assertions_.view()){
        //     std::cout<<term_to_string(i)<<"\n";
        // }
        // std::cout<<"=====\n";
        // exit(-1);


        for (const auto& term : assertions_.view()) {
            cnf_container_->convert_to_cnf(term,false,true);
            std::stack<Term> to_process;
            to_process.push(term);
            cnf_container_->add_edge(-1, abs(cnf_container_->get_or_create_literal(term,true)));
            cnf_container_->insert_assertion(cnf_container_->get_or_create_literal(term,true));
            while(!to_process.empty()){
                auto current = to_process.top();
                to_process.pop();
                auto children = term_children(current);
                if(children.empty()) continue;
                int lit = abs(cnf_container_->get_or_create_literal(current,true));
                cnf_container_->observe_literal(lit);
                for(const auto& i:children){
                    if(!cnf_container_->contains_literal(i)){
                        continue;
                    }
                    int son = cnf_container_->get_or_create_literal(i);
                    cnf_container_->add_edge(lit, son);
                    to_process.push(i);
                }
            }
        }
        for (const auto& clause : cnf_container_->data()) {
            cnf_container_->add_cnf_clause(clause);
        }
        for(const auto& t:cnf_container_->get_comp()){
            auto children = term_children(t);
            Term less = children[0];
            Term more = children[1];
            if(term_kind(t)==Kind::GEQ||term_kind(t)==Kind::GT){
                std::swap(less,more);
            }
            bool fl = false; Term non_num;
            int lo,hi;
            if(term_is_int_literal(less)&&!term_is_int_literal(more)){
                lo = term_int_value(less);
                hi = INT_MAX;
                fl = true;
                non_num = more;
            }else if(term_is_int_literal(more)&&!term_is_int_literal(less)){
                lo = INT_MIN;
                hi = term_int_value(more);
                fl = true;
                non_num = less;
            }
            int lit = cnf_container_->get_or_create_literal(t);
            if(fl){
                for(const auto& t2:cnf_container_->get_comp()){
                    auto children2 = term_children(t2);
                    Term less2 = children2[0];
                    Term more2 = children2[1];
                    if(term_kind(t2)==Kind::GEQ||term_kind(t2)==Kind::GT){
                        std::swap(less2,more2);
                    }
                    int lit2 = cnf_container_->get_or_create_literal(t2);
                    if(term_is_int_literal(less2)&&more2==non_num){
                        
                        if(term_int_value(less2)>hi){
                            // std::cout<<term_to_string(t)<< " "<<term_to_string(t2)<<"\n";
                            // std::cout<<lit<<" "<<lit2<<"\n";
                            cnf_container_->add_cnf_clause({-lit,-lit2});
                        }
                        if(term_int_value(less2)<=lo){
                            cnf_container_->add_cnf_clause({-lit,lit2});
                        }
                    }else if(term_is_int_literal(more2)&&less2==non_num){
                        if(term_int_value(more2)<lo){
                            // std::cout<<term_to_string(t)<< " "<<term_to_string(t2)<<"\n";
                            // std::cout<<lit<<" "<<lit2<<"\n";
                            cnf_container_->add_cnf_clause({-lit,-lit2});
                        }
                        if(term_int_value(more2)>=hi){
                            cnf_container_->add_cnf_clause({-lit,lit2});
                        }
                    }
                }
            }
        }
        // exit(-1);
        
        // std::cout<<"After preprocessing:\n";
        // for(auto i:pre.view()){
        //     std::cout<<term_to_string(i)<<"\n";
        // }
        // std::cout<<"=====\n";
        // exit(0);

        auto result = cdclt_solver_->solve();
        

        last_result_ = (result == core::sat::cdclt_solver::result::sat);
        return last_result_;
    }

    bool check_core(){
        cadical_solver_ = std::make_unique<CaDiCaL::Solver>();
        cadical_solver_->set("walk", 0);
        cadical_solver_->set("lucky", 0);
        cadical_solver_->set("ilb", 0);
        cadical_solver_->set("ilbassumptions", 0);
        cadical_solver_->set("score", 0);
        // Initialize theory propagator
        theory_propagator_ = std::make_unique<core::theories::theory_propagator>(cadical_solver_.get(),term_manager_);
        
        auto string_solver = theories::strings::make_string_theory_solver();
        string_solver->set_term_manager(term_manager_);
        theory_propagator_->register_theory(std::move(string_solver));

        auto arith_solver = theories::arith::make_arith_theory_solver();
        arith_solver->set_term_manager(term_manager_);
        theory_propagator_->register_theory(std::move(arith_solver));

        cdclt_solver_ = std::make_unique<core::sat::cdclt_solver>(cadical_solver_.get(),theory_propagator_.get(),term_manager_);
        
        cnf_container_ = std::make_unique<core::sat::cnf_container>(cdclt_solver_.get(),term_manager_.get());
        
        theory_propagator_->register_cnf_container(cnf_container_.get());

        unsat_core_.clear();
        // cdclt_solver_->reset();
        cnf_clauses_.clear();   
        for (const auto& term : assertions_.view()) {
            theory_propagator_->build_axiom(term);    
        }
        std::vector<Term> tmp_ass{};
        for (auto term : assertions_.view()) {
            theory_propagator_->replace_axiom(term);
            tmp_ass.push_back(term);
        }
        assertions_ = preprocessing::Assertions(tmp_ass);

        for (const auto& term : assertions_.view()) {
            cnf_container_->convert_to_cnf(term,false,true);
            std::stack<Term> to_process;
            to_process.push(term);
            cnf_container_->add_edge(-1, abs(cnf_container_->get_or_create_literal(term,true)));
            cnf_container_->insert_assertion(cnf_container_->get_or_create_literal(term,true));
            while(!to_process.empty()){
                auto current = to_process.top();
                to_process.pop();
                auto children = term_children(current);
                if(children.empty()) continue;
                int lit = abs(cnf_container_->get_or_create_literal(current,true));
                cnf_container_->observe_literal(lit);

                for(const auto& i:children){
                    if(!cnf_container_->contains_literal(i)){
                        continue;
                    }
                    int son = cnf_container_->get_or_create_literal(i);
                    cnf_container_->add_edge(lit, son);
                    to_process.push(i);
                }
            }
        }
        for (const auto& clause : cnf_container_->data()) {
            cnf_container_->add_cnf_clause(clause);
        }

        auto result = cdclt_solver_->solve();
        return (result == core::sat::cdclt_solver::result::sat);
    }

    std::vector<mocha::Term> preprocess_current_assertions() {
        MOCHA_PROFILE_THIS_FUNCTION();
        preprocess_assertions_in_place();
        unsat_core_.clear();
        return assertions_.view();
    }

    // build_unsat_core: returns the ids recorded from the last evaluation pass.
    [[nodiscard]] std::vector<TermId> build_unsat_core() const {
        return unsat_core_;
    }

private:
    void preprocess_assertions_in_place() {
        MOCHA_PROFILE_THIS_FUNCTION();
        if (!options_.bool_value(kPreprocessOption)) {
            return;
        }
        auto functions = collect_function_definitions();
        preprocessing::Preprocessor preprocessor(term_manager_);
        preprocessor.set_function_definitions(std::move(functions));
        preprocessor.preprocess_assertions(assertions_);
        assertions_.check_for_contradictions();
        for(auto i:assertions_.view()){
            for(auto j:assertions_.view()){
                if(term_kind(i)==Kind::NOT&&term_children(i)[0]==j){
                    assertions_.markConflict();
                    return;
                }
            }
        }
    }

    std::vector<mocha::Term> snapshot_assertions() const {
        return assertions_.view();
    }

    preprocessing::FunctionDefinitionMap collect_function_definitions() const {
        preprocessing::FunctionDefinitionMap functions;
        for (const auto& [name, def] : defined_functions_) {
            if (!def.body.valid() || def.placeholders.size() != def.params.size()) {
                continue;
            }
            const bool complete =
                std::all_of(def.placeholders.begin(), def.placeholders.end(), [](TermId id) {
                    return id != mocha::kInvalidTermId;
                });
            if (!complete) {
                continue;
            }

            preprocessing::FunctionDefinition entry;
            entry.name = name;
            entry.body = def.body;
            entry.placeholders = def.placeholders;
            functions.emplace(entry.name, std::move(entry));
        }
        return functions;
    }

    void add_cnf_clause(const std::vector<int>& clause) {
        cdclt_solver_->add_clause(clause);
    }

    [[nodiscard]] std::size_t current_level() const noexcept { return state_.level(); }

    SolverConfig config_{};
    std::unique_ptr<core::types::SortManager> sort_manager_{};
    std::unique_ptr<core::types::SymbolTable> symbol_table_{};
    std::shared_ptr<TermManager> term_manager_{};
    core::state::StateManager state_{};
    std::unordered_map<TermId, bool> variables_{};
    std::unordered_map<std::string,Kind> predefined_symbols_;
    preprocessing::Assertions assertions_{};
    preprocessing::Assertions original_assertions_{};
    std::vector<TermId> unsat_core_{};
    std::vector<std::vector<int>> cnf_clauses_{};
    std::unordered_map<std::string, std::string> metadata_{};
    struct DefinedFunction {
        std::vector<FunctionParameter> params;
        Sort return_sort;
        Term body;
        std::vector<TermId> placeholders;
    };
    std::unordered_map<std::string, DefinedFunction> defined_functions_{};
    bool last_result_{true};
    core::options::OptionManager options_{};
    
    // CDCL(T) components
    std::unique_ptr<core::sat::cdclt_solver> cdclt_solver_;
    std::unique_ptr<core::theories::theory_propagator> theory_propagator_;
    std::unique_ptr<core::sat::cnf_container> cnf_container_;
    
    // Term <-> Literal mapping
    std::unordered_map<Term, int> term_to_literal_;  // Maps Term to SAT literal
    std::unordered_map<int, Term> literal_to_term_;  // Reverse mapping
    int next_literal_id_ = 1;  // Start from 1 (0 is invalid)
    std::unique_ptr<CaDiCaL::Solver> cadical_solver_{};
    
};

Solver::Solver() : pimpl_(std::make_unique<Impl>()) {}
Solver::~Solver() = default;
Solver::Solver(Solver&&) noexcept = default;
Solver& Solver::operator=(Solver&&) noexcept = default;

void Solver::configure(const SolverConfig& config) { pimpl_->configure(config); }
void Solver::push() { pimpl_->push(); }
void Solver::pop(std::size_t n) { pimpl_->pop(n); }
bool Solver::check_sat(bool& ignore_or) { return pimpl_->check_sat(ignore_or); }
std::vector<TermId> Solver::get_unsat_core() const { return pimpl_->build_unsat_core(); }
std::vector<Term> Solver::preprocess_current_assertions() {
    return pimpl_->preprocess_current_assertions();
}

Term Solver::make_symbol(std::string_view name, const Sort& sort) { 
    return pimpl_->make_symbol(name, sort); 
}
Term Solver::make_literal(std::string_view literal, const Sort& literal_sort) {
    return pimpl_->make_literal(literal, literal_sort);
}
Term Solver::make_application(std::string_view op,
                              const std::vector<Term>& args,
                              bool commutative,
                              Kind hint) {
    return pimpl_->make_application(op, args, commutative, hint);
}
Term Solver::make_true() { return pimpl_->make_true(); }
Term Solver::make_false() { return pimpl_->make_false(); }
void Solver::declare_fun(std::string_view name,
                         const std::vector<Sort>& domain_sorts,
                         const Sort& range_sort) {
    pimpl_->declare_fun(name, domain_sorts, range_sort);
}
void Solver::declare_const(std::string_view name, const Sort& sort) {
    pimpl_->declare_const(name, sort);
}
void Solver::declare_sort(std::string_view name, std::size_t arity) {
    pimpl_->declare_sort(name, arity);
}
void Solver::set_info(std::string_view key, std::string_view value) {
    pimpl_->set_info(key, value);
}
void Solver::define_fun(std::string_view name,
                        const std::vector<FunctionParameter>& params,
                        const Sort& return_sort,
                        Term body) {
    pimpl_->define_fun(name, params, return_sort, body);
}
void Solver::get_value(const std::vector<Term>& terms) { pimpl_->get_value(terms); }
void Solver::assert_term(Term term) { pimpl_->assert_term(term); }
void Solver::set_option(std::string_view name, bool value) { pimpl_->set_option(name, value); }

} // namespace mocha

