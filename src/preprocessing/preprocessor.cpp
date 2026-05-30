#include "mocha/preprocessing/preprocessor.h"

#include "mocha/preprocessing/pass/function_substitution_pass.h"
#include "mocha/preprocessing/pass/propagate_internal_pass.h"
#include "mocha/preprocessing/pass/propagate_assertion_pass.h"
#include "mocha/preprocessing/pass/rewrite_pass.h"
#include "mocha/preprocessing/pass/remove_pass.h"
#include "mocha/preprocessing/pass/propagate_pass.h"
#include "utils/trace/trace.h"

#include <memory>
#include <utility>
#include <vector>

namespace mocha::preprocessing {

Preprocessor::Preprocessor(std::shared_ptr<TermManager> term_manager)
    : context_(&rewriter::RewriteContext::instance()), term_manager_(term_manager) {}

Preprocessor::Preprocessor(rewriter::RewriteOptions options, std::shared_ptr<TermManager> term_manager)
    : context_(&rewriter::RewriteContext::instance(options)), term_manager_(term_manager) {}

rewriter::RewriteContext& Preprocessor::context() {
    if (!context_) {
        context_ = &rewriter::RewriteContext::instance();
    }
    return *context_;
}

const rewriter::RewriteContext& Preprocessor::context() const {
    if (!context_) {
        return rewriter::RewriteContext::instance();
    }
    return *context_;
}


void Preprocessor::register_pass(std::unique_ptr<PreprocessPass> pass) {
    passes_.push_back(std::move(pass));
}

void Preprocessor::register_theory_rewriter(std::string name, std::unique_ptr<theories::rewriting::TheoryRewriter> rewriter) {
    theory_rewriters_[std::move(name)] = std::move(rewriter);
}

theories::rewriting::TheoryRewriter* Preprocessor::get_theory_rewriter(std::string_view name) const {
    auto it = theory_rewriters_.find(std::string(name));
    if (it == theory_rewriters_.end()) {
        return nullptr;
    }
    return it->second.get();
}

void Preprocessor::set_function_definitions(FunctionDefinitionMap functions) {
    function_definitions_ = std::move(functions);
}

void Preprocessor::only_remove(Assertions& assertions){
    auto propagate_internal_pass = make_propagate_internal_pass();
    utils::Trace("preprocess") << "Running pass: " << propagate_internal_pass->name() << "\n";
    // propagate_internal_pass->apply(assertions);

    auto remove_pass = make_remove_pass();
    utils::Trace("preprocess") << "Running pass: " << remove_pass->name() << "\n";
    remove_pass->apply(assertions);
}

void Preprocessor::only_rewrite(Assertions& assertions){
    auto propagate_internal_pass = make_propagate_internal_pass();
    utils::Trace("preprocess") << "Running pass: " << propagate_internal_pass->name() << "\n";
    // propagate_internal_pass->apply(assertions);
    auto th_rewriter = rewriter::ThRewriter(context_->options(), term_manager_.get(), context_);
    auto rewrite_pass = make_rewrite_pass(th_rewriter);
    utils::Trace("preprocess") << "Running pass: " << rewrite_pass->name() << "\n";
    rewrite_pass->apply(assertions);
}

void Preprocessor::only_propagate(Assertions& assertions){
    auto propagate_assertion_pass = make_propagate_assertion_pass();
    utils::Trace("preprocess") << "Running pass: " << propagate_assertion_pass->name() << "\n";
    propagate_assertion_pass->apply(assertions);
}


void Preprocessor::preprocess_assertions(Assertions& assertions,bool propagate_only_eq,bool remove_enable) {
    utils::Trace("preprocess") << "Starting preprocessing of " << assertions.size() << " assertions."
                               << "\n";

    // Function substitution pass
    if (!function_definitions_.empty() && passes_.empty()) {
        auto func_pass = make_function_subst_pass(function_definitions_);
        utils::Trace("preprocess") << "Running pass: " << func_pass->name() << "\n";
        func_pass->apply(assertions);
    }
    // Rewrite pass
    auto th_rewriter = rewriter::ThRewriter(context_->options(), term_manager_.get(), context_);
    // utils::Trace("preprocess") << term_manager_->node(assertions[0]).children[0]<<"\n";
    //and-elimination
    for(std::size_t i = 0; i < assertions.size(); ++i){
        Term original_term = assertions[i];
        std::vector<Term> empty_children;
        if(term_kind(original_term) == Kind::OR){
            th_rewriter.flatten_associative(original_term, empty_children);
            Term or_term = term_manager_->mk_or(empty_children);
            assertions.replace(i, or_term);
            continue;
        }
        if(term_kind(original_term) == Kind::AND){
            th_rewriter.flatten_associative(original_term, empty_children);
            if(!empty_children.empty()){
                assertions.remove(i);
                for(const Term& child : empty_children){
                    assertions.push(child);
                }
                --i;
            }
        }
    }
    // for(auto i:assertions.view()){
    //     std::cout<<term_to_string(i)<<"\n";  
    // }
    // exit(-1);

    //todo: add check for non-incremental solving
    assertions.remove_duplicates();

    //print
    

    auto rewrite_pass = make_rewrite_pass(th_rewriter);
    utils::Trace("preprocess") << "Running pass: " << rewrite_pass->name() << "\n";
    if(!propagate_only_eq)
        rewrite_pass->apply(assertions);

    

    auto propagate_internal_pass = make_propagate_internal_pass();
    utils::Trace("preprocess") << "Running pass: " << propagate_internal_pass->name() << "\n";
    propagate_internal_pass->apply(assertions);



    // for(const auto& term : assertions.view()) {
    //     utils::Trace("preprocess") << term_to_string(term) << "\n";
    // }
    auto remove_pass = make_remove_pass();
    if(remove_enable){
    utils::Trace("preprocess") << "Running pass: " << remove_pass->name() << "\n";
    // if(!propagate_only_eq)
    remove_pass->apply(assertions);
    }
    // for(const auto& term : assertions.view()) {
    //     utils::Trace("preprocess") << term_to_string(term) << "\n";
    // }
    
    for(auto i:assertions.view()){
        if(i==term_manager_->kFalse()){
            assertions.markConflict();
            break;
        }   
    }
    assertions.remove_duplicates();
    assertions.remove_true();
    // }
    
    auto propagate_pass = make_propagate_pass(false, propagate_only_eq);
    utils::Trace("preprocess") << "Running pass: " << propagate_pass->name() << "\n";
    

    while(true){
        assertions.set_changed(false);
        propagate_pass->apply(assertions);
        // if(!propagate_only_eq)
        // for(auto i:assertions.view()){
        //     std::cout<<term_to_string(i)<<"\n";
        // }
        // std::cout<<"-------\n";

        rewrite_pass->apply(assertions);
        // for(auto i:assertions.view()){
        //     std::cout<<term_to_string(i)<<"\n";
        // }
        // std::cout<<"-------\n";
        
        for(auto i:assertions.view()){
            // std::cout<<term_to_string(i)<<" "<<(i==term_manager_->kFalse())<<"\n";
            if(i==term_manager_->kFalse()){
                assertions.markConflict();
                break;
            }   
        }
        // std::cout<<"-------\n";
        assertions.remove_duplicates();
        assertions.remove_true();
        if(!assertions.is_changed()) break;
        
    }
    
    
    for(std::size_t i = 0; i < assertions.size(); ++i){
        Term original_term = assertions[i];
        std::vector<Term> empty_children;
        if(term_kind(original_term) == Kind::OR){
            th_rewriter.flatten_associative(original_term, empty_children);
            Term or_term = term_manager_->mk_or(empty_children);
            assertions.replace(i, or_term);
            continue;
        }
        if(term_kind(original_term) == Kind::AND){
            th_rewriter.flatten_associative(original_term, empty_children);
            if(!empty_children.empty()){
                assertions.remove(i);
                for(const Term& child : empty_children){
                    assertions.push(child);
                }
                --i;
            }
        }
    }
    
    rewrite_pass->apply(assertions);
    
   
    propagate_internal_pass->apply(assertions);
    propagate_internal_pass->apply(assertions);
    propagate_internal_pass->apply(assertions);
    
    // exit(0);
    

    for(std::size_t i = 0; i < assertions.size(); ++i){
        Term original_term = assertions[i];
        std::vector<Term> empty_children;
        if(term_kind(original_term) == Kind::OR){
            th_rewriter.flatten_associative(original_term, empty_children);
            Term or_term = term_manager_->mk_or(empty_children);
            assertions.replace(i, or_term);
            continue;
        }
        if(term_kind(original_term) == Kind::AND){
            th_rewriter.flatten_associative(original_term, empty_children);
            if(!empty_children.empty()){
                assertions.remove(i);
                for(const Term& child : empty_children){
                    assertions.push(child);
                }
                --i;
            }
        }
    }
    rewrite_pass->apply(assertions);
    if(remove_enable){
        remove_pass->apply(assertions);
    }
    assertions.remove_duplicates();
    assertions.remove_true();
    // for(const auto& term : assertions.view()) {
    //     utils::Trace("preprocess") << term_to_string(term) << "\n";
    // }

    utils::Trace("preprocess") << "Completed preprocessing of assertions."
                               << "\n";
}
void Preprocessor::run_propagate_var(Assertions& assertions) {
    auto propagate_pass = make_propagate_pass(true,false);
    
    utils::Trace("preprocess") << "Running pass: " << propagate_pass->name() << "\n";
    propagate_pass->apply(assertions);
    assertions.remove_duplicates();
    assertions.remove_true();
}

std::unique_ptr<PreprocessPass> make_function_subst_pass(FunctionDefinitionMap functions) {
    return pass::make_function_substitution_pass(std::move(functions));
}

std::unique_ptr<PreprocessPass> make_rewrite_pass(rewriter::ThRewriter& th_rewriter) {
    return pass::make_rewrite_pass(th_rewriter);
}

std::unique_ptr<PreprocessPass> make_propagate_internal_pass() {
    return pass::make_propagate_internal_pass();
}

std::unique_ptr<PreprocessPass> make_propagate_assertion_pass() {
    return pass::make_propagate_assertion_pass();
}

std::unique_ptr<PreprocessPass> make_remove_pass() {
    return pass::make_remove_pass();
}

std::unique_ptr<PreprocessPass> make_propagate_pass(bool var_to_var,bool only_eq) {
    return pass::make_propagate_pass(var_to_var,only_eq);
}

} // namespace mocha::preprocessing
