#pragma once

#include <functional>
#include <memory>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

#include "mocha/api/term.h"
#include "mocha/preprocessing/assertions.h"
#include "mocha/preprocessing/function_definition.h"
#include "mocha/preprocessing/pass/template_pass.h"
#include "mocha/preprocessing/rewriter/rewrite_context.h"
#include "mocha/theories/rewriting/theory_rewriter.h"
#include "mocha/preprocessing/rewriter/th_rewriter.h"

namespace mocha::preprocessing {

// PreprocessPass is an alias for TemplatePass for backward compatibility.
// New passes should derive from pass::TemplatePass directly.
using PreprocessPass = pass::TemplatePass;

class Preprocessor {
public:
    explicit Preprocessor(std::shared_ptr<TermManager> term_manager = nullptr);
    explicit Preprocessor(rewriter::RewriteOptions options, std::shared_ptr<TermManager> term_manager = nullptr);

    void register_pass(std::unique_ptr<PreprocessPass> pass);
    void register_theory_rewriter(std::string name,
                                  std::unique_ptr<theories::rewriting::TheoryRewriter> rewriter);

    void preprocess_assertions(Assertions& assertions,bool propagate_only_eq = false,bool remove_enable = true);
    void only_rewrite(Assertions& assertions);
    void only_propagate(Assertions& assertions);
    void only_remove(Assertions& assertions);
    void run_propagate_var(Assertions& assertions);

    [[nodiscard]] rewriter::RewriteContext& context();
    [[nodiscard]] const rewriter::RewriteContext& context() const;

    [[nodiscard]] theories::rewriting::TheoryRewriter* get_theory_rewriter(std::string_view name) const;

    void set_function_definitions(FunctionDefinitionMap functions);

private:
    rewriter::RewriteContext* context_{nullptr};
    std::shared_ptr<TermManager> term_manager_{nullptr};
    
    //passes_ is unused now, maybe it will be useful later
    std::vector<std::unique_ptr<PreprocessPass>> passes_;
    std::unordered_map<std::string, std::unique_ptr<theories::rewriting::TheoryRewriter>> theory_rewriters_;
    FunctionDefinitionMap function_definitions_;
};

std::unique_ptr<PreprocessPass> make_function_subst_pass(FunctionDefinitionMap functions);
std::unique_ptr<PreprocessPass> make_rewrite_pass(rewriter::ThRewriter& th_rewriter);
std::unique_ptr<PreprocessPass> make_propagate_internal_pass();
std::unique_ptr<PreprocessPass> make_propagate_assertion_pass();
std::unique_ptr<PreprocessPass> make_remove_pass();
std::unique_ptr<PreprocessPass> make_propagate_pass(bool var_to_var = false,bool only_eq = false);

} // namespace mocha::preprocessing
