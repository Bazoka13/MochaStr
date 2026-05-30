#pragma once

#include <memory>

#include "mocha/preprocessing/function_definition.h"
#include "mocha/preprocessing/pass/template_pass.h"

namespace mocha::preprocessing::pass {
    

/**
 * @brief Pass that performs function substitution.
 *
 * This pass expands calls to user-defined functions by substituting
 * the function body with the actual arguments.
 */
class FunctionSubstitutionPass final : public TemplatePass {
public:
    /**
     * @brief Constructs a FunctionSubstitutionPass with the given function definitions.
     * @param functions Map of function names to their definitions.
     */
    explicit FunctionSubstitutionPass(FunctionDefinitionMap functions);

    [[nodiscard]] std::string_view name() const override;

    void apply(Assertions& assertions) override;

private:
    FunctionDefinitionMap functions_;
};

/**
 * @brief Factory function to create a FunctionSubstitutionPass.
 * @param functions Map of function names to their definitions.
 * @return A unique pointer to the created pass.
 */
std::unique_ptr<TemplatePass> make_function_substitution_pass(FunctionDefinitionMap functions);

} // namespace mocha::preprocessing::pass
