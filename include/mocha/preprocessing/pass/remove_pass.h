#pragma once

#include <memory>
#include <string_view>

#include "mocha/preprocessing/pass/template_pass.h"

namespace mocha::preprocessing::pass {

/**
 * @brief Pass that removes tautological equalities based on variable occurrence.
 *
 * The pass looks for equalities where one side is a variable that does not occur
 * outside the current top-level assertion. Such equalities are satisfiable by
 * assignment and can be removed safely in this solver's preprocessing model.
 */
class RemovePass final : public TemplatePass {
public:
    explicit RemovePass() = default;

    [[nodiscard]] std::string_view name() const override;

    void apply(Assertions& assertions) override;
};

/**
 * @brief Factory function to create a RemovePass.
 * @return A unique pointer to the created pass.
 */
std::unique_ptr<TemplatePass> make_remove_pass();

} // namespace mocha::preprocessing::pass
