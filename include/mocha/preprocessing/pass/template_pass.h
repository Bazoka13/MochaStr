#pragma once

#include <string_view>
#include <vector>

#include "mocha/api/term.h"
#include "mocha/preprocessing/assertions.h"
#include "mocha/preprocessing/rewriter/rewrite_context.h"
#include "core/term/term_impl.h"

namespace mocha::preprocessing::pass {

/**
 * @brief Base class for preprocessing passes.
 *
 * This class serves as a template for implementing custom preprocessing passes.
 * To create a new pass:
 * 1. Derive from this class
 * 2. Override the name() method to return a unique pass identifier
 * 3. Override the apply() method to implement the pass logic
 *
 * Example:
 * @code
 * class MyCustomPass final : public TemplatePass {
 * public:
 *     [[nodiscard]] std::string_view name() const override {
 *         return "my_custom_pass";
 *     }
 *
 *     void apply(Assertions& assertions) override {
 *         // Implement pass logic here (mutate assertions in place)
 *     };
 * };
 * @endcode
 */
class TemplatePass {
public:
    virtual ~TemplatePass() = default;

    /**
     * @brief Returns the unique name identifier for this pass.
     * @return A string view containing the pass name.
     */
    [[nodiscard]] virtual std::string_view name() const = 0;

    /**
     * @brief Applies the pass transformation to the given assertions.
     * @param assertions The assertions container to mutate in place.
     */
    virtual void apply(Assertions& assertions) = 0;
};

} // namespace mocha::preprocessing::pass
