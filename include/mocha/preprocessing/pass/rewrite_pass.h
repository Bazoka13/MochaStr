#pragma once

#include <memory>

#include "mocha/preprocessing/pass/template_pass.h"
#include "mocha/preprocessing/rewriter/th_rewriter.h"

namespace mocha::preprocessing::pass {

/**
 * @brief Pass that applies core rewrite rules.
 *
 * This pass applies the core rewrite rules to simplify terms.
 */
class RewritePass final : public TemplatePass {
public:
    explicit RewritePass(rewriter::ThRewriter& rewriter) : rewriter_(rewriter) {}

    [[nodiscard]] std::string_view name() const override;

    void apply(Assertions& assertions) override;

private:
    rewriter::ThRewriter& rewriter_;                                    
};

/**
 * @brief Factory function to create a RewritePass.
 * @return A unique pointer to the created pass.
 */
std::unique_ptr<TemplatePass> make_rewrite_pass(rewriter::ThRewriter& th_rewriter);

} // namespace mocha::preprocessing::pass
