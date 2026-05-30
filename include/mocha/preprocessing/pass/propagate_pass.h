#pragma once

#include <memory>
#include <unordered_map>

#include "mocha/preprocessing/pass/template_pass.h"
#include "mocha/preprocessing/rewriter/rewrite_stack.h"

using TermBuilder = mocha::preprocessing::rewriter::TermBuilder;


namespace mocha::preprocessing::pass {

/**
 * @brief Pass that applies core rewrite rules.
 *
 * This pass applies the core rewrite rules to simplify terms.
 */
class PropagatePass final : public TemplatePass {
public:
    explicit PropagatePass() = default;

    [[nodiscard]] std::string_view name() const override;

    void apply(Assertions& assertions) override;

    void add_substitution(const Term& term,const Assertions& assertions);

    Term propagate(const Term& term,bool& replaced);

    bool only_var_to_var = false;
    bool only_eq = false;
    bool is_v_to_c = false;

private:

    std::unordered_map<Term, Term> substitution_map_;                                   
};

/**
 * @brief Factory function to create a PropagatePass.
 * @return A unique pointer to the created pass.
 */
std::unique_ptr<TemplatePass> make_propagate_pass(bool var_to_var=false,bool only_eq=false);

} // namespace mocha::preprocessing::pass
