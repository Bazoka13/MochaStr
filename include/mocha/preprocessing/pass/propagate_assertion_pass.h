#pragma once

#include <memory>
#include <string_view>
#include <unordered_map>
#include <unordered_set>

#include "mocha/preprocessing/pass/template_pass.h"

namespace mocha::preprocessing::pass {

/**
 * @brief Pass that PropagateAssertions
 *
 * The pass uses the current str.contains to propagate assertions. For example, if we have an assertion str.contains(x,y) and another assertion x = "abc", we can propagate the assertion to get str.contains("abc",y). This can help to simplify the assertions and make it easier for the solver to solve them.
 */
class PropagateAssertionPass final : public TemplatePass {
public:
    explicit PropagateAssertionPass() = default;

    [[nodiscard]] std::string_view name() const override;

    void apply(Assertions& assertions) override;
    Term dfs(const Term& term);
private:
    std::unordered_map<Term,std::unordered_set<Term>> contains_map;
    std::unordered_map<Term,std::unordered_set<Term>> not_contains_map;
    std::unordered_map<Term,Term> replace_map;
    std::unordered_map<Term,std::unordered_map<Term,std::pair<Term,Term>>> lr_map; 

    std::unordered_set<Term> new_eq;
    TermManager* tm;
};

std::unique_ptr<TemplatePass> make_propagate_assertion_pass();

} // namespace mocha::preprocessing::pass
