#include "mocha/preprocessing/pass/remove_pass.h"

#include <cstddef>
#include <unordered_map>
#include <vector>
#include <iostream>

#include "core/term/term_impl.h"

using TermManager = mocha::core::term::TermManager;

namespace mocha::preprocessing::pass {

namespace {

using VarCountMap = std::unordered_map<Term, std::size_t>;

struct SimplifyResult {
    Term term{};
    bool changed{false};
    bool tautology{false};
};



void collect_variable_counts(Term term, VarCountMap& counts) {
    if (term_is_variable(term)) {
        ++counts[term];
        return;
    }
    auto children = term_children(term);
    for (const auto& child : children) {
        collect_variable_counts(child, counts);
    }
}

bool variable_only_in_current_assertion(
    Term variable,
    const VarCountMap& global_counts,
    const VarCountMap& assertion_counts) {
    const auto global_it = global_counts.find(variable);
    if (global_it == global_counts.end()) {
        return false;
    }
    const auto local_it = assertion_counts.find(variable);
    if (local_it == assertion_counts.end()) {
        return false;
    }
    return global_it->second == local_it->second&&local_it->second == 1;
}

SimplifyResult simplify_term(
    Term term,
    const VarCountMap& global_counts,
    const VarCountMap& assertion_counts,
    TermManager* manager) {
    if (term_kind(term) == Kind::NOT&&term_kind(term_children(term)[0])==Kind::EQ) {
        auto children = term_children(term_children(term)[0]);
        if (children.size() == 2) {
            if (term_is_variable(children[0]) && term_to_string(children[0])[0]!='@' &&
                variable_only_in_current_assertion(children[0], global_counts, assertion_counts)) {
                return {manager->kTrue(), true, true};
            }
            if (term_is_variable(children[1]) && term_to_string(children[1])[0]!='@'&&
                variable_only_in_current_assertion(children[1], global_counts, assertion_counts)) {
                return {manager->kTrue(), true, true};
            }
        }
        return {term, false, false};
    }
    if (term_kind(term) == Kind::EQ) {
        auto children = term_children(term);
        if (children.size() == 2) {
            if (term_is_variable(children[0]) && term_to_string(children[0])[0]!='@' &&
                variable_only_in_current_assertion(children[0], global_counts, assertion_counts)) {
                return {manager->kTrue(), true, true};
            }
            if (term_is_variable(children[1]) && term_to_string(children[1])[0]!='@'&&
                variable_only_in_current_assertion(children[1], global_counts, assertion_counts)) {
                return {manager->kTrue(), true, true};
            }
        }
        return {term, false, false};
    }

    // if (term_kind(term) == Kind::AND) {
    //     auto children = term_children(term);
    //     std::vector<Term> kept_children;
    //     kept_children.reserve(children.size());
    //     bool changed = false;
    //     for (const auto& child : children) {
    //         auto simplified = simplify_term(child, global_counts, assertion_counts, manager);
    //         changed = changed || simplified.changed;
    //         if (simplified.tautology) {
    //             changed = true;
    //             continue;
    //         }
    //         kept_children.push_back(simplified.term);
    //     }
    //     if (kept_children.empty()) {
    //         return {manager->kTrue(), true, true};
    //     }
    //     if (kept_children.size() == 1) {
    //         return {kept_children[0], true, false};
    //     }
    //     if (!changed) {
    //         return {term, false, false};
    //     }
    //     return {manager->mk_and(kept_children), true, false};
    // }

    if (term_kind(term) == Kind::OR) {
        auto children = term_children(term);
        std::vector<Term> rewritten_children;
        rewritten_children.reserve(children.size());
        bool changed = false;
        for (const auto& child : children) {
            auto simplified = simplify_term(child, global_counts, assertion_counts, manager);
            changed = changed || simplified.changed;
            if (simplified.tautology) {
                return {manager->kTrue(), true, true};
            }
            rewritten_children.push_back(simplified.term);
        }
        if (!changed) {
            return {term, false, false};
        }
        return {manager->mk_or(rewritten_children), true, false};
    }

    return {term, false, false};
}

VarCountMap collect_global_variable_counts(const Assertions& assertions) {
    VarCountMap counts;
    for (const auto& assertion : assertions.view()) {
        collect_variable_counts(assertion, counts);
    }
    return counts;
}

VarCountMap collect_assertion_variable_counts(Term assertion) {
    VarCountMap counts;
    collect_variable_counts(assertion, counts);
    return counts;
}

} // namespace

std::string_view RemovePass::name() const {
    return "remove";
}

void RemovePass::apply(Assertions& assertions) {
    if (assertions.empty()) {
        return;
    }

    auto* manager = static_cast<TermManager*>(const_cast<void*>(assertions[0].context()));

    while (true) {
        const auto global_counts = collect_global_variable_counts(assertions);
        bool changed = false;

        for (std::size_t i = 0; i < assertions.size();) {
            const Term original = assertions.at(i);
            const auto assertion_counts = collect_assertion_variable_counts(original);
            const auto simplified = simplify_term(original, global_counts, assertion_counts, manager);

            if (!simplified.changed) {
                ++i;
                continue;
            }

            changed = true;
            // std::cout<<"remove pass simplified "<<term_to_string(original)<<" to "<<term_to_string(simplified.term)<<std::endl;
            assertions.set_changed(true);
            if (simplified.tautology || simplified.term == manager->kTrue()) {
                assertions.remove(i);
            } else {
                assertions.replace(i, simplified.term);
                ++i;
            }
        }

        if (!changed) {
            break;
        }
    }
}

std::unique_ptr<TemplatePass> make_remove_pass() {
    return std::make_unique<RemovePass>();
}

} // namespace mocha::preprocessing::pass
