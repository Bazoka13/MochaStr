#include "mocha/preprocessing/pass/function_substitution_pass.h"

#include <memory>
#include <utility>
#include <vector>
#include <optional>
#include <string>
#include <unordered_map>
#include <utility>

#include "core/term/term_impl.h"

using mocha::core::term::TermManager;

namespace mocha::preprocessing::pass {

FunctionSubstitutionPass::FunctionSubstitutionPass(FunctionDefinitionMap functions)
    : functions_(std::move(functions)) {}

std::string_view FunctionSubstitutionPass::name() const {
    return "function_subst";
}

class SubstitutionCloner {
public:
    SubstitutionCloner(TermManager& manager, const std::unordered_map<mocha::TermId, mocha::Term>& substitution)
        : manager_(manager), substitution_(substitution) {}

    mocha::Term clone(mocha::Term term) {
        return clone_node(term);
    }

private:
    mocha::Term clone_node(mocha::Term term) {
        if (!term.valid()) {
            return term;
        }
        if (auto it = substitution_.find(term.id()); it != substitution_.end()) {
            return it->second;
        }
        if (auto memo_it = memo_.find(term.id()); memo_it != memo_.end()) {
            return memo_it->second;
        }

        auto view = mocha::describe_term(term);
        mocha::Term result = term;
        switch (view.kind) {
        case mocha::Kind::Symbol:
        case mocha::Kind::Literal:
            break;
        default: {
            if (!mocha::kind_is_application(view.kind)) {
                break;
            }
            bool unchanged = true;
            std::vector<mocha::TermId> child_ids;
            child_ids.reserve(view.children.size());
            for (const auto& child : view.children) {
                auto cloned_child = clone_node(child);
                if (!cloned_child.valid()) {
                    return {};
                }
                if (cloned_child.id() != child.id()) {
                    unchanged = false;
                }
                child_ids.push_back(cloned_child.id());
            }
            if (!unchanged) {
                result = manager_.make_application(std::string(view.symbol),
                                                   std::move(child_ids),
                                                   view.commutative,
                                                   view.kind);
            }
            break;
        }
        }

        memo_.emplace(term.id(), result);
        return result;
    }

    TermManager& manager_;
    const std::unordered_map<mocha::TermId, mocha::Term>& substitution_;
    std::unordered_map<mocha::TermId, mocha::Term> memo_;
};

class FunctionExpansion {
public:
    explicit FunctionExpansion(const FunctionDefinitionMap& definitions) : definitions_(definitions) {}

    mocha::Term rewrite(mocha::Term term) {
        if (!term.valid())[[unlikely]] {
            return term;
        }
        auto* context = static_cast<const TermManager*>(term.context());
        if (context == nullptr) [[unlikely]]{
            return term;
        }
        manager_ = const_cast<TermManager*>(context);
        memo_.clear();
        return rewrite_recursive(term);
    }

private:
    bool check_cached(mocha::Term term, mocha::Term& cached) const {
        if (!term.valid()) {
            cached = term;
            return false;
        }
        if (auto it = memo_.find(term.id()); it != memo_.end()) {
            cached = it->second;
            return false;
        }
        return true;
    }

    mocha::Term insert_cache(mocha::Term term, mocha::Term rewritten) {
        memo_.emplace(term.id(), rewritten);
        return rewritten;
    }

    mocha::Term rewrite_recursive(mocha::Term term) {
        mocha::Term cached;
        if (!check_cached(term, cached)) {
            return cached;
        }

        auto view = mocha::describe_term(term);
        mocha::Term result = term;
        switch (view.kind) {
        case mocha::Kind::Symbol:
        case mocha::Kind::Literal:
            break;
        default: {
            if (!mocha::kind_is_application(view.kind)) {
                break;
            }
            std::vector<mocha::Term> rewritten_children;
            rewritten_children.reserve(view.children.size());
            bool child_changed = false;
            for (const auto& child : view.children) {
                auto rewritten_child = rewrite_recursive(child);
                if (rewritten_child != child) {
                    child_changed = true;
                }
                rewritten_children.push_back(rewritten_child);
            }

            if (view.kind == mocha::Kind::DefinedFunc) {
                if (auto expanded = instantiate_call(view.symbol, rewritten_children)) {
                    result = rewrite_recursive(*expanded);
                } else if (child_changed) {
                    std::vector<mocha::TermId> child_ids;
                    child_ids.reserve(rewritten_children.size());
                    for (const auto& child : rewritten_children) {
                        child_ids.push_back(child.id());
                    }
                    result = manager_->make_application(std::string(view.symbol),
                                                        std::move(child_ids),
                                                        view.commutative,
                                                        mocha::Kind::DefinedFunc);
                }
            } else if (child_changed) {
                std::vector<mocha::TermId> child_ids;
                child_ids.reserve(rewritten_children.size());
                for (const auto& child : rewritten_children) {
                    child_ids.push_back(child.id());
                }
                result = manager_->make_application(std::string(view.symbol),
                                                    std::move(child_ids),
                                                    view.commutative,
                                                    view.kind);
            }
            break;
        }
        }

        return insert_cache(term, result);
    }

    std::optional<mocha::Term> instantiate_call(std::string_view op,
                                                const std::vector<mocha::Term>& args) const {
        if (manager_ == nullptr) {
            return std::nullopt;
        }
        auto it = definitions_.find(op);
        if (it == definitions_.end()) {
            return std::nullopt;
        }
        const auto& definition = it->second;
        if (definition.placeholders.size() != args.size()) {
            return std::nullopt;
        }

        std::unordered_map<mocha::TermId, mocha::Term> substitution;
        substitution.reserve(args.size());
        for (std::size_t index = 0; index < args.size(); ++index) {
            auto placeholder = definition.placeholders[index];
            if (placeholder == mocha::kInvalidTermId) {
                return std::nullopt;
            }
            substitution.emplace(placeholder, args[index]);
        }

        SubstitutionCloner cloner(*manager_, substitution);
        auto cloned = cloner.clone(definition.body);
        if (!cloned.valid()) {
            return std::nullopt;
        }
        return cloned;
    }

    mutable std::unordered_map<mocha::TermId, mocha::Term> memo_;
    TermManager* manager_{nullptr};
    const FunctionDefinitionMap& definitions_;
};

void FunctionSubstitutionPass::apply(Assertions& assertions) {
    if (functions_.empty()) {
        return;
    }
    
    FunctionExpansion expansion(functions_);

    for (std::size_t index = 0; index < assertions.size(); ++index) {
        assertions.replace(index, expansion.rewrite(assertions[index]));
    }
}

std::unique_ptr<TemplatePass> make_function_substitution_pass(FunctionDefinitionMap functions) {
    return std::make_unique<FunctionSubstitutionPass>(std::move(functions));
}

} // namespace mocha::preprocessing::pass
