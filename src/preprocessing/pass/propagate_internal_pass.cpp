#include "mocha/preprocessing/pass/propagate_internal_pass.h"

#include <algorithm>
#include <cstddef>
#include <iostream>
#include <unordered_map>
#include <utility>
#include <vector>

#include "core/term/term_impl.h"

using TermManager = mocha::core::term::TermManager;
using TermNode = mocha::core::term::TermNode;

namespace mocha::preprocessing::pass {

namespace {

using CountMap = std::unordered_map<Term, std::size_t>;
using SubstMap = std::unordered_map<Term, Term>;

void merge_term_counts(const CountMap& src, CountMap& dst) {
    for (const auto& [term, count] : src) {
        dst[term] += count;
    }
}

const CountMap& collect_term_counts(Term term, std::unordered_map<Term, CountMap>& memo) {
    const auto memo_it = memo.find(term);
    if (memo_it != memo.end()) {
        return memo_it->second;
    }

    auto [it, inserted] = memo.emplace(term, CountMap{});
    CountMap& counts = it->second;
    ++counts[term];
    for (const Term& child : term_children(term)) {
        merge_term_counts(collect_term_counts(child, memo), counts);
    }
    return counts;
}

void collect_term_counts(Term term, CountMap& counts) {
    std::unordered_map<Term, CountMap> memo;
    merge_term_counts(collect_term_counts(term, memo), counts);
}

CountMap collect_global_counts(const Assertions& assertions) {
    CountMap counts;
    for (const Term& assertion : assertions.view()) {
        collect_term_counts(assertion, counts);
    }
    return counts;
}

CountMap collect_local_counts(Term assertion) {
    CountMap counts;
    collect_term_counts(assertion, counts);
    return counts;
}

bool occurs_in_other_assertions(Term term, const CountMap& global_counts, const CountMap& local_counts) {
    const auto global_it = global_counts.find(term);
    if (global_it == global_counts.end()) {
        return false;
    }
    const auto local_it = local_counts.find(term);
    const std::size_t local = local_it != local_counts.end() ? local_it->second : 0;
    return global_it->second > local;
}

Term rebuild_term_like(Term original, const std::vector<Term>& children, TermManager* manager) {
    const Kind kind = term_kind(original);
    if (kind == Kind::AND) {
        if (children.empty()) {
            return manager->kTrue();
        }
        if (children.size() == 1) {
            return children[0];
        }
        return manager->mk_and(children);
    }
    if (kind == Kind::OR) {
        if (children.empty()) {
            return manager->kFalse();
        }
        if (children.size() == 1) {
            return children[0];
        }
        return manager->mk_or(children);
    }
    if (kind == Kind::NOT && children.size() == 1) {
        return manager->mk_not(children[0]);
    }
    if (kind == Kind::EQ && children.size() == 2) {
        return manager->mk_eq(children[0], children[1]);
    }

    TermNode node = manager->node(original);
    std::vector<TermId> ids;
    ids.reserve(children.size());
    for (const Term& child : children) {
        ids.push_back(child.id());
    }
    return manager->make_application(node.symbol, std::move(ids), node.commutative, kind);
}

Term resolve_substitution(Term term, const SubstMap& substs) {
    Term current = term;
    std::size_t steps = 0;
    while (true) {
        const auto it = substs.find(current);
        if (it == substs.end()) {
            break;
        }
        current = it->second;
        ++steps;
        if (steps > 1024) {
            break;
        }
    }
    return current;
}

Term substitute_term(Term term, const SubstMap& substs, TermManager* manager, bool& changed) {
    const Term replaced_root = resolve_substitution(term, substs);
    if (replaced_root != term) {
        changed = true;
        return replaced_root;
    }

    const auto children = term_children(term);
    if (children.empty()) {
        return term;
    }

    std::vector<Term> rewritten_children;
    rewritten_children.reserve(children.size());
    bool any_child_changed = false;
    for (const Term& child : children) {
        bool child_changed = false;
        const Term rewritten_child = substitute_term(child, substs, manager, child_changed);
        any_child_changed = any_child_changed || child_changed || (rewritten_child != child);
        rewritten_children.push_back(rewritten_child);
    }

    if (!any_child_changed) {
        return term;
    }

    changed = true;
    return rebuild_term_like(term, rewritten_children, manager);
}

Term rewrite_with_scoped_substs(Term term,
                                SubstMap& substs,
                                const CountMap& global_counts,
                                const CountMap& local_counts,
                                const CountMap& local_but_out_counts,
                                TermManager* manager,

                                bool& changed) {
    const Kind kind = term_kind(term);

    if (kind == Kind::OR) {
        const SubstMap snapshot = substs;
        const auto children = term_children(term);
        std::vector<Term> rewritten_children;
        rewritten_children.reserve(children.size());

        bool local_changed = false;
        for (const Term& child : children) {
            SubstMap branch_substs = snapshot;
            bool branch_changed = false;
            const Term rewritten_child = rewrite_with_scoped_substs(
                child, branch_substs, global_counts, local_counts,local_but_out_counts, manager, branch_changed);
            local_changed = local_changed || branch_changed || (rewritten_child != child);
            rewritten_children.push_back(rewritten_child);
        }

        if (!local_changed) {
            return term;
        }

        changed = true;
        return rebuild_term_like(term, rewritten_children, manager);
    }

    if (kind == Kind::AND) {
        const auto children = term_children(term);
        std::vector<Term> rewritten_children;
        rewritten_children.reserve(children.size());
        CountMap term_local_count; term_local_count.clear();
        for(const auto& child : children){
            if(term_kind(child) == Kind::OR||term_kind(child) == Kind::AND){
                continue;
            }
            collect_term_counts(child,term_local_count);
        }
        for(const auto& [term,count] : local_but_out_counts){
            if(!term_is_variable(term)){
                continue;
            }

        }

        bool local_changed = false;
        for (const Term& child : children) {
            if (term_kind(child) == Kind::EQ) {
                bool eq_changed = false;
                const Term rewritten_eq = substitute_term(child, substs, manager, eq_changed);
                local_changed = local_changed || eq_changed || (rewritten_eq != child);

                const auto eq_children = term_children(rewritten_eq);
                bool dropped = false;
                if (eq_children.size() == 2 && term_is_variable(eq_children[0]) && term_is_variable(eq_children[1])) {
                    const Term lhs = eq_children[0];
                    const Term rhs = eq_children[1];
                    
                    // collect_term_counts(term, term_local_count);
                    const bool lhs_other = occurs_in_other_assertions(lhs, global_counts, local_counts)||local_but_out_counts.count(lhs);
                    // ||occurs_in_other_assertions(lhs, local_counts,term_local_count);
                    const bool rhs_other = occurs_in_other_assertions(rhs, global_counts, local_counts)||local_but_out_counts.count(rhs);
                    // ||occurs_in_other_assertions(rhs, local_counts,term_local_count);
                    // std::cout<<term_to_string(term)<<"\n"<<term_to_string(lhs)<<" "<<term_to_string(rhs)<<" "<<lhs_other<<" "<<rhs_other<<std::endl;
                    Term key{};
                    Term value{};
                    bool add_subst = false;

                    if (!lhs_other && rhs_other) {
                        key = lhs;
                        value = rhs;
                        add_subst = true;
                    } else if (lhs_other && !rhs_other) {
                        key = rhs;
                        value = lhs;
                        add_subst = true;
                    } else if (!lhs_other && !rhs_other) {
                        key = (lhs.id() <= rhs.id()) ? lhs : rhs;
                        value = (key == lhs) ? rhs : lhs;
                        add_subst = true;
                    }

                    if (add_subst && key != value && substs.find(key) == substs.end()) {
                        substs.emplace(key, value);
                        local_changed = true;
                        dropped = true;
                    }
                }

                if (!dropped) {
                    rewritten_children.push_back(rewritten_eq);
                }
                continue;
            }
            merge_term_counts(local_but_out_counts, term_local_count);
            bool child_changed = false;
            const Term rewritten_child = rewrite_with_scoped_substs(
                child, substs, global_counts, local_counts, term_local_count, manager, child_changed);
            local_changed = local_changed || child_changed || (rewritten_child != child);
            rewritten_children.push_back(rewritten_child);
        }

        if (!local_changed) {
            return term;
        }

        changed = true;
        return rebuild_term_like(term, rewritten_children, manager);
    }

    bool replaced = false;
    const Term rewritten = substitute_term(term, substs, manager, replaced);
    if (rewritten != term || replaced) {
        changed = true;
    }
    return rewritten;
}

} // namespace

std::string_view PropagateInternalPass::name() const {
    return "propagate_internal";
}

void PropagateInternalPass::apply(Assertions& assertions) {
    if (assertions.empty()) {
        return;
    }

    auto* manager = static_cast<TermManager*>(const_cast<void*>(assertions[0].context()));
    const CountMap global_counts = collect_global_counts(assertions);

    for (std::size_t i = 0; i < assertions.size(); ++i) {
        const Term assertion = assertions.at(i);
        if(term_is_variable(assertion)&&global_counts.count(assertion)&&global_counts.find(assertion)->second==1){
            assertions.set_changed(true);
            assertions.remove(i);
            continue;
        }
        if (term_kind(assertion) != Kind::OR) {
            continue;
        }
        const CountMap local_counts = collect_local_counts(assertion);
        SubstMap substs;
        bool changed = false;
        CountMap tmp;tmp.clear();
        Term rewritten_assertion = rewrite_with_scoped_substs(
            assertion, substs, global_counts, local_counts, tmp, manager, changed);
       if (!changed) {
            continue;
        }

        assertions.set_changed(true);
        assertions.replace(i, rewritten_assertion);
    }
}

std::unique_ptr<TemplatePass> make_propagate_internal_pass() {
    return std::make_unique<PropagateInternalPass>();
}

} // namespace mocha::preprocessing::pass
