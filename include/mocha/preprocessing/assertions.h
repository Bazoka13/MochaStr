#pragma once

#include <algorithm>
#include <cstddef>
#include <iterator>
#include <unordered_set>
#include <utility>
#include <vector>

#include "mocha/api/term.h"
#include "core/term/term_impl.h"
#include "utils/trace/trace.h"

using TermManager = mocha::core::term::TermManager;

namespace mocha::preprocessing {

// Lightweight container used to hold and mutate assertion terms during preprocessing.
class Assertions {
public:
    Assertions() = default;
    explicit Assertions(std::vector<mocha::Term> terms) : terms_(std::move(terms)) {}

    [[nodiscard]] std::size_t size() const noexcept { return terms_.size(); }
    [[nodiscard]] bool empty() const noexcept { return terms_.empty(); }

    [[nodiscard]] mocha::Term& at(std::size_t index) { return terms_.at(index); }
    [[nodiscard]] const mocha::Term& at(std::size_t index) const { return terms_.at(index); }

    [[nodiscard]] mocha::Term& operator[](std::size_t index) { return terms_.at(index); }
    [[nodiscard]] const mocha::Term& operator[](std::size_t index) const { return terms_.at(index); }

    void operator =(Assertions other) noexcept {
        terms_ = other.terms_;
        in_conflict_ = other.in_conflict_;
    }
    void push(mocha::Term term) { 
        terms_.push_back(term); 
        if(term_is_bool_literal(term)&&!term_bool_value(term)) {
            markConflict();
        }
    }

    void remove(std::size_t index) {
        terms_.at(index); // bounds check
        terms_.erase(terms_.begin() + static_cast<std::ptrdiff_t>(index));
    }
    void pop() {
        if (!terms_.empty()) {
            terms_.pop_back();
        }
    }
    void sort(){
        std::sort(terms_.begin(), terms_.end(), [](const mocha::Term& a, const mocha::Term& b) {
            bool a_is_not = term_kind(a) == Kind::NOT;
            bool b_is_not = term_kind(b) == Kind::NOT;
            // bool a_is_eq = term_kind(a) == Kind::EQ;
            // if(a_is_not)a_is_eq = term_kind(term_children(a)[0]) == Kind::EQ;
            // bool b_is_eq = term_kind(b) == Kind::EQ;
            // if(b_is_not)b_is_eq = term_kind(term_children(b)[0]) == Kind::EQ;
            // if(a_is_eq != b_is_eq){
            //     return a_is_eq; // EQ comes before non-EQ
            // }
            if(a_is_not == b_is_not)
                return a.id() < b.id();
            
            return a_is_not < b_is_not; 
        });
    }

    void replace(std::size_t index, std::vector<mocha::Term> terms) {
        terms_.at(index); // bounds check
        const bool has_false = std::any_of(
            terms.begin(),
            terms.end(),
            [](const mocha::Term& term) { return term_is_bool_literal(term) && !term_bool_value(term); });
        auto insert_pos = terms_.erase(terms_.begin() + static_cast<std::ptrdiff_t>(index));
        terms_.insert(
            insert_pos,
            std::make_move_iterator(terms.begin()),
            std::make_move_iterator(terms.end()));
        if (has_false) {
            markConflict();
        }
    }
    void replace(std::size_t index, mocha::Term term) { 
        terms_.at(index) = term; 
        if(term_is_bool_literal(term)&&!term_bool_value(term)) {
            markConflict();
        }
    }
    void replace_all(std::vector<mocha::Term> terms) { terms_ = std::move(terms); }

    [[nodiscard]] const std::vector<mocha::Term>& view() const noexcept { return terms_; }
    [[nodiscard]] std::vector<mocha::Term>& view() noexcept { return terms_; }

    // Moves the owned terms out of the container.
    [[nodiscard]] std::vector<mocha::Term> take() && { return std::move(terms_); }

    auto begin() noexcept { return terms_.begin(); }
    auto end() noexcept { return terms_.end(); }
    auto begin() const noexcept { return terms_.begin(); }
    auto end() const noexcept { return terms_.end(); }

    // Removes duplicate assertions while keeping the first occurrence of each term.
    // Returns the number of assertions removed.
    std::size_t remove_duplicates() {
        std::unordered_set<mocha::TermId> seen;
        std::size_t removed = 0;
        for (auto it = terms_.begin(); it != terms_.end(); ) {
            auto [pos, inserted] = seen.insert(it->id());
            if (inserted) {
                ++it;
            } else {
                it = terms_.erase(it);
                ++removed;
            }
        }
        return removed;
    }
    void remove_trivial() {
        std::vector<mocha::Term> res;
        for(auto & term: terms_){
            if(term_kind(term)==Kind::EQ){
                auto children = term_children(term);
                if(children[0]==children[1]){
                    continue;
                }
            }
            res.push_back(term);
        }
        terms_ = std::move(res);
    }
    void remove_true(){
        terms_.erase(std::remove_if(terms_.begin(), terms_.end(),
            [](const mocha::Term& term) { return static_cast<TermManager*>(const_cast<void*>(term.context()))->kTrue() == term; }),
            terms_.end());
    }
    
    void check_for_contradictions() {
        std::unordered_set<mocha::TermId> seen;
        for (const auto& term : terms_) {
            if(term_kind(term)==Kind::NOT){
                auto child = term_children(term)[0];
                if(seen.count(child.id())){
                    markConflict();
                    return;
                }
            }
            seen.insert(term.id());
        }
    }

    bool inConflict() const noexcept { return in_conflict_; }
    void markConflict() noexcept { in_conflict_ = true;}
    void set_changed(bool changed) noexcept { changed_ = changed; }
    bool is_changed() const noexcept { return changed_; }
    bool in_conflict_ = false;
private:
    std::vector<mocha::Term> terms_{};
    
    bool changed_ = false;
};

} // namespace mocha::preprocessing
