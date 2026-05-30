#pragma once

#include <vector>
#include <string>
#include <optional>
#include <memory>
#include <unordered_set>

#include "mocha/theories/strings/string_constraint.h"
#include "base_checker.h"
// #include "mocha/theories/strings/mochata_wrapper.h"
#include "mocha/theories/strings/mata_wrapper.h"

namespace mocha::theories::strings {
class length_unary_checker : public base_checker {
public:
    length_unary_checker(constraint_manager* cm,length_manager* lm, arrangement_graph* ag,std::unordered_set<Term> init_len_vars,std::unordered_map<Term, std::shared_ptr<Nfa>> term_to_nfa, EnumAlphabet* alphabet)
        : base_checker(cm, lm, ag), init_len_vars_(std::move(init_len_vars)), aut_ass(term_to_nfa) {
            mw_ = mata_wrapper::ptr();
            EnumAlphabet tmp = *alphabet;
            tmp.erase(utils::max_char()+1);
            alphabet_ = std::make_shared<EnumAlphabet>(tmp);
            symbol = *alphabet_->get_alphabet_symbols().begin();
            metas= cm_->metas;
        };
    ~length_unary_checker(){};
    int preprocess(bool underapprox=false) override;
    int check(core::theories::theory_conflict& out_conflict) override;
    void init_computation() override;
    std::pair<LenNode, LenNodePrecision> get_lengths() override {
        LenNode ln(LenNodeType::AND);
        ln.succ.push_back(LenNode(LenNodeType::TRUE));
        for(const auto& [bt,nfa]: this->aut_ass) {
            ln.succ.push_back(mocha::theories::strings::get_lengths((*nfa.get()),bt));
        }
        for(const Meta& pr : this->metas.get_metas()) {
            ln.succ.push_back(pr.get_formula_eq());
        }
        return {ln, LenNodePrecision::PRECISE};
    }
private:
    mata_wrapper* mw_;
    std::unordered_set<Term> init_len_vars_;
    std::unordered_map<Term, std::shared_ptr<Nfa>> aut_ass;
    std::shared_ptr<EnumAlphabet> alphabet_;
    Formula metas;
    Symbol symbol;
    
};

} // namespace mocha::theories::strings
