#pragma once

#include <vector>
#include <string>
#include <optional>
#include <memory>

#include "mocha/theories/strings/string_constraint.h"
#include "base_checker.h"
//mochata: #include "mocha/theories/strings/mochata_wrapper.h"
#include "mocha/theories/strings/mata_wrapper.h"

namespace mocha::theories::strings {

class membership{
    public:
        membership()=default;
        ~membership()=default;
        membership(bool neg, Term r)
            : is_neg(neg),re(r) {}
        bool is_neg;
        Term re;
};

class memb_checker : public base_checker {
public:
    //mochata: memb_checker(constraint_manager* cm,length_manager* lm, arrangement_graph* ag)
    //     : base_checker(cm, lm, ag) {mw_ = mochata_wrapper::ptr();};
    memb_checker(constraint_manager* cm,length_manager* lm, arrangement_graph* ag,EnumAlphabet* alphabet_)
        : base_checker(cm, lm, ag) {mw_ = mata_wrapper::ptr();
        alphabet = alphabet_;
        };
    ~memb_checker(){};
    int preprocess(bool underapprox=false) override;
    int check(core::theories::theory_conflict& out_conflict) override;
    void init_computation() override;
    std::pair<LenNode, LenNodePrecision> get_lengths() override{
        return {LenNode(LenNodeType::TRUE), LenNodePrecision::PRECISE};
    }
private:
    //mochata: mochata_wrapper* mw_;
    EnumAlphabet* alphabet;
    mata_wrapper* mw_;
    std::unordered_map<Term, std::vector<membership>> memberships_mapper_;
    
};

} // namespace mocha::theories::strings
