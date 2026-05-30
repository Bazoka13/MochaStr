// #pragma once

// #include <vector>
// #include <string>
// #include <optional>
// #include <memory>
// #include <unordered_set>

// #include "mocha/theories/strings/string_constraint.h"
// #include "base_checker.h"
// // #include "mocha/theories/strings/mochata_wrapper.h"
// #include "mocha/theories/strings/mata_wrapper.h"

// namespace mocha::theories::strings {
// class prop_checker : public base_checker {
// public:
//     prop_checker(constraint_manager* cm,length_manager* lm, arrangement_graph* ag,std::unordered_set<Term> init_len_vars,std::unordered_map<Term, std::shared_ptr<Nfa>> term_to_nfa)
//         : base_checker(cm, lm, ag) {
//             mw_ = mata_wrapper::ptr();
//             init_len_vars_ = std::move(init_len_vars);
//             aut_ass = term_to_nfa;
//             metas = cm_->metas;
//         };
//     ~prop_checker(){};
//     int preprocess(bool underapprox=false) override;
//     int check(core::theories::theory_conflict& out_conflict) override;
//     void init_computation() override;
//     std::pair<LenNode, LenNodePrecision> get_lengths() override;
    
// private:
//     mata_wrapper* mw_;
//     std::unordered_set<Term> init_len_vars_;
//     std::unordered_map<Term, std::shared_ptr<Nfa>> aut_ass;
//     Formula metas;
    
// };

// } // namespace mocha::theories::strings
