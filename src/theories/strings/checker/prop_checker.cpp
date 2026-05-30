// #include "prop_checker.h"
// namespace mocha::theories::strings {

//     int prop_checker::preprocess(bool underapprox) {
//         return 10;
//     }

//     void prop_checker::init_computation() {
       
//     }

//     int prop_checker::check(core::theories::theory_conflict& out_conflict) {
//         auto checker_lengths = get_lengths().first;
//         auto assert_length = lm_->get_lengths();
//         LenNode len_node = {LenNodeType::AND, {assert_length, checker_lengths}};
//         auto lengths = build_length_context(len_node);
//         int res = lm_->check_len_sat(lengths);
//         return res;
//     }
//     std::pair<LenNode, LenNodePrecision> prop_checker::get_lengths() {
//         std::vector<LenNode> conjuncts;
//         for (const auto& t : this->aut_ass) {
//             Term term = t.first;
//             conjuncts.emplace_back(LenNodeType::LEQ, std::vector<LenNode>{LenNode(0), LenNode(term)});
//             conjuncts.emplace_back(mocha::theories::strings::get_lengths(*t.second,term));
//         }
//         for (const auto& diseq : metas.get_metas()) {
//             conjuncts.push_back(diseq.get_formula_eq()); // produces |lhs| != |rhs|
//         }
//         return {LenNode(LenNodeType::AND, std::move(conjuncts)), LenNodePrecision::UNDERAPPROX};
//     }
// }