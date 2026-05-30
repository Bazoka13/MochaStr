#pragma once

#include <cvc5/cvc5.h>

namespace mocha::preprocessing {
class Assertions;
}

namespace mocha::utils {

class cvc5_wrapper {
    public:
            cvc5_wrapper(const cvc5_wrapper&) = delete;
            cvc5_wrapper& operator=(const cvc5_wrapper&) = delete;
            cvc5_wrapper(cvc5_wrapper&&) = delete;
            cvc5_wrapper& operator=(cvc5_wrapper&&) = delete;
            static cvc5_wrapper& operator()() {
                return instance();
            }
            [[nodiscard]] static cvc5_wrapper& instance() {
                static cvc5_wrapper instance;
                return instance;
            }
            [[nodiscard]] static cvc5_wrapper* ptr() {
                return &instance();
            }
            [[nodiscard]] cvc5::Result check_sat(const mocha::preprocessing::Assertions& assertions) const;
            
    private:
            cvc5_wrapper() = default;
            ~cvc5_wrapper() = default;    
};

// void test(){
//   cvc5::TermManager tm;
//   cvc5::Solver solver(tm);

//   solver.setLogic("QF_LIA");
//   solver.setOption("produce-models", "true");

//   cvc5::Sort intSort = tm.getIntegerSort();
//   cvc5::Term x = tm.mkConst(intSort, "x");
//   cvc5::Term y = tm.mkConst(intSort, "y");

//   // Constraints:
//   //   x + 2*y = 10
//   //   0 <= x, 0 <= y
//   //   x <= 7
//   cvc5::Term zero  = tm.mkInteger(0);
//   cvc5::Term two   = tm.mkInteger(2);
//   cvc5::Term seven = tm.mkInteger(7);
//   cvc5::Term ten   = tm.mkInteger(10);

//   cvc5::Term twoY = tm.mkTerm(cvc5::Kind::MULT, {two, y});
//   cvc5::Term lhs  = tm.mkTerm(cvc5::Kind::ADD, {x, twoY});
//   cvc5::Term eq   = tm.mkTerm(cvc5::Kind::EQUAL, {lhs, ten});

//   cvc5::Term x_ge_0 = tm.mkTerm(cvc5::Kind::LEQ, {zero, x}); // 0 <= x
//   cvc5::Term y_ge_0 = tm.mkTerm(cvc5::Kind::LEQ, {zero, y}); // 0 <= y
//   cvc5::Term x_le_7 = tm.mkTerm(cvc5::Kind::LEQ, {x, seven});

//   solver.assertFormula(eq);
//   solver.assertFormula(x_ge_0);
//   solver.assertFormula(y_ge_0);
//   solver.assertFormula(x_le_7);

//   cvc5::Result r = solver.checkSat();
//   std::cout << "result: " << r << "\n";

//   if (r.isSat())
//   {
//     std::cout << "x = " << solver.getValue(x) << "\n";
//     std::cout << "y = " << solver.getValue(y) << "\n";
//   }
// }

}// namespace mocha::utils
