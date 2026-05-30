#include "mocha/utils/cvc5_wrapper.h"

#include <cstdint>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
#include <iostream>

#include "core/types/type_system.h"
#include "mocha/api/term.h"
#include "mocha/preprocessing/assertions.h"

namespace {

using mocha::Kind;
using mocha::Term;

class Cvc5TermConverter {
public:
    explicit Cvc5TermConverter(cvc5::TermManager& tm) : tm_(tm) {}

    cvc5::Term convert(Term term) {
        if (!term.valid()) {
            throw std::invalid_argument("Cannot convert invalid term to cvc5");
        }
        if (auto it = memo_.find(term); it != memo_.end()) {
            return it->second;
        }

        cvc5::Term result;
        const Kind kind = mocha::term_kind(term);
        switch (kind) {
        case Kind::Literal:
            result = convert_literal(term);
            break;
        case Kind::Symbol:
            result = convert_symbol(term);
            break;
        default:
            result = convert_application(term, kind);
            break;
        }

        memo_.emplace(term, result);
        return result;
    }

private:
    cvc5::Sort convert_sort(Term term) const {
        using namespace mocha::core::types;
        if (mocha::term_is_bool(term)) {
            return tm_.getBooleanSort();
        }
        if (mocha::term_is_int(term)) {
            return tm_.getIntegerSort();
        }
        if (mocha::term_is_real(term)) {
            return tm_.getRealSort();
        }
        if (mocha::term_is_string(term)) {
            return tm_.getStringSort();
        }
        if (mocha::term_is_reglan(term)) {
            return tm_.getRegExpSort();
        }
        throw std::runtime_error("Unsupported or unknown sort for term: " + mocha::term_to_string(term));
    }

    static std::uint32_t parse_non_negative_uint32(Term term, const std::string& what) {
        if (!mocha::term_is_int_literal(term)) {
            throw std::runtime_error("Expected integer literal for " + what + ", got: " + mocha::term_to_string(term));
        }
        const auto value = mocha::term_int_value(term);
        if (value < 0 || value > static_cast<std::int64_t>(UINT32_MAX)) {
            throw std::runtime_error("Out-of-range value for " + what + ": " + std::to_string(value));
        }
        return static_cast<std::uint32_t>(value);
    }

    cvc5::Term convert_literal(Term term) {
        if (mocha::term_is_bool_literal(term)) {
            return tm_.mkBoolean(mocha::term_bool_value(term));
        }
        if (mocha::term_is_int_literal(term)) {
            return tm_.mkInteger(std::string(mocha::term_literal_text(term)));
        }
        if (mocha::term_is_real_literal(term)) {
            return tm_.mkReal(std::string(mocha::term_literal_text(term)));
        }
        if (mocha::term_is_string_literal(term)) {
            std::u32string value;
            auto tmp = mocha::term_string_value(term).data();
            for (auto ch : tmp) {
                value.push_back(ch);
            }
            auto t = tm_.mkString(value);
            return t;
        }
        throw std::runtime_error("Unsupported literal for cvc5 conversion: " + mocha::term_to_string(term));
    }

    cvc5::Term convert_symbol(Term term) {
        const std::string symbol = mocha::term_symbol(term);
        if (symbol == "true") {
            return tm_.mkBoolean(true);
        }
        if (symbol == "false") {
            return tm_.mkBoolean(false);
        }
        return tm_.mkConst(convert_sort(term), symbol);
    }

    std::vector<cvc5::Term> convert_children(Term term) {
        std::vector<cvc5::Term> converted;
        for (const auto child : mocha::term_children(term)) {
            converted.push_back(convert(child));
        }
        return converted;
    }

    cvc5::Term mk_term(cvc5::Kind kind, Term term) {
        return tm_.mkTerm(kind, convert_children(term));
    }

    cvc5::Term convert_application(Term term, Kind kind) {
        switch (kind) {
        case Kind::EQ:
            return mk_term(cvc5::Kind::EQUAL, term);
        case Kind::DISTINCT:
            return mk_term(cvc5::Kind::DISTINCT, term);
        case Kind::XOR:
            return mk_term(cvc5::Kind::XOR, term);
        case Kind::OR:
            return mk_term(cvc5::Kind::OR, term);
        case Kind::AND:
            return mk_term(cvc5::Kind::AND, term);
        case Kind::NOT:
            return mk_term(cvc5::Kind::NOT, term);
        case Kind::ITE:
            return mk_term(cvc5::Kind::ITE, term);
        case Kind::ADD:
            return mk_term(cvc5::Kind::ADD, term);
        case Kind::SUB:
            return mk_term(cvc5::Kind::SUB, term);
        case Kind::NEG:
            return mk_term(cvc5::Kind::NEG, term);
        case Kind::MUL:
            return mk_term(cvc5::Kind::MULT, term);
        case Kind::DIV:
            return mk_term(cvc5::Kind::DIVISION, term);
        case Kind::INT_DIV:
            return mk_term(cvc5::Kind::INTS_DIVISION, term);
        case Kind::MOD:
            return mk_term(cvc5::Kind::INTS_MODULUS, term);
        case Kind::ABS:
            return mk_term(cvc5::Kind::ABS, term);
        case Kind::LT:
            return mk_term(cvc5::Kind::LT, term);
        case Kind::LEQ:
            return mk_term(cvc5::Kind::LEQ, term);
        case Kind::GT:
            return mk_term(cvc5::Kind::GT, term);
        case Kind::GEQ:
            return mk_term(cvc5::Kind::GEQ, term);
        case Kind::STR_CONCAT:
            return mk_term(cvc5::Kind::STRING_CONCAT, term);
        case Kind::STR_LENGTH:
            return mk_term(cvc5::Kind::STRING_LENGTH, term);
        
        default:
            throw std::runtime_error("Unsupported kind for cvc5 conversion: " + std::to_string(static_cast<int>(kind)) +
                                     " term=" + mocha::term_to_string(term));
        }
    }

    cvc5::TermManager& tm_;
    std::unordered_map<Term, cvc5::Term> memo_{};
};

} // namespace

namespace mocha::utils {

cvc5::Result cvc5_wrapper::check_sat(const mocha::preprocessing::Assertions& assertions) const {
    cvc5::TermManager tm;
    cvc5::Solver solver(tm);
    Cvc5TermConverter converter(tm);

    for (const auto& assertion : assertions.view()) {
        auto tmp = converter.convert(assertion);
        solver.assertFormula(tmp);
    }
    return solver.checkSat();
}

} // namespace mocha::utils
