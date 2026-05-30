#pragma once
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

#include "core/term/term_impl.h"
#include "core/types/type_system.h"
#include "mocha/api/term.h"
#include "utils/logging/jsonl_logger.h"
#include "utils/trace/trace.h"

namespace mocha::core::sat {

using Kind = mocha::Kind;
using TermManager = mocha::core::term::TermManager;

class cnf_mapper {
public:
    cnf_mapper() {}
    ~cnf_mapper() {}

    void insert(Term term, int literal) {
        term_to_literal_[term] = literal;
        literal_to_term_[literal] = term;
    }

    bool contains(Term term) const {
        return term_to_literal_.find(term) != term_to_literal_.end();
    }

    bool contains(int literal) const {
        return literal_to_term_.find(literal) != literal_to_term_.end();
    }

    int operator[](Term term) const {
        if (term_to_literal_.find(term) == term_to_literal_.end()) {
            throw std::invalid_argument("Literal for term not found in cache");
        }
        return term_to_literal_.at(term);
    }

    Term operator[](int literal) const {
        if (literal_to_term_.find(literal) == literal_to_term_.end()) {
            throw std::invalid_argument("Term for literal not found in cache");
        }
        return literal_to_term_.at(literal);
    }

private:
    std::unordered_map<Term, int> term_to_literal_;
    std::unordered_map<int, Term> literal_to_term_;
};

}