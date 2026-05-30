#pragma once

#include <vector>

#include "mocha/api/term.h"

namespace mocha {

class UnsatCore {
public:
    void add(TermId term) { terms_.push_back(term); }
    const std::vector<TermId>& terms() const { return terms_; }

private:
    std::vector<TermId> terms_;
};

} // namespace mocha
