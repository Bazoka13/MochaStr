#pragma once

#include <string_view>

#include "mocha/api/term.h"

namespace mocha::preprocessing::rewriter {

class RewriteContext;

class RewriteRule {
public:
    virtual ~RewriteRule() = default;

    [[nodiscard]] virtual std::string_view name() const = 0;
    [[nodiscard]] virtual bool matches(Term term, const RewriteContext& context) const = 0;
    [[nodiscard]] virtual Term apply(Term term, RewriteContext& context) const = 0;
};

} // namespace mocha::preprocessing::rewriter
