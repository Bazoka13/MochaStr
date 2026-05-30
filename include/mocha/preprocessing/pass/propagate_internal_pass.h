#pragma once

#include <memory>

#include "mocha/preprocessing/pass/template_pass.h"

namespace mocha::preprocessing::pass {

class PropagateInternalPass final : public TemplatePass {
public:
    explicit PropagateInternalPass() = default;

    [[nodiscard]] std::string_view name() const override;

    void apply(Assertions& assertions) override;
};

std::unique_ptr<TemplatePass> make_propagate_internal_pass();

} // namespace mocha::preprocessing::pass
