#include "mocha/preprocessing/pass/rewrite_pass.h"

#include <memory>
#include <vector>

#include "mocha/preprocessing/rewriter/th_rewriter.h"

namespace mocha::preprocessing::pass {

std::string_view RewritePass::name() const {
    return "rewrite";
}

void RewritePass::apply(Assertions& assertions) {
    for (std::size_t index = 0; index < assertions.size(); ++index) {
        // std::cout<<"rewrite "<<term_to_string(assertions[index])<<"\nto\n"<<term_to_string(rewriter_.rewrite(assertions[index]))<<"\n";
        assertions.replace(index, rewriter_.rewrite(assertions[index]));
    }
}

std::unique_ptr<TemplatePass> make_rewrite_pass(rewriter::ThRewriter& rewriter) {
    return std::make_unique<RewritePass>(rewriter);
}

} // namespace mocha::preprocessing::pass
