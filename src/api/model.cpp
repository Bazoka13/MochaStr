#include "mocha/api/model.h"

namespace mocha {

// set_value: records an assignment for a symbol in the current model snapshot.
void Model::set_value(std::string symbol, std::string value) {
    assignments_.emplace(std::move(symbol), std::move(value));
}

} // namespace mocha
