#include <vector>

namespace mocha::core::state {

struct Trail {
    std::vector<int> entries;
};

// drain_trail: clears recorded entries when the trail is no longer needed.
void drain_trail(Trail& trail) {
    trail.entries.clear();
}

} // namespace mocha::core::state
