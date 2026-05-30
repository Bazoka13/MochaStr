#include "term_impl.h"

#include <algorithm>
#include <stdexcept>
#include <sstream>
#include <unordered_set>
#include <utility>
#include <iostream>
#include <assert.h>

#include "core/types/builtin_applications.h"
#include "mocha/core/constants.h"
#include "utils/trace/trace.h"

namespace {

using mocha::Kind;
using SortId = mocha::core::types::SortId;
using mocha::core::types::lookup_builtin_application_sort;
using mocha::core::types::kInvalidSortId;

constexpr void hash_combine(std::size_t& seed, std::size_t value) noexcept {
    seed ^= value + 0x9e3779b9 + (seed << 6U) + (seed >> 2U);
}

constexpr Kind logic_kind_from_enum(mocha::LogicOp op) {
    switch (op) {
    case mocha::LogicOp::And:
        return Kind::AND;
    case mocha::LogicOp::Or:
        return Kind::OR;
    case mocha::LogicOp::Not:
        return Kind::NOT;
    case mocha::LogicOp::Xor:
        return Kind::XOR;
    case mocha::LogicOp::Ite:
        return Kind::ITE;
    case mocha::LogicOp::Eq:
        return Kind::EQ;
    }
    return Kind::Apply;
}

SortId infer_builtin_sort(Kind kind) {
    if (auto sort = lookup_builtin_application_sort(kind)) {
        return *sort;
    }
    return mocha::core::types::kInvalidSortId;
}


} // namespace

namespace mocha::core::term {

// TermKeyHasher::operator(): computes (and caches) the structural hash for a term key.
std::size_t TermKeyHasher::operator()(const TermKey& key) const noexcept {
    if (key.cached_hash != 0) [[likely]] {
        return key.cached_hash;
    }

    std::size_t seed = 0;
    hash_combine(seed, static_cast<std::size_t>(key.kind));
    hash_combine(seed, static_cast<std::size_t>(key.commutative));
    hash_combine(seed, static_cast<std::size_t>(key.sort));
    hash_combine(seed, std::hash<std::string>{}(key.symbol));
    if (key.has_string_value) {
        hash_combine(seed, mocha::utils::mstring::Hasher{}(key.string_value));
    }
    for (const auto child : key.children) {
        hash_combine(seed, child);
    }

    key.cached_hash = seed;
    return seed;
}

// TermManager: initialize with cached Bool literals for convenience.
TermManager::TermManager() {
    true_term_ = make_symbol(std::string(core::constants::kTrueLiteral),
                              core::types::kBoolSortId);
    false_term_ = make_symbol(std::string(core::constants::kFalseLiteral),
                               core::types::kBoolSortId);
}

TermManager::TermManager(core::types::SymbolTable* symbol_table) 
    : symbol_table_(symbol_table) {
    true_term_ = make_symbol(std::string(core::constants::kTrueLiteral),
                              core::types::kBoolSortId);
    false_term_ = make_symbol(std::string(core::constants::kFalseLiteral),
                               core::types::kBoolSortId);
}

TermKey make_symbol_key(const std::string& symbol, SortId sort) {
    TermKey key{Kind::Symbol, symbol, {}, false, sort};
    TermKeyHasher{}(key); // populate cached hash for later reuse
    return key;
}

// make_symbol: interns a symbol node and returns the externally visible term handle.
mocha::Term TermManager::make_symbol(std::string symbol, core::types::SortId sort) {
    const auto* signature = symbol_table_ != nullptr ? symbol_table_->lookup(symbol) : nullptr;
    if (signature != nullptr) {
        if (sort != kInvalidSortId && signature->range != kInvalidSortId && sort != signature->range) {
            throw std::invalid_argument("Symbol " + symbol + " already declared with different sort");
        }
        if (sort == kInvalidSortId) {
            sort = signature->range;
        }
    }
    if (sort != kInvalidSortId && symbol_table_ != nullptr) {
        symbol_table_->declare(symbol, {}, sort);
    }

    // utils::Trace("term") << "Making symbol: " << symbol << " with sort id: " << sort << "\n";

    auto desired_key = make_symbol_key(symbol, sort);
    if (auto it = hashcons_.find(desired_key); it != hashcons_.end()) {
        return mocha::make_term(it->second, this);
    }

    if (sort != kInvalidSortId) {
        auto unsorted_key = make_symbol_key(symbol, kInvalidSortId);
        if (auto it = hashcons_.find(unsorted_key); it != hashcons_.end()) {
            auto id = it->second;
            auto& existing = arena_.mutable_at(id);
            if (existing.sort != kInvalidSortId && existing.sort != sort) {
                throw std::invalid_argument("Symbol " + symbol + " already declared with different sort");
            }

            hashcons_.erase(it);
            existing.sort = sort;
            existing.hash = desired_key.cached_hash;
            hashcons_.emplace(desired_key, id);

            if (auto trail_it = std::find(insertion_trail_.begin(), insertion_trail_.end(), unsorted_key);
                trail_it != insertion_trail_.end()) {
                *trail_it = desired_key;
            }
            return mocha::make_term(id, this);
        }
    }

    TermNode node;
    node.kind = Kind::Symbol;
    node.symbol = desired_key.symbol;
    node.hash = desired_key.cached_hash;
    node.sort = sort;
    return mocha::make_term(intern(std::move(desired_key), std::move(node)), this);
}

// mk_var: creates a fresh intermediate variable with an explicit sort.
mocha::Term TermManager::mk_var(core::types::SortId sort,std::string prefix,bool fresh,bool use_at) {
    if (sort == core::types::kInvalidSortId) {
        throw std::invalid_argument("mk_var requires a valid sort id");
    }
    if(temp_var_counter_.find(prefix)==temp_var_counter_.end()){
        temp_var_counter_[prefix]=0;
    }
    if(!fresh){
        auto tmp = prefix;
        if(prefix[0]!='@'&&use_at){
            tmp = "@"+prefix;
        }
        std::string symbol = tmp + "!n"+std::to_string(temp_var_counter_[prefix]);
        return make_symbol(std::move(symbol), sort);
    }
    temp_var_counter_[prefix]++;
    std::string symbol = "@"+prefix + "!n"+std::to_string(temp_var_counter_[prefix]);
    if(!use_at){
        symbol = prefix + "!n"+std::to_string(temp_var_counter_[prefix]);
    }
    return make_symbol(std::move(symbol), sort);
    // TermKey key{Kind::Symbol, std::move(symbol), {}, false, sort};
    // TermNode node;
    // node.kind = Kind::Symbol;
    // node.symbol = key.symbol;
    // node.hash = TermKeyHasher{}(key);
    // node.sort = key.sort;
    // return mocha::make_term(intern(std::move(key), std::move(node)), this);
}

// make_literal: interns a literal node with the provided payload and sort.
mocha::Term TermManager::make_literal(std::string literal_value,
                                      core::types::SortId sort,
                                      bool bool_value,
                                      utils::mstring string_value) {
    TermKey key{Kind::Literal, std::move(literal_value), {}, false, sort};
    if (sort == core::types::kStringSortId) {
        key.symbol = string_value.encode();
        key.has_string_value = true;
        key.string_value = std::move(string_value);
    }
    if(sort == core::types::kBoolSortId && key.symbol == core::constants::kTrueLiteral){
        return kTrue();
    }
    if(sort == core::types::kBoolSortId && key.symbol == core::constants::kFalseLiteral){
        return kFalse();
    }
    TermNode node;
    node.kind = Kind::Literal;
    node.symbol = key.symbol;
    node.hash = TermKeyHasher{}(key);
    node.sort = key.sort;
    node.bool_value = bool_value;
    if (key.has_string_value) {
        node.has_string_value = true;
        node.string_value = key.string_value;
    }
    return mocha::make_term(intern(std::move(key), std::move(node)), this);
}

// make_logic_application: builds a logic operator application with an explicit logic kind.
mocha::Term TermManager::make_logic_application(mocha::LogicOp op,
                                                std::vector<mocha::TermId> children,
                                                bool commutative) {
    // if (commutative) {
    //     std::sort(children.begin(), children.end());
    // }
    std::string symbol{mocha::logic_op_symbol(op)};
    auto kind = logic_kind_from_enum(op);
    auto sort = infer_builtin_sort(kind);
    if (kind == Kind::ITE && children.size() >= 2) {
        // Propagate the then-branch sort to the ite result.
        sort = arena_.at(children[1]).sort;
    }
    TermKey key{kind, symbol, children, commutative, sort};
    TermNode node;
    node.kind = kind;
    node.symbol = key.symbol;
    node.children = std::move(children);
    node.commutative = commutative;
    node.hash = TermKeyHasher{}(key);
    node.sort = key.sort;
    return mocha::make_term(intern(std::move(key), std::move(node)), this);
}

// make_application: builds (and hash-cons) an application node, sorting children when commutative.
mocha::Term TermManager::make_application(std::string op,
                                          std::vector<mocha::TermId> children,
                                          bool commutative,
                                          Kind hint) {
    // if (commutative) {
    //     std::sort(children.begin(), children.end());
    // }

    if (hint == Kind::Apply && op == "-" && children.size() == 1) {
        hint = Kind::NEG;
    }
    auto kind = mocha::resolve_application_kind(op, hint);
    auto sort = infer_builtin_sort(kind);
    if (kind == Kind::ITE && children.size() >= 2) {
        // Propagate the then-branch sort to the ite result.
        sort = arena_.at(children[1]).sort;
    }
    TermKey key{kind, std::move(op), children, commutative, sort};
    TermNode node;
    node.kind = kind;
    node.symbol = key.symbol;
    node.children = std::move(children);
    node.commutative = commutative;
    node.hash = TermKeyHasher{}(key);
    node.sort = key.sort;
    return mocha::make_term(intern(std::move(key), std::move(node)), this);
}

// push: records a scope marker so later pops can undo arena/hashcons inserts.
void TermManager::push() {
    scope_stack_.push_back(ScopeMarker{arena_.mark(), insertion_trail_.size()});
}

// pop: rewinds the arena and hashcons n times (or until the stack empties).
void TermManager::pop(std::size_t n) {
    while (n-- > 0 && !scope_stack_.empty()) {
        rewind_to_marker(scope_stack_.back());
        scope_stack_.pop_back();
    }
}

// node: convenience overload that unwraps a Term handle before delegating.
TermNode TermManager::node(mocha::Term term) const {
    return node(term.id());
}

// node: fetches the canonical node from the arena by id.
TermNode TermManager::node(mocha::TermId id) const {
    return arena_.at(id);
}

mocha::Term TermManager::kTrue() const noexcept {
    return true_term_;
}

mocha::Term TermManager::kFalse() const noexcept {
    return false_term_;
}

// intern: returns an existing node id if present, otherwise stores the new node.
mocha::TermId TermManager::intern(TermKey key, TermNode node) {
    
    if (hashcons_.find(key) != hashcons_.end()) {
        auto it = hashcons_.find(key);
        return it->second;
    }
    auto id = arena_.allocate(std::move(node));
    increment_child_references(arena_.at(id).children);
    hashcons_.emplace(key, id);
    insertion_trail_.push_back(std::move(key));
    return id;
}

// rewind_to_marker: restores both arena and hashcons to the supplied marker.
void TermManager::rewind_to_marker(const ScopeMarker& marker) {
    auto current_size = arena_.size();
    for (std::size_t idx = marker.arena_mark; idx < current_size; ++idx) {
        mocha::TermId id = static_cast<mocha::TermId>(idx);
        auto node = arena_.at(id);
        decrement_child_references(node.children);
    }

    arena_.rewind(marker.arena_mark);
    while (insertion_trail_.size() > marker.table_mark) {
        hashcons_.erase(insertion_trail_.back());
        insertion_trail_.pop_back();
    }
}

void TermManager::increment_child_references(const std::vector<mocha::TermId>& children) {
    for (auto child : children) {
        if (child == mocha::kInvalidTermId) {
            continue;
        }
        auto& node = arena_.mutable_at(child);
        ++node.reference_count;
    }
}

void TermManager::decrement_child_references(const std::vector<mocha::TermId>& children) {
    for (auto child : children) {
        if (child == mocha::kInvalidTermId) {
            continue;
        }
        auto& node = arena_.mutable_at(child);
        if (node.reference_count > 0) {
            --node.reference_count;
        }
    }
}

mocha::Term TermManager::mk_and(const std::vector<mocha::Term>& children_terms) {
    std::vector<mocha::TermId> children;
    children.reserve(children_terms.size());
    // bool has_false=false;
    for (const auto& t : children_terms) {
        // if(term_is_variable(t)){
        //    continue;
        // }
        // if(t==this->kFalse())has_false = true;
        children.push_back(t.id());
    }
    // for (const auto& t : children_terms) {
    //     if(term_is_variable(t)){
    //        children.push_back(t.id());
    //     }
    // }
    // if(has_false)return this->kFalse();
    return make_logic_application(mocha::LogicOp::And, std::move(children), true);
}

mocha::Term TermManager::mk_or(const std::vector<mocha::Term>& children_terms) {
    std::vector<mocha::TermId> children;
    children.reserve(children_terms.size());
    for (const auto& t : children_terms) {
        // if(term_is_variable(t)){
        //    continue;
        // }
        children.push_back(t.id());
    }
    // for (const auto& t : children_terms) {
    //     if(term_is_variable(t)){
    //         children.push_back(t.id());
    //     }
    // }
    return make_logic_application(mocha::LogicOp::Or, std::move(children), true);
}

mocha::Term TermManager::mk_not(mocha::Term child) {
    return make_logic_application(mocha::LogicOp::Not, {child.id()}, false);
}

mocha::Term TermManager::mk_xor(const std::vector<mocha::Term>& children_terms) {
    std::vector<mocha::TermId> children;
    children.reserve(children_terms.size());
    for (const auto& t : children_terms) {
        children.push_back(t.id());
    }
    return make_logic_application(mocha::LogicOp::Xor, std::move(children), true);
}

mocha::Term TermManager::mk_ite(mocha::Term condition, mocha::Term then_term, mocha::Term else_term) {
    return make_logic_application(
        mocha::LogicOp::Ite, {condition.id(), then_term.id(), else_term.id()}, false);
}

mocha::Term TermManager::mk_eq(mocha::Term lhs, mocha::Term rhs) {
    // if(lhs.id()>rhs.id()){
    //     std::swap(lhs,rhs);
    // }
    return make_logic_application(mocha::LogicOp::Eq, {lhs.id(), rhs.id()}, true);
}

mocha::Term TermManager::mk_lt(mocha::Term lhs, mocha::Term rhs) {
    // std::cout<<term_to_string(lhs)<<" "<<term_to_string(rhs)<<"\n";
    // if(term_kind(lhs)==Kind::STR_LENGTH&&term_is_int_literal(rhs)&&term_int_value(rhs)==4){
    //     assert(0);
    // }
    return make_application("<", {lhs.id(), rhs.id()}, false, Kind::LT);
}

mocha::Term TermManager::mk_gt(mocha::Term lhs, mocha::Term rhs) {
    return make_application(">", {lhs.id(), rhs.id()}, false, Kind::GT);
}

mocha::Term TermManager::mk_leq(mocha::Term lhs, mocha::Term rhs) {
    return make_application("<=", {lhs.id(), rhs.id()}, false, Kind::LEQ);
}

mocha::Term TermManager::mk_geq(mocha::Term lhs, mocha::Term rhs) {
    return make_application(">=", {lhs.id(), rhs.id()}, false, Kind::GEQ);
}

mocha::Term TermManager::mk_sub(mocha::Term lhs, mocha::Term rhs) {
    return make_application("-", {lhs.id(), rhs.id()}, false, Kind::SUB);
}

mocha::Term TermManager::mk_add(mocha::Term lhs, mocha::Term rhs) {
    // if(lhs.id()<rhs.id()){
    //     std::swap(lhs,rhs);
    // }
    return make_application("+", {lhs.id(), rhs.id()}, true,Kind::ADD);
}
mocha::Term TermManager::mk_mul(mocha::Term lhs, mocha::Term rhs) {
    if(lhs.id()<rhs.id()){
        std::swap(lhs,rhs);
    }
    return make_application("*", {lhs.id(), rhs.id()}, true,Kind::MUL);
}
mocha::Term TermManager::mk_add(const std::vector<mocha::Term>& terms,bool sorted) {
    std::vector<mocha::TermId> children;
    children.reserve(terms.size());
    for (const auto& t : terms) {
        children.push_back(t.id());
    }
    if(sorted){
        std::sort(children.begin(), children.end());
    }
    return make_application("+", std::move(children), true,Kind::ADD);
}
mocha::Term TermManager::mk_mul(const std::vector<mocha::Term>& terms,bool sorted) {
    std::vector<mocha::TermId> children;
    children.reserve(terms.size());
    for (const auto& t : terms) {
        children.push_back(t.id());
    }
    if(sorted){
        std::sort(children.begin(), children.end());
    }
    return make_application("*", std::move(children), true,Kind::MUL);
}
mocha::Term TermManager::mk_str_concat(const std::vector<Term>& children) {
    assert(!children.empty());
    if(children.size()==1){
        return children[0];
    }
    std::vector<mocha::TermId> ids;
    for (const auto& c : children) {
        ids.push_back(c.id());
    }
    return make_application("str.++", ids, false, Kind::STR_CONCAT);
}
    
mocha::Term TermManager::mk_str_length(mocha::Term str) {
    if(term_is_string_literal(str)){
        int tmp = term_string_value(str).size();
        return make_literal(std::to_string(tmp), core::types::kIntSortId, false);
    }
    return make_application("str.len", {str.id()}, false, Kind::STR_LENGTH);
}

mocha::Term TermManager::mk_substr(mocha::Term str, mocha::Term start, mocha::Term len) {
    return make_application("str.substr", {str.id(), start.id(), len.id()}, false, Kind::STR_SUBSTR);
}

mocha::Term TermManager::mk_int(int value) {
    return make_literal(std::to_string(value), core::types::kIntSortId, false);
}

mocha::Term TermManager::mk_char_at(mocha::Term str, mocha::Term index) {
    return make_application("str.at", {str.id(), index.id()}, false, Kind::STR_AT);
}

mocha::Term TermManager::mk_str_contains(mocha::Term haystack, mocha::Term needle) {
    return make_application("str.contains", {haystack.id(), needle.id()}, false, Kind::STR_CONTAINS);
}

mocha::Term TermManager::mk_str_prefixof(mocha::Term prefix, mocha::Term str) {
    return make_application("str.prefixof", {prefix.id(), str.id()}, false, Kind::STR_PREFIXOF);
}

mocha::Term TermManager::mk_str_suffixof(mocha::Term suffix, mocha::Term str) {
    return make_application("str.suffixof", {suffix.id(), str.id()}, false, Kind::STR_SUFFIXOF);
}

mocha::Term TermManager::mk_str_indexof(mocha::Term haystack, mocha::Term needle) {
    return make_application("str.indexof", {haystack.id(), needle.id()}, false, Kind::STR_INDEXOF);
}

mocha::Term TermManager::mk_str_indexof(mocha::Term haystack, mocha::Term needle, mocha::Term start) {
    return make_application("str.indexof", {haystack.id(), needle.id(), start.id()}, false, Kind::STR_INDEXOF);
}

mocha::Term TermManager::mk_str_replace(mocha::Term str, mocha::Term target, mocha::Term replacement) {
    return make_application("str.replace", {str.id(), target.id(), replacement.id()}, false, Kind::STR_REP);
}
mocha::Term TermManager::mk_str_replace_all(mocha::Term str, mocha::Term target, mocha::Term replacement) {
    return make_application("str.replace_all", {str.id(), target.id(), replacement.id()}, false, Kind::STR_REP_ALL);
}

mocha::Term TermManager::mk_str_in_re(mocha::Term str, mocha::Term re) {
    return make_application("str.in_re", {str.id(), re.id()}, false, Kind::STR_IN_RE);
}

mocha::Term TermManager::mk_re_inter(const std::vector<mocha::Term>& inter) {
    std::vector<mocha::TermId> ids;
    ids.reserve(inter.size());
    for (const auto& t : inter) {
        ids.push_back(t.id());
    }
    return make_application("re.inter", std::move(ids), true, Kind::RE_INTER);
}
mocha::Term TermManager::mk_re_union(const std::vector<mocha::Term>& union_terms) {
    std::vector<mocha::TermId> ids;
    ids.reserve(union_terms.size());
    for (const auto& t : union_terms) {
        ids.push_back(t.id());
    }
    return make_application("re.union", std::move(ids), true, Kind::RE_UNION);
}
mocha::Term TermManager::mk_re_concat(const std::vector<mocha::Term>& concat_terms) {
    std::vector<mocha::TermId> ids;
    ids.reserve(concat_terms.size());
    for (const auto& t : concat_terms) {
        ids.push_back(t.id());
    }
    return make_application("re.++", std::move(ids), false, Kind::RE_CONCAT);
}

mocha::Term TermManager::mk_re_comp(mocha::Term re) {
    return make_application("re.comp", {re.id()}, false, Kind::RE_COMP);
}

mocha::Term TermManager::mk_re_none() {
    return make_application("re.none", {}, false, Kind::RE_NONE);
}
mocha::Term TermManager::mk_str_to_re(mocha::Term str) {
    return make_application("str.to_re", {str.id()}, false, Kind::STR_TO_RE);
}

mocha::Term TermManager::mk_re_star(mocha::Term re) {
    return make_application("re.*", {re.id()}, false, Kind::RE_STAR);
}
mocha::Term TermManager::mk_re_allchar() {
    return make_application("re.allchar", {}, false, Kind::RE_ALLCHAR);
}

mocha::Term TermManager::mk_term_with_kind(Kind kind,const std::vector<Term>& children){
    auto require_arity = [&](std::size_t arity, const char* opname) {
        if (children.size() != arity) {
            throw std::invalid_argument(std::string(opname) + " operator requires exactly " +
                                        std::to_string(arity) + " children");
        }
    };
    auto child_ids = [&]() {
        std::vector<mocha::TermId> ids;
        ids.reserve(children.size());
        for (const auto& child : children) {
            ids.push_back(child.id());
        }
        return ids;
    };

    switch (kind) {
    case Kind::AND:
        return mk_and(children);
    case Kind::OR:
        return mk_or(children);
    case Kind::NOT:
        require_arity(1, "NOT");
        return mk_not(children[0]);
    case Kind::DISTINCT:
        if (children.size() < 2) {
            throw std::invalid_argument("DISTINCT operator requires at least two children");
        }
        return make_application("distinct", child_ids(), true, Kind::DISTINCT);
    case Kind::XOR:
        return mk_xor(children);
    case Kind::ITE:
        require_arity(3, "ITE");
        return mk_ite(children[0],children[1],children[2]);
    case Kind::EQ:
        require_arity(2, "EQ");
        return mk_eq(children[0],children[1]);
    case Kind::LT:
        require_arity(2, "LT");
        return mk_lt(children[0],children[1]);
    case Kind::GT:
        require_arity(2, "GT");
        return mk_gt(children[0],children[1]);
    case Kind::LEQ:
        require_arity(2, "LEQ");
        return mk_leq(children[0],children[1]);
    case Kind::GEQ:
        require_arity(2, "GEQ");
        return mk_geq(children[0],children[1]);
    case Kind::ADD:
        return mk_add(children);
    case Kind::SUB:
        require_arity(2, "SUB");
        return mk_sub(children[0],children[1]);
    case Kind::NEG:
        require_arity(1, "NEG");
        return make_application("-", {children[0].id()}, false, Kind::NEG);
    case Kind::MUL:
        return mk_mul(children);
    case Kind::DIV:
        require_arity(2, "DIV");
        return make_application("/", {children[0].id(), children[1].id()}, false, Kind::DIV);
    case Kind::INT_DIV:
        require_arity(2, "INT_DIV");
        return make_application("div", {children[0].id(), children[1].id()}, false, Kind::INT_DIV);
    case Kind::MOD:
        require_arity(2, "MOD");
        return make_application("mod", {children[0].id(), children[1].id()}, false, Kind::MOD);
    case Kind::ABS:
        require_arity(1, "ABS");
        return make_application("abs", {children[0].id()}, false, Kind::ABS);
    case Kind::STR_CONCAT:
        return mk_str_concat(children);
    case Kind::STR_LENGTH:
        require_arity(1, "STR_LENGTH");
        return mk_str_length(children[0]);
    case Kind::STR_LT:
        require_arity(2, "STR_LT");
        return make_application("str.<", {children[0].id(), children[1].id()}, false, Kind::STR_LT);
    case Kind::STR_LEQ:
        require_arity(2, "STR_LEQ");
        return make_application("str.<=", {children[0].id(), children[1].id()}, false, Kind::STR_LEQ);
    case Kind::STR_SUBSTR:
        require_arity(3, "STR_SUBSTR");
        return mk_substr(children[0], children[1], children[2]);
    case Kind::STR_AT:
        require_arity(2, "STR_AT");
        return mk_char_at(children[0], children[1]);
    case Kind::STR_PREFIXOF:
        require_arity(2, "STR_PREFIXOF");
        return mk_str_prefixof(children[0], children[1]);
    case Kind::STR_SUFFIXOF:
        require_arity(2, "STR_SUFFIXOF");
        return mk_str_suffixof(children[0], children[1]);
    case Kind::STR_CONTAINS:
        require_arity(2, "STR_CONTAINS");
        return mk_str_contains(children[0], children[1]);
    case Kind::STR_INDEXOF:
        if (children.size() == 2) {
            return mk_str_indexof(children[0], children[1]);
        }
        if (children.size() == 3) {
            return mk_str_indexof(children[0], children[1], children[2]);
        }
        throw std::invalid_argument("STR_INDEXOF operator requires two or three children");
    case Kind::STR_REP:
        require_arity(3, "STR_REP");
        return mk_str_replace(children[0], children[1], children[2]);
    case Kind::STR_REP_ALL:
        require_arity(3, "STR_REP_ALL");
        return mk_str_replace_all(children[0], children[1], children[2]);
    case Kind::STR_REP_RE:
        require_arity(3, "STR_REP_RE");
        return make_application("str.replace_re", {children[0].id(), children[1].id(), children[2].id()}, false, Kind::STR_REP_RE);
    case Kind::STR_REP_RE_ALL:
        require_arity(3, "STR_REP_RE_ALL");
        return make_application("str.replace_re_all", {children[0].id(), children[1].id(), children[2].id()}, false, Kind::STR_REP_RE_ALL);
    case Kind::STR_TO_INT:
        require_arity(1, "STR_TO_INT");
        return make_application("str.to_int", {children[0].id()}, false, Kind::STR_TO_INT);
    case Kind::STR_FROM_INT:
        require_arity(1, "STR_FROM_INT");
        return make_application("str.from_int", {children[0].id()}, false, Kind::STR_FROM_INT);
    case Kind::STR_TO_REAL:
        require_arity(1, "STR_TO_REAL");
        return make_application("str.to_real", {children[0].id()}, false, Kind::STR_TO_REAL);
    case Kind::STR_FROM_REAL:
        require_arity(1, "STR_FROM_REAL");
        return make_application("str.from_real", {children[0].id()}, false, Kind::STR_FROM_REAL);
    case Kind::STR_TO_CODE:
        require_arity(1, "STR_TO_CODE");
        return make_application("str.to_code", {children[0].id()}, false, Kind::STR_TO_CODE);
    case Kind::STR_FROM_CODE:
        require_arity(1, "STR_FROM_CODE");
        return make_application("str.from_code", {children[0].id()}, false, Kind::STR_FROM_CODE);
    case Kind::STR_IS_DIGIT:
        require_arity(1, "STR_IS_DIGIT");
        return make_application("str.is_digit", {children[0].id()}, false, Kind::STR_IS_DIGIT);
    case Kind::STR_TO_RE:
        require_arity(1, "STR_TO_RE");
        return mk_str_to_re(children[0]);
    case Kind::STR_IN_RE:
        require_arity(2, "STR_IN_RE");
        return mk_str_in_re(children[0], children[1]);
    case Kind::RE_NONE:
        require_arity(0, "RE_NONE");
        return mk_re_none();
    case Kind::RE_ALL:
        require_arity(0, "RE_ALL");
        return mk_re_all();
    case Kind::RE_ALLCHAR:
        require_arity(0, "RE_ALLCHAR");
        return mk_re_allchar();
    case Kind::RE_CONCAT:
        return mk_re_concat(children);
    case Kind::RE_UNION:
        return mk_re_union(children);
    case Kind::RE_INTER:
        return mk_re_inter(children);
    case Kind::RE_STAR:
        require_arity(1, "RE_STAR");
        return mk_re_star(children[0]);
    case Kind::RE_PLUS:
        require_arity(1, "RE_PLUS");
        return make_application("re.+", {children[0].id()}, false, Kind::RE_PLUS);
    case Kind::RE_OPT:
        require_arity(1, "RE_OPT");
        return make_application("re.opt", {children[0].id()}, false, Kind::RE_OPT);
    case Kind::RE_RANGE:
        require_arity(2, "RE_RANGE");
        return mk_re_range(children[0], children[1]);
    case Kind::RE_COMP:
        require_arity(1, "RE_COMP");
        return mk_re_comp(children[0]);
    case Kind::RE_DIFF:
        require_arity(2, "RE_DIFF");
        return make_application("re.diff", {children[0].id(), children[1].id()}, false, Kind::RE_DIFF);
    case Kind::RE_LOOP:
        require_arity(3, "RE_LOOP");
        return make_application("re.loop", child_ids(), false, Kind::RE_LOOP);
    case Kind::RE_POW:
        require_arity(2, "RE_POW");
        return make_application("re.^", {children[0].id(), children[1].id()}, false, Kind::RE_POW);
    case Kind::STR_TO_UPPER:
        require_arity(1, "STR_TO_UPPER");
        return make_application("str.to_upper", {children[0].id()}, false, Kind::STR_TO_UPPER);
    case Kind::STR_TO_LOWER:
        require_arity(1, "STR_TO_LOWER");
        return make_application("str.to_lower", {children[0].id()}, false, Kind::STR_TO_LOWER);
    case Kind::STR_REV:
        require_arity(1, "STR_REV");
        return make_application("str.reverse", {children[0].id()}, false, Kind::STR_REV);
    case Kind::Symbol:
    case Kind::Literal:
    case Kind::DefinedFunc:
    case Kind::Apply:
        break;
    }
    throw std::invalid_argument("mk_term_with_kind does not support non-application kind");
}



void TermManager::recalculate_reference_counts() {
    for (std::size_t idx = 1; idx < arena_.size(); ++idx) {
        auto id = static_cast<mocha::TermId>(idx);
        auto& node = arena_.mutable_at(id);
        node.reference_count = 0;
    }

    for (std::size_t idx = 1; idx < arena_.size(); ++idx) {
        auto id = static_cast<mocha::TermId>(idx);
        auto node = arena_.at(id);
        increment_child_references(node.children);
    }
}

std::string TermManager::visualize_terms_as_dot(const std::vector<mocha::Term>& terms) const {
    std::ostringstream out;
    out << "digraph Terms {\n";
    out << "    rankdir=LR;\n";

    std::unordered_set<mocha::TermId> visited;
    std::vector<mocha::TermId> worklist;
    worklist.reserve(terms.size());

    for (auto term : terms) {
        if (!term.valid() || term.context() != this) {
            continue;
        }
        worklist.push_back(term.id());
    }

    auto escape_label = [](const std::string& text) {
        std::string escaped;
        escaped.reserve(text.size());
        for (char ch : text) {
            switch (ch) {
            case '"':
                escaped += "\\\"";
                break;
            case '\n':
            case '\r':
                escaped += "\\n";
                break;
            default:
                escaped.push_back(ch);
                break;
            }
        }
        return escaped;
    };

    auto describe_node = [&](TermNode node, mocha::TermId id) {
        std::ostringstream label;
        switch (node.kind) {
        case Kind::Symbol:
            label << "symbol: " << node.symbol;
            break;
        case Kind::Literal:
            label << "literal: " << node.symbol;
            if (node.sort != core::types::kInvalidSortId) {
                label << " :#" << node.sort;
            }
            if (node.sort == core::types::kBoolSortId) {
                label << " (" << (node.bool_value ? "true" : "false") << ')';
            }
            break;
        default:
            label << node.symbol;
            label << " [" << static_cast<int>(node.kind) << ']';
            if (node.commutative) {
                label << " [commutative]";
            }
            break;
        }
        label << "\\nid=" << id;
        return escape_label(label.str());
    };

    std::vector<std::pair<mocha::TermId, std::string>> node_labels;
    std::vector<std::pair<mocha::TermId, mocha::TermId>> edges;

    while (!worklist.empty()) {
        auto id = worklist.back();
        worklist.pop_back();
        if (id == mocha::kInvalidTermId) {
            continue;
        }
        if (!visited.insert(id).second) {
            continue;
        }
        auto node = arena_.at(id);
        node_labels.emplace_back(id, describe_node(node, id));
        for (auto child : node.children) {
            if (child == mocha::kInvalidTermId) {
                continue;
            }
            edges.emplace_back(id, child);
            worklist.push_back(child);
        }
    }

    for (const auto& [id, label] : node_labels) {
        out << "    n" << id << " [label=\"" << label << "\"];\n";
    }
    for (const auto& [parent, child] : edges) {
        out << "    n" << parent << " -> n" << child;
        out << ";\n";
    }
    out << "}\n";
    return out.str();
}

mocha::Sort TermManager::describe_sort(core::types::SortId sort_id) const {
    if (sort_id == core::types::kInvalidSortId) {
        return {};
    }
    if (sort_manager_ == nullptr) {
        throw std::logic_error("TermManager is not bound to a SortManager");
    }
    return sort_manager_->describe(sort_id);
}

} // namespace mocha::core::term
