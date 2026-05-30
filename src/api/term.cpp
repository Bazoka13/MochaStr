#include "mocha/api/term.h"

#include <cstdlib>
#include <initializer_list>
#include <stdexcept>
#include <unordered_map>
#include <iostream>

#include "core/term/term_impl.h"
#include "core/types/type_system.h"
#include "mocha/utils/parsing.h"
#include "utils/trace/trace.h"

namespace {

using mocha::Sort;
using mocha::Term;
using mocha::TermId;
using mocha::Kind;
using mocha::TermView;
using mocha::core::term::TermManager;
using mocha::core::term::TermNode;
using mocha::core::types::SortId;
using mocha::core::types::kBoolSortId;
using mocha::core::types::kIntSortId;
using mocha::core::types::kRealSortId;
using mocha::core::types::kStringSortId;
using mocha::core::types::kInvalidSortId;
using mocha::core::types::kRegLanSortId;

constexpr std::string_view logic_symbol_from_enum(mocha::LogicOp op) {
    switch (op) {
    case mocha::LogicOp::And:
        return "and";
    case mocha::LogicOp::Or:
        return "or";
    case mocha::LogicOp::Not:
        return "not";
    case mocha::LogicOp::Xor:
        return "xor";
    case mocha::LogicOp::Ite:
        return "ite";
    case mocha::LogicOp::Eq:
        return "=";
    }
    return "";
}

const TermManager* require_manager(Term term) {
    auto context = term.context();
    if (context == nullptr) {
        throw std::invalid_argument("Term does not provide an inspection context");
    }
    return static_cast<const TermManager*>(context);
}

TermNode fetch_node(Term term) {
    if (!term.valid()) {
        
        throw std::invalid_argument("Cannot inspect an invalid term");
    }
    return require_manager(term)->node(term.id());
}

double parse_real(const std::string& text) {
    char* parse_end = nullptr;
    double value = std::strtod(text.c_str(), &parse_end);
    if (parse_end == nullptr || *parse_end != '\0') {
        throw std::invalid_argument("Literal value is not a valid real");
    }
    return value;
}

bool has_sort(TermNode node, SortId expected) {
    return node.kind == Kind::Literal && node.sort == expected;
}

void ensure_literal_sort(TermNode node, SortId sort, const char* description) {
    if (node.kind != Kind::Literal || node.sort != sort) {
        throw std::invalid_argument(description);
    }
}

std::vector<Term> build_children(Term term, TermNode node) {
    std::vector<Term> children;
    children.reserve(node.children.size());
    for (const auto child_id : node.children) {
        children.emplace_back(child_id, term.context());
    }
    return children;
}

bool has_prefix(std::string_view text, std::string_view prefix) {
    return text.size() >= prefix.size() && text.substr(0, prefix.size()) == prefix;
}

bool match_any(std::string_view symbol, std::initializer_list<std::string_view> options) {
    for (auto choice : options) {
        if (symbol == choice) {
            return true;
        }
    }
    return false;
}

mocha::TermTheory classify_sort(SortId sort_id) {
    if (sort_id == kBoolSortId) {
        return mocha::TermTheory::Bool;
    }
    if (sort_id == kIntSortId || sort_id == kRealSortId) {
        return mocha::TermTheory::Arith;
    }
    if (sort_id == kStringSortId||sort_id == kRegLanSortId) {
        return mocha::TermTheory::String;
    }
    return mocha::TermTheory::Unknown;
}

mocha::TermTheory classify_symbol(std::string_view symbol) {
    if (match_any(symbol, {"and", "or", "not", "xor", "=>"})) {
        return mocha::TermTheory::Bool;
    }
    if (match_any(symbol, {"+", "-", "*", "div", "mod", "<", "<=", ">", ">=", "abs"})) {
        return mocha::TermTheory::Arith;
    }
    if (match_any(symbol,
                  {"str.++",
                   "str.len",
                   "str.substr",
                   "str.at",
                   "str.contains",
                   "str.prefixof",
                   "str.suffixof",
                   "str.replace",
                   "str.to_int",
                   "int.to_str",
                   "str.in_re",
                   "str.to_code"}) ||
        has_prefix(symbol, "str.")) {
        return mocha::TermTheory::String;
    }
    if (symbol == "true" || symbol == "false") {
        return mocha::TermTheory::Bool;
    }
    return mocha::TermTheory::Core;
}

std::string quote_string_literal(const mocha::utils::mstring& value) {
    std::string encoded = value.encode();
    std::string result;
    result.reserve(encoded.size() + 2);
    result.push_back('"');
    result += encoded;
    result.push_back('"');
    return result;
}

std::string sort_to_string(const Sort& sort) {
    if (!sort.valid()) {
        return "<invalid-sort>";
    }
    std::string base;
    if (!sort.indices().empty()) {
        base = "(_ " + sort.symbol();
        for (auto idx : sort.indices()) {
            base.push_back(' ');
            base += std::to_string(idx);
        }
        base.push_back(')');
    } else {
        base = sort.symbol();
    }

    if (sort.arguments().empty()) {
        return base;
    }

    std::string rendered = "(" + base;
    for (const auto& arg : sort.arguments()) {
        rendered.push_back(' ');
        rendered += sort_to_string(arg);
    }
    rendered.push_back(')');
    return rendered;
}

Kind lookup_kind_from_symbol(std::string_view op) {
    using Map = std::unordered_map<std::string_view, Kind, std::hash<std::string_view>, std::equal_to<>>;
    static const Map kOpKindMap{
        {"=", Kind::EQ},
        {"distinct", Kind::DISTINCT},
        {"xor", Kind::XOR},
        {"or", Kind::OR},
        {"and", Kind::AND},
        {"not", Kind::NOT},
        {"ite", Kind::ITE},
        {"+", Kind::ADD},
        {"-", Kind::SUB},
        {"*", Kind::MUL},
        {"div", Kind::INT_DIV},
        {"mod", Kind::MOD},
        {"abs", Kind::ABS},
        {"<", Kind::LT},
        {"<=", Kind::LEQ},
        {">", Kind::GT},
        {">=", Kind::GEQ},
        // String ops
        {"str.++", Kind::STR_CONCAT},
        {"str.len", Kind::STR_LENGTH},
        {"str.<", Kind::STR_LT},
        {"str.<=", Kind::STR_LEQ},
        {"str.substr", Kind::STR_SUBSTR},
        {"str.at", Kind::STR_AT},
        {"str.prefixof", Kind::STR_PREFIXOF},
        {"str.suffixof", Kind::STR_SUFFIXOF},
        {"str.contains", Kind::STR_CONTAINS},
        {"str.indexof", Kind::STR_INDEXOF},
        {"str.replace", Kind::STR_REP},
        {"str.replace_all", Kind::STR_REP_ALL},
        {"str.replace_re", Kind::STR_REP_RE},
        {"str.replace_re_all", Kind::STR_REP_RE_ALL},
        {"str.to_int", Kind::STR_TO_INT},
        {"str.to_real", Kind::STR_TO_REAL},
        {"str.from_int", Kind::STR_FROM_INT},
        {"str.from_real", Kind::STR_FROM_REAL},
        {"str.to_code", Kind::STR_TO_CODE},
        {"str.from_code", Kind::STR_FROM_CODE},
        {"str.is_digit", Kind::STR_IS_DIGIT},
        {"str.to_re", Kind::STR_TO_RE},
        {"str.in_re", Kind::STR_IN_RE},
        {"re.none", Kind::RE_NONE},
        {"re.all", Kind::RE_ALL},
        {"re.allchar", Kind::RE_ALLCHAR},
        {"re.++", Kind::RE_CONCAT},
        {"re.union", Kind::RE_UNION},
        {"re.inter", Kind::RE_INTER},
        {"re.*", Kind::RE_STAR},
        {"re.+", Kind::RE_PLUS},
        {"re.opt", Kind::RE_OPT},
        {"re.range", Kind::RE_RANGE},
        {"re.comp", Kind::RE_COMP},
        {"re.diff", Kind::RE_DIFF},
        {"re.loop", Kind::RE_LOOP},
        {"re.^", Kind::RE_POW},
        {"str.to_upper", Kind::STR_TO_UPPER},
        {"str.to_lower", Kind::STR_TO_LOWER},
        {"str.reverse", Kind::STR_REV},
    };
    if (auto it = kOpKindMap.find(op); it != kOpKindMap.end()) {
        return it->second;
    }
    return Kind::Apply;
}

} // namespace

namespace mocha {

Kind kind_from_symbol(std::string_view op) {
    return lookup_kind_from_symbol(op);
}

Kind resolve_application_kind(std::string_view op, Kind hint) {
    if (hint == Kind::NEG) {
        return Kind::NEG;
    }
    auto mapped = lookup_kind_from_symbol(op);
    if (mapped != Kind::Apply) {
        return mapped;
    }
    if (hint == Kind::DefinedFunc) {
        return Kind::DefinedFunc;
    }
    if (hint != Kind::Symbol && hint != Kind::Literal && hint != Kind::Apply) {
        return hint;
    }
    return Kind::Apply;
}

// make_term: lightweight helper to wrap a raw id/context into a Term handle.
Term make_term(TermId id, const void* context) {
    return Term{id, context};
}

// describe_term: materializes a structural view of the underlying term node.
TermView describe_term(Term term) {
    if (!term.valid()) {
        throw std::invalid_argument("Cannot inspect an invalid term");
    }
    const auto* manager = require_manager(term);
    auto node = manager->node(term.id());
    TermView view;
    view.kind = node.kind;
    view.sort = node.sort;
    view.symbol = node.symbol;
    view.children = build_children(term, node);
    view.commutative = node.commutative;
    const bool has_sort_descriptor =
        node.sort != kInvalidSortId && manager->sort_manager() != nullptr;
    view.has_sort = has_sort_descriptor;
    if (has_sort_descriptor) {
        view.sort_descriptor = manager->describe_sort(node.sort);
    }
    if (node.kind == Kind::Literal) {
        view.literal.has_sort = has_sort_descriptor;
        view.literal.sort_id = node.sort;
        if (view.literal.has_sort) {
            view.literal.sort = view.sort_descriptor;
        }
        view.literal.bool_value = node.bool_value;
        view.literal.text = node.symbol;
        view.literal.has_string_value = node.has_string_value;
        if (node.has_string_value) {
            view.literal.string_value = node.string_value;
        }
    }
    return view;
}

// term_kind: returns the high-level category of the given term (symbol/literal/app).
Kind term_kind(Term term) {
    return fetch_node(term).kind;
}

// term_sort: returns the described sort for the term, or an invalid sort if unknown.
Sort term_sort(Term term) {
    auto node = fetch_node(term);
    const auto* manager = require_manager(term);
    if (manager->sort_manager() == nullptr) {
        throw std::logic_error("TermManager is not bound to a SortManager");
    }
    if (node.sort == kInvalidSortId) {
        return {};
    }
    return manager->describe_sort(node.sort);
}

bool term_is_bool(Term term) {
    return fetch_node(term).sort == kBoolSortId;
}

bool term_is_int(Term term) {
    return fetch_node(term).sort == kIntSortId;
}

bool term_is_real(Term term) {
    return fetch_node(term).sort == kRealSortId;
}

bool term_is_string(Term term) {
    return fetch_node(term).sort == kStringSortId;
}

bool term_is_reglan(Term term) {
    return fetch_node(term).sort == kRegLanSortId;
}

// term_symbol: retrieves the textual symbol backing the term.
std::string term_symbol(Term term) {
    return fetch_node(term).symbol;
}

// term_children: returns the immediate children terms for an application node.
std::vector<Term> term_children(Term term) {
    return build_children(term, fetch_node(term));
}

std::size_t term_reference_count(Term term) {
    return fetch_node(term).reference_count;
}

// term_is_literal: checks whether the term node is a literal of any sort.
bool term_is_literal(Term term) {
    return fetch_node(term).kind == Kind::Literal;
}

bool term_is_variable(Term term) {
    //todo: weird check for variable
    auto manager = require_manager(term);
    if(term==manager->kTrue()||term==manager->kFalse()){
        return false;
    }
    //todo: need to refactor
    if(term_is_literal(term)){
        return false;
    }
    return manager->symbol_table()->contains(fetch_node(term).symbol);
}


// term_is_literal_of_sort: true when the term is a literal with the given sort tag.
bool term_is_literal_of_sort(Term term, SortId sort_id) {
    auto node = fetch_node(term);
    
    return node.kind == Kind::Literal && node.sort == sort_id;
}

// term_is_bool_literal: convenience wrapper for Bool literals.
bool term_is_bool_literal(Term term) {
    return term_is_literal_of_sort(term, kBoolSortId);
}

// term_is_string_literal: convenience wrapper for String literals.
bool term_is_string_literal(Term term) {
    return term_is_literal_of_sort(term, kStringSortId);
}


bool term_is_reglan_literal(Term term) {
    return term_is_literal_of_sort(term, kRegLanSortId);
}

// term_is_int_literal: convenience wrapper for Int literals.
bool term_is_int_literal(Term term) {
    return term_is_literal_of_sort(term, kIntSortId);
}

// term_is_real_literal: convenience wrapper for Real literals.
bool term_is_real_literal(Term term) {
    return term_is_literal_of_sort(term, kRealSortId);
}

// term_literal_sort: returns the sort descriptor attached to the literal.
Sort term_literal_sort(Term term) {
    auto node = fetch_node(term);
    if (node.kind != Kind::Literal) {
        throw std::invalid_argument("Term is not a literal");
    }
    const auto* manager = require_manager(term);
    if (manager->sort_manager() == nullptr) {
        throw std::logic_error("TermManager is not bound to a SortManager");
    }
    if (node.sort == kInvalidSortId) {
        throw std::invalid_argument("Literal sort is unknown");
    }
    return manager->describe_sort(node.sort);
}

// term_bool_value: reads the Boolean payload from a Bool literal.
bool term_bool_value(Term term) {
    auto node = fetch_node(term);
    ensure_literal_sort(node, kBoolSortId, "Term is not a Boolean literal");
    return node.bool_value;
}

// term_literal_text: returns the literal's raw textual representation.
std::string_view term_literal_text(Term term) {
    return fetch_node(term).symbol;
}

// term_string_value: returns the decoded string literal payload.
utils::mstring term_string_value(Term term) {
    auto node = fetch_node(term);
    ensure_literal_sort(node, kStringSortId, "Term is not a string literal");
    if (!node.has_string_value) {
        throw std::logic_error("String literal missing mstring payload");
    }
    return node.string_value;
}

// term_int_value: parses the literal text as a signed 64-bit integer.
std::int64_t term_int_value(Term term) {
    auto node = fetch_node(term);
    ensure_literal_sort(node, kIntSortId, "Term is not an integer literal");
    return mocha::utils::parsing::parse_int64(node.symbol);
}

// term_real_value: parses the literal text as a double-precision value.
double term_real_value(Term term) {
    auto node = fetch_node(term);
    ensure_literal_sort(node, kRealSortId, "Term is not a real literal");
    return parse_real(node.symbol);
}

std::string literal_to_string(Term term) {
    if (!term_is_literal(term)) {
        throw std::invalid_argument("Term is not a literal");
    }
    if (term_is_string_literal(term)) {
        return quote_string_literal(term_string_value(term));
    }
    return std::string(term_literal_text(term));
}

std::string term_to_string(Term term) {
    if (!term.valid()) {
        return "<invalid-term>";
    }
    auto view = describe_term(term);
    auto pick_sort = [&]() -> const Sort* {
        if (view.kind == Kind::Literal && view.literal.has_sort) {
            return &view.literal.sort;
        }
        if (view.has_sort) {
            return &view.sort_descriptor;
        }
        return nullptr;
    };
    auto annotate = [&](std::string text) {
        // if (const auto* sort = pick_sort(); sort != nullptr && sort->valid()) {
        //     text.push_back(':');
        //     text += sort_to_string(*sort);
        // }
        return text;
    };

    if (view.kind == Kind::Symbol) {
        return annotate(view.symbol);
    }
    if (view.kind == Kind::Literal) {
        return annotate(literal_to_string(term));
    }
    if (!kind_is_application(view.kind)) {
        return "<unknown-term>";
    }
    std::string buffer;
    buffer.reserve(view.symbol.size() + 2);
    buffer.push_back('(');
    buffer += view.symbol;
    for (const auto& child : view.children) {
        buffer.push_back(' ');
        buffer += term_to_string(child);
    }
    buffer.push_back(')');
    return annotate(std::move(buffer));
}

bool classify_kind(Kind k,TermTheory& default_theory) {
    switch (k) {
    case Kind::EQ:
    case Kind::DISTINCT:
    case Kind::XOR:
    case Kind::OR:
    case Kind::AND:
    case Kind::NOT:
        default_theory= TermTheory::Bool;
        return true;
    case Kind::ADD:
    case Kind::SUB:
    case Kind::NEG:
    case Kind::MUL:
    case Kind::DIV:
    case Kind::INT_DIV:
    case Kind::MOD:
    case Kind::ABS:
    case Kind::LT:
    case Kind::LEQ:
    case Kind::GT:
    case Kind::GEQ:
        default_theory= TermTheory::Arith;
        return true;
    case Kind::STR_CONCAT:
    case Kind::STR_LENGTH:
    case Kind::STR_LT:
    case Kind::STR_LEQ:
    case Kind::STR_SUBSTR:
    case Kind::STR_AT:
    case Kind::STR_PREFIXOF:
    case Kind::STR_SUFFIXOF:
    case Kind::STR_CONTAINS:
    case Kind::STR_INDEXOF:
    case Kind::STR_REP:
    case Kind::STR_REP_ALL:
    case Kind::STR_REP_RE:
    case Kind::STR_REP_RE_ALL:
    case Kind::STR_TO_INT:
    case Kind::STR_FROM_INT:
    case Kind::STR_TO_REAL:
    case Kind::STR_FROM_REAL:
    case Kind::STR_TO_CODE:
    case Kind::STR_FROM_CODE:
    case Kind::STR_IS_DIGIT:
    case Kind::STR_TO_RE:
    case Kind::STR_IN_RE:
    case Kind::RE_NONE:
    case Kind::RE_ALL:
    case Kind::RE_ALLCHAR:
    case Kind::RE_CONCAT:
    case Kind::RE_UNION:
    case Kind::RE_INTER:
    case Kind::RE_STAR:
    case Kind::RE_PLUS:
    case Kind::RE_OPT:
    case Kind::RE_RANGE:
    case Kind::RE_COMP:
    case Kind::RE_DIFF:
    case Kind::RE_LOOP:
    case Kind::RE_POW:
    case Kind::STR_TO_UPPER:
    case Kind::STR_TO_LOWER:
    case Kind::STR_REV:
        default_theory= TermTheory::String;
        return true;
    default:
        return false;
    }
}

// term_theory: best-effort classification of the SMT-LIB theory for a term.
TermTheory term_theory(Term term) {
    if (!term.valid()) {
        return TermTheory::Unknown;
    }
    auto node = fetch_node(term);
    auto classify_node = [](const core::term::TermNode& n) {
        auto theory = n.kind == Kind::Literal ? classify_sort(n.sort) : classify_symbol(n.symbol);
        return theory;
    };
    TermManager* term_manager_ = const_cast<TermManager*>(require_manager(term));
    // utils::Trace("rewriter")<<term_manager_->node(term.id()).symbol<<" classified as kind "<<static_cast<int>(node.kind);
    switch (node.kind) {
    case Kind::Literal:
        return classify_node(node);
    case Kind::Symbol:
        // todo: only sort here?
        return classify_sort(node.sort);
        // return classify_node(node);
    default: {
        auto theory = classify_node(node);    
        if(node.kind==Kind::EQ||node.kind==Kind::GEQ||node.kind==Kind::GT||
           node.kind==Kind::LEQ||node.kind==Kind::LT){
            return term_theory(Term(node.children[0], term.context()));
        }    
        TermTheory default_theory=TermTheory::Unknown;
        if(classify_kind(node.kind,default_theory)){
            return default_theory;
        }
        return classify_sort(node.sort);
        // if ((theory == TermTheory::Core || theory == TermTheory::Unknown) && !node.children.empty()) {
        //     for (auto child : node.children) {
        //         const auto& child_node = fetch_node(Term(child, term.context()));
        //         auto child_theory = classify_sort(child_node.sort);
        //         if (child_theory != TermTheory::Core && child_theory != TermTheory::Unknown) {
        //             return child_theory;
        //         }
        //     }
        // }
        // return theory;
    }
    }
    return TermTheory::Unknown;
}

std::string_view term_theory_to_string(TermTheory theory) {
    switch (theory) {
    case TermTheory::Core:
        return "Core";
    case TermTheory::Bool:
        return "Bool";
    case TermTheory::Arith:
        return "Arith";
    case TermTheory::String:
        return "String";
    case TermTheory::Unknown:
    default:
        return "Unknown";
    }
}

std::string_view logic_op_symbol(LogicOp op) {
    return logic_symbol_from_enum(op);
}


bool term_is_and(Term term) {
    return fetch_node(term).kind == Kind::AND;
}

bool term_is_or(Term term) {
    return fetch_node(term).kind == Kind::OR;
}

bool term_is_not(Term term) {
    return fetch_node(term).kind == Kind::NOT;
}

bool term_is_xor(Term term) {
    return fetch_node(term).kind == Kind::XOR;
}

bool term_is_ite(Term term) {
    return fetch_node(term).kind == Kind::ITE;
}

bool term_is_equal(Term term) {
    return fetch_node(term).kind == Kind::EQ;
}

} // namespace mocha
