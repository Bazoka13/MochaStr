#pragma once

#include <string>
#include <vector>
#include <cstdint>
#include <compare>

#include "mocha/api/term.h"
#include "mocha/theories/strings/mata_wrapper.h"
// #include "mochata/api.hpp"

// using namespace mochata;
// using namespace mochata::algorithms;
using namespace mata::nfa;
using namespace mata::nft;
using namespace mata::applications::strings;
using namespace mata::applications::strings::replace;
using namespace mata::nfa::algorithms;
using namespace mata::nft::algorithms;

namespace mocha::theories::strings {

enum struct LenNodeType {
    PLUS,
    MINUS,
    TIMES,
    EQ,
    NEQ, // not equal
    NOT,
    LEQ, // <=
    LT, // <
    LEAF, // int or variable (use LenNode(int) or LenNode(Term) constructors)
    AND,
    OR,
    TRUE,
    FALSE,
    EXISTS, // existential quantifier
    FORALL, // quantifier for all
};

struct LenNode {
    LenNodeType type;
    std::variant<Term, int, std::nullptr_t> atom_val; // term,int, or nullptr (for non-leaf nodes)
    std::vector<struct LenNode> succ;
    LenNode() : type(LenNodeType::TRUE), atom_val(nullptr), succ() {}
    LenNode(int k) : type(LenNodeType::LEAF), atom_val(k), succ() { };
    LenNode(Term val) : type(LenNodeType::LEAF), atom_val(val), succ() { 
        assert(val.valid());
    };
    std::set<Term> get_vars(){
        std::set<Term> res;
        if(is_term()&&term_is_variable(get_term())){
            res.insert(get_term());
        }
        for(auto& s:succ){
            auto sub_res = s.get_vars();
            res.insert(sub_res.begin(), sub_res.end());
        }
        return res;
    }
    std::string to_string() const {
        switch (type) {
            case LenNodeType::PLUS: {
                std::string res = "(";
                for (size_t i = 0; i < succ.size(); i++) {
                    res += succ[i].to_string();
                    if (i != succ.size() - 1) res += " + ";
                }
                res += ")";
                return res;
            }
            case LenNodeType::MINUS: {
                std::string res = "(";
                for (size_t i = 0; i < succ.size(); i++) {
                    res += succ[i].to_string();
                    if (i != succ.size() - 1) res += " - ";
                }
                res += ")";
                return res;
            }
            case LenNodeType::TIMES: {
                std::string res = "(";
                for (size_t i = 0; i < succ.size(); i++) {
                    res += succ[i].to_string();
                    if (i != succ.size() - 1) res += " * ";
                }
                res += ")";
                return res;
            }
            case LenNodeType::EQ:
                return "(" + succ[0].to_string() + " == " + succ[1].to_string() + ")";
            case LenNodeType::NEQ:
                return "(" + succ[0].to_string() + " != " + succ[1].to_string() + ")";
            case LenNodeType::NOT:
                return "(NOT " + succ[0].to_string() + ")";
            case LenNodeType::LEQ:
                return "(" + succ[0].to_string() + " <= " + succ[1].to_string() + ")";
            case LenNodeType::LT:
                return "(" + succ[0].to_string() + " < " + succ[1].to_string() + ")";
            case LenNodeType::AND: {
                std::string res = "(\n";
                for (size_t i = 0; i < succ.size(); i++) {
                    res += succ[i].to_string();
                    if (i != succ.size() - 1) res += "\n";
                }
                res += ")\n";
                return res;
            }
            case LenNodeType::OR: {
                std::string res = "(";
                for (size_t i = 0; i < succ.size(); i++) {
                    res += succ[i].to_string();
                    if (i != succ.size() - 1) res += " OR ";
                } 
                res += ")";
                return res;
            }
            case LenNodeType::TRUE:
                return "TRUE";
            case LenNodeType::FALSE:
                return "FALSE";
            case LenNodeType::LEAF:
                if (is_constant()) {
                    return std::to_string(get_constant());
                } else {
                    return term_to_string(get_term());
                }
            case LenNodeType::EXISTS:
                return "(EXISTS " + succ[0].to_string() + ")";
            case LenNodeType::FORALL:
                return "(FORALL " + succ[0].to_string() + ")";
            default:
                return "UNKNOWN_LEN_NODE";
        }
    }
    bool operator==(const LenNode& other) const {
        if(type != other.type) return false;
        if(is_term() && other.is_term()) return get_term() == other.get_term();
        if(is_constant() && other.is_constant()) return get_constant() == other.get_constant();
        if(succ.size() != other.succ.size()) return false;
        for(size_t i=0; i<succ.size(); i++){
            if(!(succ[i] == other.succ[i])) return false;
        }
        return true;
    }
    bool operator<(const LenNode& other) const {
        if(type != other.type) return type < other.type;
        if(is_term() && other.is_term()) return get_term() < other.get_term();
        if(is_constant() && other.is_constant()) return get_constant() < other.get_constant();
        if(succ.size() != other.succ.size()) return succ.size() < other.succ.size();
        for(size_t i=0; i<succ.size(); i++){
            if(succ[i] != other.succ[i]) return succ[i] < other.succ[i];
        }
        return false; // they are equal
    }
    LenNode(LenNodeType tp, std::vector<struct LenNode> s = {}) : type(tp), atom_val(nullptr), succ(s) {
        if(tp == LenNodeType::PLUS) {
            for(auto i:s){
                if(i.is_term())assert(i.get_term().valid());
            }
        }
     };
    bool is_term() const {
        return std::holds_alternative<Term>(atom_val);
    }
    bool is_constant() const {
        return std::holds_alternative<int>(atom_val);
    }
    Term get_term() const {
        assert(is_term());
        return std::get<Term>(atom_val);
    }
    int get_constant() const {
        assert(is_constant());
        return std::get<int>(atom_val);
    }

    
};

enum struct LenNodePrecision {
    PRECISE,
    UNDERAPPROX,
    OVERAPPROX,
};


// String constraint types
enum class constraint_type {
    equality,       // str1 = str2
    disequality,    // str1 != str2
    comparison,         // len(str) = n
    contains,       // str.contains(str1, str2)
    prefix_of,      // str.prefixof(str1, str2)
    suffix_of,      // str.suffixof(str1, str2)
    membership,    // str.in_re(str, re)
    unknown
};

// String variable or constant - uses Term for better encapsulation
struct string_term {
    mocha::Term term;  // Term object (use term.id() for internal map keys)
    bool is_variable{true};
    std::string constant_value;  // If not variable
    bool operator==(const string_term& other) const {
        return term == other.term;
    }
    bool operator<(const string_term& other) const {
        // if(is_variable&&!other.is_variable) return true;
        // if(!is_variable&&other.is_variable) return false;
        return term.id() < other.term.id();
    }
    bool operator!=(const string_term& other) const {
        return !(*this == other);
    }
    bool is_constant() const { return !is_variable; }
    bool valid() const { return term.valid(); }
    string_term(mocha::Term t) : term(t) {}
    string_term() = default;
};

// String constraint
struct string_constraint {
    constraint_type type;
    mocha::Term root; // Root term representing the constraint
    std::vector<string_term> args;
    bool negative{false};  
    // Source literal (for conflict explanation)
    int source_literal{0};
    bool operator ==(const string_constraint& other) const {
        if(type!=other.type||args.size()!=other.args.size()||negative != other.negative) return false;
        for(size_t i=0;i<args.size();i++){
            if(args[i]!=other.args[i]) return false;
        }
        return true;
    }
    
};

enum class meta_type {
    equality,       
    disequality,    
    notcontains,
    transducer, 
    unknown
};

class Meta{ 
    private:
        std::vector<std::vector<mocha::Term>> args;
        std::shared_ptr<Nft> transducer = nullptr;
        meta_type type;  
        int source_literal{0};
    public:
        Meta(meta_type t, std::vector<std::vector<mocha::Term>> a, int sl): type(t), args(a), source_literal(sl) {}
        Meta(meta_type t, std::vector<std::vector<mocha::Term>> a, std::shared_ptr<Nft> trans, int sl): type(t), args(a), transducer(trans), source_literal(sl) {}
        
        Meta() = default;
        std::string to_string(bool reversed) const {
            std::string s = "";
            switch (type){   
                case meta_type::equality:
                    s += "Eq(";
                    break;
                case meta_type::disequality:
                    s += "Diseq(";
                    break;
                case meta_type::notcontains:
                    s += "NotContains(";
                    break;
                case meta_type::transducer:
                    s += "Transducer(";
                    break;
                default:
                    s += "Unknown(";
                    break;
            }
            if(reversed){
                for (size_t i = 0; i < args.size(); i++) {
                    std::string k = "";
                    if(i + 1 < args.size()) k+=", ";
                    s += "[";
                    for (size_t j = 0; j < args[i].size(); j++) {
                        s += term_to_string(args[i][j]) + (j + 1 < args[i].size() ? ", " : "");
                    }
                    s += "]" + k;
                }
            }else{
                for (size_t i = args.size(); i-- > 0; ) {
                    std::string k = "";
                    if(i>0) k+=", ";
                    s += "[";
                    for (size_t j = args[i].size(); j-- > 0; ) {
                        s += term_to_string(args[i][j]) + (j > 0 ? ", " : "");
                    }
                    s += "]" + k;
                }
            }
            s += ")";
            return s;
        }
        Nft * get_transducer() const {
            if(type!=meta_type::transducer) throw std::logic_error("get_transducer called on non-transducer Meta");
            return transducer.get();
        }
        std::shared_ptr<Nft> get_transducer_ptr() const {
            if(type!=meta_type::transducer) throw std::logic_error("get_transducer_ptr called on non-transducer Meta");
            return transducer;
        }
        std::vector<std::vector<mocha::Term>> get_all_args() const {
            return args;
        }
        std::vector<mocha::Term> get_args(size_t idx) const {
            if(idx<0 || idx>=args.size()) throw std::out_of_range("Index out of range in get_args");
            return args[idx];
        }
        std::set<mocha::Term> get_set_args(size_t idx) const {
            if(idx<0 || idx>=args.size()) throw std::out_of_range("Index out of range in get_args");
            std::set<mocha::Term> arg_set;
            arg_set.insert(args[idx].begin(), args[idx].end());
            return arg_set;
        }
        std::set<mocha::Term> get_set_all_args() const {
            std::set<mocha::Term> arg_set;
            for (const auto& arg_vec : args) {
                arg_set.insert(arg_vec.begin(), arg_vec.end());
            }
            return arg_set;
        }
        std::vector<mocha::Term> get_left_side() const{
            if(type!=meta_type::equality && type!=meta_type::disequality)
                throw std::logic_error("get_left_side called on non-equality/disequality Meta");
            return args[0];
        }
        std::vector<mocha::Term> get_right_side() const{
            if(type!=meta_type::equality && type!=meta_type::disequality)
                throw std::logic_error("get_left_side called on non-equality/disequality Meta");
            return args[1];
        }
        std::vector<mocha::Term> get_input() const{
            if(type!=meta_type::transducer) throw std::logic_error("get_output called on non-transducer Meta");
            return args[0];
        }
        std::vector<mocha::Term> get_output() const{
            if(type!=meta_type::transducer) throw std::logic_error("get_output called on non-transducer Meta");
            return args[1];
        }

        std::vector<mocha::Term> get_haystack() const{
            if(type!=meta_type::notcontains) throw std::logic_error("get_haystack called on non-notcontains Meta");
            return args[0];
        }
        std::vector<mocha::Term> get_needle() const{
            if(type!=meta_type::notcontains) throw std::logic_error("get_needle called on non-notcontains Meta");
            return args[1];
        }

        Meta get_switched_sides_meta() const {
            if(type==meta_type::unknown)throw std::logic_error("get_switched_sides_meta called on unknown Meta");
            if(is_transducer()) {
                // auto nft_inverse = std::make_shared<Nft>(transducer->inverse());
                auto nft_inverse = std::make_shared<Nft>(invert_levels(*transducer));
                return Meta(type, {get_output(), get_input()},nft_inverse,-1);
            }
            return Meta( type, { get_right_side(), get_left_side() },-1 );
        }

        void set_left_side(const std::vector<mocha::Term>& left){
            if(type!=meta_type::equality && type!=meta_type::disequality)
                throw std::logic_error("set_left_side called on non-equality/disequality Meta");
            args[0] = left;
        }
        void set_right_side(const std::vector<mocha::Term>& right){
            if(type!=meta_type::equality && type!=meta_type::disequality)
                throw std::logic_error("set_right_side called on non-equality/disequality Meta");
            args[1] = right; 
        }
        void set_input(const std::vector<mocha::Term>& input){
            if(type!=meta_type::transducer) throw std::logic_error("set_input");
            args[0] = input;
        }
        void set_output(const std::vector<mocha::Term>& output){
            if(type!=meta_type::transducer) throw std::logic_error("set_output");
            args[1] = output; 
        }
        void set_haystack(const std::vector<mocha::Term>& haystack){
            if(type!=meta_type::notcontains) throw std::logic_error("set_haystack");
            args[0] = haystack;
        }
        void set_needle(const std::vector<mocha::Term>& needle){
            if(type!=meta_type::notcontains) throw std::logic_error("set_needle");
            args[1] = needle; 
        }
        std::set<Term> get_vars() const {
            std::set<Term> vars;
            for (const auto& arg_list : args) {
                for (const auto& arg : arg_list) {
                    if(term_is_variable(arg))
                    vars.insert(arg);
                }
            }
            return vars;
        }
        std::set<Term> get_left_vars() const{
            std::set<Term> tmp = get_left_set();
            std::set<Term> vars;
            for(const auto& arg : tmp){
                if(term_is_variable(arg)){
                    vars.insert(arg);
                }
            }
            return vars;
        }
        std::set<Term> get_right_vars() const{
            std::set<Term> tmp = get_right_set();
            std::set<Term> vars;
            for(const auto& arg : tmp){
                if(term_is_variable(arg)){
                    vars.insert(arg);
                }
            }
            return vars;
        }
        bool mult_occurr_var_side() const{
            bool res = false;
            for (const auto& arg_list : args) {
                std::set<Term> vars;
                for (const auto& arg : arg_list) {
                    if(term_is_variable(arg)){
                        if(vars.find(arg)!=vars.end()){
                            res = true;
                            break;
                        }
                        vars.insert(arg);
                    }
                }
            }
            return res;
        }
        std::set<Term> get_left_set() const{
            return get_set_args(0);
        }
        std::set<Term> get_right_set() const{
            return get_set_args(1);
        }
        meta_type get_type() const { return type; }
        int get_source_literal() const { return source_literal; }
        bool is_eq() const { return type == meta_type::equality; }
        bool is_diseq() const { return type == meta_type::disequality; }
        bool is_transducer() const { return type == meta_type::transducer; }
        bool is_notcontains() const { return type == meta_type::notcontains; }
        void replace_term(const std::vector<Term>& var, const std::vector<Term>& rep);
        bool operator==(const Meta& other) const {
            return type == other.type && args == other.args && transducer == other.transducer;
        }
        std::strong_ordering operator<=>(const Meta& other) const {
            if (type < other.type) {
                return std::strong_ordering::less;
            } else if (type > other.type) {
                return std::strong_ordering::greater;
            }
            if (args < other.args) {
                return std::strong_ordering::less;
            } else if (other.args < args ) {
                return std::strong_ordering::greater;
            }
            if (transducer < other.transducer) {
                return std::strong_ordering::less;
            } else if (transducer > other.transducer) {
                return std::strong_ordering::greater;
            }
            return std::strong_ordering::equal;
        }

        LenNode get_formula_eq() const {
            auto plus_chain = [&](const std::vector<Term>& side) {
                std::vector<LenNode> ops;
                if(side.size() == 0) {
                    // return LenNode(Term( "0"));
                    return LenNode(0); //todo: different
                }
                if(side.size() == 1) {
                    return LenNode(side[0]);
                }
                for(const Term& t : side) {
                    LenNode n = LenNode(t);
                    ops.push_back(n);
                }
                return LenNode(LenNodeType::PLUS, ops);
            };

            assert(is_diseq()||is_eq());
            LenNode left = plus_chain(this->args[0]);
            LenNode right = plus_chain(this->args[1]);
            LenNode eq = LenNode(LenNodeType::EQ, {left, right});

            if(is_diseq()) {
                eq =  LenNode(LenNodeType::NOT, {eq});
            }

            return eq;
        }
           
};
void extract_meta(const Term& term, std::vector<mocha::Term>& terms,std::unordered_map<Term, Term>& rep_map);
void collect_free_vars_rec(const LenNode& root, std::set<Term>& free_vars, std::set<Term>& quantified_vars);
std::set<Term> collect_free_vars(const LenNode& len_node);



class Formula{
    public:
        Formula() = default;
        Formula(const std::vector<Meta>& metas): metas(metas) {}
        ~Formula() = default;
        std::vector<Meta> get_metas() const {
            return metas;
        }
        bool operator==(const Formula& other) const {
            if(metas.size()!=other.metas.size()) return false;
            for(size_t i=0;i<metas.size();i++){
                if(!(metas[i]==other.metas[i])) return false;
            }
            return true;
        }
        Meta& operator[](size_t idx) {
            if(idx<0 || idx>=metas.size()) throw std::out_of_range("Index out of range in operator[]");
            return metas[idx];
        }
        void add_meta(Meta meta) {
            metas.push_back(meta);
        }
        void replace_meta(int idx, Meta new_meta) {
            if(idx<0 || idx>=metas.size()) throw std::out_of_range("Index out of range in replace_meta");
            metas[idx] = new_meta;
        }
        void remove_meta(int idx) {
            if(idx<0 || idx>=metas.size()) throw std::out_of_range("Index out of range in remove_meta");
            metas.erase(metas.begin() + idx);
        }
        void remove_meta(std::set<size_t> idxs) {
            std::vector<Meta> new_metas;
            for(size_t i=0;i<metas.size();i++){
                if(idxs.find(i)==idxs.end()){
                    new_metas.push_back(metas[i]);
                }
            }
            metas = new_metas;
        }
        std::set<Term> get_vars() const {
            std::set<Term> vars;
            for (const auto& meta : metas) {
                for (auto var : meta.get_vars()) {
                    vars.insert(var);
                }
            }
            return vars;
        }
        
        void clear(){metas.clear();}
        size_t size() {return metas.size();}
        void add_meta(meta_type t, std::vector<std::vector<mocha::Term>> a, int sl){
            metas.emplace_back(t,a,sl);
        }
        void replace_term(const std::vector<Term>& var,const std::vector<Term>& rep){
            for(auto& meta:metas){
                meta.replace_term(var,rep);
            }
        }
        void add_meta(meta_type t, std::vector<std::vector<mocha::Term>> a, std::shared_ptr<Nft> transducer, int sl){
            metas.emplace_back(t,a,transducer,sl);
        }
        bool contains_transducer() const {
            for(const auto& meta : metas) {
                if(meta.is_transducer()) return true;
            }
            return false;
        }
        /**
         * @brief Get the length formula of the (dis)equation.
         * For an equation X1 X2 ... Xn = Y1 Y2 ... Ym creates the formula
         * |X1|+|X2|+...+|Xn| = |Y1|+|Y2|+...+|Ym|
         * Similarly, for a disequation X1 X2 ... Xn != Y1 Y2 ... Ym creates the formula
         * |X1|+|X2|+...+|Xn| != |Y1|+|Y2|+...+|Ym|
         *
         * @return LenNode Root of the length formula
         */
        
    private:
        std::vector<Meta> metas;
};


class transducer_constraint {
    public:
        transducer_constraint(Term term, std::shared_ptr<Nft> transducer){
            this->root = term;
            this->transducer = transducer;
        }
        ~transducer_constraint() = default;
        Term root;
        std::shared_ptr<Nft> transducer;
};
enum class conversion_type {
    from_int,
    to_int,
    from_real,
    to_real,
    from_code,
    to_code
};
struct conversion_constraint {
    Term str;
    Term num;
    conversion_type type;  
    conversion_constraint(Term str,Term num, Kind k){
        this->str = str;
        this->num = num;
        set_type(k);
    }     
    bool operator ==(const conversion_constraint& other) const {
        return str == other.str && num == other.num && type == other.type;
    }
    bool is_from_int() { return type==conversion_type::from_int; }
    bool is_to_int(){ return type==conversion_type::to_int; }
    bool is_from_code(){ return type==conversion_type::from_code; }
    bool is_to_code(){ return type==conversion_type::to_code; }
    bool is_from_real(){ return type==conversion_type::from_real; }
    bool is_to_real(){ return type==conversion_type::to_real; }
    void set_type(Kind k){ 
        switch (k){
        case Kind::STR_FROM_CODE:
            type = conversion_type::from_code;
            break;
        case Kind::STR_FROM_INT:
            type = conversion_type::from_int;
            break;
        case Kind::STR_TO_CODE:
            type = conversion_type::to_code;
            break;
        case Kind::STR_TO_INT:
            type = conversion_type::to_int;
            break;
        case Kind::STR_FROM_REAL:
            type = conversion_type::from_real;
            break;
        case Kind::STR_TO_REAL:
            type = conversion_type::to_real;
            break;
        default:
            throw std::runtime_error("Invalid conversion kind");
        }
    }
};


struct params{

};


} // namespace mocha::theories::strings
