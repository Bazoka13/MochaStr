#include "mocha/theories/strings/string_rewriter.h"

#include <memory>
#include <string_view>
#include <assert.h>
#include <set>
#include <vector>
#include <iostream>

#include "mocha/api/term.h"
#include "core/term/term_impl.h"
#include "mocha/preprocessing/rewriter/rewrite_rule.h"
#include "core/types/type_system.h"
#include "utils/trace/trace.h"
#include "mocha/theories/strings/string_utils.h"

// todo: add estimate length method to terms

using TermManager = mocha::core::term::TermManager;
// using namespace mochata;
// using namespace mochata::algorithms;
using namespace mata;
using namespace mata::nfa;
using namespace mata::nft;
using namespace mata::applications::strings;
using namespace mata::nfa::algorithms;
using namespace mata::nft::algorithms;

namespace mocha::theories::strings {

StringTheoryRewriter::StringTheoryRewriter(TermManager* tm)
    : ::mocha::theories::rewriting::TheoryRewriter(tm),
      string_utils_(std::make_unique<stringUtils>()) {}

StringTheoryRewriter::~StringTheoryRewriter() = default;

std::unique_ptr<rewriting::TheoryRewriter> make_string_rewriter(TermManager* tm) {
    return std::make_unique<StringTheoryRewriter>(tm);
}
size_t literal_length(const Term& term) {
    const utils::mstring& str_val = term_string_value(term);
    return str_val.size();
}
Term StringTheoryRewriter::flatten_concat(const Term& term,const Kind k) {
    std::vector<Term> children = term_children(term);
    std::vector<TermId> flat_children;
    for (const auto& child : children) {
        if (term_kind(child) == k) {
            std::vector<Term> grand_children = term_children(child);
            for (const auto& grand_child : grand_children) {
                flat_children.push_back(grand_child.id());
            }
        } else {
            flat_children.push_back(child.id());
        }
    }
    if (flat_children.size() != children.size()) {
        Term result = term_manager_->make_application(k == Kind::STR_CONCAT ? "str.++" : "re.++", flat_children, false, k);
        return result;
    }
    return term;
}

RewriteResponse StringTheoryRewriter::pre_rewrite(const Term& term) {
    Kind k = term_kind(term);
    switch (k){
    case Kind::STR_CONCAT:
    case Kind::RE_CONCAT:
        return RewriteResponse::done(flatten_concat(term,k));

    default:
        break;
    }
    return RewriteResponse::done(term);
}

RewriteResponse StringTheoryRewriter::post_rewrite(const Term& term) {
    Kind k = term_kind(term);
    // std::cout<<static_cast<int>(k)<<std::endl;
    switch (k) {
        case Kind::STR_CONCAT:
            return rewrite_str_concat(term);
        case Kind::STR_LENGTH:{
            auto res= rewrite_length(term);
            // std::cout<<"rewrite length:\n"<<term_to_string(term)<<"\n->\n"<<term_to_string(res.term)<<std::endl;
            return res;
        }
        case Kind::STR_SUBSTR:
            return rewrite_substr(term);
        case Kind::STR_AT:
            return rewrite_at(term);
        case Kind::STR_CONTAINS:
            return rewrite_contains(term);
        case Kind::STR_PREFIXOF:{
            auto res= rewrite_prefixof(term);
            // std::cout<<"rewrite prefixof: "<<term_to_string(term)<<" -> "<<term_to_string(res.term)<<std::endl;
            return res;
        }
        case Kind::STR_SUFFIXOF:{
            auto res= rewrite_suffixof(term);
            // std::cout<<"rewrite suffixof: "<<term_to_string(term)<<" -> "<<term_to_string(res.term)<<std::endl;
            return res;
        }
        case Kind::STR_INDEXOF:
            return rewrite_indexof(term);
        case Kind::STR_REP:{
            auto res= rewrite_replace(term);
            // std::cout<<"rewrite replace: "<<term_to_string(term)<<" -> "<<term_to_string(res.term)<<std::endl;
            return res;
        }
        case Kind::STR_REP_ALL:{
            auto res= rewrite_replace_all(term); // todo
            return res;
        }
        case Kind::STR_REP_RE:
            return rewrite_replace_re(term); // todo
        case Kind::STR_REP_RE_ALL:
            return rewrite_replace_re_all(term);// todo
        case Kind::RE_CONCAT:
            return rewrite_re_concat(term);
        case Kind::STR_IN_RE:
            return rewrite_str_in_re(term);
        case Kind::RE_ALL:
            return rewrite_re_all(term);// todo
        case Kind::RE_INTER:
            return rewrite_re_inter(term);// todo
        case Kind::RE_UNION:
            return rewrite_re_union(term);
        case Kind::RE_DIFF:
            return rewrite_re_diff(term);// todo
        case Kind::RE_STAR:
            return rewrite_re_star(term);// todo
        case Kind::RE_PLUS:
            return rewrite_re_plus(term);
        case Kind::RE_OPT:
            return rewrite_re_opt(term);// todo
        case Kind::RE_LOOP:
            return rewrite_re_loop(term);// todo
        case Kind::RE_RANGE:
            return rewrite_re_range(term);// todo
        case Kind::RE_POW:
            return rewrite_re_power(term);// todo
        case Kind::EQ:
            return rewrite_eq(term);
        
        case Kind::STR_TO_INT:
            return rewrite_str_to_int(term);
        case Kind::STR_FROM_INT:
            return rewrite_str_from_int(term);
        // todo:
        // case Kind::STR_TO_REAL:
        //     return rewrite_str_to_real(term);
        // case Kind::STR_FROM_REAL:
        //     return rewrite_str_from_real(term);
        case Kind::STR_TO_CODE:
            return rewrite_str_to_code(term);
        case Kind::STR_FROM_CODE:
            return rewrite_str_from_code(term);
            
        case Kind::STR_TO_RE:
            // if(!is_string_literal(term_children(term)[0])){
            //     throw std::runtime_error("str.to_re only support string literal now...");
            // }
            break;
        case Kind::LT:
        case Kind::LEQ:
        case Kind::GT:
        case Kind::GEQ:
            return rewrite_comparison(term);
        default:
            // std::cout<<term_to_string(term)<<" kind: "<<static_cast<int>(k)<<std::endl;
            break;
    }
    
    return RewriteResponse::done(term);
}


RewriteResponse StringTheoryRewriter::rewrite_comparison(const Term& term) {
    std::vector<Term> children = term_children(term);
    
    if (children.size() != 2) {
        return RewriteResponse::done(term);
    }

    Term lhs = children[0];
    Term rhs = children[1];

    Kind k = term_kind(term);
    
    Term less = lhs,more = rhs;
    if(k==Kind::GT || k==Kind::GEQ){
        less = rhs;
        more = lhs;
    }

    if(term_kind(less)==Kind::STR_INDEXOF && term_is_int_literal(rhs)&&term_int_value(rhs)==0){
        Term new_term = term_manager_->mk_eq(less, term_manager_->make_literal("-1", core::types::kIntSortId, false));
        return RewriteResponse::again_full(new_term);
    }
    return RewriteResponse::done(term);
}

bool is_one(Term term){
    return term_is_int_literal(term)&&term_int_value(term)==1;
}

bool is_alphaic(Term term){
    return term_is_string_literal(term)&&term_string_value(term).size()==1;
}

bool is_empty_string(Term term){
    return term_is_string_literal(term)&&term_string_value(term).empty();
}

RewriteResponse StringTheoryRewriter::rewrite_str_to_int(const Term& term){
    Kind k = term_kind(term);
    Term arg = term_children(term)[0];
    if(term_is_string_literal(arg)){
        const utils::mstring& str_val = term_string_value(arg);
        int val = -1;
        if(str_val.only_digits()){
            val = std::stoi(str_val.encode());   
        }
        Term result = term_manager_->make_literal(std::to_string(val), core::types::kIntSortId, false);
        return RewriteResponse::again_full(result);
    }else if(term_kind(arg)==Kind::STR_CONCAT){
        std::vector<Term> concat_children = term_children(arg);
        for(const auto& child:concat_children){
            if(term_is_string_literal(child)){
                const utils::mstring& str_val = term_string_value(child);   
                if(!str_val.only_digits()){
                    int val = -1;
                    Term result = term_manager_->make_literal(std::to_string(val), core::types::kIntSortId, false);
                    return RewriteResponse::again_full(result);
                }
            }
        }
    }
    return RewriteResponse::done(term);
}

RewriteResponse StringTheoryRewriter::rewrite_str_from_int(const Term& term){
    Kind k = term_kind(term);
    Term arg = term_children(term)[0];
    if(term_is_int_literal(arg)){
        int val = term_int_value(arg);
        if(val<0){
            Term result = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
            return RewriteResponse::again_full(result);
        }
        std::string str_val = std::to_string(val);
        Term result = term_manager_->make_literal(str_val, core::types::kStringSortId, false, utils::mstring::decode(str_val));
        return RewriteResponse::again_full(result);
    }
    // (str.from_int (str.indexof x x z)) -> ite z=0?"0":""
    if(term_kind(arg)==Kind::STR_INDEXOF){
        Term index = term_children(arg)[1];
        Term str = term_children(arg)[0];
        Term start = term_children(arg)[2];
        if(index==str){
            Term zero = term_manager_->mk_int(0);
            Term s_res = term_manager_->make_literal("0", core::types::kStringSortId, false, utils::mstring::decode("0"));
            Term t_res = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
            auto ite_r = term_manager_->mk_ite(term_manager_->mk_eq(start, zero), s_res, t_res);
            return RewriteResponse::again_full(ite_r);
        }
    }
    return RewriteResponse::done(term);
}

RewriteResponse StringTheoryRewriter::rewrite_str_to_code(const Term& term){
    Kind k = term_kind(term);
    Term arg = term_children(term)[0];
    if(term_is_string_literal(arg)){
        const utils::mstring& str_val = term_string_value(arg);
        int code = str_val.size()==1 ? static_cast<int>(str_val[0]) : -1;
        Term result = term_manager_->make_literal(std::to_string(code), core::types::kIntSortId, false);
        return RewriteResponse::again_full(result);
    }
    return RewriteResponse::done(term);
}

RewriteResponse StringTheoryRewriter::rewrite_str_from_code(const Term& term){
    Kind k = term_kind(term);
    Term arg = term_children(term)[0];
    if(term_is_int_literal(arg)){
        int code = term_int_value(arg);
        if(code<0x00000||code>0x2FFFF){
            Term result = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
            return RewriteResponse::again_full(result);
        }
        utils::mstring str_val;
        str_val.push_back(static_cast<utils::mstring::character>(code));
        Term result = term_manager_->make_literal(str_val.encode(), core::types::kStringSortId, false, str_val);
        return RewriteResponse::again_full(result);
    }
    return RewriteResponse::done(term);
}

RewriteResponse StringTheoryRewriter::rewrite_str_concat(const Term& term) {
    
    Term new_term = flatten_concat(term, Kind::STR_CONCAT);
    std::vector<Term> children = term_children(new_term);
    assert(!children.empty());
    
    std::vector<Term> result_children;
    utils::mstring accumulated_string;
    bool has_accumulated = false;
    
    for (auto child : children) {
        if (is_empty_string(child)) {
            continue;
        }
        // substr(s, n1,n2) + substr(s, n1+n2,n3) -> substr(s, n1, n2+n3)
        // if(term_kind(child) == Kind::STR_SUBSTR && !result_children.empty()) {
        //     Term last_term = result_children.back();
        //     if (term_kind(last_term) == Kind::STR_SUBSTR) {
        //         std::vector<Term> last_children = term_children(last_term);
        //         std::vector<Term> curr_children = term_children(child);
        //         if (last_children.size() == 3 && curr_children.size() == 3 &&
        //             last_children[0] == curr_children[0]) {
        //             Term str = last_children[0];
        //             Term start1 = last_children[1];
        //             Term len1 = last_children[2];
        //             Term start2 = curr_children[1];
        //             Term len2 = curr_children[2];
        //             if (term_is_int_literal(start1) && term_is_int_literal(len1) &&
        //                 term_is_int_literal(start2) && term_is_int_literal(len2)) {
        //                 int start1_val = term_int_value(start1);
        //                 int len1_val = term_int_value(len1);
        //                 int start2_val = term_int_value(start2);
        //                 if (start2_val == start1_val + len1_val) {
        //                     int len_sum = len1_val + term_int_value(len2);
        //                     Term new_len = term_manager_->make_literal(std::to_string(len_sum), core::types::kIntSortId, false);
        //                     Term new_substr = term_manager_->mk_substr(str, start1, new_len);        
        //                     result_children.back() = new_substr;
        //                     continue;
        //                 }
        //             }
        //         }
        //     }
        // }
        if (term_is_string_literal(child)) {
            const utils::mstring& str_val = term_string_value(child);
            accumulated_string = has_accumulated ? accumulated_string.concat(str_val) : str_val;
            has_accumulated = true;
        } else {
            if (has_accumulated) {
                std::string encoded = "\"" + accumulated_string.encode() + "\"";
                Term str_term = term_manager_->make_literal(encoded, core::types::kStringSortId, false, accumulated_string);
                result_children.push_back(str_term);
                accumulated_string = utils::mstring{};
                has_accumulated = false;
            }
            result_children.push_back(child);
        }
    }

    if (has_accumulated) {
        std::string encoded = "\"" + accumulated_string.encode() + "\"";
        Term str_term = term_manager_->make_literal(encoded, core::types::kStringSortId, false, accumulated_string);
        result_children.push_back(str_term);
    }
    if(result_children.empty()){
        Term empty_term = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
        return RewriteResponse::done(empty_term);
    }
    if (result_children.size() == 1&&children.size()>1) {
        return RewriteResponse::again_full(result_children[0]);
    }
    if (result_children.size() < children.size()) {
        Term result = term_manager_->mk_str_concat(result_children);
        return RewriteResponse::again_full(result);
    }
    return RewriteResponse::done(new_term);
}

RewriteResponse StringTheoryRewriter::rewrite_length(const Term& term) {
    std::vector<Term> children = term_children(term);
    assert(children.size() == 1);
    Term arg = children[0];
    Kind k = term_kind(arg);
    if (term_is_string_literal(arg)) {
        size_t len = literal_length(arg);
        Term result = term_manager_->make_literal(std::to_string(len), core::types::kIntSortId, false);
        return RewriteResponse::again_full(result);
    }
    // str.len((str.++ "..." "...")) -> sum of lengths
    // todo: do we really need this? for now, we only need str.len(@var)
    // answer: we need
    if (term_kind(arg) == Kind::STR_CONCAT) {
        std::vector<Term> concat_children = term_children(arg);
        std::vector<Term> length_terms;
        for (const auto& child : concat_children) {
            if(is_string_literal(child)) {
                size_t len = literal_length(child);
                Term const_len_term = term_manager_->make_literal(std::to_string(len), core::types::kIntSortId, false);
                length_terms.push_back(const_len_term);
                continue;
            }
            Term len_term = term_manager_->make_application("str.len", {child.id()}, false, Kind::STR_LENGTH);
            length_terms.push_back(len_term);
        }
        Term result = term_manager_->mk_add(length_terms);
        return RewriteResponse::again_full(result);
    }
    if(k==Kind::STR_REP_ALL||k==Kind::STR_REP){
        std::vector<Term> rep_children = term_children(arg);
        assert(rep_children.size()==3);
        Term source_str=rep_children[0], pattern_str=rep_children[1], target_str=rep_children[2];
        if(is_string_literal(pattern_str)&&is_string_literal(target_str)){
            if(literal_length(pattern_str)==literal_length(target_str)){
                Term len_term=term_manager_->make_application("str.len",{source_str.id()},false,Kind::STR_LENGTH);
                return RewriteResponse::again_full(len_term);
            }
        }
    }

    if(k==Kind::STR_REP_ALL){
        std::vector<std::pair<Term,Term>> nested_patterns;
        Term source_str = arg;
        bool fl = true;
        while(term_kind(source_str)==Kind::STR_REP_ALL){
            if(!term_is_string_literal(term_children(source_str)[1])){
                fl = false;
            }
            if(!term_is_string_literal(term_children(source_str)[2])){
                fl = false;
            }
            if(!nested_patterns.empty()){
                if(term_string_value(term_children(source_str)[1]).size()==1&&term_string_value(term_children(source_str)[2]).size()==1){
                    auto pattern_v = term_string_value(term_children(source_str)[1]);
                    auto target_v = term_string_value(term_children(source_str)[2]);
                    for(const auto& pattern:nested_patterns){
                        auto nested_patter = term_string_value(pattern.first);
                        if(nested_patter.contains(pattern_v)||nested_patter.contains(target_v)){
                            fl = false;
                            break;
                        }
                    }
                }
            }
            if(!fl)break;
            nested_patterns.push_back({term_children(source_str)[1],term_children(source_str)[2]});
            source_str = term_children(source_str)[0];
        }
        if(fl){
            std::reverse(nested_patterns.begin(),nested_patterns.end());
            std::vector<std::pair<Term,Term>> real_children;
            bool change = false;
            for(const auto& pattern:nested_patterns){
                if(term_string_value(pattern.first).size()==term_string_value(pattern.second).size()&&!change){
                    continue;
                }else{
                    change = true;
                    real_children.push_back({pattern.first,pattern.second});
                }
            }
            if(real_children.size()<nested_patterns.size()){
                for(const auto& patterns:real_children){
                    source_str = term_manager_->mk_str_replace_all(source_str,patterns.first,patterns.second);
                }
                Term len_term=term_manager_->mk_str_length(source_str);
                return RewriteResponse::again_full(len_term);
            }
        }
    }

    if(k==Kind::STR_TO_LOWER||k==Kind::STR_TO_UPPER){
        std::vector<Term> case_children = term_children(arg);
        assert(case_children.size()==1);
        Term source_str=case_children[0];
        Term len_term=term_manager_->make_application("str.len",{source_str.id()},false,Kind::STR_LENGTH);
        return RewriteResponse::again_full(len_term);
    }


    return RewriteResponse::done(term);
}

RewriteResponse StringTheoryRewriter::rewrite_substr(const Term& term) {
    std::vector<Term> children = term_children(term);
    assert (children.size() == 3);
    Term str = children[0];
    Term start = children[1];
    Term len = children[2];
    if(is_empty_string(str)) return RewriteResponse::done(str);
    Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
    if(term_is_int_literal(start)&&term_int_value(start)<0){
        return RewriteResponse::done(empty);
    }
    if(term_is_int_literal(len)&&term_int_value(len)<=0){
        return RewriteResponse::done(empty);
    }

    //(str.substr x (str.indexof x "" z) 1)
    if(term_kind(start)==Kind::STR_INDEXOF&&term_is_int_literal(len)&&term_int_value(len)==1){
        Term idx_str = term_children(start)[0];
        Term idx_pt = term_children(start)[1];
        Term idx_start = term_children(start)[2];
        if(is_empty_string(idx_pt)&&idx_str==str){
            // substr(x,z,1)
            Term new_start = idx_start;
            Term new_str = term_manager_->mk_substr(str, new_start, len);
            return RewriteResponse::again_full(new_str);
        }
    }

    //  (str.substr x (str.indexof x x z) 1) -> (str.substr x z (+ (* -1 z) 1))
    if(term_kind(start)==Kind::STR_INDEXOF&&term_is_int_literal(len)&&term_int_value(len)==1){
        Term idx_str = term_children(start)[0];
        Term idx_pt = term_children(start)[1];
        Term idx_start = term_children(start)[2];
        if(str==idx_str&&str==idx_pt){
            // substr(x,z,1)
            Term new_start = idx_start;
            Term neg_one = term_manager_->mk_int(-1);
            Term one = term_manager_->mk_int(1);
            Term new_len = term_manager_->mk_add(term_manager_->mk_mul(neg_one, idx_start), one);
            Term new_str = term_manager_->mk_substr(str, new_start, new_len);
            return RewriteResponse::again_full(new_str);
        }
    }


    // (str.substr "A" (+ (* -1 z) 1) 1)
    if(is_alphaic(str)){
        Term one = term_manager_->mk_int(1);
        Term neg_one = term_manager_->mk_int(-1);
        if(term_kind(start)==Kind::ADD&&term_kind(term_children(start)[0])==Kind::MUL){
            auto children = term_children(term_children(start)[0]);
            if(neg_one==children[0]&&term_children(start)[1]==one&&len==one){
                Term var = children[1];
                // (str.substr "A" (- z 1) z)
                Term new_start = term_manager_->mk_sub(var, one);
                Term new_str = term_manager_->mk_substr(str, new_start, var);
                return RewriteResponse::again_full(new_str);
            }
        }
    }

    // (str.substr "B" 0 (str.indexof "A" "" z))->(str.substr "B" (+ z -1) z)
    if(is_alphaic(str)&&term_is_int_literal(start)&&term_int_value(start)==0){
        if(term_kind(len)==Kind::STR_INDEXOF){
            Term index_str = term_children(len)[0];
            Term index_pt = term_children(len)[1];
            Term index_start = term_children(len)[2];
            if(is_alphaic(index_str)&&is_empty_string(index_pt)){
                // (str.substr "B" (+ z -1) z)
                Term neg_one = term_manager_->mk_int(-1);
                Term new_start = term_manager_->mk_add(index_start, neg_one);
                Term new_str = term_manager_->mk_substr(str, new_start, index_start);
                return RewriteResponse::again_full(new_str);
            }
        }
    }


    // (str.substr "B" (str.indexof x x z) 1)
    if(is_alphaic(str)&&is_one(len)){
        if(term_kind(start)==Kind::STR_INDEXOF){
            Term idx_str = term_children(start)[0];
            Term idx_pt = term_children(start)[1];
            Term idx_start = term_children(start)[2];
            if(idx_str==idx_pt||is_empty_string(idx_pt)){
                // substr(str,z,1)
                Term new_start = idx_start;
                Term new_str = term_manager_->mk_substr(str, new_start, len);
                return RewriteResponse::again_full(new_str);
            }
        }
    }

    // (str.substr (str.substr x 0 z) 1 z)->(str.substr x 1 (+ z -1))
    if(term_is_int_literal(start)&&term_int_value(start)==1){
        if(term_kind(str)==Kind::STR_SUBSTR){
            Term inter_str = term_children(str)[0];
            Term inter_start = term_children(str)[1];
            Term inter_len = term_children(str)[2];
            if(term_is_int_literal(inter_start)&&term_int_value(inter_start)==0){
                if(term_is_variable(inter_len)&&len==inter_len){
                    Term new_len = term_manager_->mk_add(inter_len, term_manager_->mk_int(-1));
                    Term new_str = term_manager_->mk_substr(inter_str, start, new_len);
                    return RewriteResponse::again_full(new_str);
                }
            }
        }
    }

    if(term_is_variable(str)&&term_is_int_literal(start)&&term_int_value(start)==0){
        if(term_kind(len)==Kind::STR_INDEXOF){
            Term index_str = term_children(len)[0];
            Term index_pt = term_children(len)[1];
            Term index_start = term_children(len)[2];
            if(is_alphaic(index_str)&&is_empty_string(index_pt)){
                // substr(x,(+ (*-1 z) 1),z)
                Term new_start = term_manager_->mk_add({term_manager_->mk_mul(term_manager_->mk_int(-1), index_start), term_manager_->mk_int(1)});
                Term new_str = term_manager_->mk_substr(str, new_start, index_start);
                return RewriteResponse::again_full(new_str);
            }
        }
    }

    if(term_kind(str)==Kind::STR_CONCAT){
        std::vector<Term> concat_children = term_children(str);
        if(!concat_children.empty()&&is_string_literal(concat_children[0])){
            if(term_is_int_literal(start)){
                int sz = term_string_value(concat_children[0]).size();
                int start_val = term_int_value(start);
                if(start_val>=sz){
                    Term new_start = term_manager_->mk_int(start_val - sz);
                    Term new_str = term_manager_->mk_substr(term_manager_->mk_str_concat(std::vector<Term>(concat_children.begin()+1,concat_children.end())), new_start, len);
                    return RewriteResponse::again_full(new_str);
                }else if(start_val!=0){
                    Term new_start = term_manager_->mk_int(0);
                    auto substr = term_string_value(concat_children[0]).substr(start_val,sz-start_val);
                    Term new_children_0 = term_manager_->make_literal(substr.encode(), core::types::kStringSortId, false, substr);
                    std::vector<Term> new_children = {new_children_0};
                    for(size_t i=1;i<concat_children.size();++i){
                        new_children.push_back(concat_children[i]);
                    }
                    Term new_str = term_manager_->mk_str_concat(new_children);
                    Term res = term_manager_->mk_substr(new_str, new_start, len);
                    return RewriteResponse::again_full(res);
                }
            }
        }
    }
    // substr("...", start, len) with all constants
    if (is_string_literal(str)) {
        if(term_is_int_literal(start) && term_is_int_literal(len)) {
            const utils::mstring& str_val = term_string_value(str);
            int64_t start_val = term_int_value(start);
            int64_t len_val = term_int_value(len);
            if (start_val < 0 || len_val < 0 || static_cast<size_t>(start_val) >= str_val.size()) {
                Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
                return RewriteResponse::done(empty);
            }
            size_t actual_len = std::min(static_cast<size_t>(len_val), str_val.size() - static_cast<size_t>(start_val));
            utils::mstring result_str = str_val.substr(static_cast<size_t>(start_val), actual_len);
            std::string encoded = "\"" + result_str.encode() + "\"";
            Term result = term_manager_->make_literal(encoded, core::types::kStringSortId, false, result_str);
            return RewriteResponse::done(result);
        }
    }
    // substr(s, 0, len(s)) -> s
    if (term_is_int_literal(start) && term_int_value(start) == 0) {
        if (term_kind(len) == Kind::STR_LENGTH) {
            std::vector<Term> len_children = term_children(len);
            if (len_children.size() == 1 && len_children[0] == str) {
                return RewriteResponse::done(str);
            }
        }
    }
    //(str.substr (str.substr x a b) c d) ---> "" if c >= b
    // todo: implement technique in "High-Level Abstractions for Simplifying Extended String Constraints in SMT"
    if(term_kind(str)==Kind::STR_SUBSTR){
        std::vector<Term> substr_children=term_children(str);
        Term inner_start=substr_children[1];
        Term inner_len=substr_children[2];
        if(term_is_int_literal(inner_len)&&term_is_int_literal(start)){
            if(term_int_value(start)>=term_int_value(inner_len)){
                return RewriteResponse::done(empty);
            }
        }
        //(str.substr (str.substr x a b) b d) ---> ""
        if(start==inner_len){
            return RewriteResponse::done(empty);
        }

        // (str.substr (str.substr x a b) c d)  -> substr(x, a+c, d)
        if(term_is_int_literal(len)&&term_is_int_literal(inner_start)){
            if(term_is_int_literal(inner_len)&&term_is_int_literal(start)){
                int start_val=term_int_value(start);
                int inner_start_val=term_int_value(inner_start);
                int inner_len_val=term_int_value(inner_len);
                int len_val=term_int_value(len);
                Term real_str = term_children(str)[0];
                // std::cout<<term_to_string(term)<<std::endl;
                // std::cout<<"inner_start_val+inner_len_val="<<inner_start_val+inner_len_val<<std::endl;
                // std::cout<<"len_val="<<len_val<<std::endl;
                if(start_val+len_val<=inner_len_val){
                    Term new_start=term_manager_->make_literal(std::to_string(start_val+inner_start_val), core::types::kIntSortId, false);
                    Term new_len=term_manager_->make_literal(std::to_string(len_val), core::types::kIntSortId, false);
                    Term result = term_manager_->mk_substr(real_str, new_start, new_len);
                    return RewriteResponse::again_full(result);
                }
            }
        }
    
        if(term_is_int_literal(inner_start)&&term_is_int_literal(start)){
            if(term_int_value(inner_start)==0&&term_int_value(start)==0&&term_is_int_literal(len)&&term_int_value(len)==1){
                Term cond = term_manager_->mk_lt(inner_len, len);
                // innerlen<len? "":substr(x,0,len)
                Term s_res = empty;
                Term real_str = term_children(str)[0];
                Term t_res = term_manager_->mk_substr(real_str, start, len);
                // std::cout<<term_to_string(inner_len)<<std::endl;
                auto ite_r = term_manager_->mk_ite(cond, s_res, t_res);
                // std::cout<<term_to_string(ite_r)<<std::endl;
                return RewriteResponse::again_full(ite_r);
            }
        }
    }        
    // todo: more substr rewrites after implementing CAV'19 techniques
    
    return RewriteResponse::done(term);
}

RewriteResponse StringTheoryRewriter::rewrite_at(const Term& term) {
    std::vector<Term> children = term_children(term);
    assert (children.size() == 2);
    Term str = children[0];
    Term index = children[1];
    
    // at("...", i) with constants
    if (is_string_literal(str) && term_is_int_literal(index)) {
        const utils::mstring& str_val = term_string_value(str);
        int index_val = term_int_value(index);
        if (index_val < 0 || static_cast<size_t>(index_val) >= str_val.size()) {
            Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
            return RewriteResponse::done(empty);
        }
        utils::mstring result_str = str_val.substr(static_cast<size_t>(index_val), 1);
        std::string encoded = "\"" + result_str.encode() + "\"";
        Term result = term_manager_->make_literal(encoded, core::types::kStringSortId, false, result_str);
        return RewriteResponse::done(result);
    }
    // str.at(str.at(s,i ),0) -> str.at(s,i)
    if (term_kind(str) == Kind::STR_AT) {
        if(term_is_int_literal(index) ){ 
            if(term_int_value(index) == 0){
                return RewriteResponse::again_full(str);
            }else{
                Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
                return RewriteResponse::done(empty);
            }
        }
    }

    // (str.at (str.from_int z) z)->ite z=0?"0":""
    if(term_kind(str)==Kind::STR_FROM_INT){
        Term int_str = term_children(str)[0];
        if(int_str==index){
            Term zero = term_manager_->mk_int(0);
            Term s_res = term_manager_->make_literal("0", core::types::kStringSortId, false, utils::mstring::decode("0"));
            Term t_res = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
            auto ite_r = term_manager_->mk_ite(term_manager_->mk_eq(index, zero), s_res, t_res);
            return RewriteResponse::again_full(ite_r);
        }
        return RewriteResponse::done(str);
    }

    // str.at(str.++(s1,s2,...,sn), i) -> str.at(si, i - sum of lengths of s1..si-1)
    if (term_kind(str) == Kind::STR_CONCAT && term_is_int_literal(index)) {
        std::vector<Term> concat_children = term_children(str);
        int index_val = term_int_value(index);
        int accumulated_length = 0;
        std::vector<TermId> new_concat_children;
        size_t pos = 0;
        for (; pos < concat_children.size(); ++pos) {
            Term child = concat_children[pos];
            size_t child_length = 0;
            if (is_string_literal(child)) {
                child_length = literal_length(child);
                if(index_val >= static_cast<int>(child_length)) {
                    index_val -= static_cast<int>(child_length);
                    continue;
                }
            }
            break;
        }
        if(pos==concat_children.size()){
            Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
            return RewriteResponse::done(empty);
        }
        
        if(is_string_literal(concat_children[pos])){
            const utils::mstring& str_val = term_string_value(concat_children[pos]);
            utils::mstring result_str = str_val.substr(static_cast<size_t>(index_val), 1);
            std::string encoded = "\"" + result_str.encode() + "\"";
            Term result = term_manager_->make_literal(encoded, core::types::kStringSortId, false, result_str);
            return RewriteResponse::done(result);
        }else{
            for(size_t i=pos;i<concat_children.size();++i){
                new_concat_children.push_back(concat_children[i].id());
            }
            if(new_concat_children.size()==1){
                Term at_term=term_manager_->make_application("str.at",{new_concat_children[0],term_manager_->make_literal(std::to_string(index_val),core::types::kIntSortId,false).id()},false,Kind::STR_AT);
                return RewriteResponse::again_full(at_term);
            }else{
                Term new_concat=term_manager_->make_application("str.++",new_concat_children,false,Kind::STR_CONCAT);
                Term at_term=term_manager_->make_application("str.at",{new_concat.id(),term_manager_->make_literal(std::to_string(index_val),core::types::kIntSortId,false).id()},false,Kind::STR_AT);
                if(new_concat_children.size()!=concat_children.size()){
                    return RewriteResponse::again_full(at_term);
                }
            }
        }
    }
    
    //  str.at(str.substr(s, n, m), 0) -> str.substr(s, n, 1)
    if(term_kind(str) == Kind::STR_SUBSTR && term_is_int_literal(index) && term_int_value(index) == 0) {
        std::vector<Term> substr_children = term_children(str);
        Term source_str = substr_children[0];
        Term start = substr_children[1];
        Term len = substr_children[2];
        if(term_is_string_literal(source_str)&&term_is_int_literal(start)&&term_is_int_literal(len)){
            if(!term_string_value(source_str).empty() && term_int_value(len)>=0&&term_int_value(start)>=0){
                Term len_one = term_manager_->make_literal("1", core::types::kIntSortId, false);
                Term new_substr = term_manager_->mk_substr(source_str, start, len_one);
                return RewriteResponse::again_full(new_substr);
            }
        }
    }


    //elim str.at(s,i) to str.substr(s,i,1)
    Term len_term=term_manager_->make_literal("1",core::types::kIntSortId,false);
    Term substr_term=term_manager_->make_application("str.substr",{str.id(),index.id(),len_term.id()},false,Kind::STR_SUBSTR);
    return RewriteResponse::again_full(substr_term);
}

RewriteResponse StringTheoryRewriter::rewrite_contains(const Term& term) {
    std::vector<Term> children = term_children(term);
    assert (children.size() == 2);
    Term haystack = children[0];
    Term needle = children[1];
    // contains(s, "") -> true 
    if (is_empty_string(needle)) {
        return RewriteResponse::done(term_manager_->kTrue());
    }
    // contains("",s) -> ""=s 
    if (is_empty_string(haystack)) {
        Term eq_term = term_manager_->make_application("=", {haystack.id(), needle.id()}, false, Kind::EQ);
        return RewriteResponse::again_full(eq_term);
    }
    // contains(s, s) -> true
    if (haystack == needle) {
        return RewriteResponse::done(term_manager_->kTrue());
    }

    //(str.contains "A" (str.substr "B" 0 z)) -> z<=0
    if(term_is_string_literal(haystack)&&term_string_value(haystack).size()==1){
        if(term_kind(needle)==Kind::STR_SUBSTR){
            if(term_is_int_literal(term_children(needle)[1])){
                if(term_int_value(term_children(needle)[1])==0){
                    if(term_is_string_literal(term_children(needle)[0])&&term_string_value(term_children(needle)[0]).size()==1){
                        Term var = term_children(needle)[2];
                        if(term_is_variable(var)&&haystack!=term_children(needle)[0]){
                            return RewriteResponse::done(term_manager_->mk_leq(var, term_manager_->mk_int(0)));
                        }
                    }
                }
            }
        }
    }
    //(str.contains x (str.replace x y x)) -> x = (str.replace x y x)
    if(term_kind(needle)==Kind::STR_REP){
        Term source_str=term_children(needle)[0], pattern_str=term_children(needle)[1], target_str=term_children(needle)[2];
        if(source_str==target_str&&source_str==haystack){
            Term eq_term = term_manager_->mk_eq(haystack, needle);
            return RewriteResponse::again_full(eq_term);
        }
    }
    
    // (str.contains (str.substr x z 1) x) -> x = (str.substr x z 1)
    if(term_kind(haystack)==Kind::STR_SUBSTR){
        Term source_str=term_children(haystack)[0], start=term_children(haystack)[1], lens=term_children(haystack)[2];
        if(term_is_int_literal(lens)&&term_int_value(lens)==1&&source_str==needle){
            Term eq_term = term_manager_->mk_eq(haystack, needle);
            return RewriteResponse::again_full(eq_term);

        }
    }

    // contains("...", "...") with both constants
    if (is_string_literal(haystack) && is_string_literal(needle)) {
        const utils::mstring& haystack_val = term_string_value(haystack);
        const utils::mstring& needle_val = term_string_value(needle);
        bool result = haystack_val.contains(needle_val);
        Term result_term = result? term_manager_->kTrue() : term_manager_->kFalse();
        return RewriteResponse::done(result_term);
    }
    // contains((str.at) s) if |s| > 1 -> false
    if(term_kind(haystack) == Kind::STR_AT) {
        if (is_string_literal(needle)) {
            size_t needle_len = literal_length(needle);
            if (needle_len > 1) {
                return RewriteResponse::done(term_manager_->kFalse());
            }
        }
    }
    // contains("A" (str.substr s 0)) -> prefix("A", s)
    if(term_is_string_literal(haystack)&&term_string_value(haystack).size()==1&&term_kind(needle)==Kind::STR_SUBSTR&&term_children(needle)[1]==term_manager_->make_literal("0", core::types::kIntSortId, false)){
        Term prefix_term=term_manager_->mk_str_prefixof(haystack,term_manager_->mk_str_concat({term_children(needle)[0],haystack}));
        return RewriteResponse::again_full(prefix_term);
    }
    //(str.contains x (str.++ x x)) -> x = ""
    if(term_kind(needle)==Kind::STR_CONCAT){
        if(term_children(needle)[0]==haystack){
            std::vector<Term> concat_children;
            for(int i=1;i<term_children(needle).size();++i){
                concat_children.push_back(term_children(needle)[i]);
            }
            Term new_concat=term_manager_->mk_str_concat(concat_children);
            Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
            Term eq_term = term_manager_->mk_eq(empty, new_concat);
            return RewriteResponse::again_full(eq_term);
        }
    }


    // if(string_utils_->evaluate_symbol_count(haystack,needle)){
    //     return RewriteResponse::done(term_manager_->kFalse());
    // }
    if(term_kind(haystack)==Kind::STR_SUBSTR&&term_children(haystack)[0]==needle){
        // (str.contains (str.substr x n n) x) -> x = ""
        if(term_children(haystack)[1]==term_children(haystack)[2]){
            Term eq_term = term_manager_->mk_eq(needle, term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{}));
            return RewriteResponse::done(eq_term);
        }
        if(term_is_int_literal(term_children(haystack)[1])&&term_int_value(term_children(haystack)[1])>0){
            Term eq_term = term_manager_->mk_eq(needle, term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{}));
            return RewriteResponse::done(eq_term);
        }
    }
    std::vector<Term> haystack_children = string_utils_->divide_str_term(haystack);
    std::vector<Term> needle_children = string_utils_->divide_str_term(needle);
    // todo: brute force here, need to be optimized in the future
    int h_size = haystack_children.size(), n_size = needle_children.size();
    for(int i=0;i<=h_size - n_size;++i){
        bool match = true;
        for(int j=0;j<n_size;++j){
            if(haystack_children[i+j]!=needle_children[j]){
                match = false;
                break;
            }
        }
        if(match){
            return RewriteResponse::done(term_manager_->kTrue());
        }
    }
    // len(needle) == len(haystack) -> new_eq
    int es_fl = string_utils_->estimate_length_order(haystack,needle);
    if(es_fl==-1)//|needle|>|haystack|
        return RewriteResponse::done(term_manager_->kFalse());
    if(es_fl==0){//|needle|==|haystack|
        Term eq_term = term_manager_->make_application("=", {haystack.id(), needle.id()}, false, Kind::EQ);
        return RewriteResponse::again_full(eq_term);
    }
    // (str.contains (str.substr x n (str.len y)) y) -> (= (str.substr x n (str.len y)) y)
    if(term_kind(haystack)==Kind::STR_SUBSTR){
        std::vector<Term> substr_children=term_children(haystack);
        Term substr_len=substr_children[2];
        if(term_kind(substr_len)==Kind::STR_LENGTH){
            std::vector<Term> len_children=term_children(substr_len);
            if(len_children[0]==needle){
                Term eq_term = term_manager_->make_application("=", {haystack.id(), needle.id()}, false, Kind::EQ);
                return RewriteResponse::again_full(eq_term);
            }
        }
    }

    if(term_kind(haystack)==Kind::STR_REP){
        // (str.contains (str.replace x y x) y) ---> (str.contains x y)
        std::vector<Term> rep_children=term_children(haystack);
        Term source_str=rep_children[0], pattern_str=rep_children[1], target_str=rep_children[2];
        if(target_str==source_str&&pattern_str==needle){
            Term contains_term=term_manager_->make_application("str.contains",{source_str.id(),needle.id()},false,Kind::STR_CONTAINS);
            return RewriteResponse::again_full(contains_term);
        }
    }

    if(term_kind(haystack)==Kind::STR_CONCAT){
        if(term_is_string_literal(needle)){
            // str.contains(str.replace(x,"A","a"), y) ---> str.contains(x, y) if y does not contain 'A' or 'a'
            auto children_h = term_children(haystack);
            std::vector<Term> new_contains_terms;
            for(const auto& child:children_h){
                if(term_kind(child)==Kind::STR_REP||term_kind(child)==Kind::STR_REP_ALL){
                    if(term_is_string_literal(term_children(child)[1])&&term_is_string_literal(term_children(child)[2])){
                        const utils::mstring& pattern_val = term_string_value(term_children(child)[1]);
                        const utils::mstring& target_val = term_string_value(term_children(child)[2]);
                        const utils::mstring& needle_val = term_string_value(needle);
                        std::set<utils::mstring::character> s1;
                        for(const auto& c:pattern_val.data()){
                            s1.insert(c);
                        }
                        for(const auto& c:target_val.data()){
                            s1.insert(c);
                        }
                        bool fl = false;
                        for(const auto& c:needle_val.data()){
                            if(s1.find(c)!=s1.end()){
                                fl = true;
                                break;
                            }
                        }
                        if(!fl){
                            new_contains_terms.push_back(term_children(child)[0]);
                        }else {
                            new_contains_terms.push_back(child);
                        }
                    }
                }else{
                    if(term_string_value(needle).size()==1&&term_is_string_literal(child)&&!term_string_value(child).contains(term_string_value(needle))){
                        continue;
                    }
                    new_contains_terms.push_back(child);
                }
            }
            Term new_haystack = term_manager_->mk_str_concat(new_contains_terms);
            Term new_term = term_manager_->mk_str_contains(new_haystack, needle);
            if(term!=new_term)
                return RewriteResponse::again_full(new_term);
        }
    }


    if(term_kind(haystack)==Kind::STR_FROM_INT){
        if(term_is_string_literal(needle)){
            const utils::mstring& needle_val = term_string_value(needle);
            if(!(needle_val.empty()||needle_val.is_decimal_number())){
                return RewriteResponse::done(term_manager_->kFalse());
            }
        }
    }
    if(term_kind(needle)==Kind::STR_REP){
        // (str.contains x (str.replace y x y)) ---> (str.contains x y)
        std::vector<Term> rep_children=term_children(needle);
        Term source_str=rep_children[0], pattern_str=rep_children[1], target_str=rep_children[2];
        if(target_str==source_str&&pattern_str==haystack){
            Term contains_term=term_manager_->make_application("str.contains",{haystack.id(),source_str.id()},false,Kind::STR_CONTAINS);
            return RewriteResponse::again_full(contains_term);
        }
        //(str.contains x (str.replace "" x y)) ---> (= "" (str.replace "" x y))
        if(term_is_string_literal(source_str)&&is_empty_string(source_str)&&haystack==pattern_str){
            Term eq_term = term_manager_->make_application("=", {source_str.id(), needle.id()}, false, Kind::EQ);
            return RewriteResponse::again_full(eq_term);
        }
    }
    
    // todo: min_length in Z3
    // todo: more substr rewrites after implementing CAV'19 techniques
    return RewriteResponse::done(term);
}



RewriteResponse StringTheoryRewriter::rewrite_prefixof(const Term& term) {
    std::vector<Term> children = term_children(term);
    assert (children.size() == 2);
    
    Term prefix = children[0];
    Term str = children[1];
    
    // prefixof("", s) -> true (empty string is prefix of any string)
    if (is_empty_string(prefix)) {
        Term true_term = term_manager_->kTrue();
        return RewriteResponse::done(true_term);
    }
    // prefixof(s, s) -> true
    if (prefix == str) {
        Term true_term = term_manager_->kTrue();
        return RewriteResponse::done(true_term);
    }

    // (str.prefixof x (str.++ "A" x)) -> str.in_re x re.* "A"
    if(term_is_variable(prefix)&&term_kind(str)==Kind::STR_CONCAT){
        auto concat_str=term_children(str);
        if(concat_str.size()==2&&term_is_string_literal(concat_str[0])&&concat_str[1]==prefix){
            Term in_re_term=term_manager_->mk_str_in_re(prefix, term_manager_->mk_re_star(term_manager_->mk_str_to_re(concat_str[0])));
            return RewriteResponse::again_full(in_re_term);
        }
    }

    //(str.prefixof x (str.at x 1)) -> x= ""
    if(term_kind(str)==Kind::STR_SUBSTR){
        Term start = term_children(str)[1];
        Term len = term_children(str)[2];

        if(is_one(len)&&is_one(start)&&term_children(str)[0]==prefix){
            Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
            Term eq_term = term_manager_->mk_eq(prefix, empty);
            return RewriteResponse::done(eq_term);
        }
    }

    //(str.prefixof (str.replace x y x) y)->str.prefixof(x,y)
    if(term_kind(prefix)==Kind::STR_REP){
        Term source_str=term_children(prefix)[0], pattern_str=term_children(prefix)[1], target_str=term_children(prefix)[2];
        if(target_str==source_str&&pattern_str==str){
            Term prefix_term=term_manager_->mk_str_prefixof(source_str, str);
            return RewriteResponse::again_full(prefix_term);
        }
    }

    //(str.prefixof (str.replace "" x y) y)->true
    if(term_kind(prefix)==Kind::STR_REP){
        Term source_str=term_children(prefix)[0], pattern_str=term_children(prefix)[1], target_str=term_children(prefix)[2];
        Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
        if(target_str==str&&empty==source_str){
            Term true_term = term_manager_->kTrue();
            return RewriteResponse::done(true_term);
        }
        // (str.prefixof (str.replace x y x) x) -> x = (str.replace x y x)
        if(term_is_variable(str)&&term_children(prefix)[0]==str&&term_children(prefix)[2]==str){
            Term eq_term = term_manager_->mk_eq(str, prefix);
            return RewriteResponse::again_full(eq_term);
        }
        if(is_alphaic(target_str)&&is_alphaic(pattern_str)){
             Term eq_term = term_manager_->mk_eq(str, prefix);
            return RewriteResponse::again_full(eq_term);
        }
    }
    if(term_kind(prefix)==Kind::STR_CONCAT){
        if(term_is_variable(str)&&term_children(prefix)[0]==str){
            std::vector<Term> concat_children;
            for(int i=1;i<term_children(prefix).size();++i){
                concat_children.push_back(term_children(prefix)[i]);
            }
            Term new_concat = term_manager_->mk_str_concat(concat_children);
            Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
            Term eq_term = term_manager_->mk_eq(new_concat, empty);
            return RewriteResponse::again_full(eq_term);
        }
        if(term_is_variable(str)&&term_children(prefix).back()==str){
            std::vector<Term> concat_children;
            for(int i=0;i<(int)(term_children(prefix).size())-1;++i){
                concat_children.push_back(term_children(prefix)[i]);
            }
            Term new_concat = term_manager_->mk_str_concat(concat_children);
            Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
            Term eq_term = term_manager_->mk_eq(new_concat, empty);
            return RewriteResponse::again_full(eq_term);
        }
    }

    // (str.prefixof x (str.replace x y "") ->  x =y
    if(term_kind(str)==Kind::STR_REP){
        Term source_str=term_children(str)[0], pattern_str=term_children(str)[1], target_str=term_children(str)[2];
        if(term_is_string_literal(target_str)&&is_empty_string(target_str)&&prefix==source_str){
            Term eq_term = term_manager_->mk_eq(str, prefix);
            return RewriteResponse::again_full(eq_term);
        }
        // (str.prefixof x (str.replace y x y)) -> (str.prefixof x y)
        if(prefix==pattern_str&&source_str==target_str){
            Term eq_term = term_manager_->mk_str_prefixof(prefix, source_str);
            return RewriteResponse::again_full(eq_term);
        }
        if(is_alphaic(target_str)&&is_alphaic(pattern_str)&&prefix==source_str){
             Term eq_term = term_manager_->mk_eq(str, prefix);
            return RewriteResponse::again_full(eq_term);
        }
    }

    // (str.prefixof (str.substr x 0 z) x) -> true
    if(term_kind(prefix)==Kind::STR_SUBSTR){
        Term start = term_children(prefix)[1];
        Term len = term_children(prefix)[2];
        if(term_is_int_literal(start)&&term_int_value(start)==0&&term_children(prefix)[0]==str){
            Term true_term = term_manager_->kTrue();
            return RewriteResponse::done(true_term);
        }
    }

    //(str.prefixof x (str.substr x 0 z))->x = (str.substr x 0 z)
    if(term_kind(str)==Kind::STR_SUBSTR){
        Term start = term_children(str)[1];
        Term len = term_children(str)[2];
        if(term_is_int_literal(start)&&term_int_value(start)==0&&term_children(str)[0]==prefix){
            Term eq_term = term_manager_->mk_eq(str, prefix);
            return RewriteResponse::again_full(eq_term);
        }
        if(((term_is_int_literal(start)&&term_int_value(start)>0)||start==len)&&term_children(str)[0]==prefix){
            Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
            Term eq_term = term_manager_->mk_eq(prefix, empty);
            return RewriteResponse::again_full(eq_term);
        }
    }

    // (str.prefixof x (str.replace "" y x)) -> x = (str.replace "" y x)
    if(term_kind(str)==Kind::STR_REP){
        Term source_str=term_children(str)[0], pattern_str=term_children(str)[1], target_str=term_children(str)[2];
        if(term_is_string_literal(source_str)&&is_empty_string(source_str)&&prefix==target_str){
            Term eq_term = term_manager_->mk_eq(str, prefix);
            return RewriteResponse::again_full(eq_term);
        }
    }

    // prefixof(s, "") -> = s ""
    if (is_empty_string(str)) {
        Term eq_term = term_manager_->make_application("=", {prefix.id(), str.id()}, false, Kind::EQ);
        return RewriteResponse::again_full(eq_term);
    }
    if(term_kind(str)==Kind::STR_SUBSTR){
        Term len =  term_children(str)[2];
        if(term_is_string_literal(prefix)&&term_string_value(prefix).size()==1){
            if(term_is_int_literal(len)){
                Term new_substr = term_manager_->mk_substr(term_children(str)[0], term_children(str)[1], term_manager_->mk_int(1));
                Term eq_term  = term_manager_->mk_eq(prefix,new_substr);
                return RewriteResponse::again_full(eq_term);
            }
        }
    }
    // prefixof("...", "...") with both constants
    if (is_string_literal(prefix) && is_string_literal(str)) {
        const utils::mstring& prefix_val = term_string_value(prefix);
        const utils::mstring& str_val = term_string_value(str);
        bool result = str_val.prefixOf(prefix_val);
        Term result_term = result? term_manager_->kTrue(): term_manager_->kFalse();
        return RewriteResponse::done(result_term);
    }
    if(string_utils_->estimate_length_order(prefix,str)==1){
        return RewriteResponse::done(term_manager_->kFalse());
    }
    if(string_utils_->estimate_length_order(prefix,str)==0){
        Term eq_term = term_manager_->make_application("=", {prefix.id(), str.id()}, false, Kind::EQ);
        return RewriteResponse::again_full(eq_term);
    }
    auto lhs_terms = string_utils_->divide_str_term(prefix);
    auto rhs_terms = string_utils_->divide_str_term(str);
    size_t lhs_size = lhs_terms.size();
    size_t rhs_size = rhs_terms.size();
    // check if lhs_terms is prefix of rhs_terms
    if (lhs_size <= rhs_size) {
        bool is_prefix = true;
        for (size_t i = 0; i < lhs_size; ++i) {
            if (lhs_terms[i] != rhs_terms[i]) {
                if(is_string_literal(lhs_terms[i])&&is_string_literal(rhs_terms[i])){
                    return RewriteResponse::done(term_manager_->kFalse());
                }
                is_prefix = false;
                break;
            }
        }
        if (is_prefix) {
            return RewriteResponse::done(term_manager_->kTrue());
        }
        std::multiset<TermId> lhs_multiset,rhs_multiset;
        for(const auto& t:lhs_terms){
            lhs_multiset.insert(t.id());
        }
        for(size_t i=0;i<lhs_size;++i){
            rhs_multiset.insert(rhs_terms[i].id());
        }
        if (lhs_multiset == rhs_multiset) {
            Term new_rhs_term = make_term(rhs_terms[lhs_size - 1].id(), term.context());
            std::vector<TermId> new_rhs_ids;
            for (size_t i = 0; i < lhs_size; ++i) {
                new_rhs_ids.push_back(rhs_terms[i].id());
            }
            if(lhs_size>1)
                new_rhs_term = term_manager_->make_application("str.++", new_rhs_ids, false, Kind::STR_CONCAT);
            Term eq_term = term_manager_->make_application("=", {new_rhs_term.id(), prefix.id()}, false, Kind::EQ);
            return RewriteResponse::again_full(eq_term);
        }
    }
    // str.prefixof(str.replace(x,y,x), y) -> str.prefixof(x, y)
    if(term_kind(str)==Kind::STR_REP){
        std::vector<Term> rep_children=term_children(str);
        Term source_str=rep_children[0], pattern_str=rep_children[1], target_str=rep_children[2];
        if(source_str==target_str&&pattern_str==str){
            Term prefixof_term=term_manager_->make_application("str.prefixof",{source_str.id(),pattern_str.id()},false,Kind::STR_PREFIXOF);
            return RewriteResponse::again_full(prefixof_term);
        }
    }
    return RewriteResponse::done(term);
}

RewriteResponse StringTheoryRewriter::rewrite_suffixof(const Term& term) {
    std::vector<Term> children = term_children(term);
    assert (children.size() == 2);
    
    Term suffix = children[0];
    Term str = children[1];
    
    // suffixof("", s) -> true (empty string is suffix of any string)
    if (is_empty_string(suffix)) {
        Term true_term = term_manager_->kTrue();
        return RewriteResponse::done(true_term);
    }
    // suffixof(s, s) -> true
    if (suffix == str) {
        Term true_term = term_manager_->kTrue();
        return RewriteResponse::done(true_term);
    }

    // (str.suffixof x (str.++ x "A" )) -> str.in_re x re.* "A"
    if(term_is_variable(suffix)&&term_kind(str)==Kind::STR_CONCAT){
        auto concat_str=term_children(str);
        if(concat_str.size()==2&&term_is_string_literal(concat_str[1])&&concat_str[0]==suffix){
            Term in_re_term=term_manager_->mk_str_in_re(suffix, term_manager_->mk_re_star(term_manager_->mk_str_to_re(concat_str[1])));
            return RewriteResponse::again_full(in_re_term);
        }
    }
   

    if(term_kind(str)==Kind::STR_SUBSTR){
        Term start = term_children(str)[1];
        Term inter_str = term_children(str)[0];
        if(inter_str==suffix&&term_is_int_literal(start)&&term_int_value(start)==0){
            Term eq = term_manager_->mk_eq(suffix, str);
            return RewriteResponse::again_full(eq);
        }
        if(inter_str==suffix&&(term_children(str)[2]==start||(term_is_int_literal(start)&&term_int_value(start)>0))){
             // (str.suffixof x (str.substr x z z) -> x =""
            Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
            Term eq_term = term_manager_->mk_eq(suffix, empty);
            return RewriteResponse::again_full(eq_term);
        }
    }

    // suffixof(s, "") -> = s ""
    if (is_empty_string(str)) {
        Term eq_term = term_manager_->make_application("=", {suffix.id(), str.id()}, false, Kind::EQ);
        return RewriteResponse::again_full(eq_term);
    }
    if(string_utils_->estimate_length_order(suffix,str)==1){
        return RewriteResponse::done(term_manager_->kFalse());
    }


    if(string_utils_->estimate_length_order(suffix,str)==0){
        Term eq_term = term_manager_->make_application("=", {suffix.id(), str.id()}, false, Kind::EQ);
        return RewriteResponse::again_full(eq_term);
    }

    // (str.suffixof x (str.replace x y "") -> x= (str.replace x y "")
    if(term_kind(str)==Kind::STR_REP){
        Term source_str=term_children(str)[0], pattern_str=term_children(str)[1], target_str=term_children(str)[2];
        if(term_is_string_literal(target_str)&&is_empty_string(target_str)&&suffix==source_str){
            Term eq_term = term_manager_->mk_eq(suffix,str);
            return RewriteResponse::again_full(eq_term);
        }
    }

    if(term_kind(str)==Kind::STR_SUBSTR){
        Term start = term_children(str)[1];
        Term len = term_children(str)[2];

        if(is_one(len)&&is_one(start)&&term_children(str)[0]==suffix){
            Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
            Term eq_term = term_manager_->mk_eq(suffix, empty);
            return RewriteResponse::done(eq_term);
        }
    }

    if(term_kind(suffix)==Kind::STR_REP){
        Term source_str=term_children(suffix)[0], pattern_str=term_children(suffix)[1], target_str=term_children(suffix)[2];
        // (str.suffixof (str.replace x y x) x) -> x = (str.replace x y x)
        if(term_is_variable(str)&&term_children(suffix)[0]==str&&term_children(suffix)[2]==str){
            Term eq_term = term_manager_->mk_eq(str, suffix);
            return RewriteResponse::again_full(eq_term);
        }
        if(is_alphaic(target_str)&&is_alphaic(pattern_str)){
             Term eq_term = term_manager_->mk_eq(str, suffix);
            return RewriteResponse::again_full(eq_term);
        }
        //(str.suffixof (str.replace x y x) y)->str.suffixof(x,y)
        if(source_str==target_str&&pattern_str==str){
            Term suffix_term=term_manager_->mk_str_suffixof(source_str, str);
            return RewriteResponse::again_full(suffix_term);
        }
    }


    if(term_kind(str)==Kind::STR_SUBSTR){
        Term len =  term_children(str)[2];
        if(term_is_string_literal(suffix)&&term_string_value(suffix).size()==1){
            if(term_is_int_literal(len)){
                Term new_substr = term_manager_->mk_substr(str, term_children(str)[1], term_manager_->mk_int(1));
                Term eq_term  = term_manager_->mk_eq(suffix,new_substr);
                return RewriteResponse::again_full(eq_term);
            }
        }
    }
    //(str.suffixof (str.++ x y) x) -> y = ""
    if(term_kind(suffix)==Kind::STR_CONCAT){
        if(term_is_variable(str)&&term_children(suffix)[0]==str){
            Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
            std::vector<Term> concat_children;
            for(int i=1;i<term_children(suffix).size();++i){
                concat_children.push_back(term_children(suffix)[i]);
            }
            Term new_concat = term_manager_->mk_str_concat(concat_children);
            Term eq_term = term_manager_->mk_eq(new_concat, empty);
            
            return RewriteResponse::again_full(eq_term);
        }
        if(term_is_variable(str)&&term_children(suffix).back()==str){
            Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
            std::vector<Term> concat_children;
            for(int i=0;i<(int)(term_children(suffix).size())-1;++i){
                concat_children.push_back(term_children(suffix)[i]);
            }
            Term new_concat = term_manager_->mk_str_concat(concat_children);
            Term eq_term = term_manager_->mk_eq(new_concat, empty);
            
            return RewriteResponse::again_full(eq_term);
        }
    }

    // (str.suffixof (str.replace "" x y) y) -> true
    if(term_kind(suffix)==Kind::STR_REP){
        Term source_str=term_children(suffix)[0], pattern_str=term_children(suffix)[1], target_str=term_children(suffix)[2];
        if(term_is_string_literal(source_str)&&is_empty_string(source_str)&&str==target_str){
            Term true_term = term_manager_->kTrue();
            return RewriteResponse::done(true_term);
        }
        
    }   

    // (str.suffixof x (str.replace "" y x)) -> x = (str.replace "" y x)
    if(term_kind(str)==Kind::STR_REP){
        Term source_str=term_children(str)[0], pattern_str=term_children(str)[1], target_str=term_children(str)[2];
        if(term_is_string_literal(source_str)&&is_empty_string(source_str)&&suffix==target_str){
            Term eq_term = term_manager_->mk_eq(str, suffix);
            return RewriteResponse::again_full(eq_term);
        }
        if(is_alphaic(target_str)&&is_alphaic(pattern_str)&&suffix==source_str){
             Term eq_term = term_manager_->mk_eq(str, suffix);
            return RewriteResponse::again_full(eq_term);
        }
    }
    
    // suffixof("...", "...") with both constants
    if (is_string_literal(suffix) && is_string_literal(str)) {
        const utils::mstring& suffix_val = term_string_value(suffix);
        const utils::mstring& str_val = term_string_value(str);
        bool result = str_val.suffixOf(suffix_val);
        Term result_term = result? term_manager_->kTrue(): term_manager_->kFalse();
        return RewriteResponse::done(result_term);
    }

    auto lhs_terms = string_utils_->divide_str_term(suffix);
    auto rhs_terms = string_utils_->divide_str_term(str);
    size_t lhs_size = lhs_terms.size();
    size_t rhs_size = rhs_terms.size();
    // check if lhs_terms is suffix of rhs_terms
    if (lhs_size <= rhs_size) {
        bool is_suffix = true;
        for (size_t i = 0; i < lhs_size; ++i) {
            if (lhs_terms[lhs_size - 1 - i] != rhs_terms[rhs_size - 1 - i]) {
                if(is_string_literal(lhs_terms[lhs_size - 1 - i])&&is_string_literal(rhs_terms[rhs_size - 1 - i])){
                    return RewriteResponse::done(term_manager_->kFalse());
                }
                is_suffix = false;
                break;
            }
        }
        if (is_suffix) {
            return RewriteResponse::done(term_manager_->kTrue());
        }
        std::multiset<TermId> lhs_multiset,rhs_multiset;
        for(const auto& t:lhs_terms){
            lhs_multiset.insert(t.id());
        }
        for(size_t i=0;i<lhs_size;++i){
            rhs_multiset.insert(rhs_terms[rhs_size - 1 - i].id());
        }
        if (lhs_multiset == rhs_multiset) {
            Term new_rhs_term = make_term(rhs_terms[rhs_size - lhs_size].id(), term.context());
            std::vector<TermId> new_rhs_ids;
            for (size_t i = 0; i < lhs_size; ++i) {
                new_rhs_ids.push_back(rhs_terms[rhs_size - lhs_size + i].id());
            }
            if(lhs_size>1)
                new_rhs_term = term_manager_->make_application("str.++", new_rhs_ids, false, Kind::STR_CONCAT);
            Term eq_term = term_manager_->make_application("=", {new_rhs_term.id(), suffix.id()}, false, Kind::EQ);
            return RewriteResponse::again_full(eq_term);
        }
    }
    // need to check
    // str.suffixof(str.replace(x,y,x), y) -> str.suffixof(x, y)
    if(term_kind(str)==Kind::STR_REP){
        std::vector<Term> rep_children=term_children(str);
        Term source_str=rep_children[0], pattern_str=rep_children[1], target_str=rep_children[2];
        if(source_str==target_str&&pattern_str==str){
            Term suffixof_term=term_manager_->make_application("str.suffixof",{source_str.id(),pattern_str.id()},false,Kind::STR_SUFFIXOF);
            return RewriteResponse::again_full(suffixof_term);
        }
    }
    
    return RewriteResponse::done(term);
}

RewriteResponse StringTheoryRewriter::rewrite_indexof(const Term& term) {
    
    std::vector<Term> children = term_children(term);
    assert(children.size()==3);

    Term haystack = children[0];
    Term needle = children[1];
    int start_pos = 0;
    bool start_pos_enabled = term_is_int_literal(children[2]);
    
    if (children.size() == 3 && start_pos_enabled) {
        start_pos = term_int_value(children[2]);
    }
    if(start_pos<0){
        return RewriteResponse::done(term_manager_->make_literal("-1", core::types::kIntSortId, false));
    }

    // indexof(s, "") -> 0 if start_pos <= len(s), else -1
    if (is_empty_string(needle)) {
        if (is_string_literal(haystack)) {
            if(start_pos_enabled){
                const utils::mstring& haystack_val = term_string_value(haystack);
                int result = (start_pos >= 0 && static_cast<size_t>(start_pos) <= haystack_val.size()) ? start_pos : -1;
                Term result_term = term_manager_->make_literal(std::to_string(result), core::types::kIntSortId, false);
                return RewriteResponse::done(result_term);
            }
        }
    }
    
    // indexof("...", "...", start) with all constants
    if (is_string_literal(haystack) && is_string_literal(needle)&&start_pos_enabled) {
        const utils::mstring& haystack_val = term_string_value(haystack);
        const utils::mstring& needle_val = term_string_value(needle);
        size_t result_idx = haystack_val.indexOf(needle_val, static_cast<size_t>(start_pos));
        int result = (result_idx == utils::mstring::npos) ? -1 : static_cast<int>(result_idx);
        Term result_term = term_manager_->make_literal(std::to_string(result), core::types::kIntSortId, false);
        return RewriteResponse::done(result_term);
    }

    // str.indexof( x, x, 0 ) --> 0
    if ( haystack == needle) {
        if(start_pos_enabled){
            Term result_term = term_manager_->make_literal("0", core::types::kIntSortId, false);
            if(start_pos != 0)
                result_term = term_manager_->make_literal("-1", core::types::kIntSortId, false);
            return RewriteResponse::done(result_term);
        }
    }
    if(start_pos_enabled){
        // indexof(substr(x,y,len1), z, len2) and len2 > len1 -> -1 
        if(term_kind(haystack)==Kind::STR_SUBSTR){
            std::vector<Term> substr_children=term_children(haystack);
            Term substr_len=substr_children[2];
            if(term_is_int_literal(substr_len)){
                int substr_len_val=term_int_value(substr_len);
                if(start_pos>=substr_len_val){
                    return RewriteResponse::done(term_manager_->make_literal("-1", core::types::kIntSortId, false));
                }
            }
        }
    }
    auto lhs_terms = string_utils_->divide_str_term(haystack);
    auto rhs_terms = string_utils_->divide_str_term(needle);
    size_t lhs_size = lhs_terms.size();
    size_t rhs_size = rhs_terms.size();
    if(string_utils_->estimate_length_order(needle,haystack)==1){
        return RewriteResponse::done(term_manager_->make_literal("-1", core::types::kIntSortId, false));
    }
    // try to reduce start_pos
    if(start_pos_enabled){ 
        if(term_is_string_literal(haystack)&&term_string_value(haystack).size()<start_pos){
            return RewriteResponse::done(term_manager_->make_literal("-1", core::types::kIntSortId, false));
        } 
        if(start_pos==0&&lhs_size>=rhs_size){
            
            // indexof((str.++ x y z), y, 0)-> indexof((str.++ x y),y,0), here y may also be a concat term
            for(int i=0;i<=(int)lhs_size-(int)rhs_size-1;++i){
                bool match = true;
                for(size_t j=0;j<rhs_size;++j){
                    if (lhs_terms[i+j] != rhs_terms[j]) {
                        match = false;
                        break;
                    }
                }
                if(match){
                    std::vector<TermId> new_lhs_terms;
                    for(size_t k=0;k<i+rhs_size;++k){
                        new_lhs_terms.push_back(lhs_terms[k].id());
                    }
                    if(new_lhs_terms.size()==1){
                        
                        Term new_haystack=make_term(new_lhs_terms[0],term.context());
                        Term indexof_term=term_manager_->make_application("str.indexof",{new_haystack.id(),needle.id(),term_manager_->make_literal("0",core::types::kIntSortId,false).id()},false,Kind::STR_INDEXOF);
                        return RewriteResponse::again_full(indexof_term);
                    }else{
                        Term new_haystack=term_manager_->make_application("str.++",new_lhs_terms,false,Kind::STR_CONCAT);
                        Term indexof_term=term_manager_->make_application("str.indexof",{new_haystack.id(),needle.id(),term_manager_->make_literal("0",core::types::kIntSortId,false).id()},false,Kind::STR_INDEXOF);
                        return RewriteResponse::again_full(indexof_term);
                    }
                }
            }

        }
        if(start_pos>0){
            bool reduced= false;
            std::vector<TermId> new_lhs_terms;
            int new_pos = 0;
            for(size_t i=0;i<lhs_size;++i){
                new_pos = i+1;
                if(start_pos==0)break;
                if(is_string_literal(lhs_terms[i])){
                    assert(literal_length(lhs_terms[i])==1);
                    reduced = true;
                    start_pos--;
                }else break;
            }
            if(reduced){
                for(size_t i=new_pos;i<lhs_size;++i){
                    new_lhs_terms.push_back(lhs_terms[i].id());
                }
                Term new_haystack=term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
                if(new_lhs_terms.size()==1){
                    new_haystack=make_term(new_lhs_terms[0],term.context());
                }else if(new_lhs_terms.size()>1){
                    new_haystack=term_manager_->make_application("str.++",new_lhs_terms,false,Kind::STR_CONCAT);
                }
                Term indexof_term=term_manager_->make_application("str.indexof",{new_haystack.id(),needle.id(),term_manager_->make_literal(std::to_string(start_pos),core::types::kIntSortId,false).id()},false,Kind::STR_INDEXOF);
                return RewriteResponse::again_full(indexof_term);
            }
        }
    }

    //todo: add more
    return RewriteResponse::done(term);
}

// todo: not finished yet
RewriteResponse StringTheoryRewriter::rewrite_replace(const Term& term) {
    std::vector<Term> children = term_children(term);
    assert(children.size() == 3);
    
    Term source_str = children[0];
    Term pattern_str = children[1];
    Term target_str = children[2];
    
    // str.replace(s, "", t) -> str.++(t, s)
    if (is_empty_string(pattern_str)) {
        Term concat_term = term_manager_->mk_str_concat({target_str, source_str});
        return RewriteResponse::again_full(concat_term);
    }

    // (str.replace x (str.replace "" y x) "") -> ite(y = ""?"" x)
    if(term_kind(pattern_str)==Kind::STR_REP){
        Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
        Term inter_str = term_children(pattern_str)[0];
        Term inter_pattern = term_children(pattern_str)[1];
        Term inter_target = term_children(pattern_str)[2];
        if(inter_target==source_str&&inter_str==empty&&target_str==empty){
            Term ite = term_manager_->mk_ite(term_manager_->mk_eq(inter_pattern, empty), empty, source_str);
            // std::cout<<term_to_string(ite)<<"\n";
            // exit(-1);
            return RewriteResponse::again_full(ite);
        }
    }

    // (str.replace "" (str.replace "" x y) y) -> (ite (= x "") "" y)
    if(term_kind(pattern_str)==Kind::STR_REP){
        Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
        if(source_str==empty){
            Term inter_source  = term_children(pattern_str)[0];
            Term inter_pattern = term_children(pattern_str)[1];
            Term inter_target = term_children(pattern_str)[2];
            if(term_is_variable(inter_pattern)&&term_is_variable(inter_target)&&inter_target==target_str){
                Term ite = term_manager_->mk_ite(term_manager_->mk_eq(inter_pattern, empty), empty, inter_target);
                if(inter_source!=empty&&term_is_string_literal(inter_source)){
                    ite = empty;
                }
                return RewriteResponse::again_full(ite);
            }
        }
    }


    // str.replace("", s, "") -> ""
    if (is_empty_string(source_str)&&is_empty_string(target_str)) {
        return RewriteResponse::done(source_str);
    }
    // str.replace(s, t, t) -> s
    if ( target_str == pattern_str) {
        return RewriteResponse::done(source_str);
    }
    // str.replace(s, s, t) -> t
    if (source_str == pattern_str) {
        return RewriteResponse::done(target_str);
    }

    // (str.replace "B" (str.substr "B" z 1) "B")
    if(term_kind(pattern_str)==Kind::STR_SUBSTR){
        Term start = term_children(pattern_str)[1];
        Term inter_str = term_children(pattern_str)[0];
        Term len = term_children(pattern_str)[2];
        if(source_str==target_str&&term_is_int_literal(len)&&term_int_value(len)==1&&term_is_string_literal(source_str)&&term_string_value(source_str).size()==1){
            if(term_is_string_literal(inter_str)&&term_string_value(inter_str).size()==1){
                // start==0?source_str:source_str+target_str
                Term ite = term_manager_->mk_ite(term_manager_->mk_eq(start, term_manager_->mk_int(0)), source_str, term_manager_->mk_str_concat({target_str,source_str }));
                return RewriteResponse::again_full(ite);
            }
        }
    }

    //(str.replace "B" (str.replace "B" x "B") y) -> ite(and(x="",y="")?"B":y)
    if(is_alphaic(source_str)){
        if(term_kind(pattern_str)==Kind::STR_REP){
            Term source_str2 = term_children(pattern_str)[0];
            Term pattern_str2 = term_children(pattern_str)[1];
            Term target_str2 = term_children(pattern_str)[2];
            if(source_str2==source_str&&target_str2==source_str){
                if(term_is_variable(pattern_str2)&&term_is_variable(target_str)){
                    Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
                    Term ite = term_manager_->mk_ite(term_manager_->mk_eq(pattern_str2, empty), source_str, target_str);
                    return RewriteResponse::again_full(ite);
                }
            }
        }
    }


    // str.replace(x,(+ ... x ...) c)-> ...+...=""?c:x
    if(term_is_variable(source_str)){
        if(term_kind(pattern_str)==Kind::STR_CONCAT){
            std::vector<Term> concat_children;
            bool is_first = false;
            for(int i=0;i<term_children(pattern_str).size();++i){
                if(term_children(pattern_str)[i]==source_str){
                    if(is_first){
                        concat_children.push_back(term_children(pattern_str)[i]);
                    }
                    is_first = true;
                }else{
                    concat_children.push_back(term_children(pattern_str)[i]);
                }
            }
            if(is_first){
                Term new_concat = term_manager_->mk_str_concat(concat_children);
                Term empty = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
                Term eq_term = term_manager_->mk_eq(new_concat, empty);
                Term ite = term_manager_->mk_ite(eq_term, target_str, source_str);
                if(target_str==source_str){
                    return RewriteResponse::again_full(target_str);
                }
                if(target_str!=new_concat){
                    return RewriteResponse::again_full(ite);
                }else{
                    ite = term_manager_->mk_ite(eq_term, empty, source_str);
                    return RewriteResponse::again_full(ite);
                }
            }
        }
    }

    // str.replace("...", "...", "...") with all constants
    if (is_string_literal(source_str) && is_string_literal(pattern_str) && is_string_literal(target_str)) {
        const utils::mstring& source_val = term_string_value(source_str);
        const utils::mstring& pattern_val = term_string_value(pattern_str);
        const utils::mstring& target_val = term_string_value(target_str);
        utils::mstring result_val = source_val.replace(pattern_val, target_val);
        std::string encoded = "\"" + result_val.encode() + "\"";
        Term result_term = term_manager_->make_literal(encoded, core::types::kStringSortId, false, result_val);
        return RewriteResponse::done(result_term);
    }

    if(is_string_literal(source_str)&&is_string_literal(pattern_str)){
        const utils::mstring& source_val = term_string_value(source_str);
        const utils::mstring& pattern_val = term_string_value(pattern_str);
        if(!source_val.contains(pattern_val)){
            return RewriteResponse::done(source_str);
        }
    }

    auto source_divided = string_utils_->divide_str_term(source_str);
    auto pattern_divided = string_utils_->divide_str_term(pattern_str);
    auto target_divided = string_utils_->divide_str_term(target_str);
    if(pattern_divided.size()==1&&is_string_literal(pattern_divided[0])){
        // str.replace(s+s+s,"c",t) where c is a char literal -> str.replace(s, c, t)+s+s
        std::vector<Term> new_source_divided=string_utils_->find_minimal_loop(source_divided);
        if(new_source_divided.size()<source_divided.size()){
            Term new_source_str=term_manager_->mk_str_concat(new_source_divided);
            Term replace_term=term_manager_->mk_str_replace(new_source_str,pattern_str,target_str);
            std::vector<Term> concat_children={replace_term};
            for(size_t i=new_source_divided.size();i<source_divided.size();++i){
                concat_children.push_back(source_divided[i]);
            }
            Term result=term_manager_->mk_str_concat(concat_children);
            return RewriteResponse::again_full(result);
        }
    }
    size_t source_size = source_divided.size();
    size_t pattern_size = pattern_divided.size();
    // if pattern is a prefix of source
    auto check_contain = [&](size_t start_pos) -> int {
        for(size_t i=0;i<pattern_size&&i+start_pos<source_size;++i){
            if(source_divided[start_pos + i] == pattern_divided[i]){
                continue;
            }
            if(is_string_literal(source_divided[start_pos + i])&&is_string_literal(pattern_divided[i])){
                return -1;
            }
            return 0;
        }
        return 1;
    };
    for(size_t i = 0;i<source_size;i++){
        int tmp = check_contain(i);
        if(tmp==0){
            if(i){
                // s = a1+a2 \wedge a1 not contain pattern -> str.++ a1 (str.replace a2 pattern target)
                auto a1 = string_utils_->extract_subvector(i, source_divided.data());
                auto a2 = string_utils_->extract_subvector(source_size-i, source_divided.data() + i);
                Term a1_term=term_manager_->mk_str_concat(a1), a2_term=term_manager_->mk_str_concat(a2);
                Term replace_term=term_manager_->mk_str_replace(a2_term,pattern_str,target_str);
                Term result = term_manager_->mk_str_concat({a1_term, replace_term});
                return RewriteResponse::again_full(result);
            }
            break;
        }
        if(tmp==1){
            if(i+pattern_size>source_size){
                // s=a1+a2  -> ite(a2=t,a1+t',a) 
                auto a1 = string_utils_->extract_subvector(i, source_divided.data());
                auto a2 = string_utils_->extract_subvector(source_size - i, source_divided.data() + i);
                Term a1_term = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
                Term a2_term = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
                if(!a1.empty()){
                    a1_term=term_manager_->mk_str_concat(a1);
                }
                if(!a2.empty()){
                    a2_term=term_manager_->mk_str_concat(a2);
                }
                
                Term ite_term=term_manager_->mk_ite(
                    term_manager_->mk_eq(a2_term,pattern_str),
                    term_manager_->mk_str_concat({a1_term, target_str}), source_str);
                return RewriteResponse::again_full(ite_term);
            }else if(i){ 
                // prefixof s with length i+ t'+ suffixof s with length |s|-i-pattern_size
                auto prefix = string_utils_->extract_subvector(i, source_divided.data());
                auto suffix = string_utils_->extract_subvector(source_size - i - pattern_size, source_divided.data() + i + pattern_size);
                Term prefix_term=term_manager_->mk_str_concat(prefix);
                Term suffix_term=term_manager_->mk_str_concat(suffix);
                Term result = term_manager_->mk_str_concat({prefix_term, target_str, suffix_term});
                return RewriteResponse::again_full(result);
            }else{
                //  t'+ suffixof s with length |s|-pattern_size
                auto suffix = string_utils_->extract_subvector(source_size - pattern_size, source_divided.data() + pattern_size);
                Term suffix_term=term_manager_->mk_str_concat(suffix);
                Term result = term_manager_->mk_str_concat({target_str, suffix_term});
                return RewriteResponse::again_full(result);
            }
        }
        // if(i==source_size-1&&tmp== -1){
        //     // pattern not in source -> source_str
        //     return RewriteResponse::done(source_str);
        // }
    }

    if(string_utils_->estimate_length_order(source_str,pattern_str)==-1){
        return RewriteResponse::done(source_str);
    }
    if(string_utils_->estimate_length_order(source_str,pattern_str)==0&&source_str==target_str){
        return RewriteResponse::done(source_str);
    }


    if(term_kind(pattern_str)==Kind::STR_REP){
        std::vector<Term> rep_children=term_children(pattern_str);
        Term source_str_rep=rep_children[0], pattern_str_rep=rep_children[1], target_str_rep=rep_children[2];
        if(source_str_rep==target_str_rep&&pattern_str_rep==source_str){
            // str.replace(x, str.replace(y, x, y), w) ---> str.replace(x, y, w)
            Term rep_term = term_manager_->mk_str_replace(source_str, source_str_rep, target_str);
            // Term replace_term=term_manager_->make_application("str.replace",{source_str.id(),pattern_str_rep.id(),target_str.id()},false,Kind::STR_REP);
            return RewriteResponse::again_full(rep_term);
        }
        //(str.replace x (str.replace x y x) x) -> x
        if(source_str_rep==source_str&&target_str_rep==source_str&&target_str==source_str){
            return RewriteResponse::done(source_str);
        }
              
    }
    if(term_kind(source_str)==Kind::STR_REP){
        std::vector<Term> rep_children=term_children(source_str);
        Term source_str_rep=rep_children[0], pattern_str_rep=rep_children[1], target_str_rep=rep_children[2];
        // (str.replace (str.replace "A" x "") "A" x)
        Term empty_str = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
        if(term_is_string_literal(source_str_rep)&&term_string_value(source_str_rep).size()==1){
            if(source_str_rep==pattern_str&&pattern_str_rep==target_str){
                if(target_str_rep==empty_str){
                    Term target_str_eq_ssr = term_manager_->mk_eq(target_str, source_str_rep);
                    Term ite_term = term_manager_->mk_ite(target_str_eq_ssr, empty_str, target_str);
                    return RewriteResponse::again_full(ite_term);
                }
            }
        } 
    }
    

    if(term_kind(target_str)==Kind::STR_REP){
        std::vector<Term> rep_children=term_children(target_str);
        Term source_str_rep=rep_children[0], pattern_str_rep=rep_children[1], target_str_rep=rep_children[2];   
        if(source_str_rep==pattern_str&&pattern_str_rep==source_str&&source_str_rep==target_str_rep){
            //str.replace( x, y, str.replace( y, x, y ) ) ---> x
            return RewriteResponse::done(source_str);
        }

        // (str.replace x "A" (str.replace "A" x ""))
        
        Term empty_str = term_manager_->make_literal("", core::types::kStringSortId, false, utils::mstring{});
        if(term_is_string_literal(source_str_rep)&&term_string_value(source_str_rep).size()==1){
            if(source_str_rep==pattern_str&&pattern_str_rep==source_str){
                if(target_str_rep==empty_str){
                    Term target_str_eq_ssr = term_manager_->mk_eq(source_str, pattern_str);
                    Term ite_term = term_manager_->mk_ite(target_str_eq_ssr, empty_str, source_str);
                    return RewriteResponse::again_full(ite_term);
                }
            }
        }
    }


    
    return RewriteResponse::done(term);
}

RewriteResponse StringTheoryRewriter::rewrite_replace_all(const Term& term) {
    std::vector<Term> children = term_children(term);
    assert(children.size() == 3);
    
    Term source_str = children[0];
    Term pattern_str = children[1];
    Term target_str = children[2];
    
    // str.replace_all(s, "", t) -> s
    if ((is_empty_string(pattern_str)&&is_string_literal(source_str))||target_str==pattern_str) {
        return RewriteResponse::done(source_str);
    }
    // str.replace_all("", s, t) -> ""
    if (is_empty_string(source_str)&&is_string_literal(target_str)&&(!is_empty_string(pattern_str))) {
        return RewriteResponse::done(source_str);
    }
    if (is_empty_string(source_str)&&is_empty_string(target_str)) {
        return RewriteResponse::done(source_str);
    }
    // todo: entail to check s=t


    // str.replace_all("...", "...", "...") with all constants
    if (is_string_literal(source_str) && is_string_literal(pattern_str)) {
        if(is_string_literal(target_str)){
            const utils::mstring& source_val = term_string_value(source_str);
            const utils::mstring& pattern_val = term_string_value(pattern_str);
            const utils::mstring& target_val = term_string_value(target_str);
            utils::mstring result_val = source_val.replaceAll(pattern_val, target_val);
            std::string encoded = "\"" + result_val.encode() + "\"";
            Term result_term = term_manager_->make_literal(encoded, core::types::kStringSortId, false, result_val);
            return RewriteResponse::done(result_term);
        }
    }

    if (is_string_literal(pattern_str) && is_string_literal(target_str) &&
        term_string_value(pattern_str).size() <= 1 && term_string_value(target_str).size() <= 1) {
        const utils::mstring& pattern_val = term_string_value(pattern_str);
        const utils::mstring& target_val = term_string_value(target_str);
        Term nested_source = source_str;
        std::vector<std::pair<Term,Term>> nested_patterns;
        // nested_patterns.push_back({pattern_str,target_str});
        while (term_kind(nested_source) == Kind::STR_REP_ALL) {
            std::vector<Term> nested_children = term_children(nested_source);
            assert(nested_children.size() == 3);

            Term nested_pattern = nested_children[1];
            Term nested_target = nested_children[2];
            if (!is_string_literal(nested_pattern) || !is_string_literal(nested_target) ||
                term_string_value(nested_pattern).size() > 1 || term_string_value(nested_target).size() > 1) {
                break;
            }

            const utils::mstring& nested_pattern_val = term_string_value(nested_pattern);
            const utils::mstring& nested_target_val = term_string_value(nested_target);
            if (nested_pattern_val == pattern_val && nested_target_val == target_val) {
                std::reverse(nested_patterns.begin(),nested_patterns.end());
                Term new_rep = nested_source;
                
                for(auto i:nested_patterns){
                    new_rep = term_manager_->mk_str_replace_all(new_rep,i.first,i.second);
                }
                // std::cout<<term_to_string(term)<<" "<<term_to_string(new_rep)<<std::endl;
                // exit(0);

                return RewriteResponse::again_full(new_rep);
            }

            if (nested_target_val == pattern_val) {
                break;
            }
            nested_source = nested_children[0];
            nested_patterns.push_back({nested_pattern,nested_target});
        }
    }

    if(source_str==pattern_str){
        // str.replace_all(s, s, t) -> ite(=s="", "", t)
        auto empty_term = term_manager_->make_literal("",core::types::kStringSortId,false,utils::mstring{});
        assert(is_empty_string(empty_term));
        Term ite_term=term_manager_->mk_ite(
            term_manager_->mk_eq(source_str,empty_term), empty_term, target_str);
        return RewriteResponse::again_full(ite_term); 
    }
    
    size_t pos = 0;
    auto source_val = string_utils_->divide_str_term(source_str);
    auto pattern_val = string_utils_->divide_str_term(pattern_str);

    bool replaced = false;

    std::vector<Term> concat_children;
    while (pos < source_val.size()) {
        // found_pos = source_val.indexof(pattern_val, pos); 
        // implement the vector version
        if(std::equal(pattern_val.begin(),pattern_val.end(),source_val.begin()+pos)){
            replaced = true;
            size_t found_pos = pos;
            concat_children.push_back(target_str);
            pos = found_pos + pattern_val.size();
            continue;
        }else{
            concat_children.push_back(source_val[pos]);
            pos++;
        }
    }
    if(replaced) {
        Term result_term = term_manager_->mk_str_concat(concat_children);
        // std::cout<<"replace_all rewrite: "<<term_to_string(term)<<" to "<<term_to_string(result_term)<<std::endl;
        return RewriteResponse::again_full(result_term);
    }

    return RewriteResponse::done(term);
}

RewriteResponse StringTheoryRewriter::rewrite_replace_re(const Term& term) {
    std::vector<Term> children = term_children(term);
    assert(children.size() == 3);
    auto s = children[0];
    auto r = children[1];
    auto t = children[2];
    if(term_kind(r)==Kind::RE_NONE){
        return RewriteResponse::done(s);
    }
    if(is_string_literal(s)&&is_string_literal(t)&&term_is_reglan(r)){
        //mochata: AlphabetPtr alphabet = std::make_shared<ExplicitAlphabet>();
        EnumAlphabet* alphabet = new EnumAlphabet();
        // mochata_wrapper* mw_= mochata_wrapper::ptr();
        mata_wrapper* mw_= mata_wrapper::ptr();
        mw_->build_alphabet(s,alphabet);
        mw_->build_alphabet(r,alphabet);
        // auto nfa = NFA(alphabet);
        auto nfa = Nfa{}; nfa.alphabet=alphabet;
        mw_->build_nfa(r,nfa,alphabet,false,false,false);
        //mochata: NFT transducer = replace_re_transducer(determinize(nfa), term_string_value(t).data(), alphabet);
        // Nft transducer = replace_re_transducer(determinize(nfa), term_string_value(t).data(), alphabet);
        // auto res_vec = nft_apply_word(transducer,term_string_value(s).data());

        Nft transducer = replace::replace_reluctant_regex(determinize(nfa), term_string_value(t).data(),alphabet, replace::ReplaceMode::Single);
        auto res_vec = transducer.apply(term_string_value(s).data()).to_nfa_move().get_word().value();
        
        // assert(res_vec.size()==1);
        // utils::mstring sl{res_vec[0]};
        utils::mstring sl{res_vec};

        Term ret = term_manager_->make_literal("\"" + sl.encode() + "\"", core::types::kStringSortId, false, sl);
        // utils::Trace("str_rewrite")<<"replace_re rewrite: "<<term_to_string(term)<<" to "<<term_to_string(ret)<<std::endl;
        return RewriteResponse::done(ret);
    }else if(term_kind(r)==Kind::STR_TO_RE){
        // str.replace_re(s, str.to_re(""), t) -> str.++(t, s)
        // Term concat_term = term_manager_->mk_str_concat({t, s});
        Term replace_term = term_manager_->mk_str_replace(s,term_children(r)[0], t);
        return RewriteResponse::again_full(replace_term);
    }
    return RewriteResponse::done(term);
}

RewriteResponse StringTheoryRewriter::rewrite_replace_re_all(const Term& term) {
    std::vector<Term> children = term_children(term);
    auto s = children[0];
    auto r = children[1];
    auto t = children[2];
    if(term_kind(r)==Kind::RE_NONE){
        return RewriteResponse::done(s);
    }
    if(is_string_literal(s)&&is_string_literal(t)&&term_is_reglan(r)){
        // AlphabetPtr alphabet = std::make_shared<ExplicitAlphabet>();
        // mochata_wrapper* mw_= mochata_wrapper::ptr();
        EnumAlphabet* alphabet = new EnumAlphabet();
        mata_wrapper* mw_= mata_wrapper::ptr();

        mw_->build_alphabet(s,alphabet);
        mw_->build_alphabet(r,alphabet);
        // auto nfa = NFA(alphabet);
        auto nfa = Nfa{}; nfa.alphabet=alphabet;
        mw_->build_nfa(t,nfa,alphabet,false,false,false);
        // NFT transducer = replace_re_all_transducer(determinize(nfa), term_string_value(t).data(), alphabet);
        // auto res_vec = nft_apply_word(transducer,term_string_value(s).data());
        Nft transducer = replace::replace_reluctant_regex(determinize(nfa), term_string_value(t).data(),alphabet, replace::ReplaceMode::All);
        auto res_vec = transducer.apply(term_string_value(s).data()).to_nfa_move().get_word().value();
        
        // assert(res_vec.size()==1);
        // utils::mstring s{res_vec[0]};
        utils::mstring s{res_vec};
        Term ret = term_manager_->make_literal("\"" + s.encode() + "\"", core::types::kStringSortId, false, s);
        return RewriteResponse::done(ret);
    }
    return RewriteResponse::done(term);
}

RewriteResponse StringTheoryRewriter::rewrite_str_in_re(const Term& term) {
    //rewrite regular membership
    std::vector<Term> children = term_children(term);
    assert(children.size() == 2);
    Term str = children[0];
    Term re = children[1];
    if(term_kind(str)==Kind::ITE){
        // str.in_re ite(c,s,t) r -> ite(c,str.in_re(s,r),str.in_re(t,r))
        Term s_in_r = term_manager_->mk_str_in_re(term_children(str)[1], re);
        Term t_in_r = term_manager_->mk_str_in_re(term_children(str)[2], re);
        return RewriteResponse::again_full(term_manager_->mk_ite(term_children(str)[0],s_in_r,t_in_r));
    }
    if(term_kind(re)==Kind::RE_NONE){
        return RewriteResponse::done(term_manager_->kFalse());
    }
    
    if(is_full(re)){  
        return RewriteResponse::done(term_manager_->kTrue());
    }
    Kind kind = term_kind(re);
    if(is_string_literal(str)){
        const utils::mstring& str_val = term_string_value(str);
        if(kind==Kind::RE_STAR){
            if(str_val.empty()){
                return RewriteResponse::done(term_manager_->kTrue());
            }else if(str_val.size()==1){
                if (term_kind(term_children(re)[0]) == Kind::STR_TO_RE) {
                    //we only support to_re with string constant now
                    Term re_str = term_children(term_children(re)[0])[0];
                    auto eq_term =term_manager_->mk_eq(str, re_str);
                    return RewriteResponse::again_full(eq_term);
                }
            }
        }
        // For now, we only support const regular expression membership
        // str.in_re("...", r) with constant string
        
        // AlphabetPtr alphabet = std::make_shared<ExplicitAlphabet>();
        // mochata_wrapper* mw_= mochata_wrapper::ptr();
        EnumAlphabet* alphabet = new EnumAlphabet();

        mata_wrapper* mw_= mata_wrapper::ptr();
        mw_->build_alphabet(str,alphabet);
        mw_->build_alphabet(re,alphabet);
        auto nfa = Nfa{}; nfa.alphabet=alphabet;
        mw_->build_nfa(re,nfa,alphabet,false,false,false);
        bool in_re = nfa.is_in_lang(str_val.data());
        // bool in_re = nfa.accepts(str_val.data());
        return RewriteResponse::done(in_re ? term_manager_->kTrue() : term_manager_->kFalse());
    }else if(term_kind(re) == Kind::STR_TO_RE){
        std::vector<Term> re_children=term_children(re);
        Term re_str=re_children[0];
        return RewriteResponse::again_full(term_manager_->mk_eq(str,re_str));
    }
    
    if(term_kind(str)==Kind::STR_CONCAT&&kind==Kind::RE_STAR){
        // str.++(ele1, ele2, ..., elen) in (e*) -> ele1 in e and ele2 in e ... elen in e
        auto star_children = term_children(re);
        if(star_children.size()==1&&term_kind(star_children[0])==Kind::STR_TO_RE){
            auto to_re_children=term_children(star_children[0]);
            Term re_str=to_re_children[0];
            if(is_string_literal(re_str)&&term_string_value(re_str).size()==1){
                auto children = term_children(str);
                std::vector<Term> ele_terms;
                for(auto ele:children){
                    auto eq_term =term_manager_->mk_str_in_re(ele,re);
                    ele_terms.push_back(eq_term);
                }
                Term and_term = term_manager_->mk_and(ele_terms);
                return RewriteResponse::again_full(and_term);
            }
        }
    }
    
    if(kind==Kind::RE_COMP){
        auto comp_children = term_children(re);
        Term in_re_term=term_manager_->mk_str_in_re(str,comp_children[0]);
        Term not_term=term_manager_->mk_not(in_re_term);
        return RewriteResponse::again_full(not_term);
    }

    // if(kind==Kind::RE_INTER||kind==Kind::RE_UNION){
    //     if(kind==Kind::RE_UNION)return RewriteResponse::done(term);//todo: for now, we just skip union since it may cause explosion
    //     auto re_children = term_children(re);
    //     std::vector<Term> new_children;
    //     for(auto child:re_children){
    //         Term in_re_term=term_manager_->mk_str_in_re(str,child);
    //         new_children.push_back(in_re_term);
    //     }
    //     Term combined_term=(kind==Kind::RE_UNION)?term_manager_->mk_or(new_children):term_manager_->mk_and(new_children);
    //     return RewriteResponse::again_full(combined_term);
    // }

    //todo: derivative based rewritings

    return RewriteResponse::done(term);
}

RewriteResponse StringTheoryRewriter::rewrite_re_all(const Term& term) {
    return RewriteResponse::done(term);
}

RewriteResponse StringTheoryRewriter::rewrite_re_union(const Term& term) {
    // std::cout<<term_to_string(term)<<std::endl;
    std::vector<Term> children = term_children(term);
    // since we are in post-rewrite now, union only has two levels
    std::vector<Term> new_children;
    for(auto child:children){
        if(term_kind(child)==Kind::RE_UNION){
            auto grand_children=term_children(child);
            new_children.insert(new_children.end(),grand_children.begin(),grand_children.end());
        }else{
            new_children.push_back(child);
        }
    }
    children.clear();
    std::unordered_map<TermId, bool> seen;
    bool elim_emp = false;
    for(auto child:new_children){
        if(term_kind(child)==Kind::RE_ALL){
            elim_emp = true;
            break;
        }
    }

    for(auto child:new_children){
        if(term_kind(child)==Kind::RE_NONE)continue;
        if(is_full(child))return RewriteResponse::done(child);
        if(seen.find(child.id())!=seen.end())continue;
        seen[child.id()]=true;
        if(term_kind(child)==Kind::STR_TO_RE&&is_string_literal(term_children(child)[0])&&term_string_value(term_children(child)[0]).empty()){
            if(elim_emp){
                continue;
            }
        }
        children.push_back(child);
    }
    if(children.empty()){
        Term none_re=term_manager_->make_application("re.none",{},false,Kind::RE_NONE);
        return RewriteResponse::done(none_re);
    }
    if(children.size()==1) return RewriteResponse::done(children[0]);
    // todo: do we need noodler's rewriting here?
    return RewriteResponse::done(term_manager_->mk_re_union(children));
}

RewriteResponse StringTheoryRewriter::rewrite_re_inter(const Term& term) {
    std::vector<Term> children = term_children(term);
    auto only_full_and_literal = [&](std::vector<utils::mstring>& res)->bool{
        std::stack<Term> to_visit;
        for(auto child:children){
            to_visit.push(child);
        }
        while(!to_visit.empty()){
            Term child = to_visit.top();
            to_visit.pop();
            if(term_kind(child)==Kind::RE_CONCAT){
                auto concat_children=term_children(child);
                for(auto concat_child:concat_children){
                    to_visit.push(concat_child);
                }
            }else if(is_full(child)||term_kind(child)==Kind::RE_ALLCHAR){
                continue;
            }else if(term_kind(child)==Kind::STR_TO_RE&&is_string_literal(term_children(child)[0])){
                res.push_back(term_string_value(term_children(child)[0]));
                continue;
            }else return false;
        }
        return true;
    };
    std::vector<Term> new_children;
    std::vector<utils::mstring> const_inter;
    for(auto child:children){
        if(term_kind(child)==Kind::RE_INTER){
            auto grand_children=term_children(child);
            new_children.insert(new_children.end(),grand_children.begin(),grand_children.end());
        }else{
            new_children.push_back(child);
        }
    }
    children.clear();
    std::unordered_map<TermId, bool> seen;
    for(auto child:new_children){
        if(term_kind(child)==Kind::RE_NONE)return RewriteResponse::done(child);
        if(is_full(child))continue;
        if(seen.find(child.id())!=seen.end())continue;
        if(term_kind(child)==Kind::STR_TO_RE&&is_string_literal(term_children(child)[0])){
            if(!const_inter.empty()){
                if(term_string_value(term_children(child)[0])!=const_inter[0]){
                    Term none_re=term_manager_->make_application("re.none",{},false,Kind::RE_NONE);
                    return RewriteResponse::done(none_re);
                }
            }
            const_inter.push_back(term_string_value(term_children(child)[0]));
            continue;
        }
        seen[child.id()]=true;
        children.push_back(child);
    }
    //todo:
    // if(children.size()==2){
    //     if(only_full_and_literal()){
            
    //     }
    // }
    if(children.empty()){
        Term none_re=term_manager_->make_application("re.all",{},false,Kind::RE_ALL);
        return RewriteResponse::done(none_re);
    }
    if(children.size()==1) return RewriteResponse::done(children[0]);
    // todo: do we need noodler's rewriting here?
    return RewriteResponse::done(term_manager_->mk_re_inter(children));
}

RewriteResponse StringTheoryRewriter::rewrite_re_diff(const Term& term) {
    Term re_comp = term_manager_->mk_re_comp(term_children(term)[1]);
    Term re_inter = term_manager_->mk_re_inter({term_children(term)[0], re_comp});
    return RewriteResponse::again_full(re_inter);
}

RewriteResponse StringTheoryRewriter::rewrite_re_star(const Term& term) {
    std::vector<Term> children = term_children(term);
    Term re = children[0];
    Kind kind = term_kind(re);
    if(is_full(re)){
        Term all_re=term_manager_->mk_re_all();
        return RewriteResponse::done(all_re);
    }
    if(is_positive_full(re)||term_kind(re)==Kind::RE_ALLCHAR){
        Term all_re=term_manager_->mk_re_all();
        return RewriteResponse::done(all_re);
    }
    if(kind==Kind::RE_STAR){
        return RewriteResponse::done(re);
    }
    if(kind==Kind::RE_PLUS){
        auto plus_children = term_children(re);
        Term star_re = term_manager_->mk_re_star(plus_children[0]);
        return RewriteResponse::done(star_re);
    }
    if(kind==Kind::STR_TO_RE){
        const utils::mstring& str_val = term_string_value(term_children(re)[0]);
        if(str_val.empty()) return RewriteResponse::done(re);
    }
    if(kind==Kind::RE_NONE){
        Term emp_re=term_manager_->mk_str_to_re(term_manager_->make_literal("",core::types::kStringSortId,false, utils::mstring{}));
        return RewriteResponse::done(emp_re);
    }
    if(kind==Kind::RE_UNION){
        auto union_children = term_children(re);
        std::vector<Term> not_epsilon;
        for(auto child:union_children){
            if(term_kind(child)==Kind::RE_ALLCHAR){
                Term allchar_re=term_manager_->mk_re_allchar();
                Term star_re=term_manager_->mk_re_star(allchar_re);
                return RewriteResponse::done(star_re);
            }
            if(!(term_kind(child)==Kind::STR_TO_RE&&is_string_literal(term_children(child)[0])&&term_string_value(term_children(child)[0]).empty())){
                not_epsilon.push_back(child);
            }
        }
        Term res = not_epsilon.size()==1? not_epsilon[0]:term_manager_->mk_re_union(not_epsilon);
        Term star_re=term_manager_->mk_re_star(res);
        return RewriteResponse::done(star_re);
    }
    if(kind==Kind::RE_CONCAT){
        std::vector<Term> concat_children = term_children(re);
        bool all_star = true;
        for(auto child:concat_children){
            if(term_kind(child)!=Kind::RE_STAR){
                all_star = false;
                break;
            }
        }
        if(all_star){
            std::vector<Term> new_children;
            for(auto child:concat_children){
                auto star_children = term_children(child);
                new_children.push_back(star_children[0]);
            }
            Term union_re = new_children.size()==1? new_children[0]:term_manager_->mk_re_union(new_children);
            Term star_re=term_manager_->mk_re_star(union_re);
            return RewriteResponse::done(star_re);
        }
    }
    
    return RewriteResponse::done(term);
}


RewriteResponse StringTheoryRewriter::rewrite_re_concat(const Term& term) {
    Term flat = flatten_concat(term,Kind::RE_CONCAT); //do we really need flatten here? at most two levels
    std::vector<Term> children = term_children(flat),new_children;
    bool is_changed = false;
    // merge && delete
    for(auto child:children){
        auto kind = term_kind(child);
        if(kind==Kind::RE_NONE){
            Term none_re=term_manager_->make_application("re.none",{},false,Kind::RE_NONE);
            return RewriteResponse::done(none_re);
        }
        if(kind==Kind::STR_TO_RE&&is_string_literal(term_children(child)[0])&&term_string_value(term_children(child)[0]).empty()){
            continue;
        }
        if(kind==Kind::STR_TO_RE){
            if(!new_children.empty()){
                if(term_kind(new_children.back())==Kind::STR_TO_RE){
                    // (str.to_re s1) ++ (str.to_re s2) -> (str.to_re (s1 ++ s2))
                    Term s1 = term_children(new_children.back())[0];
                    Term s2 = term_children(child)[0];
                    Term concat_str = term_manager_->mk_str_concat({s1, s2});
                    if(is_string_literal(s1)&&is_string_literal(s2)){
                        const utils::mstring& val1 = term_string_value(s1);
                        const utils::mstring& val2 = term_string_value(s2);
                        utils::mstring concat_val = val1.concat(val2);
                        std::string encoded = "\"" + concat_val.encode() + "\"";
                        concat_str = term_manager_->make_literal(encoded, core::types::kStringSortId, false, concat_val);
                    }
                    Term to_re_term = term_manager_->mk_str_to_re(concat_str);
                    new_children.pop_back();
                    new_children.push_back(to_re_term);
                    continue;
                }
            }
        }
        if(is_full(child)){
           if(!new_children.empty() && is_full(new_children.back())){
               continue;
           }
        }
        new_children.push_back(child);
    }
    if(new_children.empty()){
        Term empty_str = term_manager_->make_literal("",core::types::kStringSortId,false, utils::mstring{});
        Term empty_re = term_manager_->mk_str_to_re(empty_str);
        return RewriteResponse::done(empty_re);
    }
    if(new_children.size()==1){
        return RewriteResponse::done(new_children[0]);
    }
    flat = term_manager_->mk_re_concat(new_children);
    if(new_children!=children){
        is_changed = true;
    }
    if(is_changed){
        return RewriteResponse::again_full(flat);
    }
    return RewriteResponse::done(flat);
}

RewriteResponse StringTheoryRewriter::rewrite_re_plus(const Term& term) {
    std::vector<Term> children = term_children(term);
    //eliminate plus to star
    Term re = children[0];
    Term star_re = term_manager_->mk_re_star(re);
    Term res = term_manager_->mk_re_concat({re, star_re});
    return RewriteResponse::again_full(res);
}

RewriteResponse StringTheoryRewriter::rewrite_re_opt(const Term& term) {
    std::vector<Term> children = term_children(term);
    //re.opt e -> (re.union e (str.to_re ""))
    Term re = children[0];
    Term empty_str = term_manager_->make_literal("",core::types::kStringSortId,false, utils::mstring{});
    Term empty_re = term_manager_->mk_str_to_re(empty_str);
    Term union_re = term_manager_->mk_re_union({re, empty_re});;
    return RewriteResponse::again_full(union_re);
}

RewriteResponse StringTheoryRewriter::rewrite_re_loop(const Term& term) {
    std::vector<Term> children = term_children(term);
    if(children.size()!=3){
        throw std::runtime_error("re.loop arity error");
    }
    Term low = children[0],high = children[1];
    if(!term_is_int_literal(low)||!term_is_int_literal(high)){
        throw std::runtime_error("re.loop bounds are not literals");
    }
    auto l = term_int_value(low),r = term_int_value(high);
    Term re = children[2];
    // utils::Trace("re_loop")<<"rewriting re.loop with low "<<term_to_string(low)<<" high "<<term_to_string(high)<<" "<<term_to_string(re)<<"\n";

    if(r<l){
        Term none_re=term_manager_->make_application("re.none",{},false,Kind::RE_NONE);
        return RewriteResponse::done(none_re);
    }
    if(r==0){
        Term empty_str = term_manager_->make_literal("",core::types::kStringSortId,false, utils::mstring{});
        Term empty_re = term_manager_->mk_str_to_re(empty_str);
        return RewriteResponse::done(empty_re);
    }
    if(term_kind(re)==Kind::RE_STAR)return RewriteResponse::done(re);
    if(is_full(re)){
        Term all_re=term_manager_->mk_re_all();
        return RewriteResponse::done(all_re);
    }
    //build (re.^ l re) first
    // if(l==r){
    //     std::vector<Term> concat_children;
    //     for(size_t i=0;i<l;++i){
    //         concat_children.push_back(re);
    //     }
    //     Term empty_str = term_manager_->make_literal("",core::types::kStringSortId,false, utils::mstring{});
    //     Term base_re=(concat_children.empty()?term_manager_->mk_str_to_re(empty_str):concat_children.size()==1?concat_children[0]:term_manager_->mk_re_concat(concat_children));
    //     return RewriteResponse::again_full(base_re);
    // }
    return RewriteResponse::done(term);
    // else{
    //     std::vector<Term> union_children={base_re};
    //     for(size_t i=l+1;i<=r;++i){
    //         concat_children.push_back(re);
    //         Term curr_re=concat_children.size()==1?concat_children[0]:term_manager_->mk_re_concat(concat_children);
    //         union_children.push_back(curr_re);
    //     }

    //     Term union_re=union_children.size()==1?union_children[0]:term_manager_->mk_re_union(union_children);
    //     return RewriteResponse::again_full(union_re);
    // }
}


RewriteResponse StringTheoryRewriter::rewrite_re_range(const Term& term) {
    std::vector<Term> children = term_children(term);
    Term s1 = children[0], s2 = children[1];
    if(is_string_literal(s1)&&is_string_literal(s2)){
        utils::mstring val1 = term_string_value(s1);
        utils::mstring val2 = term_string_value(s2);
        if(val1.encode()=="\\n"){
            val1.clear();
            val1.push_back(10);
            s1 = term_manager_->make_literal("\n", core::types::kStringSortId, false, val1);
        }
        if(val2.encode()=="\\n"){
            val2.clear();
            val2.push_back(10);
            s2 = term_manager_->make_literal("\n", core::types::kStringSortId, false, val2);
        }
        if(val1.size()!=1||val2.size()!=1){
            throw std::runtime_error("re.range arguments are not char literals");
        }else{
            auto c1 =term_string_value(s1)[0],c2 = term_string_value(s2)[0];
            if(c1>c2){
                Term none_re=term_manager_->make_application("re.none",{},false,Kind::RE_NONE);;
                return RewriteResponse::done(none_re);
            }else if(c1==c2){
                Term to_re=term_manager_->mk_str_to_re(s1);
                return RewriteResponse::done(to_re);
            }else{
                Term res = term_manager_->mk_re_range(s1, s2);
                return RewriteResponse::done(res);
            }
        }
    }else{
        std::cout<<term_to_string(term)<<std::endl;
        throw std::runtime_error("re.range arguments are not string literals");
    }
}

RewriteResponse StringTheoryRewriter::rewrite_re_power(const Term& term) {
    std::vector<Term> children = term_children(term);
    Term power = children[0],re = children[1];
    if(!term_is_int_literal(power)){
        throw std::runtime_error("re.power exponent is not a literal");
    }
    Term loop_term = term_manager_->mk_re_loop(re,term_int_value(power), term_int_value(power));
    return RewriteResponse::again_full(loop_term);
}



bool StringTheoryRewriter::rewrite_ite_eq(const Term& lhs, const Term& rhs,Term& result) {
    
    if (term_is_ite(lhs) && rhs == term_children(lhs)[1]&&rhs == term_children(lhs)[2]) {
        result = term_manager_->kTrue();
        return true;
    }
    //(ite x y z) = y -> x
    if (term_is_ite(lhs) && rhs == term_children(lhs)[1]) {
        std::vector<Term> ite_children = term_children(lhs);
        result = ite_children[0];
        return true;
    }
    //(ite x y z) = z -> not(x)
    if (term_is_ite(lhs) && rhs == term_children(lhs)[2]) {
        std::vector<Term> ite_children = term_children(lhs);
        result = term_manager_->mk_not(ite_children[0]);
        return true;
    }
    if (term_is_ite(lhs)) {
        std::vector<Term> ite_children = term_children(lhs);
        if (rhs != ite_children[1] && rhs != ite_children[2]) {
            result = term_manager_->mk_or({term_manager_->mk_and({ite_children[0], term_manager_->mk_eq(ite_children[1], rhs)}), term_manager_->mk_and({term_manager_->mk_not(ite_children[0]), term_manager_->mk_eq(ite_children[2], rhs)})});
            return true;
        }
    }
    return false;
}

bool StringTheoryRewriter::rewrite_re_is_none(const Term& term, Term& result) {
    Kind kind = term_kind(term);
    if (kind==Kind::RE_STAR ||kind==Kind::STR_TO_RE||is_full(term)||is_positive_full(term)){
        result = term_manager_->kFalse();
        return true;
    }
    Term none_re = term_manager_->make_application("re.none",{},false,Kind::RE_NONE);
    if (kind == Kind::RE_UNION){
        auto children = term_children(term);
        std::vector<Term> eq_term;
        for(auto child:children) eq_term.push_back(term_manager_->mk_eq(child, none_re));
        result = term_manager_->mk_and(eq_term);
        return true;
    }
    if(kind==Kind::RE_CONCAT){
        auto children = term_children(term);
        std::vector<Term> eq_term;
        for(auto child:children) eq_term.push_back(term_manager_->mk_eq(child, none_re));
        result = term_manager_->mk_or(eq_term);;
        return true;
    }
    //check if there is other cases, since may be impossible in application
    return false;
}

bool to_eq_rewrite(const Term& lhs, const Term& rhs, TermManager* term_manager_, Term& result){
    if(term_is_int_literal(lhs)){
        auto x = term_int_value(lhs);
        if(term_kind(rhs)==Kind::STR_TO_INT){
            if(x==-1){
                Term range_zero_nine = term_manager_->mk_re_range(term_manager_->make_literal("0",core::types::kStringSortId,false, utils::mstring::decode("0")), term_manager_->make_literal("9",core::types::kStringSortId,false, utils::mstring::decode("9")));
                Term num_re = term_manager_->mk_re_concat({range_zero_nine,term_manager_->mk_re_star(range_zero_nine)});
                Term re_term = term_manager_->mk_not(term_manager_->mk_str_in_re(term_children(rhs)[0], num_re));
                result = re_term;
                return true;
            }
            Term str_lhs = term_manager_->make_literal(std::to_string(term_int_value(lhs)),core::types::kStringSortId,false, utils::mstring::decode(std::to_string(term_int_value(lhs))));
            // Term eq_term = term_manager_->mk_eq(str_lhs, term_children(rhs)[0]);
            // term_children(rhs)[0] in_re 00000...str_lhs 
            Term zero_re_term = term_manager_->mk_re_concat({term_manager_->mk_re_star(term_manager_->mk_str_to_re(term_manager_->make_literal("0",core::types::kStringSortId,false, utils::mstring::decode("0")))), term_manager_->mk_str_to_re(str_lhs)});
            Term re_term = term_manager_->mk_str_in_re(term_children(rhs)[0], zero_re_term);
            result = re_term;
            return true;
        }
        if(term_kind(rhs)==Kind::STR_TO_CODE){
            if(x==-1){
                Term num_re = term_manager_->mk_re_allchar();
                Term re_term = term_manager_->mk_not(term_manager_->mk_str_in_re(term_children(rhs)[0], num_re));
                result = re_term;
                return true;
            }
            uint32_t code = static_cast<uint32_t>(term_int_value(lhs));
            auto s = utils::mstring({code});
            Term str_lhs = term_manager_->make_literal(s.encode(),core::types::kStringSortId,false, s);
            Term eq_term = term_manager_->mk_eq(str_lhs, term_children(rhs)[0]);
            result = eq_term;
            return true;
        }
    }
    return false;
}

bool rewrite_len_eq_number(const Term& lhs, const Term& rhs, TermManager* term_manager_, Term& result){
    if(term_is_int_literal(lhs)&&term_int_value(lhs)==0){
        if(term_kind(rhs)==Kind::STR_LENGTH){
            Term str_lhs = term_manager_->make_literal("",core::types::kStringSortId,false, utils::mstring{});
            Term eq_term = term_manager_->mk_eq(str_lhs, term_children(rhs)[0]);
            result = eq_term;
            return true;
        }
    }
    return false;
}

bool rewrite_rep_str_var(const Term& lhs, const Term& rhs, TermManager* term_manager_, Term& result){
    if(term_is_string_literal(rhs)&&term_string_value(rhs).size()==1){
        if(term_kind(lhs)==Kind::STR_REP){
            auto children = term_children(lhs);
            if(children[0]==term_manager_->mk_str_concat({rhs,children[1]})&&term_is_variable(children[1])&&term_is_string_literal(children[2])&&term_string_value(children[2]).empty()){
                result = term_manager_->kTrue();
                return true;
            }
        }
    }
    return false;
}

RewriteResponse StringTheoryRewriter::rewrite_eq(const Term& term) {
    std::vector<Term> children = term_children(term);

    if (children.size() != 2) {
        return RewriteResponse::done(term);
    }
    Term lhs = children[0];
    Term rhs = children[1];
    
    // std::cout<<term_to_string(lhs)<<" "<<term_to_string(rhs)<<"\n";
    // exit(0);

    Term to_eq_result;


    if(to_eq_rewrite(lhs,rhs,term_manager_,to_eq_result)||to_eq_rewrite(rhs,lhs,term_manager_,to_eq_result)){
        return RewriteResponse::again_full(to_eq_result);
    }

    
    if(rewrite_rep_str_var(lhs,rhs,term_manager_,to_eq_result)||rewrite_rep_str_var(rhs,lhs,term_manager_,to_eq_result)){
        return RewriteResponse::done(to_eq_result);
    }
    
    if(rewrite_len_eq_number(lhs,rhs,term_manager_,to_eq_result)||rewrite_len_eq_number(rhs,lhs,term_manager_,to_eq_result)){
        return RewriteResponse::again_full(to_eq_result);
    }
    
    // if(lhs.id()>rhs.id()){
    //     std::swap(lhs, rhs);
    // }
    if(lhs==rhs){
        return RewriteResponse::done(term_manager_->kTrue());
    }
    if(abs(string_utils_->estimate_length_order(lhs,rhs))==1){

        return RewriteResponse::done(term_manager_->kFalse());
    }

    // if(term_is_string_literal(rhs)&&term_string_value(rhs).empty()){
    //     if(term_kind(lhs)==Kind::STR_SUBSTR){
    //         Term start = term_children(lhs)[1];
    //         if(term_is_int_literal(start)){
                
    //         }
    //     }
    // }

    if (is_string_literal(lhs) && is_string_literal(rhs)) {
        const utils::mstring& lhs_val = term_string_value(lhs);
        const utils::mstring& rhs_val = term_string_value(rhs);
        bool result = (lhs_val == rhs_val);
        Term result_term = result? term_manager_->kTrue() : term_manager_->kFalse();
        return RewriteResponse::done(result_term);
    }
    Term ite_eq_result;
    if (rewrite_ite_eq(lhs, rhs, ite_eq_result)) {
        return RewriteResponse::again_full(ite_eq_result);
    }
    if(rewrite_ite_eq(rhs, lhs, ite_eq_result)){
        return RewriteResponse::again_full(ite_eq_result);
    }
    if(term_is_reglan(lhs)){
        Term res;
        if(term_kind(lhs)==Kind::RE_NONE){
            if(rewrite_re_is_none(rhs,res)){
                if(res==term_manager_->kFalse()||res==term_manager_->kTrue()){
                    return RewriteResponse::done(res);
                }
                return RewriteResponse::again_full(res);
            }
        }
        if(term_kind(rhs)==Kind::RE_NONE){
            if(rewrite_re_is_none(lhs,res)){
                if(res==term_manager_->kFalse()||res==term_manager_->kTrue()){
                    return RewriteResponse::done(res);
                }
                return RewriteResponse::again_full(res);
            }
        }
        
        return RewriteResponse::done(term_manager_->mk_eq(lhs, rhs));
    }

    if (term_kind(lhs) == Kind::STR_AT && is_string_literal(rhs)) {
        const utils::mstring& str_val = term_string_value(rhs);
        if (str_val.size() > 1) {
            return RewriteResponse::done(term_manager_->kFalse());
        }  
    }

    if(term_is_variable(lhs)&&term_kind(rhs)==Kind::STR_SUBSTR&&term_children(rhs)[0]==lhs){
        if(term_children(rhs)[1]==term_children(rhs)[2]||(term_is_int_literal(term_children(rhs)[1])&&term_int_value(term_children(rhs)[1])>0)){
            // (= x (str.substr x i i)) -> (= x "")
            Term eq_term=term_manager_->mk_eq(lhs,term_manager_->make_literal("",core::types::kStringSortId,false,utils::mstring{}));
            return RewriteResponse::done(eq_term);
        }
    }

    if(is_empty_string(lhs)){
        std::swap(lhs, rhs);
    }
    if (is_empty_string(rhs)) {
        // (= (str.replace x y x) "" ) -> (= x "")
        Kind kl = term_kind(lhs);
        if(kl==Kind::STR_REP){
            std::vector<Term> rep_children=term_children(lhs);
            Term source_str=rep_children[0], pattern_str=rep_children[1], target_str=rep_children[2];
            if(source_str==target_str){
                Term eq_term=term_manager_->mk_eq(source_str,term_manager_->make_literal("",core::types::kStringSortId,false,utils::mstring{}));
                return RewriteResponse::again_full(eq_term);
            }
            // need string::entail here
            // todo: (= "" (str.replace x y "A")) ---> (and (= x "") (not (= y "")))

            // todo: (= "" (str.replace x "A" "")) ---> (str.prefix x "A")
        }else if(kl==Kind::STR_SUBSTR){
            std::vector<Term> substr_children=term_children(lhs);
            Term source_str=substr_children[0], start_index=substr_children[1], length=substr_children[2];
            if(term_is_int_literal(length)&&term_int_value(length)>=0&&term_is_int_literal(start_index)&&term_int_value(start_index)==0){
                Term eq_term=term_manager_->mk_eq(source_str,term_manager_->make_literal("",core::types::kStringSortId,false,utils::mstring{}));
                return RewriteResponse::again_full(eq_term);
            }
        }
    }
    
    // remove common prefix and suffix
    auto l_terms = string_utils_->divide_str_term(lhs);
    auto r_terms = string_utils_->divide_str_term(rhs);
    size_t l_size = l_terms.size();
    size_t r_size = r_terms.size();
    size_t min_size = std::min(l_size, r_size);
    size_t prefix_len = 0;
    while (prefix_len < min_size && l_terms[prefix_len] == r_terms[prefix_len]) {
        prefix_len++;
    }   
    size_t suffix_len = 0;
    while (suffix_len < (min_size - prefix_len) && l_terms[l_size - 1 - suffix_len] == r_terms[r_size - 1 - suffix_len]) {
        suffix_len++;
    }
    if (prefix_len > 0 || suffix_len > 0) {
        std::vector<Term> new_l_terms, new_r_terms;
        for (size_t i = prefix_len; i < l_size - suffix_len; ++i) {
            new_l_terms.push_back(l_terms[i]);
        }
        for (size_t i = prefix_len; i < r_size - suffix_len; ++i) {
            new_r_terms.push_back(r_terms[i]);
        }
        Term new_lhs = new_l_terms.empty() ? term_manager_->make_literal("",core::types::kStringSortId,false, utils::mstring{}) : term_manager_->mk_str_concat(new_l_terms);
        Term new_rhs = new_r_terms.empty() ? term_manager_->make_literal("",core::types::kStringSortId,false, utils::mstring{}) : term_manager_->mk_str_concat(new_r_terms);
        Term new_eq = term_manager_->mk_eq(new_lhs, new_rhs);
        return RewriteResponse::again_full(new_eq);
    }

    return RewriteResponse::done(term_manager_->mk_eq(lhs, rhs));
}

bool StringTheoryRewriter::is_string_literal(Term term){
    return term_is_string_literal(term);
}

bool StringTheoryRewriter::is_empty_string(Term term) {
    if (!is_string_literal(term)) {
        return false;
    }
    const utils::mstring& str_val = term_string_value(term);
    return str_val.empty();
}



} // namespace mocha::theories::strings
