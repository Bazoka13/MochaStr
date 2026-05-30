#include "length_checker.h"

#include "mocha/theories/strings/string_constraint.h"
// #include "mocha/theories/strings/mochata_wrapper.h"
#include "mocha/theories/strings/mata_wrapper.h"
#include "theories/strings/inclusion_graph.h"
#include "mocha/theories/strings/string_utils.h"
#include "utils/trace/trace.h"
#include "theories/strings/base/parikh_image.h"

#include "theories/strings/base/preprocessor.h"

#include <vector>
#include <queue>
#include <utility>
#include <algorithm>
#include <functional>
#include <ranges>
#include <numeric> 

using namespace mata;
using namespace mata::nfa;
using namespace mata::nft;
using namespace mata::applications::strings;
using namespace mata::nfa::algorithms;
using namespace mata::nft::algorithms;

using TermManager = mocha::core::term::TermManager;

namespace mocha::theories::strings {

    Term generate_lit_alias(const Term& lit, std::map<Term, utils::mstring>& lit_conversion){
        TermManager* tm = static_cast<TermManager*>(const_cast<void*>(lit.context()));
        auto tli = tm->mk_var(core::types::kStringSortId,"lit");
        utils::mstring new_lit_name = term_string_value(lit);
        lit_conversion.emplace(std::make_pair(tli, new_lit_name));
        return tli;
    }

    std::string term_name(const Term& t) {
        if(term_is_string_literal(t)){
            return term_string_value(t).encode();
        }
        return std::string(term_symbol(t));
    }
    Term begin_of(Term of, Term from, TermManager* tm) {
        return tm->mk_var(core::types::kStringSortId,"B"+term_name(of)+"_IN_"+term_name(from),false);
    }

    bool VarConstraint::check_side(const Concat& side) {
        return side.size() == 1 && side[0] == _name;
    }

    void VarConstraint::emplace(const Concat& c, std::map<Term, utils::mstring>& lit_conversion) {
        Concat n {};
        for (const Term& t : c) {
            if (term_is_literal(t)) {
                Term lit = generate_lit_alias(t, lit_conversion);
                n.emplace_back(lit);
                // n.emplace_back(t);
            } else {
                this->vars.insert(t);
                n.emplace_back(t);
            }
        }
        _constr_eqs.emplace_back(n);
    }

    void VarConstraint::add(const Meta& pred, std::map<Term, utils::mstring>& lit_conversion) {
        if (check_side(pred.get_left_side())) {
            emplace(pred.get_right_side(), lit_conversion);
            return;
        }
        if (check_side(pred.get_right_side())) {
            emplace(pred.get_left_side(), lit_conversion);
            return;
        }

        // Fresh variable 
        emplace(pred.get_right_side(), lit_conversion);
        emplace(pred.get_left_side(), lit_conversion);
    }

    const std::vector<Term>& VarConstraint::get_lits() const {
        return _lits;
    }

    LenNode VarConstraint::generate_side_eq(const std::vector<LenNode>& side_len) const {
        LenNode left = LenNode(this->_name);
        // if there is no variable: length is 0, for one variable the length of the right side is its length, for more the length is their sum
        LenNode right = (side_len.size() == 0) ? LenNode(0)
            : ((side_len.size() == 1) ? LenNode(side_len[0]) : LenNode(LenNodeType::PLUS, side_len));
        return LenNode(LenNodeType::EQ, {left, right});
    }

    /**
     * @brief Compare first n characters of l1 with last n characters of l2 (e.g. l1=banana, l2=ababa, n=2 -> [ba]nana, aba[ba] -> true)
     * 
     * @return bool match of substrings
     */
    bool VarConstraint::zstr_comp(const utils::mstring& l1_val, const utils::mstring& l2_val, unsigned n) {
        int s1 = 0;
        int s2 = l2_val.size() - n;

        if (s2 < 0) {
            s1 -= s2;
            n += s2;
            s2 = 0;
        }
        if (s1 + n > l1_val.size()) {
            n = l1_val.size() - s1;
        }
        for (unsigned i = 0; i < n; i++) {
            if (l1_val[s1+i] != l2_val[s2+i]) {
                return false;
            }
        }

        return true;
    }

    LenNode VarConstraint::align_literals(const Term& l1, const Term& l2, const std::map<Term, utils::mstring>& lit_conversion) const {

        utils::mstring l1_val = lit_conversion.at(l1);
        utils::mstring l2_val = lit_conversion.at(l2);
        TermManager* tm = static_cast<TermManager*>(const_cast<void*>(this->_name.context()));
        // both literals are just single letters
        if (l1_val.size() == 1) {
            if (l2_val.size() == 1) {
                if (l1_val[0] == l2_val[0]) {
                    return LenNode(LenNodeType::TRUE, {});
                } else {
                    return LenNode(LenNodeType::NOT, {LenNode(LenNodeType::EQ, {begin_of(l1, this->_name,tm), begin_of(l2, this->_name,tm)})});
                }
            }
        }
        // positions (counted from l1_val) that can be overlayed with l2_val
        std::vector<unsigned> overlays{};
        for (unsigned n = 1; n <= l2_val.size() + l1_val.size() - 1; ++n) {
            if (zstr_comp(l1_val, l2_val, n)) {
                overlays.emplace_back(n);
            }
        }

        // l1 is completely before l2
        // b(l1) + |l1| <= b(l2)
        LenNode before (LenNodeType::LEQ, {LenNode(LenNodeType::MINUS, {begin_of(l1, this->_name, tm),begin_of(l2, this->_name, tm) }), -int(l1_val.size())});

        // l2 is completely before l1
        // b(l2) + |l2| <= b(l1)
        LenNode after (LenNodeType::LEQ, {LenNode(LenNodeType::MINUS, {begin_of(l2, this->_name, tm),  begin_of(l1, this->_name, tm)}),-int(l2_val.size())});

        std::vector<LenNode> align{before, after};
        for (unsigned i : overlays) {
            // b(l1) = b(l2) + |l2| - i
            align.emplace_back(LenNode(LenNodeType::EQ, {
                LenNode(LenNodeType::PLUS, {begin_of(l1, this->_name, tm), int(i)}),
                LenNode(LenNodeType::PLUS, {begin_of(l2, this->_name, tm), int(l2_val.size())})
            }));
        }

        // the literals are aligned in a way that they are completely next to each other, or they 
        // are aligned on positions given by overlays
        return LenNode(LenNodeType::OR, align);
    }

    LenNode VarConstraint::get_lengths(const ConstraintPool& pool) const {
        std::vector<LenNode> form{};

        // lits alignment
        for (const auto& a : _alignments) {
            form.emplace_back(align_literals(a.first, a.second,pool.get_lit_conversion()));
        }

        // kontys constraints e.g. x = uvw -> |x| = |u|+|v|+|w|
        for (const Concat& side : _constr_eqs) {
            // bool unconstrained = true;    // there are unconstrained variables
            std::vector<LenNode> side_len {};
            for (const Term& t : side) {
                if (pool.is_literal(t)) {
                    // side_len.emplace_back(conv.at(term_name(t)));
                    side_len.emplace_back(pool.get_lit_conversion().at(t).size());
                    // side_len.emplace_back(t);
                } else {
                    side_len.emplace_back(t);
                }
            }
            form.emplace_back(generate_side_eq(side_len));
        }

        // begin constraints
        for (const Concat& side : _constr_eqs) {
            std::variant<Term,int> last;
            last = 0;
            for (const Term& t : side) {
                // assume that the current left variable is y (_name). Then
                // b_y(t) = b_y(last) + |last| if last is not undef otherwise b(t) = 0
                form.emplace_back(generate_begin(t, last, pool));
                
                // if the system is of the form y (_name) = ... x ... && x = l1 x2 l2
                // we generate b_y(l1) = b_x(l1) + b_y(x)
                if (term_is_variable(t) && pool.contains(t)) {
                    for (const auto& lit : pool.at(t).get_lits()) {
                        form.emplace_back(generate_begin_cross(lit, t, pool));
                    }
                }
                last = t;
            }
        }


        return LenNode(LenNodeType::AND, form);
    }

    LenNode VarConstraint::get_multi_var_lia(const ConstraintPool& pool, const Term& multi_var, const Term& source_var) const {
        auto conv = pool.get_lit_conversion();
        auto other_lits = this->get_lits();
        TermManager* tm = static_cast<TermManager*>(const_cast<void*>(this->_name.context()));

        // formula saying that inside of the interval [begin, end] there is no literal in x
        auto free_formula = [&](const Term& var, const LenNode& begin, const LenNode& end) -> LenNode {
            LenNode formula(LenNodeType::AND);
            for(const auto& lit : other_lits) {
                LenNode or_fle(LenNodeType::OR);
                // b_x(lit) + |lit| <= begin
                or_fle.succ.push_back( LenNode(LenNodeType::LEQ, { 
                    LenNode(LenNodeType::PLUS, { begin_of(lit, this->_name,tm), pool.get_lit_conversion().at(lit).size() }), begin}) );
                // end <= b_x(lit)
                or_fle.succ.push_back(LenNode(LenNodeType::LEQ, { end, begin_of(lit, this->_name,tm) }) );
                formula.succ.push_back(or_fle);
            }
            return formula;
        };

        // case when literal lit completely fits into var
        auto in_formula_case1 = [&](const Term& var, const Term& lit) -> LenNode {
            LenNode pre1(LenNodeType::AND);
            // b_y(var) <= b_y(lit)
            // b_y(var) - b_y(lit) <= 0
            pre1.succ.push_back( LenNode(LenNodeType::LEQ, {
                    begin_of(var, source_var,tm),
                    begin_of(lit, source_var,tm) 
                }));
            // b_y(lit) + |lit| <= b_y(var) + |var|
            // b_y(lit) + |lit| - (b_y(var) + |var|) <= 0
            pre1.succ.push_back( LenNode(LenNodeType::LEQ, { 
                LenNode(LenNodeType::PLUS, { 
                    begin_of(lit, source_var,tm), 
                    LenNode(LenNodeType::MINUS, {
                        pool.get_lit_conversion().at(lit).size(),
                        LenNode(LenNodeType::PLUS, {
                            begin_of(var, source_var,tm),
                            var,
                        }),
                    }),
                }), 
                0
            }) );

            // begin = b_x(var) + ( b_y(lit) - b_y(var) )
            LenNode begin = LenNode(LenNodeType::PLUS, { 
                begin_of(var, this->_name,tm), 
                LenNode(LenNodeType::MINUS, {
                    begin_of(lit, source_var,tm),
                    begin_of(var, source_var,tm),
                } )
            });
            // end = begin + |lit|
            LenNode end = LenNode(LenNodeType::PLUS, { 
                begin,
                pool.get_lit_conversion().at(lit).size(),
            });
            LenNode case1(LenNodeType::OR, {
                LenNode(LenNodeType::NOT, { pre1 }),
                free_formula(var, begin, end),
            });
            return case1;
        };

        // case when literal lit starts left of var and covers a part of var
        auto in_formula_case2 = [&](const Term& var, const Term& lit) -> LenNode {
            LenNode pre1(LenNodeType::AND);
            // b_y(lit) <= b_y(var)
            // b_y(lit) - b_y(var) <= 0
            pre1.succ.push_back( LenNode(LenNodeType::LEQ, { 
                LenNode(LenNodeType::MINUS, {
                    begin_of(lit, source_var,tm), 
                    begin_of(var, source_var,tm) 
                }),
                0
            }) );
            // b_y(var) < b_y(lit) + |lit|
            // b_y(var) - b_y(lit) < |lit|
            pre1.succ.push_back( LenNode(LenNodeType::LT, {
                LenNode(LenNodeType::MINUS, { 
                    begin_of(var, source_var,tm), 
                    begin_of(lit, source_var,tm) 
                }),
                pool.get_lit_conversion().at(lit).size()
            }) );
            // begin = b_x(var)
            LenNode begin = begin_of(var, this->_name,tm);
            // end = begin + b_y(lit) + ( |lit| - b_y(var) )
            LenNode end = LenNode(LenNodeType::PLUS, { 
                begin,
                begin_of(lit, source_var,tm) ,
                LenNode(LenNodeType::MINUS, {
                    pool.get_lit_conversion().at(lit).size(),
                    begin_of(var, source_var,tm),
                } )
            });
            LenNode case1(LenNodeType::OR, {
                LenNode(LenNodeType::NOT, { pre1 }),
                free_formula(var, begin, end),
            });
            return case1;
        };

        // case when literal lit starts inside var and exceeds the boundary of var
        auto in_formula_case3 = [&](const Term& var, const Term& lit) -> LenNode {
            LenNode pre1(LenNodeType::AND);
            // b_y(var) <= b_y(lit)
            // b_y(var) - b_y(lit) <= 0
            pre1.succ.push_back( LenNode(LenNodeType::LEQ, { 
                LenNode(LenNodeType::MINUS, {
                    begin_of(var, source_var,tm), 
                    begin_of(lit, source_var,tm) 
                }),
                0
            }) );
            // b_y(var) + |var| <= b_y(lit) + |lit|
            // b_y(var) + |var| - b_y(lit) <= |lit|
            pre1.succ.push_back( LenNode(LenNodeType::LEQ, { 
                LenNode(LenNodeType::PLUS, { 
                    begin_of(var, source_var,tm), 
                    LenNode(LenNodeType::MINUS, {
                        var, 
                        begin_of(lit, source_var,tm)
                    })
                }),
                pool.get_lit_conversion().at(lit).size()
            }) );
            // begin = b_x(var) + ( b_y(lit) - b_y(var) )
            LenNode begin = LenNode(LenNodeType::PLUS, { 
                begin_of(var, this->_name,tm), 
                LenNode(LenNodeType::MINUS, {
                    begin_of(lit, source_var,tm),
                    begin_of(var, source_var,tm),
                } )
            });
            // end = b_x(var) + |var|
            LenNode end = LenNode(LenNodeType::PLUS, { 
                begin_of(var, this->_name,tm),
                var,
            });
            LenNode case1(LenNodeType::OR, {
                LenNode(LenNodeType::NOT, { pre1 }),
                free_formula(var, begin, end),
            });
            return case1;
        };

        // case when literal lit completely covers var
        auto in_formula_case4 = [&](const Term& var, const Term& lit) -> LenNode {
            LenNode pre1(LenNodeType::AND);
            //  b_y(lit) <= b_y(var)
            //  b_y(lit) - b_y(var) <= 0
            pre1.succ.push_back( LenNode(LenNodeType::LEQ, { 
                LenNode(LenNodeType::MINUS, {
                    begin_of(lit, source_var,tm),
                    begin_of(var, source_var,tm), 
                }),
                0
            }) );
            // b_y(var) + |var| <= b_y(lit) + |lit|
            // b_y(var) + |var| - b_y(lit) <=  |lit|
            pre1.succ.push_back( LenNode(LenNodeType::LEQ, { 
                LenNode(LenNodeType::PLUS, { 
                    begin_of(var, source_var,tm), 
                    LenNode(LenNodeType::MINUS, { 
                        var, 
                        begin_of(lit, source_var,tm)
                    }) 
                }),
                pool.get_lit_conversion().at(lit).size()
            }) );
            // begin = b_x(var)
            LenNode begin = begin_of(var, this->_name,tm);
            // end = b_x(var) + |var|
            LenNode end = LenNode(LenNodeType::PLUS, { 
                begin_of(var, this->_name,tm),
                var,
            });
            LenNode case1(LenNodeType::OR, {
                LenNode(LenNodeType::NOT, { pre1 }),
                free_formula(var, begin, end),
            });
            return case1;
        };

        LenNode formula(LenNodeType::AND);
        for(const auto& lit : pool.at(source_var).get_lits()) {
            formula.succ.push_back(in_formula_case1(multi_var, lit));
            formula.succ.push_back(in_formula_case2(multi_var, lit));
            formula.succ.push_back(in_formula_case3(multi_var, lit));
            formula.succ.push_back(in_formula_case4(multi_var, lit));
        }
        return formula;
    }



    LenNode VarConstraint::generate_begin(const Term& var_name, std::variant<Term, int> last, const ConstraintPool& pool) const {
        TermManager* tm = static_cast<TermManager*>(const_cast<void*>(this->_name.context()));
        LenNode len_last = LenNode(0);
        if(std::holds_alternative<Term>(last)){
            if(pool.is_literal(std::get<Term>(last))){
                len_last = LenNode(pool.get_lit_conversion().at(std::get<Term>(last)).size());
            }else{
                len_last = LenNode(std::get<Term>(last));
            }
        }
        LenNode end_of_last = (last.index() == 1)
            ? LenNode(0)
            : LenNode(LenNodeType::PLUS, {begin_of(std::get<Term>(last), this->_name,tm), len_last });

        LenNode out = LenNode(LenNodeType::EQ, {end_of_last, begin_of(var_name, this->_name,tm)});
        return out;
    }

    LenNode VarConstraint::generate_begin_cross(const Term& lit, const Term& from, const ConstraintPool& pool) const {
        TermManager* tm = static_cast<TermManager*>(const_cast<void*>(this->_name.context()));
        // b_x(lit) = b_from(lit) + b_x(from)
        LenNode out (LenNodeType::EQ, {begin_of(lit, this->_name,tm), LenNode(LenNodeType::PLUS, {begin_of(lit, from,tm), begin_of(from, this->_name,tm)})});
        return out;
    }

    bool VarConstraint::parse(ConstraintPool& pool) {
        if (is_parsed == 10) {
            return true;	// Already parsed
        }
        if (is_parsed == 30) {
            return false;	// Cycle
        }
        is_parsed = 30;	// Currently in parsing

        // parse derived
        for (const Concat& side : _constr_eqs) {
            std::vector<Term> lits_in_side {};
            for (const Term& t : side) {
                if (pool.is_literal(t)) {
                    lits_in_side.emplace_back(t);
                } else if (term_is_variable(t)) {
                    // parse constrained variables
                    // the variable X occurrs on the left side of some equation
                    if (pool.count(t) > 0) {
                        // current block depends on a nested block represented by t
                        this->depend_on_block_var.insert(t);
                        if (pool[t].parse(pool) == false) {
                            return false;	// There is a cycle
                        }
                        // propagate all literals from equations corresponding to the variable X
                        for (const Term& lit : pool[t].get_lits()) {
                            lits_in_side.emplace_back(lit);
                        }
                    }
                }
            }
            // _lits contains so-far parsed literals. 
            for (const auto& l1 : _lits) {
                for (const auto& l2 : lits_in_side) {
                    _alignments.emplace_back(l1, l2);
                }
            }
            for (const auto& l : lits_in_side) {
                _lits.emplace_back(l);
            }
        }
        is_parsed = 10;
        return true;
    }


    void ConstraintPool::add_to_pool(const Meta& meta){
        bool in_pool = false;

        for (const Concat& side : meta.get_all_args()) {
            if (side.size() == 1 && term_is_variable(side[0])) {
                Term var = side[0];
                if (this->count(var) == 0) {
                    (*this)[var] = VarConstraint(var);
                }
                (*this)[var].add(meta, this->lit_conversion);
                in_pool = true;
            }
        }

        if (!in_pool) {
            TermManager* tm = static_cast<TermManager*>(const_cast<void*>(meta.get_left_side()[0].context()));
            Term fresh = tm->mk_var(core::types::kStringSortId,"FRESH_VAR_"+std::to_string(this->size()));
            (*this)[fresh] = VarConstraint(fresh);
            (*this)[fresh].add(meta, this->lit_conversion);
        }
    }


    int length_checker::preprocess(bool underapprox) {

        FormulaPreprocessor preprocessor{metas, term_to_nfa_, init_len_vars_, {}, term_manager_.get(),alphabet_};
        

        preprocessor.propagate_eps();
        preprocessor.propagate_variables();
        preprocessor.remove_trivial();
        preprocessor.propagate_eps();
        preprocessor.propagate_variables();
        preprocessor.remove_trivial();

        if(preprocessor.contains_unsat_eqs_or_diseqs()){
            return 20;
        }

        preprocessor.remove_trivial();
        preprocessor.reduce_disequalities();

        auto current_ass = preprocessor.get_aut_assignment();

        Nfa sigma_star = nfa_sigma_star(alphabet_);
        for(const auto& [var, nfa] : current_ass) {
            if(are_equivalent(*nfa, sigma_star)) {continue;}
            Nfa cmp = minimize(complement(*nfa, *alphabet_));
            if(cmp.trim().is_acyclic()){
                this->precision = LenNodePrecision::UNDERAPPROX;
                preprocessor.underapprox_var_language(var, alphabet_);
                // Nfa aut_compl = cmp.trim();
                // aut_compl.alphabet = alphabet_;
                // LenNode lengths = mocha::theories::strings::get_lengths(aut_compl, var);
                // this->add_to_len_formula(LenNode(LenNodeType::NOT, {lengths}));
                // this->term_to_nfa_[var] = std::make_shared<Nfa>(sigma_star);
                // this->init_len_vars_.insert(var);
            }
        }

        preprocessor.propagate_eps();
        preprocessor.propagate_variables();
        preprocessor.remove_trivial();

        this->metas = preprocessor.get_formula();
        this->term_to_nfa_ = preprocessor.get_aut_assignment();
        this->init_len_vars_ = preprocessor.get_len_vars();
        this->length_formula = preprocessor.get_len_formula();
        
        for(const auto& [term, nfa] : this->term_to_nfa_) {
            if(term_is_variable(term)) {
                this->init_len_vars_.insert(term);
            }
        }
        if(metas.get_metas().size() > 0) {
            for(auto& [term, nfa] : this->term_to_nfa_) {
                auto tmp = reduce(*nfa);
                tmp.alphabet = alphabet_;
                nfa = std::make_shared<Nfa>(tmp);
            }
        }
        for(const auto& meta:metas.get_metas()) {
            if(meta.is_eq()) {
                Nfa left = create_empty_string_nfa(),right = create_empty_string_nfa();
                for(const auto& t:meta.get_left_side()){
                    Nfa t_n = *term_to_nfa_[t];
                    left = concatenate(left, t_n);
                }
                for(const auto& t:meta.get_right_side()){
                    Nfa t_n = *term_to_nfa_[t];
                    right = concatenate(right, t_n);
                }
                auto tmp = intersection(left, right).trim();
                if(tmp.is_lang_empty())return 20;
            }
        }
        return 30;
    }
    void length_checker::init_computation() {  }

    std::pair<LenNode, LenNodePrecision> length_checker::get_lengths() {
        LenNode len_formula = LenNode(LenNodeType::AND, {
            this->length_formula, 
            LenNode(LenNodeType::AND, this->implicit_len_formula), 
            LenNode(LenNodeType::AND, this->computed_len_formula)
        });

        for (const auto& t : term_to_nfa_) {
            Term term = t.first;
            len_formula.succ.emplace_back(mocha::theories::strings::get_lengths(*t.second,term));
        }

        return {len_formula, this->precision};
    }

    int length_checker::check(core::theories::theory_conflict& out_conflict) {
        std::set<Term> multi_vars = {};

        std::set<Term> concat_vars = {};
        
        for (const Meta& meta : metas.get_metas()) {
            if(meta.is_diseq()) continue;
            if (!meta.is_eq() || meta.mult_occurr_var_side()) {
                return 30;
            }
            for (const auto& side : meta.get_all_args()) {
                if (side.size() <= 1) continue;
                for (const Term& t : side) {
                    if (term_is_literal(t)) continue;
                    if (!concat_vars.contains(t)) {
                        concat_vars.insert(t);
                    } else {
                        multi_vars.insert(t);
                        if(multi_vars.size() > 1) {
                            // std::cout<<term_to_string(t)<<" occurs multiple times in the formula, cannot generate length constraints"<<std::endl;
                            return 30;
                        }
                    }
                }
            }
        }
        for (const Meta& meta : metas.get_metas()) {
            if(meta.is_diseq()) continue;
            this->pool.add_to_pool(meta);
        }  
        
        for (auto& [var, constr] : pool) {
            if (constr.parse(pool) == false) {
                return 30;
            }
        }
        
        // this->len_model = LengthProcModel(this->pool, this->subst_map, this->term_to_nfa_, multi_vars);
        // for(const Term& var : this->init_len_vars_) {
        //     this->len_model.add_len_var(var);
        // }

        for (const Term& v : metas.get_vars()) {
            implicit_len_formula.push_back(LenNode(LenNodeType::LEQ, {0, v}));
        }
        for (const auto& [var, constr] : pool) {
            computed_len_formula.emplace_back(constr.get_lengths(this->pool));
        }
        // for disequations, generate |lhs| != |rhs|
        for (const Meta& meta : metas.get_metas()) {
            if(!meta.is_diseq()) {
                continue;
            }
            this->precision = LenNodePrecision::UNDERAPPROX;
            computed_len_formula.push_back(meta.get_formula_eq());
        }

        // there are multiple variable occurrences --> generate LIA formula matching their values
        if(multi_vars.size() == 1) {
            // we are working with underapproximation only
            this->precision = LenNodePrecision::UNDERAPPROX;
            Term multi_var = *multi_vars.begin();
            for (const auto& [var1, constr1] : pool) {
                for (const auto& [var2, constr2] : pool) {
                    if(var1 == var2 || !constr1.get_vars().contains(multi_var) || !constr2.get_vars().contains(multi_var)) {
                        continue;
                    }
                    LenNode mult_lia = constr1.get_multi_var_lia(pool, multi_var, var2);
                    computed_len_formula.emplace_back(mult_lia);
                }
            }
        }
        return 10;
    }
}
