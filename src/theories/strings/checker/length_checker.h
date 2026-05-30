#pragma once

#include <vector>
#include <string>
#include <optional>
#include <memory>
#include <unordered_set>

#include "mocha/theories/strings/string_constraint.h"
#include "theories/strings/conversion_handler.h"
#include "base_checker.h"
// #include "mocha/theories/strings/mata_wrapper.h"
#include "mocha/theories/strings/mata_wrapper.h"
#include "theories/strings/solving_state.h"
#include "utils/trace/trace.h"

namespace mocha::theories::strings {

using Concat = std::vector<Term>;

Term generate_lit_alias(const Term& lit, std::map<Term, utils::mstring>& lit_conversion);


class ConstraintPool : public std::map<Term, class VarConstraint> {
    private:
        std::map<Term, utils::mstring> lit_conversion {};

    public:
        void add_to_pool(const Meta& meta);

        const std::map<Term, utils::mstring> get_lit_conversion() const {
            return this->lit_conversion;
        }

        bool is_literal(const Term& t) const {
            return this->lit_conversion.count(t) > 0;
        }

    };

    /**
     * @brief Type for storing batch of equations of the form 
     * x = y1 y2 ... 
     * x = z1 z2 ...
     * It represents constraints on the variable x (_name). We call it constraints on variable x.
     */
    class VarConstraint {
    private:
        Term _name; // name of the constrained variable
        std::vector<Concat> _constr_eqs;	// All sides of equations on the opposite side of this variable
        std::vector<Term> _lits; // Literals occuring explicitly and in contained variables
        std::vector<std::pair<Term, Term>> _alignments;   // All literals, that should be aligned
        int is_parsed;
        // variables occurring in the variable constraint
        std::set<Term> vars {};
        // set of block vars that are dependant on the current block. 
        // In a block graph they are successors of the current block.
        std::set<Term> depend_on_block_var {};

        /**
         * @brief Check if @p side is of the form [_name]
         * 
         * @param side Concatenation
         * @return @p side == [_name] 
         */
        bool check_side(const Concat& side);

        /**
         * @brief Emplace concatenation to the var constraint
         * 
         * @param c Concatenation
         * @param lit_conversion Occurrences of literals (unique names for the same literals) 
         */
        void emplace(const Concat& c, std::map<Term, utils::mstring>& lit_conversion);

        /**
         * @brief Generate LIA formula b_x(var_name) = b_x(last) + |last| if last is not undef otherwise b(t) = 0
         * Expressing that the begin of var_name is directly after last. We need to convert |last| to |lit_conversion[last]| if last is literal. Otherwise |last| is interpreted as number of characters of the temporary literal name.
         * 
         * @param var_name Variable name
         * @param last Variable/Literal preceeding var_name
         * @return LenNode 
         */
        LenNode generate_begin(const Term& var_name, std::variant<Term, int> last, const ConstraintPool& pool) const;

        /**
         * @brief Generate the LIA formula b_x(lit) = b_from(lit) + b_x(from) where 
         * x is the current constrained variable _name
         * 
         * Corresponds to the case when x = ... y ... && y = ... lit ....
         * then b_x(lit) = b_y(lit) + b_x(y)
         * 
         * @param lit Literal
         * @param from Source constrained variable
         * @return LenNode Len formula
         */
        LenNode generate_begin_cross(const Term& lit, const Term& from, const ConstraintPool& pool)  const;

        /**
         * @brief Generate LIA formula of the form |x| = |y_1| + ... where 
         * x = _name and y_1 ... is in @p side_len
         * 
         * @param side_len Concatenation of variables
         * @return LenNode Length formula
         */
        LenNode generate_side_eq(const std::vector<LenNode>& side_len) const;

        /**
         * @brief Generate LIA formula aligning literals @p l1 and @p l2
         * 
         * @param l1 Literal 1
         * @param l2 Literal 2
         * @param lit_conversion Conversion map for literals
         * @return LenNode 
         */
        LenNode align_literals(const Term& l1, const Term& l2,const std::map<Term, utils::mstring>& lit_conversion) const;

         /**
         * @brief Compare first n characters of l1 with last n characters of l2 (e.g. l1=banana, l2=ababa, n=2 -> [ba]nana, aba[ba] -> true)
         * 
         * @return bool match of substrings
         */
        static bool zstr_comp(const utils::mstring& l1_val, const utils::mstring& l2_val, unsigned n);
    public:
        VarConstraint() : _name(), is_parsed(20) {};
        VarConstraint(Term name) : _name(name), is_parsed (20) {};

        /**
         * @brief Add predicate to the the var constraint. Do not check if a equation side matches 
         * the variable name _name.
         * 
         * @param pred Meta Meta to be added
         * @param[out] lit_conversion Occurrences of literals (unique names for the same literals) 
         */
        void add(const Meta& pred, std::map<Term, utils::mstring>& lit_conversion);
        std::string to_string() const;

        /**
         * @brief Get literals occurring in the variable constrain and transitively in all var constraints in 
         * the system containing the variable in a side of current var constraint.
         * 
         * @return const std::vector<utils::mstring>& Literals
         */
        // !!! Must be called after parse !!!
        const std::vector<Term>& get_lits() const;

        /**
         * @brief Get variables occurring inside the var constraint
         * 
         * @return const std::set<Term> Variables
         */
        const std::set<Term> get_vars() const {
            return this->vars;
        }

        /**
         * @brief parse var constraint
         * 
         * @param pool all var constraints
         * @param conv conversions for literals
         * @return bool success
         */
        bool parse(ConstraintPool& pool);
        
        /**
         * @brief Get length constraints generated by the batch of equations contraining x.
         * 
         * @param pool Pool of constraints on variables.
         * @return LenNode Length constraints on the current variable constraint
         */
        LenNode get_lengths(const ConstraintPool& pool) const;

        /**
         * @brief Get LIA formula saying that literals matching the same variables do not share any part.
         * Assumes that the var constraints contain @p multi_var.
         * 
         * @param pool Pool of var constraints
         * @param multi_var Variable with multiple occurrences
         * @param source_var Variable whose var constraints contains also the variable @p multi_var
         * @return LenNode LIA formula
         */
        LenNode get_multi_var_lia(const ConstraintPool& pool, const Term& multi_var, const Term& source_var) const;

        std::vector<Concat> get_side_eqs() const { return this->_constr_eqs; }

        std::set<Term> get_dependencies() const { return this->depend_on_block_var; }
    };

    /**
     * @brief Structure for a representation of a block model. 
     * Block are equations of the form x = R_i. A model of these equations can be computed from 
     * a model of x @p solution. 
     */
    struct BlockModel {
        utils::mstring solution; // model of the block variable
        std::set<Term> terms {}; // other terms occurring in the equational block.
    };

    /**
     * @brief Model generation module for the length decision procedure.
     */
    // class LengthProcModel {
    // private:
    //     std::vector<Term> length_vars {};
    //     std::map<Term, utils::mstring> model {};
    //     // model for each block variable
    //     std::map<Term, BlockModel> block_models {};
    //     // each literal has a fresh name --> we need to convert them back in the generation
    //     std::map<Term, utils::mstring> lit_conversion {};
    //     std::unordered_map<Term, std::vector<Term>> subst_map {};
    //     std::unordered_map<Term, std::shared_ptr<Nfa> > aut_ass {};
    //     // blocks
    //     ConstraintPool block_pool;
    //     // set of multi vars (we assume at most one multi var)
    //     std::set<Term> multi_var_set{};


    // protected:
    //    /**
    //      * @brief Get model for variable from its automata assignment (respecting the computed length). 
    //      * 
    //      * @param var Variable
    //      * @param arith_model Length model of variables
    //      * @return utils::mstring Word from automaton corresponding to @p var.
    //      */
    //     utils::mstring assign_aut_ass_var(const Term& var, const std::map<Term,int>& arith_model);

    //     /**
    //      * @brief Assign model for variable @p var s.t. it is not in the block system but it is in the 
    //      * substitution map.
    //      * 
    //      * @param var Variable from the substitution map for getting a model
    //      * @param arith_model Length model of variables
    //      * @return utils::mstring Model of @p var
    //      */
    //     utils::mstring assign_subst_map_var(const Term& var, const std::map<Term,int>& arith_model);

    //     /**
    //      * @brief Get skeleton from block represented by @p block_var for the mutli var @p multi_var.
    //      * 
    //      * @param block_var Block variable
    //      * @param multi_var Multi var
    //      * @param arith_model Length model of variables
    //      * @return std::vector<long> Skeleton
    //      */
    //     std::vector<long> get_multivar_skeleton(const Term& block_var, const Term& multi_var, const std::map<Term,int>& arith_model);

    //     /**
    //      * @brief Get model for the multi var @p multi_var.
    //      * 
    //      * @param multi_var Multi var
    //      * @param arith_model Length model of variables
    //      * @return utils::mstring Model of @p multi_var
    //      */
    //     utils::mstring get_multivar_model(const Term& multi_var, const std::map<Term,int>& arith_model);

    //     /**
    //      * @brief Assign free variables. Variables that are free in the system (meaning that they are not in 
    //      * the block system neither in substitution map) are assigned according to their length.
    //      * 
    //      * @param arith_model Length model of variables
    //      */
    //     void assign_free_vars(const std::map<Term,int>& arith_model);

    //     /**
    //      * @brief Create models for variables in the substitution map (created in preprocessing).  
    //      * 
    //      * @param arith_model Length model of variables
    //      */
    //     void assign_subst_map_vars(const std::map<Term,int>& arith_model);

    //     /**
    //      * @brief Assign model to multi var. So far we support only a single multi var (checked in the 
    //      * compute_next_solution).
    //      * 
    //      * @param arith_model Length model of variables
    //      */
    //     void assign_multi_vars(const std::map<Term,int>& arith_model);

    //     /**
    //      * @brief Generate models for variable in the block given by @p block_var.
    //      * 
    //      * @param block_var Block var
    //      * @param block_model Block model to be set
    //      * @param arith_model Length model of variables
    //      */
    //     void generate_block_models(const Term& block_var, BlockModel& block_model, const std::map<Term,int>& arith_model);


    // public:
    //     /**
    //      * @brief Default constructor
    //      */
    //     LengthProcModel() : LengthProcModel(ConstraintPool{}, {}, {}, {}) {};

    //     /**
    //      * @brief Create model generation module for the given instance.
    //      * 
    //      * @param block_pool Blocks
    //      * @param subst Substitution map from preprocessing
    //      * @param aut_ass Automata assignment after preprocessing
    //      * @param multi_var_set Set of multi vars
    //      */
    //     LengthProcModel(const ConstraintPool& block_pool, const std::unordered_map<Term, std::vector<Term>>& subst, const std::unordered_map<Term, std::shared_ptr<Nfa>>& aut_ass, const std::set<Term>& multi_var_set);

    //     /**
    //      * @brief Compute model for each variable in the system. 
    //      * 
    //      * @param arith_model Length model of variables
    //      */
    //     void compute_model(const std::map<Term,int>& arith_model); 

    //     /**
    //      * @brief Is the model initialized
    //      * 
    //      * @return true <-> initialized
    //      */
    //     bool is_initialized() const { return !this->model.empty(); }

    //     /**
    //      * @brief Add length variable to the model generation (those variables are assigned in the model generation).
    //      * 
    //      * @param var Variable
    //      */
    //     void add_len_var(const Term& var) {
    //         this->length_vars.push_back(var);
    //     }

    //     /**
    //      * @brief Get already computed assignment of variable @p bt.
    //      * 
    //      * @param bt Variable
    //      * @return utils::mstring String assignment
    //      */
    //     utils::mstring get_var_model(const Term& bt) { return this->model.at(bt); }

    //     /**
    //      * @brief Get length variables that are relevant for model of @p str_var in the current model generators.
    //      * In fact we overapproximate and for each variable @p str_var we return all variables occurring 
    //      * in the model generators.
    //      * 
    //      * @param str_var String variable
    //      * @return std::vector<Term> Relevant variables (including temporary int variables) 
    //      */
    //     std::vector<Term> get_len_vars_for_model(const Term& str_var) { return this->length_vars; };

    // };


    class length_checker : public base_checker {
        public:
            // length_checker(constraint_manager* cm,length_manager* lm, arrangement_graph* ag,AlphabetPtr alphabet,std::unordered_set<Term>& init_len_vars,std::unordered_map<Term, NFA*>& term_to_nfa)
            //     : base_checker(cm, lm, ag), alphabet_(alphabet), init_len_vars_(init_len_vars), term_to_nfa_(term_to_nfa) {mw_ = mata_wrapper::ptr();};
            length_checker(constraint_manager* cm,length_manager* lm, arrangement_graph* ag,EnumAlphabet* alphabet,std::unordered_set<Term> init_len_vars,std::unordered_map<Term, std::shared_ptr<Nfa>> term_to_nfa)
                    : base_checker(cm, lm, ag), alphabet_(alphabet), init_len_vars_(init_len_vars), term_to_nfa_(term_to_nfa){
                        mw_ = mata_wrapper::ptr();
                        metas = cm->metas;
                    };
            ~length_checker(){};
            int preprocess(bool underapprox=false) override;
            int check(core::theories::theory_conflict& out_conflict) override;
            void init_computation() override;
            void add_to_len_formula(const LenNode& node){
                length_formula = LenNode(LenNodeType::AND, {length_formula, node});
            }
            std::pair<LenNode, LenNodePrecision> get_lengths() override;
        private:
            mata_wrapper* mw_;
            //mochata: AlphabetPtr alphabet_;
            EnumAlphabet* alphabet_;
            std::unordered_set<Term> init_len_vars_;
            std::unordered_map<Term, std::shared_ptr<Nfa> > term_to_nfa_;
            LenNode length_formula= LenNode(LenNodeType::TRUE);
            LenNodePrecision precision = LenNodePrecision::PRECISE;
            std::vector<LenNode> computed_len_formula {};
            std::vector<LenNode> implicit_len_formula {};
            ConstraintPool pool {};
            Formula metas;
            // LengthProcModel len_model;
    };
} // namespace mocha::theories::strings