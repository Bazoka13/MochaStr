#pragma once

#include <iostream>
#include <map>
#include <set>
#include <queue>
#include <string>
#include <memory>
#include <concepts>
#include <compare>
#include <variant>
#include <utility>
#include <vector>
#include <stdexcept>
#include <cassert>
#include <unordered_map>
#include <string>
#include <string_view>
#include <unordered_set>

#include "mocha/api/term.h"
#include "core/term/term_impl.h"
#include "theories/strings/length_manager.h"
#include <mata/nfa/nfa.hh>
#include <mata/nft/nft.hh>
#include <mata/applications/strings.hh>
#include <mata/nfa/builder.hh>

using namespace mata;
using namespace mata::nfa;
using namespace mata::nft;
using namespace mata::applications::strings;

#define cmp(cmp_expr) \
    {                                       \
        if ((cmp_expr) < 0)      return true;  \
        else if ((cmp_expr) > 0) return false; \
    }

namespace mocha::theories::strings::ca {

    template <typename T>
    requires std::strict_weak_order<std::less<T>, T const&, T const&>
    class StructAlphabet
    {
    private:
        std::map<T, mata::Symbol> m_forward_mapping{};
        std::map<mata::Symbol, T> m_reverse_mapping{};

    public:
        StructAlphabet() : m_forward_mapping(), m_reverse_mapping() {}

        mata::Symbol add_symbol(const T& structured_symbol)
        {
            mata::Symbol candidate_handle = this->m_forward_mapping.size();
            const auto& [bucket, was_inserted] = this->m_forward_mapping.emplace(structured_symbol, candidate_handle);
            if (was_inserted)
            {
                this->m_reverse_mapping[candidate_handle] = structured_symbol;
            }
            return bucket->second;
        }

        void insert(const mata::Symbol mata_handle, const T& structured_symbol)
        {
            this->m_forward_mapping[structured_symbol] = mata_handle;
            this->m_reverse_mapping[mata_handle] = structured_symbol;
        }

        bool has_mata_symbol_for(const T& structured_symbol) const
        {
            return (this->m_forward_mapping.find(structured_symbol) != this->m_forward_mapping.end());
        }

        mata::Symbol get_mata_symbol(const T& structured_symbol) const
        {
            return this->m_forward_mapping.at(structured_symbol);
        }

        const T& get_symbol(const mata::Symbol mata_handle) const
        {
            return this->m_reverse_mapping.at(mata_handle);
        }

        std::set<T> get_all_symbols() const
        {
            std::set<T> collected;
            for (const auto& [structured_sym, _handle] : this->m_forward_mapping)
            {
                collected.insert(structured_sym);
            }
            return collected;
        }
    };

    struct AtomicSymbol
    {
        enum class TagType : uint8_t
        {
            LENGTH         = 0,
            MISMATCH_POS   = 1,
            REGISTER_STORE = 2,
            COPY_PREVIOUS  = 3,
        };

        enum class MetaSide : uint8_t
        {
            LEFT  = 0,
            RIGHT = 1,
        };

        TagType       type;
        Term          var;
        int           predicate_idx;
        MetaSide      predicate_side;
        size_t        copy_idx;
        mata::Symbol  symbol;

        bool operator<(const AtomicSymbol& rhs) const
        {
            cmp(type           <=> rhs.type);
            cmp(copy_idx       <=> rhs.copy_idx);
            cmp(predicate_idx  <=> rhs.predicate_idx);
            cmp(predicate_side <=> rhs.predicate_side);
            cmp(symbol         <=> rhs.symbol);
            return var < rhs.var;
        }

        bool operator==(const AtomicSymbol&) const = default;

        bool is_mutating_registers() const
        {
            return (this->type == TagType::REGISTER_STORE || this->type == TagType::COPY_PREVIOUS);
        }

        std::string to_string() const
        {
            std::string escaped_var = term_is_string_literal(var) ? "\\\"" + term_to_string(var) + "\\\"" : term_to_string(var);

            switch (this->type)
            {
                case TagType::LENGTH:
                    return "<L, " + escaped_var + ">";

                case TagType::MISMATCH_POS:
                    return "<P, " + escaped_var + ", " + std::to_string(this->copy_idx) + ">";

                case TagType::REGISTER_STORE:
                {
                    std::stringstream builder;
                    builder << "<R, " << escaped_var + ", ";
                    if (this->predicate_idx >= 0)
                    {
                        builder << this->predicate_idx << "-"
                                << (this->predicate_side == MetaSide::LEFT ? "L" : "R")
                                << ", ";
                    }
                    builder << copy_idx << ", " << this->symbol << ">";
                    return builder.str();
                }

                case TagType::COPY_PREVIOUS:
                {
                    std::stringstream builder;
                    builder << "<C, " << escaped_var << ", "
                            << "Pred" << this->predicate_idx << "-"
                            << (this->predicate_side == MetaSide::LEFT ? "L" : "R")
                            << ", " << this->copy_idx << ">";
                    return builder.str();
                }

                default:
                    assert(false);
                    return "??";
            }
        }

        static AtomicSymbol create_l_symbol(const Term& target_var)
        {
            return AtomicSymbol{TagType::LENGTH, target_var, 0, MetaSide::LEFT, 0, 0};
        }

        static AtomicSymbol create_p_symbol(const Term& target_var, size_t level)
        {
            return AtomicSymbol{TagType::MISMATCH_POS, target_var, 0, MetaSide::LEFT, level, 0};
        }

        static AtomicSymbol create_r_symbol(const Term& target_var, size_t level, mata::Symbol alphabet_sym)
        {
            return AtomicSymbol{TagType::REGISTER_STORE, target_var, -1, MetaSide::LEFT, level, alphabet_sym};
        }

        static AtomicSymbol create_r_symbol_with_predicate_info(size_t pred_idx, const Term& target_var, MetaSide side, size_t level, mata::Symbol alphabet_sym)
        {
            AtomicSymbol result(
                TagType::REGISTER_STORE,
                target_var,
                pred_idx,
                side,
                level,
                alphabet_sym
            );
            return result;
        }

        static AtomicSymbol create_c_symbol(const Term& target_var, int pred_idx, MetaSide side, size_t level)
        {
            return AtomicSymbol{TagType::COPY_PREVIOUS, target_var, pred_idx, side, level, 0};
        }

    private:
        AtomicSymbol(TagType tag_type, const Term& target_var, int pred_idx, MetaSide side, size_t level, mata::Symbol sym)
            : type(tag_type), var(target_var), predicate_idx(pred_idx), predicate_side(side), copy_idx(level), symbol(sym) {}
    };

    using TagSet = std::set<AtomicSymbol>;
    using CounterAlphabet = StructAlphabet<TagSet>;

    struct TagAutStateMetadata
    {
        std::vector<size_t> var_info;
        std::vector<size_t> levels;
        std::vector<size_t> where_is_state_copied_from;
    };

    struct TagAut
    {
        mata::nfa::Nfa nfa;
        CounterAlphabet alph;
        std::vector<Term> var_order{};
        TagAutStateMetadata metadata;
        std::unordered_map<mata::nfa::State, uint64_t> node_color_map;
        size_t num_of_states_in_row;

        std::string symbol_to_string(const std::set<AtomicSymbol>& tag_set) const
        {
            std::string accumulated;
            for (const AtomicSymbol& atomic : tag_set)
            {
                accumulated += atomic.to_string() + " ";
            }
            return accumulated;
        }

        typedef std::tuple<mata::nfa::State, mata::Symbol, mata::nfa::State> TransitionTuple;

        void print_to_dot(std::ostream& output_stream, const std::map<TransitionTuple, Term>& transition_vars = {}) const
        {
            const char* palette[] = {
                "gray",
                "red",
                "green",
                "blue",
                "yellow",
                "purple",
            };

            const size_t total_states = nfa.delta.num_of_states();

            std::unordered_set<mata::nfa::State> reachable_states;
            for (mata::nfa::State src = 0; src < total_states; ++src)
            {
                for (const mata::nfa::SymbolPost& post : nfa.delta[src])
                {
                    for (mata::nfa::State dst : post.targets)
                    {
                        reachable_states.insert(src);
                        reachable_states.insert(dst);
                    }
                }
            }

            output_stream << "digraph finiteAutomaton {" << std::endl
                          << "node [shape=circle];" << std::endl;

            for (mata::nfa::State s = 0; s < total_states; s++)
            {
                if (!reachable_states.contains(s)) continue;

                bool accepting = nfa.final.contains(s);
                auto color_it = this->node_color_map.find(s);
                uint64_t color_idx = (color_it == this->node_color_map.end()) ? 0 : color_it->second;
                color_idx = color_idx >= sizeof(palette) ? 0 : color_idx;

                const char* node_shape = accepting ? "doublecircle" : "circle";
                const char* node_color = palette[color_idx];

                output_stream << "node_" << s << "[style=filled, fillcolor=" << node_color
                              << ", shape=" << node_shape << ", label=" << s << "];\n";
            }

            for (mata::nfa::State src = 0; src != total_states; ++src)
            {
                for (const mata::nfa::SymbolPost& post : nfa.delta[src])
                {
                    for (mata::nfa::State dst : post.targets)
                    {
                        TransitionTuple trans_tuple = std::make_tuple(src, post.symbol, dst);
                        auto var_it = transition_vars.find(trans_tuple);

                        output_stream << "node_" << src << " -> "
                                      << "node_" << dst << " "
                                      << " [label=\"" << symbol_to_string(alph.get_symbol(post.symbol));

                        if (var_it != transition_vars.end())
                        {
                            output_stream << " (" << term_to_string(var_it->second) << ")";
                        }
                        output_stream << "\"];\n";
                    }
                }
            }

            output_stream << "node [shape=none, label=\"\"];" << std::endl;
            for (mata::nfa::State init : nfa.initial)
            {
                output_stream << "i" << init << " -> " << "node_" << init << ";" << std::endl;
            }

            output_stream << "}" << std::endl;
        }

        std::set<ca::AtomicSymbol> gather_used_symbols()
        {
            std::set<AtomicSymbol> all_atomic;
            for (const auto& transition : this->nfa.delta.transitions())
            {
                std::set<AtomicSymbol> transition_tags = this->alph.get_symbol(transition.symbol);
                all_atomic.insert(transition_tags.begin(), transition_tags.end());
            }
            return all_atomic;
        }
    };

}
