#pragma once

#include <cstddef>
#include <memory>
#include <string_view>
#include <vector>

#include "mocha/api/config.h"
#include "mocha/api/sort.h"
#include "mocha/api/term.h"


namespace mocha {

struct FunctionParameter {
    std::string name;
    Sort sort;
};

class Solver {
public:
    Solver();
    ~Solver();

    Solver(Solver&&) noexcept;
    Solver& operator=(Solver&&) noexcept;

    void configure(const SolverConfig& config);
    void push();
    void pop(std::size_t n);
    bool check_sat(bool& ignore_or);
    std::vector<TermId> get_unsat_core() const;
    // Runs the preprocessing pipeline over the current assertions without solving.
    std::vector<Term> preprocess_current_assertions();

    Term make_symbol(std::string_view name, const Sort& sort = Sort());
    Term make_literal(std::string_view literal, const Sort& literal_sort);
    Term make_application(std::string_view op,
                          const std::vector<Term>& args,
                          bool commutative = false,
                          Kind hint = Kind::Apply);
    Term make_true();
    Term make_false();
    void declare_fun(std::string_view name,
                     const std::vector<Sort>& domain_sorts,
                     const Sort& range_sort);
    // Declares a zero-arity symbol with the given sort.
    void declare_const(std::string_view name, const Sort& sort);
    void declare_sort(std::string_view name, std::size_t arity);
    void set_info(std::string_view key, std::string_view value);
    void define_fun(std::string_view name,
                    const std::vector<FunctionParameter>& params,
                    const Sort& return_sort,
                    Term body);
    void get_value(const std::vector<Term>& terms);
    void assert_term(Term term);
    void set_option(std::string_view name, bool value);
private:
    class Impl;
    std::unique_ptr<Impl> pimpl_;
};

} // namespace mocha
