// A Bison parser, made by GNU Bison 3.8.2.

// Skeleton implementation for Bison LALR(1) parsers in C++

// Copyright (C) 2002-2015, 2018-2021 Free Software Foundation, Inc.

// This program is free software: you can redistribute it and/or modify
// it under the terms of the GNU General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.

// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU General Public License for more details.

// You should have received a copy of the GNU General Public License
// along with this program.  If not, see <https://www.gnu.org/licenses/>.

// As a special exception, you may create a larger work that contains
// part or all of the Bison parser skeleton and distribute that work
// under terms of your choice, so long as that work isn't itself a
// parser generator using the skeleton or a modified version thereof
// as a parser skeleton.  Alternatively, if you modify or redistribute
// the parser skeleton itself, you may (at your option) remove this
// special exception, which will cause the skeleton and the resulting
// Bison output files to be licensed under the GNU General Public
// License without this special exception.

// This special exception was added by the Free Software Foundation in
// version 2.2 of Bison.

// DO NOT RELY ON FEATURES THAT ARE NOT DOCUMENTED in the manual,
// especially those whose name start with YY_ or yy_.  They are
// private implementation details that can be changed or removed.


// Take the name prefix into account.
#define yylex   mlilex



#include "database-parser.hh"


// Unqualified %code blocks.
#line 120 "../../mli-root/src/database-parser.yy"


    /* MetaLogic Inference Database Parser. */

  #include <algorithm>
  #include <fstream>
  #include <iostream>
  #include <iterator>
  #include <sstream>
  #include <stack>
  #include <vector>
  #include <utility>

  #include "database.hh"
  #include "definition.hh"
  #include "proposition.hh"
  #include "substitution.hh"
  #include "metacondition.hh"

  #include "function.hh"

  #include "precedence.hh"


  bool trace_parser = false;

  std::string infile_name;

  extern bool declaration_context;
  extern bool maybe_set_declaration_context;
  extern bool proofline_database_context;
  extern bool statement_substitution_context;
  extern int bracket_depth;

  extern mli::database_parser::token_type declared_token;   // Lookahead token
  mli::database_parser::token_type current_declared_token;  // May be set in mid action to avoid using the lookahe token.
  extern int declared_type;
  extern int current_token;
  extern std::string current_line;

  extern std::set<std::string> clp_parser_variables;


  namespace mli {

    kleenean unused_variable = false;


    symbol_table_t symbol_table;

    std::set<val<variable>> statement_variables_;

    ref1<theory> theory_;  // Theory to enter propositions into.
    val<database> theorem_theory_;  // Theory used for a theorem proof.

    // Stacks to handle nested statements and their proofs:
    std::vector<ref4<statement>> statement_stack_; // Pushed & popped at statement boundaries.

    // Pushed & popped at proof boundaries:
    table_stack<std::string, ref4<statement>> proofline_stack_; // Proof line table.

    // The proofe depth is used for nested proof variable renumbering.
    // Incremented at the beginning of a theorem or subtheorem, and decremented at the proof end.
    depth proof_depth = 0, proof_depth0 = 0;


    database_parser::token_type to_token(variable::type t) {
      switch (t) {
        case variable::formula_:       return database_parser::token::object_formula_variable;
        case variable::predicate_:     return database_parser::token::predicate_variable;
        case variable::atom_:          return database_parser::token::atom_variable;
        case variable::function_:      return database_parser::token::function_variable;
        case variable::object_:        return database_parser::token::object_variable;
        default:                       return database_parser::token::token_error;
      }
    }


    // For bound variable definitions, set to the token type that
    // should be inserted in the symbol table:
    database_parser::token_type bound_variable_type = database_parser::token_type(0);

    val<formula> head(const statement& x) {
      auto xp = dyn_cast<inference*>(x.statement_);
      if (xp != nullptr)
        return xp->head_;
      return x.statement_;
    }


    database_parser::token_type define_variable(const std::string& text, database_parser::value_type& yylval) {
      if (statement_substitution_context) {
        statement_substitution_context = false;
        std::optional<symbol_table_value> x = symbol_table.find_top(text);

        if (!x) {
          yylval.emplace<std::string>(text);
          return database_parser::token::plain_name;
        }

        yylval.emplace<val<unit>>(x->second);

        return x->first;
      }

      if (declaration_context) {
        yylval.emplace<std::string>(text);
        return database_parser::token::plain_name;
      }

      std::optional<symbol_table_value> x = symbol_table.find(text);

      if (!x) {
        // Not a bound variable case:
        if (bound_variable_type == free_variable_context) {
          yylval.emplace<std::string>(text);
          return database_parser::token::plain_name;
        }

        // Bound variable case: Create a limited variable of bind 1, insert at the secondary
        // (bound variable) stack level.
        val<variable> v = val<variable>(make, text, variable::limited_, variable::object_, proof_depth);

        v->bind_ = 1;
        symbol_table.insert(text, {bound_variable_type, v});

        yylval.emplace<val<unit>>(v);

        return bound_variable_type;
      }

      variable* vp = dyn_cast<variable*>(x->second);

      if (vp != nullptr
        && (vp->depth_ == -1 || bound_variable_type != free_variable_context)) {

        if (bound_variable_type == free_variable_context) {
          // Case definition of a free variable:

          // Check if it is a variable which is declared without definition, in which case make
          // a copy with right proof depth, insert it in the symbol table, and change x->second
          // so subsequently the new copy is used instead of the original lookup value.
          val<variable> v(make, *vp);
          v->depth_ = proof_depth;

          symbol_table.insert_or_assign(text, {x->first, v});

          x->second = v;
        }
        else {
          // Case definition of a bound variable:

          // If ordinary (not limited), create a limited variable of bind 1, insert at
          // the secondary (bound variable) stack level.
          // If limited:
          //   If not defined, create a limited variable of bind 1, and insert at the
          //   primary (free variable) stack level.
          //   If defined, return it (do nothing, as x is already set to it).

          if (!vp->is_limited()) {
            val<variable> v(make, *vp);
            v->depth_ = proof_depth;
            v->metatype_ = variable::limited_;
            v->bind_ = 1;

            symbol_table.insert(text, {x->first, v});

            x->second = v;
          }
          else if (vp->depth_ == -1) {
            val<variable> v(make, *vp);
            v->depth_ = proof_depth;

            symbol_table.insert_or_assign(text, {x->first, v});

            x->second = v;
          }

          yylval.emplace<val<unit>>(x->second);

          return bound_variable_type;
        }
      }

      yylval.emplace<val<unit>>(x->second);

      return x->first;
    }

  } // namespace mli



#line 242 "../../mli-root/src/database-parser.cc"


#ifndef YY_
# if defined YYENABLE_NLS && YYENABLE_NLS
#  if ENABLE_NLS
#   include <libintl.h> // FIXME: INFRINGES ON USER NAME SPACE.
#   define YY_(msgid) dgettext ("bison-runtime", msgid)
#  endif
# endif
# ifndef YY_
#  define YY_(msgid) msgid
# endif
#endif


// Whether we are compiled with exception support.
#ifndef YY_EXCEPTIONS
# if defined __GNUC__ && !defined __EXCEPTIONS
#  define YY_EXCEPTIONS 0
# else
#  define YY_EXCEPTIONS 1
# endif
#endif

#define YYRHSLOC(Rhs, K) ((Rhs)[K].location)
/* YYLLOC_DEFAULT -- Set CURRENT to span from RHS[1] to RHS[N].
   If N is 0, then set CURRENT to the empty location which ends
   the previous symbol: RHS[0] (always defined).  */

# ifndef YYLLOC_DEFAULT
#  define YYLLOC_DEFAULT(Current, Rhs, N)                               \
    do                                                                  \
      if (N)                                                            \
        {                                                               \
          (Current).begin  = YYRHSLOC (Rhs, 1).begin;                   \
          (Current).end    = YYRHSLOC (Rhs, N).end;                     \
        }                                                               \
      else                                                              \
        {                                                               \
          (Current).begin = (Current).end = YYRHSLOC (Rhs, 0).end;      \
        }                                                               \
    while (false)
# endif


// Enable debugging if requested.
#if MLIDEBUG

// A pseudo ostream that takes yydebug_ into account.
# define YYCDEBUG if (yydebug_) (*yycdebug_)

# define YY_SYMBOL_PRINT(Title, Symbol)         \
  do {                                          \
    if (yydebug_)                               \
    {                                           \
      *yycdebug_ << Title << ' ';               \
      yy_print_ (*yycdebug_, Symbol);           \
      *yycdebug_ << '\n';                       \
    }                                           \
  } while (false)

# define YY_REDUCE_PRINT(Rule)          \
  do {                                  \
    if (yydebug_)                       \
      yy_reduce_print_ (Rule);          \
  } while (false)

# define YY_STACK_PRINT()               \
  do {                                  \
    if (yydebug_)                       \
      yy_stack_print_ ();                \
  } while (false)

#else // !MLIDEBUG

# define YYCDEBUG if (false) std::cerr
# define YY_SYMBOL_PRINT(Title, Symbol)  YY_USE (Symbol)
# define YY_REDUCE_PRINT(Rule)           static_cast<void> (0)
# define YY_STACK_PRINT()                static_cast<void> (0)

#endif // !MLIDEBUG

#define yyerrok         (yyerrstatus_ = 0)
#define yyclearin       (yyla.clear ())

#define YYACCEPT        goto yyacceptlab
#define YYABORT         goto yyabortlab
#define YYERROR         goto yyerrorlab
#define YYRECOVERING()  (!!yyerrstatus_)

#line 25 "../../mli-root/src/database-parser.yy"
namespace mli {
#line 335 "../../mli-root/src/database-parser.cc"

  /// Build a parser object.
  database_parser::database_parser (mli::theory_database& yypval_yyarg, mli::database_lexer& mlilex_yyarg)
#if MLIDEBUG
    : yydebug_ (false),
      yycdebug_ (&std::cerr),
#else
    :
#endif
      yy_lac_established_ (false),
      yypval (yypval_yyarg),
      mlilex (mlilex_yyarg)
  {}

  database_parser::~database_parser ()
  {}

  database_parser::syntax_error::~syntax_error () YY_NOEXCEPT YY_NOTHROW
  {}

  /*---------.
  | symbol.  |
  `---------*/

  // basic_symbol.
  template <typename Base>
  database_parser::basic_symbol<Base>::basic_symbol (const basic_symbol& that)
    : Base (that)
    , value ()
    , location (that.location)
  {
    switch (this->kind ())
    {
      case symbol_kind::S_integer_value: // "integer value"
      case symbol_kind::S_subscript_natural_number_value: // "subscript natural number value"
      case symbol_kind::S_subscript_integer_value: // "subscript integer value"
      case symbol_kind::S_superscript_natural_number_value: // "superscript natural number value"
      case symbol_kind::S_superscript_integer_value: // "superscript integer value"
      case symbol_kind::S_optional_superscript_natural_number_value: // optional_superscript_natural_number_value
        value.copy< integer > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_theorem: // theorem
      case symbol_kind::S_find_statement_item: // find_statement_item
      case symbol_kind::S_find_statement_name: // find_statement_name
      case symbol_kind::S_218_14: // @14
        value.copy< ref4<statement> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_varied_variable_premise: // varied_variable_premise
      case symbol_kind::S_varied_in_reduction_variable_conclusion: // varied_in_reduction_variable_conclusion
        value.copy< std::pair<size_type, variable::set> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_varied_variable_conclusion: // varied_variable_conclusion
        value.copy< std::pair<size_type, varied_sequence_type> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_end_theory_name: // end_theory_name
        value.copy< std::pair<std::string, bool> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_natural_number_value: // "natural number value"
        value.copy< std::pair<std::string, integer> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_theorem_head: // theorem_head
        value.copy< std::pair<theorem::type, std::string> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_result_key: // "result"
      case symbol_kind::S_plain_name: // "name"
      case symbol_kind::S_label_key: // "label"
      case symbol_kind::S_logical_not_key: // "¬"
      case symbol_kind::S_logical_and_key: // "∧"
      case symbol_kind::S_logical_or_key: // "∨"
      case symbol_kind::S_logical_and_op_key: // "⋀"
      case symbol_kind::S_logical_or_op_key: // "⋁"
      case symbol_kind::S_implies_key: // "⇒"
      case symbol_kind::S_impliedby_key: // "⇐"
      case symbol_kind::S_equivalent_key: // "⇔"
      case symbol_kind::S_natural_number_key: // "ℕ"
      case symbol_kind::S_less_key: // "<"
      case symbol_kind::S_greater_key: // ">"
      case symbol_kind::S_less_or_equal_key: // "≤"
      case symbol_kind::S_greater_or_equal_key: // "≥"
      case symbol_kind::S_not_less_key: // "≮"
      case symbol_kind::S_not_greater_key: // "≯"
      case symbol_kind::S_not_less_or_equal_key: // "≰"
      case symbol_kind::S_not_greater_or_equal_key: // "≱"
      case symbol_kind::S_equal_key: // "="
      case symbol_kind::S_not_equal_key: // "≠"
      case symbol_kind::S_divides_key: // "∣"
      case symbol_kind::S_not_divides_key: // "∤"
      case symbol_kind::S_mapsto_key: // "↦"
      case symbol_kind::S_Mapsto_key: // "⤇"
      case symbol_kind::S_factorial_key: // "!"
      case symbol_kind::S_mult_key: // "⋅"
      case symbol_kind::S_plus_key: // "+"
      case symbol_kind::S_minus_key: // "-"
      case symbol_kind::S_in_key: // "∈"
      case symbol_kind::S_not_in_key: // "∉"
      case symbol_kind::S_set_complement_key: // "∁"
      case symbol_kind::S_set_union_key: // "∪"
      case symbol_kind::S_set_intersection_key: // "∩"
      case symbol_kind::S_set_difference_key: // "∖"
      case symbol_kind::S_set_union_operator_key: // "⋃"
      case symbol_kind::S_set_intersection_operator_key: // "⋂"
      case symbol_kind::S_subset_key: // "⊆"
      case symbol_kind::S_proper_subset_key: // "⊊"
      case symbol_kind::S_superset_key: // "⊇"
      case symbol_kind::S_proper_superset_key: // "⊋"
      case symbol_kind::S_slash_key: // "/"
      case symbol_kind::S_backslash_key: // "\\"
      case symbol_kind::S_theory_name: // theory_name
      case symbol_kind::S_statement_name: // statement_name
      case symbol_kind::S_statement_label: // statement_label
      case symbol_kind::S_subproof_statement: // subproof_statement
      case symbol_kind::S_211_optional_result: // optional-result
        value.copy< std::string > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_theorem_key: // "theorem"
        value.copy< theorem::type > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_definition: // definition
      case symbol_kind::S_metaformula_definition: // metaformula_definition
      case symbol_kind::S_object_formula_definition: // object_formula_definition
      case symbol_kind::S_term_definition: // term_definition
        value.copy< val<abbreviation> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_quantized_formula: // quantized_formula
        value.copy< val<bound_formula> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_predicate_constant: // "predicate constant"
      case symbol_kind::S_atom_constant: // "atom constant"
      case symbol_kind::S_function_constant: // "function constant"
      case symbol_kind::S_term_constant: // "term constant"
        value.copy< val<constant> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_definition_labelstatement: // definition_labelstatement
        value.copy< val<definition> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metaformula_substitution: // metaformula_substitution
      case symbol_kind::S_formula_substitution: // formula_substitution
      case symbol_kind::S_term_substitution: // term_substitution
        value.copy< val<explicit_substitution> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metapredicate_constant: // "metapredicate constant"
      case symbol_kind::S_statement: // statement
      case symbol_kind::S_definition_statement: // definition_statement
      case symbol_kind::S_metaformula: // metaformula
      case symbol_kind::S_pure_metaformula: // pure_metaformula
      case symbol_kind::S_simple_metaformula: // simple_metaformula
      case symbol_kind::S_atomic_metaformula: // atomic_metaformula
      case symbol_kind::S_special_metaformula: // special_metaformula
      case symbol_kind::S_metapredicate: // metapredicate
      case symbol_kind::S_metapredicate_argument: // metapredicate_argument
      case symbol_kind::S_object_formula: // object_formula
      case symbol_kind::S_hoare_triple: // hoare_triple
      case symbol_kind::S_code_statement: // code_statement
      case symbol_kind::S_code_sequence: // code_sequence
      case symbol_kind::S_code_term: // code_term
      case symbol_kind::S_very_simple_formula: // very_simple_formula
      case symbol_kind::S_simple_formula: // simple_formula
      case symbol_kind::S_quantized_body: // quantized_body
      case symbol_kind::S_atomic_formula: // atomic_formula
      case symbol_kind::S_predicate: // predicate
      case symbol_kind::S_predicate_identifier: // predicate_identifier
      case symbol_kind::S_logic_formula: // logic_formula
      case symbol_kind::S_prefix_logic_formula: // prefix_logic_formula
      case symbol_kind::S_optional_in_term: // optional_in_term
      case symbol_kind::S_term: // term
      case symbol_kind::S_simple_term: // simple_term
      case symbol_kind::S_function_term: // function_term
      case symbol_kind::S_set_term: // set_term
      case symbol_kind::S_function_term_identifier: // function_term_identifier
        value.copy< val<formula> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_function_key: // "function"
      case symbol_kind::S_predicate_key: // "predicate"
        value.copy< val<function> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_predicate_function_application: // predicate_function_application
      case symbol_kind::S_term_function_application: // term_function_application
        value.copy< val<function_application> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_find_statement: // find_statement
        value.copy< val<level_database> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metapredicate_argument_body: // metapredicate_argument_body
      case symbol_kind::S_tuple: // tuple
      case symbol_kind::S_tuple_body: // tuple_body
      case symbol_kind::S_set_member_list: // set_member_list
        value.copy< val<sequence> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_find_statement_sequence: // find_statement_sequence
      case symbol_kind::S_find_definition_sequence: // find_definition_sequence
        value.copy< val<sequence_database> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metapredicate_function: // metapredicate_function
      case symbol_kind::S_predicate_expression: // predicate_expression
        value.copy< val<structure> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_find_statement_list: // find_statement_list
        value.copy< val<sublevel_database> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metaformula_substitution_sequence: // metaformula_substitution_sequence
      case symbol_kind::S_substitution_for_metaformula: // substitution_for_metaformula
      case symbol_kind::S_formula_substitution_sequence: // formula_substitution_sequence
      case symbol_kind::S_substitution_for_formula: // substitution_for_formula
      case symbol_kind::S_term_substitution_sequence: // term_substitution_sequence
        value.copy< val<substitution> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_postulate: // postulate
      case symbol_kind::S_conjecture: // conjecture
        value.copy< val<supposition> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metaformula_variable: // "metaformula variable"
      case symbol_kind::S_object_formula_variable: // "object formula variable"
      case symbol_kind::S_predicate_variable: // "predicate variable"
      case symbol_kind::S_atom_variable: // "atom variable"
      case symbol_kind::S_prefix_formula_variable: // "prefix formula variable"
      case symbol_kind::S_function_variable: // "function variable"
      case symbol_kind::S_object_variable: // "object variable"
      case symbol_kind::S_code_variable: // "code variable"
      case symbol_kind::S_all_variable: // "all variable"
      case symbol_kind::S_exist_variable: // "exist variable"
      case symbol_kind::S_function_map_variable: // "function map variable"
      case symbol_kind::S_is_set_variable: // "Set variable"
      case symbol_kind::S_set_variable: // "set variable"
      case symbol_kind::S_set_variable_definition: // "set variable definition"
      case symbol_kind::S_implicit_set_variable: // "implicit set variable"
      case symbol_kind::S_varied_variable: // varied_variable
      case symbol_kind::S_varied_in_reduction_variable: // varied_in_reduction_variable
      case symbol_kind::S_meta_object_free: // meta_object_free
      case symbol_kind::S_term_identifier: // term_identifier
      case symbol_kind::S_bound_variable: // bound_variable
        value.copy< val<variable> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_quantizer_declaration: // quantizer_declaration
      case symbol_kind::S_quantized_variable_list: // quantized_variable_list
      case symbol_kind::S_all_variable_list: // all_variable_list
      case symbol_kind::S_exist_variable_list: // exist_variable_list
      case symbol_kind::S_exclusion_set: // exclusion_set
      case symbol_kind::S_exclusion_list: // exclusion_list
      case symbol_kind::S_all_identifier_list: // all_identifier_list
      case symbol_kind::S_exist_identifier_list: // exist_identifier_list
      case symbol_kind::S_implicit_set_identifier_list: // implicit_set_identifier_list
        value.copy< val<variable_list> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_varied_variable_set: // varied_variable_set
      case symbol_kind::S_varied_in_reduction_variable_set: // varied_in_reduction_variable_set
      case symbol_kind::S_variable_exclusion_set: // variable_exclusion_set
      case symbol_kind::S_variable_exclusion_list: // variable_exclusion_list
        value.copy< variable::set > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_varied_variable_premises: // varied_variable_premises
      case symbol_kind::S_optional_varied_in_reduction_variable_sequence: // optional_varied_in_reduction_variable_sequence
      case symbol_kind::S_varied_in_reduction_variable_conclusions: // varied_in_reduction_variable_conclusions
        value.copy< varied_sequence_type > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_optional_varied_variable_matrix: // optional_varied_variable_matrix
      case symbol_kind::S_varied_variable_conclusions: // varied_variable_conclusions
        value.copy< varied_type > (YY_MOVE (that.value));
        break;

      default:
        break;
    }

  }




  template <typename Base>
  database_parser::symbol_kind_type
  database_parser::basic_symbol<Base>::type_get () const YY_NOEXCEPT
  {
    return this->kind ();
  }


  template <typename Base>
  bool
  database_parser::basic_symbol<Base>::empty () const YY_NOEXCEPT
  {
    return this->kind () == symbol_kind::S_YYEMPTY;
  }

  template <typename Base>
  void
  database_parser::basic_symbol<Base>::move (basic_symbol& s)
  {
    super_type::move (s);
    switch (this->kind ())
    {
      case symbol_kind::S_integer_value: // "integer value"
      case symbol_kind::S_subscript_natural_number_value: // "subscript natural number value"
      case symbol_kind::S_subscript_integer_value: // "subscript integer value"
      case symbol_kind::S_superscript_natural_number_value: // "superscript natural number value"
      case symbol_kind::S_superscript_integer_value: // "superscript integer value"
      case symbol_kind::S_optional_superscript_natural_number_value: // optional_superscript_natural_number_value
        value.move< integer > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_theorem: // theorem
      case symbol_kind::S_find_statement_item: // find_statement_item
      case symbol_kind::S_find_statement_name: // find_statement_name
      case symbol_kind::S_218_14: // @14
        value.move< ref4<statement> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_varied_variable_premise: // varied_variable_premise
      case symbol_kind::S_varied_in_reduction_variable_conclusion: // varied_in_reduction_variable_conclusion
        value.move< std::pair<size_type, variable::set> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_varied_variable_conclusion: // varied_variable_conclusion
        value.move< std::pair<size_type, varied_sequence_type> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_end_theory_name: // end_theory_name
        value.move< std::pair<std::string, bool> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_natural_number_value: // "natural number value"
        value.move< std::pair<std::string, integer> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_theorem_head: // theorem_head
        value.move< std::pair<theorem::type, std::string> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_result_key: // "result"
      case symbol_kind::S_plain_name: // "name"
      case symbol_kind::S_label_key: // "label"
      case symbol_kind::S_logical_not_key: // "¬"
      case symbol_kind::S_logical_and_key: // "∧"
      case symbol_kind::S_logical_or_key: // "∨"
      case symbol_kind::S_logical_and_op_key: // "⋀"
      case symbol_kind::S_logical_or_op_key: // "⋁"
      case symbol_kind::S_implies_key: // "⇒"
      case symbol_kind::S_impliedby_key: // "⇐"
      case symbol_kind::S_equivalent_key: // "⇔"
      case symbol_kind::S_natural_number_key: // "ℕ"
      case symbol_kind::S_less_key: // "<"
      case symbol_kind::S_greater_key: // ">"
      case symbol_kind::S_less_or_equal_key: // "≤"
      case symbol_kind::S_greater_or_equal_key: // "≥"
      case symbol_kind::S_not_less_key: // "≮"
      case symbol_kind::S_not_greater_key: // "≯"
      case symbol_kind::S_not_less_or_equal_key: // "≰"
      case symbol_kind::S_not_greater_or_equal_key: // "≱"
      case symbol_kind::S_equal_key: // "="
      case symbol_kind::S_not_equal_key: // "≠"
      case symbol_kind::S_divides_key: // "∣"
      case symbol_kind::S_not_divides_key: // "∤"
      case symbol_kind::S_mapsto_key: // "↦"
      case symbol_kind::S_Mapsto_key: // "⤇"
      case symbol_kind::S_factorial_key: // "!"
      case symbol_kind::S_mult_key: // "⋅"
      case symbol_kind::S_plus_key: // "+"
      case symbol_kind::S_minus_key: // "-"
      case symbol_kind::S_in_key: // "∈"
      case symbol_kind::S_not_in_key: // "∉"
      case symbol_kind::S_set_complement_key: // "∁"
      case symbol_kind::S_set_union_key: // "∪"
      case symbol_kind::S_set_intersection_key: // "∩"
      case symbol_kind::S_set_difference_key: // "∖"
      case symbol_kind::S_set_union_operator_key: // "⋃"
      case symbol_kind::S_set_intersection_operator_key: // "⋂"
      case symbol_kind::S_subset_key: // "⊆"
      case symbol_kind::S_proper_subset_key: // "⊊"
      case symbol_kind::S_superset_key: // "⊇"
      case symbol_kind::S_proper_superset_key: // "⊋"
      case symbol_kind::S_slash_key: // "/"
      case symbol_kind::S_backslash_key: // "\\"
      case symbol_kind::S_theory_name: // theory_name
      case symbol_kind::S_statement_name: // statement_name
      case symbol_kind::S_statement_label: // statement_label
      case symbol_kind::S_subproof_statement: // subproof_statement
      case symbol_kind::S_211_optional_result: // optional-result
        value.move< std::string > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_theorem_key: // "theorem"
        value.move< theorem::type > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_definition: // definition
      case symbol_kind::S_metaformula_definition: // metaformula_definition
      case symbol_kind::S_object_formula_definition: // object_formula_definition
      case symbol_kind::S_term_definition: // term_definition
        value.move< val<abbreviation> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_quantized_formula: // quantized_formula
        value.move< val<bound_formula> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_predicate_constant: // "predicate constant"
      case symbol_kind::S_atom_constant: // "atom constant"
      case symbol_kind::S_function_constant: // "function constant"
      case symbol_kind::S_term_constant: // "term constant"
        value.move< val<constant> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_definition_labelstatement: // definition_labelstatement
        value.move< val<definition> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_metaformula_substitution: // metaformula_substitution
      case symbol_kind::S_formula_substitution: // formula_substitution
      case symbol_kind::S_term_substitution: // term_substitution
        value.move< val<explicit_substitution> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_metapredicate_constant: // "metapredicate constant"
      case symbol_kind::S_statement: // statement
      case symbol_kind::S_definition_statement: // definition_statement
      case symbol_kind::S_metaformula: // metaformula
      case symbol_kind::S_pure_metaformula: // pure_metaformula
      case symbol_kind::S_simple_metaformula: // simple_metaformula
      case symbol_kind::S_atomic_metaformula: // atomic_metaformula
      case symbol_kind::S_special_metaformula: // special_metaformula
      case symbol_kind::S_metapredicate: // metapredicate
      case symbol_kind::S_metapredicate_argument: // metapredicate_argument
      case symbol_kind::S_object_formula: // object_formula
      case symbol_kind::S_hoare_triple: // hoare_triple
      case symbol_kind::S_code_statement: // code_statement
      case symbol_kind::S_code_sequence: // code_sequence
      case symbol_kind::S_code_term: // code_term
      case symbol_kind::S_very_simple_formula: // very_simple_formula
      case symbol_kind::S_simple_formula: // simple_formula
      case symbol_kind::S_quantized_body: // quantized_body
      case symbol_kind::S_atomic_formula: // atomic_formula
      case symbol_kind::S_predicate: // predicate
      case symbol_kind::S_predicate_identifier: // predicate_identifier
      case symbol_kind::S_logic_formula: // logic_formula
      case symbol_kind::S_prefix_logic_formula: // prefix_logic_formula
      case symbol_kind::S_optional_in_term: // optional_in_term
      case symbol_kind::S_term: // term
      case symbol_kind::S_simple_term: // simple_term
      case symbol_kind::S_function_term: // function_term
      case symbol_kind::S_set_term: // set_term
      case symbol_kind::S_function_term_identifier: // function_term_identifier
        value.move< val<formula> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_function_key: // "function"
      case symbol_kind::S_predicate_key: // "predicate"
        value.move< val<function> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_predicate_function_application: // predicate_function_application
      case symbol_kind::S_term_function_application: // term_function_application
        value.move< val<function_application> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_find_statement: // find_statement
        value.move< val<level_database> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_metapredicate_argument_body: // metapredicate_argument_body
      case symbol_kind::S_tuple: // tuple
      case symbol_kind::S_tuple_body: // tuple_body
      case symbol_kind::S_set_member_list: // set_member_list
        value.move< val<sequence> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_find_statement_sequence: // find_statement_sequence
      case symbol_kind::S_find_definition_sequence: // find_definition_sequence
        value.move< val<sequence_database> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_metapredicate_function: // metapredicate_function
      case symbol_kind::S_predicate_expression: // predicate_expression
        value.move< val<structure> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_find_statement_list: // find_statement_list
        value.move< val<sublevel_database> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_metaformula_substitution_sequence: // metaformula_substitution_sequence
      case symbol_kind::S_substitution_for_metaformula: // substitution_for_metaformula
      case symbol_kind::S_formula_substitution_sequence: // formula_substitution_sequence
      case symbol_kind::S_substitution_for_formula: // substitution_for_formula
      case symbol_kind::S_term_substitution_sequence: // term_substitution_sequence
        value.move< val<substitution> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_postulate: // postulate
      case symbol_kind::S_conjecture: // conjecture
        value.move< val<supposition> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_metaformula_variable: // "metaformula variable"
      case symbol_kind::S_object_formula_variable: // "object formula variable"
      case symbol_kind::S_predicate_variable: // "predicate variable"
      case symbol_kind::S_atom_variable: // "atom variable"
      case symbol_kind::S_prefix_formula_variable: // "prefix formula variable"
      case symbol_kind::S_function_variable: // "function variable"
      case symbol_kind::S_object_variable: // "object variable"
      case symbol_kind::S_code_variable: // "code variable"
      case symbol_kind::S_all_variable: // "all variable"
      case symbol_kind::S_exist_variable: // "exist variable"
      case symbol_kind::S_function_map_variable: // "function map variable"
      case symbol_kind::S_is_set_variable: // "Set variable"
      case symbol_kind::S_set_variable: // "set variable"
      case symbol_kind::S_set_variable_definition: // "set variable definition"
      case symbol_kind::S_implicit_set_variable: // "implicit set variable"
      case symbol_kind::S_varied_variable: // varied_variable
      case symbol_kind::S_varied_in_reduction_variable: // varied_in_reduction_variable
      case symbol_kind::S_meta_object_free: // meta_object_free
      case symbol_kind::S_term_identifier: // term_identifier
      case symbol_kind::S_bound_variable: // bound_variable
        value.move< val<variable> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_quantizer_declaration: // quantizer_declaration
      case symbol_kind::S_quantized_variable_list: // quantized_variable_list
      case symbol_kind::S_all_variable_list: // all_variable_list
      case symbol_kind::S_exist_variable_list: // exist_variable_list
      case symbol_kind::S_exclusion_set: // exclusion_set
      case symbol_kind::S_exclusion_list: // exclusion_list
      case symbol_kind::S_all_identifier_list: // all_identifier_list
      case symbol_kind::S_exist_identifier_list: // exist_identifier_list
      case symbol_kind::S_implicit_set_identifier_list: // implicit_set_identifier_list
        value.move< val<variable_list> > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_varied_variable_set: // varied_variable_set
      case symbol_kind::S_varied_in_reduction_variable_set: // varied_in_reduction_variable_set
      case symbol_kind::S_variable_exclusion_set: // variable_exclusion_set
      case symbol_kind::S_variable_exclusion_list: // variable_exclusion_list
        value.move< variable::set > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_varied_variable_premises: // varied_variable_premises
      case symbol_kind::S_optional_varied_in_reduction_variable_sequence: // optional_varied_in_reduction_variable_sequence
      case symbol_kind::S_varied_in_reduction_variable_conclusions: // varied_in_reduction_variable_conclusions
        value.move< varied_sequence_type > (YY_MOVE (s.value));
        break;

      case symbol_kind::S_optional_varied_variable_matrix: // optional_varied_variable_matrix
      case symbol_kind::S_varied_variable_conclusions: // varied_variable_conclusions
        value.move< varied_type > (YY_MOVE (s.value));
        break;

      default:
        break;
    }

    location = YY_MOVE (s.location);
  }

  // by_kind.
  database_parser::by_kind::by_kind () YY_NOEXCEPT
    : kind_ (symbol_kind::S_YYEMPTY)
  {}

#if 201103L <= YY_CPLUSPLUS
  database_parser::by_kind::by_kind (by_kind&& that) YY_NOEXCEPT
    : kind_ (that.kind_)
  {
    that.clear ();
  }
#endif

  database_parser::by_kind::by_kind (const by_kind& that) YY_NOEXCEPT
    : kind_ (that.kind_)
  {}

  database_parser::by_kind::by_kind (token_kind_type t) YY_NOEXCEPT
    : kind_ (yytranslate_ (t))
  {}



  void
  database_parser::by_kind::clear () YY_NOEXCEPT
  {
    kind_ = symbol_kind::S_YYEMPTY;
  }

  void
  database_parser::by_kind::move (by_kind& that)
  {
    kind_ = that.kind_;
    that.clear ();
  }

  database_parser::symbol_kind_type
  database_parser::by_kind::kind () const YY_NOEXCEPT
  {
    return kind_;
  }


  database_parser::symbol_kind_type
  database_parser::by_kind::type_get () const YY_NOEXCEPT
  {
    return this->kind ();
  }



  // by_state.
  database_parser::by_state::by_state () YY_NOEXCEPT
    : state (empty_state)
  {}

  database_parser::by_state::by_state (const by_state& that) YY_NOEXCEPT
    : state (that.state)
  {}

  void
  database_parser::by_state::clear () YY_NOEXCEPT
  {
    state = empty_state;
  }

  void
  database_parser::by_state::move (by_state& that)
  {
    state = that.state;
    that.clear ();
  }

  database_parser::by_state::by_state (state_type s) YY_NOEXCEPT
    : state (s)
  {}

  database_parser::symbol_kind_type
  database_parser::by_state::kind () const YY_NOEXCEPT
  {
    if (state == empty_state)
      return symbol_kind::S_YYEMPTY;
    else
      return YY_CAST (symbol_kind_type, yystos_[+state]);
  }

  database_parser::stack_symbol_type::stack_symbol_type ()
  {}

  database_parser::stack_symbol_type::stack_symbol_type (YY_RVREF (stack_symbol_type) that)
    : super_type (YY_MOVE (that.state), YY_MOVE (that.location))
  {
    switch (that.kind ())
    {
      case symbol_kind::S_integer_value: // "integer value"
      case symbol_kind::S_subscript_natural_number_value: // "subscript natural number value"
      case symbol_kind::S_subscript_integer_value: // "subscript integer value"
      case symbol_kind::S_superscript_natural_number_value: // "superscript natural number value"
      case symbol_kind::S_superscript_integer_value: // "superscript integer value"
      case symbol_kind::S_optional_superscript_natural_number_value: // optional_superscript_natural_number_value
        value.YY_MOVE_OR_COPY< integer > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_theorem: // theorem
      case symbol_kind::S_find_statement_item: // find_statement_item
      case symbol_kind::S_find_statement_name: // find_statement_name
      case symbol_kind::S_218_14: // @14
        value.YY_MOVE_OR_COPY< ref4<statement> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_varied_variable_premise: // varied_variable_premise
      case symbol_kind::S_varied_in_reduction_variable_conclusion: // varied_in_reduction_variable_conclusion
        value.YY_MOVE_OR_COPY< std::pair<size_type, variable::set> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_varied_variable_conclusion: // varied_variable_conclusion
        value.YY_MOVE_OR_COPY< std::pair<size_type, varied_sequence_type> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_end_theory_name: // end_theory_name
        value.YY_MOVE_OR_COPY< std::pair<std::string, bool> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_natural_number_value: // "natural number value"
        value.YY_MOVE_OR_COPY< std::pair<std::string, integer> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_theorem_head: // theorem_head
        value.YY_MOVE_OR_COPY< std::pair<theorem::type, std::string> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_result_key: // "result"
      case symbol_kind::S_plain_name: // "name"
      case symbol_kind::S_label_key: // "label"
      case symbol_kind::S_logical_not_key: // "¬"
      case symbol_kind::S_logical_and_key: // "∧"
      case symbol_kind::S_logical_or_key: // "∨"
      case symbol_kind::S_logical_and_op_key: // "⋀"
      case symbol_kind::S_logical_or_op_key: // "⋁"
      case symbol_kind::S_implies_key: // "⇒"
      case symbol_kind::S_impliedby_key: // "⇐"
      case symbol_kind::S_equivalent_key: // "⇔"
      case symbol_kind::S_natural_number_key: // "ℕ"
      case symbol_kind::S_less_key: // "<"
      case symbol_kind::S_greater_key: // ">"
      case symbol_kind::S_less_or_equal_key: // "≤"
      case symbol_kind::S_greater_or_equal_key: // "≥"
      case symbol_kind::S_not_less_key: // "≮"
      case symbol_kind::S_not_greater_key: // "≯"
      case symbol_kind::S_not_less_or_equal_key: // "≰"
      case symbol_kind::S_not_greater_or_equal_key: // "≱"
      case symbol_kind::S_equal_key: // "="
      case symbol_kind::S_not_equal_key: // "≠"
      case symbol_kind::S_divides_key: // "∣"
      case symbol_kind::S_not_divides_key: // "∤"
      case symbol_kind::S_mapsto_key: // "↦"
      case symbol_kind::S_Mapsto_key: // "⤇"
      case symbol_kind::S_factorial_key: // "!"
      case symbol_kind::S_mult_key: // "⋅"
      case symbol_kind::S_plus_key: // "+"
      case symbol_kind::S_minus_key: // "-"
      case symbol_kind::S_in_key: // "∈"
      case symbol_kind::S_not_in_key: // "∉"
      case symbol_kind::S_set_complement_key: // "∁"
      case symbol_kind::S_set_union_key: // "∪"
      case symbol_kind::S_set_intersection_key: // "∩"
      case symbol_kind::S_set_difference_key: // "∖"
      case symbol_kind::S_set_union_operator_key: // "⋃"
      case symbol_kind::S_set_intersection_operator_key: // "⋂"
      case symbol_kind::S_subset_key: // "⊆"
      case symbol_kind::S_proper_subset_key: // "⊊"
      case symbol_kind::S_superset_key: // "⊇"
      case symbol_kind::S_proper_superset_key: // "⊋"
      case symbol_kind::S_slash_key: // "/"
      case symbol_kind::S_backslash_key: // "\\"
      case symbol_kind::S_theory_name: // theory_name
      case symbol_kind::S_statement_name: // statement_name
      case symbol_kind::S_statement_label: // statement_label
      case symbol_kind::S_subproof_statement: // subproof_statement
      case symbol_kind::S_211_optional_result: // optional-result
        value.YY_MOVE_OR_COPY< std::string > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_theorem_key: // "theorem"
        value.YY_MOVE_OR_COPY< theorem::type > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_definition: // definition
      case symbol_kind::S_metaformula_definition: // metaformula_definition
      case symbol_kind::S_object_formula_definition: // object_formula_definition
      case symbol_kind::S_term_definition: // term_definition
        value.YY_MOVE_OR_COPY< val<abbreviation> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_quantized_formula: // quantized_formula
        value.YY_MOVE_OR_COPY< val<bound_formula> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_predicate_constant: // "predicate constant"
      case symbol_kind::S_atom_constant: // "atom constant"
      case symbol_kind::S_function_constant: // "function constant"
      case symbol_kind::S_term_constant: // "term constant"
        value.YY_MOVE_OR_COPY< val<constant> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_definition_labelstatement: // definition_labelstatement
        value.YY_MOVE_OR_COPY< val<definition> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metaformula_substitution: // metaformula_substitution
      case symbol_kind::S_formula_substitution: // formula_substitution
      case symbol_kind::S_term_substitution: // term_substitution
        value.YY_MOVE_OR_COPY< val<explicit_substitution> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metapredicate_constant: // "metapredicate constant"
      case symbol_kind::S_statement: // statement
      case symbol_kind::S_definition_statement: // definition_statement
      case symbol_kind::S_metaformula: // metaformula
      case symbol_kind::S_pure_metaformula: // pure_metaformula
      case symbol_kind::S_simple_metaformula: // simple_metaformula
      case symbol_kind::S_atomic_metaformula: // atomic_metaformula
      case symbol_kind::S_special_metaformula: // special_metaformula
      case symbol_kind::S_metapredicate: // metapredicate
      case symbol_kind::S_metapredicate_argument: // metapredicate_argument
      case symbol_kind::S_object_formula: // object_formula
      case symbol_kind::S_hoare_triple: // hoare_triple
      case symbol_kind::S_code_statement: // code_statement
      case symbol_kind::S_code_sequence: // code_sequence
      case symbol_kind::S_code_term: // code_term
      case symbol_kind::S_very_simple_formula: // very_simple_formula
      case symbol_kind::S_simple_formula: // simple_formula
      case symbol_kind::S_quantized_body: // quantized_body
      case symbol_kind::S_atomic_formula: // atomic_formula
      case symbol_kind::S_predicate: // predicate
      case symbol_kind::S_predicate_identifier: // predicate_identifier
      case symbol_kind::S_logic_formula: // logic_formula
      case symbol_kind::S_prefix_logic_formula: // prefix_logic_formula
      case symbol_kind::S_optional_in_term: // optional_in_term
      case symbol_kind::S_term: // term
      case symbol_kind::S_simple_term: // simple_term
      case symbol_kind::S_function_term: // function_term
      case symbol_kind::S_set_term: // set_term
      case symbol_kind::S_function_term_identifier: // function_term_identifier
        value.YY_MOVE_OR_COPY< val<formula> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_function_key: // "function"
      case symbol_kind::S_predicate_key: // "predicate"
        value.YY_MOVE_OR_COPY< val<function> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_predicate_function_application: // predicate_function_application
      case symbol_kind::S_term_function_application: // term_function_application
        value.YY_MOVE_OR_COPY< val<function_application> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_find_statement: // find_statement
        value.YY_MOVE_OR_COPY< val<level_database> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metapredicate_argument_body: // metapredicate_argument_body
      case symbol_kind::S_tuple: // tuple
      case symbol_kind::S_tuple_body: // tuple_body
      case symbol_kind::S_set_member_list: // set_member_list
        value.YY_MOVE_OR_COPY< val<sequence> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_find_statement_sequence: // find_statement_sequence
      case symbol_kind::S_find_definition_sequence: // find_definition_sequence
        value.YY_MOVE_OR_COPY< val<sequence_database> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metapredicate_function: // metapredicate_function
      case symbol_kind::S_predicate_expression: // predicate_expression
        value.YY_MOVE_OR_COPY< val<structure> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_find_statement_list: // find_statement_list
        value.YY_MOVE_OR_COPY< val<sublevel_database> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metaformula_substitution_sequence: // metaformula_substitution_sequence
      case symbol_kind::S_substitution_for_metaformula: // substitution_for_metaformula
      case symbol_kind::S_formula_substitution_sequence: // formula_substitution_sequence
      case symbol_kind::S_substitution_for_formula: // substitution_for_formula
      case symbol_kind::S_term_substitution_sequence: // term_substitution_sequence
        value.YY_MOVE_OR_COPY< val<substitution> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_postulate: // postulate
      case symbol_kind::S_conjecture: // conjecture
        value.YY_MOVE_OR_COPY< val<supposition> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metaformula_variable: // "metaformula variable"
      case symbol_kind::S_object_formula_variable: // "object formula variable"
      case symbol_kind::S_predicate_variable: // "predicate variable"
      case symbol_kind::S_atom_variable: // "atom variable"
      case symbol_kind::S_prefix_formula_variable: // "prefix formula variable"
      case symbol_kind::S_function_variable: // "function variable"
      case symbol_kind::S_object_variable: // "object variable"
      case symbol_kind::S_code_variable: // "code variable"
      case symbol_kind::S_all_variable: // "all variable"
      case symbol_kind::S_exist_variable: // "exist variable"
      case symbol_kind::S_function_map_variable: // "function map variable"
      case symbol_kind::S_is_set_variable: // "Set variable"
      case symbol_kind::S_set_variable: // "set variable"
      case symbol_kind::S_set_variable_definition: // "set variable definition"
      case symbol_kind::S_implicit_set_variable: // "implicit set variable"
      case symbol_kind::S_varied_variable: // varied_variable
      case symbol_kind::S_varied_in_reduction_variable: // varied_in_reduction_variable
      case symbol_kind::S_meta_object_free: // meta_object_free
      case symbol_kind::S_term_identifier: // term_identifier
      case symbol_kind::S_bound_variable: // bound_variable
        value.YY_MOVE_OR_COPY< val<variable> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_quantizer_declaration: // quantizer_declaration
      case symbol_kind::S_quantized_variable_list: // quantized_variable_list
      case symbol_kind::S_all_variable_list: // all_variable_list
      case symbol_kind::S_exist_variable_list: // exist_variable_list
      case symbol_kind::S_exclusion_set: // exclusion_set
      case symbol_kind::S_exclusion_list: // exclusion_list
      case symbol_kind::S_all_identifier_list: // all_identifier_list
      case symbol_kind::S_exist_identifier_list: // exist_identifier_list
      case symbol_kind::S_implicit_set_identifier_list: // implicit_set_identifier_list
        value.YY_MOVE_OR_COPY< val<variable_list> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_varied_variable_set: // varied_variable_set
      case symbol_kind::S_varied_in_reduction_variable_set: // varied_in_reduction_variable_set
      case symbol_kind::S_variable_exclusion_set: // variable_exclusion_set
      case symbol_kind::S_variable_exclusion_list: // variable_exclusion_list
        value.YY_MOVE_OR_COPY< variable::set > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_varied_variable_premises: // varied_variable_premises
      case symbol_kind::S_optional_varied_in_reduction_variable_sequence: // optional_varied_in_reduction_variable_sequence
      case symbol_kind::S_varied_in_reduction_variable_conclusions: // varied_in_reduction_variable_conclusions
        value.YY_MOVE_OR_COPY< varied_sequence_type > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_optional_varied_variable_matrix: // optional_varied_variable_matrix
      case symbol_kind::S_varied_variable_conclusions: // varied_variable_conclusions
        value.YY_MOVE_OR_COPY< varied_type > (YY_MOVE (that.value));
        break;

      default:
        break;
    }

#if 201103L <= YY_CPLUSPLUS
    // that is emptied.
    that.state = empty_state;
#endif
  }

  database_parser::stack_symbol_type::stack_symbol_type (state_type s, YY_MOVE_REF (symbol_type) that)
    : super_type (s, YY_MOVE (that.location))
  {
    switch (that.kind ())
    {
      case symbol_kind::S_integer_value: // "integer value"
      case symbol_kind::S_subscript_natural_number_value: // "subscript natural number value"
      case symbol_kind::S_subscript_integer_value: // "subscript integer value"
      case symbol_kind::S_superscript_natural_number_value: // "superscript natural number value"
      case symbol_kind::S_superscript_integer_value: // "superscript integer value"
      case symbol_kind::S_optional_superscript_natural_number_value: // optional_superscript_natural_number_value
        value.move< integer > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_theorem: // theorem
      case symbol_kind::S_find_statement_item: // find_statement_item
      case symbol_kind::S_find_statement_name: // find_statement_name
      case symbol_kind::S_218_14: // @14
        value.move< ref4<statement> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_varied_variable_premise: // varied_variable_premise
      case symbol_kind::S_varied_in_reduction_variable_conclusion: // varied_in_reduction_variable_conclusion
        value.move< std::pair<size_type, variable::set> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_varied_variable_conclusion: // varied_variable_conclusion
        value.move< std::pair<size_type, varied_sequence_type> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_end_theory_name: // end_theory_name
        value.move< std::pair<std::string, bool> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_natural_number_value: // "natural number value"
        value.move< std::pair<std::string, integer> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_theorem_head: // theorem_head
        value.move< std::pair<theorem::type, std::string> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_result_key: // "result"
      case symbol_kind::S_plain_name: // "name"
      case symbol_kind::S_label_key: // "label"
      case symbol_kind::S_logical_not_key: // "¬"
      case symbol_kind::S_logical_and_key: // "∧"
      case symbol_kind::S_logical_or_key: // "∨"
      case symbol_kind::S_logical_and_op_key: // "⋀"
      case symbol_kind::S_logical_or_op_key: // "⋁"
      case symbol_kind::S_implies_key: // "⇒"
      case symbol_kind::S_impliedby_key: // "⇐"
      case symbol_kind::S_equivalent_key: // "⇔"
      case symbol_kind::S_natural_number_key: // "ℕ"
      case symbol_kind::S_less_key: // "<"
      case symbol_kind::S_greater_key: // ">"
      case symbol_kind::S_less_or_equal_key: // "≤"
      case symbol_kind::S_greater_or_equal_key: // "≥"
      case symbol_kind::S_not_less_key: // "≮"
      case symbol_kind::S_not_greater_key: // "≯"
      case symbol_kind::S_not_less_or_equal_key: // "≰"
      case symbol_kind::S_not_greater_or_equal_key: // "≱"
      case symbol_kind::S_equal_key: // "="
      case symbol_kind::S_not_equal_key: // "≠"
      case symbol_kind::S_divides_key: // "∣"
      case symbol_kind::S_not_divides_key: // "∤"
      case symbol_kind::S_mapsto_key: // "↦"
      case symbol_kind::S_Mapsto_key: // "⤇"
      case symbol_kind::S_factorial_key: // "!"
      case symbol_kind::S_mult_key: // "⋅"
      case symbol_kind::S_plus_key: // "+"
      case symbol_kind::S_minus_key: // "-"
      case symbol_kind::S_in_key: // "∈"
      case symbol_kind::S_not_in_key: // "∉"
      case symbol_kind::S_set_complement_key: // "∁"
      case symbol_kind::S_set_union_key: // "∪"
      case symbol_kind::S_set_intersection_key: // "∩"
      case symbol_kind::S_set_difference_key: // "∖"
      case symbol_kind::S_set_union_operator_key: // "⋃"
      case symbol_kind::S_set_intersection_operator_key: // "⋂"
      case symbol_kind::S_subset_key: // "⊆"
      case symbol_kind::S_proper_subset_key: // "⊊"
      case symbol_kind::S_superset_key: // "⊇"
      case symbol_kind::S_proper_superset_key: // "⊋"
      case symbol_kind::S_slash_key: // "/"
      case symbol_kind::S_backslash_key: // "\\"
      case symbol_kind::S_theory_name: // theory_name
      case symbol_kind::S_statement_name: // statement_name
      case symbol_kind::S_statement_label: // statement_label
      case symbol_kind::S_subproof_statement: // subproof_statement
      case symbol_kind::S_211_optional_result: // optional-result
        value.move< std::string > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_theorem_key: // "theorem"
        value.move< theorem::type > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_definition: // definition
      case symbol_kind::S_metaformula_definition: // metaformula_definition
      case symbol_kind::S_object_formula_definition: // object_formula_definition
      case symbol_kind::S_term_definition: // term_definition
        value.move< val<abbreviation> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_quantized_formula: // quantized_formula
        value.move< val<bound_formula> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_predicate_constant: // "predicate constant"
      case symbol_kind::S_atom_constant: // "atom constant"
      case symbol_kind::S_function_constant: // "function constant"
      case symbol_kind::S_term_constant: // "term constant"
        value.move< val<constant> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_definition_labelstatement: // definition_labelstatement
        value.move< val<definition> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metaformula_substitution: // metaformula_substitution
      case symbol_kind::S_formula_substitution: // formula_substitution
      case symbol_kind::S_term_substitution: // term_substitution
        value.move< val<explicit_substitution> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metapredicate_constant: // "metapredicate constant"
      case symbol_kind::S_statement: // statement
      case symbol_kind::S_definition_statement: // definition_statement
      case symbol_kind::S_metaformula: // metaformula
      case symbol_kind::S_pure_metaformula: // pure_metaformula
      case symbol_kind::S_simple_metaformula: // simple_metaformula
      case symbol_kind::S_atomic_metaformula: // atomic_metaformula
      case symbol_kind::S_special_metaformula: // special_metaformula
      case symbol_kind::S_metapredicate: // metapredicate
      case symbol_kind::S_metapredicate_argument: // metapredicate_argument
      case symbol_kind::S_object_formula: // object_formula
      case symbol_kind::S_hoare_triple: // hoare_triple
      case symbol_kind::S_code_statement: // code_statement
      case symbol_kind::S_code_sequence: // code_sequence
      case symbol_kind::S_code_term: // code_term
      case symbol_kind::S_very_simple_formula: // very_simple_formula
      case symbol_kind::S_simple_formula: // simple_formula
      case symbol_kind::S_quantized_body: // quantized_body
      case symbol_kind::S_atomic_formula: // atomic_formula
      case symbol_kind::S_predicate: // predicate
      case symbol_kind::S_predicate_identifier: // predicate_identifier
      case symbol_kind::S_logic_formula: // logic_formula
      case symbol_kind::S_prefix_logic_formula: // prefix_logic_formula
      case symbol_kind::S_optional_in_term: // optional_in_term
      case symbol_kind::S_term: // term
      case symbol_kind::S_simple_term: // simple_term
      case symbol_kind::S_function_term: // function_term
      case symbol_kind::S_set_term: // set_term
      case symbol_kind::S_function_term_identifier: // function_term_identifier
        value.move< val<formula> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_function_key: // "function"
      case symbol_kind::S_predicate_key: // "predicate"
        value.move< val<function> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_predicate_function_application: // predicate_function_application
      case symbol_kind::S_term_function_application: // term_function_application
        value.move< val<function_application> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_find_statement: // find_statement
        value.move< val<level_database> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metapredicate_argument_body: // metapredicate_argument_body
      case symbol_kind::S_tuple: // tuple
      case symbol_kind::S_tuple_body: // tuple_body
      case symbol_kind::S_set_member_list: // set_member_list
        value.move< val<sequence> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_find_statement_sequence: // find_statement_sequence
      case symbol_kind::S_find_definition_sequence: // find_definition_sequence
        value.move< val<sequence_database> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metapredicate_function: // metapredicate_function
      case symbol_kind::S_predicate_expression: // predicate_expression
        value.move< val<structure> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_find_statement_list: // find_statement_list
        value.move< val<sublevel_database> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metaformula_substitution_sequence: // metaformula_substitution_sequence
      case symbol_kind::S_substitution_for_metaformula: // substitution_for_metaformula
      case symbol_kind::S_formula_substitution_sequence: // formula_substitution_sequence
      case symbol_kind::S_substitution_for_formula: // substitution_for_formula
      case symbol_kind::S_term_substitution_sequence: // term_substitution_sequence
        value.move< val<substitution> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_postulate: // postulate
      case symbol_kind::S_conjecture: // conjecture
        value.move< val<supposition> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_metaformula_variable: // "metaformula variable"
      case symbol_kind::S_object_formula_variable: // "object formula variable"
      case symbol_kind::S_predicate_variable: // "predicate variable"
      case symbol_kind::S_atom_variable: // "atom variable"
      case symbol_kind::S_prefix_formula_variable: // "prefix formula variable"
      case symbol_kind::S_function_variable: // "function variable"
      case symbol_kind::S_object_variable: // "object variable"
      case symbol_kind::S_code_variable: // "code variable"
      case symbol_kind::S_all_variable: // "all variable"
      case symbol_kind::S_exist_variable: // "exist variable"
      case symbol_kind::S_function_map_variable: // "function map variable"
      case symbol_kind::S_is_set_variable: // "Set variable"
      case symbol_kind::S_set_variable: // "set variable"
      case symbol_kind::S_set_variable_definition: // "set variable definition"
      case symbol_kind::S_implicit_set_variable: // "implicit set variable"
      case symbol_kind::S_varied_variable: // varied_variable
      case symbol_kind::S_varied_in_reduction_variable: // varied_in_reduction_variable
      case symbol_kind::S_meta_object_free: // meta_object_free
      case symbol_kind::S_term_identifier: // term_identifier
      case symbol_kind::S_bound_variable: // bound_variable
        value.move< val<variable> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_quantizer_declaration: // quantizer_declaration
      case symbol_kind::S_quantized_variable_list: // quantized_variable_list
      case symbol_kind::S_all_variable_list: // all_variable_list
      case symbol_kind::S_exist_variable_list: // exist_variable_list
      case symbol_kind::S_exclusion_set: // exclusion_set
      case symbol_kind::S_exclusion_list: // exclusion_list
      case symbol_kind::S_all_identifier_list: // all_identifier_list
      case symbol_kind::S_exist_identifier_list: // exist_identifier_list
      case symbol_kind::S_implicit_set_identifier_list: // implicit_set_identifier_list
        value.move< val<variable_list> > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_varied_variable_set: // varied_variable_set
      case symbol_kind::S_varied_in_reduction_variable_set: // varied_in_reduction_variable_set
      case symbol_kind::S_variable_exclusion_set: // variable_exclusion_set
      case symbol_kind::S_variable_exclusion_list: // variable_exclusion_list
        value.move< variable::set > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_varied_variable_premises: // varied_variable_premises
      case symbol_kind::S_optional_varied_in_reduction_variable_sequence: // optional_varied_in_reduction_variable_sequence
      case symbol_kind::S_varied_in_reduction_variable_conclusions: // varied_in_reduction_variable_conclusions
        value.move< varied_sequence_type > (YY_MOVE (that.value));
        break;

      case symbol_kind::S_optional_varied_variable_matrix: // optional_varied_variable_matrix
      case symbol_kind::S_varied_variable_conclusions: // varied_variable_conclusions
        value.move< varied_type > (YY_MOVE (that.value));
        break;

      default:
        break;
    }

    // that is emptied.
    that.kind_ = symbol_kind::S_YYEMPTY;
  }

#if YY_CPLUSPLUS < 201103L
  database_parser::stack_symbol_type&
  database_parser::stack_symbol_type::operator= (const stack_symbol_type& that)
  {
    state = that.state;
    switch (that.kind ())
    {
      case symbol_kind::S_integer_value: // "integer value"
      case symbol_kind::S_subscript_natural_number_value: // "subscript natural number value"
      case symbol_kind::S_subscript_integer_value: // "subscript integer value"
      case symbol_kind::S_superscript_natural_number_value: // "superscript natural number value"
      case symbol_kind::S_superscript_integer_value: // "superscript integer value"
      case symbol_kind::S_optional_superscript_natural_number_value: // optional_superscript_natural_number_value
        value.copy< integer > (that.value);
        break;

      case symbol_kind::S_theorem: // theorem
      case symbol_kind::S_find_statement_item: // find_statement_item
      case symbol_kind::S_find_statement_name: // find_statement_name
      case symbol_kind::S_218_14: // @14
        value.copy< ref4<statement> > (that.value);
        break;

      case symbol_kind::S_varied_variable_premise: // varied_variable_premise
      case symbol_kind::S_varied_in_reduction_variable_conclusion: // varied_in_reduction_variable_conclusion
        value.copy< std::pair<size_type, variable::set> > (that.value);
        break;

      case symbol_kind::S_varied_variable_conclusion: // varied_variable_conclusion
        value.copy< std::pair<size_type, varied_sequence_type> > (that.value);
        break;

      case symbol_kind::S_end_theory_name: // end_theory_name
        value.copy< std::pair<std::string, bool> > (that.value);
        break;

      case symbol_kind::S_natural_number_value: // "natural number value"
        value.copy< std::pair<std::string, integer> > (that.value);
        break;

      case symbol_kind::S_theorem_head: // theorem_head
        value.copy< std::pair<theorem::type, std::string> > (that.value);
        break;

      case symbol_kind::S_result_key: // "result"
      case symbol_kind::S_plain_name: // "name"
      case symbol_kind::S_label_key: // "label"
      case symbol_kind::S_logical_not_key: // "¬"
      case symbol_kind::S_logical_and_key: // "∧"
      case symbol_kind::S_logical_or_key: // "∨"
      case symbol_kind::S_logical_and_op_key: // "⋀"
      case symbol_kind::S_logical_or_op_key: // "⋁"
      case symbol_kind::S_implies_key: // "⇒"
      case symbol_kind::S_impliedby_key: // "⇐"
      case symbol_kind::S_equivalent_key: // "⇔"
      case symbol_kind::S_natural_number_key: // "ℕ"
      case symbol_kind::S_less_key: // "<"
      case symbol_kind::S_greater_key: // ">"
      case symbol_kind::S_less_or_equal_key: // "≤"
      case symbol_kind::S_greater_or_equal_key: // "≥"
      case symbol_kind::S_not_less_key: // "≮"
      case symbol_kind::S_not_greater_key: // "≯"
      case symbol_kind::S_not_less_or_equal_key: // "≰"
      case symbol_kind::S_not_greater_or_equal_key: // "≱"
      case symbol_kind::S_equal_key: // "="
      case symbol_kind::S_not_equal_key: // "≠"
      case symbol_kind::S_divides_key: // "∣"
      case symbol_kind::S_not_divides_key: // "∤"
      case symbol_kind::S_mapsto_key: // "↦"
      case symbol_kind::S_Mapsto_key: // "⤇"
      case symbol_kind::S_factorial_key: // "!"
      case symbol_kind::S_mult_key: // "⋅"
      case symbol_kind::S_plus_key: // "+"
      case symbol_kind::S_minus_key: // "-"
      case symbol_kind::S_in_key: // "∈"
      case symbol_kind::S_not_in_key: // "∉"
      case symbol_kind::S_set_complement_key: // "∁"
      case symbol_kind::S_set_union_key: // "∪"
      case symbol_kind::S_set_intersection_key: // "∩"
      case symbol_kind::S_set_difference_key: // "∖"
      case symbol_kind::S_set_union_operator_key: // "⋃"
      case symbol_kind::S_set_intersection_operator_key: // "⋂"
      case symbol_kind::S_subset_key: // "⊆"
      case symbol_kind::S_proper_subset_key: // "⊊"
      case symbol_kind::S_superset_key: // "⊇"
      case symbol_kind::S_proper_superset_key: // "⊋"
      case symbol_kind::S_slash_key: // "/"
      case symbol_kind::S_backslash_key: // "\\"
      case symbol_kind::S_theory_name: // theory_name
      case symbol_kind::S_statement_name: // statement_name
      case symbol_kind::S_statement_label: // statement_label
      case symbol_kind::S_subproof_statement: // subproof_statement
      case symbol_kind::S_211_optional_result: // optional-result
        value.copy< std::string > (that.value);
        break;

      case symbol_kind::S_theorem_key: // "theorem"
        value.copy< theorem::type > (that.value);
        break;

      case symbol_kind::S_definition: // definition
      case symbol_kind::S_metaformula_definition: // metaformula_definition
      case symbol_kind::S_object_formula_definition: // object_formula_definition
      case symbol_kind::S_term_definition: // term_definition
        value.copy< val<abbreviation> > (that.value);
        break;

      case symbol_kind::S_quantized_formula: // quantized_formula
        value.copy< val<bound_formula> > (that.value);
        break;

      case symbol_kind::S_predicate_constant: // "predicate constant"
      case symbol_kind::S_atom_constant: // "atom constant"
      case symbol_kind::S_function_constant: // "function constant"
      case symbol_kind::S_term_constant: // "term constant"
        value.copy< val<constant> > (that.value);
        break;

      case symbol_kind::S_definition_labelstatement: // definition_labelstatement
        value.copy< val<definition> > (that.value);
        break;

      case symbol_kind::S_metaformula_substitution: // metaformula_substitution
      case symbol_kind::S_formula_substitution: // formula_substitution
      case symbol_kind::S_term_substitution: // term_substitution
        value.copy< val<explicit_substitution> > (that.value);
        break;

      case symbol_kind::S_metapredicate_constant: // "metapredicate constant"
      case symbol_kind::S_statement: // statement
      case symbol_kind::S_definition_statement: // definition_statement
      case symbol_kind::S_metaformula: // metaformula
      case symbol_kind::S_pure_metaformula: // pure_metaformula
      case symbol_kind::S_simple_metaformula: // simple_metaformula
      case symbol_kind::S_atomic_metaformula: // atomic_metaformula
      case symbol_kind::S_special_metaformula: // special_metaformula
      case symbol_kind::S_metapredicate: // metapredicate
      case symbol_kind::S_metapredicate_argument: // metapredicate_argument
      case symbol_kind::S_object_formula: // object_formula
      case symbol_kind::S_hoare_triple: // hoare_triple
      case symbol_kind::S_code_statement: // code_statement
      case symbol_kind::S_code_sequence: // code_sequence
      case symbol_kind::S_code_term: // code_term
      case symbol_kind::S_very_simple_formula: // very_simple_formula
      case symbol_kind::S_simple_formula: // simple_formula
      case symbol_kind::S_quantized_body: // quantized_body
      case symbol_kind::S_atomic_formula: // atomic_formula
      case symbol_kind::S_predicate: // predicate
      case symbol_kind::S_predicate_identifier: // predicate_identifier
      case symbol_kind::S_logic_formula: // logic_formula
      case symbol_kind::S_prefix_logic_formula: // prefix_logic_formula
      case symbol_kind::S_optional_in_term: // optional_in_term
      case symbol_kind::S_term: // term
      case symbol_kind::S_simple_term: // simple_term
      case symbol_kind::S_function_term: // function_term
      case symbol_kind::S_set_term: // set_term
      case symbol_kind::S_function_term_identifier: // function_term_identifier
        value.copy< val<formula> > (that.value);
        break;

      case symbol_kind::S_function_key: // "function"
      case symbol_kind::S_predicate_key: // "predicate"
        value.copy< val<function> > (that.value);
        break;

      case symbol_kind::S_predicate_function_application: // predicate_function_application
      case symbol_kind::S_term_function_application: // term_function_application
        value.copy< val<function_application> > (that.value);
        break;

      case symbol_kind::S_find_statement: // find_statement
        value.copy< val<level_database> > (that.value);
        break;

      case symbol_kind::S_metapredicate_argument_body: // metapredicate_argument_body
      case symbol_kind::S_tuple: // tuple
      case symbol_kind::S_tuple_body: // tuple_body
      case symbol_kind::S_set_member_list: // set_member_list
        value.copy< val<sequence> > (that.value);
        break;

      case symbol_kind::S_find_statement_sequence: // find_statement_sequence
      case symbol_kind::S_find_definition_sequence: // find_definition_sequence
        value.copy< val<sequence_database> > (that.value);
        break;

      case symbol_kind::S_metapredicate_function: // metapredicate_function
      case symbol_kind::S_predicate_expression: // predicate_expression
        value.copy< val<structure> > (that.value);
        break;

      case symbol_kind::S_find_statement_list: // find_statement_list
        value.copy< val<sublevel_database> > (that.value);
        break;

      case symbol_kind::S_metaformula_substitution_sequence: // metaformula_substitution_sequence
      case symbol_kind::S_substitution_for_metaformula: // substitution_for_metaformula
      case symbol_kind::S_formula_substitution_sequence: // formula_substitution_sequence
      case symbol_kind::S_substitution_for_formula: // substitution_for_formula
      case symbol_kind::S_term_substitution_sequence: // term_substitution_sequence
        value.copy< val<substitution> > (that.value);
        break;

      case symbol_kind::S_postulate: // postulate
      case symbol_kind::S_conjecture: // conjecture
        value.copy< val<supposition> > (that.value);
        break;

      case symbol_kind::S_metaformula_variable: // "metaformula variable"
      case symbol_kind::S_object_formula_variable: // "object formula variable"
      case symbol_kind::S_predicate_variable: // "predicate variable"
      case symbol_kind::S_atom_variable: // "atom variable"
      case symbol_kind::S_prefix_formula_variable: // "prefix formula variable"
      case symbol_kind::S_function_variable: // "function variable"
      case symbol_kind::S_object_variable: // "object variable"
      case symbol_kind::S_code_variable: // "code variable"
      case symbol_kind::S_all_variable: // "all variable"
      case symbol_kind::S_exist_variable: // "exist variable"
      case symbol_kind::S_function_map_variable: // "function map variable"
      case symbol_kind::S_is_set_variable: // "Set variable"
      case symbol_kind::S_set_variable: // "set variable"
      case symbol_kind::S_set_variable_definition: // "set variable definition"
      case symbol_kind::S_implicit_set_variable: // "implicit set variable"
      case symbol_kind::S_varied_variable: // varied_variable
      case symbol_kind::S_varied_in_reduction_variable: // varied_in_reduction_variable
      case symbol_kind::S_meta_object_free: // meta_object_free
      case symbol_kind::S_term_identifier: // term_identifier
      case symbol_kind::S_bound_variable: // bound_variable
        value.copy< val<variable> > (that.value);
        break;

      case symbol_kind::S_quantizer_declaration: // quantizer_declaration
      case symbol_kind::S_quantized_variable_list: // quantized_variable_list
      case symbol_kind::S_all_variable_list: // all_variable_list
      case symbol_kind::S_exist_variable_list: // exist_variable_list
      case symbol_kind::S_exclusion_set: // exclusion_set
      case symbol_kind::S_exclusion_list: // exclusion_list
      case symbol_kind::S_all_identifier_list: // all_identifier_list
      case symbol_kind::S_exist_identifier_list: // exist_identifier_list
      case symbol_kind::S_implicit_set_identifier_list: // implicit_set_identifier_list
        value.copy< val<variable_list> > (that.value);
        break;

      case symbol_kind::S_varied_variable_set: // varied_variable_set
      case symbol_kind::S_varied_in_reduction_variable_set: // varied_in_reduction_variable_set
      case symbol_kind::S_variable_exclusion_set: // variable_exclusion_set
      case symbol_kind::S_variable_exclusion_list: // variable_exclusion_list
        value.copy< variable::set > (that.value);
        break;

      case symbol_kind::S_varied_variable_premises: // varied_variable_premises
      case symbol_kind::S_optional_varied_in_reduction_variable_sequence: // optional_varied_in_reduction_variable_sequence
      case symbol_kind::S_varied_in_reduction_variable_conclusions: // varied_in_reduction_variable_conclusions
        value.copy< varied_sequence_type > (that.value);
        break;

      case symbol_kind::S_optional_varied_variable_matrix: // optional_varied_variable_matrix
      case symbol_kind::S_varied_variable_conclusions: // varied_variable_conclusions
        value.copy< varied_type > (that.value);
        break;

      default:
        break;
    }

    location = that.location;
    return *this;
  }

  database_parser::stack_symbol_type&
  database_parser::stack_symbol_type::operator= (stack_symbol_type& that)
  {
    state = that.state;
    switch (that.kind ())
    {
      case symbol_kind::S_integer_value: // "integer value"
      case symbol_kind::S_subscript_natural_number_value: // "subscript natural number value"
      case symbol_kind::S_subscript_integer_value: // "subscript integer value"
      case symbol_kind::S_superscript_natural_number_value: // "superscript natural number value"
      case symbol_kind::S_superscript_integer_value: // "superscript integer value"
      case symbol_kind::S_optional_superscript_natural_number_value: // optional_superscript_natural_number_value
        value.move< integer > (that.value);
        break;

      case symbol_kind::S_theorem: // theorem
      case symbol_kind::S_find_statement_item: // find_statement_item
      case symbol_kind::S_find_statement_name: // find_statement_name
      case symbol_kind::S_218_14: // @14
        value.move< ref4<statement> > (that.value);
        break;

      case symbol_kind::S_varied_variable_premise: // varied_variable_premise
      case symbol_kind::S_varied_in_reduction_variable_conclusion: // varied_in_reduction_variable_conclusion
        value.move< std::pair<size_type, variable::set> > (that.value);
        break;

      case symbol_kind::S_varied_variable_conclusion: // varied_variable_conclusion
        value.move< std::pair<size_type, varied_sequence_type> > (that.value);
        break;

      case symbol_kind::S_end_theory_name: // end_theory_name
        value.move< std::pair<std::string, bool> > (that.value);
        break;

      case symbol_kind::S_natural_number_value: // "natural number value"
        value.move< std::pair<std::string, integer> > (that.value);
        break;

      case symbol_kind::S_theorem_head: // theorem_head
        value.move< std::pair<theorem::type, std::string> > (that.value);
        break;

      case symbol_kind::S_result_key: // "result"
      case symbol_kind::S_plain_name: // "name"
      case symbol_kind::S_label_key: // "label"
      case symbol_kind::S_logical_not_key: // "¬"
      case symbol_kind::S_logical_and_key: // "∧"
      case symbol_kind::S_logical_or_key: // "∨"
      case symbol_kind::S_logical_and_op_key: // "⋀"
      case symbol_kind::S_logical_or_op_key: // "⋁"
      case symbol_kind::S_implies_key: // "⇒"
      case symbol_kind::S_impliedby_key: // "⇐"
      case symbol_kind::S_equivalent_key: // "⇔"
      case symbol_kind::S_natural_number_key: // "ℕ"
      case symbol_kind::S_less_key: // "<"
      case symbol_kind::S_greater_key: // ">"
      case symbol_kind::S_less_or_equal_key: // "≤"
      case symbol_kind::S_greater_or_equal_key: // "≥"
      case symbol_kind::S_not_less_key: // "≮"
      case symbol_kind::S_not_greater_key: // "≯"
      case symbol_kind::S_not_less_or_equal_key: // "≰"
      case symbol_kind::S_not_greater_or_equal_key: // "≱"
      case symbol_kind::S_equal_key: // "="
      case symbol_kind::S_not_equal_key: // "≠"
      case symbol_kind::S_divides_key: // "∣"
      case symbol_kind::S_not_divides_key: // "∤"
      case symbol_kind::S_mapsto_key: // "↦"
      case symbol_kind::S_Mapsto_key: // "⤇"
      case symbol_kind::S_factorial_key: // "!"
      case symbol_kind::S_mult_key: // "⋅"
      case symbol_kind::S_plus_key: // "+"
      case symbol_kind::S_minus_key: // "-"
      case symbol_kind::S_in_key: // "∈"
      case symbol_kind::S_not_in_key: // "∉"
      case symbol_kind::S_set_complement_key: // "∁"
      case symbol_kind::S_set_union_key: // "∪"
      case symbol_kind::S_set_intersection_key: // "∩"
      case symbol_kind::S_set_difference_key: // "∖"
      case symbol_kind::S_set_union_operator_key: // "⋃"
      case symbol_kind::S_set_intersection_operator_key: // "⋂"
      case symbol_kind::S_subset_key: // "⊆"
      case symbol_kind::S_proper_subset_key: // "⊊"
      case symbol_kind::S_superset_key: // "⊇"
      case symbol_kind::S_proper_superset_key: // "⊋"
      case symbol_kind::S_slash_key: // "/"
      case symbol_kind::S_backslash_key: // "\\"
      case symbol_kind::S_theory_name: // theory_name
      case symbol_kind::S_statement_name: // statement_name
      case symbol_kind::S_statement_label: // statement_label
      case symbol_kind::S_subproof_statement: // subproof_statement
      case symbol_kind::S_211_optional_result: // optional-result
        value.move< std::string > (that.value);
        break;

      case symbol_kind::S_theorem_key: // "theorem"
        value.move< theorem::type > (that.value);
        break;

      case symbol_kind::S_definition: // definition
      case symbol_kind::S_metaformula_definition: // metaformula_definition
      case symbol_kind::S_object_formula_definition: // object_formula_definition
      case symbol_kind::S_term_definition: // term_definition
        value.move< val<abbreviation> > (that.value);
        break;

      case symbol_kind::S_quantized_formula: // quantized_formula
        value.move< val<bound_formula> > (that.value);
        break;

      case symbol_kind::S_predicate_constant: // "predicate constant"
      case symbol_kind::S_atom_constant: // "atom constant"
      case symbol_kind::S_function_constant: // "function constant"
      case symbol_kind::S_term_constant: // "term constant"
        value.move< val<constant> > (that.value);
        break;

      case symbol_kind::S_definition_labelstatement: // definition_labelstatement
        value.move< val<definition> > (that.value);
        break;

      case symbol_kind::S_metaformula_substitution: // metaformula_substitution
      case symbol_kind::S_formula_substitution: // formula_substitution
      case symbol_kind::S_term_substitution: // term_substitution
        value.move< val<explicit_substitution> > (that.value);
        break;

      case symbol_kind::S_metapredicate_constant: // "metapredicate constant"
      case symbol_kind::S_statement: // statement
      case symbol_kind::S_definition_statement: // definition_statement
      case symbol_kind::S_metaformula: // metaformula
      case symbol_kind::S_pure_metaformula: // pure_metaformula
      case symbol_kind::S_simple_metaformula: // simple_metaformula
      case symbol_kind::S_atomic_metaformula: // atomic_metaformula
      case symbol_kind::S_special_metaformula: // special_metaformula
      case symbol_kind::S_metapredicate: // metapredicate
      case symbol_kind::S_metapredicate_argument: // metapredicate_argument
      case symbol_kind::S_object_formula: // object_formula
      case symbol_kind::S_hoare_triple: // hoare_triple
      case symbol_kind::S_code_statement: // code_statement
      case symbol_kind::S_code_sequence: // code_sequence
      case symbol_kind::S_code_term: // code_term
      case symbol_kind::S_very_simple_formula: // very_simple_formula
      case symbol_kind::S_simple_formula: // simple_formula
      case symbol_kind::S_quantized_body: // quantized_body
      case symbol_kind::S_atomic_formula: // atomic_formula
      case symbol_kind::S_predicate: // predicate
      case symbol_kind::S_predicate_identifier: // predicate_identifier
      case symbol_kind::S_logic_formula: // logic_formula
      case symbol_kind::S_prefix_logic_formula: // prefix_logic_formula
      case symbol_kind::S_optional_in_term: // optional_in_term
      case symbol_kind::S_term: // term
      case symbol_kind::S_simple_term: // simple_term
      case symbol_kind::S_function_term: // function_term
      case symbol_kind::S_set_term: // set_term
      case symbol_kind::S_function_term_identifier: // function_term_identifier
        value.move< val<formula> > (that.value);
        break;

      case symbol_kind::S_function_key: // "function"
      case symbol_kind::S_predicate_key: // "predicate"
        value.move< val<function> > (that.value);
        break;

      case symbol_kind::S_predicate_function_application: // predicate_function_application
      case symbol_kind::S_term_function_application: // term_function_application
        value.move< val<function_application> > (that.value);
        break;

      case symbol_kind::S_find_statement: // find_statement
        value.move< val<level_database> > (that.value);
        break;

      case symbol_kind::S_metapredicate_argument_body: // metapredicate_argument_body
      case symbol_kind::S_tuple: // tuple
      case symbol_kind::S_tuple_body: // tuple_body
      case symbol_kind::S_set_member_list: // set_member_list
        value.move< val<sequence> > (that.value);
        break;

      case symbol_kind::S_find_statement_sequence: // find_statement_sequence
      case symbol_kind::S_find_definition_sequence: // find_definition_sequence
        value.move< val<sequence_database> > (that.value);
        break;

      case symbol_kind::S_metapredicate_function: // metapredicate_function
      case symbol_kind::S_predicate_expression: // predicate_expression
        value.move< val<structure> > (that.value);
        break;

      case symbol_kind::S_find_statement_list: // find_statement_list
        value.move< val<sublevel_database> > (that.value);
        break;

      case symbol_kind::S_metaformula_substitution_sequence: // metaformula_substitution_sequence
      case symbol_kind::S_substitution_for_metaformula: // substitution_for_metaformula
      case symbol_kind::S_formula_substitution_sequence: // formula_substitution_sequence
      case symbol_kind::S_substitution_for_formula: // substitution_for_formula
      case symbol_kind::S_term_substitution_sequence: // term_substitution_sequence
        value.move< val<substitution> > (that.value);
        break;

      case symbol_kind::S_postulate: // postulate
      case symbol_kind::S_conjecture: // conjecture
        value.move< val<supposition> > (that.value);
        break;

      case symbol_kind::S_metaformula_variable: // "metaformula variable"
      case symbol_kind::S_object_formula_variable: // "object formula variable"
      case symbol_kind::S_predicate_variable: // "predicate variable"
      case symbol_kind::S_atom_variable: // "atom variable"
      case symbol_kind::S_prefix_formula_variable: // "prefix formula variable"
      case symbol_kind::S_function_variable: // "function variable"
      case symbol_kind::S_object_variable: // "object variable"
      case symbol_kind::S_code_variable: // "code variable"
      case symbol_kind::S_all_variable: // "all variable"
      case symbol_kind::S_exist_variable: // "exist variable"
      case symbol_kind::S_function_map_variable: // "function map variable"
      case symbol_kind::S_is_set_variable: // "Set variable"
      case symbol_kind::S_set_variable: // "set variable"
      case symbol_kind::S_set_variable_definition: // "set variable definition"
      case symbol_kind::S_implicit_set_variable: // "implicit set variable"
      case symbol_kind::S_varied_variable: // varied_variable
      case symbol_kind::S_varied_in_reduction_variable: // varied_in_reduction_variable
      case symbol_kind::S_meta_object_free: // meta_object_free
      case symbol_kind::S_term_identifier: // term_identifier
      case symbol_kind::S_bound_variable: // bound_variable
        value.move< val<variable> > (that.value);
        break;

      case symbol_kind::S_quantizer_declaration: // quantizer_declaration
      case symbol_kind::S_quantized_variable_list: // quantized_variable_list
      case symbol_kind::S_all_variable_list: // all_variable_list
      case symbol_kind::S_exist_variable_list: // exist_variable_list
      case symbol_kind::S_exclusion_set: // exclusion_set
      case symbol_kind::S_exclusion_list: // exclusion_list
      case symbol_kind::S_all_identifier_list: // all_identifier_list
      case symbol_kind::S_exist_identifier_list: // exist_identifier_list
      case symbol_kind::S_implicit_set_identifier_list: // implicit_set_identifier_list
        value.move< val<variable_list> > (that.value);
        break;

      case symbol_kind::S_varied_variable_set: // varied_variable_set
      case symbol_kind::S_varied_in_reduction_variable_set: // varied_in_reduction_variable_set
      case symbol_kind::S_variable_exclusion_set: // variable_exclusion_set
      case symbol_kind::S_variable_exclusion_list: // variable_exclusion_list
        value.move< variable::set > (that.value);
        break;

      case symbol_kind::S_varied_variable_premises: // varied_variable_premises
      case symbol_kind::S_optional_varied_in_reduction_variable_sequence: // optional_varied_in_reduction_variable_sequence
      case symbol_kind::S_varied_in_reduction_variable_conclusions: // varied_in_reduction_variable_conclusions
        value.move< varied_sequence_type > (that.value);
        break;

      case symbol_kind::S_optional_varied_variable_matrix: // optional_varied_variable_matrix
      case symbol_kind::S_varied_variable_conclusions: // varied_variable_conclusions
        value.move< varied_type > (that.value);
        break;

      default:
        break;
    }

    location = that.location;
    // that is emptied.
    that.state = empty_state;
    return *this;
  }
#endif

  template <typename Base>
  void
  database_parser::yy_destroy_ (const char* yymsg, basic_symbol<Base>& yysym) const
  {
    if (yymsg)
      YY_SYMBOL_PRINT (yymsg, yysym);
  }

#if MLIDEBUG
  template <typename Base>
  void
  database_parser::yy_print_ (std::ostream& yyo, const basic_symbol<Base>& yysym) const
  {
    std::ostream& yyoutput = yyo;
    YY_USE (yyoutput);
    if (yysym.empty ())
      yyo << "empty symbol";
    else
      {
        symbol_kind_type yykind = yysym.kind ();
        yyo << (yykind < YYNTOKENS ? "token" : "nterm")
            << ' ' << yysym.name () << " ("
            << yysym.location << ": ";
        YY_USE (yykind);
        yyo << ')';
      }
  }
#endif

  void
  database_parser::yypush_ (const char* m, YY_MOVE_REF (stack_symbol_type) sym)
  {
    if (m)
      YY_SYMBOL_PRINT (m, sym);
    yystack_.push (YY_MOVE (sym));
  }

  void
  database_parser::yypush_ (const char* m, state_type s, YY_MOVE_REF (symbol_type) sym)
  {
#if 201103L <= YY_CPLUSPLUS
    yypush_ (m, stack_symbol_type (s, std::move (sym)));
#else
    stack_symbol_type ss (s, sym);
    yypush_ (m, ss);
#endif
  }

  void
  database_parser::yypop_ (int n) YY_NOEXCEPT
  {
    yystack_.pop (n);
  }

#if MLIDEBUG
  std::ostream&
  database_parser::debug_stream () const
  {
    return *yycdebug_;
  }

  void
  database_parser::set_debug_stream (std::ostream& o)
  {
    yycdebug_ = &o;
  }


  database_parser::debug_level_type
  database_parser::debug_level () const
  {
    return yydebug_;
  }

  void
  database_parser::set_debug_level (debug_level_type l)
  {
    yydebug_ = l;
  }
#endif // MLIDEBUG

  database_parser::state_type
  database_parser::yy_lr_goto_state_ (state_type yystate, int yysym)
  {
    int yyr = yypgoto_[yysym - YYNTOKENS] + yystate;
    if (0 <= yyr && yyr <= yylast_ && yycheck_[yyr] == yystate)
      return yytable_[yyr];
    else
      return yydefgoto_[yysym - YYNTOKENS];
  }

  bool
  database_parser::yy_pact_value_is_default_ (int yyvalue) YY_NOEXCEPT
  {
    return yyvalue == yypact_ninf_;
  }

  bool
  database_parser::yy_table_value_is_error_ (int yyvalue) YY_NOEXCEPT
  {
    return yyvalue == yytable_ninf_;
  }

  int
  database_parser::operator() ()
  {
    return parse ();
  }

  int
  database_parser::parse ()
  {
    int yyn;
    /// Length of the RHS of the rule being reduced.
    int yylen = 0;

    // Error handling.
    int yynerrs_ = 0;
    int yyerrstatus_ = 0;

    /// The lookahead symbol.
    symbol_type yyla;

    /// The locations where the error started and ended.
    stack_symbol_type yyerror_range[3];

    /// The return value of parse ().
    int yyresult;

    // Discard the LAC context in case there still is one left from a
    // previous invocation.
    yy_lac_discard_ ("init");

#if YY_EXCEPTIONS
    try
#endif // YY_EXCEPTIONS
      {
    YYCDEBUG << "Starting parse\n";


    // User initialization code.
#line 35 "../../mli-root/src/database-parser.yy"
{
  yyla.location.initialize(&infile_name); // Initialize the initial location.
}

#line 2226 "../../mli-root/src/database-parser.cc"


    /* Initialize the stack.  The initial state will be set in
       yynewstate, since the latter expects the semantical and the
       location values to have been already stored, initialize these
       stacks with a primary value.  */
    yystack_.clear ();
    yypush_ (YY_NULLPTR, 0, YY_MOVE (yyla));

  /*-----------------------------------------------.
  | yynewstate -- push a new symbol on the stack.  |
  `-----------------------------------------------*/
  yynewstate:
    YYCDEBUG << "Entering state " << int (yystack_[0].state) << '\n';
    YY_STACK_PRINT ();

    // Accept?
    if (yystack_[0].state == yyfinal_)
      YYACCEPT;

    goto yybackup;


  /*-----------.
  | yybackup.  |
  `-----------*/
  yybackup:
    // Try to take a decision without lookahead.
    yyn = yypact_[+yystack_[0].state];
    if (yy_pact_value_is_default_ (yyn))
      goto yydefault;

    // Read a lookahead token.
    if (yyla.empty ())
      {
        YYCDEBUG << "Reading a token\n";
#if YY_EXCEPTIONS
        try
#endif // YY_EXCEPTIONS
          {
            yyla.kind_ = yytranslate_ (yylex (&yyla.value, &yyla.location));
          }
#if YY_EXCEPTIONS
        catch (const syntax_error& yyexc)
          {
            YYCDEBUG << "Caught exception: " << yyexc.what() << '\n';
            error (yyexc);
            goto yyerrlab1;
          }
#endif // YY_EXCEPTIONS
      }
    YY_SYMBOL_PRINT ("Next token is", yyla);

    if (yyla.kind () == symbol_kind::S_YYerror)
    {
      // The scanner already issued an error message, process directly
      // to error recovery.  But do not keep the error token as
      // lookahead, it is too special and may lead us to an endless
      // loop in error recovery. */
      yyla.kind_ = symbol_kind::S_YYUNDEF;
      goto yyerrlab1;
    }

    /* If the proper action on seeing token YYLA.TYPE is to reduce or
       to detect an error, take that action.  */
    yyn += yyla.kind ();
    if (yyn < 0 || yylast_ < yyn || yycheck_[yyn] != yyla.kind ())
      {
        if (!yy_lac_establish_ (yyla.kind ()))
          goto yyerrlab;
        goto yydefault;
      }

    // Reduce or error.
    yyn = yytable_[yyn];
    if (yyn <= 0)
      {
        if (yy_table_value_is_error_ (yyn))
          goto yyerrlab;
        if (!yy_lac_establish_ (yyla.kind ()))
          goto yyerrlab;

        yyn = -yyn;
        goto yyreduce;
      }

    // Count tokens shifted since error; after three, turn off error status.
    if (yyerrstatus_)
      --yyerrstatus_;

    // Shift the lookahead token.
    yypush_ ("Shifting", state_type (yyn), YY_MOVE (yyla));
    yy_lac_discard_ ("shift");
    goto yynewstate;


  /*-----------------------------------------------------------.
  | yydefault -- do the default action for the current state.  |
  `-----------------------------------------------------------*/
  yydefault:
    yyn = yydefact_[+yystack_[0].state];
    if (yyn == 0)
      goto yyerrlab;
    goto yyreduce;


  /*-----------------------------.
  | yyreduce -- do a reduction.  |
  `-----------------------------*/
  yyreduce:
    yylen = yyr2_[yyn];
    {
      stack_symbol_type yylhs;
      yylhs.state = yy_lr_goto_state_ (yystack_[yylen].state, yyr1_[yyn]);
      /* Variants are always initialized to an empty instance of the
         correct type. The default '$$ = $1' action is NOT applied
         when using variants.  */
      switch (yyr1_[yyn])
    {
      case symbol_kind::S_integer_value: // "integer value"
      case symbol_kind::S_subscript_natural_number_value: // "subscript natural number value"
      case symbol_kind::S_subscript_integer_value: // "subscript integer value"
      case symbol_kind::S_superscript_natural_number_value: // "superscript natural number value"
      case symbol_kind::S_superscript_integer_value: // "superscript integer value"
      case symbol_kind::S_optional_superscript_natural_number_value: // optional_superscript_natural_number_value
        yylhs.value.emplace< integer > ();
        break;

      case symbol_kind::S_theorem: // theorem
      case symbol_kind::S_find_statement_item: // find_statement_item
      case symbol_kind::S_find_statement_name: // find_statement_name
      case symbol_kind::S_218_14: // @14
        yylhs.value.emplace< ref4<statement> > ();
        break;

      case symbol_kind::S_varied_variable_premise: // varied_variable_premise
      case symbol_kind::S_varied_in_reduction_variable_conclusion: // varied_in_reduction_variable_conclusion
        yylhs.value.emplace< std::pair<size_type, variable::set> > ();
        break;

      case symbol_kind::S_varied_variable_conclusion: // varied_variable_conclusion
        yylhs.value.emplace< std::pair<size_type, varied_sequence_type> > ();
        break;

      case symbol_kind::S_end_theory_name: // end_theory_name
        yylhs.value.emplace< std::pair<std::string, bool> > ();
        break;

      case symbol_kind::S_natural_number_value: // "natural number value"
        yylhs.value.emplace< std::pair<std::string, integer> > ();
        break;

      case symbol_kind::S_theorem_head: // theorem_head
        yylhs.value.emplace< std::pair<theorem::type, std::string> > ();
        break;

      case symbol_kind::S_result_key: // "result"
      case symbol_kind::S_plain_name: // "name"
      case symbol_kind::S_label_key: // "label"
      case symbol_kind::S_logical_not_key: // "¬"
      case symbol_kind::S_logical_and_key: // "∧"
      case symbol_kind::S_logical_or_key: // "∨"
      case symbol_kind::S_logical_and_op_key: // "⋀"
      case symbol_kind::S_logical_or_op_key: // "⋁"
      case symbol_kind::S_implies_key: // "⇒"
      case symbol_kind::S_impliedby_key: // "⇐"
      case symbol_kind::S_equivalent_key: // "⇔"
      case symbol_kind::S_natural_number_key: // "ℕ"
      case symbol_kind::S_less_key: // "<"
      case symbol_kind::S_greater_key: // ">"
      case symbol_kind::S_less_or_equal_key: // "≤"
      case symbol_kind::S_greater_or_equal_key: // "≥"
      case symbol_kind::S_not_less_key: // "≮"
      case symbol_kind::S_not_greater_key: // "≯"
      case symbol_kind::S_not_less_or_equal_key: // "≰"
      case symbol_kind::S_not_greater_or_equal_key: // "≱"
      case symbol_kind::S_equal_key: // "="
      case symbol_kind::S_not_equal_key: // "≠"
      case symbol_kind::S_divides_key: // "∣"
      case symbol_kind::S_not_divides_key: // "∤"
      case symbol_kind::S_mapsto_key: // "↦"
      case symbol_kind::S_Mapsto_key: // "⤇"
      case symbol_kind::S_factorial_key: // "!"
      case symbol_kind::S_mult_key: // "⋅"
      case symbol_kind::S_plus_key: // "+"
      case symbol_kind::S_minus_key: // "-"
      case symbol_kind::S_in_key: // "∈"
      case symbol_kind::S_not_in_key: // "∉"
      case symbol_kind::S_set_complement_key: // "∁"
      case symbol_kind::S_set_union_key: // "∪"
      case symbol_kind::S_set_intersection_key: // "∩"
      case symbol_kind::S_set_difference_key: // "∖"
      case symbol_kind::S_set_union_operator_key: // "⋃"
      case symbol_kind::S_set_intersection_operator_key: // "⋂"
      case symbol_kind::S_subset_key: // "⊆"
      case symbol_kind::S_proper_subset_key: // "⊊"
      case symbol_kind::S_superset_key: // "⊇"
      case symbol_kind::S_proper_superset_key: // "⊋"
      case symbol_kind::S_slash_key: // "/"
      case symbol_kind::S_backslash_key: // "\\"
      case symbol_kind::S_theory_name: // theory_name
      case symbol_kind::S_statement_name: // statement_name
      case symbol_kind::S_statement_label: // statement_label
      case symbol_kind::S_subproof_statement: // subproof_statement
      case symbol_kind::S_211_optional_result: // optional-result
        yylhs.value.emplace< std::string > ();
        break;

      case symbol_kind::S_theorem_key: // "theorem"
        yylhs.value.emplace< theorem::type > ();
        break;

      case symbol_kind::S_definition: // definition
      case symbol_kind::S_metaformula_definition: // metaformula_definition
      case symbol_kind::S_object_formula_definition: // object_formula_definition
      case symbol_kind::S_term_definition: // term_definition
        yylhs.value.emplace< val<abbreviation> > ();
        break;

      case symbol_kind::S_quantized_formula: // quantized_formula
        yylhs.value.emplace< val<bound_formula> > ();
        break;

      case symbol_kind::S_predicate_constant: // "predicate constant"
      case symbol_kind::S_atom_constant: // "atom constant"
      case symbol_kind::S_function_constant: // "function constant"
      case symbol_kind::S_term_constant: // "term constant"
        yylhs.value.emplace< val<constant> > ();
        break;

      case symbol_kind::S_definition_labelstatement: // definition_labelstatement
        yylhs.value.emplace< val<definition> > ();
        break;

      case symbol_kind::S_metaformula_substitution: // metaformula_substitution
      case symbol_kind::S_formula_substitution: // formula_substitution
      case symbol_kind::S_term_substitution: // term_substitution
        yylhs.value.emplace< val<explicit_substitution> > ();
        break;

      case symbol_kind::S_metapredicate_constant: // "metapredicate constant"
      case symbol_kind::S_statement: // statement
      case symbol_kind::S_definition_statement: // definition_statement
      case symbol_kind::S_metaformula: // metaformula
      case symbol_kind::S_pure_metaformula: // pure_metaformula
      case symbol_kind::S_simple_metaformula: // simple_metaformula
      case symbol_kind::S_atomic_metaformula: // atomic_metaformula
      case symbol_kind::S_special_metaformula: // special_metaformula
      case symbol_kind::S_metapredicate: // metapredicate
      case symbol_kind::S_metapredicate_argument: // metapredicate_argument
      case symbol_kind::S_object_formula: // object_formula
      case symbol_kind::S_hoare_triple: // hoare_triple
      case symbol_kind::S_code_statement: // code_statement
      case symbol_kind::S_code_sequence: // code_sequence
      case symbol_kind::S_code_term: // code_term
      case symbol_kind::S_very_simple_formula: // very_simple_formula
      case symbol_kind::S_simple_formula: // simple_formula
      case symbol_kind::S_quantized_body: // quantized_body
      case symbol_kind::S_atomic_formula: // atomic_formula
      case symbol_kind::S_predicate: // predicate
      case symbol_kind::S_predicate_identifier: // predicate_identifier
      case symbol_kind::S_logic_formula: // logic_formula
      case symbol_kind::S_prefix_logic_formula: // prefix_logic_formula
      case symbol_kind::S_optional_in_term: // optional_in_term
      case symbol_kind::S_term: // term
      case symbol_kind::S_simple_term: // simple_term
      case symbol_kind::S_function_term: // function_term
      case symbol_kind::S_set_term: // set_term
      case symbol_kind::S_function_term_identifier: // function_term_identifier
        yylhs.value.emplace< val<formula> > ();
        break;

      case symbol_kind::S_function_key: // "function"
      case symbol_kind::S_predicate_key: // "predicate"
        yylhs.value.emplace< val<function> > ();
        break;

      case symbol_kind::S_predicate_function_application: // predicate_function_application
      case symbol_kind::S_term_function_application: // term_function_application
        yylhs.value.emplace< val<function_application> > ();
        break;

      case symbol_kind::S_find_statement: // find_statement
        yylhs.value.emplace< val<level_database> > ();
        break;

      case symbol_kind::S_metapredicate_argument_body: // metapredicate_argument_body
      case symbol_kind::S_tuple: // tuple
      case symbol_kind::S_tuple_body: // tuple_body
      case symbol_kind::S_set_member_list: // set_member_list
        yylhs.value.emplace< val<sequence> > ();
        break;

      case symbol_kind::S_find_statement_sequence: // find_statement_sequence
      case symbol_kind::S_find_definition_sequence: // find_definition_sequence
        yylhs.value.emplace< val<sequence_database> > ();
        break;

      case symbol_kind::S_metapredicate_function: // metapredicate_function
      case symbol_kind::S_predicate_expression: // predicate_expression
        yylhs.value.emplace< val<structure> > ();
        break;

      case symbol_kind::S_find_statement_list: // find_statement_list
        yylhs.value.emplace< val<sublevel_database> > ();
        break;

      case symbol_kind::S_metaformula_substitution_sequence: // metaformula_substitution_sequence
      case symbol_kind::S_substitution_for_metaformula: // substitution_for_metaformula
      case symbol_kind::S_formula_substitution_sequence: // formula_substitution_sequence
      case symbol_kind::S_substitution_for_formula: // substitution_for_formula
      case symbol_kind::S_term_substitution_sequence: // term_substitution_sequence
        yylhs.value.emplace< val<substitution> > ();
        break;

      case symbol_kind::S_postulate: // postulate
      case symbol_kind::S_conjecture: // conjecture
        yylhs.value.emplace< val<supposition> > ();
        break;

      case symbol_kind::S_metaformula_variable: // "metaformula variable"
      case symbol_kind::S_object_formula_variable: // "object formula variable"
      case symbol_kind::S_predicate_variable: // "predicate variable"
      case symbol_kind::S_atom_variable: // "atom variable"
      case symbol_kind::S_prefix_formula_variable: // "prefix formula variable"
      case symbol_kind::S_function_variable: // "function variable"
      case symbol_kind::S_object_variable: // "object variable"
      case symbol_kind::S_code_variable: // "code variable"
      case symbol_kind::S_all_variable: // "all variable"
      case symbol_kind::S_exist_variable: // "exist variable"
      case symbol_kind::S_function_map_variable: // "function map variable"
      case symbol_kind::S_is_set_variable: // "Set variable"
      case symbol_kind::S_set_variable: // "set variable"
      case symbol_kind::S_set_variable_definition: // "set variable definition"
      case symbol_kind::S_implicit_set_variable: // "implicit set variable"
      case symbol_kind::S_varied_variable: // varied_variable
      case symbol_kind::S_varied_in_reduction_variable: // varied_in_reduction_variable
      case symbol_kind::S_meta_object_free: // meta_object_free
      case symbol_kind::S_term_identifier: // term_identifier
      case symbol_kind::S_bound_variable: // bound_variable
        yylhs.value.emplace< val<variable> > ();
        break;

      case symbol_kind::S_quantizer_declaration: // quantizer_declaration
      case symbol_kind::S_quantized_variable_list: // quantized_variable_list
      case symbol_kind::S_all_variable_list: // all_variable_list
      case symbol_kind::S_exist_variable_list: // exist_variable_list
      case symbol_kind::S_exclusion_set: // exclusion_set
      case symbol_kind::S_exclusion_list: // exclusion_list
      case symbol_kind::S_all_identifier_list: // all_identifier_list
      case symbol_kind::S_exist_identifier_list: // exist_identifier_list
      case symbol_kind::S_implicit_set_identifier_list: // implicit_set_identifier_list
        yylhs.value.emplace< val<variable_list> > ();
        break;

      case symbol_kind::S_varied_variable_set: // varied_variable_set
      case symbol_kind::S_varied_in_reduction_variable_set: // varied_in_reduction_variable_set
      case symbol_kind::S_variable_exclusion_set: // variable_exclusion_set
      case symbol_kind::S_variable_exclusion_list: // variable_exclusion_list
        yylhs.value.emplace< variable::set > ();
        break;

      case symbol_kind::S_varied_variable_premises: // varied_variable_premises
      case symbol_kind::S_optional_varied_in_reduction_variable_sequence: // optional_varied_in_reduction_variable_sequence
      case symbol_kind::S_varied_in_reduction_variable_conclusions: // varied_in_reduction_variable_conclusions
        yylhs.value.emplace< varied_sequence_type > ();
        break;

      case symbol_kind::S_optional_varied_variable_matrix: // optional_varied_variable_matrix
      case symbol_kind::S_varied_variable_conclusions: // varied_variable_conclusions
        yylhs.value.emplace< varied_type > ();
        break;

      default:
        break;
    }


      // Default location.
      {
        stack_type::slice range (yystack_, yylen);
        YYLLOC_DEFAULT (yylhs.location, range, yylen);
        yyerror_range[1].location = yylhs.location;
      }

      // Perform the reduction.
      YY_REDUCE_PRINT (yyn);
#if YY_EXCEPTIONS
      try
#endif // YY_EXCEPTIONS
        {
          switch (yyn)
            {
  case 2: // file: %empty
#line 785 "../../mli-root/src/database-parser.yy"
           {}
#line 2623 "../../mli-root/src/database-parser.cc"
    break;

  case 3: // file: file_contents
#line 786 "../../mli-root/src/database-parser.yy"
                  {}
#line 2629 "../../mli-root/src/database-parser.cc"
    break;

  case 4: // file: error
#line 787 "../../mli-root/src/database-parser.yy"
          {
      declaration_context = false;
      bound_variable_type = free_variable_context;
      YYABORT;
    }
#line 2639 "../../mli-root/src/database-parser.cc"
    break;

  case 5: // file_contents: file_contents command
#line 796 "../../mli-root/src/database-parser.yy"
                          {}
#line 2645 "../../mli-root/src/database-parser.cc"
    break;

  case 6: // file_contents: command
#line 797 "../../mli-root/src/database-parser.yy"
                          {}
#line 2651 "../../mli-root/src/database-parser.cc"
    break;

  case 7: // $@1: %empty
#line 802 "../../mli-root/src/database-parser.yy"
    { symbol_table.clear(); }
#line 2657 "../../mli-root/src/database-parser.cc"
    break;

  case 8: // command: $@1 theory
#line 802 "../../mli-root/src/database-parser.yy"
                                     {}
#line 2663 "../../mli-root/src/database-parser.cc"
    break;

  case 9: // metaformula_substitution_sequence: substitution_for_metaformula
#line 807 "../../mli-root/src/database-parser.yy"
                                    { yylhs.value.as < val<substitution> > () = yystack_[0].value.as < val<substitution> > (); }
#line 2669 "../../mli-root/src/database-parser.cc"
    break;

  case 10: // metaformula_substitution_sequence: metaformula_substitution_sequence substitution_for_metaformula
#line 808 "../../mli-root/src/database-parser.yy"
                                                                         { yylhs.value.as < val<substitution> > () = yystack_[1].value.as < val<substitution> > () * yystack_[0].value.as < val<substitution> > (); }
#line 2675 "../../mli-root/src/database-parser.cc"
    break;

  case 11: // substitution_for_metaformula: metaformula_substitution
#line 813 "../../mli-root/src/database-parser.yy"
                                { yylhs.value.as < val<substitution> > () = yystack_[0].value.as < val<explicit_substitution> > (); }
#line 2681 "../../mli-root/src/database-parser.cc"
    break;

  case 12: // substitution_for_metaformula: formula_substitution
#line 814 "../../mli-root/src/database-parser.yy"
                            { yylhs.value.as < val<substitution> > () = yystack_[0].value.as < val<explicit_substitution> > (); }
#line 2687 "../../mli-root/src/database-parser.cc"
    break;

  case 13: // substitution_for_metaformula: term_substitution
#line 815 "../../mli-root/src/database-parser.yy"
                         { yylhs.value.as < val<substitution> > () = yystack_[0].value.as < val<explicit_substitution> > (); }
#line 2693 "../../mli-root/src/database-parser.cc"
    break;

  case 14: // metaformula_substitution: "[" "metaformula variable" "⤇" metaformula "]"
#line 820 "../../mli-root/src/database-parser.yy"
                                                       { yylhs.value.as < val<explicit_substitution> > () = val<explicit_substitution>(make, yystack_[3].value.as < val<variable> > (), yystack_[1].value.as < val<formula> > ()); }
#line 2699 "../../mli-root/src/database-parser.cc"
    break;

  case 15: // formula_substitution_sequence: substitution_for_formula
#line 825 "../../mli-root/src/database-parser.yy"
                                { yylhs.value.as < val<substitution> > () = yystack_[0].value.as < val<substitution> > (); }
#line 2705 "../../mli-root/src/database-parser.cc"
    break;

  case 16: // formula_substitution_sequence: formula_substitution_sequence substitution_for_formula
#line 826 "../../mli-root/src/database-parser.yy"
                                                                 { yylhs.value.as < val<substitution> > () = yystack_[1].value.as < val<substitution> > () * yystack_[0].value.as < val<substitution> > (); }
#line 2711 "../../mli-root/src/database-parser.cc"
    break;

  case 17: // substitution_for_formula: formula_substitution
#line 831 "../../mli-root/src/database-parser.yy"
                            { yylhs.value.as < val<substitution> > () = yystack_[0].value.as < val<explicit_substitution> > (); }
#line 2717 "../../mli-root/src/database-parser.cc"
    break;

  case 18: // substitution_for_formula: term_substitution
#line 832 "../../mli-root/src/database-parser.yy"
                         { yylhs.value.as < val<substitution> > () = yystack_[0].value.as < val<explicit_substitution> > (); }
#line 2723 "../../mli-root/src/database-parser.cc"
    break;

  case 19: // formula_substitution: "[" "object formula variable" "⤇" object_formula "]"
#line 837 "../../mli-root/src/database-parser.yy"
                                                             { yylhs.value.as < val<explicit_substitution> > () = val<explicit_substitution>(make, yystack_[3].value.as < val<variable> > (), yystack_[1].value.as < val<formula> > ()); }
#line 2729 "../../mli-root/src/database-parser.cc"
    break;

  case 20: // formula_substitution: "[" "predicate variable" "⤇" predicate "]"
#line 838 "../../mli-root/src/database-parser.yy"
                                                   { yylhs.value.as < val<explicit_substitution> > () = val<explicit_substitution>(make, yystack_[3].value.as < val<variable> > (), yystack_[1].value.as < val<formula> > ()); }
#line 2735 "../../mli-root/src/database-parser.cc"
    break;

  case 21: // formula_substitution: "[" "atom variable" "⤇" "atom constant" "]"
#line 839 "../../mli-root/src/database-parser.yy"
                                                  { yylhs.value.as < val<explicit_substitution> > () = val<explicit_substitution>(make, yystack_[3].value.as < val<variable> > (), yystack_[1].value.as < val<constant> > ()); }
#line 2741 "../../mli-root/src/database-parser.cc"
    break;

  case 22: // term_substitution_sequence: term_substitution
#line 844 "../../mli-root/src/database-parser.yy"
                         { yylhs.value.as < val<substitution> > () = yystack_[0].value.as < val<explicit_substitution> > (); }
#line 2747 "../../mli-root/src/database-parser.cc"
    break;

  case 23: // term_substitution_sequence: term_substitution_sequence term_substitution
#line 845 "../../mli-root/src/database-parser.yy"
                                                       { yylhs.value.as < val<substitution> > () = yystack_[1].value.as < val<substitution> > () * yystack_[0].value.as < val<explicit_substitution> > (); }
#line 2753 "../../mli-root/src/database-parser.cc"
    break;

  case 24: // term_substitution: "[" term_identifier "⤇" term "]"
#line 850 "../../mli-root/src/database-parser.yy"
                                           { yylhs.value.as < val<explicit_substitution> > () = val<explicit_substitution>(make, yystack_[3].value.as < val<variable> > (), yystack_[1].value.as < val<formula> > ()); }
#line 2759 "../../mli-root/src/database-parser.cc"
    break;

  case 25: // predicate_function_application: "(" "object variable" "↦" object_formula ")" tuple
#line 855 "../../mli-root/src/database-parser.yy"
                                                              {
      yylhs.value.as < val<function_application> > () = val<function_application>(make, val<function_map>(make, yystack_[4].value.as < val<variable> > (), yystack_[2].value.as < val<formula> > ()), yystack_[0].value.as < val<sequence> > ());
    }
#line 2767 "../../mli-root/src/database-parser.cc"
    break;

  case 26: // $@2: %empty
#line 858 "../../mli-root/src/database-parser.yy"
                                                           { symbol_table.pop_level(); }
#line 2773 "../../mli-root/src/database-parser.cc"
    break;

  case 27: // predicate_function_application: "(" "𝛌" "function map variable" "↦" object_formula $@2 ")" tuple
#line 858 "../../mli-root/src/database-parser.yy"
                                                                                                      {
      yylhs.value.as < val<function_application> > () = val<function_application>(make, val<function_map>(make, yystack_[5].value.as < val<variable> > (), yystack_[3].value.as < val<formula> > ()), yystack_[0].value.as < val<sequence> > ());
    }
#line 2781 "../../mli-root/src/database-parser.cc"
    break;

  case 28: // predicate_function_application: "predicate" tuple
#line 861 "../../mli-root/src/database-parser.yy"
                              { yylhs.value.as < val<function_application> > () = val<function_application>(make, yystack_[1].value.as < val<function> > (), yystack_[0].value.as < val<sequence> > ()); }
#line 2787 "../../mli-root/src/database-parser.cc"
    break;

  case 29: // term_function_application: "(" "object variable" "↦" term ")" tuple
#line 866 "../../mli-root/src/database-parser.yy"
                                                    {
      yylhs.value.as < val<function_application> > () = val<function_application>(make, val<function_map>(make, yystack_[4].value.as < val<variable> > (), yystack_[2].value.as < val<formula> > ()), yystack_[0].value.as < val<sequence> > ());
    }
#line 2795 "../../mli-root/src/database-parser.cc"
    break;

  case 30: // $@3: %empty
#line 869 "../../mli-root/src/database-parser.yy"
                                                 { symbol_table.pop_level(); }
#line 2801 "../../mli-root/src/database-parser.cc"
    break;

  case 31: // term_function_application: "(" "𝛌" "function map variable" "↦" term $@3 ")" tuple
#line 869 "../../mli-root/src/database-parser.yy"
                                                                                            {
      yylhs.value.as < val<function_application> > () = val<function_application>(make, val<function_map>(make, yystack_[5].value.as < val<variable> > (), yystack_[3].value.as < val<formula> > ()), yystack_[0].value.as < val<sequence> > ());
    }
#line 2809 "../../mli-root/src/database-parser.cc"
    break;

  case 32: // term_function_application: "function" tuple
#line 872 "../../mli-root/src/database-parser.yy"
                             { yylhs.value.as < val<function_application> > () = val<function_application>(make, yystack_[1].value.as < val<function> > (), yystack_[0].value.as < val<sequence> > ()); }
#line 2815 "../../mli-root/src/database-parser.cc"
    break;

  case 33: // $@4: %empty
#line 878 "../../mli-root/src/database-parser.yy"
        { theory_ = val<theory>(make, yystack_[1].value.as < std::string > ());
          yypval.insert(theory_);
          symbol_table.push_level();
    }
#line 2824 "../../mli-root/src/database-parser.cc"
    break;

  case 34: // theory: "theory" statement_name "." $@4 include_theories theory_body "end" "theory" end_theory_name "."
#line 884 "../../mli-root/src/database-parser.yy"
                                          {
      if (yystack_[1].value.as < std::pair<std::string, bool> > ().second && yystack_[8].value.as < std::string > () != yystack_[1].value.as < std::pair<std::string, bool> > ().first) {
        database_parser::error(yystack_[1].location, "warning: Name mismatch, theory " + yystack_[8].value.as < std::string > ()
          + ", end theory " + yystack_[1].value.as < std::pair<std::string, bool> > ().first + ".");
      }

      symbol_table.pop_level();
    }
#line 2837 "../../mli-root/src/database-parser.cc"
    break;

  case 35: // end_theory_name: %empty
#line 896 "../../mli-root/src/database-parser.yy"
                       { yylhs.value.as < std::pair<std::string, bool> > () = std::make_pair(std::string{}, false); }
#line 2843 "../../mli-root/src/database-parser.cc"
    break;

  case 36: // end_theory_name: statement_name
#line 897 "../../mli-root/src/database-parser.yy"
                       { yylhs.value.as < std::pair<std::string, bool> > () = std::make_pair(yystack_[0].value.as < std::string > (), true); }
#line 2849 "../../mli-root/src/database-parser.cc"
    break;

  case 37: // include_theories: %empty
#line 902 "../../mli-root/src/database-parser.yy"
           {}
#line 2855 "../../mli-root/src/database-parser.cc"
    break;

  case 38: // include_theories: include_theories include_theory
#line 903 "../../mli-root/src/database-parser.yy"
                                    {}
#line 2861 "../../mli-root/src/database-parser.cc"
    break;

  case 39: // include_theory: "include" "theory" theory_name "."
#line 907 "../../mli-root/src/database-parser.yy"
                                         {
      std::optional<ref1<theory>> th = yypval.find(yystack_[1].value.as < std::string > ());

      if (!th)
        throw syntax_error(yystack_[1].location, "Include theory " + yystack_[1].value.as < std::string > () + " not found.");

      theory_->insert(*th);
    }
#line 2874 "../../mli-root/src/database-parser.cc"
    break;

  case 40: // theory_name: "name"
#line 919 "../../mli-root/src/database-parser.yy"
                { yylhs.value.as < std::string > () = yystack_[0].value.as < std::string > (); }
#line 2880 "../../mli-root/src/database-parser.cc"
    break;

  case 41: // theory_name: "label"
#line 920 "../../mli-root/src/database-parser.yy"
                { yylhs.value.as < std::string > () = yystack_[0].value.as < std::string > (); }
#line 2886 "../../mli-root/src/database-parser.cc"
    break;

  case 42: // theory_body: theory_body_list
#line 925 "../../mli-root/src/database-parser.yy"
                     {}
#line 2892 "../../mli-root/src/database-parser.cc"
    break;

  case 43: // theory_body: formal_system theory_body_list
#line 926 "../../mli-root/src/database-parser.yy"
                                   {}
#line 2898 "../../mli-root/src/database-parser.cc"
    break;

  case 44: // $@5: %empty
#line 932 "../../mli-root/src/database-parser.yy"
    { symbol_table.push_level(); }
#line 2904 "../../mli-root/src/database-parser.cc"
    break;

  case 45: // formal_system: "system" "name" "{" $@5 formal_system_body "}"
#line 934 "../../mli-root/src/database-parser.yy"
        { symbol_table.pop_level(); }
#line 2910 "../../mli-root/src/database-parser.cc"
    break;

  case 46: // $@6: %empty
#line 936 "../../mli-root/src/database-parser.yy"
    { symbol_table.push_level(); }
#line 2916 "../../mli-root/src/database-parser.cc"
    break;

  case 47: // formal_system: "formal system" "." $@6 formal_system_body "end" "formal system" "."
#line 938 "../../mli-root/src/database-parser.yy"
                              { symbol_table.pop_level(); }
#line 2922 "../../mli-root/src/database-parser.cc"
    break;

  case 48: // formal_system_body: %empty
#line 943 "../../mli-root/src/database-parser.yy"
           {}
#line 2928 "../../mli-root/src/database-parser.cc"
    break;

  case 49: // formal_system_body: formal_system_body formal_system_body_item
#line 944 "../../mli-root/src/database-parser.yy"
                                               {}
#line 2934 "../../mli-root/src/database-parser.cc"
    break;

  case 50: // formal_system_body_item: identifier_declaration
#line 949 "../../mli-root/src/database-parser.yy"
                           {}
#line 2940 "../../mli-root/src/database-parser.cc"
    break;

  case 51: // formal_system_body_item: postulate
#line 950 "../../mli-root/src/database-parser.yy"
                 { theory_->insert(ref4<statement>(yystack_[0].value.as < val<supposition> > ())); }
#line 2946 "../../mli-root/src/database-parser.cc"
    break;

  case 52: // formal_system_body_item: definition_labelstatement
#line 951 "../../mli-root/src/database-parser.yy"
                                 { theory_->insert(ref4<statement>(yystack_[0].value.as < val<definition> > ())); }
#line 2952 "../../mli-root/src/database-parser.cc"
    break;

  case 53: // theory_body_list: %empty
#line 956 "../../mli-root/src/database-parser.yy"
           {}
#line 2958 "../../mli-root/src/database-parser.cc"
    break;

  case 54: // theory_body_list: theory_body_list theory_body_item
#line 957 "../../mli-root/src/database-parser.yy"
                                      {}
#line 2964 "../../mli-root/src/database-parser.cc"
    break;

  case 55: // theory_body_item: theorem
#line 967 "../../mli-root/src/database-parser.yy"
               { theory_->insert(ref4<statement>(yystack_[0].value.as < ref4<statement> > ())); }
#line 2970 "../../mli-root/src/database-parser.cc"
    break;

  case 56: // theory_body_item: identifier_declaration
#line 968 "../../mli-root/src/database-parser.yy"
                           {}
#line 2976 "../../mli-root/src/database-parser.cc"
    break;

  case 57: // theory_body_item: conjecture
#line 969 "../../mli-root/src/database-parser.yy"
                  { theory_->insert(ref4<statement>(yystack_[0].value.as < val<supposition> > ())); }
#line 2982 "../../mli-root/src/database-parser.cc"
    break;

  case 58: // theory_body_item: definition_labelstatement
#line 971 "../../mli-root/src/database-parser.yy"
                                 { theory_->insert(ref4<statement>(yystack_[0].value.as < val<definition> > ())); }
#line 2988 "../../mli-root/src/database-parser.cc"
    break;

  case 59: // $@7: %empty
#line 977 "../../mli-root/src/database-parser.yy"
        { symbol_table.push_level(); }
#line 2994 "../../mli-root/src/database-parser.cc"
    break;

  case 60: // postulate: "postulate" statement_name "." $@7 statement "."
#line 978 "../../mli-root/src/database-parser.yy"
                     {
      symbol_table.pop_level();
      yylhs.value.as < val<supposition> > () = val<supposition>(make, supposition::postulate_, yystack_[4].value.as < std::string > (), yystack_[1].value.as < val<formula> > (), true);
    }
#line 3003 "../../mli-root/src/database-parser.cc"
    break;

  case 61: // postulate: conjecture
#line 982 "../../mli-root/src/database-parser.yy"
    { yylhs.value.as < val<supposition> > () = yystack_[0].value.as < val<supposition> > (); }
#line 3009 "../../mli-root/src/database-parser.cc"
    break;

  case 62: // $@8: %empty
#line 984 "../../mli-root/src/database-parser.yy"
        { symbol_table.push_level(); }
#line 3015 "../../mli-root/src/database-parser.cc"
    break;

  case 63: // postulate: "axiom" statement_name "." $@8 statement "."
#line 985 "../../mli-root/src/database-parser.yy"
                     {
      symbol_table.pop_level();

      val<formula> f(yystack_[1].value.as < val<formula> > ());

      if (!f->is_axiom())
        throw syntax_error(yystack_[1].location, "Axiom statement not an object formula.");

      yylhs.value.as < val<supposition> > () = val<supposition>(make, supposition::postulate_, yystack_[4].value.as < std::string > (), f);
    }
#line 3030 "../../mli-root/src/database-parser.cc"
    break;

  case 64: // $@9: %empty
#line 996 "../../mli-root/src/database-parser.yy"
        { symbol_table.push_level(); }
#line 3036 "../../mli-root/src/database-parser.cc"
    break;

  case 65: // postulate: "rule" statement_name "." $@9 statement "."
#line 997 "../../mli-root/src/database-parser.yy"
                     {
      symbol_table.pop_level();

      val<formula> f(yystack_[1].value.as < val<formula> > ());

      if (!f->is_rule())
        throw syntax_error(yystack_[1].location, "Rule statement not an inference.");

      yylhs.value.as < val<supposition> > () = val<supposition>(make, supposition::postulate_, yystack_[4].value.as < std::string > (), f);
    }
#line 3051 "../../mli-root/src/database-parser.cc"
    break;

  case 66: // $@10: %empty
#line 1012 "../../mli-root/src/database-parser.yy"
        { symbol_table.push_level(); }
#line 3057 "../../mli-root/src/database-parser.cc"
    break;

  case 67: // conjecture: "conjecture" statement_name "." $@10 statement "."
#line 1013 "../../mli-root/src/database-parser.yy"
                     {
      symbol_table.pop_level();
      yylhs.value.as < val<supposition> > () = val<supposition>(make, supposition::conjecture_, yystack_[4].value.as < std::string > (), yystack_[1].value.as < val<formula> > (), true);
    }
#line 3066 "../../mli-root/src/database-parser.cc"
    break;

  case 68: // $@11: %empty
#line 1021 "../../mli-root/src/database-parser.yy"
        { symbol_table.push_level(); }
#line 3072 "../../mli-root/src/database-parser.cc"
    break;

  case 69: // definition_labelstatement: "definition" statement_name "." $@11 definition_statement "."
#line 1022 "../../mli-root/src/database-parser.yy"
                                {
      symbol_table.pop_level();
      yylhs.value.as < val<definition> > () = val<definition>(make, yystack_[4].value.as < std::string > (), yystack_[1].value.as < val<formula> > ());
    }
#line 3081 "../../mli-root/src/database-parser.cc"
    break;

  case 70: // statement_name: "name"
#line 1030 "../../mli-root/src/database-parser.yy"
              { yylhs.value.as < std::string > () = yystack_[0].value.as < std::string > (); }
#line 3087 "../../mli-root/src/database-parser.cc"
    break;

  case 71: // statement_name: "label"
#line 1031 "../../mli-root/src/database-parser.yy"
               { yylhs.value.as < std::string > () = yystack_[0].value.as < std::string > (); }
#line 3093 "../../mli-root/src/database-parser.cc"
    break;

  case 72: // statement_name: "natural number value"
#line 1032 "../../mli-root/src/database-parser.yy"
                              { yylhs.value.as < std::string > () = yystack_[0].value.as < std::pair<std::string, integer> > ().first; }
#line 3099 "../../mli-root/src/database-parser.cc"
    break;

  case 73: // theorem: theorem_statement proof
#line 1037 "../../mli-root/src/database-parser.yy"
                            {
      // Pure proving: first make a copy of the statement that is proved, after which it
      // is copied back into the stack, and by that also its reference in the database.
      val<statement> t = statement_stack_.back(); // The theorem.
      t->prove(proof_count);     // Attempt to prove the theorem.
      statement_stack_.back() = t;
      yylhs.value.as < ref4<statement> > () = t;
      symbol_table.pop_level();
      statement_stack_.pop_back();
    }
#line 3114 "../../mli-root/src/database-parser.cc"
    break;

  case 74: // theorem_statement: theorem_head statement
#line 1051 "../../mli-root/src/database-parser.yy"
                                 {
      symbol_table_t::table& top = symbol_table.top();
      val<theorem> tr(make,  yystack_[1].value.as < std::pair<theorem::type, std::string> > ().first, yystack_[1].value.as < std::pair<theorem::type, std::string> > ().second, yystack_[0].value.as < val<formula> > (), theory_, proof_depth);
      statement_stack_.back() = tr;
      theorem_theory_ = tr->get_theory();
    }
#line 3125 "../../mli-root/src/database-parser.cc"
    break;

  case 75: // theorem_head: "theorem" statement_name "."
#line 1061 "../../mli-root/src/database-parser.yy"
                                       {
      yylhs.value.as < std::pair<theorem::type, std::string> > ().second = yystack_[1].value.as < std::string > ();
      yylhs.value.as < std::pair<theorem::type, std::string> > ().first = yystack_[2].value.as < theorem::type > ();
      symbol_table.push_level();
      statement_stack_.push_back(val<statement>());
    }
#line 3136 "../../mli-root/src/database-parser.cc"
    break;

  case 77: // $@12: %empty
#line 1072 "../../mli-root/src/database-parser.yy"
    {
      ++proof_depth;
      symbol_table.push_level();
      proofline_stack_.push_level();
    }
#line 3146 "../../mli-root/src/database-parser.cc"
    break;

  case 78: // proof: $@12 proof_of_conclusion
#line 1077 "../../mli-root/src/database-parser.yy"
                        {
      --proof_depth;
      symbol_table.pop_level();
      proofline_stack_.pop_level();
    }
#line 3156 "../../mli-root/src/database-parser.cc"
    break;

  case 79: // compound-proof: proof_head proof_lines "∎"
#line 1086 "../../mli-root/src/database-parser.yy"
                               {
      --proof_depth;
      symbol_table.pop_level();
      proofline_stack_.pop_level();
    }
#line 3166 "../../mli-root/src/database-parser.cc"
    break;

  case 80: // compound-proof: "∎"
#line 1091 "../../mli-root/src/database-parser.yy"
        {}
#line 3172 "../../mli-root/src/database-parser.cc"
    break;

  case 81: // proof_head: "proof"
#line 1096 "../../mli-root/src/database-parser.yy"
            {
      ++proof_depth;
      symbol_table.push_level();
      proofline_stack_.push_level();
    }
#line 3182 "../../mli-root/src/database-parser.cc"
    break;

  case 82: // proof_lines: %empty
#line 1105 "../../mli-root/src/database-parser.yy"
           {}
#line 3188 "../../mli-root/src/database-parser.cc"
    break;

  case 83: // proof_lines: proof_lines proof_line
#line 1106 "../../mli-root/src/database-parser.yy"
                           {}
#line 3194 "../../mli-root/src/database-parser.cc"
    break;

  case 84: // statement_label: statement_name "."
#line 1111 "../../mli-root/src/database-parser.yy"
                          {
      yylhs.value.as < std::string > () = yystack_[1].value.as < std::string > ();
      symbol_table.push_level();
    }
#line 3203 "../../mli-root/src/database-parser.cc"
    break;

  case 85: // proof_line: statement_label statement "by" find_statement "."
#line 1119 "../../mli-root/src/database-parser.yy"
                                                               {
      // Handles explicit find_statement substitutions A[x⤇e].
      proofline_database_context = false;

      theorem& t = dyn_cast<theorem&>(statement_stack_.back());

      bool concluding = false;

      if (t.get_formula() == yystack_[3].value.as < val<formula> > () || head(t) == yystack_[3].value.as < val<formula> > ())
        concluding = true;

      if (!concluding && yystack_[4].value.as < std::string > () == "conclusion")
        throw syntax_error(yystack_[4].location, "Proof line name “conclusion” used when not the theorem conclusion.");

      if (!concluding && yystack_[4].value.as < std::string > () == "result")
        throw syntax_error(yystack_[4].location, "Proof line name “result” used when not the theorem result.");

      ref4<statement> proof_line =
        t.push_back(yystack_[4].value.as < std::string > (), yystack_[3].value.as < val<formula> > (), yystack_[1].value.as < val<level_database> > (), concluding, proof_depth);

      symbol_table.pop_level();

      if (!proofline_stack_.insert(yystack_[4].value.as < std::string > (), proof_line)) {
        if (yystack_[4].value.as < std::string > ().empty())
          throw syntax_error(yystack_[4].location, "Proof line empty name “” used.");
        else
          throw syntax_error(yystack_[4].location, "Proof line name " + yystack_[4].value.as < std::string > ()  + " already given to a proof line.");
      }
    }
#line 3237 "../../mli-root/src/database-parser.cc"
    break;

  case 86: // proof_line: subproof_statement compound-proof
#line 1149 "../../mli-root/src/database-parser.yy"
                                         {
    ref4<statement> top = statement_stack_.back();
    symbol_table.pop_level();
    statement_stack_.pop_back();

    theorem& t = dyn_cast<theorem&>(statement_stack_.back());
      ref4<statement> proof_line = t.push_back(ref4<statement>(top));
      if (!proofline_stack_.insert(yystack_[1].value.as < std::string > (), proof_line)) {
        if (yystack_[1].value.as < std::string > ().empty())
          throw syntax_error(yystack_[1].location, "Proof line empty name “” used.");
        else
          throw syntax_error(yystack_[1].location, "Proof line name " + yystack_[1].value.as < std::string > ()  + " already given to a proof line.");
      }
    }
#line 3256 "../../mli-root/src/database-parser.cc"
    break;

  case 87: // $@13: %empty
#line 1164 "../../mli-root/src/database-parser.yy"
    {}
#line 3262 "../../mli-root/src/database-parser.cc"
    break;

  case 88: // proof_line: $@13 identifier_declaration
#line 1164 "../../mli-root/src/database-parser.yy"
                              {}
#line 3268 "../../mli-root/src/database-parser.cc"
    break;

  case 89: // proof_line: definition_labelstatement
#line 1168 "../../mli-root/src/database-parser.yy"
                                 {
      theorem& t = dyn_cast<theorem&>(statement_stack_.back());
      ref4<statement> proof_line = t.push_back(ref4<statement>(yystack_[0].value.as < val<definition> > ()));

      if (!proofline_stack_.insert(proof_line->name_, proof_line)) {
        if (proof_line->name_.empty())
          throw syntax_error(yystack_[0].location, "Proof line name “” used.");
        else
          throw syntax_error(yystack_[0].location, "Proof line name " + proof_line->name_  + " already given to a proof line.");
      }
    }
#line 3284 "../../mli-root/src/database-parser.cc"
    break;

  case 90: // proof_line: proof_of_conclusion
#line 1179 "../../mli-root/src/database-parser.yy"
                        {}
#line 3290 "../../mli-root/src/database-parser.cc"
    break;

  case 91: // subproof_statement: statement_label statement
#line 1184 "../../mli-root/src/database-parser.yy"
                                    {
      yylhs.value.as < std::string > () = yystack_[1].value.as < std::string > ();
      symbol_table_t::table& top = symbol_table.top();
      val<theorem> tp(make, theorem::claim_, yystack_[1].value.as < std::string > (), yystack_[0].value.as < val<formula> > (), theory_, proof_depth);
      statement_stack_.push_back(tp);
    }
#line 3301 "../../mli-root/src/database-parser.cc"
    break;

  case 92: // proof_of_conclusion: optional-result "by" find_statement "."
#line 1194 "../../mli-root/src/database-parser.yy"
                                                  {
      proofline_database_context = false;

      theorem& t = dyn_cast<theorem&>(statement_stack_.back());
      t.push_back(yystack_[3].value.as < std::string > (), t.get_formula(), yystack_[1].value.as < val<level_database> > (), true, proof_depth);
    }
#line 3312 "../../mli-root/src/database-parser.cc"
    break;

  case 93: // optional-result: %empty
#line 1204 "../../mli-root/src/database-parser.yy"
                  { yylhs.value.as < std::string > () = "result"; }
#line 3318 "../../mli-root/src/database-parser.cc"
    break;

  case 94: // optional-result: "result"
#line 1205 "../../mli-root/src/database-parser.yy"
                  { yylhs.value.as < std::string > () = yystack_[0].value.as < std::string > (); }
#line 3324 "../../mli-root/src/database-parser.cc"
    break;

  case 95: // find_statement: find_statement_list
#line 1210 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<level_database> > ()->push_back(yystack_[0].value.as < val<sublevel_database> > ()); }
#line 3330 "../../mli-root/src/database-parser.cc"
    break;

  case 96: // find_statement: find_statement ":" find_statement_list
#line 1211 "../../mli-root/src/database-parser.yy"
                                                 { yylhs.value.as < val<level_database> > () = yystack_[2].value.as < val<level_database> > (); yylhs.value.as < val<level_database> > ()->push_back(yystack_[0].value.as < val<sublevel_database> > ()); }
#line 3336 "../../mli-root/src/database-parser.cc"
    break;

  case 97: // find_statement_list: find_statement_sequence
#line 1216 "../../mli-root/src/database-parser.yy"
                               { yylhs.value.as < val<sublevel_database> > ()->push_back(yystack_[0].value.as < val<sequence_database> > ()); }
#line 3342 "../../mli-root/src/database-parser.cc"
    break;

  case 98: // find_statement_list: find_statement_list ";" find_statement_sequence
#line 1217 "../../mli-root/src/database-parser.yy"
                                                          { yylhs.value.as < val<sublevel_database> > () = yystack_[2].value.as < val<sublevel_database> > (); yylhs.value.as < val<sublevel_database> > ()->push_back(yystack_[0].value.as < val<sequence_database> > ()); }
#line 3348 "../../mli-root/src/database-parser.cc"
    break;

  case 99: // find_statement_sequence: %empty
#line 1222 "../../mli-root/src/database-parser.yy"
                  {}
#line 3354 "../../mli-root/src/database-parser.cc"
    break;

  case 100: // find_statement_sequence: find_statement_item
#line 1223 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<sequence_database> > () = val<sequence_database>(make, yystack_[0].value.as < ref4<statement> > ()); }
#line 3360 "../../mli-root/src/database-parser.cc"
    break;

  case 101: // find_statement_sequence: find_statement_item "₍" find_definition_sequence "₎"
#line 1224 "../../mli-root/src/database-parser.yy"
                                                               {
      yylhs.value.as < val<sequence_database> > () = val<sequence_database>(make, yystack_[3].value.as < ref4<statement> > ());
      yylhs.value.as < val<sequence_database> > ()->insert(yystack_[1].value.as < val<sequence_database> > ());
    }
#line 3369 "../../mli-root/src/database-parser.cc"
    break;

  case 102: // find_statement_sequence: find_statement_sequence "," find_statement_item
#line 1228 "../../mli-root/src/database-parser.yy"
                                                          { yylhs.value.as < val<sequence_database> > () = yystack_[2].value.as < val<sequence_database> > (); yylhs.value.as < val<sequence_database> > ()->insert(yystack_[0].value.as < ref4<statement> > ()); }
#line 3375 "../../mli-root/src/database-parser.cc"
    break;

  case 103: // find_statement_sequence: find_statement_sequence "," find_statement_item "₍" find_definition_sequence "₎"
#line 1230 "../../mli-root/src/database-parser.yy"
    { yylhs.value.as < val<sequence_database> > () = yystack_[5].value.as < val<sequence_database> > (); yylhs.value.as < val<sequence_database> > ()->insert(yystack_[3].value.as < ref4<statement> > ()); yylhs.value.as < val<sequence_database> > ()->insert(yystack_[1].value.as < val<sequence_database> > ()); }
#line 3381 "../../mli-root/src/database-parser.cc"
    break;

  case 104: // find_definition_sequence: find_statement_item
#line 1235 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<sequence_database> > () = val<sequence_database>(make, yystack_[0].value.as < ref4<statement> > ()); }
#line 3387 "../../mli-root/src/database-parser.cc"
    break;

  case 105: // find_definition_sequence: find_definition_sequence "," find_statement_item
#line 1236 "../../mli-root/src/database-parser.yy"
                                                           { yylhs.value.as < val<sequence_database> > () = yystack_[2].value.as < val<sequence_database> > (); yylhs.value.as < val<sequence_database> > ()->insert(yystack_[0].value.as < ref4<statement> > ()); }
#line 3393 "../../mli-root/src/database-parser.cc"
    break;

  case 106: // find_statement_item: find_statement_name
#line 1241 "../../mli-root/src/database-parser.yy"
                           {
      yylhs.value.as < ref4<statement> > () = yystack_[0].value.as < ref4<statement> > ();
    }
#line 3401 "../../mli-root/src/database-parser.cc"
    break;

  case 107: // find_statement_item: "premise"
#line 1244 "../../mli-root/src/database-parser.yy"
              {
      yylhs.value.as < ref4<statement> > () = val<premise>(make, statement_stack_.back());
    }
#line 3409 "../../mli-root/src/database-parser.cc"
    break;

  case 108: // find_statement_item: "premise" statement_name
#line 1247 "../../mli-root/src/database-parser.yy"
                                {
      auto i = statement_stack_.rbegin();

      // Search stack from top for statement name:
      for (; i != statement_stack_.rend(); ++i)
        if ((*i)->name() == yystack_[0].value.as < std::string > ()) {
          yylhs.value.as < ref4<statement> > () = val<premise>(make, *i);
          break;
        }

      if (i == statement_stack_.rend())
        throw syntax_error(yystack_[0].location, "Proof line premise " + yystack_[0].value.as < std::string > ()  + " not found.");
    }
#line 3427 "../../mli-root/src/database-parser.cc"
    break;

  case 109: // find_statement_item: "premise" statement_name "subscript natural number value"
#line 1260 "../../mli-root/src/database-parser.yy"
                                                                  {
      auto i = statement_stack_.rbegin();

      // Search stack from top for statement name:
      for (; i != statement_stack_.rend(); ++i)
        if ((*i)->name() == yystack_[1].value.as < std::string > ()) {
          size_type k = (size_type)yystack_[0].value.as < integer > ();
          yylhs.value.as < ref4<statement> > () = val<premise>(make, *i, k);
          break;
        }

      if (i == statement_stack_.rend())
        throw syntax_error(yystack_[1].location, "Proof line premise " + yystack_[1].value.as < std::string > ()  + " not found.");
    }
#line 3446 "../../mli-root/src/database-parser.cc"
    break;

  case 110: // find_statement_item: "premise" "⊢"
#line 1274 "../../mli-root/src/database-parser.yy"
                  {
      // As the implicit premise is automatically resolved in inference::unify, any
      // formula that does not produce illegal alternatives will suffice:
      yylhs.value.as < ref4<statement> > () = val<premise>();
    }
#line 3456 "../../mli-root/src/database-parser.cc"
    break;

  case 111: // find_statement_item: "premise" "⊢" "subscript natural number value"
#line 1279 "../../mli-root/src/database-parser.yy"
                                                    {
      // As the implicit premise is automatically resolved in inference::unify, any
      // formula that does not produce illegal alternatives will suffice:
      size_type k = (size_type)yystack_[0].value.as < integer > ();
      yylhs.value.as < ref4<statement> > () = val<premise>(make, k);
    }
#line 3467 "../../mli-root/src/database-parser.cc"
    break;

  case 112: // find_statement_name: statement_name
#line 1289 "../../mli-root/src/database-parser.yy"
                      {
      // Accept also non-proved statements (as actual proving will come later):
      std::optional<ref4<statement>> st;
      st = proofline_stack_.find(yystack_[0].value.as < std::string > ());

      if (!st)
        st = theorem_theory_->find(yystack_[0].value.as < std::string > (), 0);

      if (!st)
        throw syntax_error(yystack_[0].location,
          "statement name " + yystack_[0].value.as < std::string > () + " not found earlier in proof, in premises or theory.");

      yylhs.value.as < ref4<statement> > () = *st;
    }
#line 3486 "../../mli-root/src/database-parser.cc"
    break;

  case 113: // @14: %empty
#line 1303 "../../mli-root/src/database-parser.yy"
                                       {
      // Accept also non-proved statements (as actual proving will come later):
      std::optional<ref4<statement>> st;
      st = proofline_stack_.find(yystack_[0].value.as < std::string > ());
      if (!st)
        st = theorem_theory_->find(yystack_[0].value.as < std::string > (), 0);

      if (!st)
        throw syntax_error(yystack_[0].location,
          "statement name " + yystack_[0].value.as < std::string > () + " not found earlier in proof, in premises or theory.");

      yylhs.value.as < ref4<statement> > () = *st;
      // Find the variables of *st and record them for use in the substitution domain checks:
      ref4<statement> pr = *st;
      statement_variables_.clear();
      pr->declared(statement_variables_);
      // Then push the declared *st variables & constants onto symbol_table
      // making them usable in substitution codomains:
      symbol_table.push_level();
      for (auto& i: statement_variables_)
        symbol_table.insert(i->name, {to_token(i->type_), i});
    }
#line 3513 "../../mli-root/src/database-parser.cc"
    break;

  case 114: // find_statement_name: statement_name @14 metaformula_substitution_sequence
#line 1326 "../../mli-root/src/database-parser.yy"
                                         {
      // The try-catch checks whether the statement-substitution is legal:
      ref4<statement> p(yystack_[1].value.as < ref4<statement> > ());
      val<substitution> s(yystack_[0].value.as < val<substitution> > ());
      try {
        yylhs.value.as < ref4<statement> > () = val<statement_substitution>(make, p, s);
      } catch (illegal_substitution&) {
        database_parser::error(yystack_[0].location, "Proposition substitute error.");
        p->write(std::cerr,
          write_style(write_name | write_type | write_statement));
        std::cerr << "\n  " << s << std::endl;
        YYERROR;        
      }
      symbol_table.pop_level();
    }
#line 3533 "../../mli-root/src/database-parser.cc"
    break;

  case 115: // statement: metaformula
#line 1345 "../../mli-root/src/database-parser.yy"
                   { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<formula> > ()->set_bind(); }
#line 3539 "../../mli-root/src/database-parser.cc"
    break;

  case 116: // statement: identifier_declaration metaformula
#line 1346 "../../mli-root/src/database-parser.yy"
                                          {
      val<formula> f(yystack_[0].value.as < val<formula> > ());
      yylhs.value.as < val<formula> > () = f->set_bind();

      if (unused_variable != false) {
        std::set<val<variable>> vs;
        f->contains(vs, occurrence::declared);

        std::set<val<variable>> vr;  // Redundant variables.

        for (auto& i: symbol_table.top()) {
          try {
            val<variable> v(i.second.second);
            if (vs.find(v) == vs.end())
              vr.insert(v);
          }
          catch (std::bad_cast&) {}
        }

        if (!vr.empty()) {
          std::string err;
          if (vr.size() > 1) err += "s";
          err += " ";
          bool it0 = true;

          for (auto& i: vr) {
            if (it0) it0 = false;
            else err += ", ";
            err += i->name;
          }

        std::string ds = "Declared variable" + err + " not used in statement.";

        if (unused_variable != true)
          database_parser::error(yystack_[0].location, "warning: " + ds);
        else
          throw syntax_error(yystack_[0].location, ds);
        }
      }
    }
#line 3584 "../../mli-root/src/database-parser.cc"
    break;

  case 117: // definition_statement: definition
#line 1390 "../../mli-root/src/database-parser.yy"
                  { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<abbreviation> > ()->formula::set_bind(); }
#line 3590 "../../mli-root/src/database-parser.cc"
    break;

  case 118: // definition_statement: identifier_declaration definition
#line 1391 "../../mli-root/src/database-parser.yy"
                                         { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<abbreviation> > ()->formula::set_bind(); }
#line 3596 "../../mli-root/src/database-parser.cc"
    break;

  case 119: // identifier_declaration: declarator_list "."
#line 1396 "../../mli-root/src/database-parser.yy"
                        {}
#line 3602 "../../mli-root/src/database-parser.cc"
    break;

  case 120: // declarator_list: declarator_identifier_list
#line 1401 "../../mli-root/src/database-parser.yy"
                               {}
#line 3608 "../../mli-root/src/database-parser.cc"
    break;

  case 121: // declarator_list: declarator_list declarator_identifier_list
#line 1402 "../../mli-root/src/database-parser.yy"
                                               {}
#line 3614 "../../mli-root/src/database-parser.cc"
    break;

  case 122: // declarator_identifier_list: "identifier constant" identifier_constant_list
#line 1407 "../../mli-root/src/database-parser.yy"
                                                     {}
#line 3620 "../../mli-root/src/database-parser.cc"
    break;

  case 123: // declarator_identifier_list: "identifier variable" identifier_variable_list
#line 1408 "../../mli-root/src/database-parser.yy"
                                                     {}
#line 3626 "../../mli-root/src/database-parser.cc"
    break;

  case 124: // declarator_identifier_list: "identifier function" identifier_function_list
#line 1409 "../../mli-root/src/database-parser.yy"
                                                     {}
#line 3632 "../../mli-root/src/database-parser.cc"
    break;

  case 125: // identifier_function_list: identifier_function_name
#line 1414 "../../mli-root/src/database-parser.yy"
                             {}
#line 3638 "../../mli-root/src/database-parser.cc"
    break;

  case 126: // identifier_function_list: identifier_function_list "," identifier_function_name
#line 1415 "../../mli-root/src/database-parser.yy"
                                                          {}
#line 3644 "../../mli-root/src/database-parser.cc"
    break;

  case 127: // $@15: %empty
#line 1426 "../../mli-root/src/database-parser.yy"
              { current_declared_token = declared_token; }
#line 3650 "../../mli-root/src/database-parser.cc"
    break;

  case 128: // $@16: %empty
#line 1427 "../../mli-root/src/database-parser.yy"
        { bound_variable_type = database_parser::token::function_map_variable; }
#line 3656 "../../mli-root/src/database-parser.cc"
    break;

  case 129: // identifier_function_name: "name" $@15 ":" $@16 "function map variable" "↦" object_formula
#line 1428 "../../mli-root/src/database-parser.yy"
                                                   {
      // Check if name already has top level definition:
      std::optional<symbol_table_value> x0 = symbol_table.find_top(yystack_[6].value.as < std::string > ());
      if (x0) {
        throw syntax_error(yystack_[6].location, "Name " + yystack_[6].value.as < std::string > () + " already defined in this scope as "
          + symbol_name((symbol_kind_type)x0->first) + ".");
      }

      symbol_table.insert(yystack_[6].value.as < std::string > (), {current_declared_token,
        val<function_map>(make, yystack_[2].value.as < val<variable> > (), yystack_[0].value.as < val<formula> > ())});
    }
#line 3672 "../../mli-root/src/database-parser.cc"
    break;

  case 130: // identifier_constant_list: identifier_constant_name
#line 1461 "../../mli-root/src/database-parser.yy"
                             {}
#line 3678 "../../mli-root/src/database-parser.cc"
    break;

  case 131: // identifier_constant_list: identifier_constant_list "," identifier_constant_name
#line 1462 "../../mli-root/src/database-parser.yy"
                                                          {}
#line 3684 "../../mli-root/src/database-parser.cc"
    break;

  case 132: // identifier_constant_name: "name"
#line 1467 "../../mli-root/src/database-parser.yy"
              {
      // Check if name already has top level definition:
      std::optional<symbol_table_value> x0 = symbol_table.find_top(yystack_[0].value.as < std::string > ());
      if (x0) {
        throw syntax_error(yystack_[0].location, "Name " + yystack_[0].value.as < std::string > () + " already defined in this scope as "
          + symbol_name((symbol_kind_type)x0->first) + ".");
      }

      symbol_table.insert(yystack_[0].value.as < std::string > (), {declared_token,
        val<constant>(make, yystack_[0].value.as < std::string > (), constant::type(declared_type))});
    }
#line 3700 "../../mli-root/src/database-parser.cc"
    break;

  case 133: // identifier_variable_list: identifier_variable_name
#line 1482 "../../mli-root/src/database-parser.yy"
                             {}
#line 3706 "../../mli-root/src/database-parser.cc"
    break;

  case 134: // identifier_variable_list: identifier_variable_list "," identifier_variable_name
#line 1483 "../../mli-root/src/database-parser.yy"
                                                          {}
#line 3712 "../../mli-root/src/database-parser.cc"
    break;

  case 135: // identifier_variable_name: "name"
#line 1488 "../../mli-root/src/database-parser.yy"
              {
      // Check if name already has top level definition:
      std::optional<symbol_table_value> x0 = symbol_table.find_top(yystack_[0].value.as < std::string > ());
      if (x0) {
        throw syntax_error(yystack_[0].location, "Name " + yystack_[0].value.as < std::string > () + " already defined in this scope as "
          + symbol_name((symbol_kind_type)x0->first) + ".");
      }

      symbol_table.insert(yystack_[0].value.as < std::string > (), {declared_token,
       val<variable>(make, yystack_[0].value.as < std::string > (), variable::ordinary_, variable::type(declared_type), -1)});
    }
#line 3728 "../../mli-root/src/database-parser.cc"
    break;

  case 136: // identifier_variable_name: "°" "name"
#line 1499 "../../mli-root/src/database-parser.yy"
                  {
      // Check if name already has top level definition:
      std::optional<symbol_table_value> x0 = symbol_table.find_top(yystack_[0].value.as < std::string > ());
      if (x0) {
        throw syntax_error(yystack_[0].location, "Name " + yystack_[0].value.as < std::string > () + " already defined in this scope as "
          + symbol_name((symbol_kind_type)x0->first) + ".");
      }

      symbol_table.insert(yystack_[0].value.as < std::string > (), {declared_token,
        val<variable>(make, yystack_[0].value.as < std::string > (), variable::limited_, variable::type(declared_type), -1)});
    }
#line 3744 "../../mli-root/src/database-parser.cc"
    break;

  case 137: // identifier_variable_name: "•" "name"
#line 1510 "../../mli-root/src/database-parser.yy"
                  {
      // Check if name already has top level definition:
      std::optional<symbol_table_value> x0 = symbol_table.find_top(yystack_[0].value.as < std::string > ());
      if (x0) {
        throw syntax_error(yystack_[0].location, "Name " + yystack_[0].value.as < std::string > () + " already defined in this scope as "
          + symbol_name((symbol_kind_type)x0->first) + ".");
      }

      symbol_table.insert(yystack_[0].value.as < std::string > (), {declared_token,
        val<variable>(make, yystack_[0].value.as < std::string > (), variable::term_, variable::type(declared_type), -1)});
    }
#line 3760 "../../mli-root/src/database-parser.cc"
    break;

  case 138: // definition: metaformula_definition
#line 1525 "../../mli-root/src/database-parser.yy"
                              { yylhs.value.as < val<abbreviation> > () = yystack_[0].value.as < val<abbreviation> > (); }
#line 3766 "../../mli-root/src/database-parser.cc"
    break;

  case 139: // definition: object_formula_definition
#line 1526 "../../mli-root/src/database-parser.yy"
                                 { yylhs.value.as < val<abbreviation> > () = yystack_[0].value.as < val<abbreviation> > (); }
#line 3772 "../../mli-root/src/database-parser.cc"
    break;

  case 140: // definition: term_definition
#line 1527 "../../mli-root/src/database-parser.yy"
                       { yylhs.value.as < val<abbreviation> > () = yystack_[0].value.as < val<abbreviation> > (); }
#line 3778 "../../mli-root/src/database-parser.cc"
    break;

  case 141: // metaformula_definition: pure_metaformula "≔" pure_metaformula
#line 1532 "../../mli-root/src/database-parser.yy"
                                                {
      yylhs.value.as < val<abbreviation> > () = val<abbreviation>(make, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > (), formula::logic, formula_definition_oprec);
    }
#line 3786 "../../mli-root/src/database-parser.cc"
    break;

  case 142: // metaformula_definition: pure_metaformula "≕" pure_metaformula
#line 1535 "../../mli-root/src/database-parser.yy"
                                                {
      yylhs.value.as < val<abbreviation> > () = val<abbreviation>(make, yystack_[0].value.as < val<formula> > (), yystack_[2].value.as < val<formula> > (), formula::logic, formula_definition_oprec);
  }
#line 3794 "../../mli-root/src/database-parser.cc"
    break;

  case 143: // object_formula_definition: object_formula "≔" object_formula
#line 1547 "../../mli-root/src/database-parser.yy"
                                            {
      yylhs.value.as < val<abbreviation> > () = val<abbreviation>(make, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > (), formula::logic, formula_definition_oprec);
    }
#line 3802 "../../mli-root/src/database-parser.cc"
    break;

  case 144: // object_formula_definition: object_formula "≕" object_formula
#line 1550 "../../mli-root/src/database-parser.yy"
                                            {
      yylhs.value.as < val<abbreviation> > () = val<abbreviation>(make, yystack_[0].value.as < val<formula> > (), yystack_[2].value.as < val<formula> > (), formula::logic, formula_definition_oprec);
  }
#line 3810 "../../mli-root/src/database-parser.cc"
    break;

  case 145: // term_definition: term "≔" term
#line 1562 "../../mli-root/src/database-parser.yy"
                        {
      yylhs.value.as < val<abbreviation> > () = val<abbreviation>(make, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > (), formula::object, term_definition_oprec);
    }
#line 3818 "../../mli-root/src/database-parser.cc"
    break;

  case 146: // term_definition: term "≕" term
#line 1571 "../../mli-root/src/database-parser.yy"
                        {
      yylhs.value.as < val<abbreviation> > () = val<abbreviation>(make, yystack_[0].value.as < val<formula> > (), yystack_[2].value.as < val<formula> > (), formula::object, term_definition_oprec);
  }
#line 3826 "../../mli-root/src/database-parser.cc"
    break;

  case 147: // metaformula: pure_metaformula
#line 1578 "../../mli-root/src/database-parser.yy"
                        { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<formula> > (); }
#line 3832 "../../mli-root/src/database-parser.cc"
    break;

  case 148: // metaformula: object_formula
#line 1579 "../../mli-root/src/database-parser.yy"
                      { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<formula> > (); }
#line 3838 "../../mli-root/src/database-parser.cc"
    break;

  case 149: // pure_metaformula: atomic_metaformula
#line 1584 "../../mli-root/src/database-parser.yy"
                          { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<formula> > (); }
#line 3844 "../../mli-root/src/database-parser.cc"
    break;

  case 150: // pure_metaformula: special_metaformula
#line 1585 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<formula> > (); }
#line 3850 "../../mli-root/src/database-parser.cc"
    break;

  case 151: // pure_metaformula: "~" metaformula
#line 1586 "../../mli-root/src/database-parser.yy"
                       {
      yylhs.value.as < val<formula> > () = val<metanot>(make, yystack_[0].value.as < val<formula> > ());
    }
#line 3858 "../../mli-root/src/database-parser.cc"
    break;

  case 152: // pure_metaformula: metaformula ";" metaformula
#line 1589 "../../mli-root/src/database-parser.yy"
                                      {
      yylhs.value.as < val<formula> > () = concatenate(yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
    }
#line 3866 "../../mli-root/src/database-parser.cc"
    break;

  case 153: // pure_metaformula: metaformula "," metaformula
#line 1592 "../../mli-root/src/database-parser.yy"
                                      {
      yylhs.value.as < val<formula> > () = concatenate(yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
    }
#line 3874 "../../mli-root/src/database-parser.cc"
    break;

  case 154: // pure_metaformula: metaformula "⊩" optional_superscript_natural_number_value optional_varied_variable_matrix optional_varied_in_reduction_variable_sequence metaformula
#line 1597 "../../mli-root/src/database-parser.yy"
                     {

      size_type k = (size_type)yystack_[3].value.as < integer > ();

      if (k < 1)
        k = 2;
      else
        k += 2;

      val<inference> i(make, yystack_[0].value.as < val<formula> > (), yystack_[5].value.as < val<formula> > (), metalevel_t(k));

      i->varied_ = yystack_[2].value.as < varied_type > ();
      i->varied_in_reduction_ = yystack_[1].value.as < varied_sequence_type > ();

      // Check that varied and invariable indices given do not exceed
      // exceed the conclusion (head) and premise (body) sizes:

      formula_sequence* hp = dyn_cast<formula_sequence*>(i->head_);
      size_type n_head = (hp == nullptr)? 1 : hp->formulas_.size();

      formula_sequence* bp = dyn_cast<formula_sequence*>(i->body_);
      size_type n_body = (bp == nullptr)? 1 : bp->formulas_.size();


      if (!i->varied_.empty()) {
        // Max values of varied conclusion and premise indices.

        // As the conclusions are sorted by index, the max value is the last one:
        size_type vc_max = i->varied_.rbegin()->first;

        size_type vp_max = 0;
        for (auto& i: i->varied_) {
          size_type n = i.second.rbegin()->first;
          if (n > vp_max) vp_max = n;
        }

        if (vc_max >= n_head)
          throw syntax_error(yystack_[2].location,
            "inference varied variable conclusion index " + std::to_string(vc_max)
            + " must be less than the number of conclusions " + std::to_string(n_head) + ".");

        if (vp_max >= n_body)
          throw syntax_error(yystack_[2].location,
            "inference varied variable premise index " + std::to_string(vp_max)
            + " must be less than the number of premises " + std::to_string(n_body) + ".");
      }

      yylhs.value.as < val<formula> > () = i;
    }
#line 3928 "../../mli-root/src/database-parser.cc"
    break;

  case 155: // pure_metaformula: metaformula "⊢" optional_superscript_natural_number_value optional_varied_variable_matrix optional_varied_in_reduction_variable_sequence metaformula
#line 1660 "../../mli-root/src/database-parser.yy"
                     {

      size_type k = (size_type)yystack_[3].value.as < integer > ();

      if (k < 1)
        k = 1;

      val<inference> i(make, yystack_[0].value.as < val<formula> > (), yystack_[5].value.as < val<formula> > (), metalevel_t(k));

      i->varied_ = yystack_[2].value.as < varied_type > ();
      i->varied_in_reduction_ = yystack_[1].value.as < varied_sequence_type > ();

      // Check that varied and invariable indices given do not exceed
      // exceed the conclusion (head) and premise (body) sizes:

      formula_sequence* hp = dyn_cast<formula_sequence*>(i->head_);
      size_type n_head = (hp == nullptr)? 1 : hp->formulas_.size();

      formula_sequence* bp = dyn_cast<formula_sequence*>(i->body_);
      size_type n_body = (bp == nullptr)? 1 : bp->formulas_.size();


      if (!i->varied_.empty()) {
        // Max values of varied conclusion and premise indices.

        // As the conclusions are sorted by index, the max value is the last one:
        size_type vc_max = i->varied_.rbegin()->first;

        size_type vp_max = 0;
        for (auto& i: i->varied_) {
          size_type n = i.second.rbegin()->first;
          if (n > vp_max) vp_max = n;
        }

        if (vc_max >= n_head)
          throw syntax_error(yystack_[2].location,
            "inference varied variable conclusion index " + std::to_string(vc_max)
            + " must be less than the number of conclusions " + std::to_string(n_head) + ".");

        if (vp_max >= n_body)
          throw syntax_error(yystack_[2].location,
            "inference varied variable premise index " + std::to_string(vp_max)
            + " must be less than the number of premises " + std::to_string(n_body) + ".");
      }

      yylhs.value.as < val<formula> > () = i;
    }
#line 3980 "../../mli-root/src/database-parser.cc"
    break;

  case 156: // pure_metaformula: "⊢" metaformula
#line 1714 "../../mli-root/src/database-parser.yy"
                       { yylhs.value.as < val<formula> > () = val<inference>(make, yystack_[0].value.as < val<formula> > ()); }
#line 3986 "../../mli-root/src/database-parser.cc"
    break;

  case 157: // pure_metaformula: "(" pure_metaformula ")"
#line 1716 "../../mli-root/src/database-parser.yy"
                                { yylhs.value.as < val<formula> > () = yystack_[1].value.as < val<formula> > (); }
#line 3992 "../../mli-root/src/database-parser.cc"
    break;

  case 158: // pure_metaformula: simple_metaformula metaformula_substitution_sequence
#line 1718 "../../mli-root/src/database-parser.yy"
   { yylhs.value.as < val<formula> > () = val<substitution_formula>(make, yystack_[0].value.as < val<substitution> > (), yystack_[1].value.as < val<formula> > ()); }
#line 3998 "../../mli-root/src/database-parser.cc"
    break;

  case 159: // optional_varied_variable_matrix: %empty
#line 1723 "../../mli-root/src/database-parser.yy"
           {}
#line 4004 "../../mli-root/src/database-parser.cc"
    break;

  case 160: // optional_varied_variable_matrix: "⁽" varied_variable_conclusions "⁾"
#line 1724 "../../mli-root/src/database-parser.yy"
                                            { yylhs.value.as < varied_type > () = yystack_[1].value.as < varied_type > (); }
#line 4010 "../../mli-root/src/database-parser.cc"
    break;

  case 161: // optional_varied_variable_matrix: "⁽" varied_variable_premises "⁾"
#line 1725 "../../mli-root/src/database-parser.yy"
                                            { yylhs.value.as < varied_type > ()[0].insert(yystack_[1].value.as < varied_sequence_type > ().begin(), yystack_[1].value.as < varied_sequence_type > ().end()); }
#line 4016 "../../mli-root/src/database-parser.cc"
    break;

  case 162: // optional_varied_variable_matrix: "⁽" varied_variable_set "⁾"
#line 1726 "../../mli-root/src/database-parser.yy"
                                            { yylhs.value.as < varied_type > ()[0][0].insert(yystack_[1].value.as < variable::set > ().begin(), yystack_[1].value.as < variable::set > ().end()); }
#line 4022 "../../mli-root/src/database-parser.cc"
    break;

  case 163: // varied_variable_conclusions: varied_variable_conclusion
#line 1730 "../../mli-root/src/database-parser.yy"
                                  { yylhs.value.as < varied_type > ().emplace(yystack_[0].value.as < std::pair<size_type, varied_sequence_type> > ()); }
#line 4028 "../../mli-root/src/database-parser.cc"
    break;

  case 164: // varied_variable_conclusions: varied_variable_conclusions ";" varied_variable_conclusion
#line 1732 "../../mli-root/src/database-parser.yy"
  { yylhs.value.as < varied_type > () = yystack_[2].value.as < varied_type > (); yylhs.value.as < varied_type > ().emplace(yystack_[0].value.as < std::pair<size_type, varied_sequence_type> > ()); }
#line 4034 "../../mli-root/src/database-parser.cc"
    break;

  case 165: // varied_variable_conclusion: "superscript natural number value" varied_variable_premises
#line 1737 "../../mli-root/src/database-parser.yy"
    { yylhs.value.as < std::pair<size_type, varied_sequence_type> > () = std::make_pair((size_type)yystack_[1].value.as < integer > (), yystack_[0].value.as < varied_sequence_type > ()); }
#line 4040 "../../mli-root/src/database-parser.cc"
    break;

  case 166: // varied_variable_premises: varied_variable_premise
#line 1741 "../../mli-root/src/database-parser.yy"
                               {
      yylhs.value.as < varied_sequence_type > ().emplace(yystack_[0].value.as < std::pair<size_type, variable::set> > ());
    }
#line 4048 "../../mli-root/src/database-parser.cc"
    break;

  case 167: // varied_variable_premises: varied_variable_premises "," varied_variable_premise
#line 1744 "../../mli-root/src/database-parser.yy"
                                                                { yylhs.value.as < varied_sequence_type > () = yystack_[2].value.as < varied_sequence_type > (); yylhs.value.as < varied_sequence_type > ().emplace(yystack_[0].value.as < std::pair<size_type, variable::set> > ()); }
#line 4054 "../../mli-root/src/database-parser.cc"
    break;

  case 168: // varied_variable_premise: "superscript natural number value" varied_variable_set
#line 1749 "../../mli-root/src/database-parser.yy"
    { yylhs.value.as < std::pair<size_type, variable::set> > () = std::make_pair((size_type)yystack_[1].value.as < integer > (), yystack_[0].value.as < variable::set > ()); }
#line 4060 "../../mli-root/src/database-parser.cc"
    break;

  case 169: // varied_variable_set: varied_variable
#line 1753 "../../mli-root/src/database-parser.yy"
                       { yylhs.value.as < variable::set > ().emplace(yystack_[0].value.as < val<variable> > ()); }
#line 4066 "../../mli-root/src/database-parser.cc"
    break;

  case 170: // varied_variable_set: varied_variable_set varied_variable
#line 1754 "../../mli-root/src/database-parser.yy"
                                               { yylhs.value.as < variable::set > () = yystack_[1].value.as < variable::set > (); yylhs.value.as < variable::set > ().insert(yystack_[0].value.as < val<variable> > ()); }
#line 4072 "../../mli-root/src/database-parser.cc"
    break;

  case 171: // varied_variable: "object variable"
#line 1758 "../../mli-root/src/database-parser.yy"
                       { yylhs.value.as < val<variable> > () = yystack_[0].value.as < val<variable> > (); }
#line 4078 "../../mli-root/src/database-parser.cc"
    break;

  case 172: // varied_variable: "metaformula variable"
#line 1759 "../../mli-root/src/database-parser.yy"
                            { yylhs.value.as < val<variable> > () = yystack_[0].value.as < val<variable> > (); }
#line 4084 "../../mli-root/src/database-parser.cc"
    break;

  case 173: // optional_varied_in_reduction_variable_sequence: %empty
#line 1764 "../../mli-root/src/database-parser.yy"
           {}
#line 4090 "../../mli-root/src/database-parser.cc"
    break;

  case 174: // optional_varied_in_reduction_variable_sequence: "₍" varied_in_reduction_variable_conclusions "₎"
#line 1765 "../../mli-root/src/database-parser.yy"
                                                         { yylhs.value.as < varied_sequence_type > () = yystack_[1].value.as < varied_sequence_type > (); }
#line 4096 "../../mli-root/src/database-parser.cc"
    break;

  case 175: // optional_varied_in_reduction_variable_sequence: "₍" varied_in_reduction_variable_set "₎"
#line 1766 "../../mli-root/src/database-parser.yy"
                                                         { yylhs.value.as < varied_sequence_type > ()[0].insert(yystack_[1].value.as < variable::set > ().begin(), yystack_[1].value.as < variable::set > ().end()); }
#line 4102 "../../mli-root/src/database-parser.cc"
    break;

  case 176: // varied_in_reduction_variable_conclusions: varied_in_reduction_variable_conclusion
#line 1770 "../../mli-root/src/database-parser.yy"
                                               { yylhs.value.as < varied_sequence_type > ().emplace(yystack_[0].value.as < std::pair<size_type, variable::set> > ()); }
#line 4108 "../../mli-root/src/database-parser.cc"
    break;

  case 177: // varied_in_reduction_variable_conclusions: varied_in_reduction_variable_conclusions ";" varied_in_reduction_variable_conclusion
#line 1772 "../../mli-root/src/database-parser.yy"
    { yylhs.value.as < varied_sequence_type > () = yystack_[2].value.as < varied_sequence_type > (); yylhs.value.as < varied_sequence_type > ().emplace(yystack_[0].value.as < std::pair<size_type, variable::set> > ()); }
#line 4114 "../../mli-root/src/database-parser.cc"
    break;

  case 178: // varied_in_reduction_variable_conclusion: "subscript natural number value" varied_in_reduction_variable_set
#line 1777 "../../mli-root/src/database-parser.yy"
    { yylhs.value.as < std::pair<size_type, variable::set> > () = std::make_pair((size_type)yystack_[1].value.as < integer > (), yystack_[0].value.as < variable::set > ()); }
#line 4120 "../../mli-root/src/database-parser.cc"
    break;

  case 179: // varied_in_reduction_variable_set: varied_in_reduction_variable
#line 1782 "../../mli-root/src/database-parser.yy"
                                    { yylhs.value.as < variable::set > ().emplace(yystack_[0].value.as < val<variable> > ()); }
#line 4126 "../../mli-root/src/database-parser.cc"
    break;

  case 180: // varied_in_reduction_variable_set: varied_in_reduction_variable_set varied_in_reduction_variable
#line 1783 "../../mli-root/src/database-parser.yy"
                                                                         { yylhs.value.as < variable::set > () = yystack_[1].value.as < variable::set > (); yylhs.value.as < variable::set > ().emplace(yystack_[0].value.as < val<variable> > ()); }
#line 4132 "../../mli-root/src/database-parser.cc"
    break;

  case 181: // varied_in_reduction_variable: "object variable"
#line 1787 "../../mli-root/src/database-parser.yy"
                       { yylhs.value.as < val<variable> > () = yystack_[0].value.as < val<variable> > (); }
#line 4138 "../../mli-root/src/database-parser.cc"
    break;

  case 182: // varied_in_reduction_variable: "metaformula variable"
#line 1788 "../../mli-root/src/database-parser.yy"
                            { yylhs.value.as < val<variable> > () = yystack_[0].value.as < val<variable> > (); }
#line 4144 "../../mli-root/src/database-parser.cc"
    break;

  case 183: // simple_metaformula: "metaformula variable"
#line 1793 "../../mli-root/src/database-parser.yy"
                            { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<variable> > (); }
#line 4150 "../../mli-root/src/database-parser.cc"
    break;

  case 184: // simple_metaformula: "(" pure_metaformula ")"
#line 1794 "../../mli-root/src/database-parser.yy"
                                { yylhs.value.as < val<formula> > () = yystack_[1].value.as < val<formula> > (); }
#line 4156 "../../mli-root/src/database-parser.cc"
    break;

  case 185: // atomic_metaformula: "metaformula variable"
#line 1799 "../../mli-root/src/database-parser.yy"
                            { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<variable> > (); }
#line 4162 "../../mli-root/src/database-parser.cc"
    break;

  case 186: // atomic_metaformula: metapredicate
#line 1800 "../../mli-root/src/database-parser.yy"
                     { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<formula> > (); }
#line 4168 "../../mli-root/src/database-parser.cc"
    break;

  case 187: // special_metaformula: meta_object_free "≢" meta_object_free
#line 1812 "../../mli-root/src/database-parser.yy"
                                                {
      yylhs.value.as < val<formula> > () = val<objectidentical>(make, val<variable>(yystack_[2].value.as < val<variable> > ()), val<variable>(yystack_[0].value.as < val<variable> > ()), false);
    }
#line 4176 "../../mli-root/src/database-parser.cc"
    break;

  case 188: // special_metaformula: meta_object_free "free in" "metaformula variable"
#line 1815 "../../mli-root/src/database-parser.yy"
                                                          {
      yylhs.value.as < val<formula> > () = val<free_in_object>(make, val<variable>(yystack_[2].value.as < val<variable> > ()), yystack_[0].value.as < val<variable> > (), true);
    }
#line 4184 "../../mli-root/src/database-parser.cc"
    break;

  case 189: // special_metaformula: meta_object_free "free in" object_formula
#line 1818 "../../mli-root/src/database-parser.yy"
                                                    {
      yylhs.value.as < val<formula> > () = val<free_in_object>(make, val<variable>(yystack_[2].value.as < val<variable> > ()), yystack_[0].value.as < val<formula> > (), true);
    }
#line 4192 "../../mli-root/src/database-parser.cc"
    break;

  case 190: // special_metaformula: meta_object_free "free in" term
#line 1821 "../../mli-root/src/database-parser.yy"
                                          {
      yylhs.value.as < val<formula> > () = val<free_in_object>(make, val<variable>(yystack_[2].value.as < val<variable> > ()), yystack_[0].value.as < val<formula> > (), true);
    }
#line 4200 "../../mli-root/src/database-parser.cc"
    break;

  case 191: // special_metaformula: meta_object_free "not" "free in" "metaformula variable"
#line 1824 "../../mli-root/src/database-parser.yy"
                                                                {
      yylhs.value.as < val<formula> > () = val<free_in_object>(make, val<variable>(yystack_[3].value.as < val<variable> > ()), yystack_[0].value.as < val<variable> > (), false);
    }
#line 4208 "../../mli-root/src/database-parser.cc"
    break;

  case 192: // special_metaformula: meta_object_free "not" "free in" object_formula
#line 1827 "../../mli-root/src/database-parser.yy"
                                                          {
      yylhs.value.as < val<formula> > () = val<free_in_object>(make, val<variable>(yystack_[3].value.as < val<variable> > ()), yystack_[0].value.as < val<formula> > (), false);
    }
#line 4216 "../../mli-root/src/database-parser.cc"
    break;

  case 193: // special_metaformula: meta_object_free "not" "free in" term
#line 1830 "../../mli-root/src/database-parser.yy"
                                                {
      yylhs.value.as < val<formula> > () = val<free_in_object>(make, val<variable>(yystack_[3].value.as < val<variable> > ()), yystack_[0].value.as < val<formula> > (), false);
    }
#line 4224 "../../mli-root/src/database-parser.cc"
    break;

  case 194: // special_metaformula: term "free for" meta_object_free "in" object_formula
#line 1833 "../../mli-root/src/database-parser.yy"
                                                                  {
      yylhs.value.as < val<formula> > () = val<free_for_object>(make, yystack_[4].value.as < val<formula> > (), val<variable>(yystack_[2].value.as < val<variable> > ()), yystack_[0].value.as < val<formula> > (), true);
    }
#line 4232 "../../mli-root/src/database-parser.cc"
    break;

  case 195: // special_metaformula: term "free for" meta_object_free "in" term
#line 1836 "../../mli-root/src/database-parser.yy"
                                                        {
      yylhs.value.as < val<formula> > () = val<free_for_object>(make, yystack_[4].value.as < val<formula> > (), val<variable>(yystack_[2].value.as < val<variable> > ()), yystack_[0].value.as < val<formula> > (), true);
    }
#line 4240 "../../mli-root/src/database-parser.cc"
    break;

  case 196: // meta_object_free: "object variable"
#line 1843 "../../mli-root/src/database-parser.yy"
                       { yylhs.value.as < val<variable> > () = yystack_[0].value.as < val<variable> > (); }
#line 4246 "../../mli-root/src/database-parser.cc"
    break;

  case 197: // metapredicate: metapredicate_function
#line 1848 "../../mli-root/src/database-parser.yy"
                              { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<structure> > (); }
#line 4252 "../../mli-root/src/database-parser.cc"
    break;

  case 198: // metapredicate: object_formula "≣" object_formula
#line 1849 "../../mli-root/src/database-parser.yy"
                                            { yylhs.value.as < val<formula> > () = val<identical>(make, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > (), true); }
#line 4258 "../../mli-root/src/database-parser.cc"
    break;

  case 199: // metapredicate: object_formula "≣̷" object_formula
#line 1850 "../../mli-root/src/database-parser.yy"
                                            { yylhs.value.as < val<formula> > () = val<identical>(make, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > (), false); }
#line 4264 "../../mli-root/src/database-parser.cc"
    break;

  case 200: // metapredicate: term "≣" term
#line 1851 "../../mli-root/src/database-parser.yy"
                        { yylhs.value.as < val<formula> > () = val<identical>(make, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > (), true); }
#line 4270 "../../mli-root/src/database-parser.cc"
    break;

  case 201: // metapredicate: term "≣̷" term
#line 1852 "../../mli-root/src/database-parser.yy"
                        { yylhs.value.as < val<formula> > () = val<identical>(make, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > (), false); }
#line 4276 "../../mli-root/src/database-parser.cc"
    break;

  case 202: // metapredicate_function: "metapredicate constant" metapredicate_argument
#line 1857 "../../mli-root/src/database-parser.yy"
                                                        {
      yylhs.value.as < val<structure> > () = val<structure>(make, yystack_[1].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > (),
        structure::predicate, 1_ml, structure::postargument, precedence_t());
    }
#line 4285 "../../mli-root/src/database-parser.cc"
    break;

  case 203: // metapredicate_function: "metaformula variable" metapredicate_argument
#line 1861 "../../mli-root/src/database-parser.yy"
                                                      {
      yylhs.value.as < val<structure> > () = val<structure>(make, yystack_[1].value.as < val<variable> > (), yystack_[0].value.as < val<formula> > (),
        structure::predicate, 1_ml, structure::postargument, precedence_t());
    }
#line 4294 "../../mli-root/src/database-parser.cc"
    break;

  case 204: // metapredicate_argument: "(" metapredicate_argument_body ")"
#line 1869 "../../mli-root/src/database-parser.yy"
                                           { yylhs.value.as < val<formula> > () = yystack_[1].value.as < val<sequence> > (); }
#line 4300 "../../mli-root/src/database-parser.cc"
    break;

  case 205: // metapredicate_argument_body: object_formula
#line 1874 "../../mli-root/src/database-parser.yy"
                      {
      yylhs.value.as < val<sequence> > ()->type_ = sequence::tuple;
      yylhs.value.as < val<sequence> > ()->push_back(yystack_[0].value.as < val<formula> > ());
    }
#line 4309 "../../mli-root/src/database-parser.cc"
    break;

  case 206: // metapredicate_argument_body: metapredicate_argument_body "," object_formula
#line 1878 "../../mli-root/src/database-parser.yy"
                                                         {
      yylhs.value.as < val<sequence> > () = yystack_[2].value.as < val<sequence> > ();
      yylhs.value.as < val<sequence> > ()->push_back(yystack_[0].value.as < val<formula> > ());
    }
#line 4318 "../../mli-root/src/database-parser.cc"
    break;

  case 207: // object_formula: atomic_formula
#line 1886 "../../mli-root/src/database-parser.yy"
                      { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<formula> > (); }
#line 4324 "../../mli-root/src/database-parser.cc"
    break;

  case 208: // object_formula: very_simple_formula formula_substitution_sequence
#line 1887 "../../mli-root/src/database-parser.yy"
                                                            { yylhs.value.as < val<formula> > () = val<substitution_formula>(make, yystack_[0].value.as < val<substitution> > (), yystack_[1].value.as < val<formula> > ()); }
#line 4330 "../../mli-root/src/database-parser.cc"
    break;

  case 209: // object_formula: predicate_function_application
#line 1888 "../../mli-root/src/database-parser.yy"
                                      { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<function_application> > (); }
#line 4336 "../../mli-root/src/database-parser.cc"
    break;

  case 210: // object_formula: logic_formula
#line 1889 "../../mli-root/src/database-parser.yy"
                     { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<formula> > (); }
#line 4342 "../../mli-root/src/database-parser.cc"
    break;

  case 211: // object_formula: "(" object_formula ")"
#line 1890 "../../mli-root/src/database-parser.yy"
                              { yylhs.value.as < val<formula> > () = yystack_[1].value.as < val<formula> > (); }
#line 4348 "../../mli-root/src/database-parser.cc"
    break;

  case 212: // object_formula: quantized_formula
#line 1891 "../../mli-root/src/database-parser.yy"
                         { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<bound_formula> > (); }
#line 4354 "../../mli-root/src/database-parser.cc"
    break;

  case 213: // object_formula: hoare_triple
#line 1892 "../../mli-root/src/database-parser.yy"
                 {}
#line 4360 "../../mli-root/src/database-parser.cc"
    break;

  case 214: // hoare_triple: "{" object_formula "}" code_sequence "{" object_formula "}"
#line 1897 "../../mli-root/src/database-parser.yy"
                                                              {}
#line 4366 "../../mli-root/src/database-parser.cc"
    break;

  case 215: // code_statement: code_term
#line 1908 "../../mli-root/src/database-parser.yy"
              {}
#line 4372 "../../mli-root/src/database-parser.cc"
    break;

  case 216: // code_statement: "{" code_sequence "}"
#line 1909 "../../mli-root/src/database-parser.yy"
                          {}
#line 4378 "../../mli-root/src/database-parser.cc"
    break;

  case 217: // code_sequence: %empty
#line 1914 "../../mli-root/src/database-parser.yy"
           {}
#line 4384 "../../mli-root/src/database-parser.cc"
    break;

  case 218: // code_sequence: code_term
#line 1915 "../../mli-root/src/database-parser.yy"
              {}
#line 4390 "../../mli-root/src/database-parser.cc"
    break;

  case 219: // code_sequence: code_sequence ";" code_term
#line 1916 "../../mli-root/src/database-parser.yy"
                                {}
#line 4396 "../../mli-root/src/database-parser.cc"
    break;

  case 220: // code_term: "code variable"
#line 1921 "../../mli-root/src/database-parser.yy"
                 {}
#line 4402 "../../mli-root/src/database-parser.cc"
    break;

  case 221: // code_term: "∅"
#line 1922 "../../mli-root/src/database-parser.yy"
       {}
#line 4408 "../../mli-root/src/database-parser.cc"
    break;

  case 222: // code_term: "object variable" "≔" term
#line 1923 "../../mli-root/src/database-parser.yy"
                            {}
#line 4414 "../../mli-root/src/database-parser.cc"
    break;

  case 223: // code_term: "if" object_formula "then" code_statement "else" code_statement
#line 1924 "../../mli-root/src/database-parser.yy"
                                                                   {}
#line 4420 "../../mli-root/src/database-parser.cc"
    break;

  case 224: // code_term: "while" object_formula "do" code_statement
#line 1925 "../../mli-root/src/database-parser.yy"
                                              {}
#line 4426 "../../mli-root/src/database-parser.cc"
    break;

  case 225: // very_simple_formula: "object formula variable"
#line 1930 "../../mli-root/src/database-parser.yy"
                               { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<variable> > (); }
#line 4432 "../../mli-root/src/database-parser.cc"
    break;

  case 226: // very_simple_formula: "atom variable"
#line 1931 "../../mli-root/src/database-parser.yy"
                     { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<variable> > (); }
#line 4438 "../../mli-root/src/database-parser.cc"
    break;

  case 227: // very_simple_formula: "(" object_formula ")"
#line 1932 "../../mli-root/src/database-parser.yy"
                              { yylhs.value.as < val<formula> > () = yystack_[1].value.as < val<formula> > (); }
#line 4444 "../../mli-root/src/database-parser.cc"
    break;

  case 228: // quantized_formula: quantizer_declaration quantized_body
#line 1937 "../../mli-root/src/database-parser.yy"
                                               {
      symbol_table.pop_level();
      variable_list& vsr = dyn_cast<variable_list&>(yystack_[1].value.as < val<variable_list> > ());
      val<bound_formula> bf(make, vsr, yystack_[0].value.as < val<formula> > ());
      bf->excluded1_.insert(vsr.excluded1_.begin(), vsr.excluded1_.end());
      yylhs.value.as < val<bound_formula> > () = bf;
    }
#line 4456 "../../mli-root/src/database-parser.cc"
    break;

  case 229: // quantized_formula: quantizer_declaration optional_in_term ":" object_formula
#line 1944 "../../mli-root/src/database-parser.yy"
                                                                       {
      symbol_table.pop_level();
      variable_list& vsr = dyn_cast<variable_list&>(yystack_[3].value.as < val<variable_list> > ());
      val<bound_formula> bf(make, vsr, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
      bf->excluded1_.insert(vsr.excluded1_.begin(), vsr.excluded1_.end());
      yylhs.value.as < val<bound_formula> > () = bf;
    }
#line 4468 "../../mli-root/src/database-parser.cc"
    break;

  case 230: // quantized_formula: quantizer_declaration optional_in_term quantized_formula
#line 1951 "../../mli-root/src/database-parser.yy"
                                                                      {
      symbol_table.pop_level();
      variable_list& vsr = dyn_cast<variable_list&>(yystack_[2].value.as < val<variable_list> > ());
      val<bound_formula> bf(make, vsr, yystack_[1].value.as < val<formula> > (), yystack_[0].value.as < val<bound_formula> > ());
      bf->excluded1_.insert(vsr.excluded1_.begin(), vsr.excluded1_.end());
      yylhs.value.as < val<bound_formula> > () = bf;
    }
#line 4480 "../../mli-root/src/database-parser.cc"
    break;

  case 231: // simple_formula: "object formula variable"
#line 1962 "../../mli-root/src/database-parser.yy"
                               { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<variable> > (); }
#line 4486 "../../mli-root/src/database-parser.cc"
    break;

  case 232: // simple_formula: "atom variable"
#line 1963 "../../mli-root/src/database-parser.yy"
                     { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<variable> > (); }
#line 4492 "../../mli-root/src/database-parser.cc"
    break;

  case 233: // simple_formula: predicate_expression
#line 1964 "../../mli-root/src/database-parser.yy"
                            { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<structure> > (); }
#line 4498 "../../mli-root/src/database-parser.cc"
    break;

  case 234: // simple_formula: "(" object_formula ")"
#line 1965 "../../mli-root/src/database-parser.yy"
                              { yylhs.value.as < val<formula> > () = yystack_[1].value.as < val<formula> > (); }
#line 4504 "../../mli-root/src/database-parser.cc"
    break;

  case 235: // simple_formula: quantized_formula
#line 1966 "../../mli-root/src/database-parser.yy"
                         { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<bound_formula> > (); }
#line 4510 "../../mli-root/src/database-parser.cc"
    break;

  case 236: // quantized_body: atomic_formula
#line 1972 "../../mli-root/src/database-parser.yy"
                      { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<formula> > (); }
#line 4516 "../../mli-root/src/database-parser.cc"
    break;

  case 237: // quantized_body: "(" object_formula ")"
#line 1973 "../../mli-root/src/database-parser.yy"
                              { yylhs.value.as < val<formula> > () = yystack_[1].value.as < val<formula> > (); }
#line 4522 "../../mli-root/src/database-parser.cc"
    break;

  case 238: // atomic_formula: "atom constant"
#line 1977 "../../mli-root/src/database-parser.yy"
                     { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<constant> > (); }
#line 4528 "../../mli-root/src/database-parser.cc"
    break;

  case 239: // atomic_formula: "object formula variable"
#line 1978 "../../mli-root/src/database-parser.yy"
                               { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<variable> > (); }
#line 4534 "../../mli-root/src/database-parser.cc"
    break;

  case 240: // atomic_formula: "atom variable"
#line 1979 "../../mli-root/src/database-parser.yy"
                     { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<variable> > (); }
#line 4540 "../../mli-root/src/database-parser.cc"
    break;

  case 241: // atomic_formula: predicate
#line 1980 "../../mli-root/src/database-parser.yy"
                 { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<formula> > (); }
#line 4546 "../../mli-root/src/database-parser.cc"
    break;

  case 242: // predicate: predicate_expression
#line 1986 "../../mli-root/src/database-parser.yy"
                            { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<structure> > (); }
#line 4552 "../../mli-root/src/database-parser.cc"
    break;

  case 243: // predicate: term "=" term
#line 1987 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, equal_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4558 "../../mli-root/src/database-parser.cc"
    break;

  case 244: // predicate: term "≠" term
#line 1988 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, not_equal_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4564 "../../mli-root/src/database-parser.cc"
    break;

  case 245: // predicate: term "∣" term
#line 1991 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, equal_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4570 "../../mli-root/src/database-parser.cc"
    break;

  case 246: // predicate: term "∤" term
#line 1992 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, not_equal_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4576 "../../mli-root/src/database-parser.cc"
    break;

  case 247: // predicate: term "<" term
#line 1995 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, less_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4582 "../../mli-root/src/database-parser.cc"
    break;

  case 248: // predicate: term ">" term
#line 1996 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, greater_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4588 "../../mli-root/src/database-parser.cc"
    break;

  case 249: // predicate: term "≤" term
#line 1997 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, less_or_equal_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4594 "../../mli-root/src/database-parser.cc"
    break;

  case 250: // predicate: term "≥" term
#line 1998 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, greater_or_equal_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4600 "../../mli-root/src/database-parser.cc"
    break;

  case 251: // predicate: term "≮" term
#line 1999 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, not_less_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4606 "../../mli-root/src/database-parser.cc"
    break;

  case 252: // predicate: term "≯" term
#line 2000 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, not_greater_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4612 "../../mli-root/src/database-parser.cc"
    break;

  case 253: // predicate: term "≰" term
#line 2001 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, not_less_or_equal_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4618 "../../mli-root/src/database-parser.cc"
    break;

  case 254: // predicate: term "≱" term
#line 2002 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, not_greater_or_equal_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4624 "../../mli-root/src/database-parser.cc"
    break;

  case 255: // predicate: term "∈" term
#line 2004 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, in_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4630 "../../mli-root/src/database-parser.cc"
    break;

  case 256: // predicate: term "∉" term
#line 2005 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, not_in_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4636 "../../mli-root/src/database-parser.cc"
    break;

  case 257: // predicate: term "⊆" term
#line 2006 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, subset_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4642 "../../mli-root/src/database-parser.cc"
    break;

  case 258: // predicate: term "⊊" term
#line 2007 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, proper_subset_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4648 "../../mli-root/src/database-parser.cc"
    break;

  case 259: // predicate: term "⊇" term
#line 2008 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, superset_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4654 "../../mli-root/src/database-parser.cc"
    break;

  case 260: // predicate: term "⊋" term
#line 2009 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::predicate, 0_ml, structure::infix, proper_superset_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ()); }
#line 4660 "../../mli-root/src/database-parser.cc"
    break;

  case 261: // $@17: %empty
#line 2010 "../../mli-root/src/database-parser.yy"
          { symbol_table.push_level(false); bound_variable_type = database_parser::token::is_set_variable; }
#line 4666 "../../mli-root/src/database-parser.cc"
    break;

  case 262: // $@18: %empty
#line 2011 "../../mli-root/src/database-parser.yy"
                               { bound_variable_type = free_variable_context; }
#line 4672 "../../mli-root/src/database-parser.cc"
    break;

  case 263: // predicate: "Set" $@17 "₍" "Set variable" "₎" $@18 simple_formula
#line 2012 "../../mli-root/src/database-parser.yy"
                       {
      symbol_table.pop_level();
      yylhs.value.as < val<formula> > () = val<bound_formula>(make, val<variable>(yystack_[3].value.as < val<variable> > ()), yystack_[0].value.as < val<formula> > (), bound_formula::is_set_);
    }
#line 4681 "../../mli-root/src/database-parser.cc"
    break;

  case 264: // predicate_expression: predicate_identifier tuple
#line 2020 "../../mli-root/src/database-parser.yy"
                                     {
      yylhs.value.as < val<structure> > () = val<structure>(make, yystack_[1].value.as < val<formula> > (), yystack_[0].value.as < val<sequence> > (), structure::predicate, 0_ml, structure::postargument, precedence_t());
    }
#line 4689 "../../mli-root/src/database-parser.cc"
    break;

  case 265: // predicate_identifier: "predicate constant"
#line 2027 "../../mli-root/src/database-parser.yy"
                          { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<constant> > ();  }
#line 4695 "../../mli-root/src/database-parser.cc"
    break;

  case 266: // predicate_identifier: "predicate variable"
#line 2028 "../../mli-root/src/database-parser.yy"
                          { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<variable> > ();  }
#line 4701 "../../mli-root/src/database-parser.cc"
    break;

  case 267: // optional_superscript_natural_number_value: %empty
#line 2033 "../../mli-root/src/database-parser.yy"
           {}
#line 4707 "../../mli-root/src/database-parser.cc"
    break;

  case 268: // optional_superscript_natural_number_value: "superscript natural number value"
#line 2034 "../../mli-root/src/database-parser.yy"
    { yylhs.value.as < integer > () = yystack_[0].value.as < integer > (); }
#line 4713 "../../mli-root/src/database-parser.cc"
    break;

  case 269: // logic_formula: "¬" optional_superscript_natural_number_value object_formula
#line 2046 "../../mli-root/src/database-parser.yy"
                                                                          {
      size_type k = (size_type)yystack_[1].value.as < integer > ();

      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[2].value.as < std::string > (), structure::logic, metalevel_t(k),
        structure::prefix, logical_not_oprec, yystack_[0].value.as < val<formula> > ());
    }
#line 4724 "../../mli-root/src/database-parser.cc"
    break;

  case 270: // logic_formula: "⋀" optional_superscript_natural_number_value "metaformula variable"
#line 2052 "../../mli-root/src/database-parser.yy"
                                                                                {
      size_type k = (size_type)yystack_[1].value.as < integer > ();

      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[2].value.as < std::string > (), structure::logic, metalevel_t(k),
        structure::prefix, logical_and_op_oprec, yystack_[0].value.as < val<variable> > ());
    }
#line 4735 "../../mli-root/src/database-parser.cc"
    break;

  case 271: // logic_formula: "⋁" optional_superscript_natural_number_value "metaformula variable"
#line 2058 "../../mli-root/src/database-parser.yy"
                                                                                {
      size_type k = (size_type)yystack_[1].value.as < integer > ();

      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[2].value.as < std::string > (), structure::logic, metalevel_t(k),
        structure::prefix, logical_or_op_oprec, yystack_[0].value.as < val<variable> > ());
    }
#line 4746 "../../mli-root/src/database-parser.cc"
    break;

  case 272: // logic_formula: object_formula "∨" optional_superscript_natural_number_value object_formula
#line 2064 "../../mli-root/src/database-parser.yy"
                                                                                            {
      size_type k = (size_type)yystack_[1].value.as < integer > ();

      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[2].value.as < std::string > (), structure::logic, metalevel_t(k),
        structure::infix, logical_or_oprec, yystack_[3].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
    }
#line 4757 "../../mli-root/src/database-parser.cc"
    break;

  case 273: // logic_formula: object_formula "∧" optional_superscript_natural_number_value object_formula
#line 2070 "../../mli-root/src/database-parser.yy"
                                                                                            {
      size_type k = (size_type)yystack_[1].value.as < integer > ();

      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[2].value.as < std::string > (), structure::logic, metalevel_t(k),
        structure::infix, logical_and_oprec, yystack_[3].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
    }
#line 4768 "../../mli-root/src/database-parser.cc"
    break;

  case 274: // logic_formula: object_formula "⇒" optional_superscript_natural_number_value object_formula
#line 2076 "../../mli-root/src/database-parser.yy"
                                                                                            {
      size_type k = (size_type)yystack_[1].value.as < integer > ();

      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[2].value.as < std::string > (), structure::logic, metalevel_t(k),
        structure::infix, implies_oprec, yystack_[3].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
    }
#line 4779 "../../mli-root/src/database-parser.cc"
    break;

  case 275: // logic_formula: object_formula "⇐" optional_superscript_natural_number_value object_formula
#line 2082 "../../mli-root/src/database-parser.yy"
                                                                                            {
      size_type k = (size_type)yystack_[1].value.as < integer > ();

      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[2].value.as < std::string > (), structure::logic, metalevel_t(k),
        structure::infix, impliedby_oprec, yystack_[3].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
    }
#line 4790 "../../mli-root/src/database-parser.cc"
    break;

  case 276: // logic_formula: object_formula "⇔" optional_superscript_natural_number_value object_formula
#line 2088 "../../mli-root/src/database-parser.yy"
                                                                                            {
      size_type k = (size_type)yystack_[1].value.as < integer > ();

      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[2].value.as < std::string > (), structure::logic, metalevel_t(k),
        structure::infix, equivalent_oprec, yystack_[3].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
    }
#line 4801 "../../mli-root/src/database-parser.cc"
    break;

  case 277: // logic_formula: prefix_logic_formula
#line 2094 "../../mli-root/src/database-parser.yy"
                            { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<formula> > ();  }
#line 4807 "../../mli-root/src/database-parser.cc"
    break;

  case 278: // prefix_logic_formula: "prefix formula variable"
#line 2099 "../../mli-root/src/database-parser.yy"
                               { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<variable> > (); }
#line 4813 "../../mli-root/src/database-parser.cc"
    break;

  case 279: // prefix_logic_formula: prefix_not_key prefix_logic_formula
#line 2100 "../../mli-root/src/database-parser.yy"
                                              {
      yylhs.value.as < val<formula> > () = val<structure>(make, "¬", structure::logic, 0_ml,
        structure::prefix, logical_not_oprec, yystack_[0].value.as < val<formula> > ());
    }
#line 4822 "../../mli-root/src/database-parser.cc"
    break;

  case 280: // prefix_logic_formula: prefix_or_key prefix_logic_formula prefix_logic_formula
#line 2104 "../../mli-root/src/database-parser.yy"
                                                                     {
      yylhs.value.as < val<formula> > () = val<structure>(make, "∨", structure::logic, 0_ml,
        structure::infix, logical_or_oprec, yystack_[1].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
    }
#line 4831 "../../mli-root/src/database-parser.cc"
    break;

  case 281: // prefix_logic_formula: prefix_and_key prefix_logic_formula prefix_logic_formula
#line 2108 "../../mli-root/src/database-parser.yy"
                                                                      {
      yylhs.value.as < val<formula> > () = val<structure>(make, "∧", structure::logic, 0_ml,
        structure::infix, logical_and_oprec, yystack_[1].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
    }
#line 4840 "../../mli-root/src/database-parser.cc"
    break;

  case 282: // prefix_logic_formula: prefix_implies_key prefix_logic_formula prefix_logic_formula
#line 2112 "../../mli-root/src/database-parser.yy"
                                                                          {
      yylhs.value.as < val<formula> > () = val<structure>(make, "⇒", structure::logic, 0_ml,
        structure::infix, implies_oprec, yystack_[1].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
    }
#line 4849 "../../mli-root/src/database-parser.cc"
    break;

  case 283: // prefix_logic_formula: prefix_equivalent_key prefix_logic_formula prefix_logic_formula
#line 2116 "../../mli-root/src/database-parser.yy"
                                                                             {
      yylhs.value.as < val<formula> > () = val<structure>(make, "⇔", structure::logic, 0_ml,
        structure::infix, equivalent_oprec, yystack_[1].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
 }
#line 4858 "../../mli-root/src/database-parser.cc"
    break;

  case 284: // quantizer_declaration: quantized_variable_list
#line 2124 "../../mli-root/src/database-parser.yy"
                               { yylhs.value.as < val<variable_list> > () = yystack_[0].value.as < val<variable_list> > (); }
#line 4864 "../../mli-root/src/database-parser.cc"
    break;

  case 285: // quantized_variable_list: all_variable_list
#line 2128 "../../mli-root/src/database-parser.yy"
                         { yylhs.value.as < val<variable_list> > () = yystack_[0].value.as < val<variable_list> > (); }
#line 4870 "../../mli-root/src/database-parser.cc"
    break;

  case 286: // quantized_variable_list: exist_variable_list
#line 2129 "../../mli-root/src/database-parser.yy"
                           { yylhs.value.as < val<variable_list> > () = yystack_[0].value.as < val<variable_list> > (); }
#line 4876 "../../mli-root/src/database-parser.cc"
    break;

  case 287: // all_variable_list: "∀" exclusion_set all_identifier_list
#line 2134 "../../mli-root/src/database-parser.yy"
                                                 {
      auto bfp = dyn_cast<bound_formula*>(yystack_[1].value.as < val<variable_list> > ());
      if (bfp != nullptr) {
        variable_list& vsr = dyn_cast<variable_list&>(yystack_[0].value.as < val<variable_list> > ());
        vsr.excluded1_.insert(bfp->excluded1_.begin(), bfp->excluded1_.end());
      }
      yylhs.value.as < val<variable_list> > () = yystack_[0].value.as < val<variable_list> > ();
    }
#line 4889 "../../mli-root/src/database-parser.cc"
    break;

  case 288: // exist_variable_list: "∃" exclusion_set exist_identifier_list
#line 2146 "../../mli-root/src/database-parser.yy"
                                                   {
      auto bfp = dyn_cast<bound_formula*>(yystack_[1].value.as < val<variable_list> > ());
      if (bfp != nullptr) {
        variable_list& vsr = dyn_cast<variable_list&>(yystack_[0].value.as < val<variable_list> > ());
        vsr.excluded1_.insert(bfp->excluded1_.begin(), bfp->excluded1_.end());
      }
      yylhs.value.as < val<variable_list> > () = yystack_[0].value.as < val<variable_list> > ();
    }
#line 4902 "../../mli-root/src/database-parser.cc"
    break;

  case 289: // exclusion_set: %empty
#line 2158 "../../mli-root/src/database-parser.yy"
           {}
#line 4908 "../../mli-root/src/database-parser.cc"
    break;

  case 290: // $@19: %empty
#line 2159 "../../mli-root/src/database-parser.yy"
        { bound_variable_type = free_variable_context; }
#line 4914 "../../mli-root/src/database-parser.cc"
    break;

  case 291: // exclusion_set: "ₓ" $@19 "₍" exclusion_list "₎"
#line 2160 "../../mli-root/src/database-parser.yy"
                               {
      bound_variable_type = database_parser::token::exist_variable;
      yylhs.value.as < val<variable_list> > () = yystack_[1].value.as < val<variable_list> > ();
    }
#line 4923 "../../mli-root/src/database-parser.cc"
    break;

  case 292: // exclusion_list: "object variable"
#line 2167 "../../mli-root/src/database-parser.yy"
                       { val<bound_formula> vr; vr->excluded1_.insert(yystack_[0].value.as < val<variable> > ()); yylhs.value.as < val<variable_list> > () = vr; }
#line 4929 "../../mli-root/src/database-parser.cc"
    break;

  case 293: // exclusion_list: exclusion_list "object variable"
#line 2168 "../../mli-root/src/database-parser.yy"
                                           {
      val<bound_formula> vr = yystack_[1].value.as < val<variable_list> > ();
      vr->excluded1_.insert(yystack_[0].value.as < val<variable> > ());
      yylhs.value.as < val<variable_list> > () = vr;
    }
#line 4939 "../../mli-root/src/database-parser.cc"
    break;

  case 294: // all_identifier_list: "all variable"
#line 2178 "../../mli-root/src/database-parser.yy"
                    {
      bound_variable_type = free_variable_context;
      yylhs.value.as < val<variable_list> > () = val<variable_list>(make, val<variable>(yystack_[0].value.as < val<variable> > ()), bound_formula::all_);
    }
#line 4948 "../../mli-root/src/database-parser.cc"
    break;

  case 295: // $@20: %empty
#line 2182 "../../mli-root/src/database-parser.yy"
                           { bound_variable_type = token::all_variable; }
#line 4954 "../../mli-root/src/database-parser.cc"
    break;

  case 296: // all_identifier_list: all_identifier_list $@20 "," "all variable"
#line 2183 "../../mli-root/src/database-parser.yy"
                          {
      bound_variable_type = free_variable_context;
      yylhs.value.as < val<variable_list> > () = yystack_[3].value.as < val<variable_list> > ();
      yylhs.value.as < val<variable_list> > ()->push_back(val<variable>(yystack_[0].value.as < val<variable> > ()), bound_formula::all_);
    }
#line 4964 "../../mli-root/src/database-parser.cc"
    break;

  case 297: // exist_identifier_list: "exist variable"
#line 2192 "../../mli-root/src/database-parser.yy"
                      {
      bound_variable_type = free_variable_context;
      yylhs.value.as < val<variable_list> > () = val<variable_list>(make, val<variable>(yystack_[0].value.as < val<variable> > ()), bound_formula::exist_);
    }
#line 4973 "../../mli-root/src/database-parser.cc"
    break;

  case 298: // $@21: %empty
#line 2196 "../../mli-root/src/database-parser.yy"
                             { bound_variable_type = database_parser::token::exist_variable; }
#line 4979 "../../mli-root/src/database-parser.cc"
    break;

  case 299: // exist_identifier_list: exist_identifier_list $@21 "," "exist variable"
#line 2197 "../../mli-root/src/database-parser.yy"
                            {
      bound_variable_type = free_variable_context;
      yylhs.value.as < val<variable_list> > () = yystack_[3].value.as < val<variable_list> > ();
      yylhs.value.as < val<variable_list> > ()->push_back(val<variable>(yystack_[0].value.as < val<variable> > ()), bound_formula::exist_);
    }
#line 4989 "../../mli-root/src/database-parser.cc"
    break;

  case 300: // optional_in_term: %empty
#line 2207 "../../mli-root/src/database-parser.yy"
           {}
#line 4995 "../../mli-root/src/database-parser.cc"
    break;

  case 301: // optional_in_term: "∈" term
#line 2208 "../../mli-root/src/database-parser.yy"
                { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<formula> > (); }
#line 5001 "../../mli-root/src/database-parser.cc"
    break;

  case 302: // tuple: "(" tuple_body ")"
#line 2215 "../../mli-root/src/database-parser.yy"
                          { yylhs.value.as < val<sequence> > () = yystack_[1].value.as < val<sequence> > (); }
#line 5007 "../../mli-root/src/database-parser.cc"
    break;

  case 303: // tuple_body: term
#line 2220 "../../mli-root/src/database-parser.yy"
            {
      yylhs.value.as < val<sequence> > ()->type_ = sequence::tuple;
      yylhs.value.as < val<sequence> > ()->push_back(yystack_[0].value.as < val<formula> > ());
    }
#line 5016 "../../mli-root/src/database-parser.cc"
    break;

  case 304: // tuple_body: tuple_body "," term
#line 2224 "../../mli-root/src/database-parser.yy"
                              {
      yylhs.value.as < val<sequence> > () = yystack_[2].value.as < val<sequence> > ();
      yylhs.value.as < val<sequence> > ()->push_back(yystack_[0].value.as < val<formula> > ());
    }
#line 5025 "../../mli-root/src/database-parser.cc"
    break;

  case 305: // term: simple_term
#line 2232 "../../mli-root/src/database-parser.yy"
                   { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<formula> > (); }
#line 5031 "../../mli-root/src/database-parser.cc"
    break;

  case 306: // term: function_term
#line 2233 "../../mli-root/src/database-parser.yy"
                     { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<formula> > (); }
#line 5037 "../../mli-root/src/database-parser.cc"
    break;

  case 307: // term: simple_term term_substitution_sequence
#line 2234 "../../mli-root/src/database-parser.yy"
                                                 {
      yylhs.value.as < val<formula> > () = val<substitution_formula>(make, yystack_[0].value.as < val<substitution> > (), yystack_[1].value.as < val<formula> > ());
    }
#line 5045 "../../mli-root/src/database-parser.cc"
    break;

  case 308: // term: set_term
#line 2237 "../../mli-root/src/database-parser.yy"
                { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<formula> > (); }
#line 5051 "../../mli-root/src/database-parser.cc"
    break;

  case 309: // simple_term: "term constant"
#line 2242 "../../mli-root/src/database-parser.yy"
                       { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<constant> > (); }
#line 5057 "../../mli-root/src/database-parser.cc"
    break;

  case 310: // simple_term: "natural number value"
#line 2243 "../../mli-root/src/database-parser.yy"
                              { yylhs.value.as < val<formula> > () = val<integer>(make, yystack_[0].value.as < std::pair<std::string, integer> > ().second); }
#line 5063 "../../mli-root/src/database-parser.cc"
    break;

  case 311: // simple_term: "integer value"
#line 2244 "../../mli-root/src/database-parser.yy"
                       { yylhs.value.as < val<formula> > () = val<integer>(make, yystack_[0].value.as < integer > ()); }
#line 5069 "../../mli-root/src/database-parser.cc"
    break;

  case 312: // simple_term: term_identifier
#line 2245 "../../mli-root/src/database-parser.yy"
                       { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<variable> > (); }
#line 5075 "../../mli-root/src/database-parser.cc"
    break;

  case 313: // simple_term: "(" term ")"
#line 2246 "../../mli-root/src/database-parser.yy"
                       { yylhs.value.as < val<formula> > () = yystack_[1].value.as < val<formula> > (); }
#line 5081 "../../mli-root/src/database-parser.cc"
    break;

  case 314: // term_identifier: "object variable" variable_exclusion_set
#line 2251 "../../mli-root/src/database-parser.yy"
                                                    {
      yylhs.value.as < val<variable> > () = yystack_[1].value.as < val<variable> > ();
      yylhs.value.as < val<variable> > ()->excluded_.insert(yystack_[0].value.as < variable::set > ().begin(), yystack_[0].value.as < variable::set > ().end());
    }
#line 5090 "../../mli-root/src/database-parser.cc"
    break;

  case 315: // term_identifier: "function variable"
#line 2255 "../../mli-root/src/database-parser.yy"
                          { yylhs.value.as < val<variable> > () = yystack_[0].value.as < val<variable> > (); }
#line 5096 "../../mli-root/src/database-parser.cc"
    break;

  case 316: // term_identifier: "function map variable"
#line 2256 "../../mli-root/src/database-parser.yy"
                              { yylhs.value.as < val<variable> > () = yystack_[0].value.as < val<variable> > (); }
#line 5102 "../../mli-root/src/database-parser.cc"
    break;

  case 317: // term_identifier: "all variable"
#line 2257 "../../mli-root/src/database-parser.yy"
                          { yylhs.value.as < val<variable> > () = yystack_[0].value.as < val<variable> > (); }
#line 5108 "../../mli-root/src/database-parser.cc"
    break;

  case 318: // term_identifier: "exist variable"
#line 2258 "../../mli-root/src/database-parser.yy"
                          { yylhs.value.as < val<variable> > () = yystack_[0].value.as < val<variable> > (); }
#line 5114 "../../mli-root/src/database-parser.cc"
    break;

  case 319: // term_identifier: "Set variable"
#line 2259 "../../mli-root/src/database-parser.yy"
                          { yylhs.value.as < val<variable> > () = yystack_[0].value.as < val<variable> > (); }
#line 5120 "../../mli-root/src/database-parser.cc"
    break;

  case 320: // term_identifier: "set variable"
#line 2260 "../../mli-root/src/database-parser.yy"
                          { yylhs.value.as < val<variable> > () = yystack_[0].value.as < val<variable> > (); }
#line 5126 "../../mli-root/src/database-parser.cc"
    break;

  case 321: // term_identifier: "implicit set variable"
#line 2261 "../../mli-root/src/database-parser.yy"
                             { yylhs.value.as < val<variable> > () = yystack_[0].value.as < val<variable> > (); }
#line 5132 "../../mli-root/src/database-parser.cc"
    break;

  case 322: // variable_exclusion_set: %empty
#line 2266 "../../mli-root/src/database-parser.yy"
           { yylhs.value.as< variable::set > ().clear(); }
#line 5138 "../../mli-root/src/database-parser.cc"
    break;

  case 323: // variable_exclusion_set: "ₓ" "₍" variable_exclusion_list "₎"
#line 2267 "../../mli-root/src/database-parser.yy"
                                            { yylhs.value.as < variable::set > () = yystack_[1].value.as < variable::set > (); }
#line 5144 "../../mli-root/src/database-parser.cc"
    break;

  case 324: // variable_exclusion_list: bound_variable
#line 2272 "../../mli-root/src/database-parser.yy"
                      { yylhs.value.as < variable::set > ().emplace(yystack_[0].value.as < val<variable> > ()); }
#line 5150 "../../mli-root/src/database-parser.cc"
    break;

  case 325: // variable_exclusion_list: variable_exclusion_list bound_variable
#line 2273 "../../mli-root/src/database-parser.yy"
                                                   {
      yylhs.value.as < variable::set > () = yystack_[1].value.as < variable::set > ();
      yylhs.value.as < variable::set > ().insert(yystack_[0].value.as < val<variable> > ());
    }
#line 5159 "../../mli-root/src/database-parser.cc"
    break;

  case 326: // bound_variable: "all variable"
#line 2281 "../../mli-root/src/database-parser.yy"
                          { yylhs.value.as < val<variable> > () = yystack_[0].value.as < val<variable> > (); }
#line 5165 "../../mli-root/src/database-parser.cc"
    break;

  case 327: // bound_variable: "exist variable"
#line 2282 "../../mli-root/src/database-parser.yy"
                          { yylhs.value.as < val<variable> > () = yystack_[0].value.as < val<variable> > (); }
#line 5171 "../../mli-root/src/database-parser.cc"
    break;

  case 328: // bound_variable: "Set variable"
#line 2283 "../../mli-root/src/database-parser.yy"
                          { yylhs.value.as < val<variable> > () = yystack_[0].value.as < val<variable> > (); }
#line 5177 "../../mli-root/src/database-parser.cc"
    break;

  case 329: // bound_variable: "set variable"
#line 2284 "../../mli-root/src/database-parser.yy"
                          { yylhs.value.as < val<variable> > () = yystack_[0].value.as < val<variable> > (); }
#line 5183 "../../mli-root/src/database-parser.cc"
    break;

  case 330: // bound_variable: "implicit set variable"
#line 2285 "../../mli-root/src/database-parser.yy"
                             { yylhs.value.as < val<variable> > () = yystack_[0].value.as < val<variable> > (); }
#line 5189 "../../mli-root/src/database-parser.cc"
    break;

  case 331: // function_term: function_term_identifier tuple
#line 2290 "../../mli-root/src/database-parser.yy"
                                         {
      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < val<formula> > (), yystack_[0].value.as < val<sequence> > (),
        structure::function, 0_ml, structure::postargument, precedence_t()); }
#line 5197 "../../mli-root/src/database-parser.cc"
    break;

  case 332: // function_term: term_function_application
#line 2293 "../../mli-root/src/database-parser.yy"
                                 { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<function_application> > (); }
#line 5203 "../../mli-root/src/database-parser.cc"
    break;

  case 333: // function_term: term "!"
#line 2294 "../../mli-root/src/database-parser.yy"
                   {
      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[0].value.as < std::string > (), structure::function, 0_ml,
        structure::postfix, factorial_oprec, yystack_[1].value.as < val<formula> > ());
    }
#line 5212 "../../mli-root/src/database-parser.cc"
    break;

  case 334: // function_term: term "+" term
#line 2298 "../../mli-root/src/database-parser.yy"
                           { // $$ = val<integer_addition>(make, $x, $y);
      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::function, 0_ml,
        structure::infix, plus_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
    }
#line 5221 "../../mli-root/src/database-parser.cc"
    break;

  case 335: // function_term: term "-" term
#line 2302 "../../mli-root/src/database-parser.yy"
                           { // $$ = val<integer_addition>(make, $x, val<integer_negative>(make, $y));
      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::function, 0_ml,
        structure::infix, minus_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
    }
#line 5230 "../../mli-root/src/database-parser.cc"
    break;

  case 336: // function_term: "-" term
#line 2306 "../../mli-root/src/database-parser.yy"
                                      { // $$ = val<integer_negative>(make, $x); }
      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::function, 0_ml,
        structure::prefix, unary_minus_oprec, yystack_[0].value.as < val<formula> > ());
    }
#line 5239 "../../mli-root/src/database-parser.cc"
    break;

  case 337: // function_term: term "⋅" term
#line 2310 "../../mli-root/src/database-parser.yy"
                           {
      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::function, 0_ml,
        structure::infix, mult_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
    }
#line 5248 "../../mli-root/src/database-parser.cc"
    break;

  case 338: // function_term: term "/" term
#line 2314 "../../mli-root/src/database-parser.yy"
                           {
      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::function, 0_ml,
        structure::infix, divide_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
    }
#line 5257 "../../mli-root/src/database-parser.cc"
    break;

  case 339: // set_term: "{" "}"
#line 2322 "../../mli-root/src/database-parser.yy"
            { yylhs.value.as < val<formula> > () = val<sequence>(make, sequence::member_list_set); }
#line 5263 "../../mli-root/src/database-parser.cc"
    break;

  case 340: // set_term: "∅"
#line 2323 "../../mli-root/src/database-parser.yy"
        { yylhs.value.as < val<formula> > () = val<constant>(make, "∅", constant::object); }
#line 5269 "../../mli-root/src/database-parser.cc"
    break;

  case 341: // set_term: "{" set_member_list "}"
#line 2324 "../../mli-root/src/database-parser.yy"
                               { yylhs.value.as < val<formula> > () = yystack_[1].value.as < val<sequence> > (); }
#line 5275 "../../mli-root/src/database-parser.cc"
    break;

  case 342: // set_term: "{" "set variable definition" optional_in_term "|" object_formula "}"
#line 2325 "../../mli-root/src/database-parser.yy"
                                                                                 {
      symbol_table.pop_level();
      yylhs.value.as < val<formula> > () = val<bound_formula>(make, yystack_[4].value.as < val<variable> > (), yystack_[3].value.as < val<formula> > (), yystack_[1].value.as < val<formula> > (), bound_formula::set_);
    }
#line 5284 "../../mli-root/src/database-parser.cc"
    break;

  case 343: // set_term: "{" "₍" implicit_set_identifier_list optional_in_term "₎" term "|" object_formula "}"
#line 2329 "../../mli-root/src/database-parser.yy"
                                                                                                      {
      symbol_table.pop_level();
      variable_list& vs = dyn_cast<variable_list&>(yystack_[6].value.as < val<variable_list> > ());
      val<sequence> sp(make, yystack_[3].value.as < val<formula> > (), sequence::implicit_set);
      sp->push_back(yystack_[1].value.as < val<formula> > ());
      yylhs.value.as < val<formula> > () =
        val<bound_formula>(make, vs, yystack_[5].value.as < val<formula> > (), sp);
    }
#line 5297 "../../mli-root/src/database-parser.cc"
    break;

  case 344: // set_term: term "∪" term
#line 2337 "../../mli-root/src/database-parser.yy"
                           {
      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::function, 0_ml,
        structure::infix, set_union_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
    }
#line 5306 "../../mli-root/src/database-parser.cc"
    break;

  case 345: // set_term: term "∩" term
#line 2341 "../../mli-root/src/database-parser.yy"
                           {
      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::function, 0_ml,
        structure::infix, set_intersection_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
    }
#line 5315 "../../mli-root/src/database-parser.cc"
    break;

  case 346: // set_term: term "∖" term
#line 2345 "../../mli-root/src/database-parser.yy"
                           {
      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::function, 0_ml,
        structure::infix, set_difference_oprec, yystack_[2].value.as < val<formula> > (), yystack_[0].value.as < val<formula> > ());
    }
#line 5324 "../../mli-root/src/database-parser.cc"
    break;

  case 347: // set_term: "∁" term
#line 2349 "../../mli-root/src/database-parser.yy"
                   {
      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::function, 0_ml,
        structure::prefix, set_complement_oprec, yystack_[0].value.as < val<formula> > ());
    }
#line 5333 "../../mli-root/src/database-parser.cc"
    break;

  case 348: // set_term: "⋃" term
#line 2353 "../../mli-root/src/database-parser.yy"
                   { /* prefix union operator  */
      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::function, 0_ml,
        structure::prefix, set_union_operator_oprec, yystack_[0].value.as < val<formula> > ());
    }
#line 5342 "../../mli-root/src/database-parser.cc"
    break;

  case 349: // set_term: "∩" term
#line 2357 "../../mli-root/src/database-parser.yy"
                   { /* prefix intersection operator  */
      yylhs.value.as < val<formula> > () = val<structure>(make, yystack_[1].value.as < std::string > (), structure::function, 0_ml,
        structure::prefix, set_intersection_operator_oprec, yystack_[0].value.as < val<formula> > ());
    }
#line 5351 "../../mli-root/src/database-parser.cc"
    break;

  case 350: // $@22: %empty
#line 2365 "../../mli-root/src/database-parser.yy"
    { symbol_table.push_level(false); bound_variable_type = database_parser::token::is_set_variable; }
#line 5357 "../../mli-root/src/database-parser.cc"
    break;

  case 351: // implicit_set_identifier_list: $@22 "Set variable"
#line 2366 "../../mli-root/src/database-parser.yy"
                       {
      bound_variable_type = free_variable_context;
      yylhs.value.as < val<variable_list> > () = val<variable_list>(make, val<variable>(yystack_[0].value.as < val<variable> > ()), bound_formula::implicit_set);
    }
#line 5366 "../../mli-root/src/database-parser.cc"
    break;

  case 352: // $@23: %empty
#line 2370 "../../mli-root/src/database-parser.yy"
                                    { bound_variable_type = database_parser::token::is_set_variable; }
#line 5372 "../../mli-root/src/database-parser.cc"
    break;

  case 353: // implicit_set_identifier_list: implicit_set_identifier_list $@23 "," "Set variable"
#line 2371 "../../mli-root/src/database-parser.yy"
                             {
      bound_variable_type = free_variable_context;
      yylhs.value.as < val<variable_list> > () = yystack_[3].value.as < val<variable_list> > ();
      dyn_cast<variable_list&>(yylhs.value.as < val<variable_list> > ()).push_back(val<variable>(yystack_[0].value.as < val<variable> > ()), bound_formula::implicit_set);
    }
#line 5382 "../../mli-root/src/database-parser.cc"
    break;

  case 354: // set_member_list: term
#line 2380 "../../mli-root/src/database-parser.yy"
            {
      yylhs.value.as < val<sequence> > () = val<sequence>();
      yylhs.value.as < val<sequence> > ()->type_ = sequence::member_list_set;
      yylhs.value.as < val<sequence> > ()->push_back(yystack_[0].value.as < val<formula> > ());
    }
#line 5392 "../../mli-root/src/database-parser.cc"
    break;

  case 355: // set_member_list: set_member_list "," term
#line 2385 "../../mli-root/src/database-parser.yy"
                                   {
      yylhs.value.as < val<sequence> > () = yystack_[2].value.as < val<sequence> > ();
      yylhs.value.as < val<sequence> > ()->push_back(yystack_[0].value.as < val<formula> > ());
    }
#line 5401 "../../mli-root/src/database-parser.cc"
    break;

  case 356: // function_term_identifier: "function constant"
#line 2393 "../../mli-root/src/database-parser.yy"
                         { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<constant> > (); }
#line 5407 "../../mli-root/src/database-parser.cc"
    break;

  case 357: // function_term_identifier: "function variable"
#line 2394 "../../mli-root/src/database-parser.yy"
                         { yylhs.value.as < val<formula> > () = yystack_[0].value.as < val<variable> > (); }
#line 5413 "../../mli-root/src/database-parser.cc"
    break;


#line 5417 "../../mli-root/src/database-parser.cc"

            default:
              break;
            }
        }
#if YY_EXCEPTIONS
      catch (const syntax_error& yyexc)
        {
          YYCDEBUG << "Caught exception: " << yyexc.what() << '\n';
          error (yyexc);
          YYERROR;
        }
#endif // YY_EXCEPTIONS
      YY_SYMBOL_PRINT ("-> $$ =", yylhs);
      yypop_ (yylen);
      yylen = 0;

      // Shift the result of the reduction.
      yypush_ (YY_NULLPTR, YY_MOVE (yylhs));
    }
    goto yynewstate;


  /*--------------------------------------.
  | yyerrlab -- here on detecting error.  |
  `--------------------------------------*/
  yyerrlab:
    // If not already recovering from an error, report this error.
    if (!yyerrstatus_)
      {
        ++yynerrs_;
        context yyctx (*this, yyla);
        std::string msg = yysyntax_error_ (yyctx);
        error (yyla.location, YY_MOVE (msg));
      }


    yyerror_range[1].location = yyla.location;
    if (yyerrstatus_ == 3)
      {
        /* If just tried and failed to reuse lookahead token after an
           error, discard it.  */

        // Return failure if at end of input.
        if (yyla.kind () == symbol_kind::S_YYEOF)
          YYABORT;
        else if (!yyla.empty ())
          {
            yy_destroy_ ("Error: discarding", yyla);
            yyla.clear ();
          }
      }

    // Else will try to reuse lookahead token after shifting the error token.
    goto yyerrlab1;


  /*---------------------------------------------------.
  | yyerrorlab -- error raised explicitly by YYERROR.  |
  `---------------------------------------------------*/
  yyerrorlab:
    /* Pacify compilers when the user code never invokes YYERROR and
       the label yyerrorlab therefore never appears in user code.  */
    if (false)
      YYERROR;

    /* Do not reclaim the symbols of the rule whose action triggered
       this YYERROR.  */
    yypop_ (yylen);
    yylen = 0;
    YY_STACK_PRINT ();
    goto yyerrlab1;


  /*-------------------------------------------------------------.
  | yyerrlab1 -- common code for both syntax error and YYERROR.  |
  `-------------------------------------------------------------*/
  yyerrlab1:
    yyerrstatus_ = 3;   // Each real token shifted decrements this.
    // Pop stack until we find a state that shifts the error token.
    for (;;)
      {
        yyn = yypact_[+yystack_[0].state];
        if (!yy_pact_value_is_default_ (yyn))
          {
            yyn += symbol_kind::S_YYerror;
            if (0 <= yyn && yyn <= yylast_
                && yycheck_[yyn] == symbol_kind::S_YYerror)
              {
                yyn = yytable_[yyn];
                if (0 < yyn)
                  break;
              }
          }

        // Pop the current state because it cannot handle the error token.
        if (yystack_.size () == 1)
          YYABORT;

        yyerror_range[1].location = yystack_[0].location;
        yy_destroy_ ("Error: popping", yystack_[0]);
        yypop_ ();
        YY_STACK_PRINT ();
      }
    {
      stack_symbol_type error_token;

      yyerror_range[2].location = yyla.location;
      YYLLOC_DEFAULT (error_token.location, yyerror_range, 2);

      // Shift the error token.
      yy_lac_discard_ ("error recovery");
      error_token.state = state_type (yyn);
      yypush_ ("Shifting", YY_MOVE (error_token));
    }
    goto yynewstate;


  /*-------------------------------------.
  | yyacceptlab -- YYACCEPT comes here.  |
  `-------------------------------------*/
  yyacceptlab:
    yyresult = 0;
    goto yyreturn;


  /*-----------------------------------.
  | yyabortlab -- YYABORT comes here.  |
  `-----------------------------------*/
  yyabortlab:
    yyresult = 1;
    goto yyreturn;


  /*-----------------------------------------------------.
  | yyreturn -- parsing is finished, return the result.  |
  `-----------------------------------------------------*/
  yyreturn:
    if (!yyla.empty ())
      yy_destroy_ ("Cleanup: discarding lookahead", yyla);

    /* Do not reclaim the symbols of the rule whose action triggered
       this YYABORT or YYACCEPT.  */
    yypop_ (yylen);
    YY_STACK_PRINT ();
    while (1 < yystack_.size ())
      {
        yy_destroy_ ("Cleanup: popping", yystack_[0]);
        yypop_ ();
      }

    return yyresult;
  }
#if YY_EXCEPTIONS
    catch (...)
      {
        YYCDEBUG << "Exception caught: cleaning lookahead and stack\n";
        // Do not try to display the values of the reclaimed symbols,
        // as their printers might throw an exception.
        if (!yyla.empty ())
          yy_destroy_ (YY_NULLPTR, yyla);

        while (1 < yystack_.size ())
          {
            yy_destroy_ (YY_NULLPTR, yystack_[0]);
            yypop_ ();
          }
        throw;
      }
#endif // YY_EXCEPTIONS
  }

  void
  database_parser::error (const syntax_error& yyexc)
  {
    error (yyexc.location, yyexc.what ());
  }

  /* Return YYSTR after stripping away unnecessary quotes and
     backslashes, so that it's suitable for yyerror.  The heuristic is
     that double-quoting is unnecessary unless the string contains an
     apostrophe, a comma, or backslash (other than backslash-backslash).
     YYSTR is taken from yytname.  */
  std::string
  database_parser::yytnamerr_ (const char *yystr)
  {
    if (*yystr == '"')
      {
        std::string yyr;
        char const *yyp = yystr;

        for (;;)
          switch (*++yyp)
            {
            case '\'':
            case ',':
              goto do_not_strip_quotes;

            case '\\':
              if (*++yyp != '\\')
                goto do_not_strip_quotes;
              else
                goto append;

            append:
            default:
              yyr += *yyp;
              break;

            case '"':
              return yyr;
            }
      do_not_strip_quotes: ;
      }

    return yystr;
  }

  std::string
  database_parser::symbol_name (symbol_kind_type yysymbol)
  {
    return yytnamerr_ (yytname_[yysymbol]);
  }



  // database_parser::context.
  database_parser::context::context (const database_parser& yyparser, const symbol_type& yyla)
    : yyparser_ (yyparser)
    , yyla_ (yyla)
  {}

  int
  database_parser::context::expected_tokens (symbol_kind_type yyarg[], int yyargn) const
  {
    // Actual number of expected tokens
    int yycount = 0;

#if MLIDEBUG
    // Execute LAC once. We don't care if it is successful, we
    // only do it for the sake of debugging output.
    if (!yyparser_.yy_lac_established_)
      yyparser_.yy_lac_check_ (yyla_.kind ());
#endif

    for (int yyx = 0; yyx < YYNTOKENS; ++yyx)
      {
        symbol_kind_type yysym = YY_CAST (symbol_kind_type, yyx);
        if (yysym != symbol_kind::S_YYerror
            && yysym != symbol_kind::S_YYUNDEF
            && yyparser_.yy_lac_check_ (yysym))
          {
            if (!yyarg)
              ++yycount;
            else if (yycount == yyargn)
              return 0;
            else
              yyarg[yycount++] = yysym;
          }
      }
    if (yyarg && yycount == 0 && 0 < yyargn)
      yyarg[0] = symbol_kind::S_YYEMPTY;
    return yycount;
  }




  bool
  database_parser::yy_lac_check_ (symbol_kind_type yytoken) const
  {
    // Logically, the yylac_stack's lifetime is confined to this function.
    // Clear it, to get rid of potential left-overs from previous call.
    yylac_stack_.clear ();
    // Reduce until we encounter a shift and thereby accept the token.
#if MLIDEBUG
    YYCDEBUG << "LAC: checking lookahead " << symbol_name (yytoken) << ':';
#endif
    std::ptrdiff_t lac_top = 0;
    while (true)
      {
        state_type top_state = (yylac_stack_.empty ()
                                ? yystack_[lac_top].state
                                : yylac_stack_.back ());
        int yyrule = yypact_[+top_state];
        if (yy_pact_value_is_default_ (yyrule)
            || (yyrule += yytoken) < 0 || yylast_ < yyrule
            || yycheck_[yyrule] != yytoken)
          {
            // Use the default action.
            yyrule = yydefact_[+top_state];
            if (yyrule == 0)
              {
                YYCDEBUG << " Err\n";
                return false;
              }
          }
        else
          {
            // Use the action from yytable.
            yyrule = yytable_[yyrule];
            if (yy_table_value_is_error_ (yyrule))
              {
                YYCDEBUG << " Err\n";
                return false;
              }
            if (0 < yyrule)
              {
                YYCDEBUG << " S" << yyrule << '\n';
                return true;
              }
            yyrule = -yyrule;
          }
        // By now we know we have to simulate a reduce.
        YYCDEBUG << " R" << yyrule - 1;
        // Pop the corresponding number of values from the stack.
        {
          std::ptrdiff_t yylen = yyr2_[yyrule];
          // First pop from the LAC stack as many tokens as possible.
          std::ptrdiff_t lac_size = std::ptrdiff_t (yylac_stack_.size ());
          if (yylen < lac_size)
            {
              yylac_stack_.resize (std::size_t (lac_size - yylen));
              yylen = 0;
            }
          else if (lac_size)
            {
              yylac_stack_.clear ();
              yylen -= lac_size;
            }
          // Only afterwards look at the main stack.
          // We simulate popping elements by incrementing lac_top.
          lac_top += yylen;
        }
        // Keep top_state in sync with the updated stack.
        top_state = (yylac_stack_.empty ()
                     ? yystack_[lac_top].state
                     : yylac_stack_.back ());
        // Push the resulting state of the reduction.
        state_type state = yy_lr_goto_state_ (top_state, yyr1_[yyrule]);
        YYCDEBUG << " G" << int (state);
        yylac_stack_.push_back (state);
      }
  }

  // Establish the initial context if no initial context currently exists.
  bool
  database_parser::yy_lac_establish_ (symbol_kind_type yytoken)
  {
    /* Establish the initial context for the current lookahead if no initial
       context is currently established.

       We define a context as a snapshot of the parser stacks.  We define
       the initial context for a lookahead as the context in which the
       parser initially examines that lookahead in order to select a
       syntactic action.  Thus, if the lookahead eventually proves
       syntactically unacceptable (possibly in a later context reached via a
       series of reductions), the initial context can be used to determine
       the exact set of tokens that would be syntactically acceptable in the
       lookahead's place.  Moreover, it is the context after which any
       further semantic actions would be erroneous because they would be
       determined by a syntactically unacceptable token.

       yy_lac_establish_ should be invoked when a reduction is about to be
       performed in an inconsistent state (which, for the purposes of LAC,
       includes consistent states that don't know they're consistent because
       their default reductions have been disabled).

       For parse.lac=full, the implementation of yy_lac_establish_ is as
       follows.  If no initial context is currently established for the
       current lookahead, then check if that lookahead can eventually be
       shifted if syntactic actions continue from the current context.  */
    if (yy_lac_established_)
      return true;
    else
      {
#if MLIDEBUG
        YYCDEBUG << "LAC: initial context established for "
                 << symbol_name (yytoken) << '\n';
#endif
        yy_lac_established_ = true;
        return yy_lac_check_ (yytoken);
      }
  }

  // Discard any previous initial lookahead context.
  void
  database_parser::yy_lac_discard_ (const char* event)
  {
   /* Discard any previous initial lookahead context because of Event,
      which may be a lookahead change or an invalidation of the currently
      established initial context for the current lookahead.

      The most common example of a lookahead change is a shift.  An example
      of both cases is syntax error recovery.  That is, a syntax error
      occurs when the lookahead is syntactically erroneous for the
      currently established initial context, so error recovery manipulates
      the parser stacks to try to find a new initial context in which the
      current lookahead is syntactically acceptable.  If it fails to find
      such a context, it discards the lookahead.  */
    if (yy_lac_established_)
      {
        YYCDEBUG << "LAC: initial context discarded due to "
                 << event << '\n';
        yy_lac_established_ = false;
      }
  }


  int
  database_parser::yy_syntax_error_arguments_ (const context& yyctx,
                                                 symbol_kind_type yyarg[], int yyargn) const
  {
    /* There are many possibilities here to consider:
       - If this state is a consistent state with a default action, then
         the only way this function was invoked is if the default action
         is an error action.  In that case, don't check for expected
         tokens because there are none.
       - The only way there can be no lookahead present (in yyla) is
         if this state is a consistent state with a default action.
         Thus, detecting the absence of a lookahead is sufficient to
         determine that there is no unexpected or expected token to
         report.  In that case, just report a simple "syntax error".
       - Don't assume there isn't a lookahead just because this state is
         a consistent state with a default action.  There might have
         been a previous inconsistent state, consistent state with a
         non-default action, or user semantic action that manipulated
         yyla.  (However, yyla is currently not documented for users.)
         In the first two cases, it might appear that the current syntax
         error should have been detected in the previous state when
         yy_lac_check was invoked.  However, at that time, there might
         have been a different syntax error that discarded a different
         initial context during error recovery, leaving behind the
         current lookahead.
    */

    if (!yyctx.lookahead ().empty ())
      {
        if (yyarg)
          yyarg[0] = yyctx.token ();
        int yyn = yyctx.expected_tokens (yyarg ? yyarg + 1 : yyarg, yyargn - 1);
        return yyn + 1;
      }
    return 0;
  }

  // Generate an error message.
  std::string
  database_parser::yysyntax_error_ (const context& yyctx) const
  {
    // Its maximum.
    enum { YYARGS_MAX = 5 };
    // Arguments of yyformat.
    symbol_kind_type yyarg[YYARGS_MAX];
    int yycount = yy_syntax_error_arguments_ (yyctx, yyarg, YYARGS_MAX);

    char const* yyformat = YY_NULLPTR;
    switch (yycount)
      {
#define YYCASE_(N, S)                         \
        case N:                               \
          yyformat = S;                       \
        break
      default: // Avoid compiler warnings.
        YYCASE_ (0, YY_("syntax error"));
        YYCASE_ (1, YY_("syntax error, unexpected %s"));
        YYCASE_ (2, YY_("syntax error, unexpected %s, expecting %s"));
        YYCASE_ (3, YY_("syntax error, unexpected %s, expecting %s or %s"));
        YYCASE_ (4, YY_("syntax error, unexpected %s, expecting %s or %s or %s"));
        YYCASE_ (5, YY_("syntax error, unexpected %s, expecting %s or %s or %s or %s"));
#undef YYCASE_
      }

    std::string yyres;
    // Argument number.
    std::ptrdiff_t yyi = 0;
    for (char const* yyp = yyformat; *yyp; ++yyp)
      if (yyp[0] == '%' && yyp[1] == 's' && yyi < yycount)
        {
          yyres += symbol_name (yyarg[yyi++]);
          ++yyp;
        }
      else
        yyres += *yyp;
    return yyres;
  }


  const short database_parser::yypact_ninf_ = -524;

  const short database_parser::yytable_ninf_ = -358;

  const short
  database_parser::yypact_[] =
  {
     211,  -524,    24,    59,  -524,    67,  -524,  -524,   137,  -524,
    -524,  -524,  -524,    11,  -524,  -524,   279,   115,    19,   128,
    -524,   171,  -524,   459,    55,  -524,    50,   187,   459,   137,
     137,   137,   206,   122,   229,  -524,  -524,  -524,  -524,   330,
     504,  -524,    14,  -524,  -524,  -524,    82,  -524,  -524,   137,
     148,   168,   173,  -524,   192,  -524,  -524,   284,   294,   227,
    -524,  -524,   228,  -524,  -524,  -524,  -524,   318,  -524,  -524,
     798,   230,   231,   231,  -524,  -524,  -524,  -524,   166,   237,
    -524,   238,  -524,   233,    42,  -524,  -524,  -524,  -524,  -524,
    -524,   274,   274,   282,   282,   282,   457,   457,   457,   457,
     457,  -524,  -524,  1798,  -524,  -524,  1798,  1798,  1798,   696,
    1056,   798,  -524,  -524,  -524,   798,    31,  -524,   273,  -524,
    -524,   258,  -524,  -524,   561,  -524,   278,  -524,  -524,  -524,
    -524,   231,  -524,  -524,  1699,  -524,  -524,  -524,   968,   281,
    -524,  -524,  -524,   231,  -524,  -524,  -524,   412,  -524,   286,
    -524,  -524,  -524,  -524,   206,  -524,  -524,   122,   295,   229,
    -524,  -524,   392,    71,   310,  1608,  -524,  1798,  -524,  -524,
    -524,   316,  -524,  -524,   365,   415,  -524,  1608,   432,   445,
    -524,   457,   457,   457,   457,   398,  1724,  1130,  -524,   344,
     291,   291,   291,   184,   446,    31,   375,    34,   902,   397,
    1230,  -524,  -524,   152,  1954,    74,  -524,    31,   282,   282,
     798,   798,   633,   273,  -524,  -524,  -524,  -524,   479,   464,
    1328,  1608,  1608,   282,   282,   282,   282,   282,   728,   278,
    -524,  -524,  -524,  -524,  -524,  -524,  1798,  1419,  -524,  -524,
     140,  1954,  1798,  1798,   464,  1798,  1798,  1798,  1798,  1798,
    1798,  1798,  1798,  1798,  1798,  1798,  1798,  -524,  1798,  1798,
    1798,  1798,  1798,  1798,  1798,  1798,  1798,  1798,  1798,  1798,
    1798,   658,   281,  -524,  -524,   512,   137,   137,   137,  -524,
    -524,  -524,  -524,  -524,    21,  -524,   504,   504,  -524,  -524,
    -524,  -524,    35,  -524,  -524,   399,   504,  -524,   366,   330,
    -524,   198,   315,   234,   542,   550,   389,  -524,   401,  -524,
     403,  -524,  -524,  -524,  -524,  -524,  -524,  -524,    -2,   474,
     285,   542,   500,  1608,   471,   443,   447,  -524,   437,   160,
     257,  1856,    96,   514,   -12,  1798,  -524,   444,   444,    -5,
    -524,   490,   491,   492,   493,  -524,   501,  -524,  1517,  -524,
    -524,  -524,   315,  1954,   315,   315,  1608,  1608,  1608,  1608,
    1608,  -524,   542,   275,  1608,  -524,   542,   542,   562,   542,
     542,   542,   542,   542,   542,   542,   542,   542,   542,   542,
     542,  -524,   -17,   -17,   542,   542,   555,   291,   291,   542,
     542,   542,   542,  -524,  -524,   470,   472,   480,   483,  -524,
     487,   798,  -524,  -524,  -524,  -524,   219,   442,   859,   489,
     541,    43,   495,   212,   496,   497,   481,  -524,  -524,   609,
    -524,  -524,  1608,  -524,  1798,  -524,  -524,  -524,  -524,  -524,
    -524,   143,  -524,   575,   511,   513,  1798,   545,   503,   283,
    1905,  1608,  1608,   506,   515,  -524,   611,  -524,  -524,  1608,
    1608,    -7,  -524,   542,    13,   508,   508,   798,  1608,  1204,
     607,  1798,  -524,   315,  1954,  -524,   585,   433,   433,   469,
    -524,   315,  1608,  -524,  -524,  -524,  -524,  -524,  -524,   798,
     798,  1608,  1608,  1798,  1798,  -524,   571,   553,   554,   273,
      35,  -524,    35,    35,    35,    35,   315,   542,  -524,  -524,
    -524,   -42,   610,   612,   378,  1798,  -524,   231,   231,   315,
    1954,   159,  1798,   608,  1798,   121,    99,   -12,  1608,  -524,
    -524,   232,    78,  -524,   104,  -524,    -9,  -524,     3,   798,
     798,    -3,   247,   538,   539,   382,   315,  1954,   504,   504,
     504,   546,   549,   315,   315,   542,   542,  1608,  -524,  -524,
     273,   496,   497,   551,   -26,  -524,   253,  -524,  -524,  -524,
    -524,   542,   131,  -524,  -524,   548,   564,  -524,   485,  -524,
     542,   -14,   -14,  -524,   169,   210,   569,   210,   593,  -524,
     595,  -524,  -524,  -524,  -524,  -524,   270,   109,  -524,   -10,
    -524,    39,   310,  -524,  -524,  -524,  -524,  -524,   572,   574,
     576,   315,    35,    35,  -524,  -524,  -524,  -524,  1608,  -524,
    -524,  -524,   231,   231,  1608,   -12,   556,  -524,  -524,  -524,
     595,  -524,  -524,   270,   603,  -524,  -524,  -524,  -524,  -524,
    -524,    32,  -524,   297,  -524,  -524,   239,   -39,   -14,  -524,
    -524,  -524,  -524,  -524,  -524
  };

  const short
  database_parser::yydefact_[] =
  {
       0,     4,     0,     3,     6,     0,     1,     5,     0,     8,
      70,    71,    72,     0,    33,    37,    53,     0,     0,     0,
      38,     0,    53,    42,     0,    46,     0,     0,    43,     0,
       0,     0,     0,     0,     0,    54,    57,    58,    55,    77,
       0,    56,     0,   120,    40,    41,     0,    48,    44,    35,
       0,     0,     0,   132,   122,   130,   135,     0,     0,   123,
     133,   127,   124,   125,    81,    80,    73,    93,    76,    82,
       0,     0,     0,     0,   265,   238,   356,   309,   185,   239,
     266,   240,   278,   315,   322,   317,   318,   316,   319,   320,
     321,   289,   289,   267,   267,   267,     0,     0,     0,     0,
       0,   310,   311,     0,   261,   340,     0,     0,     0,     0,
       0,     0,   209,   332,    74,     0,   115,   147,     0,   149,
     150,     0,   186,   197,   148,   213,     0,   212,   207,   241,
     242,     0,   210,   277,   300,   284,   285,   286,     0,   305,
     312,   306,   308,     0,   119,   121,    39,     0,    48,     0,
      36,    68,    66,    75,     0,   136,   137,     0,     0,     0,
      94,    78,     0,    87,   156,     0,   202,     0,    32,    28,
     203,     0,   314,   290,     0,     0,   268,     0,     0,     0,
     279,     0,     0,     0,     0,   322,     0,     0,   336,     0,
     347,   349,   348,   322,     0,     0,   147,   148,     0,   300,
       0,   350,   339,     0,   354,     0,   151,   116,   267,   267,
       0,     0,     0,   158,     9,    11,    12,    13,     0,     0,
       0,     0,     0,   267,   267,   267,   267,   267,     0,   208,
      15,    17,    18,   264,   239,   240,     0,     0,   228,   236,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,   333,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,   307,    22,   331,     0,     0,     0,     0,    49,
      51,    61,    52,    50,     0,    34,     0,     0,   131,   134,
     128,   126,    99,    79,    89,     0,     0,    83,     0,     0,
      90,     0,   205,     0,   303,     0,     0,   294,   287,   297,
     288,   269,   270,   271,   281,   280,   282,   283,   322,     0,
       0,   354,     0,     0,     0,   157,   211,   313,     0,   322,
       0,     0,   300,     0,   217,     0,   341,   159,   159,   152,
     153,     0,     0,     0,     0,   315,     0,    10,     0,   196,
     187,   188,   189,   190,   198,   199,     0,     0,     0,     0,
       0,    16,   301,     0,     0,   230,   200,   201,     0,   247,
     248,   249,   250,   251,   252,   253,   254,   243,   244,   245,
     246,   337,   334,   335,   255,   256,   344,   345,   346,   257,
     258,   259,   260,   338,    23,     0,     0,     0,     0,    45,
       0,     0,   117,   138,   139,   140,   147,   148,     0,     0,
       0,   107,   112,     0,    95,    97,   100,   106,    84,    91,
      88,    86,     0,   204,     0,   302,   326,   327,   328,   329,
     330,     0,   324,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,   351,     0,   220,   221,     0,
       0,     0,   218,   355,     0,   173,   173,     0,     0,     0,
       0,     0,   191,   192,   193,   273,   272,   274,   275,   276,
     237,   229,     0,    47,    59,    62,    64,    69,   118,     0,
       0,     0,     0,     0,     0,    67,     0,   110,   108,     0,
      99,    92,    99,     0,     0,    99,   206,   304,   323,   325,
     292,     0,     0,     0,     0,     0,   262,     0,     0,    26,
      30,     0,     0,     0,     0,     0,     0,     0,     0,   172,
     171,     0,     0,   163,     0,   166,     0,   169,     0,     0,
       0,     0,     0,     0,     0,     0,   194,   195,     0,     0,
       0,   147,   147,   143,   144,   145,   146,     0,   111,   109,
     114,    96,    98,   102,     0,   104,     0,   293,   291,   296,
     299,    30,     0,    25,    29,     0,     0,   342,     0,   353,
     222,     0,     0,   219,     0,     0,   165,   168,     0,   160,
       0,   161,   162,   170,   182,   181,     0,     0,   176,     0,
     179,   154,   155,    14,    19,    20,    21,    24,     0,     0,
       0,   129,     0,     0,   101,    85,   231,   232,     0,   235,
     263,   233,     0,     0,     0,   217,     0,   215,   224,   214,
       0,   164,   167,   178,     0,   174,   175,   180,    60,    63,
      65,     0,   105,     0,    27,    31,     0,     0,     0,   177,
     103,   234,   343,   216,   223
  };

  const short
  database_parser::yypgoto_[] =
  {
    -524,  -524,  -524,   702,  -524,   217,  -210,  -524,  -524,   494,
    -112,  -524,  -110,  -524,  -524,  -524,  -524,  -524,  -524,  -524,
    -524,  -524,  -524,  -524,  -524,  -524,  -524,   560,  -524,   690,
    -524,  -524,  -524,  -524,  -524,  -134,  -524,  -135,  -524,    -4,
    -524,  -524,  -524,  -524,  -524,   419,  -524,  -524,  -524,  -524,
    -524,  -524,   558,  -524,   235,   236,   240,   120,  -458,  -524,
    -524,  -278,  -524,    -8,  -524,   685,  -524,   570,  -524,  -524,
    -524,   577,  -524,   599,   327,  -524,  -524,  -524,   -63,  -104,
     420,  -524,   172,   305,   180,   311,  -479,   308,  -524,   144,
     183,  -518,  -524,  -524,  -524,  -165,  -524,  -524,   692,  -524,
    -108,  -524,  -523,   164,  -326,  -524,  -234,  -524,  -524,   648,
     329,  -524,  -524,   241,  -524,   -72,  -524,    87,  -524,  -524,
    -524,  -524,   698,  -524,  -524,  -524,  -524,  -524,  -524,  -189,
     -73,  -524,   195,  -524,    17,  -524,  -524,   361,  -524,  -524,
    -524,  -524,  -524,  -524,  -524
  };

  const short
  database_parser::yydefgoto_[] =
  {
       0,     2,     3,     4,     5,   213,   214,   215,   229,   230,
     216,   272,   217,   112,   565,   113,   566,     9,    15,   149,
      16,    20,    46,    21,    22,   148,    47,   147,   279,    23,
      35,   280,   538,   539,   540,    36,   287,    37,   286,   412,
      38,    39,    40,    66,    67,    68,    69,   163,   296,   297,
     298,   299,   161,   162,   413,   414,   415,   554,   416,   417,
     489,   114,   400,   115,    42,    43,    62,    63,   158,   410,
      54,    55,    59,    60,   402,   403,   404,   405,   116,   117,
     455,   522,   523,   576,   525,   577,   527,   529,   587,   588,
     589,   590,   118,   119,   120,   121,   122,   123,   166,   301,
     124,   125,   616,   451,   617,   126,   127,   610,   238,   128,
     129,   189,   562,   130,   131,   177,   132,   133,   134,   135,
     136,   137,   174,   306,   501,   308,   434,   310,   435,   240,
     168,   303,   241,   139,   140,   172,   431,   432,   141,   142,
     332,   333,   444,   205,   143
  };

  const short
  database_parser::yytable_[] =
  {
     169,   197,   203,   347,    13,   196,   365,   164,   452,   409,
     328,   557,   282,   281,   231,    41,   232,   208,   419,   209,
      41,   209,   178,   179,     6,    50,    51,    52,   294,   273,
      29,   276,   277,   278,    30,   553,   555,   584,   519,   446,
     447,   446,   447,   585,   520,   150,   195,   583,   206,   618,
     584,   208,   207,   411,   350,   209,   585,   302,   233,  -358,
     519,   221,   222,   209,    -7,  -196,   520,   487,  -196,   311,
     274,   627,     8,    10,    11,  -196,    32,    33,    34,   368,
      29,    10,    11,    32,    33,    34,   517,   293,   -93,   258,
     160,   436,   330,    44,    45,   558,   171,   448,   583,   448,
     603,   643,   223,   224,   586,   627,   225,   226,   227,    10,
      11,   604,   352,   354,   355,   644,   521,   231,   517,   232,
      24,   211,   210,   211,   615,   270,   582,   626,   593,   363,
     449,   518,   449,   450,    12,   450,   337,   338,    14,   283,
     171,   144,    12,   443,   555,   632,    25,   339,   340,   282,
     281,   356,   357,   358,   359,   360,   210,   211,   603,   295,
      56,   399,   394,   326,   210,   211,    26,   223,   224,   640,
      12,   225,   226,   227,    74,    10,    11,    27,   407,   606,
      80,   607,   406,   180,   181,   182,   183,   184,    48,   223,
     224,   573,    49,   225,   226,   227,    91,    92,   426,   427,
     335,   428,   429,   578,   430,    91,    92,  -196,   236,   146,
    -196,    -2,     1,   579,   336,   439,    -7,  -196,    57,    58,
     223,   224,  -352,   195,   225,   226,   227,   223,   224,   346,
     580,   225,   226,   227,   624,   138,    12,   223,   224,   581,
     463,   225,   226,   227,    53,   346,   625,   572,   465,   466,
     467,   468,   469,   323,   479,   480,   471,   519,   171,   608,
     598,   599,   600,   520,   364,   138,   571,    61,   314,   315,
     316,   317,   396,   397,   398,   151,   283,   323,   401,   519,
     498,   218,   171,    17,   219,   520,    18,    19,   346,   452,
     420,   220,   334,   407,   165,   152,  -183,   406,   188,   567,
     153,   190,   191,   192,   198,   204,   138,   223,   224,   619,
     138,   225,   226,   227,   496,   223,   224,   584,   154,   225,
     226,   227,   155,   585,   422,   223,   224,   423,   609,   225,
     226,   227,   156,   509,   511,   575,   490,   160,   195,   491,
     347,   515,   516,   223,   224,    64,    65,   225,   226,   227,
     532,   223,   224,   157,   159,   225,   226,   227,   165,   167,
     424,  -357,   304,   425,   536,   223,   224,  -225,  -226,   225,
     226,   227,   173,   543,   544,   541,   542,   490,   594,   642,
     605,   320,   321,   223,   224,   176,   326,   225,   226,   227,
     257,   258,   259,   260,   531,   331,   257,   258,   259,   260,
     263,   264,   265,   212,   470,   138,   138,   488,   228,   292,
     574,   271,   507,   285,   327,   353,   195,   195,   275,   290,
     307,    29,   276,   277,   278,    30,   641,   270,    32,    33,
      34,   362,   331,   270,   563,   564,   211,   366,   367,   601,
     369,   370,   371,   372,   373,   374,   375,   376,   377,   378,
     379,   380,   305,   381,   382,   383,   384,   385,   386,   387,
     388,   389,   390,   391,   392,   393,   591,   592,    29,   221,
     222,   309,    30,    31,    32,    33,    34,   481,   482,   312,
     322,   408,   138,   257,   258,   259,   260,   257,   258,   259,
     260,   138,   313,   263,   264,   265,   171,   263,   264,   265,
     633,   223,   224,   324,   325,   225,   636,   508,    82,   236,
     223,   224,   348,   597,   225,   226,   227,   349,   440,   395,
     270,    32,    33,    34,   270,   433,   418,  -295,    70,  -298,
     453,   437,    96,    97,    98,    99,   100,   223,   224,   634,
     635,   225,   226,   464,    71,    72,    73,    74,    75,    76,
      77,    78,    79,    80,    81,    82,    83,    84,   438,    85,
      86,    87,    88,    89,   441,    90,    32,    33,    34,    91,
      92,    93,   445,  -184,    94,    95,   442,  -227,   454,    96,
      97,    98,    99,   100,   457,   458,   459,   460,   221,   222,
     257,   258,   259,   260,   472,   461,   408,   473,   486,   474,
     263,   264,   265,   101,   102,   426,   427,   475,   428,   429,
     476,   430,   103,   104,   477,   105,   485,   494,   106,   497,
     107,   492,   108,   493,   614,  -113,   495,   270,   500,   223,
     224,   504,   109,   225,   226,   227,   510,   502,   505,   503,
     506,   513,   110,   512,   528,   111,   514,   257,   258,   259,
     260,   534,   138,   223,   548,   549,   535,   263,   264,   265,
     257,   258,   259,   260,   547,   559,   569,   537,   560,   595,
     596,   264,   265,  -141,   138,   138,  -142,   612,   545,   546,
     341,   342,   343,   344,   270,   345,   185,   602,    85,    86,
      87,    88,    89,   613,    90,   580,   620,   270,   575,   628,
     561,   629,   638,   630,   586,     7,   550,   568,   284,   570,
     345,   185,    28,    85,    86,    87,    88,    89,   421,    90,
      70,   300,   631,   361,   138,   138,   551,   145,   478,   291,
     556,   288,   552,   138,   138,   138,    71,    72,    73,    74,
      75,    76,    77,    78,    79,    80,    81,    82,    83,   193,
     621,    85,    86,    87,    88,    89,   289,    90,   456,   524,
     622,    91,    92,    93,   530,   526,    94,    95,   639,   623,
     170,    96,    97,    98,    99,   100,   342,   343,   344,   637,
     345,   185,   239,    85,    86,    87,    88,    89,   533,    90,
     175,   194,   499,     0,     0,   101,   102,     0,     0,     0,
       0,     0,     0,   611,   103,   104,     0,   105,     0,     0,
     106,     0,   107,     0,   108,     0,     0,     0,     0,     0,
       0,     0,    70,     0,   109,     0,     0,     0,     0,     0,
       0,     0,     0,     0,   110,     0,     0,   111,    71,    72,
      73,    74,    75,    76,    77,    78,    79,    80,    81,    82,
      83,    84,     0,    85,    86,    87,    88,    89,     0,    90,
       0,     0,     0,    91,    92,    93,     0,     0,    94,    95,
       0,     0,     0,    96,    97,    98,    99,   100,     0,     0,
       0,     0,     0,     0,     0,     0,   242,   243,     0,     0,
     244,     0,     0,     0,   483,   484,     0,   101,   102,     0,
       0,     0,     0,     0,     0,     0,   103,   104,     0,   105,
       0,     0,   106,     0,   107,     0,   108,     0,     0,     0,
       0,     0,     0,     0,     0,     0,   109,     0,     0,   242,
     243,     0,     0,   244,     0,     0,   110,     0,     0,   111,
     245,   246,   247,   248,   249,   250,   251,   252,   253,   254,
     255,   256,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,   257,   258,   259,   260,     0,     0,
       0,   261,   262,     0,   263,   264,   265,     0,     0,   266,
     267,   268,   269,   245,   246,   247,   248,   249,   250,   251,
     252,   253,   254,   255,   256,   242,   243,     0,     0,   244,
       0,   270,     0,     0,     0,     0,     0,   257,   258,   259,
     260,     0,     0,     0,   261,   262,     0,   263,   264,   265,
       0,     0,   266,   267,   268,   269,     0,     0,     0,     0,
       0,   327,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,   270,     0,     0,     0,     0,   245,
     246,   247,   248,   249,   250,   251,   252,   253,   254,   255,
     256,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,   257,   258,   259,   260,     0,     0,     0,
     261,   262,     0,   263,   264,   265,     0,     0,   266,   267,
     268,   269,     0,     0,     0,     0,     0,    72,    73,    74,
      75,    76,    77,     0,    79,    80,    81,    82,    83,   185,
     270,    85,    86,    87,    88,    89,   199,    90,     0,     0,
       0,    91,    92,    93,     0,     0,    94,    95,     0,     0,
       0,    96,    97,    98,    99,   100,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,   101,   102,     0,     0,     0,
       0,     0,     0,     0,   103,   104,     0,   105,     0,     0,
     106,    72,   107,     0,   108,    76,    77,     0,     0,     0,
       0,     0,    83,   185,   200,    85,    86,    87,    88,    89,
     199,    90,   201,     0,   110,     0,   202,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,   101,
     102,     0,     0,     0,     0,     0,     0,     0,   103,     0,
       0,   105,     0,     0,   106,    72,   107,    74,   108,    76,
      77,     0,     0,    80,     0,     0,    83,   185,   186,    85,
      86,    87,    88,    89,     0,    90,   201,     0,   187,     0,
     202,    72,    73,    74,    75,    76,    77,     0,    79,    80,
      81,    82,    83,   329,     0,    85,    86,    87,    88,    89,
       0,    90,     0,     0,     0,    91,    92,    93,     0,     0,
      94,    95,     0,   101,   102,    96,    97,    98,    99,   100,
       0,     0,   103,   104,     0,   105,     0,     0,   106,     0,
     107,     0,   108,     0,     0,   194,     0,     0,     0,   101,
     102,     0,   186,     0,     0,     0,     0,     0,   103,   104,
       0,   105,   187,     0,   106,     0,   107,     0,   108,     0,
       0,     0,     0,     0,     0,     0,     0,     0,   200,     0,
       0,     0,     0,     0,     0,     0,     0,     0,   110,    72,
      73,    74,    75,    76,    77,   351,    79,    80,    81,    82,
      83,   185,     0,    85,    86,    87,    88,    89,     0,    90,
       0,     0,     0,    91,    92,    93,     0,     0,    94,    95,
       0,     0,     0,    96,    97,    98,    99,   100,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,   101,   102,     0,
       0,     0,     0,     0,     0,     0,   103,   104,     0,   105,
       0,     0,   106,     0,   107,     0,   108,     0,     0,     0,
       0,     0,     0,     0,     0,     0,   200,     0,     0,     0,
      72,    73,    74,    75,    76,    77,   110,    79,    80,    81,
      82,    83,   318,     0,    85,    86,    87,    88,    89,     0,
      90,     0,     0,     0,    91,    92,    93,     0,     0,    94,
      95,     0,     0,     0,    96,    97,    98,    99,   100,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,   319,     0,     0,     0,   101,   102,
       0,     0,     0,     0,     0,     0,     0,   103,   104,     0,
     105,     0,     0,   106,     0,   107,     0,   108,     0,     0,
       0,     0,     0,     0,     0,     0,     0,   200,     0,     0,
       0,     0,     0,     0,     0,     0,     0,   110,    72,    73,
      74,    75,    76,    77,   462,    79,    80,    81,    82,    83,
     185,     0,    85,    86,    87,    88,    89,     0,    90,     0,
       0,     0,    91,    92,    93,     0,     0,    94,    95,     0,
       0,     0,    96,    97,    98,    99,   100,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,   101,   102,     0,     0,
       0,     0,     0,     0,     0,   103,   104,     0,   105,     0,
       0,   106,     0,   107,     0,   108,     0,     0,     0,     0,
       0,     0,     0,     0,     0,   200,     0,     0,     0,    72,
      73,    74,    75,    76,    77,   110,    79,    80,    81,    82,
      83,   185,     0,    85,    86,    87,    88,    89,     0,    90,
       0,     0,     0,    91,    92,    93,     0,     0,    94,    95,
       0,     0,     0,    96,    97,    98,    99,   100,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,   101,   102,     0,
       0,     0,     0,     0,     0,     0,   103,   104,     0,   105,
       0,     0,   106,     0,   107,     0,   108,     0,     0,     0,
       0,     0,     0,     0,     0,     0,   200,     0,     0,     0,
      72,     0,    74,    75,    76,    77,   110,   234,    80,   235,
       0,    83,   185,     0,    85,    86,    87,    88,    89,     0,
      90,     0,     0,     0,     0,    72,     0,     0,     0,    76,
      77,     0,     0,     0,     0,     0,    83,   318,     0,    85,
      86,    87,    88,    89,     0,    90,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,   101,   102,
       0,     0,     0,     0,     0,     0,     0,   103,   104,     0,
     105,   236,     0,   106,     0,   107,     0,   108,     0,   319,
       0,     0,     0,   101,   102,     0,     0,   237,     0,     0,
       0,     0,   103,     0,     0,   105,     0,   187,   106,    72,
     107,     0,   108,    76,    77,     0,     0,     0,     0,     0,
      83,   185,   186,    85,    86,    87,    88,    89,     0,    90,
       0,     0,   187,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,     0,   101,   102,     0,
       0,     0,     0,     0,     0,     0,   103,     0,     0,   105,
       0,     0,   106,     0,   107,     0,   108,     0,     0,     0,
       0,     0,     0,     0,     0,     0,   186,     0,     0,     0,
       0,     0,     0,     0,     0,     0,   187,   245,   246,   247,
     248,   249,   250,   251,   252,   253,   254,   255,   256,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,   257,   258,   259,   260,     0,     0,     0,   261,   262,
       0,   263,   264,   265,     0,     0,   266,   267,   268,   269,
       0,     0,     0,     0,     0,   327,   245,   246,   247,   248,
     249,   250,   251,   252,   253,   254,   255,   256,   270,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
     257,   258,   259,   260,     0,     0,     0,   261,   262,     0,
     263,   264,   265,     0,     0,   266,   267,   268,   269,     0,
       0,     0,     0,     0,   508,   245,   246,   247,   248,   249,
     250,   251,   252,   253,   254,   255,   256,   270,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,   257,
     258,   259,   260,     0,     0,     0,   261,   262,     0,   263,
     264,   265,     0,     0,   266,   267,   268,   269,     0,     0,
       0,     0,     0,     0,     0,     0,     0,     0,     0,     0,
       0,     0,     0,     0,     0,     0,   270
  };

  const short
  database_parser::yycheck_[] =
  {
      73,   109,   110,   213,     8,   109,   240,    70,   334,   287,
     199,    53,   147,   147,   126,    23,   126,    20,   296,    24,
      28,    24,    94,    95,     0,    29,    30,    31,   163,   139,
       9,    10,    11,    12,    13,   493,   494,    47,    47,    53,
      54,    53,    54,    53,    53,    49,   109,   526,   111,   572,
      47,    20,   115,    18,   219,    24,    53,   165,   131,    20,
      47,    27,    28,    24,     5,    23,    53,    24,    26,   177,
     143,   589,     5,    38,    39,    33,    62,    63,    64,   244,
       9,    38,    39,    62,    63,    64,   125,    16,    17,   106,
      19,    93,   200,    38,    39,   137,    98,   111,   577,   111,
     126,   140,    68,    69,   101,   623,    72,    73,    74,    38,
      39,   137,   220,   221,   222,   638,   103,   229,   125,   229,
       5,   126,   125,   126,   138,   142,   135,   137,   131,   237,
     144,   138,   144,   147,    99,   147,   208,   209,   127,   147,
      98,   127,    99,   332,   602,   603,   127,   210,   211,   284,
     284,   223,   224,   225,   226,   227,   125,   126,   126,   163,
      38,   140,   272,   129,   125,   126,    38,    68,    69,   137,
      99,    72,    73,    74,    43,    38,    39,     6,   286,    48,
      49,    50,   286,    96,    97,    98,    99,   100,   138,    68,
      69,   517,     5,    72,    73,    74,    65,    66,    55,    56,
     126,    58,    59,   125,    61,    65,    66,    23,   112,   127,
      26,     0,     1,   135,   140,   323,     5,    33,    96,    97,
      68,    69,   126,   286,    72,    73,    74,    68,    69,   212,
     126,    72,    73,    74,   125,    40,    99,    68,    69,   135,
     348,    72,    73,    74,    38,   228,   137,   148,   356,   357,
     358,   359,   360,    93,    35,    36,   364,    47,    98,   128,
     538,   539,   540,    53,   124,    70,   145,    38,   181,   182,
     183,   184,   276,   277,   278,   127,   284,    93,   286,    47,
     137,    23,    98,     4,    26,    53,     7,     8,   271,   615,
     298,    33,   140,   401,   128,   127,   130,   401,   103,   140,
     127,   106,   107,   108,   109,   110,   111,    68,    69,   140,
     115,    72,    73,    74,   422,    68,    69,    47,   126,    72,
      73,    74,    38,    53,   126,    68,    69,   129,   562,    72,
      73,    74,    38,   441,   442,   103,   124,    19,   401,   127,
     550,   449,   450,    68,    69,    15,    16,    72,    73,    74,
     458,    68,    69,   126,   126,    72,    73,    74,   128,   128,
     126,   128,   167,   129,   472,    68,    69,   130,   130,    72,
      73,    74,    98,   481,   482,   479,   480,   124,   131,   140,
     127,   186,   187,    68,    69,   103,   129,    72,    73,    74,
     105,   106,   107,   108,   457,   200,   105,   106,   107,   108,
     115,   116,   117,   130,   129,   210,   211,   411,   130,    17,
     518,   130,   129,   127,   129,   220,   479,   480,     6,   124,
      55,     9,    10,    11,    12,    13,   129,   142,    62,    63,
      64,   236,   237,   142,   507,   508,   126,   242,   243,   547,
     245,   246,   247,   248,   249,   250,   251,   252,   253,   254,
     255,   256,   136,   258,   259,   260,   261,   262,   263,   264,
     265,   266,   267,   268,   269,   270,   529,   530,     9,    27,
      28,    56,    13,    14,    62,    63,    64,    35,    36,    47,
     136,   286,   287,   105,   106,   107,   108,   105,   106,   107,
     108,   296,    47,   115,   116,   117,    98,   115,   116,   117,
     608,    68,    69,    57,   129,    72,   614,   129,    51,   112,
      68,    69,    33,   131,    72,    73,    74,    53,   323,     7,
     142,    62,    63,    64,   142,   136,   127,   126,    24,   126,
     335,    57,    75,    76,    77,    78,    79,    68,    69,   612,
     613,    72,    73,   348,    40,    41,    42,    43,    44,    45,
      46,    47,    48,    49,    50,    51,    52,    53,    58,    55,
      56,    57,    58,    59,    93,    61,    62,    63,    64,    65,
      66,    67,    58,   130,    70,    71,   139,   130,   134,    75,
      76,    77,    78,    79,    94,    94,    94,    94,    27,    28,
     105,   106,   107,   108,    32,    94,   401,   127,    57,   127,
     115,   116,   117,    99,   100,    55,    56,   127,    58,    59,
     127,    61,   108,   109,   127,   111,   127,   136,   114,   424,
     116,   125,   118,   126,   139,   130,    17,   142,    53,    68,
      69,   436,   128,    72,    73,    74,   441,   126,    93,   126,
     137,   126,   138,   137,   136,   141,    35,   105,   106,   107,
     108,    44,   457,    68,   101,   101,   461,   115,   116,   117,
     105,   106,   107,   108,    93,    55,    58,   472,    56,   131,
     131,   116,   117,   127,   479,   480,   127,   129,   483,   484,
      47,    48,    49,    50,   142,    52,    53,   136,    55,    56,
      57,    58,    59,   129,    61,   126,   103,   142,   103,   127,
     505,   127,   146,   127,   101,     3,   489,   512,   148,   514,
      52,    53,    22,    55,    56,    57,    58,    59,   299,    61,
      24,   163,   602,   229,   529,   530,   490,    42,   401,   159,
     495,   154,   492,   538,   539,   540,    40,    41,    42,    43,
      44,    45,    46,    47,    48,    49,    50,    51,    52,    53,
     578,    55,    56,    57,    58,    59,   157,    61,   338,   454,
     580,    65,    66,    67,   456,   454,    70,    71,   624,   586,
      78,    75,    76,    77,    78,    79,    48,    49,    50,   615,
      52,    53,   134,    55,    56,    57,    58,    59,   459,    61,
      92,    95,   431,    -1,    -1,    99,   100,    -1,    -1,    -1,
      -1,    -1,    -1,   562,   108,   109,    -1,   111,    -1,    -1,
     114,    -1,   116,    -1,   118,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    24,    -1,   128,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,   138,    -1,    -1,   141,    40,    41,
      42,    43,    44,    45,    46,    47,    48,    49,    50,    51,
      52,    53,    -1,    55,    56,    57,    58,    59,    -1,    61,
      -1,    -1,    -1,    65,    66,    67,    -1,    -1,    70,    71,
      -1,    -1,    -1,    75,    76,    77,    78,    79,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    27,    28,    -1,    -1,
      31,    -1,    -1,    -1,    35,    36,    -1,    99,   100,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   108,   109,    -1,   111,
      -1,    -1,   114,    -1,   116,    -1,   118,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   128,    -1,    -1,    27,
      28,    -1,    -1,    31,    -1,    -1,   138,    -1,    -1,   141,
      81,    82,    83,    84,    85,    86,    87,    88,    89,    90,
      91,    92,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,   105,   106,   107,   108,    -1,    -1,
      -1,   112,   113,    -1,   115,   116,   117,    -1,    -1,   120,
     121,   122,   123,    81,    82,    83,    84,    85,    86,    87,
      88,    89,    90,    91,    92,    27,    28,    -1,    -1,    31,
      -1,   142,    -1,    -1,    -1,    -1,    -1,   105,   106,   107,
     108,    -1,    -1,    -1,   112,   113,    -1,   115,   116,   117,
      -1,    -1,   120,   121,   122,   123,    -1,    -1,    -1,    -1,
      -1,   129,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,   142,    -1,    -1,    -1,    -1,    81,
      82,    83,    84,    85,    86,    87,    88,    89,    90,    91,
      92,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,   105,   106,   107,   108,    -1,    -1,    -1,
     112,   113,    -1,   115,   116,   117,    -1,    -1,   120,   121,
     122,   123,    -1,    -1,    -1,    -1,    -1,    41,    42,    43,
      44,    45,    46,    -1,    48,    49,    50,    51,    52,    53,
     142,    55,    56,    57,    58,    59,    60,    61,    -1,    -1,
      -1,    65,    66,    67,    -1,    -1,    70,    71,    -1,    -1,
      -1,    75,    76,    77,    78,    79,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    99,   100,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,   108,   109,    -1,   111,    -1,    -1,
     114,    41,   116,    -1,   118,    45,    46,    -1,    -1,    -1,
      -1,    -1,    52,    53,   128,    55,    56,    57,    58,    59,
      60,    61,   136,    -1,   138,    -1,   140,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    99,
     100,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   108,    -1,
      -1,   111,    -1,    -1,   114,    41,   116,    43,   118,    45,
      46,    -1,    -1,    49,    -1,    -1,    52,    53,   128,    55,
      56,    57,    58,    59,    -1,    61,   136,    -1,   138,    -1,
     140,    41,    42,    43,    44,    45,    46,    -1,    48,    49,
      50,    51,    52,    53,    -1,    55,    56,    57,    58,    59,
      -1,    61,    -1,    -1,    -1,    65,    66,    67,    -1,    -1,
      70,    71,    -1,    99,   100,    75,    76,    77,    78,    79,
      -1,    -1,   108,   109,    -1,   111,    -1,    -1,   114,    -1,
     116,    -1,   118,    -1,    -1,    95,    -1,    -1,    -1,    99,
     100,    -1,   128,    -1,    -1,    -1,    -1,    -1,   108,   109,
      -1,   111,   138,    -1,   114,    -1,   116,    -1,   118,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   128,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   138,    41,
      42,    43,    44,    45,    46,    47,    48,    49,    50,    51,
      52,    53,    -1,    55,    56,    57,    58,    59,    -1,    61,
      -1,    -1,    -1,    65,    66,    67,    -1,    -1,    70,    71,
      -1,    -1,    -1,    75,    76,    77,    78,    79,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    99,   100,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   108,   109,    -1,   111,
      -1,    -1,   114,    -1,   116,    -1,   118,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   128,    -1,    -1,    -1,
      41,    42,    43,    44,    45,    46,   138,    48,    49,    50,
      51,    52,    53,    -1,    55,    56,    57,    58,    59,    -1,
      61,    -1,    -1,    -1,    65,    66,    67,    -1,    -1,    70,
      71,    -1,    -1,    -1,    75,    76,    77,    78,    79,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    95,    -1,    -1,    -1,    99,   100,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,   108,   109,    -1,
     111,    -1,    -1,   114,    -1,   116,    -1,   118,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,   128,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,   138,    41,    42,
      43,    44,    45,    46,    47,    48,    49,    50,    51,    52,
      53,    -1,    55,    56,    57,    58,    59,    -1,    61,    -1,
      -1,    -1,    65,    66,    67,    -1,    -1,    70,    71,    -1,
      -1,    -1,    75,    76,    77,    78,    79,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    99,   100,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,   108,   109,    -1,   111,    -1,
      -1,   114,    -1,   116,    -1,   118,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,   128,    -1,    -1,    -1,    41,
      42,    43,    44,    45,    46,   138,    48,    49,    50,    51,
      52,    53,    -1,    55,    56,    57,    58,    59,    -1,    61,
      -1,    -1,    -1,    65,    66,    67,    -1,    -1,    70,    71,
      -1,    -1,    -1,    75,    76,    77,    78,    79,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    99,   100,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   108,   109,    -1,   111,
      -1,    -1,   114,    -1,   116,    -1,   118,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   128,    -1,    -1,    -1,
      41,    -1,    43,    44,    45,    46,   138,    48,    49,    50,
      -1,    52,    53,    -1,    55,    56,    57,    58,    59,    -1,
      61,    -1,    -1,    -1,    -1,    41,    -1,    -1,    -1,    45,
      46,    -1,    -1,    -1,    -1,    -1,    52,    53,    -1,    55,
      56,    57,    58,    59,    -1,    61,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    99,   100,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,   108,   109,    -1,
     111,   112,    -1,   114,    -1,   116,    -1,   118,    -1,    95,
      -1,    -1,    -1,    99,   100,    -1,    -1,   128,    -1,    -1,
      -1,    -1,   108,    -1,    -1,   111,    -1,   138,   114,    41,
     116,    -1,   118,    45,    46,    -1,    -1,    -1,    -1,    -1,
      52,    53,   128,    55,    56,    57,    58,    59,    -1,    61,
      -1,    -1,   138,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    99,   100,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   108,    -1,    -1,   111,
      -1,    -1,   114,    -1,   116,    -1,   118,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   128,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   138,    81,    82,    83,
      84,    85,    86,    87,    88,    89,    90,    91,    92,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,   105,   106,   107,   108,    -1,    -1,    -1,   112,   113,
      -1,   115,   116,   117,    -1,    -1,   120,   121,   122,   123,
      -1,    -1,    -1,    -1,    -1,   129,    81,    82,    83,    84,
      85,    86,    87,    88,    89,    90,    91,    92,   142,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
     105,   106,   107,   108,    -1,    -1,    -1,   112,   113,    -1,
     115,   116,   117,    -1,    -1,   120,   121,   122,   123,    -1,
      -1,    -1,    -1,    -1,   129,    81,    82,    83,    84,    85,
      86,    87,    88,    89,    90,    91,    92,   142,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,   105,
     106,   107,   108,    -1,    -1,    -1,   112,   113,    -1,   115,
     116,   117,    -1,    -1,   120,   121,   122,   123,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,    -1,
      -1,    -1,    -1,    -1,    -1,    -1,   142
  };

  const short
  database_parser::yystos_[] =
  {
       0,     1,   159,   160,   161,   162,     0,   161,     5,   175,
      38,    39,    99,   197,   127,   176,   178,     4,     7,     8,
     179,   181,   182,   187,     5,   127,    38,     6,   187,     9,
      13,    14,    62,    63,    64,   188,   193,   195,   198,   199,
     200,   221,   222,   223,    38,    39,   180,   184,   138,     5,
     197,   197,   197,    38,   228,   229,    38,    96,    97,   230,
     231,    38,   224,   225,    15,    16,   201,   202,   203,   204,
      24,    40,    41,    42,    43,    44,    45,    46,    47,    48,
      49,    50,    51,    52,    53,    55,    56,    57,    58,    59,
      61,    65,    66,    67,    70,    71,    75,    76,    77,    78,
      79,    99,   100,   108,   109,   111,   114,   116,   118,   128,
     138,   141,   171,   173,   219,   221,   236,   237,   250,   251,
     252,   253,   254,   255,   258,   259,   263,   264,   267,   268,
     271,   272,   274,   275,   276,   277,   278,   279,   290,   291,
     292,   296,   297,   302,   127,   223,   127,   185,   183,   177,
     197,   127,   127,   127,   126,    38,    38,   126,   226,   126,
      19,   210,   211,   205,   236,   128,   256,   128,   288,   288,
     256,    98,   293,    98,   280,   280,   103,   273,   273,   273,
     275,   275,   275,   275,   275,    53,   128,   138,   290,   269,
     290,   290,   290,    53,    95,   236,   237,   258,   290,    60,
     128,   136,   140,   258,   290,   301,   236,   236,    20,    24,
     125,   126,   130,   163,   164,   165,   168,   170,    23,    26,
      33,    27,    28,    68,    69,    72,    73,    74,   130,   166,
     167,   168,   170,   288,    48,    50,   112,   128,   266,   267,
     287,   290,    27,    28,    31,    81,    82,    83,    84,    85,
      86,    87,    88,    89,    90,    91,    92,   105,   106,   107,
     108,   112,   113,   115,   116,   117,   120,   121,   122,   123,
     142,   130,   169,   170,   288,     6,    10,    11,    12,   186,
     189,   193,   195,   221,   185,   127,   196,   194,   229,   231,
     124,   225,    17,    16,   195,   197,   206,   207,   208,   209,
     210,   257,   258,   289,   290,   136,   281,    55,   283,    56,
     285,   258,    47,    47,   275,   275,   275,   275,    53,    95,
     290,   290,   136,    93,    57,   129,   129,   129,   287,    53,
     258,   290,   298,   299,   140,   126,   140,   273,   273,   236,
     236,    47,    48,    49,    50,    52,   292,   164,    33,    53,
     253,    47,   258,   290,   258,   258,   273,   273,   273,   273,
     273,   167,   290,   258,   124,   264,   290,   290,   253,   290,
     290,   290,   290,   290,   290,   290,   290,   290,   290,   290,
     290,   290,   290,   290,   290,   290,   290,   290,   290,   290,
     290,   290,   290,   290,   170,     7,   197,   197,   197,   140,
     220,   221,   232,   233,   234,   235,   237,   258,   290,   219,
     227,    18,   197,   212,   213,   214,   216,   217,   127,   219,
     221,   203,   126,   129,   126,   129,    55,    56,    58,    59,
      61,   294,   295,   136,   284,   286,    93,    57,    58,   258,
     290,    93,   139,   287,   300,    58,    53,    54,   111,   144,
     147,   261,   262,   290,   134,   238,   238,    94,    94,    94,
      94,    94,    47,   258,   290,   258,   258,   258,   258,   258,
     129,   258,    32,   127,   127,   127,   127,   127,   232,    35,
      36,    35,    36,    35,    36,   127,    57,    24,   197,   218,
     124,   127,   125,   126,   136,    17,   258,   290,   137,   295,
      53,   282,   126,   126,   290,    93,   137,   129,   129,   258,
     290,   258,   137,   126,    35,   258,   258,   125,   138,    47,
      53,   103,   239,   240,   241,   242,   243,   244,   136,   245,
     245,   236,   258,   268,    44,   290,   258,   290,   190,   191,
     192,   237,   237,   258,   258,   290,   290,    93,   101,   101,
     163,   213,   214,   216,   215,   216,   212,    53,   137,    55,
      56,   290,   270,   288,   288,   172,   174,   140,   290,    58,
     290,   145,   148,   262,   258,   103,   241,   243,   125,   135,
     126,   135,   135,   244,    47,    53,   101,   246,   247,   248,
     249,   236,   236,   131,   131,   131,   131,   131,   219,   219,
     219,   258,   136,   126,   137,   127,    48,    50,   128,   264,
     265,   271,   129,   129,   139,   138,   260,   262,   260,   140,
     103,   240,   242,   248,   125,   137,   137,   249,   127,   127,
     127,   215,   216,   258,   288,   288,   258,   261,   146,   247,
     137,   129,   140,   140,   260
  };

  const short
  database_parser::yyr1_[] =
  {
       0,   158,   159,   159,   159,   160,   160,   162,   161,   163,
     163,   164,   164,   164,   165,   166,   166,   167,   167,   168,
     168,   168,   169,   169,   170,   171,   172,   171,   171,   173,
     174,   173,   173,   176,   175,   177,   177,   178,   178,   179,
     180,   180,   181,   181,   183,   182,   184,   182,   185,   185,
     186,   186,   186,   187,   187,   188,   188,   188,   188,   190,
     189,   189,   191,   189,   192,   189,   194,   193,   196,   195,
     197,   197,   197,   198,   199,   200,   201,   202,   201,   203,
     203,   204,   205,   205,   206,   207,   207,   208,   207,   207,
     207,   209,   210,   211,   211,   212,   212,   213,   213,   214,
     214,   214,   214,   214,   215,   215,   216,   216,   216,   216,
     216,   216,   217,   218,   217,   219,   219,   220,   220,   221,
     222,   222,   223,   223,   223,   224,   224,   226,   227,   225,
     228,   228,   229,   230,   230,   231,   231,   231,   232,   232,
     232,   233,   233,   234,   234,   235,   235,   236,   236,   237,
     237,   237,   237,   237,   237,   237,   237,   237,   237,   238,
     238,   238,   238,   239,   239,   240,   241,   241,   242,   243,
     243,   244,   244,   245,   245,   245,   246,   246,   247,   248,
     248,   249,   249,   250,   250,   251,   251,   252,   252,   252,
     252,   252,   252,   252,   252,   252,   253,   254,   254,   254,
     254,   254,   255,   255,   256,   257,   257,   258,   258,   258,
     258,   258,   258,   258,   259,   260,   260,   261,   261,   261,
     262,   262,   262,   262,   262,   263,   263,   263,   264,   264,
     264,   265,   265,   265,   265,   265,   266,   266,   267,   267,
     267,   267,   268,   268,   268,   268,   268,   268,   268,   268,
     268,   268,   268,   268,   268,   268,   268,   268,   268,   268,
     268,   269,   270,   268,   271,   272,   272,   273,   273,   274,
     274,   274,   274,   274,   274,   274,   274,   274,   275,   275,
     275,   275,   275,   275,   276,   277,   277,   278,   279,   280,
     281,   280,   282,   282,   283,   284,   283,   285,   286,   285,
     287,   287,   288,   289,   289,   290,   290,   290,   290,   291,
     291,   291,   291,   291,   292,   292,   292,   292,   292,   292,
     292,   292,   293,   293,   294,   294,   295,   295,   295,   295,
     295,   296,   296,   296,   296,   296,   296,   296,   296,   297,
     297,   297,   297,   297,   297,   297,   297,   297,   297,   297,
     299,   298,   300,   298,   301,   301,   302,   302
  };

  const signed char
  database_parser::yyr2_[] =
  {
       0,     2,     0,     1,     1,     2,     1,     0,     2,     1,
       2,     1,     1,     1,     5,     1,     2,     1,     1,     5,
       5,     5,     1,     2,     5,     6,     0,     8,     2,     6,
       0,     8,     2,     0,    10,     0,     1,     0,     2,     4,
       1,     1,     1,     2,     0,     6,     0,     7,     0,     2,
       1,     1,     1,     0,     2,     1,     1,     1,     1,     0,
       6,     1,     0,     6,     0,     6,     0,     6,     0,     6,
       1,     1,     1,     2,     2,     3,     1,     0,     2,     3,
       1,     1,     0,     2,     2,     5,     2,     0,     2,     1,
       1,     2,     4,     0,     1,     1,     3,     1,     3,     0,
       1,     4,     3,     6,     1,     3,     1,     1,     2,     3,
       2,     3,     1,     0,     3,     1,     2,     1,     2,     2,
       1,     2,     2,     2,     2,     1,     3,     0,     0,     7,
       1,     3,     1,     1,     3,     1,     2,     2,     1,     1,
       1,     3,     3,     3,     3,     3,     3,     1,     1,     1,
       1,     2,     3,     3,     6,     6,     2,     3,     2,     0,
       3,     3,     3,     1,     3,     2,     1,     3,     2,     1,
       2,     1,     1,     0,     3,     3,     1,     3,     2,     1,
       2,     1,     1,     1,     3,     1,     1,     3,     3,     3,
       3,     4,     4,     4,     5,     5,     1,     1,     3,     3,
       3,     3,     2,     2,     3,     1,     3,     1,     2,     1,
       1,     3,     1,     1,     7,     1,     3,     0,     1,     3,
       1,     1,     3,     6,     4,     1,     1,     3,     2,     4,
       3,     1,     1,     1,     3,     1,     1,     3,     1,     1,
       1,     1,     1,     3,     3,     3,     3,     3,     3,     3,
       3,     3,     3,     3,     3,     3,     3,     3,     3,     3,
       3,     0,     0,     7,     2,     1,     1,     0,     1,     3,
       3,     3,     4,     4,     4,     4,     4,     1,     1,     2,
       3,     3,     3,     3,     1,     1,     1,     3,     3,     0,
       0,     5,     1,     2,     1,     0,     4,     1,     0,     4,
       0,     2,     3,     1,     3,     1,     1,     2,     1,     1,
       1,     1,     1,     3,     2,     1,     1,     1,     1,     1,
       1,     1,     0,     4,     1,     2,     1,     1,     1,     1,
       1,     2,     1,     2,     3,     3,     2,     3,     3,     2,
       1,     3,     6,     9,     3,     3,     3,     2,     2,     2,
       0,     2,     0,     4,     1,     3,     1,     1
  };


#if MLIDEBUG || 1
  // YYTNAME[SYMBOL-NUM] -- String name of the symbol SYMBOL-NUM.
  // First, the terminals, then, starting at \a YYNTOKENS, nonterminals.
  const char*
  const database_parser::yytname_[] =
  {
  "\"end of file\"", "error", "\"invalid token\"", "\"token error\"",
  "\"include\"", "\"theory\"", "\"end\"", "\"formal system\"",
  "\"system\"", "\"definition\"", "\"postulate\"", "\"axiom\"", "\"rule\"",
  "\"conjecture\"", "\"theorem\"", "\"proof\"", "\"∎\"", "\"by\"",
  "\"premise\"", "\"result\"", "\"⊩\"", "\"or\"", "\"and\"", "\"not\"",
  "\"⊢\"", "\"≡\"", "\"≢\"", "\"≣\"", "\"≣̷\"", "\"fail\"", "\"succeed\"",
  "\"free for\"", "\"in\"", "\"free in\"", "\"use\"", "\"≔\"", "\"≕\"",
  "\"≝\"", "\"name\"", "\"label\"", "\"metapredicate constant\"",
  "\"function\"", "\"predicate\"", "\"predicate constant\"",
  "\"atom constant\"", "\"function constant\"", "\"term constant\"",
  "\"metaformula variable\"", "\"object formula variable\"",
  "\"predicate variable\"", "\"atom variable\"",
  "\"prefix formula variable\"", "\"function variable\"",
  "\"object variable\"", "\"code variable\"", "\"all variable\"",
  "\"exist variable\"", "\"function map variable\"", "\"Set variable\"",
  "\"set variable\"", "\"set variable definition\"",
  "\"implicit set variable\"", "\"identifier constant\"",
  "\"identifier variable\"", "\"identifier function\"", "\"∀\"", "\"∃\"",
  "\"¬\"", "\"∧\"", "\"∨\"", "\"⋀\"", "\"⋁\"", "\"⇒\"", "\"⇐\"", "\"⇔\"",
  "prefix_not_key", "prefix_and_key", "prefix_or_key",
  "prefix_implies_key", "prefix_equivalent_key", "\"ℕ\"", "\"<\"", "\">\"",
  "\"≤\"", "\"≥\"", "\"≮\"", "\"≯\"", "\"≰\"", "\"≱\"", "\"=\"", "\"≠\"",
  "\"∣\"", "\"∤\"", "\"↦\"", "\"⤇\"", "\"𝛌\"", "\"°\"", "\"•\"", "\"ₓ\"",
  "\"natural number value\"", "\"integer value\"",
  "\"subscript natural number value\"", "\"subscript integer value\"",
  "\"superscript natural number value\"", "\"superscript integer value\"",
  "\"!\"", "\"⋅\"", "\"+\"", "\"-\"", "\"Set\"", "\"Pow\"", "\"∅\"",
  "\"∈\"", "\"∉\"", "\"∁\"", "\"∪\"", "\"∩\"", "\"∖\"", "\"⋃\"", "\"⋂\"",
  "\"⊆\"", "\"⊊\"", "\"⊇\"", "\"⊋\"", "\":\"", "\";\"", "\",\"", "\".\"",
  "\"(\"", "\")\"", "\"[\"", "\"]\"", "\"⟨\"", "\"⟩\"", "\"⁽\"", "\"⁾\"",
  "\"₍\"", "\"₎\"", "\"{\"", "\"|\"", "\"}\"", "\"~\"", "\"/\"",
  "\"\\\\\"", "\"if\"", "\"then\"", "\"else\"", "\"while\"", "\"do\"",
  "\"loop\"", "\"for\"", "\"break\"", "\"continue\"", "\"throw\"",
  "\"try\"", "\"catch\"", "\"⊣\"", "unary_minus", "$accept", "file",
  "file_contents", "command", "$@1", "metaformula_substitution_sequence",
  "substitution_for_metaformula", "metaformula_substitution",
  "formula_substitution_sequence", "substitution_for_formula",
  "formula_substitution", "term_substitution_sequence",
  "term_substitution", "predicate_function_application", "$@2",
  "term_function_application", "$@3", "theory", "$@4", "end_theory_name",
  "include_theories", "include_theory", "theory_name", "theory_body",
  "formal_system", "$@5", "$@6", "formal_system_body",
  "formal_system_body_item", "theory_body_list", "theory_body_item",
  "postulate", "$@7", "$@8", "$@9", "conjecture", "$@10",
  "definition_labelstatement", "$@11", "statement_name", "theorem",
  "theorem_statement", "theorem_head", "proof", "$@12", "compound-proof",
  "proof_head", "proof_lines", "statement_label", "proof_line", "$@13",
  "subproof_statement", "proof_of_conclusion", "optional-result",
  "find_statement", "find_statement_list", "find_statement_sequence",
  "find_definition_sequence", "find_statement_item", "find_statement_name",
  "@14", "statement", "definition_statement", "identifier_declaration",
  "declarator_list", "declarator_identifier_list",
  "identifier_function_list", "identifier_function_name", "$@15", "$@16",
  "identifier_constant_list", "identifier_constant_name",
  "identifier_variable_list", "identifier_variable_name", "definition",
  "metaformula_definition", "object_formula_definition", "term_definition",
  "metaformula", "pure_metaformula", "optional_varied_variable_matrix",
  "varied_variable_conclusions", "varied_variable_conclusion",
  "varied_variable_premises", "varied_variable_premise",
  "varied_variable_set", "varied_variable",
  "optional_varied_in_reduction_variable_sequence",
  "varied_in_reduction_variable_conclusions",
  "varied_in_reduction_variable_conclusion",
  "varied_in_reduction_variable_set", "varied_in_reduction_variable",
  "simple_metaformula", "atomic_metaformula", "special_metaformula",
  "meta_object_free", "metapredicate", "metapredicate_function",
  "metapredicate_argument", "metapredicate_argument_body",
  "object_formula", "hoare_triple", "code_statement", "code_sequence",
  "code_term", "very_simple_formula", "quantized_formula",
  "simple_formula", "quantized_body", "atomic_formula", "predicate",
  "$@17", "$@18", "predicate_expression", "predicate_identifier",
  "optional_superscript_natural_number_value", "logic_formula",
  "prefix_logic_formula", "quantizer_declaration",
  "quantized_variable_list", "all_variable_list", "exist_variable_list",
  "exclusion_set", "$@19", "exclusion_list", "all_identifier_list", "$@20",
  "exist_identifier_list", "$@21", "optional_in_term", "tuple",
  "tuple_body", "term", "simple_term", "term_identifier",
  "variable_exclusion_set", "variable_exclusion_list", "bound_variable",
  "function_term", "set_term", "implicit_set_identifier_list", "$@22",
  "$@23", "set_member_list", "function_term_identifier", YY_NULLPTR
  };
#endif


#if MLIDEBUG
  const short
  database_parser::yyrline_[] =
  {
       0,   785,   785,   786,   787,   796,   797,   802,   802,   807,
     808,   813,   814,   815,   820,   825,   826,   831,   832,   837,
     838,   839,   844,   845,   850,   855,   858,   858,   861,   866,
     869,   869,   872,   878,   877,   896,   897,   902,   903,   907,
     919,   920,   925,   926,   932,   931,   936,   935,   943,   944,
     949,   950,   951,   956,   957,   967,   968,   969,   971,   977,
     976,   982,   984,   983,   996,   995,  1012,  1011,  1021,  1020,
    1030,  1031,  1032,  1037,  1051,  1061,  1071,  1072,  1072,  1086,
    1091,  1096,  1105,  1106,  1111,  1119,  1149,  1164,  1164,  1168,
    1179,  1184,  1194,  1204,  1205,  1210,  1211,  1216,  1217,  1222,
    1223,  1224,  1228,  1229,  1235,  1236,  1241,  1244,  1247,  1260,
    1274,  1279,  1289,  1303,  1303,  1345,  1346,  1390,  1391,  1396,
    1401,  1402,  1407,  1408,  1409,  1414,  1415,  1426,  1427,  1426,
    1461,  1462,  1467,  1482,  1483,  1488,  1499,  1510,  1525,  1526,
    1527,  1532,  1535,  1547,  1550,  1562,  1571,  1578,  1579,  1584,
    1585,  1586,  1589,  1592,  1595,  1658,  1714,  1716,  1717,  1723,
    1724,  1725,  1726,  1730,  1731,  1736,  1741,  1744,  1748,  1753,
    1754,  1758,  1759,  1764,  1765,  1766,  1770,  1771,  1776,  1782,
    1783,  1787,  1788,  1793,  1794,  1799,  1800,  1812,  1815,  1818,
    1821,  1824,  1827,  1830,  1833,  1836,  1843,  1848,  1849,  1850,
    1851,  1852,  1857,  1861,  1869,  1874,  1878,  1886,  1887,  1888,
    1889,  1890,  1891,  1892,  1897,  1908,  1909,  1914,  1915,  1916,
    1921,  1922,  1923,  1924,  1925,  1930,  1931,  1932,  1937,  1944,
    1951,  1962,  1963,  1964,  1965,  1966,  1972,  1973,  1977,  1978,
    1979,  1980,  1986,  1987,  1988,  1991,  1992,  1995,  1996,  1997,
    1998,  1999,  2000,  2001,  2002,  2004,  2005,  2006,  2007,  2008,
    2009,  2010,  2011,  2010,  2020,  2027,  2028,  2033,  2034,  2046,
    2052,  2058,  2064,  2070,  2076,  2082,  2088,  2094,  2099,  2100,
    2104,  2108,  2112,  2116,  2124,  2128,  2129,  2134,  2146,  2158,
    2159,  2159,  2167,  2168,  2178,  2182,  2182,  2192,  2196,  2196,
    2207,  2208,  2215,  2220,  2224,  2232,  2233,  2234,  2237,  2242,
    2243,  2244,  2245,  2246,  2251,  2255,  2256,  2257,  2258,  2259,
    2260,  2261,  2266,  2267,  2272,  2273,  2281,  2282,  2283,  2284,
    2285,  2290,  2293,  2294,  2298,  2302,  2306,  2310,  2314,  2322,
    2323,  2324,  2325,  2329,  2337,  2341,  2345,  2349,  2353,  2357,
    2365,  2365,  2370,  2370,  2380,  2385,  2393,  2394
  };

  void
  database_parser::yy_stack_print_ () const
  {
    *yycdebug_ << "Stack now";
    for (stack_type::const_iterator
           i = yystack_.begin (),
           i_end = yystack_.end ();
         i != i_end; ++i)
      *yycdebug_ << ' ' << int (i->state);
    *yycdebug_ << '\n';
  }

  void
  database_parser::yy_reduce_print_ (int yyrule) const
  {
    int yylno = yyrline_[yyrule];
    int yynrhs = yyr2_[yyrule];
    // Print the symbols being reduced, and their result.
    *yycdebug_ << "Reducing stack by rule " << yyrule - 1
               << " (line " << yylno << "):\n";
    // The symbols being reduced.
    for (int yyi = 0; yyi < yynrhs; yyi++)
      YY_SYMBOL_PRINT ("   $" << yyi + 1 << " =",
                       yystack_[(yynrhs) - (yyi + 1)]);
  }
#endif // MLIDEBUG

  database_parser::symbol_kind_type
  database_parser::yytranslate_ (int t) YY_NOEXCEPT
  {
    // YYTRANSLATE[TOKEN-NUM] -- Symbol number corresponding to
    // TOKEN-NUM as returned by yylex.
    static
    const unsigned char
    translate_table[] =
    {
       0,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     2,     2,     2,     2,
       2,     2,     2,     2,     2,     2,     1,     2,     3,     4,
       5,     6,     7,     8,     9,    10,    11,    12,    13,    14,
      15,    16,    17,    18,    19,    20,    21,    22,    23,    24,
      25,    26,    27,    28,    29,    30,    31,    32,    33,    34,
      35,    36,    37,    38,    39,    40,    41,    42,    43,    44,
      45,    46,    47,    48,    49,    50,    51,    52,    53,    54,
      55,    56,    57,    58,    59,    60,    61,    62,    63,    64,
      65,    66,    67,    68,    69,    70,    71,    72,    73,    74,
      75,    76,    77,    78,    79,    80,    81,    82,    83,    84,
      85,    86,    87,    88,    89,    90,    91,    92,    93,    94,
      95,    96,    97,    98,    99,   100,   101,   102,   103,   104,
     105,   106,   107,   108,   109,   110,   111,   112,   113,   114,
     115,   116,   117,   118,   119,   120,   121,   122,   123,   124,
     125,   126,   127,   128,   129,   130,   131,   132,   133,   134,
     135,   136,   137,   138,   139,   140,   141,   142,   143,   144,
     145,   146,   147,   148,   149,   150,   151,   152,   153,   154,
     155,   156,   157
    };
    // Last valid token kind.
    const int code_max = 412;

    if (t <= 0)
      return symbol_kind::S_YYEOF;
    else if (t <= code_max)
      return static_cast <symbol_kind_type> (translate_table[t]);
    else
      return symbol_kind::S_YYUNDEF;
  }

#line 25 "../../mli-root/src/database-parser.yy"
} // mli
#line 6897 "../../mli-root/src/database-parser.cc"

#line 2398 "../../mli-root/src/database-parser.yy"


  extern std::istream::pos_type line_position;

namespace mli {

  void database_parser::error(const location_type& loc, const std::string& errstr) {
    diagnostic(loc, errstr, mlilex.in(), line_position);
  }


  void theory_database::read(std::istream& is) {
    database_lexer lex(is, std::cout);

    database_parser p(*this, lex);
    p.set_debug_level(trace_value & trace_parser);  // Whether tracing the parseer.

    if (p.parse() != 0)
      is.setstate(std::ios::failbit);
    else
      is.clear(is.rdstate() & ~(std::ios::failbit | std::ios::badbit));
  }

} // namespace mli

