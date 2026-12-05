# A Deductive Verification Framework For Higher Order Programs

Lean 4 formalization of Tiago Lopes Soares, *A Deductive Verification Framework For Higher Order
Programs* (`arXiv:2011.14044`). All definitions, verification conditions, case studies,
defunctionalization translation rules, and metatheorems are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Deductive Verification Framework For Higher Order Programs*
- **Author(s)**: Tiago Lopes Soares
- **Copyright**: Copyright © 2020 Tiago Lopes Soares (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.14044 (`arXiv:2011.14044`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the full technical content of `arXiv:2011.14044` inside
`namespace Papers.arxiv_2011_14044`, exported via `Papers/arxiv_2011_14044.lean`:

1. **Section 2 & Appendix A (`ArrayList.lean`)**: The introductory WhyML `ArrayList` record with
   invariant `0 ≤ size ≤ arr.size` and its `set` function, discharging all six Why3 verification
   conditions (bounds safety, invariant preservation, returned previous value, updated target slot,
   size preservation, and untouched-index frame condition).
2. **Section 3 & Appendices B–D (`ListExamples.lean`)**: Higher-order CPS and defunctionalized
   list reversal (`reverseAuxCps`, `RevKont`, `applyRev`, `reverseDefun`, Appendix C stack trace
   on `[1, 2, 3]`, and accumulator invariance) and list length (`lengthCps`, `LenKont`, `postLen`,
   `applyLen`, `lengthDefun`, `lengthFin`, and Why3 `post` verification conditions).
3. **Section 4.1–4.2 (`GospelPost.lean`)**: Two-stage curried lambda defunctionalization for
   `fun (x : int) (z : int) : int -> x + y` into separate type-indexed continuations `Kont1` and
   `Kont2` with `post1`/`post2` and `apply1`/`apply2`, together with the two-argument and
   arbitrary-arity GOSPEL `post` meta-predicate translation (`curriedPost2`, `CurriedSpec.multiPost`).
4. **Section 4.1 & Appendix E (`CoreML.lean`, `Pipeline.lean`)**: Formalization of the
   non-recursive core monomorphic ML subset of Appendix E (`Ty`, `BinOp`, `Expr`, `multiLam`),
   stack-based scoped `VarTypeEnv` shadow-restoration laws (`pop_push`, `popMany_pushMany`),
   free-variable analysis and semantic coincidence (`hoEval_env_congr`), syntax-directed type
   checking (`HasType`, `inferType`), strictly first-order target language `FOExpr`/`FOVal` with
   GADT-free type-indexed `ApplyTable`, defunctionalization compiler `defuncExpr`, and
   bidirectional big-step semantic preservation (`defunc_sound`, `defunc_complete`,
   `defuncExpr_int_iff`).
5. **Section 5.1 (`TreeHeight.lean`)**: Binary tree height case study on Mathlib's canonical
   `BinaryTree` and `BinaryTree.height`, with total termination of mutually recursive
   `heightTreeDefun`/`applyHeight`, GOSPEL `postHeight` verification conditions, and equivalence
   with higher-order CPS `heightTreeCps`.
6. **Section 5.2 & Appendix F (`SmallStepInterpreter.lean`)**: Small-step arithmetic expression
   interpreter (`Exp`, `EvalCtx` with `Cslib.HasContext`, `Step` with determinism, termination,
   confluence, convergence, and exact `numSubs`-step reduction via `Cslib.Foundations.Relation`),
   defunctionalized `Kont0` (isomorphic to `EvalCtx`), `decomposeTerm`, `decompose`, `red`, the
   explicit paper lemma `post_eval`, `Cslib.LawfulCongruence` for `evalEquiv`, the generalized
   meta-lemma `post_meta_congr`, total correctness `red_eq_eval`, and a formal proof of the
   Section 5.2 / Appendix F non-context continuation limitation (`not_extended_post_eval` and
   `extended_post_eval_of_isContext`).

## Module Structure

| Module | Source section(s) (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2011_14044.ArrayList` | §2 (`105-162`), App. A (`545-567`) | `ArrayList`, `ArrayList.set`, `ArrayList.set_spec`, `arrayList_set_nonvacuity` |
| `Papers.arxiv_2011_14044.ListExamples` | §3.1–3.2 (`163-259`), App. B–D (`569-640`) | `RevKont`, `reverseDefun_eq_reverse`, `reverseDefun_stack_trace`, `LenKont`, `postLen_applyLen`, `postLen_lengthDefun`, `lengthFin_eq_length`, `listExamples_nonvacuity` |
| `Papers.arxiv_2011_14044.GospelPost` | §4.1 (`278-341`), §4.2 (`345-374`) | `Kont1`, `Kont2`, `post1_apply1`, `post2_apply2`, `section4_app_example`, `curriedPost2_elim`, `curriedPost2_iff_of_functional`, `CurriedSpec.multiPost_applyChain`, `gospelPost_nonvacuity` |
| `Papers.arxiv_2011_14044.CoreML` | §4.1 (`265-344`), App. E (`644-793`) | `Ty`, `BinOp`, `Expr`, `multiLam`, `VarTypeEnv.pop_push`, `VarTypeEnv.popMany_pushMany`, `freeVars_section4_add`, `freeVars_section4_lam`, `inferType_eq_some_iff`, `hoEval_env_congr`, `hoEval_preservation` |
| `Papers.arxiv_2011_14044.Pipeline` | §4.1 (`265-344`), App. E (`644-793`) | `FOExpr`, `FOVal`, `ApplyTable`, `FOEval`, `defuncExpr`, `defuncExpr_of_hasType`, `defunc_sound`, `defunc_complete`, `defuncExpr_int_iff`, `pipeline_nonvacuity` |
| `Papers.arxiv_2011_14044.TreeHeight` | §5.1 (`378-419`) | `HeightKont`, `postHeight`, `heightTreeDefun`, `applyHeight`, `postHeight_applyHeight`, `postHeight_heightTreeDefun`, `heightTreeDefunMain_eq_height`, `heightTreeDefunMain_eq_cps`, `heightTree_nonvacuity` |
| `Papers.arxiv_2011_14044.SmallStepInterpreter` | §5.2 (`420-514`), App. F (`796-811`) | `Exp`, `EvalCtx`, `Step`, `step_convergent`, `relatesInSteps_const_eval`, `Kont0`, `kont0EquivEvalCtx`, `post_eval`, `post_meta_congr`, `decomposeTerm_spec`, `decompose_spec`, `red_eq_eval`, `red_eq_redCps`, `not_extended_post_eval`, `extended_post_eval_of_isContext`, `smallStep_nonvacuity` |

## Upstream Libraries Reused

- **Mathlib**: `BinaryTree` and `BinaryTree.height` (`Mathlib.Data.Tree.Basic`), `Finset`
  operations (`Mathlib.Data.Finset.*`), and `Equiv` (`Mathlib.Logic.Equiv.Defs`).
- **Cslib**: `Cslib.HasContext` (`Cslib.Foundations.Syntax.Context`), `Cslib.Congruence` and
  `Cslib.LawfulCongruence` (`Cslib.Foundations.Syntax.Congruence`), `Relation.Terminating`,
  `Relation.Confluent`, `Relation.Convergent`, `Relation.Normal`, and
  `Relation.RightUnique.to_confluent` (`Cslib.Foundations.Relation.Confluence`), and
  `Relation.RelatesInSteps` (`Cslib.Foundations.Relation.RelatesInSteps`).

## Scope and Modeling Choices

- **Pure state transition for `ArrayList.set` (§2)**: Mutable array updates in WhyML are modeled
  as a pure transition `(al.set i e hi : α × ArrayList α)` returning `(oldValue, updatedList)`
  using `ℕ` indices (capturing `0 ≤ i < al.size` and `0 ≤ size ≤ arr.length` without negative
  indices), matching the well-typed Section 2 postconditions (`main.tex:134-159`).
- **Consistent parameter order for `applyRev` (§3.1 / App. B)**: The paper's OCaml snippet defines
  `apply kont arg` (`main.tex:182, 573`) while writing `apply arg kont` at call sites
  (`main.tex:184, 192, 575, 578`). We use the consistent `(k : RevKont α) (arg : List α)` order,
  which type-checks cleanly and reproduces the exact Appendix C stack trace (`main.tex:588-610`).
- **Non-recursive core ML subset (§4.1 / App. E)**: `CoreML.lean` and `Pipeline.lean` formalize
  the non-recursive monomorphic core ML subset of Appendix E (pairs, lists, lambdas, applications,
  conditionals, sequencing, `let`-bindings, pattern matching, and binary operators) with explicit
  type annotations, proving type safety and bidirectional semantic preservation.
- **Polymorphism and total termination (§5.1–5.2)**: Whereas the paper's Why3 prototype targets
  partial correctness and monomorphic `int tree` (`main.tex:388, 525-526`), our Lean 4
  formalization proves total termination for mutually recursive `heightTreeDefun`/`applyHeight`
  and `red`, and generalizes `BinaryTree ℤ` to universe-polymorphic `BinaryTree α` alongside the
  explicit `BinaryTree ℤ` specialization (`heightTreeDefunMain_int_eq_height`).
