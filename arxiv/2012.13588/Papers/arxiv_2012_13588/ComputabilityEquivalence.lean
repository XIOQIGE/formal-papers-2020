module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lu Liu, "The combinatorial equivalence of a
   computability theoretic question", arXiv:2012.13588, https://arxiv.org/abs/2012.13588.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13588.ComputabilityForward
public import Papers.arxiv_2012_13588.ComputabilityBackward

/-!
# Combinatorial Equivalence Theorems (`combth0`, `combth1`, `combques0`)

This module combines the forward and backward computability reductions to establish the
unrelativized and relativized combinatorial equivalence theorems for the variable word infinite
problem $\mathrm{VWI}(d, k)$ and the sectionally-homogeneous avoidance property $\mathrm{Ensh}_k^d$,
as well as the combinatorial reformulation of the Miller–Solomon question on $\mathrm{VWI}(2, 2)$,
all in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_13588.exists_ensh_iff_exists_treeColoring_without_computable_vwiSolution`:
  equivalence between the existence of $X \in \mathrm{Ensh}_k^d$ and the existence of a
  $\mathrm{VWI}(d, k)$ instance $c$ admitting no $c$-computable solution.
* `Papers.arxiv_2012_13588.exists_ensh_iff_not_everyVwiAdmitsComputableSolution`,
  `Papers.arxiv_2012_13588.everyVwiAdmitsComputableSolution_iff_not_exists_ensh`,
  `Papers.arxiv_2012_13588.everyVwiAdmitsComputableSolution_two_two_iff_not_exists_ensh`,
  `Papers.arxiv_2012_13588.everyVwiAdmitsComputableSolution_two_two_iff_forall_not_ensh`:
  equivalences for computable solvability of $\mathrm{VWI}(d, k)$ and $\mathrm{VWI}(2, 2)$.
* `Papers.arxiv_2012_13588.exists_ensh_jump_iff_exists_unsolvable_vwi`,
  `Papers.arxiv_2012_13588.exists_ensh_jump_iff_exists_unsolvable_vwi_in_oracle`,
  `Papers.arxiv_2012_13588.oracleClass_ensh_jump_eq_oracleClass_unsolvable_vwi`,
  `Papers.arxiv_2012_13588.oracleClass_ensh_jump_eq_oracleClass_unsolvable_in_oracle`:
  equality of the oracle class $\{D \subseteq \omega : D' \text{ computes } X \in \mathrm{Ensh}\}$
  and $\{D \subseteq \omega : D \text{ computes } c \text{ with no computable solution}\}$.

## Source correspondence

* Section 2, Question 2.4, and Section 3
  (`combth0`, lines 724–725):
  `everyVwiAdmitsComputableSolution_two_two_iff_not_exists_ensh`,
  `everyVwiAdmitsComputableSolution_two_two_iff_forall_not_ensh`.
* Section 3, Theorem 3.4:
  `exists_ensh_iff_exists_treeColoring_without_computable_vwiSolution`,
  `exists_ensh_iff_not_everyVwiAdmitsComputableSolution`.
* Section 3, Theorem 3.5:
  `exists_ensh_jump_iff_exists_unsolvable_vwi`,
  `exists_ensh_jump_iff_exists_unsolvable_vwi_in_oracle`,
  `oracleClass_ensh_jump_eq_oracleClass_unsolvable_vwi`,
  `oracleClass_ensh_jump_eq_oracleClass_unsolvable_in_oracle`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13588

/-- Unrelativized combinatorial equivalence: there exists an infinite sequence
`X ∈ Ensh d k` if and only if there exists a tree coloring `c : TreeColoring d k` that admits no
`c`-computable `VWI(d, k)` solution. -/
theorem exists_ensh_iff_exists_treeColoring_without_computable_vwiSolution (d k : ℕ) :
    (∃ X : ℕ → ℕ, Ensh d k X) ↔
      ∃ c : TreeColoring d k,
        ¬ ∃ v : InfVarWord d, IsVwiSolution c v ∧ IsComputableFromColoring c v :=
  ⟨fun ⟨_, hX⟩ => exists_treeColoring_without_computable_vwiSolution_of_ensh hX,
   fun ⟨_, hc⟩ => exists_ensh_of_no_computable_vwiSolution hc⟩

/-- Equivalence between `∃ X, Ensh d k X` and the failure of every `VWI(d, k)` instance to
admit a self-computable solution. -/
theorem exists_ensh_iff_not_everyVwiAdmitsComputableSolution (d k : ℕ) :
    (∃ X : ℕ → ℕ, Ensh d k X) ↔ ¬ EveryVwiAdmitsComputableSolution d k := by
  rw [exists_ensh_iff_exists_treeColoring_without_computable_vwiSolution,
    everyVwiAdmitsComputableSolution_def]
  push Not
  rfl

/-- Every `VWI(d, k)` instance admits a self-computable solution if and only if `Ensh d k` is
empty. -/
theorem everyVwiAdmitsComputableSolution_iff_not_exists_ensh (d k : ℕ) :
    EveryVwiAdmitsComputableSolution d k ↔ ¬ ∃ X : ℕ → ℕ, Ensh d k X := by
  rw [exists_ensh_iff_not_everyVwiAdmitsComputableSolution, not_not]

/-- Equivalence between the Miller–Solomon question for `VWI(2, 2)` and the emptiness of
`Ensh 2 2`. -/
theorem everyVwiAdmitsComputableSolution_two_two_iff_not_exists_ensh :
    EveryVwiAdmitsComputableSolution 2 2 ↔ ¬ ∃ X : ℕ → ℕ, Ensh 2 2 X :=
  everyVwiAdmitsComputableSolution_iff_not_exists_ensh 2 2

/-- Universal form of the Miller–Solomon equivalence: every `VWI(2, 2)` instance admits a
self-computable solution if and only if no `ω`-sequence of positive integers satisfies `Ensh 2 2`.
-/
theorem everyVwiAdmitsComputableSolution_two_two_iff_forall_not_ensh :
    EveryVwiAdmitsComputableSolution 2 2 ↔ ∀ X : ℕ → ℕ, ¬ Ensh 2 2 X := by
  rw [everyVwiAdmitsComputableSolution_two_two_iff_not_exists_ensh, not_exists]

/-- Relativized oracle equivalence: `D'` computes a member of `Ensh d k` if and only if `D`
computes a `VWI(d, k)` instance admitting no `c`-computable solution. -/
theorem exists_ensh_jump_iff_exists_unsolvable_vwi (d k : ℕ) (D : Set ℕ) :
    (∃ X : ℕ → ℕ, Ensh d k X ∧ ComputableIn {D.jump.oracle} X) ↔
      ∃ c : TreeColoring d k,
        ComputableIn {D.oracle} c ∧
        ¬ ∃ v : InfVarWord d, IsVwiSolution c v ∧ IsComputableFromColoring c v :=
  ⟨fun ⟨_, hX, hXcomp⟩ => exists_computableIn_treeColoring_without_vwiSolution hX hXcomp,
   fun ⟨_, hc_comp, hc_nosol⟩ =>
     exists_ensh_computableIn_jump_of_no_computable_vwiSolution hc_comp hc_nosol⟩

/-- Relativized oracle equivalence with `D`-computable solutions: `D'` computes a member of
`Ensh d k` if and only if `D` computes a `VWI(d, k)` instance admitting no `D`-computable
solution. -/
theorem exists_ensh_jump_iff_exists_unsolvable_vwi_in_oracle (d k : ℕ) (D : Set ℕ) :
    (∃ X : ℕ → ℕ, Ensh d k X ∧ ComputableIn {D.jump.oracle} X) ↔
      ∃ c : TreeColoring d k,
        ComputableIn {D.oracle} c ∧
        ¬ ∃ v : InfVarWord d, IsVwiSolution c v ∧ ComputableIn {D.oracle} v := by
  refine ⟨fun ⟨_, hX, hXcomp⟩ =>
      exists_computableIn_treeColoring_without_computableIn_vwiSolution hX hXcomp,
    fun ⟨c, hc_comp, hc_nosol⟩ => ?_⟩
  refine exists_ensh_computableIn_jump_of_no_computable_vwiSolution hc_comp ?_
  exact fun ⟨v, hv, hvc⟩ => hc_nosol ⟨v, hv, hvc.computableIn hc_comp⟩

/-- Identicality of oracle classes: the class of sets `D ⊆ ω` whose Turing jump computes a member
of `Ensh d k` equals the class of sets `D ⊆ ω` that compute a `VWI(d, k)` instance admitting no
`c`-computable solution. -/
theorem oracleClass_ensh_jump_eq_oracleClass_unsolvable_vwi (d k : ℕ) :
    {D : Set ℕ | ∃ X : ℕ → ℕ, Ensh d k X ∧ ComputableIn {D.jump.oracle} X} =
      {D : Set ℕ | ∃ c : TreeColoring d k, ComputableIn {D.oracle} c ∧
        ¬ ∃ v : InfVarWord d, IsVwiSolution c v ∧ IsComputableFromColoring c v} := by
  ext D
  exact exists_ensh_jump_iff_exists_unsolvable_vwi d k D

/-- Identicality of oracle classes with `D`-computable solutions: the class of sets `D ⊆ ω` whose
Turing jump computes a member of `Ensh d k` equals the class of sets `D ⊆ ω` that compute a
`VWI(d, k)` instance admitting no `D`-computable solution. -/
theorem oracleClass_ensh_jump_eq_oracleClass_unsolvable_in_oracle (d k : ℕ) :
    {D : Set ℕ | ∃ X : ℕ → ℕ, Ensh d k X ∧ ComputableIn {D.jump.oracle} X} =
      {D : Set ℕ | ∃ c : TreeColoring d k, ComputableIn {D.oracle} c ∧
        ¬ ∃ v : InfVarWord d, IsVwiSolution c v ∧ ComputableIn {D.oracle} v} := by
  ext D
  exact exists_ensh_jump_iff_exists_unsolvable_vwi_in_oracle d k D

end Papers.arxiv_2012_13588
