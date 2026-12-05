module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gershom Bazerman, Raymond Puzio, "The
   Topological and Logical Structure of Concurrency and Dependency via Distributive Lattices",
   arXiv:2004.05688 (v1), https://arxiv.org/abs/2004.05688. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Order.Chain.SymmetricChain
public import PaperLib.Order.Heyting.PosetComb
public import PaperLib.Order.UpperLower.Antichain
public import PaperLib.Order.UpperLower.CompactPoset
public import PaperLib.Order.UpperLower.Dilworth
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Sum.Order
public import Papers.arxiv_2004_05688.BrunsLakser

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.UpperLower.Principal
import Mathlib.Tactic.FinCases

/-!
# Solutions to Dependency Problems and Combinatorial Width Bounds

Formalization of Section 6 of Gershom Bazerman and Raymond Puzio, *The Topological and Logical
Structure of Concurrency and Dependency via Distributive Lattices* (`arXiv:2004.05688v1`),
verified under standard Lean axioms.

## Main declarations

- `DependencyProblem`, `eventSetOfBL`, `completeEventSetOfBL`, `IsBLSolution`, `IsRDPSolution`,
  `isRDPSolution_completeEventSetOfBL`, `isBLSolution_posetSupIrredEmbed`,
  `top_mem_formula_iff_nonempty`: dependency problems over a `DSC` with a monotone real-valued
  cost function, state-level solutions in the Bruns–Lakser completion, reachable event-set
  solutions in `rdp D`, and their equivalence (Definition 6.1).
- `isAntichain_minimalSatisfiers`, `card_minimalSatisfiers_le_antichainWidth`,
  `exists_minimal_blSolution`, `minimalRDPSatisfiers`, `isAntichain_minimalRDPSatisfiers`,
  `exists_minimal_rdpSolution`, `exists_isMaxAntichain_minimalSatisfiers`,
  `exists_comparable_of_isMaxAntichain`: minimal-antichain sufficiency for solving dependency
  problems and maximal-antichain (cut) comparability properties (Section 6, lines 534–535).
- `antichainLowerSetEquivFreeDistrib`, `antichainDualOrderIsoFreeDistrib`,
  `antichainComplOrderIsoFreeDistrib`, `antichainPosetSupIrredEquivUBL`,
  `antichainPosetSupIrredOrderIsoUBL`: canonical bijections and order isomorphisms between
  antichains in `LowerSet P` and the free bounded distributive lattice `UpperSet (LowerSet P)`,
  specialized to join-irreducible elements (Lemma 6.1, lines 536–543).
- `chainPoly`, `coeff_prod_chainPoly_eq_card_rankLayer`, `antichainWidth_chainProd_eq_coeff`,
  `coeff_prod_chainPoly_le_middle`, `coeff_prod_chainPoly_floor_eq_ceil`, `stanleyMiddleCoeff`,
  `antichainWidth_fin_pi_eq_stanleyMiddleCoeff`, `stanleyMiddleCoeff_one_left`,
  `stanleyMiddleCoeff_one_left_ceil`, `antichainWidth_finset_eq_choose`,
  `antichainWidth_finset_fin_eq_choose`: Stanley's Width Lemma for finite products of chains,
  the uniform middle-coefficient corollary, and Sperner's theorem (Lemma 6.2, lines 547–556).
- `antichainWidth_sum_fin_three_three`, `posetDepth_sum_fin_three_three`,
  `lowerSetSumFinOrderIso`, `antichainWidth_lowerSet_sum_fin_three_three`,
  `not_paper_width_bound_sum_fin_three_three`: counterexample on the canonical disjoint sum
  `Fin 3 ⊕ Fin 3` of two 3-element chains showing that the product formula printed in Theorem 6.3
  evaluates to at most `3` while `Order.antichainWidth (LowerSet (Fin 3 ⊕ Fin 3)) = 4`.
- `antichainWidth_lowerSet_le_stanleyMiddleCoeff`,
  `antichainWidth_lowerSet_sum_fin_eq_bound`,
  `antichainWidth_lowerSet_of_discrete`, `antichainWidth_lowerSet_of_linearOrder`: sharp
  Dilworth–Stanley upper bound `Order.antichainWidth (LowerSet P) ≤
  stanleyMiddleCoeff (Order.posetDepth P) (Order.antichainWidth P)` for every finite poset `P`,
  tightness on `Fin 3 ⊕ Fin 3`, and specializations to discrete posets (Sperner's theorem) and
  finite linear orders (Theorem 6.3 repaired, lines 559–569).

## Source correspondence

- `topo-logic-draft.tex`: Section 6 (lines 525–570),
  Definition 6.1 (lines 528–535), Lemma 6.1 (lines 536–543), Sperner and linear-order width
  extremes (line 547), Lemma 6.2 / Stanley's Width Lemma and uniform corollary (lines 551–556),
  Theorem 6.3 and discrete specialization (lines 559–569).

## Formalization Notes

1. In Section 6, line 555 of `arXiv:2004.05688v1`, `\Mf(a, b)` is defined as the central
   (maximal) coefficient of `(1 + x + x^2 + ... + x^a)^b`, followed by the parenthetical remark
   *"When `a` is 2, this is the central binomial coefficient, as appearing in Sperner's Theorem"*
   and *"Given a product of `x` chains all of size `y`, then the width is `\Mf(x, y)`"*. In the
   polynomial `(1 + x + ... + x^a)^b`, a chain of size `h` contributes degree `a = h - 1` (so
   Sperner's `(1 + x)^b` corresponds to `a = 1`, i.e. chain size `h = 2`), and the argument order
   `(a, b)` takes chain-degree `a` first and chain-count `b` second (`stanleyMiddleCoeff a b`
   gives the width of `Fin b → Fin (a + 1)`).
2. In Theorem 6.3 (lines 559–565) of `arXiv:2004.05688v1`, the inequality
   `\Wf(\Oc(P)) ≤ \Mf(2, \Wf(P)) * \Mf(\Hf(P), \ceil{\Wf(P)/2})` does not hold as printed. On
   `P = Fin 3 ⊕ Fin 3` (the disjoint sum of two 3-element chains), `\Wf(P) = 2` and `\Hf(P) = 3`
   (`2` edges), so `\ceil{\Wf(P)/2} = 1`. Because `\Mf(H, 1) = 1` for every `H : ℕ`, the printed
   right-hand side evaluates to `3 * 1 = 3` under `(1 + x + x^2)^2` and `2 * 1 = 2` under
   `(1 + x)^2`, regardless of whether `\Hf(P)` counts vertices or edges, whereas
   `\Oc(P) ≃o Fin 4 × Fin 4` has antichain width `4`
   (`not_paper_width_bound_sum_fin_three_three`). Partitioning `P` into `\Wf(P)` chains of size at
   most `\Hf(P)` by Dilworth's theorem embeds `\Oc(P)` into the product of `\Wf(P)` chains each of
   `\Hf(P) + 1` downsets, yielding the sharp bound
   `\Wf(\Oc(P)) ≤ stanleyMiddleCoeff (\Hf(P)) (\Wf(P))`
   (`antichainWidth_lowerSet_le_stanleyMiddleCoeff`), which equals `4` on `Fin 3 ⊕ Fin 3` and
   specializes directly to Sperner's central binomial bound on discrete posets.
-/

public section

namespace Papers.arxiv_2004_05688

open scoped Finset
open DAIdeal

/-! ### Scoped Finiteness Instances on `LowerSet` -/

/-- Scoped finiteness instance on `LowerSet α` for any finite type `α`. -/
scoped instance instFiniteLowerSet {α : Type*} [LE α] [Finite α] : Finite (LowerSet α) :=
  Finite.of_injective (fun I : LowerSet α ↦ (I : Set α)) SetLike.coe_injective

/-- Scoped `Fintype` instance on `LowerSet α` for any finite type `α`. -/
noncomputable scoped instance instFintypeLowerSet {α : Type*} [LE α] [Finite α] :
    Fintype (LowerSet α) :=
  Fintype.ofFinite (LowerSet α)

/-! ### 1. Dependency Problems and Minimal-Antichain Sufficiency (Definition 6.1) -/

section DependencyProblem

/-- A dependency problem over a dependency structure with choice `D` consists of a specification
formula in the compound free distributive lattice over the join-irreducibles of `rdp D` together
with a monotone real-valued objective function on finite event sets. -/
structure DependencyProblem {E : Type*} [Finite E] (D : DSC E) where
  /-- Specification formula in `UpperSet (LowerSet {p : rdp D // PosetSupIrred p})`. -/
  formula : UpperSet (LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p})
  /-- Objective cost assigned to each finite event set. -/
  cost : Finset E → ℝ
  /-- Monotonicity of the objective function with respect to subset inclusion. -/
  cost_mono : Monotone cost

/-- The underlying finite set of events associated to a state `I` in the Bruns–Lakser completion
`LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}`, given by the union of the
carriers of all join-irreducible complete event sets belonging to `I`. -/
noncomputable def eventSetOfBL {E : Type*} [Finite E] [DecidableEq E] {D : DSC E}
    (I : LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}) : Finset E :=
  (I : Set {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}).toFinite.toFinset.sup
    fun j ↦ j.1.carrier

lemma eventSetOfBL_def {E : Type*} [Finite E] [DecidableEq E] {D : DSC E}
    (I : LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}) :
    eventSetOfBL I =
      (I : Set {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}).toFinite.toFinset.sup
        fun j ↦ j.1.carrier := by
  rfl

private lemma mem_finset_sup_iff {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {f : ι → Finset α} {x : α} :
    x ∈ s.sup f ↔ ∃ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih => simp [ih]

@[simp, grind =]
lemma mem_eventSetOfBL_iff {E : Type*} [Finite E] [DecidableEq E] {D : DSC E}
    {I : LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}} {e : E} :
    e ∈ eventSetOfBL I ↔
      ∃ j : {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}, j ∈ I ∧ e ∈ j.1.carrier := by
  rw [eventSetOfBL_def, mem_finset_sup_iff]
  simp only [Set.Finite.mem_toFinset, SetLike.mem_coe]

/-- The underlying event set `eventSetOfBL I` of any state `I` in the Bruns–Lakser completion is a
complete event set of `D`. -/
theorem isCompleteEventSet_eventSetOfBL {E : Type*} [Finite E] [DecidableEq E] {D : DSC E}
    (I : LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}) :
    IsCompleteEventSet D.toPreDSC (eventSetOfBL I) := by
  rw [eventSetOfBL_def]
  exact isCompleteEventSet_sup_finset _ _ fun j _ ↦ j.1.isComplete

/-- Bundled reachable complete event set associated to a Bruns–Lakser state `I`. -/
noncomputable def completeEventSetOfBL {E : Type*} [Finite E] [DecidableEq E] {D : DSC E}
    (I : LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}) :
    CompleteEventSet D.toPreDSC :=
  ⟨eventSetOfBL I, isCompleteEventSet_eventSetOfBL I⟩

lemma completeEventSetOfBL_def {E : Type*} [Finite E] [DecidableEq E] {D : DSC E}
    (I : LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}) :
    completeEventSetOfBL I = ⟨eventSetOfBL I, isCompleteEventSet_eventSetOfBL I⟩ := by
  rfl

@[simp, grind =]
lemma completeEventSetOfBL_carrier {E : Type*} [Finite E] [DecidableEq E] {D : DSC E}
    (I : LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}) :
    (completeEventSetOfBL I).carrier = eventSetOfBL I := by
  rfl

/-- `eventSetOfBL` is monotone with respect to inclusion of downsets. -/
theorem eventSetOfBL_mono {E : Type*} [Finite E] [DecidableEq E] {D : DSC E} :
    Monotone (eventSetOfBL (D := D)) := by
  intro I J hIJ e he
  obtain ⟨j, hjI, hej⟩ := mem_eventSetOfBL_iff.mp he
  exact mem_eventSetOfBL_iff.mpr ⟨j, hIJ hjI, hej⟩

/-- Every Bruns–Lakser state `I` lies below the canonical image of `completeEventSetOfBL I`. -/
theorem le_posetSupIrredEmbed_completeEventSetOfBL {E : Type*} [Finite E] [DecidableEq E]
    {D : DSC E} (I : LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}) :
    I ≤ posetSupIrredEmbed (CompleteEventSet D.toPreDSC) (completeEventSetOfBL I) := by
  intro j hjI
  rw [SetLike.mem_coe, mem_posetSupIrredEmbed_iff, completeEventSet_le_iff,
    completeEventSetOfBL_carrier]
  intro e he
  exact mem_eventSetOfBL_iff.mpr ⟨j, hjI, he⟩

/-- `eventSetOfBL` retracts `posetSupIrredEmbed` onto the underlying event set of any reachable
complete event set `X`. -/
@[simp]
theorem eventSetOfBL_posetSupIrredEmbed {E : Type*} [Finite E] [DecidableEq E] {D : DSC E}
    (X : CompleteEventSet D.toPreDSC) :
    eventSetOfBL (posetSupIrredEmbed (CompleteEventSet D.toPreDSC) X) = X.carrier := by
  refine Finset.Subset.antisymm ?_ ?_
  · intro e he
    obtain ⟨j, hjX, hej⟩ := mem_eventSetOfBL_iff.mp he
    exact (mem_posetSupIrredEmbed_iff.mp hjX) hej
  · have hle : X ≤ completeEventSetOfBL (posetSupIrredEmbed (CompleteEventSet D.toPreDSC) X) := by
      refine le_iff_forall_posetSupIrred.mpr fun j hj hjX ↦ ?_
      rw [completeEventSet_le_iff, completeEventSetOfBL_carrier]
      intro e he
      exact mem_eventSetOfBL_iff.mpr ⟨⟨j, hj⟩, mem_posetSupIrredEmbed_iff.mpr hjX, he⟩
    exact hle

/-- `completeEventSetOfBL` is a left inverse to `posetSupIrredEmbed` on `CompleteEventSet`. -/
@[simp]
theorem completeEventSetOfBL_posetSupIrredEmbed {E : Type*} [Finite E] [DecidableEq E] {D : DSC E}
    (X : CompleteEventSet D.toPreDSC) :
    completeEventSetOfBL (posetSupIrredEmbed (CompleteEventSet D.toPreDSC) X) = X :=
  CompleteEventSet.ext (by rw [completeEventSetOfBL_carrier, eventSetOfBL_posetSupIrredEmbed])

/-- A state `I` in the Bruns–Lakser completion is an optimal solution to `prob` if `I` satisfies
`prob.formula` and minimizes `prob.cost (eventSetOfBL ·)` over all satisfying states. -/
def IsBLSolution {E : Type*} [Finite E] [DecidableEq E] {D : DSC E}
    (prob : DependencyProblem D)
    (I : LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}) : Prop :=
  I ∈ prob.formula ∧ ∀ J ∈ prob.formula, prob.cost (eventSetOfBL I) ≤ prob.cost (eventSetOfBL J)

lemma isBLSolution_def {E : Type*} [Finite E] [DecidableEq E] {D : DSC E}
    (prob : DependencyProblem D)
    (I : LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}) :
    IsBLSolution prob I =
      (I ∈ prob.formula ∧
        ∀ J ∈ prob.formula, prob.cost (eventSetOfBL I) ≤ prob.cost (eventSetOfBL J)) := by
  rfl

@[simp, grind =]
lemma isBLSolution_iff {E : Type*} [Finite E] [DecidableEq E] {D : DSC E}
    {prob : DependencyProblem D}
    {I : LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}} :
    IsBLSolution prob I ↔
      I ∈ prob.formula ∧
        ∀ J ∈ prob.formula, prob.cost (eventSetOfBL I) ≤ prob.cost (eventSetOfBL J) := by
  rfl

/-- A reachable complete event set `X` is an optimal solution to `prob` if its image in the
Bruns–Lakser completion satisfies `prob.formula` and minimizes `prob.cost X.carrier` over all
satisfying reachable complete event sets. -/
def IsRDPSolution {E : Type*} [Finite E] {D : DSC E}
    (prob : DependencyProblem D) (X : CompleteEventSet D.toPreDSC) : Prop :=
  posetSupIrredEmbed (CompleteEventSet D.toPreDSC) X ∈ prob.formula ∧
    ∀ Y : CompleteEventSet D.toPreDSC,
      posetSupIrredEmbed (CompleteEventSet D.toPreDSC) Y ∈ prob.formula →
        prob.cost X.carrier ≤ prob.cost Y.carrier

lemma isRDPSolution_def {E : Type*} [Finite E] {D : DSC E}
    (prob : DependencyProblem D) (X : CompleteEventSet D.toPreDSC) :
    IsRDPSolution prob X =
      (posetSupIrredEmbed (CompleteEventSet D.toPreDSC) X ∈ prob.formula ∧
        ∀ Y : CompleteEventSet D.toPreDSC,
          posetSupIrredEmbed (CompleteEventSet D.toPreDSC) Y ∈ prob.formula →
            prob.cost X.carrier ≤ prob.cost Y.carrier) := by
  rfl

@[simp, grind =]
lemma isRDPSolution_iff {E : Type*} [Finite E] {D : DSC E}
    {prob : DependencyProblem D} {X : CompleteEventSet D.toPreDSC} :
    IsRDPSolution prob X ↔
      posetSupIrredEmbed (CompleteEventSet D.toPreDSC) X ∈ prob.formula ∧
        ∀ Y : CompleteEventSet D.toPreDSC,
          posetSupIrredEmbed (CompleteEventSet D.toPreDSC) Y ∈ prob.formula →
            prob.cost X.carrier ≤ prob.cost Y.carrier := by
  rfl

/-- Pushing a Bruns–Lakser solution `I` forward via `completeEventSetOfBL` produces a reachable
event-set solution of identical cost. -/
theorem isRDPSolution_completeEventSetOfBL {E : Type*} [Finite E] [DecidableEq E] {D : DSC E}
    {prob : DependencyProblem D}
    {I : LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}}
    (hI : IsBLSolution prob I) :
    IsRDPSolution prob (completeEventSetOfBL I) := by
  rw [isBLSolution_iff] at hI
  rw [isRDPSolution_iff]
  refine ⟨prob.formula.upper (le_posetSupIrredEmbed_completeEventSetOfBL I) hI.1, fun Y hY ↦ ?_⟩
  rw [completeEventSetOfBL_carrier, ← eventSetOfBL_posetSupIrredEmbed Y]
  exact hI.2 _ hY

/-- Embedding a reachable event-set solution `X` via `posetSupIrredEmbed` produces a Bruns–Lakser
solution of identical cost. -/
theorem isBLSolution_posetSupIrredEmbed {E : Type*} [Finite E] [DecidableEq E] {D : DSC E}
    {prob : DependencyProblem D} {X : CompleteEventSet D.toPreDSC}
    (hX : IsRDPSolution prob X) :
    IsBLSolution prob (posetSupIrredEmbed (CompleteEventSet D.toPreDSC) X) := by
  rw [isRDPSolution_iff] at hX
  rw [isBLSolution_iff]
  refine ⟨hX.1, fun J hJ ↦ ?_⟩
  rw [eventSetOfBL_posetSupIrredEmbed]
  have hJ' : posetSupIrredEmbed (CompleteEventSet D.toPreDSC) (completeEventSetOfBL J) ∈
      prob.formula :=
    prob.formula.upper (le_posetSupIrredEmbed_completeEventSetOfBL J) hJ
  simpa only [completeEventSetOfBL_carrier] using hX.2 (completeEventSetOfBL J) hJ'

/-- Because formulas in `UpperSet` are upward-closed (negation-free), the top element `⊤` of the
Bruns–Lakser lattice satisfies `prob.formula` if and only if `prob.formula` is satisfiable
(nonempty, i.e. distinct from `false = ∅`). -/
theorem top_mem_formula_iff_nonempty {E : Type*} [Finite E] {D : DSC E}
    (prob : DependencyProblem D) :
    (⊤ : LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}) ∈ prob.formula ↔
      (prob.formula :
        Set (LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p})).Nonempty :=
  ⟨fun h ↦ ⟨⊤, h⟩, fun ⟨_, hI⟩ ↦ prob.formula.upper le_top hI⟩

/-- The minimal states satisfying `prob.formula` form an antichain whose upper closure equals
`prob.formula`. -/
theorem isAntichain_minimalSatisfiers {E : Type*} [Finite E] {D : DSC E}
    (prob : DependencyProblem D) :
    IsAntichain (· ≤ ·)
        (UpperSet.minimalAntichain prob.formula :
          Set (LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p})) ∧
      upperClosure (UpperSet.minimalAntichain prob.formula :
        Set (LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p})) = prob.formula :=
  ⟨(UpperSet.minimalAntichain prob.formula).isAntichain,
    UpperSet.upperClosure_minimalAntichain prob.formula⟩

/-- The number of minimal Bruns–Lakser states satisfying `prob.formula` is bounded above by the
antichain width of `LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}`. -/
theorem card_minimalSatisfiers_le_antichainWidth {E : Type*} [Finite E] {D : DSC E}
    (prob : DependencyProblem D) :
    (UpperSet.minimalAntichain prob.formula :
        Set (LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p})).toFinite.toFinset.card
      ≤ Order.antichainWidth (LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}) := by
  let A : Finset (LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}) :=
    (UpperSet.minimalAntichain prob.formula :
      Set (LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p})).toFinite.toFinset
  have hA : IsAntichain (· ≤ ·)
      (A : Set (LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p})) := by
    rw [Set.Finite.coe_toFinset]
    exact (UpperSet.minimalAntichain prob.formula).isAntichain
  exact Order.card_le_antichainWidth (A := A) hA

/-- Whenever `prob.formula` is satisfiable, an optimal Bruns–Lakser solution exists within the
minimal-satisfier antichain `UpperSet.minimalAntichain prob.formula`. -/
theorem exists_minimal_blSolution {E : Type*} [Finite E] [DecidableEq E] {D : DSC E}
    (prob : DependencyProblem D)
    (hsat : (prob.formula :
      Set (LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p})).Nonempty) :
    ∃ I ∈ UpperSet.minimalAntichain prob.formula, IsBLSolution prob I := by
  classical
  let Aset : Set (LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}) :=
    (UpperSet.minimalAntichain prob.formula : Set _)
  obtain ⟨J₀, hJ₀⟩ := hsat
  have hJ₀' : J₀ ∈ upperClosure Aset := by
    change J₀ ∈ (upperClosure Aset : Set _)
    rwa [UpperSet.upperClosure_minimalAntichain]
  obtain ⟨M₀, hM₀, _⟩ := mem_upperClosure.mp hJ₀'
  let S := Aset.toFinite.toFinset
  have hS_ne : S.Nonempty := ⟨M₀, (Set.Finite.mem_toFinset _).mpr hM₀⟩
  obtain ⟨I, hIS, hImin⟩ :=
    Finset.exists_min_image S (fun K ↦ prob.cost (eventSetOfBL K)) hS_ne
  have hI_antichain : I ∈ UpperSet.minimalAntichain prob.formula :=
    (Set.Finite.mem_toFinset _).mp hIS
  refine ⟨I, hI_antichain, isBLSolution_iff.mpr
    ⟨(UpperSet.mem_minimalAntichain_iff.mp hI_antichain).prop, fun J hJ ↦ ?_⟩⟩
  have hJ_uc : J ∈ upperClosure Aset := by
    change J ∈ (upperClosure Aset : Set _)
    rwa [UpperSet.upperClosure_minimalAntichain]
  obtain ⟨K, hK, hKJ⟩ := mem_upperClosure.mp hJ_uc
  have hIK : prob.cost (eventSetOfBL I) ≤ prob.cost (eventSetOfBL K) :=
    hImin K ((Set.Finite.mem_toFinset _).mpr hK)
  exact hIK.trans (prob.cost_mono (eventSetOfBL_mono hKJ))

/-- The set of minimal reachable complete event sets satisfying `prob.formula`. -/
def minimalRDPSatisfiers {E : Type*} [Finite E] {D : DSC E}
    (prob : DependencyProblem D) : Set (CompleteEventSet D.toPreDSC) :=
  {X | Minimal (fun Y ↦ posetSupIrredEmbed (CompleteEventSet D.toPreDSC) Y ∈ prob.formula) X}

lemma minimalRDPSatisfiers_def {E : Type*} [Finite E] {D : DSC E}
    (prob : DependencyProblem D) :
    minimalRDPSatisfiers prob =
      {X | Minimal (fun Y ↦ posetSupIrredEmbed (CompleteEventSet D.toPreDSC) Y ∈ prob.formula) X} :=
  by rfl

@[simp, grind =]
lemma mem_minimalRDPSatisfiers_iff {E : Type*} [Finite E] {D : DSC E}
    {prob : DependencyProblem D} {X : CompleteEventSet D.toPreDSC} :
    X ∈ minimalRDPSatisfiers prob ↔
      Minimal (fun Y ↦ posetSupIrredEmbed (CompleteEventSet D.toPreDSC) Y ∈ prob.formula) X := by
  rfl

/-- The minimal reachable complete event sets satisfying `prob.formula` form an antichain. -/
theorem isAntichain_minimalRDPSatisfiers {E : Type*} [Finite E] {D : DSC E}
    (prob : DependencyProblem D) :
    IsAntichain (· ≤ ·) (minimalRDPSatisfiers prob) := fun _ hx _ hy hne hle ↦
  hne (le_antisymm hle
    ((mem_minimalRDPSatisfiers_iff.mp hy).le_of_le (mem_minimalRDPSatisfiers_iff.mp hx).prop hle))

/-- Whenever `prob.formula` is satisfiable, an optimal reachable event-set solution exists among
`minimalRDPSatisfiers prob`. -/
theorem exists_minimal_rdpSolution {E : Type*} [Finite E] {D : DSC E}
    (prob : DependencyProblem D)
    (hsat : (prob.formula :
      Set (LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p})).Nonempty) :
    ∃ X ∈ minimalRDPSatisfiers prob, IsRDPSolution prob X := by
  classical
  obtain ⟨I₀, hI₀⟩ := hsat
  have hX₀ : posetSupIrredEmbed (CompleteEventSet D.toPreDSC) (completeEventSetOfBL I₀) ∈
      prob.formula :=
    prob.formula.upper (le_posetSupIrredEmbed_completeEventSetOfBL I₀) hI₀
  obtain ⟨M₀, _, hM₀⟩ := exists_minimal_le_of_wellFoundedLT
    (fun Y : CompleteEventSet D.toPreDSC ↦
      posetSupIrredEmbed (CompleteEventSet D.toPreDSC) Y ∈ prob.formula)
    (completeEventSetOfBL I₀) hX₀
  let S := (minimalRDPSatisfiers prob).toFinite.toFinset
  have hS_ne : S.Nonempty := ⟨M₀, (Set.Finite.mem_toFinset _).mpr
    (mem_minimalRDPSatisfiers_iff.mpr hM₀)⟩
  obtain ⟨X, hXS, hXmin⟩ :=
    Finset.exists_min_image S (fun Y : CompleteEventSet D.toPreDSC ↦ prob.cost Y.carrier) hS_ne
  have hX_min : X ∈ minimalRDPSatisfiers prob := (Set.Finite.mem_toFinset _).mp hXS
  refine ⟨X, hX_min, isRDPSolution_iff.mpr
    ⟨(mem_minimalRDPSatisfiers_iff.mp hX_min).prop, fun Y hY ↦ ?_⟩⟩
  obtain ⟨Z, hZY, hZ_min⟩ := exists_minimal_le_of_wellFoundedLT
    (fun W : CompleteEventSet D.toPreDSC ↦
      posetSupIrredEmbed (CompleteEventSet D.toPreDSC) W ∈ prob.formula) Y hY
  have hXZ : prob.cost X.carrier ≤ prob.cost Z.carrier :=
    hXmin Z ((Set.Finite.mem_toFinset _).mpr (mem_minimalRDPSatisfiers_iff.mpr hZ_min))
  exact hXZ.trans (prob.cost_mono hZY)

/-- Every minimal-satisfier antichain `UpperSet.minimalAntichain prob.formula` extends to a
maximal antichain (cut) in `LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}`. -/
theorem exists_isMaxAntichain_minimalSatisfiers {E : Type*} [Finite E] {D : DSC E}
    (prob : DependencyProblem D) :
    ∃ C : Set (LowerSet {p : CompleteEventSet D.toPreDSC // PosetSupIrred p}),
      (UpperSet.minimalAntichain prob.formula : Set _) ⊆ C ∧ IsMaxAntichain (· ≤ ·) C :=
  (UpperSet.minimalAntichain prob.formula).isAntichain.exists_subset_isMaxAntichain

/-- Every element of a partial order is comparable with at least one element of any maximal
antichain (cut). -/
theorem exists_comparable_of_isMaxAntichain {α : Type*} [PartialOrder α] {C : Set α}
    (hC : IsMaxAntichain (· ≤ ·) C) (x : α) :
    ∃ c ∈ C, c ≤ x ∨ x ≤ c := by
  have huniv : x ∈ (upperClosure C : Set α) ∪ (lowerClosure C : Set α) := by
    rw [hC.upperClosure_union_and_inter.1]
    exact Set.mem_univ x
  rcases huniv with hx_up | hx_lo
  · obtain ⟨c, hcC, hcx⟩ := mem_upperClosure.mp hx_up
    exact ⟨c, hcC, Or.inl hcx⟩
  · obtain ⟨c, hcC, hxc⟩ := mem_lowerClosure.mp hx_lo
    exact ⟨c, hcC, Or.inr hxc⟩

/-- Non-vacuity witness on `s7DSC`: a non-trivial satisfiable dependency problem with cardinality
cost admits minimal optimal solutions in both `BL(S₇)` and `rdp(S₇)`. -/
theorem exists_nontrivial_solution_s7DSC :
    ∃ prob : DependencyProblem s7DSC,
      (⊥ : LowerSet {p : CompleteEventSet s7DSC.toPreDSC // PosetSupIrred p}) ∉ prob.formula ∧
      (∃ I ∈ UpperSet.minimalAntichain prob.formula, IsBLSolution prob I) ∧
      (∃ X ∈ minimalRDPSatisfiers prob, IsRDPSolution prob X) := by
  let φ : UpperSet (LowerSet {p : CompleteEventSet s7DSC.toPreDSC // PosetSupIrred p}) :=
    UpperSet.Ici ⊤
  let prob : DependencyProblem s7DSC :=
    { formula := φ
      cost := fun S ↦ (S.card : ℝ)
      cost_mono := fun _ _ h ↦ Nat.cast_le.mpr (Finset.card_le_card h) }
  have hsat :
      (prob.formula :
        Set (LowerSet {p : CompleteEventSet s7DSC.toPreDSC // PosetSupIrred p})).Nonempty :=
    ⟨⊤, UpperSet.mem_Ici_iff.mpr le_rfl⟩
  have hbot_ne_top :
      (⊥ : LowerSet {p : CompleteEventSet s7DSC.toPreDSC // PosetSupIrred p}) ≠ ⊤ := by
    have hb_comp : IsCompleteEventSet s7DSC.toPreDSC {.b} := by decide
    let Xb : CompleteEventSet s7DSC.toPreDSC := ⟨{.b}, hb_comp⟩
    have hb_irred : PosetSupIrred Xb := by
      rw [posetSupIrred_iff]
      intro hlub
      have hsub : {Y : CompleteEventSet s7DSC.toPreDSC | Y < Xb} ⊆ {⊥} := by
        intro Y hY
        have hsub' : Y.carrier ⊂ ({S7Event.b} : Finset S7Event) := hY
        have hempty : Y.carrier = ∅ :=
          Finset.subset_singleton_iff.mp hsub'.1 |>.resolve_right fun h ↦ hsub'.ne (by rw [h])
        exact CompleteEventSet.ext hempty
      have hle : Xb ≤ ⊥ := hlub.2 fun Y hY ↦ le_of_eq (hsub hY)
      have hmem : S7Event.b ∈ (⊥ : CompleteEventSet s7DSC.toPreDSC).carrier :=
        hle (Finset.mem_singleton_self _)
      simp at hmem
    intro heq
    have hmem : (⟨Xb, hb_irred⟩ : {p : CompleteEventSet s7DSC.toPreDSC // PosetSupIrred p}) ∈
        (⊥ : LowerSet _) := by
      rw [heq]; trivial
    exact LowerSet.notMem_bot hmem
  refine ⟨prob, ?_, exists_minimal_blSolution prob hsat, exists_minimal_rdpSolution prob hsat⟩
  intro hbot
  exact hbot_ne_top (le_antisymm bot_le (UpperSet.mem_Ici_iff.mp hbot))

end DependencyProblem

/-! ### 2. Antichains in Downsets vs. Free Distributive Lattice (Lemma 6.1) -/

section AntichainFreeDistrib

/-- Canonical bijection between antichains in the downset lattice `LowerSet P` of a finite poset
`P` and elements of the free bounded distributive lattice `UpperSet (LowerSet P)`, sending each
antichain to its upper closure and each upper set to its minimal antichain. -/
def antichainLowerSetEquivFreeDistrib (P : Type*) [PartialOrder P] [Finite P] :
    Order.Antichain (LowerSet P) ≃ UpperSet (LowerSet P) :=
  (UpperSet.minimalAntichainEquiv (α := LowerSet P)).symm

lemma antichainLowerSetEquivFreeDistrib_def (P : Type*) [PartialOrder P] [Finite P] :
    antichainLowerSetEquivFreeDistrib P =
      (UpperSet.minimalAntichainEquiv (α := LowerSet P)).symm := by
  rfl

@[simp, grind =]
lemma antichainLowerSetEquivFreeDistrib_apply {P : Type*} [PartialOrder P] [Finite P]
    (A : Order.Antichain (LowerSet P)) :
    antichainLowerSetEquivFreeDistrib P A = upperClosure (A : Set (LowerSet P)) := by
  rfl

@[simp, grind =]
lemma antichainLowerSetEquivFreeDistrib_symm_apply {P : Type*} [PartialOrder P] [Finite P]
    (U : UpperSet (LowerSet P)) :
    (antichainLowerSetEquivFreeDistrib P).symm U = U.minimalAntichain := by
  rfl

/-- Order isomorphism between dual-ordered antichains `(Order.Antichain (LowerSet P)ᵒᵈ)ᵒᵈ` and
the free bounded distributive lattice `UpperSet (LowerSet P)` via upper closure. -/
def antichainDualOrderIsoFreeDistrib (P : Type*) [PartialOrder P] [Finite P] :
    (Order.Antichain (LowerSet P)ᵒᵈ)ᵒᵈ ≃o UpperSet (LowerSet P) :=
  Order.Antichain.dualUpperClosureOrderIso (α := LowerSet P)

lemma antichainDualOrderIsoFreeDistrib_def (P : Type*) [PartialOrder P] [Finite P] :
    antichainDualOrderIsoFreeDistrib P =
      Order.Antichain.dualUpperClosureOrderIso (α := LowerSet P) := by
  rfl

@[simp, grind =]
lemma antichainDualOrderIsoFreeDistrib_apply {P : Type*} [PartialOrder P] [Finite P]
    (A : (Order.Antichain (LowerSet P)ᵒᵈ)ᵒᵈ) :
    antichainDualOrderIsoFreeDistrib P A =
      upperClosure (Order.Antichain.dual.symm (OrderDual.ofDual A) : Set (LowerSet P)) := by
  rfl

@[simp, grind =]
lemma antichainDualOrderIsoFreeDistrib_symm_apply {P : Type*} [PartialOrder P] [Finite P]
    (U : UpperSet (LowerSet P)) :
    (antichainDualOrderIsoFreeDistrib P).symm U =
      OrderDual.toDual (Order.Antichain.dual U.minimalAntichain) := by
  rfl

/-- Order isomorphism between `Order.Antichain (LowerSet P)` (under lower-closure containment) and
`UpperSet (LowerSet P)` via lower-closure complementation. -/
def antichainComplOrderIsoFreeDistrib (P : Type*) [PartialOrder P] [Finite P] :
    Order.Antichain (LowerSet P) ≃o UpperSet (LowerSet P) :=
  Order.Antichain.upperSetComplOrderIso (α := LowerSet P)

lemma antichainComplOrderIsoFreeDistrib_def (P : Type*) [PartialOrder P] [Finite P] :
    antichainComplOrderIsoFreeDistrib P =
      Order.Antichain.upperSetComplOrderIso (α := LowerSet P) := by
  rfl

@[simp, grind =]
lemma antichainComplOrderIsoFreeDistrib_apply {P : Type*} [PartialOrder P] [Finite P]
    (A : Order.Antichain (LowerSet P)) :
    antichainComplOrderIsoFreeDistrib P A = (lowerClosure (A : Set (LowerSet P))).compl := by
  rfl

@[simp, grind =]
lemma antichainComplOrderIsoFreeDistrib_symm_apply {P : Type*} [PartialOrder P] [Finite P]
    (U : UpperSet (LowerSet P)) :
    (antichainComplOrderIsoFreeDistrib P).symm U = U.compl.maximalAntichain := by
  rfl

/-- Specialization of the minimal-antichain bijection to the subposet of join-irreducible elements
`{p : P // PosetSupIrred p}`, identifying antichains in `BL(P)` with formulas in `UBL(P)`. -/
def antichainPosetSupIrredEquivUBL (P : Type*) [PartialOrder P] [Finite P] :
    Order.Antichain (LowerSet {p : P // PosetSupIrred p}) ≃
      UpperSet (LowerSet {p : P // PosetSupIrred p}) :=
  antichainLowerSetEquivFreeDistrib {p : P // PosetSupIrred p}

/-- Specialization of the lower-closure complementation order isomorphism to
`{p : P // PosetSupIrred p}`. -/
def antichainPosetSupIrredOrderIsoUBL (P : Type*) [PartialOrder P] [Finite P] :
    Order.Antichain (LowerSet {p : P // PosetSupIrred p}) ≃o
      UpperSet (LowerSet {p : P // PosetSupIrred p}) :=
  antichainComplOrderIsoFreeDistrib {p : P // PosetSupIrred p}

end AntichainFreeDistrib

/-! ### 3. Stanley's Width Lemma and Sperner's Theorem (Lemma 6.2) -/

section StanleyWidthLemma

/-- The formal polynomial `1 + X + X^2 + ... + X^{h - 1}` over `ℕ` encoding the ranks of an
`h`-element chain. -/
noncomputable def chainPoly (h : ℕ) : Polynomial ℕ :=
  ∑ i ∈ Finset.range h, Polynomial.X ^ i

lemma chainPoly_def (h : ℕ) :
    chainPoly h = ∑ i ∈ Finset.range h, Polynomial.X ^ i := by
  rfl

@[simp, grind =]
lemma coeff_chainPoly (h k : ℕ) :
    (chainPoly h).coeff k = if k < h then 1 else 0 := by
  rw [chainPoly_def, Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_X_pow]

@[simp]
lemma chainPoly_zero : chainPoly 0 = 0 := by
  simp [chainPoly_def]

@[simp]
lemma chainPoly_one : chainPoly 1 = 1 := by
  simp [chainPoly_def]

lemma chainPoly_two : chainPoly 2 = 1 + Polynomial.X := by
  rw [chainPoly_def, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]

/-- In a finite product of chains `(i : ι) → Fin (s i + 1)` of sizes `h_i = s i + 1`, the degree-`k`
coefficient of `∏ i, chainPoly (s i + 1)` equals the cardinality of the `k`-th coordinate-sum rank
layer `Order.rankLayer (Order.chainProdRank s) k`. -/
theorem coeff_prod_chainPoly_eq_card_rankLayer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℕ) (k : ℕ) :
    (∏ i : ι, chainPoly (s i + 1)).coeff k = #(Order.rankLayer (Order.chainProdRank s) k) := by
  have hpoly : ∏ i : ι, chainPoly (s i + 1) =
      ∑ x : (i : ι) → Fin (s i + 1),
        (Polynomial.X : Polynomial ℕ) ^ Order.chainProdRank s x := by
    have hstep : ∀ i : ι, chainPoly (s i + 1) =
        ∑ j : Fin (s i + 1), (Polynomial.X : Polynomial ℕ) ^ (j : ℕ) :=
      fun i ↦ (Fin.sum_univ_eq_sum_range (fun m ↦ (Polynomial.X : Polynomial ℕ) ^ m) (s i + 1)).symm
    simp_rw [hstep]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.prod_pow_eq_pow_sum, Order.chainProdRank_def]
  rw [hpoly, Polynomial.finsetSum_coeff, Order.rankLayer_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Polynomial.coeff_X_pow]
  by_cases hxk : Order.chainProdRank s x = k
  · simp [hxk]
  · have hkx : k ≠ Order.chainProdRank s x := Ne.symm hxk
    simp [hxk, hkx]

/-- **Stanley's Width Lemma**: the antichain width of a finite product of chains
`(i : ι) → Fin (s i + 1)` of sizes `s i + 1` equals the middle coefficient at degree
`(∑ i, s i) / 2` of `∏ i, chainPoly (s i + 1)`. -/
theorem antichainWidth_chainProd_eq_coeff {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → ℕ) :
    Order.antichainWidth ((i : ι) → Fin (s i + 1)) =
      (∏ i : ι, chainPoly (s i + 1)).coeff ((∑ i, s i) / 2) := by
  rw [coeff_prod_chainPoly_eq_card_rankLayer]
  refine le_antisymm ?_ ?_
  · rw [Order.antichainWidth_le_iff, Order.hasBoundedAntichainWidth_iff]
    intro A hA
    exact Order.card_antichain_le_chainProd s hA
  · exact Order.card_le_antichainWidth
      (Order.isAntichain_rankLayer (fun _ _ hxy ↦ Order.chainProdRank_strictMono s hxy) _)

/-- The middle coefficient at `(∑ i, s i) / 2` maximizes `(∏ i, chainPoly (s i + 1)).coeff k`
across all degrees `k : ℕ`. -/
theorem coeff_prod_chainPoly_le_middle {ι : Type*} [Fintype ι] (s : ι → ℕ) (k : ℕ) :
    (∏ i : ι, chainPoly (s i + 1)).coeff k ≤
      (∏ i : ι, chainPoly (s i + 1)).coeff ((∑ i, s i) / 2) := by
  classical
  rw [coeff_prod_chainPoly_eq_card_rankLayer, coeff_prod_chainPoly_eq_card_rankLayer]
  obtain ⟨𝒞, h𝒞⟩ := Order.exists_isSymmetricChainDecomp_chainProd s
  exact h𝒞.card_rankLayer_le_middle k

/-- Symmetry of the two central coefficients (floor and ceiling of `(∑ i, s i) / 2`) of
`∏ i, chainPoly (s i + 1)`. -/
theorem coeff_prod_chainPoly_floor_eq_ceil {ι : Type*} [Fintype ι] (s : ι → ℕ) :
    (∏ i : ι, chainPoly (s i + 1)).coeff (((∑ i, s i) + 1) / 2) =
      (∏ i : ι, chainPoly (s i + 1)).coeff ((∑ i, s i) / 2) := by
  classical
  rw [coeff_prod_chainPoly_eq_card_rankLayer, coeff_prod_chainPoly_eq_card_rankLayer]
  obtain ⟨𝒞, h𝒞⟩ := Order.exists_isSymmetricChainDecomp_chainProd s
  have hsymm := h𝒞.card_rankLayer_symm (k := (∑ i, s i) / 2) (Nat.div_le_self _ _)
  have hidx : ∑ i, s i - (∑ i, s i) / 2 = ((∑ i, s i) + 1) / 2 := by omega
  rw [hidx] at hsymm
  exact hsymm.symm

/-- The central (maximal) coefficient of `(1 + X + X^2 + ... + X^a)^b`, equal to the antichain
width of the product of `b` chains each of size `a + 1`. -/
noncomputable def stanleyMiddleCoeff (a b : ℕ) : ℕ :=
  (chainPoly (a + 1) ^ b).coeff ((a * b) / 2)

lemma stanleyMiddleCoeff_def (a b : ℕ) :
    stanleyMiddleCoeff a b = (chainPoly (a + 1) ^ b).coeff ((a * b) / 2) := by
  rfl

lemma stanleyMiddleCoeff_eq_sum_range (a b : ℕ) :
    stanleyMiddleCoeff a b =
      ((∑ i ∈ Finset.range (a + 1), (Polynomial.X : Polynomial ℕ) ^ i) ^ b).coeff ((a * b) / 2) :=
  by rfl

/-- `stanleyMiddleCoeff a b` is the maximal coefficient of `(1 + X + ... + X^a)^b` across all
degrees `k : ℕ`. -/
theorem coeff_chainPoly_pow_le_stanleyMiddleCoeff (a b k : ℕ) :
    (chainPoly (a + 1) ^ b).coeff k ≤ stanleyMiddleCoeff a b := by
  have h := coeff_prod_chainPoly_le_middle (fun _ : Fin b ↦ a) k
  simpa [stanleyMiddleCoeff_def, Nat.mul_comm] using h

/-- Floor and ceiling central indices yield the same value for `stanleyMiddleCoeff a b`. -/
theorem stanleyMiddleCoeff_eq_ceil (a b : ℕ) :
    (chainPoly (a + 1) ^ b).coeff ((a * b + 1) / 2) = stanleyMiddleCoeff a b := by
  have h := coeff_prod_chainPoly_floor_eq_ceil (fun _ : Fin b ↦ a)
  simpa [stanleyMiddleCoeff_def, Nat.mul_comm] using h

/-- The antichain width of `Fin b → Fin (a + 1)` (the product of `b` chains each of `a + 1`
elements) equals `stanleyMiddleCoeff a b`. -/
theorem antichainWidth_fin_pi_eq_stanleyMiddleCoeff (a b : ℕ) :
    Order.antichainWidth (Fin b → Fin (a + 1)) = stanleyMiddleCoeff a b := by
  rw [antichainWidth_chainProd_eq_coeff (fun _ : Fin b ↦ a)]
  simp [stanleyMiddleCoeff_def, Nat.mul_comm]

/-- At degree `0` (chains of size `1`), `stanleyMiddleCoeff 0 b = 1`. -/
@[simp]
theorem stanleyMiddleCoeff_zero_left (b : ℕ) : stanleyMiddleCoeff 0 b = 1 := by
  simp [stanleyMiddleCoeff_def]

/-- For a product of `0` chains, `stanleyMiddleCoeff a 0 = 1`. -/
@[simp]
theorem stanleyMiddleCoeff_zero_right (a : ℕ) : stanleyMiddleCoeff a 0 = 1 := by
  simp [stanleyMiddleCoeff_def]

/-- For a single chain (`b = 1`), `stanleyMiddleCoeff a 1 = 1` for every degree `a`. -/
@[simp]
theorem stanleyMiddleCoeff_one_right (a : ℕ) : stanleyMiddleCoeff a 1 = 1 := by
  rw [stanleyMiddleCoeff_def, pow_one, Nat.mul_one, coeff_chainPoly]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_of_le (Nat.div_le_self a 2)) h

/-- For `a = 1` (chains of size `2`, polynomial `(1 + X)^n`), `stanleyMiddleCoeff 1 n` equals
Sperner's central binomial coefficient `n.choose (n / 2)`. -/
theorem stanleyMiddleCoeff_one_left (n : ℕ) :
    stanleyMiddleCoeff 1 n = n.choose (n / 2) := by
  rw [stanleyMiddleCoeff_def, chainPoly_two, one_mul, Polynomial.coeff_one_add_X_pow]
  rfl

/-- Ceiling-index form `n.choose ((n + 1) / 2)` of `stanleyMiddleCoeff 1 n`. -/
theorem stanleyMiddleCoeff_one_left_ceil (n : ℕ) :
    stanleyMiddleCoeff 1 n = n.choose ((n + 1) / 2) := by
  rw [stanleyMiddleCoeff_one_left, ← Nat.choose_symm (Nat.div_le_self n 2)]
  congr 1
  omega

/-- Any order embedding between finite partial orders preserves antichains and therefore bounds
antichain width. -/
theorem antichainWidth_le_of_orderEmbedding {α β : Type*} [PartialOrder α] [PartialOrder β]
    [Fintype α] [Fintype β] (f : α ↪o β) :
    Order.antichainWidth α ≤ Order.antichainWidth β := by
  rw [Order.antichainWidth_le_iff, Order.hasBoundedAntichainWidth_iff]
  intro A hA
  have hmap : IsAntichain (· ≤ ·) ((A.map f.toEmbedding : Finset β) : Set β) := by
    rw [Finset.coe_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hle
    exact hA hx hy (fun hxy ↦ hne (congrArg f hxy)) (f.map_rel_iff.mp hle)
  simpa only [Finset.card_map] using Order.card_le_antichainWidth hmap

/-- `stanleyMiddleCoeff` is monotone in its first argument `a` (chain height). -/
theorem stanleyMiddleCoeff_mono_left {a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) (b : ℕ) :
    stanleyMiddleCoeff a₁ b ≤ stanleyMiddleCoeff a₂ b := by
  rw [← antichainWidth_fin_pi_eq_stanleyMiddleCoeff, ← antichainWidth_fin_pi_eq_stanleyMiddleCoeff]
  let emb : (Fin b → Fin (a₁ + 1)) ↪o (Fin b → Fin (a₂ + 1)) :=
    { toFun := fun f i ↦ Fin.castLE (Nat.add_le_add_right ha 1) (f i)
      inj' := fun f g h ↦ funext fun i ↦ Fin.ext (by
        have hi := congrFun h i
        simpa using congrArg Fin.val hi)
      map_rel_iff' := by
        intro f g
        exact ⟨fun h i ↦ Fin.le_def.mpr (Fin.le_def.mp (h i)),
          fun h i ↦ Fin.le_def.mpr (Fin.le_def.mp (h i))⟩ }
  exact antichainWidth_le_of_orderEmbedding emb

/-- `stanleyMiddleCoeff` is monotone in its second argument `b` (number of chains). -/
theorem stanleyMiddleCoeff_mono_right (a : ℕ) {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    stanleyMiddleCoeff a b₁ ≤ stanleyMiddleCoeff a b₂ := by
  rw [← antichainWidth_fin_pi_eq_stanleyMiddleCoeff, ← antichainWidth_fin_pi_eq_stanleyMiddleCoeff]
  let extFn (f : Fin b₁ → Fin (a + 1)) (j : Fin b₂) : Fin (a + 1) :=
    if hj : (j : ℕ) < b₁ then f ⟨j, hj⟩ else 0
  let emb : (Fin b₁ → Fin (a + 1)) ↪o (Fin b₂ → Fin (a + 1)) :=
    { toFun := extFn
      inj' := fun f g h ↦ funext fun ⟨i, hi⟩ ↦ by
        have hi' : extFn f ⟨i, lt_of_lt_of_le hi hb⟩ = extFn g ⟨i, lt_of_lt_of_le hi hb⟩ :=
          congrFun h ⟨i, lt_of_lt_of_le hi hb⟩
        simpa [extFn, hi] using hi'
      map_rel_iff' := by
        intro f g
        refine ⟨fun h ⟨i, hi⟩ ↦ ?_, fun h j ↦ ?_⟩
        · have hi' : extFn f ⟨i, lt_of_lt_of_le hi hb⟩ ≤ extFn g ⟨i, lt_of_lt_of_le hi hb⟩ :=
            h ⟨i, lt_of_lt_of_le hi hb⟩
          simpa [extFn, hi] using hi'
        · change extFn f j ≤ extFn g j
          simp only [extFn]
          split_ifs with hj
          · exact h ⟨j, hj⟩
          · exact le_rfl }
  exact antichainWidth_le_of_orderEmbedding emb

/-- Canonical order isomorphism between `Finset α` (ordered by inclusion) and `α → Fin 2`
(ordered coordinatewise). -/
def finsetOrderIsoPiFinTwo (α : Type*) [Fintype α] [DecidableEq α] :
    Finset α ≃o (α → Fin 2) where
  toFun S x := if x ∈ S then 1 else 0
  invFun f := Finset.univ.filter fun x ↦ f x = 1
  left_inv S := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  right_inv f := by
    funext x
    generalize hfx : f x = v
    fin_cases v <;> simp [hfx]
  map_rel_iff' {S T} := by
    refine ⟨fun h x hxS ↦ ?_, fun h x ↦ ?_⟩
    · have hx := h x
      by_cases hxT : x ∈ T
      · exact hxT
      · simp [hxS, hxT] at hx
    · by_cases hxS : x ∈ S
      · simp [hxS, h hxS]
      · simp [hxS]

/-- **Sperner's Theorem** via Stanley's Width Lemma: the antichain width of `Finset α` equals both
`(Fintype.card α).choose (Fintype.card α / 2)` and
`(Fintype.card α).choose ((Fintype.card α + 1) / 2)`. -/
theorem antichainWidth_finset_eq_choose (α : Type*) [Fintype α] :
    Order.antichainWidth (Finset α) = (Fintype.card α).choose (Fintype.card α / 2) ∧
      Order.antichainWidth (Finset α) = (Fintype.card α).choose ((Fintype.card α + 1) / 2) := by
  classical
  let eFin : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let isoPi : (α → Fin 2) ≃o (Fin (Fintype.card α) → Fin 2) :=
    { toFun := fun g i ↦ g (eFin.symm i)
      invFun := fun h x ↦ h (eFin x)
      left_inv := fun g ↦ funext fun x ↦ congrArg g (eFin.symm_apply_apply x)
      right_inv := fun h ↦ funext fun i ↦ congrArg h (eFin.apply_symm_apply i)
      map_rel_iff' := fun {g₁ g₂} ↦
        ⟨fun h x ↦ by simpa only [Equiv.coe_fn_mk, eFin.symm_apply_apply] using h (eFin x),
          fun h i ↦ by simpa only [Equiv.coe_fn_mk] using h (eFin.symm i)⟩ }
  have hw : Order.antichainWidth (Finset α) = stanleyMiddleCoeff 1 (Fintype.card α) := by
    rw [((finsetOrderIsoPiFinTwo α).trans isoPi).antichainWidth_eq,
      antichainWidth_fin_pi_eq_stanleyMiddleCoeff]
  exact ⟨hw.trans (stanleyMiddleCoeff_one_left _), hw.trans (stanleyMiddleCoeff_one_left_ceil _)⟩

/-- Specialization of Sperner's width equality to `Finset (Fin n)`. -/
theorem antichainWidth_finset_fin_eq_choose (n : ℕ) :
    Order.antichainWidth (Finset (Fin n)) = n.choose (n / 2) ∧
      Order.antichainWidth (Finset (Fin n)) = n.choose ((n + 1) / 2) := by
  simpa using antichainWidth_finset_eq_choose (Fin n)

end StanleyWidthLemma

/-! ### 4. Counterexample and Sharp Dilworth–Stanley Width Bound (Theorem 6.3) -/

section DilworthStanleyBound

/-- The disjoint sum `Fin 3 ⊕ Fin 3` of two 3-element chains has antichain width `2`. -/
theorem antichainWidth_sum_fin_three_three :
    Order.antichainWidth (Fin 3 ⊕ Fin 3) = 2 := by
  refine le_antisymm ?_ ?_
  · let C₁ : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.image Sum.inl
    let C₂ : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.image Sum.inr
    have hcov : Order.IsChainCover (Fin 3 ⊕ Fin 3) {C₁, C₂} := by
      rw [Order.isChainCover_iff]
      refine ⟨fun C hC ↦ ?_, fun x ↦ ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl
        · intro a ha b hb _
          rw [Finset.mem_coe, Finset.mem_image] at ha hb
          rcases ha with ⟨i, _, rfl⟩
          rcases hb with ⟨j, _, rfl⟩
          exact (le_total i j).imp Sum.inl_le_inl_iff.mpr Sum.inl_le_inl_iff.mpr
        · intro a ha b hb _
          rw [Finset.mem_coe, Finset.mem_image] at ha hb
          rcases ha with ⟨i, _, rfl⟩
          rcases hb with ⟨j, _, rfl⟩
          exact (le_total i j).imp Sum.inr_le_inr_iff.mpr Sum.inr_le_inr_iff.mpr
      · rcases x with i | j
        · exact ⟨C₁, by simp, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        · exact ⟨C₂, by simp, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    exact (Order.antichainWidth_le_card_of_isChainCover hcov).trans Finset.card_le_two
  · let A : Finset (Fin 3 ⊕ Fin 3) := {Sum.inl 0, Sum.inr 0}
    have hA : IsAntichain (· ≤ ·) (A : Set (Fin 3 ⊕ Fin 3)) := by
      intro x hx y hy hne hle
      simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hne rfl
      · exact Sum.not_inl_le_inr hle
      · exact Sum.not_inr_le_inl hle
      · exact hne rfl
    have hcard : A.card = 2 := by decide
    simpa [hcard] using Order.card_le_antichainWidth hA

/-- The disjoint sum `Fin 3 ⊕ Fin 3` of two 3-element chains has chain depth `3`. -/
theorem posetDepth_sum_fin_three_three :
    Order.posetDepth (Fin 3 ⊕ Fin 3) = 3 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Order.posetDepth_set_nonempty (Fin 3 ⊕ Fin 3)) ?_
    rintro m ⟨_, f, hf⟩
    rcases m with _ | m
    · exact Nat.zero_le 3
    · cases h0 : f 0 with
      | inl i₀ =>
        have hinl : ∀ k : Fin (m + 1), ∃ i : Fin 3, f k = Sum.inl i := by
          intro k
          have hle : (Sum.inl i₀ : Fin 3 ⊕ Fin 3) ≤ f k := h0 ▸ hf.monotone (Fin.zero_le k)
          rcases hk : f k with i | j
          · exact ⟨i, rfl⟩
          · rw [hk] at hle
            exact False.elim (Sum.not_inl_le_inr hle)
        choose g hg using hinl
        have hg_strict : StrictMono g := fun a b hab ↦ by
          have hfab : f a < f b := hf hab
          rw [hg a, hg b, Sum.inl_lt_inl_iff] at hfab
          exact hfab
        simpa using hg_strict.card_le_fintype_card
      | inr j₀ =>
        have hinr : ∀ k : Fin (m + 1), ∃ j : Fin 3, f k = Sum.inr j := by
          intro k
          have hle : (Sum.inr j₀ : Fin 3 ⊕ Fin 3) ≤ f k := h0 ▸ hf.monotone (Fin.zero_le k)
          rcases hk : f k with i | j
          · rw [hk] at hle
            exact False.elim (Sum.not_inr_le_inl hle)
          · exact ⟨j, rfl⟩
        choose g hg using hinr
        have hg_strict : StrictMono g := fun a b hab ↦ by
          have hfab : f a < f b := hf hab
          rw [hg a, hg b, Sum.inr_lt_inr_iff] at hfab
          exact hfab
        simpa using hg_strict.card_le_fintype_card
  · let f : Fin 3 → Fin 3 ⊕ Fin 3 := Sum.inl
    have hf : Order.IsUpperChain (Sum.inl 0) f :=
      ⟨fun i ↦ Sum.inl_le_inl_iff.mpr (Fin.zero_le i), Sum.inl_strictMono⟩
    exact (Order.le_posetPointDepth_of_isUpperChain hf).trans
      (Order.posetPointDepth_le_posetDepth _)

private def sumFinPrefixLowerSet {m : ℕ} (f : Fin 2 → Fin (m + 1)) :
    LowerSet (Fin m ⊕ Fin m) :=
  ⟨{x | match x with
    | Sum.inl k => (k : ℕ) < (f 0 : ℕ)
    | Sum.inr k => (k : ℕ) < (f 1 : ℕ)}, by
    rintro (i | i) (j | j) hle hx
    · exact lt_of_le_of_lt (Fin.le_def.mp (Sum.inl_le_inl_iff.mp hle)) hx
    · exact False.elim (Sum.not_inr_le_inl hle)
    · exact False.elim (Sum.not_inl_le_inr hle)
    · exact lt_of_le_of_lt (Fin.le_def.mp (Sum.inr_le_inr_iff.mp hle)) hx⟩

private noncomputable def sumFinInlFinset {m : ℕ}
    (I : LowerSet (Fin m ⊕ Fin m)) : Finset (Fin m) :=
  {k : Fin m | Sum.inl k ∈ I}.toFinite.toFinset

private noncomputable def sumFinInrFinset {m : ℕ}
    (I : LowerSet (Fin m ⊕ Fin m)) : Finset (Fin m) :=
  {k : Fin m | Sum.inr k ∈ I}.toFinite.toFinset

private lemma mem_sumFinInlFinset {m : ℕ}
    {I : LowerSet (Fin m ⊕ Fin m)} {k : Fin m} :
    k ∈ sumFinInlFinset I ↔ Sum.inl k ∈ I := by
  simp [sumFinInlFinset]

private lemma mem_sumFinInrFinset {m : ℕ}
    {I : LowerSet (Fin m ⊕ Fin m)} {k : Fin m} :
    k ∈ sumFinInrFinset I ↔ Sum.inr k ∈ I := by
  simp [sumFinInrFinset]

private lemma fin_downset_mem_iff_lt_card {m : ℕ} {S : Finset (Fin m)}
    (hlow : ∀ ⦃a b : Fin m⦄, a ≤ b → b ∈ S → a ∈ S) (k : Fin m) :
    (k : ℕ) < S.card ↔ k ∈ S := by
  let T := Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < S.card
  have hcard_T : T.card = S.card := by
    have hle : S.card ≤ m := (Finset.card_le_univ _).trans (by simp)
    simpa [T, min_eq_right hle] using (Fin.card_filter_val_lt (n := m) (m := S.card))
  have hsub : S ⊆ T := by
    intro j hjS
    let U := Finset.univ.filter fun u : Fin m ↦ (u : ℕ) < (j : ℕ) + 1
    have hUS : U ⊆ S := fun u hu ↦
      hlow (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hu).2)) hjS
    have hUcard : U.card = (j : ℕ) + 1 := by
      have hj_le : (j : ℕ) + 1 ≤ m := j.isLt
      simpa [U, min_eq_right hj_le] using (Fin.card_filter_val_lt (n := m) (m := (j : ℕ) + 1))
    have hle_card : (j : ℕ) + 1 ≤ S.card := hUcard ▸ Finset.card_le_card hUS
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.lt_of_succ_le hle_card⟩
  have hST : S = T := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_T)
  simpa [T] using (Finset.ext_iff.mp hST k).symm

/-- Order isomorphism `LowerSet (Fin m ⊕ Fin m) ≃o (Fin 2 → Fin (m + 1))` counting the number of
elements in each summand chain belonging to a downset. -/
noncomputable def lowerSetSumFinOrderIso (m : ℕ) :
    LowerSet (Fin m ⊕ Fin m) ≃o (Fin 2 → Fin (m + 1)) where
  toFun I i :=
    if i = 0 then
      ⟨#(sumFinInlFinset I),
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩
    else
      ⟨#(sumFinInrFinset I),
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩
  invFun := sumFinPrefixLowerSet
  left_inv I := by
    ext (k | k)
    · change (k : ℕ) < #(sumFinInlFinset I) ↔ Sum.inl k ∈ I
      rw [fin_downset_mem_iff_lt_card
        (fun a b hab hb ↦ mem_sumFinInlFinset.mpr
          (I.lower (Sum.inl_le_inl_iff.mpr hab) (mem_sumFinInlFinset.mp hb))) k,
        mem_sumFinInlFinset]
    · change (k : ℕ) < #(sumFinInrFinset I) ↔ Sum.inr k ∈ I
      rw [fin_downset_mem_iff_lt_card
        (fun a b hab hb ↦ mem_sumFinInrFinset.mpr
          (I.lower (Sum.inr_le_inr_iff.mpr hab) (mem_sumFinInrFinset.mp hb))) k,
        mem_sumFinInrFinset]
  right_inv f := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte]
      apply Fin.ext
      have hfilt : sumFinInlFinset (sumFinPrefixLowerSet f) =
          Finset.univ.filter (fun k : Fin m ↦ (k : ℕ) < (f 0 : ℕ)) := by
        ext k
        rw [mem_sumFinInlFinset, Finset.mem_filter]
        exact ⟨fun hk ↦ ⟨Finset.mem_univ k, hk⟩, fun ⟨_, hk⟩ ↦ hk⟩
      have hle : (f 0 : ℕ) ≤ m := Nat.le_of_lt_succ (f 0).isLt
      simpa [hfilt, min_eq_right hle] using (Fin.card_filter_val_lt (n := m) (m := (f 0 : ℕ)))
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte]
      apply Fin.ext
      have hfilt : sumFinInrFinset (sumFinPrefixLowerSet f) =
          Finset.univ.filter (fun k : Fin m ↦ (k : ℕ) < (f 1 : ℕ)) := by
        ext k
        rw [mem_sumFinInrFinset, Finset.mem_filter]
        exact ⟨fun hk ↦ ⟨Finset.mem_univ k, hk⟩, fun ⟨_, hk⟩ ↦ hk⟩
      have hle : (f 1 : ℕ) ≤ m := Nat.le_of_lt_succ (f 1).isLt
      simpa [hfilt, min_eq_right hle] using (Fin.card_filter_val_lt (n := m) (m := (f 1 : ℕ)))
  map_rel_iff' {I J} := by
    constructor
    · intro h x hxI
      rcases x with k | k
      · have hle0 : #(sumFinInlFinset I) ≤ #(sumFinInlFinset J) := by
          have h0 := Fin.le_def.mp (h 0); simpa using h0
        have hltI : (k : ℕ) < #(sumFinInlFinset I) :=
          (fin_downset_mem_iff_lt_card
            (fun a b hab hb ↦ mem_sumFinInlFinset.mpr
              (I.lower (Sum.inl_le_inl_iff.mpr hab) (mem_sumFinInlFinset.mp hb))) k).mpr
            (mem_sumFinInlFinset.mpr hxI)
        exact mem_sumFinInlFinset.mp
          ((fin_downset_mem_iff_lt_card
            (fun a b hab hb ↦ mem_sumFinInlFinset.mpr
              (J.lower (Sum.inl_le_inl_iff.mpr hab) (mem_sumFinInlFinset.mp hb))) k).mp
            (hltI.trans_le hle0))
      · have hle1 : #(sumFinInrFinset I) ≤ #(sumFinInrFinset J) := by
          have h1 := Fin.le_def.mp (h 1); simpa using h1
        have hltI : (k : ℕ) < #(sumFinInrFinset I) :=
          (fin_downset_mem_iff_lt_card
            (fun a b hab hb ↦ mem_sumFinInrFinset.mpr
              (I.lower (Sum.inr_le_inr_iff.mpr hab) (mem_sumFinInrFinset.mp hb))) k).mpr
            (mem_sumFinInrFinset.mpr hxI)
        exact mem_sumFinInrFinset.mp
          ((fin_downset_mem_iff_lt_card
            (fun a b hab hb ↦ mem_sumFinInrFinset.mpr
              (J.lower (Sum.inr_le_inr_iff.mpr hab) (mem_sumFinInrFinset.mp hb))) k).mp
            (hltI.trans_le hle1))
    · intro hIJ i
      fin_cases i
      · change #(sumFinInlFinset I) ≤ #(sumFinInlFinset J)
        exact Finset.card_le_card fun k hk ↦
          mem_sumFinInlFinset.mpr (hIJ (mem_sumFinInlFinset.mp hk))
      · change #(sumFinInrFinset I) ≤ #(sumFinInrFinset J)
        exact Finset.card_le_card fun k hk ↦
          mem_sumFinInrFinset.mpr (hIJ (mem_sumFinInrFinset.mp hk))

/-- `stanleyMiddleCoeff 1 2 = 2`. -/
theorem stanleyMiddleCoeff_one_two : stanleyMiddleCoeff 1 2 = 2 := by
  rw [stanleyMiddleCoeff_one_left]; decide

/-- `stanleyMiddleCoeff 2 2 = 3`. -/
theorem stanleyMiddleCoeff_two_two : stanleyMiddleCoeff 2 2 = 3 := by
  have h := coeff_prod_chainPoly_eq_card_rankLayer (fun _ : Fin 2 ↦ 2) 2
  have hprod : (∏ _ : Fin 2, chainPoly 3) = chainPoly 3 ^ 2 := by simp
  rw [stanleyMiddleCoeff_def, show (2 * 2) / 2 = 2 by decide, ← hprod, h]
  decide

/-- `stanleyMiddleCoeff 3 2 = 4`. -/
theorem stanleyMiddleCoeff_three_two : stanleyMiddleCoeff 3 2 = 4 := by
  have h := coeff_prod_chainPoly_eq_card_rankLayer (fun _ : Fin 2 ↦ 3) 3
  have hprod : (∏ _ : Fin 2, chainPoly 4) = chainPoly 4 ^ 2 := by simp
  rw [stanleyMiddleCoeff_def, show (3 * 2) / 2 = 3 by decide, ← hprod, h]
  decide

/-- The downset lattice `LowerSet (Fin 3 ⊕ Fin 3)` has antichain width `4`. -/
theorem antichainWidth_lowerSet_sum_fin_three_three :
    Order.antichainWidth (LowerSet (Fin 3 ⊕ Fin 3)) = 4 := by
  rw [(lowerSetSumFinOrderIso 3).antichainWidth_eq,
    antichainWidth_fin_pi_eq_stanleyMiddleCoeff, stanleyMiddleCoeff_three_two]

/-- Counterexample on `P = Fin 3 ⊕ Fin 3` (`width = 2`, `depth = 3`): for every height value
`H : ℕ` (including vertex-height `3` and edge-height `2`) and under both indexing conventions for
`\Mf(2, \Wf(P))` (`stanleyMiddleCoeff 2 w = 3` and `stanleyMiddleCoeff 1 w = 2`), the product
`\Mf(2, \Wf(P)) * \Mf(H, \ceil{\Wf(P) / 2})` is strictly less than
`Order.antichainWidth (LowerSet (Fin 3 ⊕ Fin 3)) = 4`. -/
theorem not_paper_width_bound_sum_fin_three_three (H : ℕ) :
    let P := Fin 3 ⊕ Fin 3
    let w := Order.antichainWidth P
    ¬ (Order.antichainWidth (LowerSet P) ≤
          stanleyMiddleCoeff 2 w * stanleyMiddleCoeff H ((w + 1) / 2)) ∧
      ¬ (Order.antichainWidth (LowerSet P) ≤
          stanleyMiddleCoeff 1 w * stanleyMiddleCoeff H ((w + 1) / 2)) := by
  dsimp only
  rw [antichainWidth_sum_fin_three_three, antichainWidth_lowerSet_sum_fin_three_three]
  have hceil : (2 + 1) / 2 = 1 := by decide
  rw [hceil, stanleyMiddleCoeff_one_right, stanleyMiddleCoeff_two_two, stanleyMiddleCoeff_one_two]
  omega

/-- Every finite chain `C : Finset P` in a finite partial order `P` admits a strictly monotone
enumeration `Fin C.card → P` with range in `C`. -/
private lemma exists_strictMono_of_isChain {P : Type*} [PartialOrder P]
    (C : Finset P) (hC : IsChain (· ≤ ·) (C : Set P)) :
    ∃ f : Fin C.card → P, StrictMono f ∧ ∀ i, f i ∈ C := by
  classical
  suffices h : ∀ n : ℕ, ∀ D : Finset P, D.card = n → IsChain (· ≤ ·) (D : Set P) →
      ∃ f : Fin n → P, StrictMono f ∧ ∀ i, f i ∈ D by
    exact h C.card C rfl hC
  intro n
  induction n with
  | zero =>
    intro _ _ _
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro D hcard hD
    have hne : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hmD, hmin⟩ :=
      Finset.exists_min_image D (fun x ↦ (D.filter (· ≤ x)).card) hne
    have hm_le : ∀ y ∈ D, m ≤ y := by
      intro y hyD
      by_cases hmy : m = y
      · exact hmy.le
      · refine (hD hmD hyD hmy).resolve_right fun hym ↦ ?_
        have hsub : D.filter (· ≤ y) ⊆ (D.filter (· ≤ m)).erase m := by
          intro z hz
          obtain ⟨hzD, hzy⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_erase.mpr
            ⟨fun hzm ↦ hmy (le_antisymm (hzm ▸ hzy) hym),
              Finset.mem_filter.mpr ⟨hzD, hzy.trans hym⟩⟩
        have hm_mem : m ∈ D.filter (· ≤ m) := Finset.mem_filter.mpr ⟨hmD, le_rfl⟩
        have hlt : (D.filter (· ≤ y)).card < (D.filter (· ≤ m)).card :=
          (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hm_mem)
        exact hlt.not_ge (hmin y hyD)
    let D' := D.erase m
    have hcard' : D'.card = n := by
      dsimp only [D']
      rw [Finset.card_erase_of_mem hmD, hcard]
      rfl
    have hD' : IsChain (· ≤ ·) (D' : Set P) :=
      hD.mono fun _ hx ↦ Finset.mem_of_mem_erase hx
    obtain ⟨g, hg_strict, hg_mem⟩ := ih D' hcard' hD'
    refine ⟨Fin.cases m g, ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl 0)
        | succ j' =>
          have hgj : g j' ∈ D' := hg_mem j'
          have hne_m : g j' ≠ m := (Finset.mem_erase.mp hgj).1
          have hle_m : m ≤ g j' := hm_le (g j') (Finset.mem_erase.mp hgj).2
          simpa using lt_of_le_of_ne hle_m hne_m.symm
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j' =>
          simpa using hg_strict (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hmD
      | succ i' => exact Finset.mem_of_mem_erase (hg_mem i')

/-- Every finite chain `C : Finset P` in a finite partial order `P` has cardinality at most
`Order.posetDepth P`. -/
theorem card_le_posetDepth_of_isChain {P : Type*} [PartialOrder P] [Fintype P]
    {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) :
    C.card ≤ Order.posetDepth P := by
  obtain ⟨f, hf, _⟩ := exists_strictMono_of_isChain C hC
  rcases hcard : C.card with _ | m
  · exact Nat.zero_le _
  · let f' : Fin (m + 1) → P := fun i ↦ f (Fin.cast hcard.symm i)
    have hf' : StrictMono f' := fun i j hij ↦ hf (by simpa using hij)
    have hupper : Order.IsUpperChain (f' 0) f' := ⟨fun i ↦ hf'.monotone (Fin.zero_le i), hf'⟩
    exact (Order.le_posetPointDepth_of_isUpperChain hupper).trans
      (Order.posetPointDepth_le_posetDepth _)

/-- **Sharp Dilworth–Stanley Width Bound**: for every finite poset `P`, the antichain width of
its downset lattice `LowerSet P` is at most
`stanleyMiddleCoeff (Order.posetDepth P) (Order.antichainWidth P)`. -/
theorem antichainWidth_lowerSet_le_stanleyMiddleCoeff (P : Type*) [PartialOrder P] [Fintype P] :
    Order.antichainWidth (LowerSet P) ≤
      stanleyMiddleCoeff (Order.posetDepth P) (Order.antichainWidth P) := by
  classical
  let w := Order.antichainWidth P
  let h := Order.posetDepth P
  obtain ⟨𝒞, hcard, hpart⟩ := Order.exists_chain_partition_card_eq_antichainWidth P
  obtain ⟨hchains, _, hcov⟩ := (Order.isChainPartition_iff P 𝒞).mp hpart
  let e : Fin w ≃ 𝒞 := Fintype.equivOfCardEq (by simp [w, hcard])
  have hC_card : ∀ i : Fin w, ((e i).1 : Finset P).card ≤ h :=
    fun i ↦ card_le_posetDepth_of_isChain (hchains (e i).1 (e i).2).2
  have hmap_rel : ∀ {I J : LowerSet P},
      (∀ i : Fin w, (((e i).1).filter (· ∈ I)).card ≤ (((e i).1).filter (· ∈ J)).card) ↔
        I ≤ J := by
    intro I J
    refine ⟨fun hle x hxI ↦ ?_, fun hIJ i ↦ Finset.card_le_card fun x hx ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hIJ (Finset.mem_filter.mp hx).2⟩⟩
    obtain ⟨C, hC_mem, hxC⟩ := hcov x
    let i : Fin w := e.symm ⟨C, hC_mem⟩
    have hei : (e i).1 = C := congrArg Subtype.val (e.apply_symm_apply ⟨C, hC_mem⟩)
    have hC_chain : IsChain (· ≤ ·) (C : Set P) := (hchains C hC_mem).2
    have hcard_le : (C.filter (· ∈ I)).card ≤ (C.filter (· ∈ J)).card := by
      simpa [hei] using hle i
    by_contra hxJ
    have hxCI : x ∈ C.filter (· ∈ I) := Finset.mem_filter.mpr ⟨hxC, hxI⟩
    have hsub : C.filter (· ∈ J) ⊆ (C.filter (· ∈ I)).erase x := by
      intro y hy
      obtain ⟨hyC, hyJ⟩ := Finset.mem_filter.mp hy
      have hyx_ne : y ≠ x := fun hyx ↦ hxJ (hyx ▸ hyJ)
      have hyx_le : y ≤ x := (hC_chain hyC hxC hyx_ne).resolve_right fun hxy ↦
        hxJ (J.lower hxy hyJ)
      exact Finset.mem_erase.mpr ⟨hyx_ne, Finset.mem_filter.mpr ⟨hyC, I.lower hyx_le hxI⟩⟩
    have hlt : (C.filter (· ∈ J)).card < (C.filter (· ∈ I)).card :=
      (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hxCI)
    exact hlt.not_ge hcard_le
  let φ : LowerSet P ↪o (Fin w → Fin (h + 1)) :=
    { toFun := fun I i ↦
        ⟨(((e i).1).filter (· ∈ I)).card,
          Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (hC_card i))⟩
      inj' := fun I J heq ↦ le_antisymm
        (hmap_rel.mp fun i ↦ le_of_eq (congrArg Fin.val (congrFun heq i)))
        (hmap_rel.mp fun i ↦ le_of_eq (congrArg Fin.val (congrFun heq i)).symm)
      map_rel_iff' := fun {I J} ↦ by
        simp only [Pi.le_def, Fin.le_def]
        exact hmap_rel }
  calc Order.antichainWidth (LowerSet P)
    _ ≤ Order.antichainWidth (Fin w → Fin (h + 1)) := antichainWidth_le_of_orderEmbedding φ
    _ = stanleyMiddleCoeff h w := antichainWidth_fin_pi_eq_stanleyMiddleCoeff h w

/-- Sharpness of `antichainWidth_lowerSet_le_stanleyMiddleCoeff` on `Fin 3 ⊕ Fin 3`: both sides
equal `4`. -/
theorem antichainWidth_lowerSet_sum_fin_eq_bound :
    Order.antichainWidth (LowerSet (Fin 3 ⊕ Fin 3)) =
      stanleyMiddleCoeff (Order.posetDepth (Fin 3 ⊕ Fin 3))
        (Order.antichainWidth (Fin 3 ⊕ Fin 3)) := by
  rw [antichainWidth_lowerSet_sum_fin_three_three, posetDepth_sum_fin_three_three,
    antichainWidth_sum_fin_three_three, stanleyMiddleCoeff_three_two]

/-- On a discrete finite partial order `P`, `Order.antichainWidth P = Fintype.card P`. -/
theorem antichainWidth_of_discrete {P : Type*} [PartialOrder P] [Fintype P]
    (hdisc : ∀ x y : P, x ≤ y → x = y) :
    Order.antichainWidth P = Fintype.card P := by
  refine le_antisymm (Order.antichainWidth_le_card P) ?_
  have hA : IsAntichain (· ≤ ·) ((Finset.univ : Finset P) : Set P) :=
    fun x _ y _ hne hle ↦ hne (hdisc x y hle)
  simpa using Order.card_le_antichainWidth hA

/-- On a nonempty discrete finite partial order `P`, `Order.posetDepth P = 1`. -/
theorem posetDepth_of_discrete {P : Type*} [PartialOrder P] [Fintype P] [Nonempty P]
    (hdisc : ∀ x y : P, x ≤ y → x = y) :
    Order.posetDepth P = 1 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (Order.posetDepth_set_nonempty P) ?_
    rintro m ⟨_, f, hf⟩
    by_contra! hm
    have hlt : f ⟨0, by omega⟩ < f ⟨1, by omega⟩ := hf (by simp)
    exact hlt.ne (hdisc _ _ hlt.le)
  · obtain ⟨x₀⟩ := ‹Nonempty P›
    exact (Order.one_le_posetPointDepth x₀).trans (Order.posetPointDepth_le_posetDepth x₀)

/-- On any discrete finite partial order `P`, the Dilworth–Stanley bound
`stanleyMiddleCoeff (Order.posetDepth P) (Order.antichainWidth P)` collapses to Sperner's central
binomial coefficient `(Fintype.card P).choose (Fintype.card P / 2)`. -/
theorem stanleyMiddleCoeff_of_discrete {P : Type*} [PartialOrder P] [Fintype P]
    (hdisc : ∀ x y : P, x ≤ y → x = y) :
    stanleyMiddleCoeff (Order.posetDepth P) (Order.antichainWidth P) =
      (Fintype.card P).choose (Fintype.card P / 2) := by
  by_cases hne : Nonempty P
  · rw [posetDepth_of_discrete hdisc, antichainWidth_of_discrete hdisc,
      stanleyMiddleCoeff_one_left]
  · rw [not_nonempty_iff] at hne
    have hcard : Fintype.card P = 0 := Fintype.card_eq_zero
    have hw : Order.antichainWidth P = 0 :=
      Nat.eq_zero_of_le_zero ((Order.antichainWidth_le_card P).trans (le_of_eq hcard))
    rw [hw, hcard, stanleyMiddleCoeff_zero_right]
    rfl

/-- On any discrete finite partial order `P`, `LowerSet P` has exact antichain width
`(Fintype.card P).choose (Fintype.card P / 2)`, matching the Dilworth–Stanley bound. -/
theorem antichainWidth_lowerSet_of_discrete {P : Type*} [PartialOrder P] [Fintype P]
    (hdisc : ∀ x y : P, x ≤ y → x = y) :
    Order.antichainWidth (LowerSet P) = (Fintype.card P).choose (Fintype.card P / 2) := by
  classical
  let iso : LowerSet P ≃o Finset P :=
    { toFun := fun I ↦ (I : Set P).toFinite.toFinset
      invFun := fun S ↦ ⟨(S : Set P), fun a b hba ha ↦ by
        have hba_eq : b = a := hdisc b a hba
        exact hba_eq ▸ ha⟩
      left_inv := fun I ↦ by ext x; simp
      right_inv := fun S ↦ by
        ext x
        rw [Set.Finite.mem_toFinset]
        exact Finset.mem_coe
      map_rel_iff' := fun {I J} ↦
        ⟨fun h x hx ↦ (Set.Finite.mem_toFinset _).mp (h ((Set.Finite.mem_toFinset _).mpr hx)),
          fun h x hx ↦ (Set.Finite.mem_toFinset _).mpr (h ((Set.Finite.mem_toFinset _).mp hx))⟩ }
  rw [iso.antichainWidth_eq, (antichainWidth_finset_eq_choose P).1]

/-- On any finite linear order `P`, `LowerSet P` is linearly ordered and therefore has antichain
width `1`. -/
theorem antichainWidth_lowerSet_of_linearOrder (P : Type*) [LinearOrder P] [Finite P] :
    Order.antichainWidth (LowerSet P) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [Order.antichainWidth_le_iff, Order.hasBoundedAntichainWidth_iff]
    intro A hA
    refine Finset.card_le_one.mpr fun I hI J hJ ↦ ?_
    by_contra hne
    rcases le_total I J with hIJ | hJI
    · exact hA hI hJ hne hIJ
    · exact hA hJ hI (Ne.symm hne) hJI
  · exact Order.antichainWidth_pos_of_nonempty (LowerSet P)

end DilworthStanleyBound

end Papers.arxiv_2004_05688
