module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, "Balanced flows for
   transshipment problems", arXiv:2011.05481v1, https://arxiv.org/abs/2011.05481v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05481.MinmaxFlow

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Loading, Cut Deletion, and Monotonicity of Critical Ratios

This module formalizes uniform loading on critical cuts, the iterative cut-deletion reduction
`(G, d, λ) ↦ (G^1, d^1, λ^1)`, monotonicity of critical cut ratios (`r^1 ≤ r^0`), and
arrow-family equivalence transport from Section 4 of Vladimir Gurvich, *Balanced flows for
transshipment problems* (`arXiv:2011.05481v1`).

## Main declarations

* `Papers.arxiv_2011_05481.cutFlow_eq_cutDeficiency_of_isMinmaxFlow_of_isCriticalCut`,
  `cutFlow_flip_eq_zero_of_isMinmaxFlow_of_isCriticalCut`,
  `eq_zero_on_flip_of_isMinmaxFlow_of_isCriticalCut`,
  `proposition_4_3_uniform_load_critical_cut`,
  `proposition_4_3_uniform_load_minmaxRatio`: every weakly feasible minmax flow loads every
  critical cut uniformly (`x_e = r^0 λ_e`) and vanishes on backward arcs across the cut.
* `Papers.arxiv_2011_05481.CutDeletedHom`, `cutFixFlow`, `reducedCap`, `cutRestrictFlow`,
  `extendCutFlow`, `reducedDemand`, `reducedProblem`: deleting arcs of a critical cut `C` and
  updating vertex demands for the residual network.
* `Papers.arxiv_2011_05481.reduced_exists_isWeaklyFeasible`, `reduced_no_fatal_cut`,
  `proposition_4_4_critical_ratio_monotone`,
  `TransshipmentProblem.minmaxRatio_reducedProblem_le`: preservation of weak solvability under cut
  deletion and critical-ratio monotonicity `r^1 ≤ r^0`, with equality `r^1 = r^0` whenever another
  critical cut possesses an arc outside `E_C`.
* `Papers.arxiv_2011_05481.pullbackFlow`, `arrowEquiv`, `maxCutRatio_pullbackFlow`,
  `maxFlowRatio_pullbackFlow`: invariance of feasibility, cut quantities, and minmax ratios under
  pointwise arrow-family equivalences.

## Source correspondence

* Section 4 (Critical cuts, Constructing a (unique) balanced flow) of `arXiv:2011.05481v1`:
  Proposition 3 (uniform loading, line 724 of `main.tex` →
  `proposition_4_3_uniform_load_critical_cut`, `proposition_4_3_uniform_load_minmaxRatio`) and
  Proposition 4 (monotonicity `r^1 ≤ r^0`, line 781 of `main.tex` →
  `proposition_4_4_critical_ratio_monotone`,
  `TransshipmentProblem.minmaxRatio_reducedProblem_le`).

## Implementation notes

* In `main.tex` (line 738) of `arXiv:2011.05481v1`, the proof of Proposition 3 asserts `x_C = d_C`
  for any weakly feasible flow `x` and cut `C`. In general only `x_C ≥ d_C` holds
  (`x_C - x_{C'} = d_C`; see `Sharpness.lean` and `README.md` (`## Formalization Notes`) for an
  explicit counterexample); for a minmax flow and critical cut `C`, uniform upper bounds
  `x_e ≤ r^0 λ_e` force `x_C = d_C` and `x_{C'} = 0`
  (`cutFlow_eq_cutDeficiency_of_isMinmaxFlow_of_isCriticalCut`,
  `cutFlow_flip_eq_zero_of_isMinmaxFlow_of_isCriticalCut`).
-/

public section

namespace Papers.arxiv_2011_05481

open Finset

/-! ### Uniform loading on critical cuts -/

section UniformLoading

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]

/-- Any weakly feasible minmax flow satisfies `x_{C^0} = d_{C^0}` on every critical cut `C^0`. -/
theorem cutFlow_eq_cutDeficiency_of_isMinmaxFlow_of_isCriticalCut {d : V → ℝ}
    {lam x : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hx : isMinmaxFlow d lam x) {C : ProperCut V} (hC : IsCriticalCut d lam C) :
    cutFlow x C = cutDeficiency d C := by
  have hd : ∑ v, d v = 0 := hx.isWeaklyFeasible.sum_demand_eq_zero
  have hr0 : maxFlowRatio lam x = cutRatio d lam C := by
    rw [minmaxRatio_eq_maxCutRatio hd hlam hx, hC.cutRatio_eq_maxCutRatio]
  have hle_flow : cutDeficiency d C ≤ cutFlow x C :=
    cutDeficiency_le_cutFlow hx.isWeaklyFeasible C
  have hflow_le : cutFlow x C ≤ maxFlowRatio lam x * cutCapacity lam C := by
    rw [← cutCapacity_const_mul (maxFlowRatio lam x) lam C]
    exact cutFlow_le_cutCapacity
      (fun u v (e : Q u v) ↦ apply_le_maxFlowRatio_mul (lam := lam) (x := x) hlam e) C
  have hprod : maxFlowRatio lam x * cutCapacity lam C = cutDeficiency d C := by
    rw [hr0, cutRatio_def, div_mul_cancel₀ _ hC.cutCapacity_pos.ne']
  linarith

/-- Any weakly feasible minmax flow carries zero backward flow across every critical cut `C`. -/
theorem cutFlow_flip_eq_zero_of_isMinmaxFlow_of_isCriticalCut {d : V → ℝ}
    {lam x : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hx : isMinmaxFlow d lam x) {C : ProperCut V} (hC : IsCriticalCut d lam C) :
    cutFlow x C.flip = 0 := by
  have h1 := cutFlow_sub_flip_eq_cutDeficiency hx.isWeaklyFeasible C
  have h2 := cutFlow_eq_cutDeficiency_of_isMinmaxFlow_of_isCriticalCut hlam hx hC
  linarith

/-- Any weakly feasible minmax flow vanishes on every arc crossing a critical cut in reverse
(`C.right` to `C.left`). -/
theorem eq_zero_on_flip_of_isMinmaxFlow_of_isCriticalCut {d : V → ℝ}
    {lam x : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hx : isMinmaxFlow d lam x) {C : ProperCut V} (hC : IsCriticalCut d lam C)
    {u v : V} (hu : u ∈ C.right) (hv : v ∈ C.left) (e : Q u v) :
    x e = 0 := by
  have hsum : cutFlow x C.flip = 0 :=
    cutFlow_flip_eq_zero_of_isMinmaxFlow_of_isCriticalCut hlam hx hC
  rw [cutFlow_def, TauCeti.arrowSum_eq_zero_iff_of_nonneg hx.isWeaklyFeasible.nonneg] at hsum
  exact hsum u (by simpa [ProperCut.flip_left] using hu) v
    (by simpa [ProperCut.flip_right] using hv) e

/-- Under strictly positive capacities, every weakly feasible minmax flow `x` loads every
critical cut `C` uniformly at its maximum edge ratio: `x e = maxFlowRatio lam x * lam e` for
every arc `e` from `C.left` to `C.right`. -/
theorem proposition_4_3_uniform_load_critical_cut {d : V → ℝ}
    {lam x : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hx : isMinmaxFlow d lam x) {C : ProperCut V} (hC : IsCriticalCut d lam C)
    {u v : V} (hu : u ∈ C.left) (hv : v ∈ C.right) (e : Q u v) :
    x e = maxFlowRatio lam x * lam e := by
  have hdiff_nonneg : ∀ a ∈ C.left, ∀ b ∈ C.right, ∀ e' : Q a b,
      0 ≤ maxFlowRatio lam x * lam e' - x e' :=
    fun _ _ _ _ e' ↦ sub_nonneg.2 (@apply_le_maxFlowRatio_mul _ _ _ _ lam x hlam _ _ e')
  have hsum_diff :
      ∑ a ∈ C.left, ∑ b ∈ C.right, ∑ e' : Q a b, (maxFlowRatio lam x * lam e' - x e') = 0 := by
    have hsplit :
        (∑ a ∈ C.left, ∑ b ∈ C.right, ∑ e' : Q a b, (maxFlowRatio lam x * lam e' - x e')) =
          cutCapacity (fun u v (e' : Q u v) ↦ maxFlowRatio lam x * lam e') C - cutFlow x C := by
      simp only [cutCapacity_def, cutFlow_def, TauCeti.arrowSum_def, Finset.sum_sub_distrib]
    rw [hsplit, cutCapacity_const_mul, cutFlow_eq_cutDeficiency_of_isMinmaxFlow_of_isCriticalCut
      hlam hx hC]
    have hd : ∑ w, d w = 0 := hx.isWeaklyFeasible.sum_demand_eq_zero
    rw [minmaxRatio_eq_maxCutRatio hd hlam hx, ← hC.cutRatio_eq_maxCutRatio, cutRatio_def,
      div_mul_cancel₀ _ hC.cutCapacity_pos.ne', sub_self]
  have hterm0 :
      ∀ a ∈ C.left, ∀ b ∈ C.right, ∀ e' : Q a b, maxFlowRatio lam x * lam e' - x e' = 0 := by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦
      Finset.sum_nonneg fun b hb ↦ Finset.sum_nonneg fun e' _ ↦
        hdiff_nonneg a ha b hb e').1 hsum_diff
    intro a ha b hb e'
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b' hb' ↦
      Finset.sum_nonneg fun e'' _ ↦ hdiff_nonneg a ha b' hb' e'').1 (h1 a ha) b hb
    exact (Finset.sum_eq_zero_iff_of_nonneg fun e'' _ ↦
      hdiff_nonneg a ha b hb e'').1 h2 e' (Finset.mem_univ e')
  linarith [hterm0 u hu v hv e]

/-- Under strictly positive capacities, every weakly feasible minmax flow `x` satisfies
`x e = minmaxRatio d lam * lam e` on every arc `e` crossing a critical cut `C` from `C.left` to
`C.right`. -/
theorem proposition_4_3_uniform_load_minmaxRatio {d : V → ℝ}
    {lam x : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hx : isMinmaxFlow d lam x) {C : ProperCut V} (hC : IsCriticalCut d lam C)
    {u v : V} (hu : u ∈ C.left) (hv : v ∈ C.right) (e : Q u v) :
    x e = minmaxRatio d lam * lam e := by
  have hd : ∑ w, d w = 0 := hx.isWeaklyFeasible.sum_demand_eq_zero
  have hno : ∀ C' : ProperCut V, ¬ IsFatalCut d lam C' :=
    (weakly_solvable_iff_no_fatal_cut hd hlam).1 ⟨x, hx.isWeaklyFeasible⟩
  rw [proposition_4_3_uniform_load_critical_cut hlam hx hC hu hv e,
    minmaxRatio_eq_maxCutRatio hd hlam hx,
    minmaxRatio_eq_maxCutRatio_of_no_fatal_cut hd hlam hno]

end UniformLoading

/-! ### Cut deletion, residual demands, and critical-ratio monotonicity -/

section CutReduction

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V]

/-- The arrow family obtained from `Q` by deleting every arc crossing a proper cut `C` from
`C.left` to `C.right`. -/
@[expose] def CutDeletedHom (Q : V → V → Type*) (C : ProperCut V) (u v : V) : Type _ :=
  {_e : Q u v // ¬ (u ∈ C.left ∧ v ∈ C.right)}

instance instFintypeCutDeletedHom [∀ u v, Fintype (Q u v)] (C : ProperCut V) (u v : V) :
    Fintype (CutDeletedHom Q C u v) :=
  Subtype.fintype (fun (_ : Q u v) ↦ ¬ (u ∈ C.left ∧ v ∈ C.right))

/-- Assignment fixing `r * lam e` on all arcs crossing `C` from `C.left` to `C.right`, and `0`
elsewhere. -/
def cutFixFlow (lam : TauCeti.Assignment Q ℝ) (r : ℝ) (C : ProperCut V) :
    TauCeti.Assignment Q ℝ :=
  fun u v e ↦ if u ∈ C.left ∧ v ∈ C.right then r * lam e else 0

theorem cutFixFlow_def (lam : TauCeti.Assignment Q ℝ) (r : ℝ) (C : ProperCut V) :
    cutFixFlow lam r C = fun u v e ↦ if u ∈ C.left ∧ v ∈ C.right then r * lam e else 0 :=
  (rfl)

@[simp]
theorem cutFixFlow_apply (lam : TauCeti.Assignment Q ℝ) (r : ℝ) (C : ProperCut V)
    {u v : V} (e : Q u v) :
    cutFixFlow lam r C e = if u ∈ C.left ∧ v ∈ C.right then r * lam e else 0 :=
  (rfl)

/-- Restricted capacity assignment on `CutDeletedHom Q C`. -/
def reducedCap (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) :
    TauCeti.Assignment (CutDeletedHom Q C) ℝ :=
  fun _ _ e ↦ lam e.1

theorem reducedCap_def (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) :
    reducedCap lam C = fun _ _ e ↦ lam e.1 :=
  (rfl)

@[simp, grind =]
theorem reducedCap_apply (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V)
    {u v : V} (e : CutDeletedHom Q C u v) :
    reducedCap lam C e = lam e.1 :=
  (rfl)

theorem reducedCap_pos {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) (C : ProperCut V) :
    ∀ {u v} (e : CutDeletedHom Q C u v), 0 < reducedCap lam C e :=
  fun e ↦ hlam e.1

/-- Restriction of a flow `x` on `Q` to `CutDeletedHom Q C`. -/
def cutRestrictFlow (C : ProperCut V) (x : TauCeti.Assignment Q ℝ) :
    TauCeti.Assignment (CutDeletedHom Q C) ℝ :=
  fun _ _ e ↦ x e.1

theorem cutRestrictFlow_def (C : ProperCut V) (x : TauCeti.Assignment Q ℝ) :
    cutRestrictFlow C x = fun _ _ e ↦ x e.1 :=
  (rfl)

@[simp, grind =]
theorem cutRestrictFlow_apply (C : ProperCut V) (x : TauCeti.Assignment Q ℝ)
    {u v : V} (e : CutDeletedHom Q C u v) :
    cutRestrictFlow C x e = x e.1 :=
  (rfl)

/-- Extension of a residual flow `x'` on `CutDeletedHom Q C` back to `Q`, placing `r * lam e`
on all arcs crossing `C`. -/
def extendCutFlow (lam : TauCeti.Assignment Q ℝ) (r : ℝ) (C : ProperCut V)
    (x' : TauCeti.Assignment (CutDeletedHom Q C) ℝ) : TauCeti.Assignment Q ℝ :=
  fun u v e ↦ if h : u ∈ C.left ∧ v ∈ C.right then r * lam e else x' ⟨e, h⟩

theorem extendCutFlow_def (lam : TauCeti.Assignment Q ℝ) (r : ℝ) (C : ProperCut V)
    (x' : TauCeti.Assignment (CutDeletedHom Q C) ℝ) :
    extendCutFlow lam r C x' =
      fun u v e ↦ if h : u ∈ C.left ∧ v ∈ C.right then r * lam e else x' ⟨e, h⟩ :=
  (rfl)

theorem extendCutFlow_apply_mem (lam : TauCeti.Assignment Q ℝ) (r : ℝ) (C : ProperCut V)
    (x' : TauCeti.Assignment (CutDeletedHom Q C) ℝ) {u v : V} (e : Q u v)
    (hu : u ∈ C.left) (hv : v ∈ C.right) :
    extendCutFlow lam r C x' e = r * lam e := by
  dsimp only [extendCutFlow]
  split_ifs with h
  · rfl
  · exact (h ⟨hu, hv⟩).elim

theorem extendCutFlow_apply_not_mem (lam : TauCeti.Assignment Q ℝ) (r : ℝ) (C : ProperCut V)
    (x' : TauCeti.Assignment (CutDeletedHom Q C) ℝ) {u v : V} (e : Q u v)
    (h : ¬ (u ∈ C.left ∧ v ∈ C.right)) :
    extendCutFlow lam r C x' e = x' (⟨e, h⟩ : CutDeletedHom Q C u v) := by
  dsimp only [extendCutFlow]
  split_ifs
  rfl

theorem extendCutFlow_cutRestrictFlow_eq (lam : TauCeti.Assignment Q ℝ) (r : ℝ)
    (C : ProperCut V) {x : TauCeti.Assignment Q ℝ}
    (hx : ∀ {u v} (e : Q u v), u ∈ C.left → v ∈ C.right → x e = r * lam e) :
    extendCutFlow lam r C (cutRestrictFlow C x) = x := by
  funext u v e
  by_cases h : u ∈ C.left ∧ v ∈ C.right
  · rw [extendCutFlow_apply_mem lam r C _ e h.1 h.2, hx e h.1 h.2]
  · rw [extendCutFlow_apply_not_mem lam r C _ e h]
    exact cutRestrictFlow_apply C x ⟨e, h⟩

variable [∀ u v, Fintype (Q u v)]

/-- Residual vertex demand `d^1` after fixing flow `r * lam` on all arcs of cut `C`. -/
def reducedDemand (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) (r : ℝ) (C : ProperCut V) :
    V → ℝ :=
  fun v ↦ d v + TauCeti.excessAt (cutFixFlow lam r C) v

theorem reducedDemand_def (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) (r : ℝ) (C : ProperCut V)
    (v : V) :
    reducedDemand d lam r C v = d v + TauCeti.excessAt (cutFixFlow lam r C) v :=
  (rfl)

theorem sum_reducedDemand_eq (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) (r : ℝ)
    (C : ProperCut V) :
    ∑ v, reducedDemand d lam r C v = ∑ v, d v := by
  simp only [reducedDemand_def, Finset.sum_add_distrib, TauCeti.sum_excessAt, add_zero]

theorem sum_reducedDemand_eq_zero {d : V → ℝ} (hd : ∑ v, d v = 0)
    (lam : TauCeti.Assignment Q ℝ) (r : ℝ) (C : ProperCut V) :
    ∑ v, reducedDemand d lam r C v = 0 := by
  rw [sum_reducedDemand_eq, hd]

/-- Reduced transshipment problem `(G^1, d^1, λ^1)` after deleting the arcs of cut `C` with
flow fixed at ratio `r`. -/
def reducedProblem (P : TransshipmentProblem V Q) (r : ℝ) (C : ProperCut V) :
    TransshipmentProblem V (CutDeletedHom Q C) where
  demand := reducedDemand P.demand P.cap r C
  cap := reducedCap P.cap C
  sum_demand_eq_zero := sum_reducedDemand_eq_zero P.sum_demand_eq_zero P.cap r C
  cap_pos e := P.cap_pos e.1

@[simp]
theorem reducedProblem_demand (P : TransshipmentProblem V Q) (r : ℝ) (C : ProperCut V) :
    (reducedProblem P r C).demand = reducedDemand P.demand P.cap r C :=
  (rfl)

@[simp]
theorem reducedProblem_cap (P : TransshipmentProblem V Q) (r : ℝ) (C : ProperCut V) :
    (reducedProblem P r C).cap = reducedCap P.cap C :=
  (rfl)

private theorem sum_extendZero_eq (C : ProperCut V)
    (x' : TauCeti.Assignment (CutDeletedHom Q C) ℝ) (a b : V) :
    (∑ e : Q a b, if h : a ∈ C.left ∧ b ∈ C.right then (0 : ℝ) else x' ⟨e, h⟩) =
      ∑ e : CutDeletedHom Q C a b, x' e := by
  by_cases h : a ∈ C.left ∧ b ∈ C.right
  · have : IsEmpty (CutDeletedHom Q C a b) := ⟨fun e ↦ e.2 h⟩
    have hL :
        (∑ _e : Q a b, if h' : a ∈ C.left ∧ b ∈ C.right then (0 : ℝ) else x' ⟨_e, h'⟩) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by split_ifs; rfl
    have hR : (∑ e : CutDeletedHom Q C a b, x' e) = 0 :=
      Fintype.sum_empty (f := fun e : CutDeletedHom Q C a b ↦ x' e)
    rw [hL, hR]
  · have hL :
        (∑ e : Q a b, if h' : a ∈ C.left ∧ b ∈ C.right then (0 : ℝ) else x' ⟨e, h'⟩) =
          ∑ e : Q a b, x' ⟨e, h⟩ :=
      Finset.sum_congr rfl fun e _ ↦ by split_ifs; rfl
    rw [hL]
    let eqv : Q a b ≃ CutDeletedHom Q C a b :=
      { toFun := fun e ↦ ⟨e, h⟩
        invFun := fun e ↦ e.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.sum_equiv eqv _ _ fun _ ↦ rfl

theorem excessAt_extendCutFlow (lam : TauCeti.Assignment Q ℝ) (r : ℝ) (C : ProperCut V)
    (x' : TauCeti.Assignment (CutDeletedHom Q C) ℝ) (v : V) :
    TauCeti.excessAt (extendCutFlow lam r C x') v =
      TauCeti.excessAt (cutFixFlow lam r C) v + TauCeti.excessAt x' v := by
  let zext : TauCeti.Assignment Q ℝ :=
    fun a b e ↦ if h : a ∈ C.left ∧ b ∈ C.right then 0 else x' ⟨e, h⟩
  have hsum : extendCutFlow lam r C x' = cutFixFlow lam r C + zext := by
    funext a b e
    dsimp only [extendCutFlow, cutFixFlow, zext, Pi.add_apply]
    by_cases h : a ∈ C.left ∧ b ∈ C.right
    · split_ifs; ring
    · split_ifs; ring
  rw [hsum, TauCeti.excessAt_add]
  congr 1
  simp only [TauCeti.excessAt_def, zext, sum_extendZero_eq]

theorem cutRestrictFlow_isWeaklyFeasible {d : V → ℝ} {lam x : TauCeti.Assignment Q ℝ}
    {r : ℝ} {C : ProperCut V} (hx : IsWeaklyFeasible d x)
    (hC : ∀ {u v} (e : Q u v), u ∈ C.left → v ∈ C.right → x e = r * lam e) :
    IsWeaklyFeasible (reducedDemand d lam r C) (cutRestrictFlow C x) := by
  refine (isWeaklyFeasible_iff _ _).2 ⟨fun _ _ e ↦ hx.nonneg _ _ e.1, fun v ↦ ?_⟩
  have h1 : extendCutFlow lam r C (cutRestrictFlow C x) = x :=
    extendCutFlow_cutRestrictFlow_eq lam r C hC
  have h2 := excessAt_extendCutFlow lam r C (cutRestrictFlow C x) v
  rw [h1, hx.excessAt_eq v] at h2
  rw [reducedDemand_def]
  linarith

theorem extendCutFlow_isWeaklyFeasible {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ}
    {r : ℝ} (hr : 0 ≤ r) (hlam : ∀ {u v} (e : Q u v), 0 ≤ lam e) {C : ProperCut V}
    {x' : TauCeti.Assignment (CutDeletedHom Q C) ℝ}
    (hx' : IsWeaklyFeasible (reducedDemand d lam r C) x') :
    IsWeaklyFeasible d (extendCutFlow lam r C x') := by
  refine (isWeaklyFeasible_iff _ _).2 ⟨fun u v e ↦ ?_, fun v ↦ ?_⟩
  · by_cases h : u ∈ C.left ∧ v ∈ C.right
    · rw [extendCutFlow_apply_mem lam r C x' e h.1 h.2]
      exact mul_nonneg hr (hlam e)
    · rw [extendCutFlow_apply_not_mem lam r C x' e h]
      exact hx'.nonneg u v ⟨e, h⟩
  · rw [excessAt_extendCutFlow, hx'.excessAt_eq v, reducedDemand_def]
    ring

private theorem cutFlow_cutRestrictFlow_eq_of_eq (C C' : ProperCut V)
    {lam x : TauCeti.Assignment Q ℝ} {c : ℝ}
    (hC' : ∀ {u v} (e : Q u v), u ∈ C'.left → v ∈ C'.right → x e = c * lam e) :
    cutFlow (cutRestrictFlow C x) C' = c * cutCapacity (reducedCap lam C) C' := by
  simp only [cutFlow_def, cutCapacity_def, TauCeti.arrowSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦
    Finset.sum_congr rfl fun e _ ↦ ?_
  rw [cutRestrictFlow_apply, reducedCap_apply, hC' e.1 hu hv]

private theorem cutFlow_cutRestrictFlow_le (C C' : ProperCut V)
    {x : TauCeti.Assignment Q ℝ} (hx : 0 ≤ x) :
    cutFlow (cutRestrictFlow C x) C' ≤ cutFlow x C' := by
  simp only [cutFlow_def, TauCeti.arrowSum_def]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  by_cases h : u ∈ C.left ∧ v ∈ C.right
  · have : IsEmpty (CutDeletedHom Q C u v) := ⟨fun e ↦ e.2 h⟩
    rw [Finset.sum_eq_zero (fun e _ ↦ (IsEmpty.false e).elim)]
    exact Finset.sum_nonneg fun e _ ↦ hx u v e
  · let eqv : CutDeletedHom Q C u v ≃ Q u v :=
      { toFun := fun e ↦ e.1
        invFun := fun e ↦ ⟨e, h⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact le_of_eq (Fintype.sum_equiv eqv _ _ fun _ ↦ rfl)

/-- Fixing a critical cut at `r^0 = maxCutRatio d lam` and deleting its arcs preserves weak
solvability. -/
theorem reduced_exists_isWeaklyFeasible {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hno : ∀ C' : ProperCut V, ¬ IsFatalCut d lam C')
    {C : ProperCut V} (hC : IsCriticalCut d lam C) :
    ∃ x' : TauCeti.Assignment (CutDeletedHom Q C) ℝ,
      IsWeaklyFeasible (reducedDemand d lam (maxCutRatio d lam) C) x' := by
  obtain ⟨x, hx_min, hx_eq⟩ := exists_isMinmaxFlow hd hlam hno
  refine ⟨cutRestrictFlow C x, cutRestrictFlow_isWeaklyFeasible hx_min.isWeaklyFeasible ?_⟩
  intro u v e hu hv
  rw [← hx_eq]
  exact proposition_4_3_uniform_load_critical_cut hlam hx_min hC hu hv e

/-- Fixing a critical cut at `r^0` and deleting its arcs preserves absence of fatal cuts. -/
theorem reduced_no_fatal_cut {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hno : ∀ C' : ProperCut V, ¬ IsFatalCut d lam C')
    {C : ProperCut V} (hC : IsCriticalCut d lam C) :
    ∀ C' : ProperCut V,
      ¬ IsFatalCut (reducedDemand d lam (maxCutRatio d lam) C) (reducedCap lam C) C' :=
  (weakly_solvable_iff_no_fatal_cut
    (sum_reducedDemand_eq_zero hd lam (maxCutRatio d lam) C)
    (reducedCap_pos hlam C)).1
    (reduced_exists_isWeaklyFeasible hd hlam hno hC)

/-- Under balanced demands, strictly positive capacities, and absence of fatal cuts, fixing flow
at `maxCutRatio d lam` on a critical cut `C` and deleting its forward arcs yields a reduced
network whose maximum cut ratio does not exceed `maxCutRatio d lam`, with equality whenever
another critical cut `C'` possesses an arc not crossing `C` from `C.left` to `C.right`. -/
theorem proposition_4_4_critical_ratio_monotone {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hno : ∀ C' : ProperCut V, ¬ IsFatalCut d lam C')
    {C : ProperCut V} (hC : IsCriticalCut d lam C) :
    maxCutRatio (reducedDemand d lam (maxCutRatio d lam) C) (reducedCap lam C) ≤
        maxCutRatio d lam ∧
      (∀ C' : ProperCut V, IsCriticalCut d lam C' →
        (∃ u ∈ C'.left, ∃ v ∈ C'.right, Nonempty (Q u v) ∧ ¬ (u ∈ C.left ∧ v ∈ C.right)) →
        maxCutRatio (reducedDemand d lam (maxCutRatio d lam) C) (reducedCap lam C) =
          maxCutRatio d lam) := by
  let r0 : ℝ := maxCutRatio d lam
  let d1 : V → ℝ := reducedDemand d lam r0 C
  let lam1 : TauCeti.Assignment (CutDeletedHom Q C) ℝ := reducedCap lam C
  have hd1 : ∑ v, d1 v = 0 := sum_reducedDemand_eq_zero hd lam r0 C
  have hlam1 : ∀ {u v} (e : CutDeletedHom Q C u v), 0 < lam1 e := reducedCap_pos hlam C
  have hno1 : ∀ C' : ProperCut V, ¬ IsFatalCut d1 lam1 C' :=
    reduced_no_fatal_cut hd hlam hno hC
  have hr0_nn : 0 ≤ r0 := maxCutRatio_nonneg_of_no_fatal_cut hd hlam hno
  obtain ⟨x, hx_min, hx_eq⟩ := exists_isMinmaxFlow hd hlam hno
  have hx_load : ∀ {u v} (e : Q u v), u ∈ C.left → v ∈ C.right → x e = r0 * lam e := by
    intro u v e hu hv
    dsimp only [r0]
    rw [← hx_eq]
    exact proposition_4_3_uniform_load_critical_cut hlam hx_min hC hu hv e
  let x1 : TauCeti.Assignment (CutDeletedHom Q C) ℝ := cutRestrictFlow C x
  have hx1_w : IsWeaklyFeasible d1 x1 :=
    cutRestrictFlow_isWeaklyFeasible hx_min.isWeaklyFeasible hx_load
  have hle : maxCutRatio d1 lam1 ≤ r0 := by
    rw [← feasible_scaled_iff_maxCutRatio_le hd1 hlam1 hno1 hr0_nn]
    refine ⟨x1, (isFeasible_iff _ _ _).2 ⟨hx1_w, fun u v e ↦ ?_⟩⟩
    dsimp only [x1, lam1, r0]
    rw [cutRestrictFlow_apply, reducedCap_apply, ← hx_eq]
    exact apply_le_maxFlowRatio_mul (lam := lam) (x := x) hlam e.1
  refine ⟨hle, fun C' hC' hdiff ↦ le_antisymm hle ?_⟩
  obtain ⟨u, hu, v, hv, ⟨e⟩, hnot⟩ := hdiff
  have hcap1_pos : 0 < cutCapacity lam1 C' :=
    (cutCapacity_pos_iff hlam1 C').2 ⟨u, hu, v, hv, ⟨⟨e, hnot⟩⟩⟩
  have hdef1 : cutDeficiency d1 C' = r0 * cutCapacity lam1 C' := by
    have hcons := cutFlow_sub_flip_eq_cutDeficiency hx1_w C'
    have hfwd : cutFlow x1 C' = r0 * cutCapacity lam1 C' := by
      refine cutFlow_cutRestrictFlow_eq_of_eq C C' fun {a b} e' ha hb ↦ ?_
      dsimp only [r0]
      rw [← hx_eq]
      exact proposition_4_3_uniform_load_critical_cut hlam hx_min hC' ha hb e'
    have hback0 : cutFlow x1 C'.flip = 0 := by
      have hnonneg : 0 ≤ cutFlow x1 C'.flip := cutFlow_nonneg hx1_w.nonneg C'.flip
      have hle_x : cutFlow x1 C'.flip ≤ cutFlow x C'.flip :=
        cutFlow_cutRestrictFlow_le C C'.flip hx_min.isWeaklyFeasible.nonneg
      have h0 : cutFlow x C'.flip = 0 :=
        cutFlow_flip_eq_zero_of_isMinmaxFlow_of_isCriticalCut hlam hx_min hC'
      linarith
    linarith
  have hratio : cutRatio d1 lam1 C' = r0 := by
    rw [cutRatio_def d1 lam1 C', hdef1, mul_div_cancel_right₀ _ hcap1_pos.ne']
  change r0 ≤ maxCutRatio d1 lam1
  rw [← hratio]
  exact cutRatio_le_maxCutRatio d1 lam1 hcap1_pos

/-- For any transshipment problem `P` without fatal cuts and any critical cut `C`, the reduced
problem `P1 = reducedProblem P (minmaxRatio P.demand P.cap) C` has no fatal cut and satisfies
`minmaxRatio P1.demand P1.cap ≤ minmaxRatio P.demand P.cap`, with equality whenever another
critical cut `C'` possesses an arc not crossing `C` from `C.left` to `C.right`. -/
theorem TransshipmentProblem.minmaxRatio_reducedProblem_le (P : TransshipmentProblem V Q)
    (hno : ∀ C' : ProperCut V, ¬ IsFatalCut P.demand P.cap C')
    {C : ProperCut V} (hC : IsCriticalCut P.demand P.cap C) :
    let r0 := minmaxRatio P.demand P.cap
    let P1 := reducedProblem P r0 C
    (∀ C' : ProperCut V, ¬ IsFatalCut P1.demand P1.cap C') ∧
      minmaxRatio P1.demand P1.cap ≤ r0 ∧
      (∀ C' : ProperCut V, IsCriticalCut P.demand P.cap C' →
        (∃ u ∈ C'.left, ∃ v ∈ C'.right, Nonempty (Q u v) ∧ ¬ (u ∈ C.left ∧ v ∈ C.right)) →
        minmaxRatio P1.demand P1.cap = r0) := by
  intro r0 P1
  have hr0 : r0 = maxCutRatio P.demand P.cap :=
    minmaxRatio_eq_maxCutRatio_of_no_fatal_cut P.sum_demand_eq_zero P.cap_pos hno
  have hP1_no : ∀ C' : ProperCut V, ¬ IsFatalCut P1.demand P1.cap C' := by
    simpa only [P1, reducedProblem_demand, reducedProblem_cap, hr0] using
      reduced_no_fatal_cut P.sum_demand_eq_zero P.cap_pos hno hC
  have hr1 : minmaxRatio P1.demand P1.cap = maxCutRatio P1.demand P1.cap :=
    minmaxRatio_eq_maxCutRatio_of_no_fatal_cut P1.sum_demand_eq_zero P1.cap_pos hP1_no
  have hmon := proposition_4_4_critical_ratio_monotone P.sum_demand_eq_zero P.cap_pos hno hC
  refine ⟨hP1_no, ?_, ?_⟩
  · rw [hr1, hr0]
    simpa only [P1, reducedProblem_demand, reducedProblem_cap, hr0] using hmon.1
  · intro C' hC' hdiff
    rw [hr1, hr0]
    simpa only [P1, reducedProblem_demand, reducedProblem_cap, hr0] using hmon.2 C' hC' hdiff

end CutReduction

/-! ### Arrow-family equivalence transport -/

section ArrowTransport

section BasicTransport

variable {V : Type*} {Q₁ Q₂ : V → V → Type*}

/-- Pull back a flow assignment on `Q₂` along an arrow-family equivalence `τ`. -/
def pullbackFlow (τ : ∀ u v, Q₁ u v ≃ Q₂ u v) (x : TauCeti.Assignment Q₂ ℝ) :
    TauCeti.Assignment Q₁ ℝ :=
  fun u v e ↦ x (τ u v e)

theorem pullbackFlow_def (τ : ∀ u v, Q₁ u v ≃ Q₂ u v) (x : TauCeti.Assignment Q₂ ℝ) :
    pullbackFlow τ x = fun u v e ↦ x (τ u v e) :=
  (rfl)

@[simp, grind =]
theorem pullbackFlow_apply (τ : ∀ u v, Q₁ u v ≃ Q₂ u v) (x : TauCeti.Assignment Q₂ ℝ)
    {u v : V} (e : Q₁ u v) :
    pullbackFlow τ x e = x (τ u v e) :=
  (rfl)

/-- Equivalence on `Arrow` induced by pointwise arrow equivalences `τ`. -/
def arrowEquiv (τ : ∀ u v, Q₁ u v ≃ Q₂ u v) : Arrow Q₁ ≃ Arrow Q₂ :=
  Equiv.sigmaCongrRight fun u ↦ Equiv.sigmaCongrRight fun v ↦ τ u v

@[simp]
theorem arrowEquiv_apply (τ : ∀ u v, Q₁ u v ≃ Q₂ u v) (a : Arrow Q₁) :
    arrowEquiv τ a = ⟨a.1, a.2.1, τ a.1 a.2.1 a.2.2⟩ :=
  (rfl)

@[simp]
theorem arrowEquiv_symm_apply (τ : ∀ u v, Q₁ u v ≃ Q₂ u v) (b : Arrow Q₂) :
    (arrowEquiv τ).symm b = ⟨b.1, b.2.1, (τ b.1 b.2.1).symm b.2.2⟩ :=
  (rfl)

theorem flowToVec_pullbackFlow (τ : ∀ u v, Q₁ u v ≃ Q₂ u v) (x : TauCeti.Assignment Q₂ ℝ) :
    flowToVec (pullbackFlow τ x) = flowToVec x ∘ arrowEquiv τ := by
  funext ⟨u, v, e⟩
  rw [flowToVec_apply, pullbackFlow_apply, Function.comp_apply, arrowEquiv_apply, flowToVec_apply]

theorem hasNonLoopArc_pullbackFlow (τ : ∀ u v, Q₁ u v ≃ Q₂ u v) :
    HasNonLoopArc Q₁ ↔ HasNonLoopArc Q₂ := by
  simp only [hasNonLoopArc_iff]
  exact exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ (τ u v).nonempty_congr

end BasicTransport

variable {V : Type*} {Q₁ Q₂ : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q₁ u v)]
  [∀ u v, Fintype (Q₂ u v)]

theorem excessAt_pullbackFlow (τ : ∀ u v, Q₁ u v ≃ Q₂ u v) (x : TauCeti.Assignment Q₂ ℝ)
    (v : V) :
    TauCeti.excessAt (pullbackFlow τ x) v = TauCeti.excessAt x v :=
  TauCeti.excessAt_comp_equiv (Equiv.refl V) τ x v

theorem isWeaklyFeasible_pullbackFlow (τ : ∀ u v, Q₁ u v ≃ Q₂ u v)
    (d : V → ℝ) (x : TauCeti.Assignment Q₂ ℝ) :
    IsWeaklyFeasible d (pullbackFlow τ x) ↔ IsWeaklyFeasible d x := by
  simp only [isWeaklyFeasible_iff, excessAt_pullbackFlow]
  constructor
  · rintro ⟨hnn, hex⟩
    refine ⟨fun u v e ↦ ?_, hex⟩
    have h := hnn u v ((τ u v).symm e)
    simp only [Pi.zero_apply, pullbackFlow_apply, Equiv.apply_symm_apply] at h
    exact h
  · rintro ⟨hnn, hex⟩
    exact ⟨fun u v e ↦ hnn u v (τ u v e), hex⟩

theorem cutCapacity_pullbackFlow [DecidableEq V] (τ : ∀ u v, Q₁ u v ≃ Q₂ u v)
    (lam : TauCeti.Assignment Q₂ ℝ) (C : ProperCut V) :
    cutCapacity (pullbackFlow τ lam) C = cutCapacity lam C := by
  simp only [cutCapacity_def, TauCeti.arrowSum_def]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  exact Fintype.sum_equiv (τ u v) _ _ fun _ ↦ rfl

theorem cutRatio_pullbackFlow [DecidableEq V] (τ : ∀ u v, Q₁ u v ≃ Q₂ u v)
    (d : V → ℝ) (lam : TauCeti.Assignment Q₂ ℝ) (C : ProperCut V) :
    cutRatio d (pullbackFlow τ lam) C = cutRatio d lam C := by
  simp only [cutRatio_def, cutCapacity_pullbackFlow]

theorem isFatalCut_pullbackFlow [DecidableEq V] (τ : ∀ u v, Q₁ u v ≃ Q₂ u v)
    (d : V → ℝ) (lam : TauCeti.Assignment Q₂ ℝ) (C : ProperCut V) :
    IsFatalCut d (pullbackFlow τ lam) C ↔ IsFatalCut d lam C := by
  simp only [isFatalCut_iff, cutCapacity_pullbackFlow]

theorem posCapCuts_pullbackFlow [DecidableEq V] (τ : ∀ u v, Q₁ u v ≃ Q₂ u v)
    (lam : TauCeti.Assignment Q₂ ℝ) :
    posCapCuts (pullbackFlow τ lam) = posCapCuts lam := by
  ext C
  simp [cutCapacity_pullbackFlow]

theorem maxCutRatio_pullbackFlow [DecidableEq V] (τ : ∀ u v, Q₁ u v ≃ Q₂ u v)
    (d : V → ℝ) (lam : TauCeti.Assignment Q₂ ℝ) :
    maxCutRatio d (pullbackFlow τ lam) = maxCutRatio d lam := by
  have hratio : cutRatio d (pullbackFlow τ lam) = cutRatio d lam :=
    funext fun C ↦ cutRatio_pullbackFlow τ d lam C
  by_cases hS : (posCapCuts lam).Nonempty
  · have hS1 : (posCapCuts (pullbackFlow τ lam)).Nonempty := by
      rwa [posCapCuts_pullbackFlow]
    rw [maxCutRatio_def, maxCutRatio_def, dite_eq_left hS1, dite_eq_left hS]
    simp only [posCapCuts_pullbackFlow, hratio]
  · have hS1 : ¬ (posCapCuts (pullbackFlow τ lam)).Nonempty := by
      rwa [posCapCuts_pullbackFlow]
    rw [maxCutRatio_def, maxCutRatio_def, dite_eq_right hS1, dite_eq_right hS]

theorem maxFlowRatio_pullbackFlow (τ : ∀ u v, Q₁ u v ≃ Q₂ u v)
    (lam x : TauCeti.Assignment Q₂ ℝ) :
    maxFlowRatio (pullbackFlow τ lam) (pullbackFlow τ x) = maxFlowRatio lam x := by
  by_cases h : Nonempty (Arrow Q₂)
  · have h₁ : Nonempty (Arrow Q₁) := ⟨(arrowEquiv τ).symm (Classical.arbitrary _)⟩
    rw [@maxFlowRatio_eq_sup' _ _ _ _ h₁, @maxFlowRatio_eq_sup' _ _ _ _ h]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro a _
      have heq : Optimization.ratioVec (flowToVec (pullbackFlow τ lam))
          (flowToVec (pullbackFlow τ x)) a =
          Optimization.ratioVec (flowToVec lam) (flowToVec x) (arrowEquiv τ a) := by
        simp [Optimization.ratioVec_apply, flowToVec_pullbackFlow]
      rw [heq]
      exact Finset.le_sup' (Optimization.ratioVec (flowToVec lam) (flowToVec x))
        (Finset.mem_univ (arrowEquiv τ a))
    · rw [Finset.sup'_le_iff]
      intro b _
      have hle := Finset.le_sup'
        (Optimization.ratioVec (flowToVec (pullbackFlow τ lam)) (flowToVec (pullbackFlow τ x)))
        (Finset.mem_univ ((arrowEquiv τ).symm b))
      have heq : Optimization.ratioVec (flowToVec (pullbackFlow τ lam))
          (flowToVec (pullbackFlow τ x)) ((arrowEquiv τ).symm b) =
          Optimization.ratioVec (flowToVec lam) (flowToVec x) b := by
        simp [Optimization.ratioVec_apply, flowToVec_pullbackFlow]
      rwa [heq] at hle
  · have h₂ : IsEmpty (Arrow Q₂) := not_nonempty_iff.1 h
    have h₁ : IsEmpty (Arrow Q₁) := (arrowEquiv τ).isEmpty
    rw [@maxFlowRatio_of_isEmpty _ _ _ _ h₁, @maxFlowRatio_of_isEmpty _ _ _ _ h₂]

end ArrowTransport

end Papers.arxiv_2011_05481
