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

public import PaperLib.Optimization.Multiobjective.LexminOrder
public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2011_05481.WeakSolvability

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minmax Flows, Critical Cuts, and Parametric Feasibility

This module formalizes the parametric feasibility criterion and minimax cut-ratio duality from
Sections 2 and 4 of Vladimir Gurvich, *Balanced flows for transshipment problems*
(`arXiv:2011.05481v1`).

## Main declarations

* `Papers.arxiv_2011_05481.HasNonLoopArc`: existence of a non-loop directed arc, equivalent to
  the existence of a positive-capacity proper cut under positive capacities.
* `Papers.arxiv_2011_05481.maxFlowRatio`, `Papers.arxiv_2011_05481.minmaxRatio`, and
  `Papers.arxiv_2011_05481.isMinmaxFlow`: maximum edge utilization ratio `max (x_e / λ_e)`,
  the minmax ratio `r^0 = min_{x} max_e (x_e / λ_e)` of eq. (4), and minmax flows attaining `r^0`.
* `Papers.arxiv_2011_05481.posCapCuts`, `Papers.arxiv_2011_05481.maxCutRatio`, and
  `Papers.arxiv_2011_05481.IsCriticalCut`: positive-capacity proper cuts, maximum cut ratio
  `max_C (d_C / λ_C)` over them, and critical cuts attaining it.
* `Papers.arxiv_2011_05481.feasible_scaled_iff_maxCutRatio_le`,
  `Papers.arxiv_2011_05481.corollary_4_1_solvable_scaled_iff_minmaxRatio_le`,
  `Papers.arxiv_2011_05481.corollary_4_1_feasible_scaled_iff`,
  `Papers.arxiv_2011_05481.minmaxRatio_eq_maxCutRatio_of_no_fatal_cut`,
  `Papers.arxiv_2011_05481.corollary_4_2_criticalCut_eq_minmaxRatio`: parametric feasibility
  (`(G, d, z λ)` solvable iff `z ≥ r^0`), minimax duality `r^0 = max_C r_C`, and strict
  deficiency of every critical cut under `(r^0 - ε) λ` (`ε > 0`).

## Source correspondence

* Section 2 (Cuts, Balanced flows) of `arXiv:2011.05481v1`:
  `isMinmaxFlow.isFeasible_of_exists_isFeasible`,
  `IsCriticalCut.isDeficientCut_of_exists_isDeficientCut`,
  `IsCriticalCut.cutDeficiency_pos_of_ne_zero`.
* Section 4 (Minmax ratio and flows, Critical cuts) of `arXiv:2011.05481v1`: eq. (4)
  (`minmaxRatio`), Corollary 2 (`corollary_4_1_solvable_scaled_iff_minmaxRatio_le`,
  `corollary_4_1_feasible_scaled_iff`), Corollary 3 (`corollary_4_2_criticalCut_eq_minmaxRatio`,
  `corollary_4_2_criticalCut_ratio_eq_minmaxRatio`), and perturbation to `(r^0 - ε) λ`
  (`isDeficientCut_sub_eps_of_isCriticalCut`).
-/

public section

namespace Papers.arxiv_2011_05481

open Finset

/-! ### Non-loop arcs and degenerate demand vanishing -/

section NonLoop

variable {V : Type*} {Q : V → V → Type*}

/-- Predicate stating that a directed arrow family `Q` has at least one non-loop arc `(u, v)`
with `u ≠ v`. -/
def HasNonLoopArc (Q : V → V → Type*) : Prop :=
  ∃ u v : V, u ≠ v ∧ Nonempty (Q u v)

theorem hasNonLoopArc_def (Q : V → V → Type*) :
    HasNonLoopArc Q = (∃ u v : V, u ≠ v ∧ Nonempty (Q u v)) :=
  (rfl)

theorem hasNonLoopArc_iff (Q : V → V → Type*) :
    HasNonLoopArc Q ↔ ∃ u v : V, u ≠ v ∧ Nonempty (Q u v) :=
  Iff.rfl

variable [Fintype V] [∀ u v, Fintype (Q u v)]

/-- Under strictly positive capacities, a proper cut of positive capacity exists if and only if
the network has a non-loop arc. -/
theorem exists_cutCapacity_pos_iff [DecidableEq V] {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) :
    (∃ C : ProperCut V, 0 < cutCapacity lam C) ↔ HasNonLoopArc Q := by
  rw [hasNonLoopArc_iff]
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨u, hu, v, hv, he⟩ := (cutCapacity_pos_iff hlam C).1 hC
    exact ⟨u, v, fun huv ↦ Finset.disjoint_left.1 C.disjoint_left_right hu (huv ▸ hv), he⟩
  · rintro ⟨u, v, huv, he⟩
    refine ⟨ProperCut.ofMemNotMem huv, (cutCapacity_pos_iff hlam _).2 ?_⟩
    refine ⟨u, by simp, v, ?_, he⟩
    rw [ProperCut.mem_right_iff, ProperCut.ofMemNotMem_left, Finset.mem_singleton]
    exact huv.symm

/-- When no non-loop arc exists, every proper cut has capacity zero. -/
theorem cutCapacity_eq_zero_of_not_hasNonLoopArc [DecidableEq V] {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) (hno : ¬ HasNonLoopArc Q) (C : ProperCut V) :
    cutCapacity lam C = 0 := by
  have hnonneg : 0 ≤ lam := fun _ _ e ↦ (hlam e).le
  have hle : ¬ 0 < cutCapacity lam C := fun h ↦ hno ((exists_cutCapacity_pos_iff hlam).1 ⟨C, h⟩)
  exact le_antisymm (not_lt.1 hle) (cutCapacity_nonneg hnonneg C)

/-- When no non-loop arc exists, every assignment has zero excess at every vertex because
self-loops contribute equally to incoming and outgoing sums. -/
theorem excessAt_eq_zero_of_not_hasNonLoopArc (hno : ¬ HasNonLoopArc Q)
    (x : TauCeti.Assignment Q ℝ) (v : V) :
    TauCeti.excessAt x v = 0 := by
  classical
  have hempty : ∀ {a b : V}, a ≠ b → IsEmpty (Q a b) := fun {a b} hab ↦
    ⟨fun e ↦ hno ((hasNonLoopArc_iff Q).2 ⟨a, b, hab, ⟨e⟩⟩)⟩
  have hin : (∑ w, ∑ e : Q w v, x e) = ∑ e : Q v v, x e :=
    Fintype.sum_eq_single v fun w hw ↦
      Finset.sum_eq_zero fun e _ ↦ (hempty hw).false e |>.elim
  have hout : (∑ w, ∑ e : Q v w, x e) = ∑ e : Q v v, x e :=
    Fintype.sum_eq_single v fun w hw ↦
      Finset.sum_eq_zero fun e _ ↦ (hempty hw.symm).false e |>.elim
  rw [TauCeti.excessAt_def, hin, hout, sub_self]

/-- On a network with no non-loop arcs, any weakly feasible demand vector is identically zero. -/
theorem demand_eq_zero_of_isWeaklyFeasible_of_not_hasNonLoopArc (hno : ¬ HasNonLoopArc Q)
    {d : V → ℝ} {x : TauCeti.Assignment Q ℝ} (hx : IsWeaklyFeasible d x) (v : V) :
    d v = 0 := by
  have h := hx.excessAt_eq v
  rw [excessAt_eq_zero_of_not_hasNonLoopArc hno x v] at h
  linarith

/-- On a network with no non-loop arcs, balanced demands having no fatal cut vanish everywhere. -/
theorem demand_eq_zero_of_no_fatal_cut_of_not_hasNonLoopArc [DecidableEq V]
    (hno : ¬ HasNonLoopArc Q) {d : V → ℝ} (hd : ∑ v, d v = 0) {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) (hfat : ∀ C : ProperCut V, ¬ IsFatalCut d lam C)
    (v : V) : d v = 0 := by
  obtain ⟨x, hx⟩ := (weakly_solvable_iff_no_fatal_cut hd hlam).2 hfat
  exact demand_eq_zero_of_isWeaklyFeasible_of_not_hasNonLoopArc hno hx v

end NonLoop

/-! ### Maximum flow ratio and minmax flows -/

section MinmaxFlow

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]

/-- The maximum edge ratio `max (x_e / lam_e)` over all directed arcs of `Q`, defaulting to `0`
when `Arrow Q` is empty. -/
noncomputable def maxFlowRatio (lam x : TauCeti.Assignment Q ℝ) : ℝ :=
  @dite ℝ (Nonempty (Arrow Q)) (Classical.propDecidable _)
    (fun h ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.2 h)
      (Optimization.ratioVec (flowToVec lam) (flowToVec x)))
    (fun _ ↦ 0)

theorem maxFlowRatio_def (lam x : TauCeti.Assignment Q ℝ) :
    maxFlowRatio lam x =
      @dite ℝ (Nonempty (Arrow Q)) (Classical.propDecidable _)
        (fun h ↦ Finset.univ.sup' (Finset.univ_nonempty_iff.2 h)
          (Optimization.ratioVec (flowToVec lam) (flowToVec x)))
        (fun _ ↦ 0) :=
  (rfl)

@[simp]
theorem maxFlowRatio_of_isEmpty [IsEmpty (Arrow Q)] (lam x : TauCeti.Assignment Q ℝ) :
    maxFlowRatio lam x = 0 := by
  have hne : ¬ Nonempty (Arrow Q) := not_nonempty_iff.2 ‹_›
  rw [maxFlowRatio_def, dite_eq_right hne]

theorem maxFlowRatio_eq_sup' [Nonempty (Arrow Q)] (lam x : TauCeti.Assignment Q ℝ) :
    maxFlowRatio lam x =
      Finset.univ.sup' Finset.univ_nonempty
        (Optimization.ratioVec (flowToVec lam) (flowToVec x)) := by
  rw [maxFlowRatio_def, dite_eq_left ‹Nonempty (Arrow Q)›]

@[simp]
theorem maxFlowRatio_zero (lam : TauCeti.Assignment Q ℝ) :
    maxFlowRatio lam 0 = 0 := by
  by_cases h : Nonempty (Arrow Q)
  · rw [@maxFlowRatio_eq_sup' _ _ _ _ h]
    have hconst : ∀ a : Arrow Q,
        Optimization.ratioVec (flowToVec lam)
          (flowToVec (0 : TauCeti.Assignment Q ℝ)) a = 0 := by
      rintro ⟨u, v, e⟩
      rw [Optimization.ratioVec_apply, flowToVec_apply, flowToVec_apply]
      change (0 : ℝ) / lam e = 0
      rw [zero_div]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro a _
      rw [hconst a]
    · obtain ⟨a⟩ := h
      exact (hconst a).symm.trans_le (Finset.le_sup' _ (Finset.mem_univ a))
  · have : IsEmpty (Arrow Q) := not_nonempty_iff.1 h
    exact maxFlowRatio_of_isEmpty lam 0

theorem ratio_le_maxFlowRatio (lam x : TauCeti.Assignment Q ℝ) {u v : V} (e : Q u v) :
    x e / lam e ≤ maxFlowRatio lam x := by
  have hne : Nonempty (Arrow Q) := ⟨⟨u, v, e⟩⟩
  rw [@maxFlowRatio_eq_sup' _ _ _ _ hne]
  have hle := Finset.le_sup' (Optimization.ratioVec (flowToVec lam) (flowToVec x))
    (Finset.mem_univ (⟨u, v, e⟩ : Arrow Q))
  rw [Optimization.ratioVec_apply, flowToVec_apply, flowToVec_apply] at hle
  exact hle

theorem apply_le_maxFlowRatio_mul {lam x : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) {u v : V} (e : Q u v) :
    x e ≤ maxFlowRatio lam x * lam e :=
  (div_le_iff₀ (hlam e)).1 (ratio_le_maxFlowRatio lam x e)

theorem maxFlowRatio_nonneg {lam x : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) (hx : 0 ≤ x) :
    0 ≤ maxFlowRatio lam x := by
  by_cases hne : Nonempty (Arrow Q)
  · obtain ⟨⟨u, v, e⟩⟩ := hne
    exact (div_nonneg (hx u v e) (hlam e).le).trans (ratio_le_maxFlowRatio lam x e)
  · have : IsEmpty (Arrow Q) := not_nonempty_iff.1 hne
    rw [maxFlowRatio_of_isEmpty]

theorem maxFlowRatio_le_iff_of_nonempty [Nonempty (Arrow Q)] {lam x : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) (z : ℝ) :
    maxFlowRatio lam x ≤ z ↔ ∀ {u v} (e : Q u v), x e ≤ z * lam e := by
  rw [maxFlowRatio_eq_sup', Finset.sup'_le_iff]
  constructor
  · intro h u v e
    have hle := h ⟨u, v, e⟩ (Finset.mem_univ _)
    rw [Optimization.ratioVec_apply, flowToVec_apply, flowToVec_apply] at hle
    exact (div_le_iff₀ (hlam e)).1 hle
  · intro h ⟨u, v, e⟩ _
    rw [Optimization.ratioVec_apply, flowToVec_apply, flowToVec_apply]
    exact (div_le_iff₀ (hlam e)).2 (h e)

theorem maxFlowRatio_le_iff_of_nonneg {lam x : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) {z : ℝ} (hz : 0 ≤ z) :
    maxFlowRatio lam x ≤ z ↔ ∀ {u v} (e : Q u v), x e ≤ z * lam e := by
  by_cases hne : Nonempty (Arrow Q)
  · exact @maxFlowRatio_le_iff_of_nonempty _ _ _ _ hne lam x hlam z
  · have : IsEmpty (Arrow Q) := not_nonempty_iff.1 hne
    simp only [maxFlowRatio_of_isEmpty, hz, true_iff]
    intro u v e
    exact (IsEmpty.false (⟨u, v, e⟩ : Arrow Q)).elim

theorem exists_eq_maxFlowRatio [Nonempty (Arrow Q)] (lam x : TauCeti.Assignment Q ℝ) :
    ∃ (u v : V) (e : Q u v), x e / lam e = maxFlowRatio lam x := by
  obtain ⟨⟨u, v, e⟩, -, he⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (Arrow Q)).Nonempty)
    (Optimization.ratioVec (flowToVec lam) (flowToVec x))
  refine ⟨u, v, e, ?_⟩
  rw [maxFlowRatio_eq_sup', he, Optimization.ratioVec_apply, flowToVec_apply, flowToVec_apply]

theorem isFeasible_scaled_iff {d : V → ℝ} {lam x : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) {z : ℝ} (hz : 0 ≤ z) :
    IsFeasible d (fun u v (e : Q u v) ↦ z * lam e) x ↔
      IsWeaklyFeasible d x ∧ maxFlowRatio lam x ≤ z := by
  rw [isFeasible_iff, and_congr_right_iff]
  intro _
  exact (maxFlowRatio_le_iff_of_nonneg hlam hz).symm

theorem isFeasible_scaled_iff_of_nonempty [Nonempty (Arrow Q)]
    {d : V → ℝ} {lam x : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) (z : ℝ) :
    IsFeasible d (fun u v (e : Q u v) ↦ z * lam e) x ↔
      IsWeaklyFeasible d x ∧ maxFlowRatio lam x ≤ z := by
  rw [isFeasible_iff, and_congr_right_iff]
  intro _
  exact (maxFlowRatio_le_iff_of_nonempty hlam z).symm

/-- A flow `x` is a *minmax flow* for `(d, lam)` if it is weakly feasible and minimizes
`maxFlowRatio lam` among all weakly feasible flows. -/
def isMinmaxFlow (d : V → ℝ) (lam x : TauCeti.Assignment Q ℝ) : Prop :=
  IsWeaklyFeasible d x ∧
    ∀ y : TauCeti.Assignment Q ℝ, IsWeaklyFeasible d y →
      maxFlowRatio lam x ≤ maxFlowRatio lam y

theorem isMinmaxFlow_def (d : V → ℝ) (lam x : TauCeti.Assignment Q ℝ) :
    isMinmaxFlow d lam x =
      (IsWeaklyFeasible d x ∧
        ∀ y : TauCeti.Assignment Q ℝ, IsWeaklyFeasible d y →
          maxFlowRatio lam x ≤ maxFlowRatio lam y) :=
  (rfl)

theorem isMinmaxFlow_iff (d : V → ℝ) (lam x : TauCeti.Assignment Q ℝ) :
    isMinmaxFlow d lam x ↔
      IsWeaklyFeasible d x ∧
        ∀ y : TauCeti.Assignment Q ℝ, IsWeaklyFeasible d y →
          maxFlowRatio lam x ≤ maxFlowRatio lam y :=
  Iff.rfl

theorem isMinmaxFlow.isWeaklyFeasible {d : V → ℝ} {lam x : TauCeti.Assignment Q ℝ}
    (hx : isMinmaxFlow d lam x) : IsWeaklyFeasible d x :=
  hx.1

theorem isMinmaxFlow.le_of_isWeaklyFeasible {d : V → ℝ} {lam x y : TauCeti.Assignment Q ℝ}
    (hx : isMinmaxFlow d lam x) (hy : IsWeaklyFeasible d y) :
    maxFlowRatio lam x ≤ maxFlowRatio lam y :=
  hx.2 y hy

end MinmaxFlow

/-! ### Critical cuts, maximum cut ratio, and parametric feasibility -/

section CriticalCuts

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]

/-- A proper cut `C` is *critical* for `(d, lam)` if it has strictly positive capacity and
maximizes the cut ratio `cutRatio d lam` among all positive-capacity proper cuts. -/
def IsCriticalCut (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) : Prop :=
  0 < cutCapacity lam C ∧
    ∀ C' : ProperCut V, 0 < cutCapacity lam C' → cutRatio d lam C' ≤ cutRatio d lam C

theorem isCriticalCut_def (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) :
    IsCriticalCut d lam C =
      (0 < cutCapacity lam C ∧
        ∀ C' : ProperCut V, 0 < cutCapacity lam C' → cutRatio d lam C' ≤ cutRatio d lam C) :=
  (rfl)

theorem isCriticalCut_iff (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) :
    IsCriticalCut d lam C ↔
      0 < cutCapacity lam C ∧
        ∀ C' : ProperCut V, 0 < cutCapacity lam C' → cutRatio d lam C' ≤ cutRatio d lam C :=
  Iff.rfl

theorem IsCriticalCut.cutCapacity_pos {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ}
    {C : ProperCut V} (hC : IsCriticalCut d lam C) : 0 < cutCapacity lam C :=
  hC.1

theorem IsCriticalCut.le_of_cutCapacity_pos {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ}
    {C C' : ProperCut V} (hC : IsCriticalCut d lam C) (hC' : 0 < cutCapacity lam C') :
    cutRatio d lam C' ≤ cutRatio d lam C :=
  hC.2 C' hC'

/-- The finset of proper cuts of `V` having strictly positive capacity under `lam`. -/
noncomputable def posCapCuts (lam : TauCeti.Assignment Q ℝ) : Finset (ProperCut V) :=
  @Finset.filter (ProperCut V) (fun C ↦ 0 < cutCapacity lam C) (Classical.decPred _) Finset.univ

theorem posCapCuts_def (lam : TauCeti.Assignment Q ℝ) :
    posCapCuts lam =
      @Finset.filter (ProperCut V) (fun C ↦ 0 < cutCapacity lam C)
        (Classical.decPred _) Finset.univ :=
  (rfl)

@[simp, grind =]
theorem mem_posCapCuts (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) :
    C ∈ posCapCuts lam ↔ 0 < cutCapacity lam C := by
  rw [posCapCuts_def, Finset.mem_filter]
  simp

theorem posCapCuts_nonempty_iff (lam : TauCeti.Assignment Q ℝ) :
    (posCapCuts lam).Nonempty ↔ ∃ C : ProperCut V, 0 < cutCapacity lam C := by
  simp [Finset.Nonempty]

/-- The maximum cut ratio `max { d_C / lam_C | 0 < lam_C }` over positive-capacity proper cuts,
defaulting to `0` when no positive-capacity proper cut exists. -/
noncomputable def maxCutRatio (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) : ℝ :=
  @dite ℝ (posCapCuts lam).Nonempty (Classical.propDecidable _)
    (fun hS ↦ (posCapCuts lam).sup' hS (cutRatio d lam))
    (fun _ ↦ 0)

theorem maxCutRatio_def (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) :
    maxCutRatio d lam =
      @dite ℝ (posCapCuts lam).Nonempty (Classical.propDecidable _)
        (fun hS ↦ (posCapCuts lam).sup' hS (cutRatio d lam))
        (fun _ ↦ 0) :=
  (rfl)

theorem maxCutRatio_eq_zero_of_not_hasNonLoopArc (d : V → ℝ) {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) (hno : ¬ HasNonLoopArc Q) :
    maxCutRatio d lam = 0 := by
  have hempty : ¬ (posCapCuts lam).Nonempty := by
    intro h
    obtain ⟨C, hC⟩ := (posCapCuts_nonempty_iff lam).1 h
    exact hno ((exists_cutCapacity_pos_iff hlam).1 ⟨C, hC⟩)
  rw [maxCutRatio_def, dite_eq_right hempty]

theorem cutRatio_le_maxCutRatio (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) {C : ProperCut V}
    (hC : 0 < cutCapacity lam C) :
    cutRatio d lam C ≤ maxCutRatio d lam := by
  have hS : (posCapCuts lam).Nonempty := ⟨C, (mem_posCapCuts lam C).2 hC⟩
  rw [maxCutRatio_def, dite_eq_left hS]
  exact Finset.le_sup' (cutRatio d lam) ((mem_posCapCuts lam C).2 hC)

theorem maxCutRatio_le_iff_of_nonneg (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ)
    {z : ℝ} (hz : 0 ≤ z) :
    maxCutRatio d lam ≤ z ↔
      ∀ C : ProperCut V, 0 < cutCapacity lam C → cutRatio d lam C ≤ z := by
  by_cases hS : (posCapCuts lam).Nonempty
  · rw [maxCutRatio_def, dite_eq_left hS, Finset.sup'_le_iff]
    simp only [mem_posCapCuts]
  · rw [maxCutRatio_def, dite_eq_right hS]
    refine ⟨fun _ C hC ↦ ?_, fun _ ↦ hz⟩
    exact False.elim (hS ⟨C, (mem_posCapCuts lam C).2 hC⟩)

theorem exists_isCriticalCut_of_hasNonLoopArc (d : V → ℝ) {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) (harc : HasNonLoopArc Q) :
    ∃ C : ProperCut V, IsCriticalCut d lam C ∧ cutRatio d lam C = maxCutRatio d lam := by
  obtain ⟨C₀, hC₀⟩ := (exists_cutCapacity_pos_iff hlam).2 harc
  have hS : (posCapCuts lam).Nonempty := ⟨C₀, (mem_posCapCuts lam C₀).2 hC₀⟩
  obtain ⟨C, hCS, hmax⟩ := Finset.exists_mem_eq_sup' hS (cutRatio d lam)
  have hCpos : 0 < cutCapacity lam C := (mem_posCapCuts lam C).1 hCS
  have hcrit : IsCriticalCut d lam C := by
    refine (isCriticalCut_iff d lam C).2 ⟨hCpos, fun C' hC' ↦ ?_⟩
    have hle := Finset.le_sup' (cutRatio d lam) ((mem_posCapCuts lam C').2 hC')
    linarith [hmax]
  have heq : cutRatio d lam C = maxCutRatio d lam := by
    rw [maxCutRatio_def, dite_eq_left hS, hmax]
  exact ⟨C, hcrit, heq⟩

theorem IsCriticalCut.cutRatio_eq_maxCutRatio {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ}
    {C : ProperCut V} (hC : IsCriticalCut d lam C) :
    cutRatio d lam C = maxCutRatio d lam := by
  have hS : (posCapCuts lam).Nonempty := ⟨C, (mem_posCapCuts lam C).2 hC.cutCapacity_pos⟩
  refine le_antisymm (cutRatio_le_maxCutRatio d lam hC.cutCapacity_pos) ?_
  rw [maxCutRatio_def, dite_eq_left hS, Finset.sup'_le_iff]
  intro C' hC'
  exact hC.le_of_cutCapacity_pos ((mem_posCapCuts lam C').1 hC')

/-- Any positive-capacity deficient cut makes every critical cut deficient. -/
theorem IsCriticalCut.isDeficientCut_of_isDeficientCut {d : V → ℝ}
    {lam : TauCeti.Assignment Q ℝ} {C C' : ProperCut V} (hC : IsCriticalCut d lam C)
    (hC'_cap : 0 < cutCapacity lam C') (hC'_def : IsDeficientCut d lam C') :
    IsDeficientCut d lam C := by
  have h1 : 1 < cutRatio d lam C' := (one_lt_cutRatio_iff hC'_cap).2 hC'_def
  have h2 : 1 < cutRatio d lam C := h1.trans_le (hC.le_of_cutCapacity_pos hC'_cap)
  exact (one_lt_cutRatio_iff hC.cutCapacity_pos).1 h2

/-- When no fatal cut exists, a critical cut is deficient whenever any deficient cut exists. -/
theorem IsCriticalCut.isDeficientCut_of_exists_isDeficientCut {d : V → ℝ}
    {lam : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hno : ∀ C' : ProperCut V, ¬ IsFatalCut d lam C')
    {C : ProperCut V} (hC : IsCriticalCut d lam C)
    (hdef : ∃ C' : ProperCut V, IsDeficientCut d lam C') :
    IsDeficientCut d lam C := by
  obtain ⟨C', hC'⟩ := hdef
  have hne0 : cutCapacity lam C' ≠ 0 := by
    intro h0
    have hlt : 0 < cutDeficiency d C' := by
      rw [isDeficientCut_iff, h0] at hC'
      exact hC'
    exact hno C' ((isFatalCut_iff d lam C').2 ⟨hlt, h0⟩)
  have hpos : 0 < cutCapacity lam C' :=
    lt_of_le_of_ne (cutCapacity_nonneg (fun _ _ e ↦ (hlam e).le) C') hne0.symm
  exact hC.isDeficientCut_of_isDeficientCut hpos hC'

/-- Under balanced nonzero demands (`∑ v, d v = 0`, `∃ v, d v ≠ 0`), positive capacities, and no
fatal cut, every critical cut has strictly positive deficiency (`d_C > 0`). -/
theorem IsCriticalCut.cutDeficiency_pos_of_ne_zero {d : V → ℝ} (hd : ∑ v, d v = 0)
    (hd_ne : ∃ v, d v ≠ 0) {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hno : ∀ C' : ProperCut V, ¬ IsFatalCut d lam C')
    {C : ProperCut V} (hC : IsCriticalCut d lam C) :
    0 < cutDeficiency d C := by
  have hD_pos : 0 < totalSupply d := by
    refine lt_of_le_of_ne (totalSupply_nonneg d) ?_
    intro h0
    obtain ⟨v, hv⟩ := hd_ne
    exact hv ((totalSupply_eq_zero_iff hd).1 h0.symm v)
  obtain ⟨v₀, hv₀⟩ : ∃ v : V, 0 < d v := by
    by_contra hnot
    push Not at hnot
    have hD0 : totalSupply d = 0 := by
      rw [totalSupply_eq_sum_max]
      exact Finset.sum_eq_zero fun v _ ↦ max_eq_right (hnot v)
    linarith
  obtain ⟨v₁, hv₁⟩ : ∃ v : V, d v < 0 := by
    by_contra hnot
    push Not at hnot
    have hpos_sum : 0 < ∑ v : V, d v := by
      calc
        0 < d v₀ := hv₀
        _ ≤ ∑ v : V, d v := Finset.single_le_sum (fun v _ ↦ hnot v) (Finset.mem_univ v₀)
    linarith
  have hne : v₀ ≠ v₁ := fun h ↦ by subst h; linarith
  let C₀ : ProperCut V := ProperCut.ofMemNotMem hne
  have hdC₀ : 0 < cutDeficiency d C₀ := by
    simpa [C₀, cutDeficiency_def] using hv₀
  have hcapC₀_ne : cutCapacity lam C₀ ≠ 0 :=
    fun h0 ↦ hno C₀ ((isFatalCut_iff d lam C₀).2 ⟨hdC₀, h0⟩)
  have hcapC₀ : 0 < cutCapacity lam C₀ :=
    lt_of_le_of_ne (cutCapacity_nonneg (fun _ _ e ↦ (hlam e).le) C₀) hcapC₀_ne.symm
  have hr₀ : 0 < cutRatio d lam C₀ := by
    rw [cutRatio_def]
    exact div_pos hdC₀ hcapC₀
  have hrC : 0 < cutRatio d lam C := hr₀.trans_le (hC.le_of_cutCapacity_pos hcapC₀)
  rw [cutRatio_def] at hrC
  exact (div_pos_iff_of_pos_right hC.cutCapacity_pos).1 hrC

/-- When demands are balanced, capacities are positive, and there is no fatal cut, the maximum cut
ratio is nonnegative. -/
theorem maxCutRatio_nonneg_of_no_fatal_cut {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hno : ∀ C : ProperCut V, ¬ IsFatalCut d lam C) :
    0 ≤ maxCutRatio d lam := by
  by_cases harc : HasNonLoopArc Q
  · obtain ⟨C, hC⟩ := (exists_cutCapacity_pos_iff hlam).2 harc
    by_cases hdef : 0 ≤ cutDeficiency d C
    · have h1 : 0 ≤ cutRatio d lam C := by
        rw [cutRatio_def]
        exact div_nonneg hdef hC.le
      exact h1.trans (cutRatio_le_maxCutRatio d lam hC)
    · rw [not_le] at hdef
      have hflip_def : 0 < cutDeficiency d C.flip := by
        rw [cutDeficiency_flip hd C]
        linarith
      have hflip_ne : cutCapacity lam C.flip ≠ 0 :=
        fun h0 ↦ hno C.flip ((isFatalCut_iff d lam C.flip).2 ⟨hflip_def, h0⟩)
      have hflip_pos : 0 < cutCapacity lam C.flip :=
        lt_of_le_of_ne (cutCapacity_nonneg (fun _ _ e ↦ (hlam e).le) C.flip) hflip_ne.symm
      have h1 : 0 ≤ cutRatio d lam C.flip := by
        rw [cutRatio_def]
        exact div_nonneg hflip_def.le hflip_pos.le
      exact h1.trans (cutRatio_le_maxCutRatio d lam hflip_pos)
  · rw [maxCutRatio_eq_zero_of_not_hasNonLoopArc d hlam harc]

@[simp]
theorem cutCapacity_const_mul (z : ℝ) (lam : TauCeti.Assignment Q ℝ) (C : ProperCut V) :
    cutCapacity (fun u v (e : Q u v) ↦ z * lam e) C = z * cutCapacity lam C := by
  simp only [cutCapacity_def, TauCeti.arrowSum_def, ← Finset.mul_sum]

/-- Scaled feasibility criterion in terms of `maxCutRatio` for any nonnegative scaling `z ≥ 0`. -/
theorem feasible_scaled_iff_maxCutRatio_le {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hno : ∀ C : ProperCut V, ¬ IsFatalCut d lam C) {z : ℝ} (hz : 0 ≤ z) :
    (∃ x : TauCeti.Assignment Q ℝ, IsFeasible d (fun u v (e : Q u v) ↦ z * lam e) x) ↔
      maxCutRatio d lam ≤ z := by
  have hnonneg : 0 ≤ (fun u v (e : Q u v) ↦ z * lam e : TauCeti.Assignment Q ℝ) := fun _ _ e ↦
    mul_nonneg hz (hlam e).le
  rw [gale_hoffman_criterion hd hnonneg, maxCutRatio_le_iff_of_nonneg d lam hz]
  constructor
  · intro hnodef C hCpos
    have hnd := hnodef C
    rw [isDeficientCut_iff, not_lt, cutCapacity_const_mul] at hnd
    rw [cutRatio_def]
    exact (div_le_iff₀ hCpos).2 hnd
  · intro hle C hdef
    rw [isDeficientCut_iff, cutCapacity_const_mul] at hdef
    by_cases hC0 : cutCapacity lam C = 0
    · rw [hC0, mul_zero] at hdef
      exact hno C ((isFatalCut_iff d lam C).2 ⟨hdef, hC0⟩)
    · have hCpos : 0 < cutCapacity lam C :=
        lt_of_le_of_ne (cutCapacity_nonneg (fun _ _ e ↦ (hlam e).le) C) (Ne.symm hC0)
      have hdiv := hle C hCpos
      rw [cutRatio_def] at hdiv
      have hmul := (div_le_iff₀ hCpos).1 hdiv
      linarith

/-- Scaled feasibility criterion in terms of `maxCutRatio` for arbitrary real `z` when `Arrow Q`
is nonempty. -/
theorem feasible_scaled_iff_maxCutRatio_le_of_nonempty [Nonempty (Arrow Q)]
    {d : V → ℝ} (hd : ∑ v, d v = 0) {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hno : ∀ C : ProperCut V, ¬ IsFatalCut d lam C) (z : ℝ) :
    (∃ x : TauCeti.Assignment Q ℝ, IsFeasible d (fun u v (e : Q u v) ↦ z * lam e) x) ↔
      maxCutRatio d lam ≤ z := by
  by_cases hz : 0 ≤ z
  · exact feasible_scaled_iff_maxCutRatio_le hd hlam hno hz
  · have hr0 : 0 ≤ maxCutRatio d lam := maxCutRatio_nonneg_of_no_fatal_cut hd hlam hno
    have hnot_le : ¬ maxCutRatio d lam ≤ z := by linarith
    have hnot_ex : ¬ ∃ x : TauCeti.Assignment Q ℝ,
        IsFeasible d (fun u v (e : Q u v) ↦ z * lam e) x := by
      rintro ⟨x, hx⟩
      obtain ⟨⟨u, v, e⟩⟩ := ‹Nonempty (Arrow Q)›
      have hx0 : 0 ≤ x e := hx.nonneg u v e
      have hxz : x e ≤ z * lam e := hx.le_cap u v e
      have hzl : z * lam e < 0 := mul_neg_of_neg_of_pos (not_le.1 hz) (hlam e)
      linarith
    exact iff_of_false hnot_ex hnot_le

/-- Every weakly feasible flow has maximum flow ratio at least `maxCutRatio d lam`. -/
theorem maxCutRatio_le_maxFlowRatio_of_isWeaklyFeasible {d : V → ℝ}
    {lam x : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hx : IsWeaklyFeasible d x) :
    maxCutRatio d lam ≤ maxFlowRatio lam x := by
  have hx0 : 0 ≤ maxFlowRatio lam x := maxFlowRatio_nonneg hlam hx.nonneg
  rw [maxCutRatio_le_iff_of_nonneg d lam hx0]
  intro C hCpos
  have h1 : cutDeficiency d C ≤ cutFlow x C := cutDeficiency_le_cutFlow hx C
  have h2 : cutFlow x C ≤ maxFlowRatio lam x * cutCapacity lam C := by
    rw [← cutCapacity_const_mul (maxFlowRatio lam x) lam C]
    exact cutFlow_le_cutCapacity
      (fun u v (e : Q u v) ↦ apply_le_maxFlowRatio_mul (lam := lam) (x := x) hlam e) C
  rw [cutRatio_def, div_le_iff₀ hCpos]
  exact h1.trans h2

/-- Existence of a minmax flow for any balanced problem with positive capacities and no fatal
cut. -/
theorem exists_isMinmaxFlow {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hno : ∀ C : ProperCut V, ¬ IsFatalCut d lam C) :
    ∃ x : TauCeti.Assignment Q ℝ,
      isMinmaxFlow d lam x ∧ maxFlowRatio lam x = maxCutRatio d lam := by
  have hr0 : 0 ≤ maxCutRatio d lam := maxCutRatio_nonneg_of_no_fatal_cut hd hlam hno
  obtain ⟨x, hx⟩ := (feasible_scaled_iff_maxCutRatio_le hd hlam hno hr0).2 le_rfl
  obtain ⟨hxw, hle⟩ := (isFeasible_scaled_iff hlam hr0).1 hx
  have hge := maxCutRatio_le_maxFlowRatio_of_isWeaklyFeasible hlam hxw
  have heq : maxFlowRatio lam x = maxCutRatio d lam := le_antisymm hle hge
  refine ⟨x, (isMinmaxFlow_iff d lam x).2 ⟨hxw, fun y hy ↦ ?_⟩, heq⟩
  rw [heq]
  exact maxCutRatio_le_maxFlowRatio_of_isWeaklyFeasible hlam hy

/-- **Minimax Duality**: every minmax flow achieves maximum edge ratio equal to
`maxCutRatio d lam`. -/
theorem minmaxRatio_eq_maxCutRatio {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam x : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hx : isMinmaxFlow d lam x) :
    maxFlowRatio lam x = maxCutRatio d lam := by
  have hno : ∀ C : ProperCut V, ¬ IsFatalCut d lam C :=
    (weakly_solvable_iff_no_fatal_cut hd hlam).1 ⟨x, hx.isWeaklyFeasible⟩
  obtain ⟨x₀, hx₀_min, hx₀_eq⟩ := exists_isMinmaxFlow hd hlam hno
  have h1 : maxFlowRatio lam x ≤ maxCutRatio d lam := by
    rw [← hx₀_eq]
    exact hx.le_of_isWeaklyFeasible hx₀_min.isWeaklyFeasible
  have h2 := maxCutRatio_le_maxFlowRatio_of_isWeaklyFeasible hlam hx.isWeaklyFeasible
  exact le_antisymm h1 h2

/-- Characterization of minmax flows as exactly the flows feasible under capacity
`maxCutRatio d lam * lam`. -/
theorem isMinmaxFlow_iff_isFeasible_maxCutRatio {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam x : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e) :
    isMinmaxFlow d lam x ↔
      IsFeasible d (fun u v (e : Q u v) ↦ maxCutRatio d lam * lam e) x := by
  constructor
  · intro hx
    have hno := (weakly_solvable_iff_no_fatal_cut hd hlam).1 ⟨x, hx.isWeaklyFeasible⟩
    have hr0 := maxCutRatio_nonneg_of_no_fatal_cut hd hlam hno
    rw [isFeasible_scaled_iff hlam hr0]
    exact ⟨hx.isWeaklyFeasible, (minmaxRatio_eq_maxCutRatio hd hlam hx).le⟩
  · intro hx
    have hno := (weakly_solvable_iff_no_fatal_cut hd hlam).1 ⟨x, hx.isWeaklyFeasible⟩
    have hr0 := maxCutRatio_nonneg_of_no_fatal_cut hd hlam hno
    obtain ⟨hxw, hle⟩ := (isFeasible_scaled_iff hlam hr0).1 hx
    refine (isMinmaxFlow_iff d lam x).2 ⟨hxw, fun y hy ↦ ?_⟩
    exact hle.trans (maxCutRatio_le_maxFlowRatio_of_isWeaklyFeasible hlam hy)

omit [DecidableEq V] in
/-- Under balanced demands and strictly positive capacities, for any minmax flow `x` and
nonnegative scaling `0 ≤ z`, a feasible flow for capacities `z * lam` exists if and only if
`maxFlowRatio lam x ≤ z`. -/
theorem corollary_4_1_feasible_scaled_iff {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam x : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hx : isMinmaxFlow d lam x) {z : ℝ} (hz : 0 ≤ z) :
    (∃ y : TauCeti.Assignment Q ℝ, IsFeasible d (fun u v (e : Q u v) ↦ z * lam e) y) ↔
      maxFlowRatio lam x ≤ z := by
  classical
  have hno : ∀ C : ProperCut V, ¬ IsFatalCut d lam C :=
    (weakly_solvable_iff_no_fatal_cut hd hlam).1 ⟨x, hx.isWeaklyFeasible⟩
  rw [minmaxRatio_eq_maxCutRatio hd hlam hx]
  exact feasible_scaled_iff_maxCutRatio_le hd hlam hno hz

omit [DecidableEq V] in
/-- Parametric feasibility criterion for arbitrary `z : ℝ` when `Arrow Q` is nonempty. -/
theorem corollary_4_1_feasible_scaled_iff_of_nonempty [Nonempty (Arrow Q)]
    {d : V → ℝ} (hd : ∑ v, d v = 0) {lam x : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e) (hx : isMinmaxFlow d lam x) (z : ℝ) :
    (∃ y : TauCeti.Assignment Q ℝ, IsFeasible d (fun u v (e : Q u v) ↦ z * lam e) y) ↔
      maxFlowRatio lam x ≤ z := by
  classical
  have hno : ∀ C : ProperCut V, ¬ IsFatalCut d lam C :=
    (weakly_solvable_iff_no_fatal_cut hd hlam).1 ⟨x, hx.isWeaklyFeasible⟩
  rw [minmaxRatio_eq_maxCutRatio hd hlam hx]
  exact feasible_scaled_iff_maxCutRatio_le_of_nonempty hd hlam hno z

/-- Under balanced demands and strictly positive capacities, the cut ratio of any critical cut
`C` equals both `maxCutRatio d lam` and the maximum edge ratio `maxFlowRatio lam x` of any minmax
flow `x`. -/
theorem corollary_4_2_criticalCut_ratio_eq_minmaxRatio {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam x : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hx : isMinmaxFlow d lam x) {C : ProperCut V} (hC : IsCriticalCut d lam C) :
    cutRatio d lam C = maxCutRatio d lam ∧ cutRatio d lam C = maxFlowRatio lam x :=
  ⟨hC.cutRatio_eq_maxCutRatio,
    hC.cutRatio_eq_maxCutRatio.trans (minmaxRatio_eq_maxCutRatio hd hlam hx).symm⟩

omit [DecidableEq V] in
/-- Every minmax flow (and in particular the balanced flow) is capacity-feasible whenever the
problem admits any feasible flow. -/
theorem isMinmaxFlow.isFeasible_of_exists_isFeasible {d : V → ℝ}
    {lam x : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hx : isMinmaxFlow d lam x) (hfeas : ∃ y : TauCeti.Assignment Q ℝ, IsFeasible d lam y) :
    IsFeasible d lam x := by
  obtain ⟨y, hy⟩ := hfeas
  have hle1 : maxFlowRatio lam x ≤ 1 :=
    (corollary_4_1_feasible_scaled_iff hx.isWeaklyFeasible.sum_demand_eq_zero hlam hx
      zero_le_one).1 ⟨y, by simpa [one_mul] using hy⟩
  refine (isFeasible_iff d lam x).2 ⟨hx.isWeaklyFeasible, fun u v e ↦ ?_⟩
  calc
    x e ≤ maxFlowRatio lam x * lam e := apply_le_maxFlowRatio_mul (lam := lam) (x := x) hlam e
    _ ≤ 1 * lam e := mul_le_mul_of_nonneg_right hle1 (hlam e).le
    _ = lam e := one_mul (lam e)

/-- Perturbing the critical scaling `r^0` down by any `ε > 0` makes every critical cut `C`
deficient (and gives `cutRatio > 1` whenever `r^0 - ε > 0`). -/
theorem isDeficientCut_sub_eps_of_isCriticalCut {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ}
    {C : ProperCut V} (hC : IsCriticalCut d lam C) {eps : ℝ} (heps : 0 < eps) :
    IsDeficientCut d (fun u v (e : Q u v) ↦ (maxCutRatio d lam - eps) * lam e) C := by
  have hratio : cutRatio d lam C = maxCutRatio d lam := hC.cutRatio_eq_maxCutRatio
  have hdef : cutDeficiency d C = maxCutRatio d lam * cutCapacity lam C := by
    rw [← hratio, cutRatio_def, div_mul_cancel₀ _ hC.cutCapacity_pos.ne']
  rw [isDeficientCut_iff, cutCapacity_const_mul, hdef]
  have hpos : 0 < eps * cutCapacity lam C := mul_pos heps hC.cutCapacity_pos
  linarith

/-- Under `0 < eps < maxCutRatio d lam`, the scaled cut ratio of a critical cut under
`(maxCutRatio d lam - eps) * lam` strictly exceeds `1`. -/
theorem one_lt_cutRatio_sub_eps_of_isCriticalCut {d : V → ℝ} {lam : TauCeti.Assignment Q ℝ}
    {C : ProperCut V} (hC : IsCriticalCut d lam C) {eps : ℝ} (heps : 0 < eps)
    (hlt : eps < maxCutRatio d lam) :
    1 < cutRatio d (fun u v (e : Q u v) ↦ (maxCutRatio d lam - eps) * lam e) C := by
  have hcap : 0 < cutCapacity (fun u v (e : Q u v) ↦ (maxCutRatio d lam - eps) * lam e) C := by
    rw [cutCapacity_const_mul]
    exact mul_pos (sub_pos.2 hlt) hC.cutCapacity_pos
  exact (one_lt_cutRatio_iff hcap).2 (isDeficientCut_sub_eps_of_isCriticalCut hC heps)

/-! ### Explicit `minmaxRatio` and parametric corollaries -/

omit [DecidableEq V] in
/-- The *minmax ratio* of `(d, lam)`: the infimum of `maxFlowRatio lam x` over all weakly
feasible flows `x` (attained as a minimum whenever a weakly feasible flow exists). -/
noncomputable def minmaxRatio (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) : ℝ :=
  sInf (maxFlowRatio lam '' {x : TauCeti.Assignment Q ℝ | IsWeaklyFeasible d x})

omit [DecidableEq V] in
theorem minmaxRatio_def (d : V → ℝ) (lam : TauCeti.Assignment Q ℝ) :
    minmaxRatio d lam =
      sInf (maxFlowRatio lam '' {x : TauCeti.Assignment Q ℝ | IsWeaklyFeasible d x}) :=
  (rfl)

/-- Under balanced demands, positive capacities, and no fatal cut, `maxCutRatio d lam` is the
attained least element of `{maxFlowRatio lam x | IsWeaklyFeasible d x}`. -/
theorem isLeast_maxCutRatio_of_no_fatal_cut {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hno : ∀ C : ProperCut V, ¬ IsFatalCut d lam C) :
    IsLeast (maxFlowRatio lam '' {x : TauCeti.Assignment Q ℝ | IsWeaklyFeasible d x})
      (maxCutRatio d lam) := by
  obtain ⟨x₀, hx₀, heq₀⟩ := exists_isMinmaxFlow hd hlam hno
  refine ⟨⟨x₀, hx₀.isWeaklyFeasible, heq₀⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [← heq₀]
  exact hx₀.le_of_isWeaklyFeasible hy

/-- Under balanced demands, positive capacities, and no fatal cut, `minmaxRatio d lam` equals
`maxCutRatio d lam` and is attained as the minimum of `maxFlowRatio lam` over weakly feasible
flows. -/
theorem minmaxRatio_eq_maxCutRatio_of_no_fatal_cut {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hno : ∀ C : ProperCut V, ¬ IsFatalCut d lam C) :
    minmaxRatio d lam = maxCutRatio d lam :=
  (isLeast_maxCutRatio_of_no_fatal_cut hd hlam hno).csInf_eq

/-- Under balanced demands, strictly positive capacities, and absence of fatal cuts, a feasible
flow for scaled capacities `z * lam` (with `0 ≤ z`) exists if and only if
`minmaxRatio d lam ≤ z`. -/
theorem corollary_4_1_solvable_scaled_iff_minmaxRatio_le {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hno : ∀ C : ProperCut V, ¬ IsFatalCut d lam C) {z : ℝ} (hz : 0 ≤ z) :
    (∃ y : TauCeti.Assignment Q ℝ, IsFeasible d (fun u v (e : Q u v) ↦ z * lam e) y) ↔
      minmaxRatio d lam ≤ z := by
  rw [minmaxRatio_eq_maxCutRatio_of_no_fatal_cut hd hlam hno]
  exact feasible_scaled_iff_maxCutRatio_le hd hlam hno hz

/-- Parametric feasibility criterion in terms of `minmaxRatio` for arbitrary `z : ℝ` when
`Arrow Q` is nonempty. -/
theorem corollary_4_1_solvable_scaled_iff_minmaxRatio_le_of_nonempty [Nonempty (Arrow Q)]
    {d : V → ℝ} (hd : ∑ v, d v = 0) {lam : TauCeti.Assignment Q ℝ}
    (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hno : ∀ C : ProperCut V, ¬ IsFatalCut d lam C) (z : ℝ) :
    (∃ y : TauCeti.Assignment Q ℝ, IsFeasible d (fun u v (e : Q u v) ↦ z * lam e) y) ↔
      minmaxRatio d lam ≤ z := by
  rw [minmaxRatio_eq_maxCutRatio_of_no_fatal_cut hd hlam hno]
  exact feasible_scaled_iff_maxCutRatio_le_of_nonempty hd hlam hno z

/-- Under balanced demands, strictly positive capacities, and absence of fatal cuts, every
critical cut `C` satisfies `cutRatio d lam C = maxCutRatio d lam` and
`maxCutRatio d lam = minmaxRatio d lam`. -/
theorem corollary_4_2_criticalCut_eq_minmaxRatio {d : V → ℝ} (hd : ∑ v, d v = 0)
    {lam : TauCeti.Assignment Q ℝ} (hlam : ∀ {u v} (e : Q u v), 0 < lam e)
    (hno : ∀ C' : ProperCut V, ¬ IsFatalCut d lam C')
    {C : ProperCut V} (hC : IsCriticalCut d lam C) :
    cutRatio d lam C = maxCutRatio d lam ∧ maxCutRatio d lam = minmaxRatio d lam :=
  ⟨hC.cutRatio_eq_maxCutRatio, (minmaxRatio_eq_maxCutRatio_of_no_fatal_cut hd hlam hno).symm⟩

end CriticalCuts

end Papers.arxiv_2011_05481
