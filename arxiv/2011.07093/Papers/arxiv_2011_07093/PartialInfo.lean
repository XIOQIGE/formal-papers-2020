module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kosmas, Thomas C. Sharkey, John E.
   Mitchell, Kayse Lee Maass, Lauren Martin, "Interdicting Restructuring Networks with
   Applications in Illicit Trafficking", arXiv:2011.07093v4 (2022-12-02),
   https://arxiv.org/abs/2011.07093. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07093.Defs
public import Papers.arxiv_2011_07093.Bilevel
public import Papers.arxiv_2011_07093.DualFormulations
import Mathlib.Tactic.Linarith

/-!
# Single-Mode Partial-Information Projections and Generic Master Formulations

This module provides the shared partial-information projection primitives (`projectPlan`,
`allVisitedPool`), inner LP duality for projected restructuring plans, and generic single-mode
partial-information master problems used alongside the two-mode per-plan and rational master
formulations of Section 4 of Kosmas, Sharkey, Mitchell, Maass, and Martin (`arXiv:2011.07093v4`,
`main.tex:449-518, 568-578`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2011_07093.projectPlan`, `IsBigMFeasible`, `minIndicatorPlan`,
  `IsCompatibleBigM`: componentwise plan projection and single-mode indicator compatibility.
- `Papers.arxiv_2011_07093.RestructuringNetwork.unweightedDualObj`,
  `IsPartialInfoDualFeasible`, `sInf_partialInfoDual_eq_maxFlowVal`: partial-information dual
  subproblem and exact LP duality with `maxFlowVal y (projectPlan z w)`.
- `Papers.arxiv_2011_07093.allVisitedPool`, `RestructuringNetwork.IsTlfFEwPFeasible`,
  `tlfFEwPOptVal`, `IsTlfPEwPFeasible`, `tlfPEwPOptVal`, `tlfPEwPOptVal_le_tlfFEwPOptVal`,
  `tlfFEwPOptVal_eq_bilevelOptVal`, `tlfFEwPOptVal_eq_tlfFEOptVal`: generic single-mode full- and
  partial-enumeration master problems, lower-bound property, and exactness.

## Source correspondence

- Section 4 partial-information projection concepts (`main.tex:449-518`): `projectPlan`,
  `indicator_projectPlan_eq_max`, `IsMonotonicRestructuring.projectPlan_mem`, `allVisitedPool`.
  The full two-mode per-plan projection system (16)–(21), masters (22)–(23), Theorem 3, and
  Section 4.1 rational specialization (25)–(26) are formalized in `PerPlanMaster.lean`.
-/

public section

namespace Papers.arxiv_2011_07093

open Finset

universe u v w

/-! ### Partial-information plan projection and Big-`M` indicators -/

section ProjectionAndBigM

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}

/-- Componentwise Boolean conjunction projecting a restructuring plan `z` onto an eligibility
indicator plan `w`, retaining only restructurable arcs active in both `z` and `w`. -/
@[expose] def projectPlan (z w : RestructuringPlan AR) : RestructuringPlan AR :=
  fun _ _ e ↦ z e && w e

theorem projectPlan_def (z w : RestructuringPlan AR) :
    projectPlan z w = fun _ _ e ↦ z e && w e := by rfl

@[simp] theorem projectPlan_apply (z w : RestructuringPlan AR) {x y : V} (e : AR x y) :
    projectPlan z w e = (z e && w e) := by rfl

/-- The projected restructuring plan is bounded above by the original plan `z`. -/
theorem projectPlan_le_left (z w : RestructuringPlan AR) : projectPlan z w ≤ z := fun _ _ e ↦ by
  change (z e && w e) ≤ z e; cases z e <;> cases w e <;> decide

/-- The projected restructuring plan is bounded above by the indicator plan `w`. -/
theorem projectPlan_le_right (z w : RestructuringPlan AR) : projectPlan z w ≤ w := fun _ _ e ↦ by
  change (z e && w e) ≤ w e; cases z e <;> cases w e <;> decide

/-- Monotonicity of `projectPlan` in the indicator argument `w`. -/
theorem projectPlan_mono_right (z : RestructuringPlan AR) {w₁ w₂ : RestructuringPlan AR}
    (hw : w₁ ≤ w₂) : projectPlan z w₁ ≤ projectPlan z w₂ := fun x y e ↦ by
  have h : w₁ e ≤ w₂ e := hw x y e
  change (z e && w₁ e) ≤ (z e && w₂ e)
  rcases Bool.eq_false_or_eq_true (z e) with hz | hz <;>
    rcases Bool.eq_false_or_eq_true (w₁ e) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (w₂ e) with h2 | h2 <;> simp_all

/-- Real `{0, 1}` linearization identity for a projected restructuring plan:
`indicator (projectPlan z w e) = max 0 (indicator (z e) + indicator (w e) - 1)`. -/
theorem indicator_projectPlan_eq_max (z w : RestructuringPlan AR) {x y : V} (e : AR x y) :
    indicator (projectPlan z w e) = max 0 (indicator (z e) + indicator (w e) - 1) := by
  rw [projectPlan_apply, indicator_and_eq_max]

/-- Under monotonic restructuring, projecting `z ∈ Z y` onto any `w` preserves membership in `Z y`.
-/
theorem IsMonotonicRestructuring.projectPlan_mem {Y : Set (InterdictionPlan A)}
    {Z : InterdictionPlan A → Set (RestructuringPlan AR)} (hMono : IsMonotonicRestructuring Y Z)
    {y : InterdictionPlan A} (hy : y ∈ Y) {z : RestructuringPlan AR} (hz : z ∈ Z y)
    (w : RestructuringPlan AR) : projectPlan z w ∈ Z y :=
  (isMonotonicRestructuring_iff Y Z).1 hMono y hy z hz _ fun u v e ↦ projectPlan_le_left z w u v e

/-- Feasibility of a binary eligibility indicator `w` for `B y e ≤ M e * indicator (w e)`. -/
def IsBigMFeasible (M : TauCeti.Assignment AR ℝ)
    (B : InterdictionPlan A → TauCeti.Assignment AR ℝ)
    (y : InterdictionPlan A) (w : RestructuringPlan AR) : Prop :=
  ∀ ⦃x x'⦄ (e : AR x x'), B y e ≤ M e * indicator (w e)

theorem isBigMFeasible_def (M : TauCeti.Assignment AR ℝ)
    (B : InterdictionPlan A → TauCeti.Assignment AR ℝ)
    (y : InterdictionPlan A) (w : RestructuringPlan AR) :
    IsBigMFeasible M B y w ↔ ∀ ⦃x x'⦄ (e : AR x x'), B y e ≤ M e * indicator (w e) := by rfl

/-- Minimal binary eligibility indicator activating arc `e` precisely when `0 < B y e`. -/
noncomputable def minIndicatorPlan (B : InterdictionPlan A → TauCeti.Assignment AR ℝ)
    (y : InterdictionPlan A) : RestructuringPlan AR :=
  fun _ _ e ↦ @decide (0 < B y e) (Classical.propDecidable _)

theorem minIndicatorPlan_def (B : InterdictionPlan A → TauCeti.Assignment AR ℝ)
    (y : InterdictionPlan A) :
    minIndicatorPlan B y = fun _ _ e ↦ @decide (0 < B y e) (Classical.propDecidable _) := by rfl

@[simp] theorem minIndicatorPlan_eq_true_iff (B : InterdictionPlan A → TauCeti.Assignment AR ℝ)
    (y : InterdictionPlan A) {x x' : V} (e : AR x x') :
    minIndicatorPlan B y e = true ↔ 0 < B y e := by simp [minIndicatorPlan]

theorem minIndicatorPlan_eq_false_iff (B : InterdictionPlan A → TauCeti.Assignment AR ℝ)
    (y : InterdictionPlan A) {x x' : V} (e : AR x x') :
    minIndicatorPlan B y e = false ↔ B y e ≤ 0 := by simp [minIndicatorPlan]

/-- Whenever `0 < M` and `B y ≤ M`, `minIndicatorPlan B y` satisfies `IsBigMFeasible M B y`. -/
theorem isBigMFeasible_minIndicatorPlan {M : TauCeti.Assignment AR ℝ}
    {B : InterdictionPlan A → TauCeti.Assignment AR ℝ} {y : InterdictionPlan A}
    (hM : ∀ ⦃x x'⦄ (e : AR x x'), 0 < M e) (hBM : ∀ ⦃x x'⦄ (e : AR x x'), B y e ≤ M e) :
    IsBigMFeasible M B y (minIndicatorPlan B y) := fun _ _ e ↦ by
  by_cases hpos : 0 < B y e
  · rw [(minIndicatorPlan_eq_true_iff B y e).2 hpos, indicator_true, mul_one]; exact hBM e
  · exact (le_of_not_gt hpos).trans (mul_nonneg (le_of_lt (hM e)) (indicator_nonneg _))

/-- Every `w` satisfying `IsBigMFeasible M B y w` dominates `minIndicatorPlan B y` pointwise. -/
theorem minIndicatorPlan_le_of_isBigMFeasible {M : TauCeti.Assignment AR ℝ}
    {B : InterdictionPlan A → TauCeti.Assignment AR ℝ} {y : InterdictionPlan A}
    {w : RestructuringPlan AR} (hw : IsBigMFeasible M B y w) :
    minIndicatorPlan B y ≤ w := fun _ _ e ↦ by
  by_cases hmin : minIndicatorPlan B y e = true
  · have hpos := (minIndicatorPlan_eq_true_iff B y e).1 hmin
    have hle := hw e
    cases hwe : w e
    · rw [hwe, indicator_false, mul_zero] at hle; linarith
    · rw [hmin]
  · simp [Bool.eq_false_iff.2 hmin]

/-- Compatibility of a Big-`M` indicator system `(M, B)` with feasible sets `(Y, Z)`:
`0 < M`, `B y ≤ M` on `Y`, every restructured arc of `z ∈ Z y` satisfies `0 < B y e`, and
projecting any visited `z ∈ Z y₁` onto `minIndicatorPlan B y₂` yields a plan in `Z y₂`. -/
@[expose] def IsCompatibleBigM (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR))
    (M : TauCeti.Assignment AR ℝ) (B : InterdictionPlan A → TauCeti.Assignment AR ℝ) : Prop :=
  (∀ ⦃x x'⦄ (e : AR x x'), 0 < M e) ∧ (∀ y ∈ Y, ∀ ⦃x x'⦄ (e : AR x x'), B y e ≤ M e) ∧
    (∀ y ∈ Y, ∀ z ∈ Z y, ∀ ⦃x x'⦄ (e : AR x x'), z e = true → 0 < B y e) ∧
    (∀ y₁ ∈ Y, ∀ z ∈ Z y₁, ∀ y₂ ∈ Y, projectPlan z (minIndicatorPlan B y₂) ∈ Z y₂)

theorem isCompatibleBigM_def (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR))
    (M : TauCeti.Assignment AR ℝ) (B : InterdictionPlan A → TauCeti.Assignment AR ℝ) :
    IsCompatibleBigM Y Z M B ↔
      (∀ ⦃x x'⦄ (e : AR x x'), 0 < M e) ∧ (∀ y ∈ Y, ∀ ⦃x x'⦄ (e : AR x x'), B y e ≤ M e) ∧
        (∀ y ∈ Y, ∀ z ∈ Z y, ∀ ⦃x x'⦄ (e : AR x x'), z e = true → 0 < B y e) ∧
        (∀ y₁ ∈ Y, ∀ z ∈ Z y₁, ∀ y₂ ∈ Y, projectPlan z (minIndicatorPlan B y₂) ∈ Z y₂) := by rfl

/-- Under `IsCompatibleBigM`, projecting `z ∈ Z y` onto `minIndicatorPlan B y` fixes `z`. -/
theorem IsCompatibleBigM.projectPlan_minIndicatorPlan_eq_self
    {Y : Set (InterdictionPlan A)} {Z : InterdictionPlan A → Set (RestructuringPlan AR)}
    {M : TauCeti.Assignment AR ℝ} {B : InterdictionPlan A → TauCeti.Assignment AR ℝ}
    (hCompat : IsCompatibleBigM Y Z M B) {y : InterdictionPlan A} (hy : y ∈ Y)
    {z : RestructuringPlan AR} (hz : z ∈ Z y) :
    projectPlan z (minIndicatorPlan B y) = z := by
  funext x x' e; rw [projectPlan_apply]
  cases hze : z e
  · simp
  · simp [(minIndicatorPlan_eq_true_iff B y e).2 (hCompat.2.2.1 y hy z hz e hze)]

end ProjectionAndBigM

/-! ### Partial-information dual subproblem and exact LP duality -/

namespace RestructuringNetwork

section PartialInfoDual

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}

/-- Linearized partial-information dual constraints for `(π, θ)` at `(y, z, w)` under the terminal
gauge `π N.source = 1` and `π N.sink = 0`. -/
def IsPartialInfoDualFeasible (N : RestructuringNetwork V A AR)
    (y : InterdictionPlan A) (z w : RestructuringPlan AR) (π : V → ℝ)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) : Prop :=
  π N.source = 1 ∧ π N.sink = 0 ∧
    (∀ j (e : A N.source j), 1 - indicator (y e) ≤ π j + θ (Sum.inl e)) ∧
    (∀ i j (e : A i j), -indicator (y e) ≤ π j - π i + θ (Sum.inl e)) ∧
    (∀ i (e : A i N.sink), -indicator (y e) ≤ -π i + θ (Sum.inl e)) ∧
    (∀ j (e : AR N.source j), indicator (z e) + indicator (w e) - 1 ≤ π j + θ (Sum.inr e)) ∧
    (∀ i j (e : AR i j), indicator (z e) + indicator (w e) - 2 ≤ π j - π i + θ (Sum.inr e)) ∧
    (∀ i (e : AR i N.sink), indicator (z e) + indicator (w e) - 2 ≤ -π i + θ (Sum.inr e)) ∧ 0 ≤ θ

theorem isPartialInfoDualFeasible_def (N : RestructuringNetwork V A AR)
    (y : InterdictionPlan A) (z w : RestructuringPlan AR) (π : V → ℝ)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) : N.IsPartialInfoDualFeasible y z w π θ ↔
      π N.source = 1 ∧ π N.sink = 0 ∧
        (∀ j (e : A N.source j), 1 - indicator (y e) ≤ π j + θ (Sum.inl e)) ∧
        (∀ i j (e : A i j), -indicator (y e) ≤ π j - π i + θ (Sum.inl e)) ∧
        (∀ i (e : A i N.sink), -indicator (y e) ≤ -π i + θ (Sum.inl e)) ∧
        (∀ j (e : AR N.source j), indicator (z e) + indicator (w e) - 1 ≤ π j + θ (Sum.inr e)) ∧
        (∀ i j (e : AR i j), indicator (z e) + indicator (w e) - 2 ≤ π j - π i + θ (Sum.inr e)) ∧
        (∀ i (e : AR i N.sink), indicator (z e) + indicator (w e) - 2 ≤ -π i + θ (Sum.inr e)) ∧
        0 ≤ θ := by rfl

/-- Compact characterization of `IsPartialInfoDualFeasible` via `π N.source = 1, π N.sink = 0`. -/
theorem isPartialInfoDualFeasible_iff (N : RestructuringNetwork V A AR)
    (y : InterdictionPlan A) (z w : RestructuringPlan AR) (π : V → ℝ)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) :
    N.IsPartialInfoDualFeasible y z w π θ ↔ π N.source = 1 ∧ π N.sink = 0 ∧
      (∀ i j (e : A i j), -indicator (y e) ≤ π j - π i + θ (Sum.inl e)) ∧
      (∀ i j (e : AR i j), indicator (z e) + indicator (w e) - 2 ≤ π j - π i + θ (Sum.inr e)) ∧
      0 ≤ θ := by
  dsimp [IsPartialInfoDualFeasible]
  refine ⟨fun ⟨hs, ht, _, hA, _, _, hAR, _, hθ⟩ ↦ ⟨hs, ht, hA, hAR, hθ⟩,
    fun ⟨hs, ht, hA, hAR, hθ⟩ ↦ ⟨hs, ht, fun j e ↦ by linarith [hA N.source j e], hA,
      fun i e ↦ by linarith [hA i N.sink e], fun j e ↦ by linarith [hAR N.source j e], hAR,
      fun i e ↦ by linarith [hAR i N.sink e], hθ⟩⟩

private theorem cutPotential_sub_nonneg_of_not [DecidableEq V] {S : Finset V} {i j : V}
    (h : ¬(i ∈ S ∧ j ∉ S)) : 0 ≤ cutPotential S j - cutPotential S i := by
  by_cases hi : i ∈ S
  · have hj : j ∈ S := by by_contra hj; exact h ⟨hi, hj⟩
    simp [hi, hj]
  · simp [hi, cutPotential_nonneg]

/-- Any source-to-sink cut `S` yields a feasible pair
`(cutPotential S, activeCutArcIndicator y (projectPlan z w) S)`. -/
theorem isPartialInfoDualFeasible_activeCut [DecidableEq V] (N : RestructuringNetwork V A AR)
    (y : InterdictionPlan A) (z w : RestructuringPlan AR)
    {S : Finset V} (hs : N.source ∈ S) (ht : N.sink ∉ S) :
    N.IsPartialInfoDualFeasible y z w (cutPotential S)
      (activeCutArcIndicator y (projectPlan z w) S) := by
  rw [isPartialInfoDualFeasible_iff]
  refine ⟨cutPotential_of_mem hs, cutPotential_of_notMem ht, fun i j e ↦ ?_, fun i j e ↦ ?_,
    fun i j e ↦ activeCutArcIndicator_nonneg y (projectPlan z w) S e⟩
  · rw [activeCutArcIndicator_inl]; split_ifs with hij
    · simp [hij.1, hij.2]
    · linarith [cutPotential_sub_nonneg_of_not hij, indicator_nonneg (y e)]
  · rw [activeCutArcIndicator_inr, indicator_projectPlan_eq_max]; split_ifs with hij
    · rw [cutPotential_of_mem hij.1, cutPotential_of_notMem hij.2]
      linarith [le_max_right 0 (indicator (z e) + indicator (w e) - 1)]
    · linarith [cutPotential_sub_nonneg_of_not hij, indicator_le_one (z e), indicator_le_one (w e)]

variable [Fintype V] [∀ x x', Fintype (A x x')] [∀ x x', Fintype (AR x x')]
  (N : RestructuringNetwork V A AR)

/-- Unweighted dual objective summing `origCap e * θ (Sum.inl e)` and `restCap e * θ (Sum.inr e)`.
-/
def unweightedDualObj (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) : ℝ :=
  (∑ i, ∑ j, ∑ e : A i j, N.origCap e * θ (Sum.inl e)) +
    (∑ i, ∑ j, ∑ e : AR i j, N.restCap e * θ (Sum.inr e))

theorem unweightedDualObj_def (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) :
    N.unweightedDualObj θ = (∑ i, ∑ j, ∑ e : A i j, N.origCap e * θ (Sum.inl e)) +
      (∑ i, ∑ j, ∑ e : AR i j, N.restCap e * θ (Sum.inr e)) := by rfl

/-- Evaluating `unweightedDualObj` on `activeCutArcIndicator y z' S` gives the cut capacity. -/
theorem unweightedDualObj_activeCutArcIndicator [DecidableEq V]
    (y : InterdictionPlan A) (z' : RestructuringPlan AR) (S : Finset V) :
    N.unweightedDualObj (activeCutArcIndicator y z' S) =
      TauCeti.arrowSum (N.effectiveCap y z') S Sᶜ := by
  dsimp [unweightedDualObj]; rw [TauCeti.arrowSum_eq_sum_ite]
  simp only [Fintype.sum_sum_type, Finset.mem_compl, activeCutArcIndicator_inl,
    activeCutArcIndicator_inr, effectiveCap_inl, effectiveCap_inr, mul_ite, mul_zero,
    Finset.sum_add_distrib]

/-- Weak LP duality: every feasible `(π, θ)` for `(y, z, w)` bounds `maxFlowVal y (projectPlan z w)`
from above. -/
theorem maxFlowVal_le_unweightedDualObj {y : InterdictionPlan A} {z w : RestructuringPlan AR}
    {π : V → ℝ} {θ : TauCeti.Assignment (CombinedHom A AR) ℝ}
    (hfeas : N.IsPartialInfoDualFeasible y z w π θ) :
    N.maxFlowVal y (projectPlan z w) ≤ N.unweightedDualObj θ := by
  obtain ⟨hs, ht, hA, hAR, hθ⟩ := (N.isPartialInfoDualFeasible_iff y z w π θ).1 hfeas
  obtain ⟨f, -, hfv⟩ := N.exists_isMaximum_flow y (projectPlan z w)
  have hsum1 : ∑ v : V, π v * TauCeti.excessAt f.toFun v = -f.val := by
    classical
    rw [Fintype.sum_eq_single N.source]
    · rw [hs, one_mul, f.excessAt_source]
    · intro v hvs; by_cases hvt : v = N.sink
      · rw [hvt, ht, zero_mul]
      · rw [f.conserve v hvs hvt, mul_zero]
  have hsum2 : ∑ v : V, π v * TauCeti.excessAt f.toFun v =
      (∑ i, ∑ j, ∑ e : CombinedHom A AR i j, π j * f.toFun e) -
        (∑ i, ∑ j, ∑ e : CombinedHom A AR i j, π i * f.toFun e) := by
    simp only [TauCeti.excessAt_def, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  have hcomb : f.val = (∑ i, ∑ j, ∑ e : A i j, (π i - π j) * f.toFun (Sum.inl e)) +
      (∑ i, ∑ j, ∑ e : AR i j, (π i - π j) * f.toFun (Sum.inr e)) := by
    have hdiff : f.val = ∑ i, ∑ j, ∑ e : CombinedHom A AR i j, (π i - π j) * f.toFun e := by
      simp only [sub_mul, Finset.sum_sub_distrib]; linarith
    rw [hdiff]; simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
  rw [← hfv, hcomb]; dsimp [unweightedDualObj]
  refine add_le_add
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun e _ ↦ ?_)
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun e _ ↦ ?_)
  · have hfn := f.nonneg (Sum.inl e)
    have hfu : f.toFun (Sum.inl e) ≤ N.origCap e * (1 - indicator (y e)) := by
      simpa using f.le_upper (Sum.inl e)
    have hθn := hθ i j (Sum.inl e); have hdual := hA i j e
    cases hye : y e
    · simp only [hye, indicator_false, sub_zero, mul_one, neg_zero] at hfu hdual
      linarith [mul_le_mul_of_nonneg_right (show π i - π j ≤ θ (Sum.inl e) by linarith) hfn,
        mul_le_mul_of_nonneg_left hfu hθn]
    · simp only [hye, indicator_true, sub_self, mul_zero] at hfu
      rw [le_antisymm hfu hfn, mul_zero]; exact mul_nonneg (N.origCap_nonneg e) hθn
  · have hfn := f.nonneg (Sum.inr e)
    have hfu : f.toFun (Sum.inr e) ≤ N.restCap e * indicator (projectPlan z w e) := by
      simpa using f.le_upper (Sum.inr e)
    have hθn := hθ i j (Sum.inr e); have hdual := hAR i j e
    by_cases hzw : z e = true ∧ w e = true
    · rw [show projectPlan z w e = true by simp [hzw.1, hzw.2], indicator_true, mul_one] at hfu
      rw [hzw.1, hzw.2, indicator_true] at hdual
      linarith [mul_le_mul_of_nonneg_right (show π i - π j ≤ θ (Sum.inr e) by linarith) hfn,
        mul_le_mul_of_nonneg_left hfu hθn]
    · have hp : projectPlan z w e = false := by
        rw [projectPlan_apply, Bool.and_eq_false_iff]
        rcases Bool.eq_false_or_eq_true (z e) with hz | hz <;>
          rcases Bool.eq_false_or_eq_true (w e) with hw | hw <;> simp_all
      rw [hp, indicator_false, mul_zero] at hfu
      rw [le_antisymm hfu hfn, mul_zero]; exact mul_nonneg (N.restCap_nonneg e) hθn

/-- Strong LP duality attainment at an active minimum cut `(cutPotential S, activeCutArcIndicator)`.
-/
theorem exists_activeCut_partialInfoDual_eq_maxFlowVal [DecidableEq V]
    (y : InterdictionPlan A) (z w : RestructuringPlan AR) :
    ∃ S : Finset V, N.source ∈ S ∧ N.sink ∉ S ∧
      N.IsPartialInfoDualFeasible y z w (cutPotential S)
        (activeCutArcIndicator y (projectPlan z w) S) ∧
      N.unweightedDualObj (activeCutArcIndicator y (projectPlan z w) S) =
        N.maxFlowVal y (projectPlan z w) := by
  obtain ⟨S, hs, ht, hmax⟩ := N.exists_minCut_eq_maxFlowVal y (projectPlan z w)
  exact ⟨S, hs, ht, N.isPartialInfoDualFeasible_activeCut y z w hs ht,
    (N.unweightedDualObj_activeCutArcIndicator y (projectPlan z w) S).trans hmax.symm⟩

/-- Exact inner LP duality: the infimum of `N.unweightedDualObj θ` over feasible `(π, θ)` equals
`N.maxFlowVal y (projectPlan z w)`. -/
theorem sInf_partialInfoDual_eq_maxFlowVal (y : InterdictionPlan A) (z w : RestructuringPlan AR) :
    sInf {v : ℝ | ∃ π θ, N.IsPartialInfoDualFeasible y z w π θ ∧ N.unweightedDualObj θ = v} =
      N.maxFlowVal y (projectPlan z w) := by
  classical
  obtain ⟨S, -, -, hfeas, hobj⟩ := N.exists_activeCut_partialInfoDual_eq_maxFlowVal y z w
  have hmem : N.maxFlowVal y (projectPlan z w) ∈
      {v : ℝ | ∃ π θ, N.IsPartialInfoDualFeasible y z w π θ ∧ N.unweightedDualObj θ = v} :=
    ⟨cutPotential S, activeCutArcIndicator y (projectPlan z w) S, hfeas, hobj⟩
  have hlb : ∀ v ∈
      {v : ℝ | ∃ π θ, N.IsPartialInfoDualFeasible y z w π θ ∧ N.unweightedDualObj θ = v},
      N.maxFlowVal y (projectPlan z w) ≤ v := fun _ ⟨_, _, hf, hv⟩ ↦
    hv ▸ N.maxFlowVal_le_unweightedDualObj hf
  exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

private noncomputable def optDualPair (y : InterdictionPlan A) (z w : RestructuringPlan AR) :
    (V → ℝ) × TauCeti.Assignment (CombinedHom A AR) ℝ :=
  let _ := Classical.decEq V
  let S := Classical.choose (N.exists_activeCut_partialInfoDual_eq_maxFlowVal y z w)
  (cutPotential S, activeCutArcIndicator y (projectPlan z w) S)

private theorem optDualPair_spec (y : InterdictionPlan A) (z w : RestructuringPlan AR) :
    N.IsPartialInfoDualFeasible y z w (N.optDualPair y z w).1 (N.optDualPair y z w).2 ∧
      N.unweightedDualObj (N.optDualPair y z w).2 = N.maxFlowVal y (projectPlan z w) := by
  classical
  exact (Classical.choose_spec (N.exists_activeCut_partialInfoDual_eq_maxFlowVal y z w)).2.2

end PartialInfoDual

end RestructuringNetwork

/-! ### Full and partial enumeration master problems with projections -/

/-- The union `⋃ y ∈ Y, Z y` of all feasible restructuring plans across `Y`. -/
def allVisitedPool {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}
    (Y : Set (InterdictionPlan A)) (Z : InterdictionPlan A → Set (RestructuringPlan AR)) :
    Set (RestructuringPlan AR) := ⋃ y ∈ Y, Z y

theorem allVisitedPool_def {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}
    (Y : Set (InterdictionPlan A)) (Z : InterdictionPlan A → Set (RestructuringPlan AR)) :
    allVisitedPool Y Z = ⋃ y ∈ Y, Z y := by rfl

@[simp] theorem mem_allVisitedPool_iff {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}
    {Y : Set (InterdictionPlan A)} {Z : InterdictionPlan A → Set (RestructuringPlan AR)}
    {z : RestructuringPlan AR} :
    z ∈ allVisitedPool Y Z ↔ ∃ y ∈ Y, z ∈ Z y := by simp [allVisitedPool]

namespace RestructuringNetwork

section EnumerationMaster

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}
  [Fintype V] [∀ x x', Fintype (A x x')] [∀ x x', Fintype (AR x x')]
  (N : RestructuringNetwork V A AR)

/-- Feasibility of `(η, y, π, θ, w)` in the full-enumeration master problem with projections. -/
@[expose] def IsTlfFEwPFeasible (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR))
    (M : TauCeti.Assignment AR ℝ) (B : InterdictionPlan A → TauCeti.Assignment AR ℝ)
    (η : ℝ) (y : InterdictionPlan A) (π : RestructuringPlan AR → V → ℝ)
    (θ : RestructuringPlan AR → TauCeti.Assignment (CombinedHom A AR) ℝ)
    (w : RestructuringPlan AR) : Prop :=
  y ∈ Y ∧ IsBigMFeasible M B y w ∧ ∀ z ∈ allVisitedPool Y Z,
    N.unweightedDualObj (θ z) ≤ η ∧ N.IsPartialInfoDualFeasible y z w (π z) (θ z)

theorem isTlfFEwPFeasible_def (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR))
    (M : TauCeti.Assignment AR ℝ) (B : InterdictionPlan A → TauCeti.Assignment AR ℝ)
    (η : ℝ) (y : InterdictionPlan A) (π : RestructuringPlan AR → V → ℝ)
    (θ : RestructuringPlan AR → TauCeti.Assignment (CombinedHom A AR) ℝ)
    (w : RestructuringPlan AR) : N.IsTlfFEwPFeasible Y Z M B η y π θ w ↔
      y ∈ Y ∧ IsBigMFeasible M B y w ∧ ∀ z ∈ allVisitedPool Y Z,
        N.unweightedDualObj (θ z) ≤ η ∧ N.IsPartialInfoDualFeasible y z w (π z) (θ z) := by rfl

/-- Optimal objective value of the full-enumeration master problem with projections. -/
noncomputable def tlfFEwPOptVal (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR))
    (M : TauCeti.Assignment AR ℝ) (B : InterdictionPlan A → TauCeti.Assignment AR ℝ) : ℝ :=
  sInf {η : ℝ | ∃ y π θ w, N.IsTlfFEwPFeasible Y Z M B η y π θ w}

theorem tlfFEwPOptVal_def (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR))
    (M : TauCeti.Assignment AR ℝ) (B : InterdictionPlan A → TauCeti.Assignment AR ℝ) :
    N.tlfFEwPOptVal Y Z M B =
      sInf {η : ℝ | ∃ y π θ w, N.IsTlfFEwPFeasible Y Z M B η y π θ w} := by rfl

/-- Feasibility of `(η, y, π, θ, w)` in the partial-enumeration master problem over pool `P`. -/
@[expose] def IsTlfPEwPFeasible (Y : Set (InterdictionPlan A))
    (M : TauCeti.Assignment AR ℝ) (B : InterdictionPlan A → TauCeti.Assignment AR ℝ)
    {n : ℕ} (P : Fin n → RestructuringPlan AR) (η : ℝ) (y : InterdictionPlan A)
    (π : Fin n → V → ℝ) (θ : Fin n → TauCeti.Assignment (CombinedHom A AR) ℝ)
    (w : RestructuringPlan AR) : Prop :=
  y ∈ Y ∧ IsBigMFeasible M B y w ∧ ∀ k : Fin n,
    N.unweightedDualObj (θ k) ≤ η ∧ N.IsPartialInfoDualFeasible y (P k) w (π k) (θ k)

theorem isTlfPEwPFeasible_def (Y : Set (InterdictionPlan A))
    (M : TauCeti.Assignment AR ℝ) (B : InterdictionPlan A → TauCeti.Assignment AR ℝ)
    {n : ℕ} (P : Fin n → RestructuringPlan AR) (η : ℝ) (y : InterdictionPlan A)
    (π : Fin n → V → ℝ) (θ : Fin n → TauCeti.Assignment (CombinedHom A AR) ℝ)
    (w : RestructuringPlan AR) : N.IsTlfPEwPFeasible Y M B P η y π θ w ↔
      y ∈ Y ∧ IsBigMFeasible M B y w ∧ ∀ k : Fin n,
        N.unweightedDualObj (θ k) ≤ η ∧ N.IsPartialInfoDualFeasible y (P k) w (π k) (θ k) := by rfl

/-- Optimal objective value of the partial-enumeration master problem over pool `P`. -/
noncomputable def tlfPEwPOptVal (Y : Set (InterdictionPlan A))
    (M : TauCeti.Assignment AR ℝ) (B : InterdictionPlan A → TauCeti.Assignment AR ℝ)
    {n : ℕ} (P : Fin n → RestructuringPlan AR) : ℝ :=
  sInf {η : ℝ | ∃ y π θ w, N.IsTlfPEwPFeasible Y M B P η y π θ w}

theorem tlfPEwPOptVal_def (Y : Set (InterdictionPlan A))
    (M : TauCeti.Assignment AR ℝ) (B : InterdictionPlan A → TauCeti.Assignment AR ℝ)
    {n : ℕ} (P : Fin n → RestructuringPlan AR) : N.tlfPEwPOptVal Y M B P =
      sInf {η : ℝ | ∃ y π θ w, N.IsTlfPEwPFeasible Y M B P η y π θ w} := by rfl

variable {Y : Set (InterdictionPlan A)} {Z : InterdictionPlan A → Set (RestructuringPlan AR)}
  {M : TauCeti.Assignment AR ℝ} {B : InterdictionPlan A → TauCeti.Assignment AR ℝ}

/-- Every partial-enumeration feasible solution bounds the projected flow on `P k` from above. -/
theorem maxFlowVal_projectPlan_le_of_isTlfPEwPFeasible {n : ℕ} {P : Fin n → RestructuringPlan AR}
    {η : ℝ} {y : InterdictionPlan A} {π : Fin n → V → ℝ}
    {θ : Fin n → TauCeti.Assignment (CombinedHom A AR) ℝ} {w : RestructuringPlan AR}
    (hfeas : N.IsTlfPEwPFeasible Y M B P η y π θ w) (k : Fin n) :
    N.maxFlowVal y (projectPlan (P k) (minIndicatorPlan B y)) ≤ η :=
  (N.maxFlowVal_mono_restructuring y
    (projectPlan_mono_right (P k) (minIndicatorPlan_le_of_isBigMFeasible hfeas.2.1))).trans
    ((N.maxFlowVal_le_unweightedDualObj (hfeas.2.2 k).2).trans (hfeas.2.2 k).1)

private theorem bddBelow_tlfPEwP {n : ℕ} [NeZero n] (P : Fin n → RestructuringPlan AR) :
    BddBelow {η : ℝ | ∃ y π θ w, N.IsTlfPEwPFeasible Y M B P η y π θ w} :=
  ⟨0, fun _ ⟨_, _, _, _, hf⟩ ↦ (N.maxFlowVal_nonneg _ _).trans
    (N.maxFlowVal_projectPlan_le_of_isTlfPEwPFeasible hf 0)⟩

private theorem mk_tlfPEwP_feasible {n : ℕ} (P : Fin n → RestructuringPlan AR)
    {y : InterdictionPlan A} (hy : y ∈ Y) (hM : ∀ ⦃x x'⦄ (e : AR x x'), 0 < M e)
    (hBM : ∀ y ∈ Y, ∀ ⦃x x'⦄ (e : AR x x'), B y e ≤ M e) :
    ∃ π θ w, N.IsTlfPEwPFeasible Y M B P
      (sSup (Set.range fun k ↦ N.maxFlowVal y (projectPlan (P k) (minIndicatorPlan B y))))
      y π θ w :=
  let w := minIndicatorPlan B y
  ⟨fun k ↦ (N.optDualPair y (P k) w).1, fun k ↦ (N.optDualPair y (P k) w).2, w, hy,
    isBigMFeasible_minIndicatorPlan hM (hBM y hy), fun k ↦
      ⟨(N.optDualPair_spec y (P k) w).2 ▸ le_csSup (Set.toFinite _).bddAbove ⟨k, rfl⟩,
        (N.optDualPair_spec y (P k) w).1⟩⟩

/-- For any `y ∈ Y`, there exists a full-enumeration feasible witness `(π, θ, w)` attaining the
supremum of projected maximum flows over `allVisitedPool Y Z`. -/
theorem exists_isTlfFEwPFeasible_sSup {y : InterdictionPlan A} (hy : y ∈ Y)
    (hM : ∀ ⦃x x'⦄ (e : AR x x'), 0 < M e)
    (hBM : ∀ y ∈ Y, ∀ ⦃x x'⦄ (e : AR x x'), B y e ≤ M e) :
    ∃ π θ w, N.IsTlfFEwPFeasible Y Z M B
      (sSup ((fun z ↦ N.maxFlowVal y (projectPlan z (minIndicatorPlan B y))) ''
        allVisitedPool Y Z)) y π θ w :=
  let w := minIndicatorPlan B y
  ⟨fun z ↦ (N.optDualPair y z w).1, fun z ↦ (N.optDualPair y z w).2, w, hy,
    isBigMFeasible_minIndicatorPlan hM (hBM y hy), fun z hz ↦
      ⟨(N.optDualPair_spec y z w).2 ▸
        le_csSup ((Set.toFinite (allVisitedPool Y Z)).image _).bddAbove ⟨z, hz, rfl⟩,
        (N.optDualPair_spec y z w).1⟩⟩

/-- Attainment of the partial-enumeration master optimum when `Y` is nonempty and `n ≠ 0`. -/
theorem exists_opt_tlfPEwP {n : ℕ} [NeZero n] (P : Fin n → RestructuringPlan AR) (hY : Y.Nonempty)
    (hM : ∀ ⦃x x'⦄ (e : AR x x'), 0 < M e)
    (hBM : ∀ y ∈ Y, ∀ ⦃x x'⦄ (e : AR x x'), B y e ≤ M e) :
    ∃ y π θ w, N.IsTlfPEwPFeasible Y M B P (N.tlfPEwPOptVal Y M B P) y π θ w ∧
      N.tlfPEwPOptVal Y M B P =
        sSup (Set.range fun k ↦ N.maxFlowVal y (projectPlan (P k) (minIndicatorPlan B y))) := by
  let fPE := fun y ↦
    sSup (Set.range fun k ↦ N.maxFlowVal y (projectPlan (P k) (minIndicatorPlan B y)))
  obtain ⟨y₀, hy₀, hmin⟩ := Set.exists_min_image Y fPE (Set.toFinite Y) hY
  obtain ⟨π₀, θ₀, w₀, hfeas₀⟩ := N.mk_tlfPEwP_feasible P hy₀ hM hBM
  have hlb : ∀ η ∈ {η : ℝ | ∃ y π θ w, N.IsTlfPEwPFeasible Y M B P η y π θ w}, fPE y₀ ≤ η :=
    fun _ ⟨y, _, _, _, hf⟩ ↦ (hmin y hf.1).trans (csSup_le ⟨_, ⟨0, rfl⟩⟩
      fun _ ⟨k, hk⟩ ↦ hk ▸ N.maxFlowVal_projectPlan_le_of_isTlfPEwPFeasible hf k)
  have heq : N.tlfPEwPOptVal Y M B P = fPE y₀ := le_antisymm
    (csInf_le ⟨fPE y₀, hlb⟩ ⟨y₀, π₀, θ₀, w₀, hfeas₀⟩)
    (le_csInf ⟨fPE y₀, y₀, π₀, θ₀, w₀, hfeas₀⟩ hlb)
  exact ⟨y₀, π₀, θ₀, w₀, heq.symm ▸ hfeas₀, heq⟩

/-- Explicit closed-form minimax characterization of `tlfPEwPOptVal`. -/
theorem tlfPEwPOptVal_eq {n : ℕ} [NeZero n] (P : Fin n → RestructuringPlan AR) (hY : Y.Nonempty)
    (hM : ∀ ⦃x x'⦄ (e : AR x x'), 0 < M e)
    (hBM : ∀ y ∈ Y, ∀ ⦃x x'⦄ (e : AR x x'), B y e ≤ M e) :
    N.tlfPEwPOptVal Y M B P = sInf ((fun y ↦ sSup (Set.range fun k ↦
      N.maxFlowVal y (projectPlan (P k) (minIndicatorPlan B y)))) '' Y) := by
  let fPE := fun y ↦
    sSup (Set.range fun k ↦ N.maxFlowVal y (projectPlan (P k) (minIndicatorPlan B y)))
  obtain ⟨y₀, _, _, _, hfeas₀, heq₀⟩ := N.exists_opt_tlfPEwP P hY hM hBM
  refine le_antisymm (le_csInf (hY.image fPE) ?_)
    (heq₀ ▸ csInf_le ((Set.toFinite Y).image fPE).bddBelow ⟨y₀, hfeas₀.1, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨π, θ, w, hf⟩ := N.mk_tlfPEwP_feasible P hy hM hBM
  exact csInf_le (N.bddBelow_tlfPEwP P) ⟨y, π, θ, w, hf⟩

/-- Attainment of the full-enumeration master optimum when `Y` and every `Z y` are nonempty. -/
theorem exists_opt_tlfFEwP (hY : Y.Nonempty) (hZ : ∀ y ∈ Y, (Z y).Nonempty)
    (hM : ∀ ⦃x x'⦄ (e : AR x x'), 0 < M e)
    (hBM : ∀ y ∈ Y, ∀ ⦃x x'⦄ (e : AR x x'), B y e ≤ M e) :
    ∃ y π θ w, N.IsTlfFEwPFeasible Y Z M B (N.tlfFEwPOptVal Y Z M B) y π θ w ∧
      N.tlfFEwPOptVal Y Z M B =
        sSup ((fun z ↦ N.maxFlowVal y (projectPlan z (minIndicatorPlan B y))) ''
          allVisitedPool Y Z) := by
  have ⟨y₁, hy₁⟩ := hY; have ⟨z₁, hz₁⟩ := hZ y₁ hy₁
  have hPoolNE : (allVisitedPool Y Z).Nonempty := ⟨z₁, mem_allVisitedPool_iff.2 ⟨y₁, hy₁, hz₁⟩⟩
  let fFE := fun y ↦
    sSup ((fun z ↦ N.maxFlowVal y (projectPlan z (minIndicatorPlan B y))) '' allVisitedPool Y Z)
  obtain ⟨y₀, hy₀, hmin⟩ := Set.exists_min_image Y fFE (Set.toFinite Y) hY
  obtain ⟨π₀, θ₀, w₀, hfeas₀⟩ := N.exists_isTlfFEwPFeasible_sSup (Z := Z) hy₀ hM hBM
  have hlb : ∀ η ∈ {η : ℝ | ∃ y π θ w, N.IsTlfFEwPFeasible Y Z M B η y π θ w}, fFE y₀ ≤ η :=
    fun _ ⟨y, _, _, _, hf⟩ ↦ (hmin y hf.1).trans (csSup_le (hPoolNE.image _)
      fun _ ⟨z, hz, hzv⟩ ↦ hzv ▸ (N.maxFlowVal_mono_restructuring y
        (projectPlan_mono_right z (minIndicatorPlan_le_of_isBigMFeasible hf.2.1))).trans
        ((N.maxFlowVal_le_unweightedDualObj (hf.2.2 z hz).2).trans (hf.2.2 z hz).1))
  have heq : N.tlfFEwPOptVal Y Z M B = fFE y₀ := le_antisymm
    (csInf_le ⟨fFE y₀, hlb⟩ ⟨y₀, π₀, θ₀, w₀, hfeas₀⟩)
    (le_csInf ⟨fFE y₀, y₀, π₀, θ₀, w₀, hfeas₀⟩ hlb)
  exact ⟨y₀, π₀, θ₀, w₀, heq.symm ▸ hfeas₀, heq⟩

/-- Explicit closed-form minimax characterization of `tlfFEwPOptVal`. -/
theorem tlfFEwPOptVal_eq (hY : Y.Nonempty) (hZ : ∀ y ∈ Y, (Z y).Nonempty)
    (hM : ∀ ⦃x x'⦄ (e : AR x x'), 0 < M e)
    (hBM : ∀ y ∈ Y, ∀ ⦃x x'⦄ (e : AR x x'), B y e ≤ M e) :
    N.tlfFEwPOptVal Y Z M B = sInf ((fun y ↦
      sSup ((fun z ↦ N.maxFlowVal y (projectPlan z (minIndicatorPlan B y))) ''
        allVisitedPool Y Z)) '' Y) := by
  let fFE := fun y ↦
    sSup ((fun z ↦ N.maxFlowVal y (projectPlan z (minIndicatorPlan B y))) ''
      allVisitedPool Y Z)
  have ⟨y₁, hy₁⟩ := hY; have ⟨z₁, hz₁⟩ := hZ y₁ hy₁
  have hz₁P : z₁ ∈ allVisitedPool Y Z := mem_allVisitedPool_iff.2 ⟨y₁, hy₁, hz₁⟩
  obtain ⟨y₀, _, _, _, hfeas₀, heq₀⟩ := N.exists_opt_tlfFEwP hY hZ hM hBM
  have hBdd : BddBelow {η : ℝ | ∃ y π θ w, N.IsTlfFEwPFeasible Y Z M B η y π θ w} :=
    ⟨0, fun _ ⟨_, _, _, _, hf⟩ ↦ (N.maxFlowVal_nonneg _ _).trans
      ((N.maxFlowVal_le_unweightedDualObj (hf.2.2 z₁ hz₁P).2).trans (hf.2.2 z₁ hz₁P).1)⟩
  refine le_antisymm (le_csInf (hY.image fFE) ?_)
    (heq₀ ▸ csInf_le ((Set.toFinite Y).image fFE).bddBelow ⟨y₀, hfeas₀.1, rfl⟩)
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨π, θ, w, hf⟩ := N.exists_isTlfFEwPFeasible_sSup (Z := Z) hy hM hBM
  exact csInf_le hBdd ⟨y, π, θ, w, hf⟩

/-- Solution restriction from the full-enumeration master problem to any subset pool `P`. -/
theorem IsTlfFEwPFeasible.restrict_to_partial {n : ℕ} {P : Fin n → RestructuringPlan AR}
    (hP : ∀ k, P k ∈ allVisitedPool Y Z) {η : ℝ} {y : InterdictionPlan A}
    {π : RestructuringPlan AR → V → ℝ}
    {θ : RestructuringPlan AR → TauCeti.Assignment (CombinedHom A AR) ℝ}
    {w : RestructuringPlan AR} (hfeas : N.IsTlfFEwPFeasible Y Z M B η y π θ w) :
    N.IsTlfPEwPFeasible Y M B P η y (fun k ↦ π (P k)) (fun k ↦ θ (P k)) w :=
  ⟨hfeas.1, hfeas.2.1, fun k ↦ hfeas.2.2 (P k) (hP k)⟩

/-- Lower-bound property of partial enumeration: for any nonempty indexed subset `P` of
`allVisitedPool Y Z`, `tlfPEwPOptVal` is at most `tlfFEwPOptVal`. -/
theorem tlfPEwPOptVal_le_tlfFEwPOptVal {n : ℕ} [NeZero n] {P : Fin n → RestructuringPlan AR}
    (hP : ∀ k, P k ∈ allVisitedPool Y Z) (hY : Y.Nonempty) (hZ : ∀ y ∈ Y, (Z y).Nonempty)
    (hw : ∀ y ∈ Y, ∃ w, IsBigMFeasible M B y w) :
    N.tlfPEwPOptVal Y M B P ≤ N.tlfFEwPOptVal Y Z M B := by
  have ⟨y₀, hy₀⟩ := hY; have ⟨z₀, hz₀⟩ := hZ y₀ hy₀; have ⟨w₀, hw₀⟩ := hw y₀ hy₀
  obtain ⟨zMax, -, hMax⟩ := Set.exists_max_image (allVisitedPool Y Z)
    (fun z ↦ N.maxFlowVal y₀ (projectPlan z w₀)) (Set.toFinite _)
    ⟨z₀, mem_allVisitedPool_iff.2 ⟨y₀, hy₀, hz₀⟩⟩
  have hNE : {η : ℝ | ∃ y π θ w, N.IsTlfFEwPFeasible Y Z M B η y π θ w}.Nonempty :=
    ⟨N.maxFlowVal y₀ (projectPlan zMax w₀), y₀, fun z ↦ (N.optDualPair y₀ z w₀).1,
      fun z ↦ (N.optDualPair y₀ z w₀).2, w₀, hy₀, hw₀, fun z hz ↦
        ⟨(N.optDualPair_spec y₀ z w₀).2 ▸ hMax z hz, (N.optDualPair_spec y₀ z w₀).1⟩⟩
  exact csInf_le_csInf (N.bddBelow_tlfPEwP P) hNE fun η ⟨y, π, θ, w, hf⟩ ↦
    ⟨y, fun k ↦ π (P k), fun k ↦ θ (P k), w, hf.restrict_to_partial N hP⟩

/-- Under `IsCompatibleBigM Y Z M B`, `tlfFEwPOptVal` equals `bilevelOptVal`. -/
theorem tlfFEwPOptVal_eq_bilevelOptVal (hCompat : IsCompatibleBigM Y Z M B)
    (hY : Y.Nonempty) (hZ : ∀ y ∈ Y, (Z y).Nonempty) :
    N.tlfFEwPOptVal Y Z M B = N.bilevelOptVal Y Z := by
  rw [N.tlfFEwPOptVal_eq hY hZ hCompat.1 hCompat.2.1, bilevelOptVal_def]
  have ⟨y₀, hy₀⟩ := hY; have ⟨z₀, hz₀⟩ := hZ y₀ hy₀
  have hPoolNE : (allVisitedPool Y Z).Nonempty := ⟨z₀, mem_allVisitedPool_iff.2 ⟨y₀, hy₀, hz₀⟩⟩
  congr 1; ext v; simp only [Set.mem_image]
  have hSupEq : ∀ y ∈ Y,
      sSup ((fun z ↦ N.maxFlowVal y (projectPlan z (minIndicatorPlan B y))) ''
        allVisitedPool Y Z) = N.optResponseVal Z y := fun y hy ↦ le_antisymm
    (csSup_le (hPoolNE.image _) fun _ ⟨z, hzP, hzv⟩ ↦ by
      obtain ⟨y₁, hy₁, hz₁⟩ := mem_allVisitedPool_iff.1 hzP
      exact hzv ▸ N.maxFlowVal_le_optResponseVal (hCompat.2.2.2 y₁ hy₁ z hz₁ y hy))
    (N.optResponseVal_le (hZ y hy) fun z hz ↦ by
      rw [← hCompat.projectPlan_minIndicatorPlan_eq_self hy hz]
      exact le_csSup ((Set.toFinite (allVisitedPool Y Z)).image _).bddAbove
        ⟨z, mem_allVisitedPool_iff.2 ⟨y, hy, hz⟩, rfl⟩)
  exact ⟨fun ⟨y, hy, hv⟩ ↦ ⟨y, hy, (hSupEq y hy).symm.trans hv⟩,
    fun ⟨y, hy, hv⟩ ↦ ⟨y, hy, (hSupEq y hy).trans hv⟩⟩

/-- Under `IsCompatibleBigM Y Z M B`, the full-enumeration master problem with partial-information
projections has the same optimal objective value as the full-enumeration formulation without
projections (`tlfFEOptVal`). -/
theorem tlfFEwPOptVal_eq_tlfFEOptVal (hCompat : IsCompatibleBigM Y Z M B)
    (hY : Y.Nonempty) (hZ : ∀ y ∈ Y, (Z y).Nonempty) :
    N.tlfFEwPOptVal Y Z M B = N.tlfFEOptVal Y Z :=
  (N.tlfFEwPOptVal_eq_bilevelOptVal hCompat hY hZ).trans
    (N.tlfFEOptVal_eq_bilevelOptVal hY hZ).symm

end EnumerationMaster

end RestructuringNetwork

end Papers.arxiv_2011_07093
