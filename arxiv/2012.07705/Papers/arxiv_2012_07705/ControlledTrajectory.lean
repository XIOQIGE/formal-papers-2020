/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Adriano Festa, Luciano
   Marzufero, "A hybrid control framework for an optimal visiting problem", arXiv:2012.07705v1,
   https://arxiv.org/abs/2012.07705, DOI: https://doi.org/10.1016/j.ifacol.2021.08.505. Original
   paper copyright (c) 2020 Fabio Bagagiolo, Adriano Festa, Luciano Marzufero, licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Controlled Carathéodory Trajectories and Target-Visiting Memory Dynamics

Foundational dynamical infrastructure for hybrid optimal visiting and time-dependent optimal
stopping problems on Euclidean spaces (`arXiv:2012.07705`):
1. **Bounded uniformly continuous functions (`\mathrm{BUC}(E)`) and moduli**:
   `IsBoundedUniformContinuousOn`, `uniformContinuousInState_iff_exists_modulus`.
2. **Admissible measurable controls (`\mathcal{A}`)**: `admissibleControls`, `constControl`,
   `concatControl`, `seqConcatControl`, `aestronglyMeasurable_of_mem_admissibleControls`.
3. **Controlled Carathéodory trajectories, Grönwall, and piecewise-constant approximation**:
   `driftBound`, `trajectory`, constant-control derivatives, flow/concatenation, linear growth,
   Grönwall, and `exists_piecewiseConst_admissibleControls_tendsto`.
4. **Exact target-visiting hybrid memory dynamics**: `visitingMemory`, switch bound
   `visitingMemory_switches_le`, and `visitingTrajectory`.

## Main declarations

* `IsBoundedUniformContinuousOn`, `uniformContinuousInState_iff_exists_modulus`
* `admissibleControls`, `constControl`, `concatControl`, `seqConcatControl`,
  `aestronglyMeasurable_of_mem_admissibleControls`
* `driftBound`, `trajectory`, `isCaratheodoryLipschitzOn_control`,
  `hasDerivWithinAt_trajectory_constControl_Ici`, `trajectory_flow`,
  `norm_trajectory_sub_le`, `norm_trajectory_sub_trajectory_le`,
  `IsPiecewiseConstControlOn`, `exists_piecewiseConst_admissibleControls_tendsto`
* `visitingMemory`, `visitingMemory_switches_le`, `visitingTrajectory`,
  `visitingTrajectory_eq_add_intervalIntegral`, `eqOn_visitingTrajectory_of_eq_add_intervalIntegral`

## Source correspondence

From `IFACProc_definitiva.tex` (`arXiv:2012.07705`, Section 2):
* Admissible controls `\mathcal{A}` (lines 218, 321): `admissibleControls`.
* Target-visiting hybrid system `\eqref{eq_stato}` (lines 208–229): `visitingMemory`,
  `visitingMemory_switches_le`, `visitingTrajectory`, `visitingTrajectory_eq_add_intervalIntegral`,
  `ae_hasDerivAt_visitingTrajectory`, `eqOn_visitingTrajectory_of_eq_add_intervalIntegral`.
* System `\eqref{system}` and drift bound `\eqref{firstest}` (lines 312–334):
  `driftBound`, `trajectory`, `norm_trajectory_sub_le`.
* Running-cost state modulus and `\mathrm{BUC}(E)` (lines 344–352):
  `IsBoundedUniformContinuousOn`, `uniformContinuousInState_iff_exists_modulus`.
* Grönwall trajectory estimate (lines 359–362): `norm_trajectory_sub_trajectory_le`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology Uniformity

namespace Papers.arxiv_2012_07705

/-! ### Bounded uniformly continuous functions (`BUC(E)`) and running-cost modulus -/

section BUC
section General
variable {α β : Type*} [UniformSpace α] [PseudoMetricSpace β] {E : Set α} {g g₁ g₂ : α → β}

/-- A map `g : α → β` belongs to `\mathrm{BUC}(E)` if `g '' E` is bounded and `g` is uniformly
continuous on `E`. -/
@[expose] def IsBoundedUniformContinuousOn (E : Set α) (g : α → β) : Prop :=
  Bornology.IsBounded (g '' E) ∧ UniformContinuousOn g E
theorem isBoundedUniformContinuousOn_def (E : Set α) (g : α → β) :
    IsBoundedUniformContinuousOn E g = (Bornology.IsBounded (g '' E) ∧ UniformContinuousOn g E) :=
  rfl
@[simp, grind =] theorem isBoundedUniformContinuousOn_iff :
    IsBoundedUniformContinuousOn E g ↔ Bornology.IsBounded (g '' E) ∧ UniformContinuousOn g E :=
  Iff.rfl

/-- Metric boundedness of `g '' E` for `g ∈ \mathrm{BUC}(E)`. -/
theorem IsBoundedUniformContinuousOn.isBounded (hg : IsBoundedUniformContinuousOn E g) :
    Bornology.IsBounded (g '' E) := hg.1
/-- Uniform continuity on `E` for `g ∈ \mathrm{BUC}(E)`. -/
theorem IsBoundedUniformContinuousOn.uniformContinuousOn (hg : IsBoundedUniformContinuousOn E g) :
    UniformContinuousOn g E := hg.2
/-- Continuity on `E` for `g ∈ \mathrm{BUC}(E)`. -/
theorem IsBoundedUniformContinuousOn.continuousOn (hg : IsBoundedUniformContinuousOn E g) :
    ContinuousOn g E := hg.2.continuousOn

/-- Congruence on `E` preserves `IsBoundedUniformContinuousOn`. -/
theorem IsBoundedUniformContinuousOn.congr (hg : IsBoundedUniformContinuousOn E g₁)
    (h : EqOn g₁ g₂ E) : IsBoundedUniformContinuousOn E g₂ := by
  refine ⟨by rw [← h.image_eq]; exact hg.1, uniformContinuousOn_iff_restrict.mpr ?_⟩
  simpa only [domRestrict_eq_domRestrict_iff.mpr h.symm] using
    uniformContinuousOn_iff_restrict.mp hg.2

/-- Constant functions belong to `\mathrm{BUC}(E)`. -/
theorem isBoundedUniformContinuousOn_const (E : Set α) (c : β) :
    IsBoundedUniformContinuousOn E (fun _ ↦ c) :=
  ⟨Bornology.isBounded_singleton.subset (image_subset_iff.mpr fun _ _ ↦ rfl),
    uniformContinuous_const.uniformContinuousOn⟩
end General

private lemma isBounded_norm_le_of_image {α F : Type*} [SeminormedAddCommGroup F]
    {E : Set α} {g : α → F} (hg : Bornology.IsBounded (g '' E)) :
    ∃ M ≥ 0, ∀ x ∈ E, ‖g x‖ ≤ M := by
  obtain ⟨R, hR⟩ := hg.subset_closedBall 0
  refine ⟨max R 0, le_max_right R 0, fun x hx ↦ ?_⟩
  have hmem := hR (mem_image_of_mem g hx); rw [Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem.trans (le_max_left R 0)
private lemma isBounded_image_of_norm_le {α F : Type*} [SeminormedAddCommGroup F]
    {E : Set α} {g : α → F} (M : ℝ) (hM : ∀ x ∈ E, ‖g x‖ ≤ M) :
    Bornology.IsBounded (g '' E) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : F)]; refine ⟨M, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]; exact hM x hx

section Seminormed
variable {α F : Type*} [UniformSpace α] [SeminormedAddCommGroup F] {E : Set α} {g g₁ g₂ : α → F}

/-- Negation preserves `IsBoundedUniformContinuousOn`. -/
theorem IsBoundedUniformContinuousOn.neg (hg : IsBoundedUniformContinuousOn E g) :
    IsBoundedUniformContinuousOn E (fun x ↦ -g x) := by
  obtain ⟨M, _, hM⟩ := isBounded_norm_le_of_image hg.1
  exact ⟨isBounded_image_of_norm_le M fun x hx ↦ by simpa only [norm_neg] using hM x hx,
    uniformContinuousOn_iff_restrict.mpr (uniformContinuousOn_iff_restrict.mp hg.2).neg⟩
/-- Pointwise addition preserves `IsBoundedUniformContinuousOn`. -/
theorem IsBoundedUniformContinuousOn.add (hg₁ : IsBoundedUniformContinuousOn E g₁)
    (hg₂ : IsBoundedUniformContinuousOn E g₂) :
    IsBoundedUniformContinuousOn E (fun x ↦ g₁ x + g₂ x) := by
  obtain ⟨M₁, _, hM₁⟩ := isBounded_norm_le_of_image hg₁.1
  obtain ⟨M₂, _, hM₂⟩ := isBounded_norm_le_of_image hg₂.1
  exact ⟨isBounded_image_of_norm_le (M₁ + M₂) fun x hx ↦
      (norm_add_le _ _).trans (add_le_add (hM₁ x hx) (hM₂ x hx)),
    uniformContinuousOn_iff_restrict.mpr ((uniformContinuousOn_iff_restrict.mp hg₁.2).add
      (uniformContinuousOn_iff_restrict.mp hg₂.2))⟩
/-- Pointwise subtraction preserves `IsBoundedUniformContinuousOn`. -/
theorem IsBoundedUniformContinuousOn.sub (hg₁ : IsBoundedUniformContinuousOn E g₁)
    (hg₂ : IsBoundedUniformContinuousOn E g₂) :
    IsBoundedUniformContinuousOn E (fun x ↦ g₁ x - g₂ x) := by
  simpa only [sub_eq_add_neg] using hg₁.add hg₂.neg

/-- Pointwise scalar multiplication of `c ∈ \mathrm{BUC}(E, ℝ)` and `g ∈ \mathrm{BUC}(E, F)`. -/
theorem IsBoundedUniformContinuousOn.smul [NormedSpace ℝ F] {c : α → ℝ}
    (hc : IsBoundedUniformContinuousOn E c) (hg : IsBoundedUniformContinuousOn E g) :
    IsBoundedUniformContinuousOn E (fun x ↦ c x • g x) := by
  obtain ⟨Mc, hMc0, hMc⟩ := isBounded_norm_le_of_image hc.1
  obtain ⟨Mg, _, hMg⟩ := isBounded_norm_le_of_image hg.1
  refine ⟨isBounded_image_of_norm_le (Mc * Mg) fun x hx ↦ by
      rw [norm_smul]; exact mul_le_mul (hMc x hx) (hMg x hx) (norm_nonneg _) hMc0, ?_⟩
  rw [uniformContinuousOn_iff_restrict,
    (𝓤 ↥E).basis_sets.uniformContinuous_iff Metric.uniformity_basis_dist]
  intro ε hε
  obtain ⟨Uc, hUc, hUc_d⟩ := ((𝓤 ↥E).basis_sets.uniformContinuous_iff
    Metric.uniformity_basis_dist).mp (uniformContinuousOn_iff_restrict.mp hc.2)
    (ε / (2 * (Mg + 1))) (by positivity)
  obtain ⟨Ug, hUg, hUg_d⟩ := ((𝓤 ↥E).basis_sets.uniformContinuous_iff
    Metric.uniformity_basis_dist).mp (uniformContinuousOn_iff_restrict.mp hg.2)
    (ε / (2 * (Mc + 1))) (by positivity)
  refine ⟨Uc ∩ Ug, Filter.inter_mem hUc hUg, fun x y hxy ↦ ?_⟩
  have h1 : ‖c x - c y‖ < ε / (2 * (Mg + 1)) := dist_eq_norm (c x) (c y) ▸ hUc_d x y hxy.1
  have h2 : ‖g x - g y‖ < ε / (2 * (Mc + 1)) := dist_eq_norm (g x) (g y) ▸ hUg_d x y hxy.2
  change dist (c x • g x) (c y • g y) < ε
  rw [dist_eq_norm, show c x • g x - c y • g y = (c x - c y) • g x + c y • (g x - g y) by
    rw [sub_smul, smul_sub]; abel]
  have hMg_lt : ‖g x‖ ≤ Mg + 1 := (hMg x x.2).trans (by linarith)
  have hMc_lt : ‖c y‖ ≤ Mc + 1 := (hMc y y.2).trans (by linarith)
  calc ‖(c x - c y) • g x + c y • (g x - g y)‖
    _ ≤ ‖c x - c y‖ * ‖g x‖ + ‖c y‖ * ‖g x - g y‖ := by
        simpa only [norm_smul] using norm_add_le ((c x - c y) • g x) (c y • (g x - g y))
    _ ≤ ‖c x - c y‖ * (Mg + 1) + (Mc + 1) * ‖g x - g y‖ := by gcongr
    _ < (ε / (2 * (Mg + 1))) * (Mg + 1) + (Mc + 1) * (ε / (2 * (Mc + 1))) :=
        add_lt_add (mul_lt_mul_of_pos_right h1 (by linarith))
          (mul_lt_mul_of_pos_left h2 (by linarith))
    _ = ε := by field_simp [show Mg + 1 ≠ 0 by linarith, show Mc + 1 ≠ 0 by linarith]; ring
/-- Constant scalar multiplication preserves `IsBoundedUniformContinuousOn`. -/
theorem IsBoundedUniformContinuousOn.const_smul [NormedSpace ℝ F]
    (hg : IsBoundedUniformContinuousOn E g) (c : ℝ) :
    IsBoundedUniformContinuousOn E (fun x ↦ c • g x) :=
  (isBoundedUniformContinuousOn_const E c).smul hg
end Seminormed

section RealOps
variable {α : Type*} [UniformSpace α] {E : Set α} {g g₁ g₂ : α → ℝ}

/-- Pointwise absolute value on `ℝ` preserves `IsBoundedUniformContinuousOn`. -/
theorem IsBoundedUniformContinuousOn.abs (hg : IsBoundedUniformContinuousOn E g) :
    IsBoundedUniformContinuousOn E (fun x ↦ |g x|) := by
  obtain ⟨M, _, hM⟩ := isBounded_norm_le_of_image hg.1
  refine ⟨isBounded_image_of_norm_le M fun x hx ↦ ?_,
    uniformContinuous_norm.comp_uniformContinuousOn hg.2⟩
  simpa only [Real.norm_eq_abs, abs_abs] using hM x hx
/-- Pointwise minimum of real-valued functions preserves `IsBoundedUniformContinuousOn`. -/
theorem IsBoundedUniformContinuousOn.min (hg₁ : IsBoundedUniformContinuousOn E g₁)
    (hg₂ : IsBoundedUniformContinuousOn E g₂) :
    IsBoundedUniformContinuousOn E (fun x ↦ min (g₁ x) (g₂ x)) := by
  refine (((hg₁.add hg₂).sub (hg₁.sub hg₂).abs).const_smul (2⁻¹ : ℝ)).congr fun x _ ↦ ?_
  dsimp only [smul_eq_mul]; rcases le_total (g₁ x) (g₂ x) with hle | hle
  · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
/-- Pointwise `Finset.inf'` over a nonempty finite family preserves
`IsBoundedUniformContinuousOn`. -/
theorem isBoundedUniformContinuousOn_finsetInf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g : ι → α → ℝ} (hg : ∀ i ∈ s, IsBoundedUniformContinuousOn E (g i)) :
    IsBoundedUniformContinuousOn E (fun x ↦ s.inf' hs (fun i ↦ g i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.inf'_singleton] using hg i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
    exact ((hg i (Finset.mem_cons_self i t)).min
      (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))).congr
      fun x _ ↦ (Finset.inf'_cons hne (fun j ↦ g j x)).symm
end RealOps

/-- Equivalence between uniform continuity of a bounded running cost `ℓ` in the state variable
uniformly over `(a, t) ∈ A × [0, T]` and existence of a nonnegative monotone modulus of continuity
`ω` continuous from the right at `0` with `ω 0 = 0`. -/
theorem uniformContinuousInState_iff_exists_modulus {d m : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin m))} {T : ℝ}
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ → ℝ}
    (hA_ne : A.Nonempty) (hT : 0 ≤ T)
    (hℓ_bdd : Bornology.IsBounded
      ((fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) × ℝ ↦ ℓ q.1 q.2.1 q.2.2) ''
        (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))) :
    (∀ ε > 0, ∃ δ > 0, ∀ x y, ‖x - y‖ < δ →
      ∀ a ∈ A, ∀ t ∈ Set.Icc 0 T, |ℓ x a t - ℓ y a t| < ε) ↔
    (∃ ω : ℝ → ℝ, ω 0 = 0 ∧ ContinuousWithinAt ω (Set.Ici 0) 0 ∧
      MonotoneOn ω (Set.Ici 0) ∧ (∀ r ≥ 0, 0 ≤ ω r) ∧
      ∀ x y, ∀ a ∈ A, ∀ t ∈ Set.Icc 0 T, |ℓ x a t - ℓ y a t| ≤ ω ‖x - y‖) := by
  constructor
  · intro huc; classical
    obtain ⟨a₀, ha₀⟩ := hA_ne; obtain ⟨M, _, hM_raw⟩ := isBounded_norm_le_of_image hℓ_bdd
    have hM (x : EuclideanSpace ℝ (Fin d)) {a : EuclideanSpace ℝ (Fin m)} (ha : a ∈ A)
        {t : ℝ} (ht : t ∈ Set.Icc 0 T) : |ℓ x a t| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM_raw (x, a, t) ⟨trivial, ha, ht⟩
    let S (r : ℝ) : Set ℝ := {v | ∃ x y, ∃ a ∈ A, ∃ t ∈ Set.Icc 0 T,
      ‖x - y‖ ≤ r ∧ v = |ℓ x a t - ℓ y a t|}
    have hS_ne {r : ℝ} (hr : 0 ≤ r) : (S r).Nonempty :=
      ⟨0, 0, 0, a₀, ha₀, 0, ⟨le_rfl, hT⟩, by simpa only [sub_self, norm_zero] using hr, by simp⟩
    have hS_bdd (r : ℝ) : BddAbove (S r) := ⟨2 * M, by
      rintro v ⟨x, y, a, ha, t, ht, -, rfl⟩
      linarith [abs_sub (ℓ x a t) (ℓ y a t), hM x ha ht, hM y ha ht]⟩
    let ω (r : ℝ) : ℝ := if r < 0 then 0 else sSup (S r)
    have hω_eq {r : ℝ} (hr : 0 ≤ r) : ω r = sSup (S r) := ite_eq_right (not_lt.mpr hr)
    have hω_nn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ ω r := by
      rw [hω_eq hr]; exact le_csSup (hS_bdd r) ⟨0, 0, a₀, ha₀, 0, ⟨le_rfl, hT⟩,
        by simpa only [sub_self, norm_zero] using hr, by simp⟩
    have hω0 : ω 0 = 0 := le_antisymm (by
      rw [hω_eq le_rfl]; refine csSup_le (hS_ne le_rfl) ?_; rintro v ⟨x, y, -, -, -, -, hxy, rfl⟩
      simp [sub_eq_zero.mp (norm_le_zero_iff.mp hxy)]) (hω_nn 0 le_rfl)
    refine ⟨ω, hω0, Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_,
      fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ ?_, hω_nn, fun x y a ha t ht ↦ ?_⟩
    · obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 2) (half_pos hε); refine ⟨δ, hδ, fun r hr hdist ↦ ?_⟩
      have hr0 : 0 ≤ r := hr
      have hr_lt : r < δ := by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hr0] using hdist
      have hω_le : ω r ≤ ε / 2 := by
        rw [hω_eq hr0]; refine csSup_le (hS_ne hr0) ?_; rintro v ⟨x, y, a, ha, t, ht, hxy, rfl⟩
        exact (hδ_uc x y (hxy.trans_lt hr_lt) a ha t ht).le
      rw [hω0, Real.dist_eq, sub_zero, abs_of_nonneg (hω_nn r hr0)]; linarith
    · rw [hω_eq hr₁, hω_eq hr₂]; refine csSup_le_csSup (hS_bdd r₂) (hS_ne hr₁) ?_
      rintro v ⟨x, y, a, ha, t, ht, hxy, rfl⟩; exact ⟨x, y, a, ha, t, ht, hxy.trans hr₁₂, rfl⟩
    · rw [hω_eq (norm_nonneg _)]; exact le_csSup (hS_bdd ‖x - y‖) ⟨x, y, a, ha, t, ht, le_rfl, rfl⟩
  · rintro ⟨ω, hω0, hω_cont, -, hω_nn, hω_le⟩ ε hε
    obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousWithinAt_iff.mp hω_cont ε hε
    refine ⟨δ, hδ, fun x y hxy a ha t ht ↦ (hω_le x y a ha t ht).trans_lt ?_⟩
    have hlt := hδ_cont (norm_nonneg _)
      (by simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hxy)
    rwa [hω0, Real.dist_eq, sub_zero, abs_of_nonneg (hω_nn _ (norm_nonneg _))] at hlt
end BUC

/-! ### Admissible measurable controls (`\mathcal{A}`) -/

section AdmissibleControls
variable {m : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))} {α β : ℝ → EuclideanSpace ℝ (Fin m)}

/-- Admissible controls `\mathcal{A}` taking values in `A` and Borel measurable on `[0, +∞)`. -/
@[expose] def admissibleControls (A : Set (EuclideanSpace ℝ (Fin m))) :
    Set (ℝ → EuclideanSpace ℝ (Fin m)) :=
  {α | Measurable (Set.domRestrict (Set.Ici (0 : ℝ)) α) ∧ Set.MapsTo α (Set.Ici (0 : ℝ)) A}
theorem admissibleControls_def (A : Set (EuclideanSpace ℝ (Fin m))) :
    admissibleControls A = {α | Measurable (Set.domRestrict (Set.Ici (0 : ℝ)) α) ∧
      Set.MapsTo α (Set.Ici (0 : ℝ)) A} := rfl
@[simp, grind =] theorem mem_admissibleControls_iff : α ∈ admissibleControls A ↔
    Measurable (Set.domRestrict (Set.Ici (0 : ℝ)) α) ∧ Set.MapsTo α (Set.Ici (0 : ℝ)) A := Iff.rfl

/-- Constant control equal to `a` at all times. -/
@[expose] def constControl (a : EuclideanSpace ℝ (Fin m)) : ℝ → EuclideanSpace ℝ (Fin m) :=
  fun _ ↦ a
theorem constControl_def (a : EuclideanSpace ℝ (Fin m)) : constControl a = fun _ ↦ a := rfl
@[simp, grind =] theorem constControl_apply (a : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    constControl a s = a := rfl
/-- Any constant control with value `a ∈ A` belongs to `admissibleControls A`. -/
theorem constControl_mem_admissibleControls {a : EuclideanSpace ℝ (Fin m)} (ha : a ∈ A) :
    constControl a ∈ admissibleControls A := ⟨measurable_const, fun _ _ ↦ ha⟩

/-- Concatenation of two controls at `t₁`: follows `α` on `(-∞, t₁)` and `β` on `[t₁, +∞)`. -/
noncomputable def concatControl (t₁ : ℝ) (α β : ℝ → EuclideanSpace ℝ (Fin m)) :
    ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ if s < t₁ then α s else β s
theorem concatControl_def (t₁ : ℝ) (α β : ℝ → EuclideanSpace ℝ (Fin m)) :
    concatControl t₁ α β = fun s ↦ if s < t₁ then α s else β s := by rfl
@[simp] theorem concatControl_of_lt {t₁ s : ℝ} (α β : ℝ → EuclideanSpace ℝ (Fin m)) (hs : s < t₁) :
    concatControl t₁ α β s = α s := ite_eq_left hs
@[simp] theorem concatControl_of_ge {t₁ s : ℝ} (α β : ℝ → EuclideanSpace ℝ (Fin m)) (hs : t₁ ≤ s) :
    concatControl t₁ α β s = β s := ite_eq_right (not_lt.mpr hs)
/-- Concatenation of two admissible controls at `t₁` remains in `admissibleControls A`. -/
theorem concatControl_mem_admissibleControls (t₁ : ℝ)
    (hα : α ∈ admissibleControls A) (hβ : β ∈ admissibleControls A) :
    concatControl t₁ α β ∈ admissibleControls A := by
  refine ⟨Measurable.ite (measurableSet_Iio.preimage measurable_subtype_coe) hα.1 hβ.1,
    fun s hs ↦ ?_⟩
  dsimp only [concatControl]; split_ifs; exacts [hα.2 hs, hβ.2 hs]

/-- Countable concatenation of controls `αs` along monotone instants `ts`, with fallback `a₀`. -/
noncomputable def seqConcatControl (ts : ℕ → ℝ)
    (αs : ℕ → ℝ → EuclideanSpace ℝ (Fin m)) (a₀ : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    EuclideanSpace ℝ (Fin m) := by
  classical exact if h : ∃ k, s ∈ Set.Ico (ts k) (ts (k + 1)) then αs (Nat.find h) s else a₀
/-- Evaluation of `seqConcatControl` on `[ts k, ts (k + 1))` when `ts` is monotone. -/
theorem seqConcatControl_of_mem_Ico {ts : ℕ → ℝ} (hts : Monotone ts)
    (αs : ℕ → ℝ → EuclideanSpace ℝ (Fin m)) (a₀ : EuclideanSpace ℝ (Fin m))
    {k : ℕ} {s : ℝ} (hs : s ∈ Set.Ico (ts k) (ts (k + 1))) :
    seqConcatControl ts αs a₀ s = αs k s := by
  classical
  have hex : ∃ j, s ∈ Set.Ico (ts j) (ts (j + 1)) := ⟨k, hs⟩; have hspec := Nat.find_spec hex
  have heq : Nat.find hex = k := by
    rcases lt_trichotomy (Nat.find hex) k with hlt | rfl | hgt
    · linarith [hts (Nat.succ_le_of_lt hlt), hspec.2, hs.1]
    · rfl
    · linarith [hts (Nat.succ_le_of_lt hgt), hs.2, hspec.1]
  simp only [seqConcatControl, dite_eq_left hex, heq]
/-- Outside `⋃ k, [ts k, ts (k + 1))`, `seqConcatControl` evaluates to `a₀`. -/
theorem seqConcatControl_of_not_exists_mem_Ico (ts : ℕ → ℝ)
    (αs : ℕ → ℝ → EuclideanSpace ℝ (Fin m)) (a₀ : EuclideanSpace ℝ (Fin m))
    {s : ℝ} (hs : ¬ ∃ k, s ∈ Set.Ico (ts k) (ts (k + 1))) :
    seqConcatControl ts αs a₀ s = a₀ := by classical exact dite_eq_right hs
/-- Countable monotone concatenation of admissible controls belongs to `admissibleControls A`. -/
theorem seqConcatControl_mem_admissibleControls {ts : ℕ → ℝ} (hts : Monotone ts)
    {αs : ℕ → ℝ → EuclideanSpace ℝ (Fin m)} (hαs : ∀ k, αs k ∈ admissibleControls A)
    {a₀ : EuclideanSpace ℝ (Fin m)} (ha₀ : a₀ ∈ A) :
    seqConcatControl ts αs a₀ ∈ admissibleControls A := by
  classical
  refine ⟨?_, fun s hs ↦ ?_⟩
  · let approx : ℕ → Set.Ici (0 : ℝ) → EuclideanSpace ℝ (Fin m) :=
      Nat.rec (fun _ ↦ a₀) fun n g x ↦ if (x : ℝ) ∈ Set.Ico (ts n) (ts (n + 1)) then
        Set.domRestrict (Set.Ici (0 : ℝ)) (αs n) x else g x
    have hmeas (n : ℕ) : Measurable (approx n) := by
      induction n with
      | zero => exact measurable_const
      | succ n ih =>
        exact Measurable.ite (measurableSet_Ico.preimage measurable_subtype_coe) (hαs n).1 ih
    refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.mpr fun x ↦ ?_)
    by_cases hex : ∃ k, (x : ℝ) ∈ Set.Ico (ts k) (ts (k + 1))
    · obtain ⟨k, hk⟩ := hex
      have heq : Set.domRestrict (Set.Ici (0 : ℝ)) (seqConcatControl ts αs a₀) x = αs k x :=
        seqConcatControl_of_mem_Ico hts αs a₀ hk
      rw [heq]
      have hconst (d : ℕ) : approx (k + 1 + d) x = αs k x := by
        induction d with
        | zero => exact ite_eq_left hk
        | succ d ih =>
          have hnot : (x : ℝ) ∉ Set.Ico (ts (k + 1 + d)) (ts (k + 1 + d + 1)) := fun hm ↦ by
            have hle : ts (k + 1) ≤ ts (k + 1 + d) := hts (Nat.le_add_right _ _)
            linarith [hk.2, hm.1]
          exact (ite_eq_right hnot).trans ih
      refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn ↦ ?_
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; exact hconst d
    · have heq : Set.domRestrict (Set.Ici (0 : ℝ)) (seqConcatControl ts αs a₀) x = a₀ :=
        seqConcatControl_of_not_exists_mem_Ico ts αs a₀ hex
      rw [heq]
      have hconst (n : ℕ) : approx n x = a₀ := by
        induction n with
        | zero => rfl
        | succ n ih => exact (ite_eq_right fun h ↦ hex ⟨n, h⟩).trans ih
      exact tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ hconst n
  · by_cases hex : ∃ k, s ∈ Set.Ico (ts k) (ts (k + 1))
    · obtain ⟨k, hk⟩ := hex; rw [seqConcatControl_of_mem_Ico hts αs a₀ hk]; exact (hαs k).2 hs
    · rw [seqConcatControl_of_not_exists_mem_Ico ts αs a₀ hex]; exact ha₀

private lemma measurable_max_zero_comp (hα : α ∈ admissibleControls A) :
    Measurable (fun s : ℝ ↦ α (max s 0)) := by
  have hm : Measurable (fun s : ℝ ↦ max s 0) := measurable_id.max measurable_const
  exact hα.1.comp (Measurable.subtype_mk (h := fun s ↦ le_max_right s 0) hm)
/-- Any `α ∈ admissibleControls A` is Lebesgue a.e. strongly measurable on `[a, b]` for `0 ≤ a`. -/
theorem aestronglyMeasurable_of_mem_admissibleControls (hα : α ∈ admissibleControls A)
    {a b : ℝ} (ha : 0 ≤ a) : AEStronglyMeasurable α (volume.restrict (Set.Icc a b)) := by
  refine (measurable_max_zero_comp hα).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact congrArg α (max_eq_left (ha.trans hs.1))
end AdmissibleControls

/-! ### Controlled Carathéodory trajectories, Grönwall bounds, and piecewise-constant controls -/

section ControlledTrajectory
variable {d m : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
  {T T₁ T₂ L t t₁ s τ : ℝ} {x z : EuclideanSpace ℝ (Fin d)}
  {a : EuclideanSpace ℝ (Fin m)} {α β : ℝ → EuclideanSpace ℝ (Fin m)}

/-- Uniform drift bound `M = sup_{(z, a) ∈ ℝ^d × A} ‖f z a‖` of `f` over `ℝ^d × A`. -/
noncomputable def driftBound (A : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦ ‖f p.1 p.2‖) ''
    (Set.univ ×ˢ A))

theorem driftBound_def (A : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)) :
    driftBound A f =
      sSup ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦ ‖f p.1 p.2‖) ''
        (Set.univ ×ˢ A)) := by rfl

/-- Nonnegativity of `driftBound`. -/
theorem driftBound_nonneg (A : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)) :
    0 ≤ driftBound A f := by
  rw [driftBound_def]; refine Real.sSup_nonneg ?_; rintro _ ⟨_, -, rfl⟩; exact norm_nonneg _

private lemma bddAbove_driftSet
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A))) :
    BddAbove ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦ ‖f p.1 p.2‖) ''
      (Set.univ ×ˢ A)) := by
  obtain ⟨M, _, hM⟩ := isBounded_norm_le_of_image hf_bdd
  exact ⟨M, by rintro _ ⟨p, hp, rfl⟩; exact hM p hp⟩

/-- Pointwise bound `‖f x a‖ ≤ driftBound A f` for `a ∈ A` when `f` is bounded on `ℝ^d × A`. -/
theorem norm_le_driftBound (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (x : EuclideanSpace ℝ (Fin d)) (ha : a ∈ A) : ‖f x a‖ ≤ driftBound A f := by
  rw [driftBound_def]; exact le_csSup (bddAbove_driftSet hf_bdd) ⟨(x, a), ⟨trivial, ha⟩, rfl⟩

/-- Least-upper-bound characterization of `driftBound` on nonempty `A`. -/
theorem driftBound_le_iff (hA_ne : A.Nonempty)
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A))) {C : ℝ} :
    driftBound A f ≤ C ↔ ∀ x, ∀ a ∈ A, ‖f x a‖ ≤ C := by
  obtain ⟨a₀, ha₀⟩ := hA_ne
  rw [driftBound_def, csSup_le_iff (bddAbove_driftSet hf_bdd)
    ⟨‖f 0 a₀‖, (0, a₀), ⟨trivial, ha₀⟩, rfl⟩]
  exact ⟨fun h x a ha ↦ h ‖f x a‖ ⟨(x, a), ⟨trivial, ha⟩, rfl⟩,
    fun h _ ⟨p, hp, hfp⟩ ↦ hfp ▸ h p.1 p.2 hp.2⟩

private lemma continuousOn_state_slice
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (z : EuclideanSpace ℝ (Fin d)) : ContinuousOn (f z) A :=
  hf_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ha ↦ ⟨trivial, ha⟩

/-- A controlled vector field `(s, z) ↦ f z (α s)` with `α ∈ admissibleControls A` is
$L^1$-Carathéodory-Lipschitz on `[t, T]` whenever `0 ≤ t ≤ T`. -/
theorem isCaratheodoryLipschitzOn_control (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hL : 0 ≤ L) (hf_lip : ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hα : α ∈ admissibleControls A) :
    ODE.IsCaratheodoryLipschitzOn (fun s z ↦ f z (α s)) t T (fun _ ↦ L) := by
  have hmeas_z (z : EuclideanSpace ℝ (Fin d)) :
      AEStronglyMeasurable (fun s ↦ f z (α s)) (volume.restrict (Set.Icc t T)) := by
    have hg := (continuousOn_state_slice hf_cont z).comp_continuous
      continuous_subtype_val Subtype.prop
    have hα_sub : Measurable (fun s : ℝ ↦ (⟨α (max s 0), hα.2 (le_max_right s 0)⟩ : A)) :=
      Measurable.subtype_mk (h := fun s ↦ hα.2 (le_max_right s 0)) (measurable_max_zero_comp hα)
    refine (hg.measurable.comp hα_sub).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact congrArg (f z) (congrArg α (max_eq_left (ht0.trans hs.1)))
  refine ⟨htT, integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne),
    Eventually.of_forall fun _ ↦ hL, hmeas_z,
    (integrableOn_const (C := driftBound A f) (hs := isCompact_Icc.measure_lt_top.ne)).mono'
      (hmeas_z 0) ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact norm_le_driftBound hf_bdd 0 (hα.2 (ht0.trans hs.1))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs x y
    exact hf_lip x y (α s) (hα.2 (ht0.trans hs.1))

/-- Controlled Carathéodory trajectory `s ↦ y_{(x, t)}(s; α)` on `[t, T]`. -/
noncomputable def trajectory
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ L ≥ 0, ODE.IsCaratheodoryLipschitzOn (fun s z ↦ f z (α s)) t T (fun _ ↦ L) then
    (Classical.choose_spec h).2.forwardSol x else fun _ ↦ x

private lemma trajectory_eq_chosen
    (h : ∃ L ≥ 0, ODE.IsCaratheodoryLipschitzOn (fun s z ↦ f z (α s)) t T (fun _ ↦ L)) :
    trajectory f T x t α = (Classical.choose_spec h).2.forwardSol x := by
  classical exact dite_eq_left h

@[simp, grind =] theorem trajectory_initial
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (T : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin m)) :
    trajectory f T x t α t = x := by
  classical
  by_cases h : ∃ L ≥ 0, ODE.IsCaratheodoryLipschitzOn (fun s z ↦ f z (α s)) t T (fun _ ↦ L)
  · rw [trajectory_eq_chosen h]; exact (Classical.choose_spec h).2.forwardSol_initial x
  · have hneg : trajectory f T x t α = fun _ ↦ x := dite_eq_right h
    rw [hneg]

private lemma eq_add_integral_right_of_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {g : ℝ → E} {y : ℝ → E} (htt₁ : t ≤ t₁) (ht₁s : t₁ ≤ s) (hsT : s ≤ T)
    (hint : IntegrableOn g (Set.Icc t T)) (h_t₁ : y t₁ = x₀ + ∫ u in t..t₁, g u)
    (h_s : y s = x₀ + ∫ u in t..s, g u) : y s = y t₁ + ∫ u in t₁..s, g u := by
  have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le htt₁).mpr
    (hint.mono_set (Icc_subset_Icc_right (ht₁s.trans hsT)))
  have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁s).mpr
    (hint.mono_set (Icc_subset_Icc htt₁ hsT))
  rw [h_s, h_t₁, ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]; abel

section StandingDrift
variable (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
  (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
  (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
include hf_cont hf_bdd hf_lip
private lemma exists_caratheodory_control (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hα : α ∈ admissibleControls A) :
    ∃ L ≥ 0, ODE.IsCaratheodoryLipschitzOn (fun s z ↦ f z (α s)) t T (fun _ ↦ L) := by
  obtain ⟨L, hL, hlip⟩ := hf_lip
  exact ⟨L, hL.le, isCaratheodoryLipschitzOn_control ht0 htT hf_cont hf_bdd hL.le hlip hα⟩

/-- Continuity of `trajectory` on `[t, T]`. -/
theorem continuousOn_trajectory (ht0 : 0 ≤ t) (htT : t ≤ T) (hα : α ∈ admissibleControls A) :
    ContinuousOn (trajectory f T x t α) (Set.Icc t T) := by
  have h := exists_caratheodory_control hf_cont hf_bdd hf_lip ht0 htT hα
  exact trajectory_eq_chosen h ▸ (Classical.choose_spec h).2.continuousOn_forwardSol x
/-- Absolute continuity of `trajectory` on `[t, T]`. -/
theorem absolutelyContinuousOnInterval_trajectory (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hα : α ∈ admissibleControls A) :
    AbsolutelyContinuousOnInterval (trajectory f T x t α) t T := by
  have h := exists_caratheodory_control hf_cont hf_bdd hf_lip ht0 htT hα
  exact trajectory_eq_chosen h ▸
    (Classical.choose_spec h).2.absolutelyContinuousOnInterval_forwardSol x
/-- Integral equation satisfied by `trajectory` on `[t, T]`. -/
theorem trajectory_eq_add_intervalIntegral (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hα : α ∈ admissibleControls A) :
    ∀ s ∈ Set.Icc t T, trajectory f T x t α s =
      x + ∫ r in t..s, f (trajectory f T x t α r) (α r) := by
  have h := exists_caratheodory_control hf_cont hf_bdd hf_lip ht0 htT hα
  exact trajectory_eq_chosen h ▸ (Classical.choose_spec h).2.forwardSol_eq_add_intervalIntegral x
/-- Almost-everywhere differential equation satisfied by `trajectory` on `[t, T]`. -/
theorem ae_hasDerivAt_trajectory (ht0 : 0 ≤ t) (htT : t ≤ T) (hα : α ∈ admissibleControls A) :
    ∀ᵐ s ∂volume.restrict (Set.Icc t T),
      HasDerivAt (trajectory f T x t α) (f (trajectory f T x t α s) (α s)) s := by
  have h := exists_caratheodory_control hf_cont hf_bdd hf_lip ht0 htT hα
  exact trajectory_eq_chosen h ▸ (Classical.choose_spec h).2.ae_hasDerivAt_forwardSol x
/-- Uniqueness of continuous integral solutions on `[t, T]`. -/
theorem eqOn_trajectory_of_eq_add_intervalIntegral {y : ℝ → EuclideanSpace ℝ (Fin d)}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hα : α ∈ admissibleControls A)
    (hy_cont : ContinuousOn y (Set.Icc t T))
    (hy_sol : ∀ s ∈ Set.Icc t T, y s = x + ∫ r in t..s, f (y r) (α r)) :
    Set.EqOn y (trajectory f T x t α) (Set.Icc t T) := by
  have h := exists_caratheodory_control hf_cont hf_bdd hf_lip ht0 htT hα
  exact trajectory_eq_chosen h ▸
    (Classical.choose_spec h).2.eqOn_forwardSol_of_eq_add_intervalIntegral hy_cont hy_sol

/-- Classical within-interval derivative on `[t, T]` of `trajectory` under `constControl a`. -/
theorem hasDerivWithinAt_trajectory_constControl (ht0 : 0 ≤ t) (htT : t ≤ T) (ha : a ∈ A)
    (hs : s ∈ Set.Icc t T) :
    HasDerivWithinAt (trajectory f T x t (constControl a))
      (f (trajectory f T x t (constControl a) s) a) (Set.Icc t T) s := by
  have hα := constControl_mem_admissibleControls ha
  let y := trajectory f T x t (constControl a)
  let yMap : C(Set.Icc t T, EuclideanSpace ℝ (Fin d)) :=
    ⟨Set.domRestrict (Set.Icc t T) y, continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_trajectory hf_cont hf_bdd hf_lip ht0 htT hα)⟩
  let gExt (r : ℝ) := f (IccExtend htT yMap r) a
  have hgExt_cont : Continuous gExt :=
    (hf_cont.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, ha⟩).comp
      yMap.continuous.Icc_extend'
  have hd_full := (hgExt_cont.integral_hasStrictDerivAt t s).hasDerivAt.const_add x
  have hgExt_eq {u : ℝ} (hu : u ∈ Set.Icc t T) : y u = x + ∫ r in t..u, gExt r := by
    change trajectory f T x t (constControl a) u = _
    rw [trajectory_eq_add_intervalIntegral (x := x) hf_cont hf_bdd hf_lip ht0 htT hα u hu]
    congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hu.1] at hr
    simp only [constControl_apply, gExt, yMap, IccExtend_of_mem htT _ ⟨hr.1, hr.2.trans hu.2⟩]; rfl
  have hgExt_s : gExt s = f (y s) a := by simp only [gExt, yMap, IccExtend_of_mem htT _ hs]; rfl
  rw [← hgExt_s]; exact hd_full.hasDerivWithinAt.congr (fun u hu ↦ hgExt_eq hu) (hgExt_eq hs)

/-- Classical interior derivative on `(t, T)` of `trajectory` under `constControl a`. -/
theorem hasDerivAt_trajectory_constControl (ht0 : 0 ≤ t) (ha : a ∈ A) (hs : s ∈ Set.Ioo t T) :
    HasDerivAt (trajectory f T x t (constControl a))
      (f (trajectory f T x t (constControl a) s) a) s :=
  (hasDerivWithinAt_trajectory_constControl hf_cont hf_bdd hf_lip ht0 (hs.1.trans hs.2).le ha
    (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
/-- Right-hand derivative at `t < T` of `trajectory` under `constControl a`. -/
theorem hasDerivWithinAt_trajectory_constControl_Ici (ht0 : 0 ≤ t) (htT : t < T) (ha : a ∈ A) :
    HasDerivWithinAt (trajectory f T x t (constControl a)) (f x a) (Set.Ici t) t := by
  have hd := hasDerivWithinAt_trajectory_constControl (x := x) hf_cont hf_bdd hf_lip ht0 htT.le ha
    (left_mem_Icc.mpr htT.le)
  rw [trajectory_initial] at hd; exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE htT)

/-- Almost-everywhere control congruence on `[t, T]` preserves `trajectory` on `[t, T]`. -/
theorem trajectory_congr_ae_Icc (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hα : α ∈ admissibleControls A) (hβ : β ∈ admissibleControls A)
    (hae : α =ᵐ[volume.restrict (Set.Icc t T)] β) :
    Set.EqOn (trajectory f T x t α) (trajectory f T x t β) (Set.Icc t T) := by
  refine eqOn_trajectory_of_eq_add_intervalIntegral hf_cont hf_bdd hf_lip ht0 htT hβ
    (continuousOn_trajectory hf_cont hf_bdd hf_lip ht0 htT hα) fun s hs ↦ ?_
  rw [trajectory_eq_add_intervalIntegral (x := x) hf_cont hf_bdd hf_lip ht0 htT hα s hs]
  congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with r hr hrs
  rw [uIoc_of_le hs.1] at hrs; rw [hr ⟨hrs.1.le, hrs.2.trans hs.2⟩]
/-- Control congruence on `[t, T)` preserves `trajectory` on `[t, T]`. -/
theorem trajectory_congr_Ico (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hα : α ∈ admissibleControls A) (hβ : β ∈ admissibleControls A)
    (hcongr : Set.EqOn α β (Set.Ico t T)) :
    Set.EqOn (trajectory f T x t α) (trajectory f T x t β) (Set.Icc t T) := by
  refine trajectory_congr_ae_Icc hf_cont hf_bdd hf_lip ht0 htT hα hβ ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [show ∀ᵐ r : ℝ, r ≠ T by simp [ae_iff, measure_singleton]] with r hrT hr
  exact hcongr ⟨hr.1, hr.2.lt_of_ne hrT⟩
/-- Horizon independence of `trajectory` on `[t, T₁]` for `t ≤ T₁ ≤ T₂`. -/
theorem trajectory_horizon_congr (ht0 : 0 ≤ t) (htT₁ : t ≤ T₁) (hT₁₂ : T₁ ≤ T₂)
    (hα : α ∈ admissibleControls A) (hs : s ∈ Set.Icc t T₁) :
    trajectory f T₁ x t α s = trajectory f T₂ x t α s :=
  (eqOn_trajectory_of_eq_add_intervalIntegral hf_cont hf_bdd hf_lip ht0 htT₁ hα
    ((continuousOn_trajectory hf_cont hf_bdd hf_lip ht0 (htT₁.trans hT₁₂) hα).mono
      (Icc_subset_Icc_right hT₁₂))
    (fun r hr ↦ trajectory_eq_add_intervalIntegral (x := x) hf_cont hf_bdd hf_lip ht0
      (htT₁.trans hT₁₂) hα r ⟨hr.1, hr.2.trans hT₁₂⟩) hs).symm

/-- Semiflow cocycle property of `trajectory` at intermediate time `t₁ ∈ [t, T]`. -/
theorem trajectory_flow (ht0 : 0 ≤ t) (htt₁ : t ≤ t₁) (ht₁T : t₁ ≤ T)
    (hα : α ∈ admissibleControls A) (hs : s ∈ Set.Icc t₁ T) :
    trajectory f T (trajectory f T x t α t₁) t₁ α s = trajectory f T x t α s := by
  have htT : t ≤ T := htt₁.trans ht₁T
  obtain ⟨L, hL, hlip⟩ := hf_lip
  have hint := (isCaratheodoryLipschitzOn_control ht0 htT hf_cont hf_bdd hL.le hlip hα
    ).integrableOn_comp (continuousOn_trajectory (x := x) hf_cont hf_bdd ⟨L, hL, hlip⟩ ht0 htT hα)
  exact (eqOn_trajectory_of_eq_add_intervalIntegral hf_cont hf_bdd ⟨L, hL, hlip⟩ (ht0.trans htt₁)
    ht₁T hα ((continuousOn_trajectory (x := x) hf_cont hf_bdd ⟨L, hL, hlip⟩ ht0 htT hα).mono
      (Icc_subset_Icc_left htt₁))
    (fun r hr ↦ eq_add_integral_right_of_split htt₁ hr.1 hr.2 hint
      (trajectory_eq_add_intervalIntegral (x := x) hf_cont hf_bdd ⟨L, hL, hlip⟩ ht0 htT hα t₁
        ⟨htt₁, ht₁T⟩)
      (trajectory_eq_add_intervalIntegral (x := x) hf_cont hf_bdd ⟨L, hL, hlip⟩ ht0 htT hα r
        ⟨htt₁.trans hr.1, hr.2⟩)) hs).symm
/-- Before switching instant `t₁`, `trajectory` under `concatControl t₁ α β` agrees with `α`. -/
theorem trajectory_concatControl_left (ht0 : 0 ≤ t) (htt₁ : t ≤ t₁) (ht₁T : t₁ ≤ T)
    (hα : α ∈ admissibleControls A) (hβ : β ∈ admissibleControls A) (hs : s ∈ Set.Icc t t₁) :
    trajectory f T x t (concatControl t₁ α β) s = trajectory f T x t α s := by
  have hcat := concatControl_mem_admissibleControls t₁ hα hβ
  rw [← trajectory_horizon_congr (x := x) hf_cont hf_bdd hf_lip ht0 htt₁ ht₁T hcat hs,
    ← trajectory_horizon_congr (x := x) hf_cont hf_bdd hf_lip ht0 htt₁ ht₁T hα hs]
  exact trajectory_congr_Ico hf_cont hf_bdd hf_lip ht0 htt₁ hcat hα
    (fun r hr ↦ concatControl_of_lt α β hr.2) hs
/-- From `t₁` onward, `trajectory` under `concatControl t₁ α β` continues under `β`. -/
theorem trajectory_concatControl_right (ht0 : 0 ≤ t) (htt₁ : t ≤ t₁) (ht₁T : t₁ ≤ T)
    (hα : α ∈ admissibleControls A) (hβ : β ∈ admissibleControls A) (hs : s ∈ Set.Icc t₁ T) :
    trajectory f T x t (concatControl t₁ α β) s =
      trajectory f T (trajectory f T x t α t₁) t₁ β s := by
  have hcat := concatControl_mem_admissibleControls t₁ hα hβ
  rw [← trajectory_flow (x := x) hf_cont hf_bdd hf_lip ht0 htt₁ ht₁T hcat hs,
    trajectory_concatControl_left hf_cont hf_bdd hf_lip ht0 htt₁ ht₁T hα hβ ⟨htt₁, le_rfl⟩]
  exact trajectory_congr_Ico hf_cont hf_bdd hf_lip (ht0.trans htt₁) ht₁T hcat hβ
    (fun r hr ↦ concatControl_of_ge α β hr.1) hs
/-- Linear drift displacement bound `‖y_{(x, t)}(s; α) - x‖ ≤ M (s - t)` (`\eqref{firstest}`). -/
theorem norm_trajectory_sub_le (ht0 : 0 ≤ t) (htT : t ≤ T) (hα : α ∈ admissibleControls A)
    (hs : s ∈ Set.Icc t T) : ‖trajectory f T x t α s - x‖ ≤ driftBound A f * (s - t) := by
  have heq := trajectory_eq_add_intervalIntegral (x := x) hf_cont hf_bdd hf_lip ht0 htT hα s hs
  rw [show trajectory f T x t α s - x = ∫ r in t..s, f (trajectory f T x t α r) (α r) by
    rw [heq]; abel]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_).trans_eq
    (by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)])
  rw [uIoc_of_le hs.1] at hr; exact norm_le_driftBound hf_bdd _ (hα.2 (ht0.trans hr.1.le))
end StandingDrift

/-- State-and-time Grönwall perturbation bound on `[max t τ, T]` (lines 359–362). -/
theorem norm_trajectory_sub_trajectory_le (ht : t ∈ Set.Icc 0 T) (hτ : τ ∈ Set.Icc 0 T)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hL : 0 < L) (hf_lipL : ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hα : α ∈ admissibleControls A) (hs : s ∈ Set.Icc (max t τ) T) :
    ‖trajectory f T x t α s - trajectory f T z τ α s‖ ≤
      Real.exp (L * (T - max t τ)) * (‖x - z‖ + driftBound A f * |t - τ|) := by
  let m₀ := max t τ
  have hm₀0 : 0 ≤ m₀ := ht.1.trans (le_max_left t τ)
  have hm₀T : m₀ ≤ T := max_le ht.2 hτ.2
  have hf_lip : ∃ L' > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L' * ‖x - y‖ := ⟨L, hL, hf_lipL⟩
  have hcara := isCaratheodoryLipschitzOn_control hm₀0 hm₀T hf_cont hf_bdd hL.le hf_lipL hα
  have hflow_int (w : EuclideanSpace ℝ (Fin d)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T)
      (ht₀m : t₀ ≤ m₀) (r : ℝ) (hr : r ∈ Set.Icc m₀ T) :
      trajectory f T w t₀ α r = trajectory f T w t₀ α m₀ +
        ∫ u in m₀..r, f (trajectory f T w t₀ α u) (α u) := by
    rw [← trajectory_flow (x := w) hf_cont hf_bdd hf_lip ht₀.1 ht₀m hm₀T hα hr,
      trajectory_eq_add_intervalIntegral (x := trajectory f T w t₀ α m₀) hf_cont hf_bdd hf_lip
        hm₀0 hm₀T hα r hr]
    congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le hr.1] at hu
    rw [trajectory_flow (x := w) hf_cont hf_bdd hf_lip ht₀.1 ht₀m hm₀T hα ⟨hu.1, hu.2.trans hr.2⟩]
  have hy₁_c := (continuousOn_trajectory (x := x) hf_cont hf_bdd hf_lip ht.1 ht.2 hα).mono
    (Icc_subset_Icc_left (le_max_left t τ))
  have hy₂_c := (continuousOn_trajectory (x := z) hf_cont hf_bdd hf_lip hτ.1 hτ.2 hα).mono
    (Icc_subset_Icc_left (le_max_right t τ))
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₂ := fun u w ↦ f w (α u)) hcara
    hy₁_c hy₂_c (hcara.integrableOn_comp hy₂_c) (hflow_int x ht (le_max_left t τ))
    (hflow_int z hτ (le_max_right t τ)) s hs
  simp only [sub_self, norm_zero, intervalIntegral.integral_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul] at hgr
  have hinit_le : ‖trajectory f T x t α m₀ - trajectory f T z τ α m₀‖ ≤
      ‖x - z‖ + driftBound A f * |t - τ| := by
    rcases le_total t τ with htτ | hτt
    · rw [show m₀ = τ from max_eq_right htτ, trajectory_initial,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr htτ)]
      have h1 := norm_trajectory_sub_le (x := x) hf_cont hf_bdd hf_lip ht.1 ht.2 hα ⟨htτ, hτ.2⟩
      have htri : ‖trajectory f T x t α τ - z‖ ≤ ‖x - z‖ + ‖trajectory f T x t α τ - x‖ := by
        simpa only [show (x - z) + (trajectory f T x t α τ - x) = trajectory f T x t α τ - z by
          abel] using norm_add_le (x - z) (trajectory f T x t α τ - x)
      linarith
    · rw [show m₀ = t from max_eq_left hτt, trajectory_initial, abs_of_nonneg (sub_nonneg.mpr hτt)]
      have h2 := norm_trajectory_sub_le (x := z) hf_cont hf_bdd hf_lip hτ.1 hτ.2 hα ⟨hτt, ht.2⟩
      have htri : ‖x - trajectory f T z τ α t‖ ≤ ‖x - z‖ + ‖trajectory f T z τ α t - z‖ := by
        simpa only [show (x - z) - (trajectory f T z τ α t - z) = x - trajectory f T z τ α t by
          abel] using norm_sub_le (x - z) (trajectory f T z τ α t - z)
      linarith
  have hrhs_nn := add_nonneg (norm_nonneg (x - z))
    (mul_nonneg (driftBound_nonneg A f) (abs_nonneg (t - τ)))
  exact (hgr.trans (mul_le_mul hinit_le (Real.exp_le_exp.mpr (by nlinarith [hs.2, hL]))
    (Real.exp_nonneg _) hrhs_nn)).trans_eq (mul_comm _ _)

/-- A control `α : ℝ → ℝ^m` is piecewise constant on `[s, τ)` with values in `A`. -/
@[expose] def IsPiecewiseConstControlOn (A : Set (EuclideanSpace ℝ (Fin m))) (s τ : ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ (k : ℕ) (grid : Fin (k + 1) → ℝ) (vals : Fin k → EuclideanSpace ℝ (Fin m)),
    grid 0 = s ∧ grid (Fin.last k) = τ ∧ Monotone grid ∧ (∀ j, vals j ∈ A) ∧
    ∀ j, ∀ r ∈ Set.Ico (grid j.castSucc) (grid j.succ), α r = vals j
theorem isPiecewiseConstControlOn_def (A : Set (EuclideanSpace ℝ (Fin m))) (s τ : ℝ)
    (α : ℝ → EuclideanSpace ℝ (Fin m)) : IsPiecewiseConstControlOn A s τ α =
      (∃ (k : ℕ) (grid : Fin (k + 1) → ℝ) (vals : Fin k → EuclideanSpace ℝ (Fin m)),
        grid 0 = s ∧ grid (Fin.last k) = τ ∧ Monotone grid ∧ (∀ j, vals j ∈ A) ∧
        ∀ j, ∀ r ∈ Set.Ico (grid j.castSucc) (grid j.succ), α r = vals j) := rfl
@[simp, grind =] theorem isPiecewiseConstControlOn_iff : IsPiecewiseConstControlOn A s τ α ↔
    ∃ (k : ℕ) (grid : Fin (k + 1) → ℝ) (vals : Fin k → EuclideanSpace ℝ (Fin m)),
      grid 0 = s ∧ grid (Fin.last k) = τ ∧ Monotone grid ∧ (∀ j, vals j ∈ A) ∧
      ∀ j, ∀ r ∈ Set.Ico (grid j.castSucc) (grid j.succ), α r = vals j := Iff.rfl

private noncomputable def pwReplace {k : ℕ} (g : Fin (k + 1) → ℝ)
    (v : Fin k → EuclideanSpace ℝ (Fin m)) (α : ℝ → EuclideanSpace ℝ (Fin m)) :
    ℝ → EuclideanSpace ℝ (Fin m) := match k with
  | 0 => α
  | k + 1 => fun r ↦ if r ∈ Set.Ico (g (Fin.last k).castSucc) (g (Fin.last k).succ) then
      v (Fin.last k) else pwReplace (fun i ↦ g i.castSucc) (fun j ↦ v j.castSucc) α r
private lemma pwReplace_adm {k : ℕ} {g : Fin (k + 1) → ℝ} {v : Fin k → EuclideanSpace ℝ (Fin m)}
    (hv : ∀ j, v j ∈ A) (hα : α ∈ admissibleControls A) :
    pwReplace g v α ∈ admissibleControls A := by
  induction k with
  | zero => exact hα
  | succ k ih =>
    have hprev := ih (g := fun i ↦ g i.castSucc) (fun j ↦ hv j.castSucc)
    refine ⟨Measurable.ite (measurableSet_Ico.preimage measurable_subtype_coe)
      measurable_const hprev.1, fun r hr ↦ ?_⟩
    dsimp only [pwReplace]; split_ifs; exacts [hv _, hprev.2 hr]
private lemma pwReplace_on_cell {k : ℕ} {g : Fin (k + 1) → ℝ} (hg : Monotone g)
    (v : Fin k → EuclideanSpace ℝ (Fin m)) (α : ℝ → EuclideanSpace ℝ (Fin m))
    (j : Fin k) {r : ℝ} (hr : r ∈ Set.Ico (g j.castSucc) (g j.succ)) :
    pwReplace g v α r = v j := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    dsimp only [pwReplace]
    refine Fin.lastCases (motive := fun i : Fin (k + 1) ↦ r ∈ Set.Ico (g i.castSucc) (g i.succ) →
        (if r ∈ Set.Ico (g (Fin.last k).castSucc) (g (Fin.last k).succ) then v (Fin.last k)
          else pwReplace (fun l ↦ g l.castSucc) (fun l ↦ v l.castSucc) α r) = v i)
      (fun hlast ↦ ite_eq_left hlast) (fun j₀ hj₀ ↦ ?_) j hr
    have hnot : r ∉ Set.Ico (g (Fin.last k).castSucc) (g (Fin.last k).succ) := fun hm ↦ by
      have hidx : j₀.castSucc.succ ≤ (Fin.last k).castSucc := by
        rw [Fin.succ_castSucc]; exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j₀.succ)
      linarith [hg hidx, hj₀.2, hm.1]
    rw [ite_eq_right hnot]
    exact ih (fun a b hab ↦ hg (Fin.castSucc_le_castSucc_iff.mpr hab)) _ j₀
      ⟨hj₀.1, by simpa only [Fin.succ_castSucc] using hj₀.2⟩
private lemma pwReplace_out {k : ℕ} {g : Fin (k + 1) → ℝ} (hg : Monotone g)
    (v : Fin k → EuclideanSpace ℝ (Fin m)) (α : ℝ → EuclideanSpace ℝ (Fin m))
    {r : ℝ} (hr : r ∉ Set.Ico (g 0) (g (Fin.last k))) : pwReplace g v α r = α r := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hnot_last : r ∉ Set.Ico (g (Fin.last k).castSucc) (g (Fin.last k).succ) := fun hm ↦
      hr ⟨(hg (Fin.zero_le _)).trans hm.1, hm.2⟩
    dsimp only [pwReplace]; rw [ite_eq_right hnot_last]
    exact ih (fun a b hab ↦ hg (Fin.castSucc_le_castSucc_iff.mpr hab)) _
      fun hm ↦ hr ⟨hm.1, hm.2.trans_le (hg (Fin.le_last _))⟩
private lemma mem_iUnion_Ico_of_grid {k : ℕ} (g : Fin (k + 1) → ℝ) {r : ℝ}
    (hr : r ∈ Set.Ico (g 0) (g (Fin.last k))) :
    ∃ j : Fin k, r ∈ Set.Ico (g j.castSucc) (g j.succ) := by
  induction k with
  | zero => exact absurd hr.2 (not_lt.mpr hr.1)
  | succ k ih =>
    by_cases hlt : r < g (Fin.last k).castSucc
    · obtain ⟨j, hj⟩ := ih (fun i ↦ g i.castSucc) ⟨hr.1, hlt⟩
      exact ⟨j.castSucc, hj.1, by simpa only [Fin.succ_castSucc] using hj.2⟩
    · exact ⟨Fin.last k, not_lt.mp hlt, hr.2⟩

private lemma tendsto_steklov_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {v : E} {r : ℝ} (hd : HasDerivAt F v r) {aSeq bSeq : ℕ → ℝ}
    (ha : ∀ n, aSeq n ≤ r) (hb : ∀ n, r < bSeq n)
    (htend : Tendsto (fun n ↦ bSeq n - aSeq n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (bSeq n - aSeq n)⁻¹ • (F (bSeq n) - F (aSeq n))) atTop (𝓝 v) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδ_b⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hd.hasFDerivAt.isLittleO (show 0 < ε / 4 by positivity))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hlen_pos : 0 < bSeq n - aSeq n := by linarith [ha n, hb n]
  have hlen_lt : bSeq n - aSeq n < δ := by
    have hd0 := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_pos hlen_pos] at hd0
  have hR {u : ℝ} (hu_lt : |u - r| ≤ bSeq n - aSeq n) :
      ‖F u - F r - (u - r) • v‖ ≤ (ε / 4) * (bSeq n - aSeq n) := by
    have hraw := hδ_b (show dist u r < δ from (Real.dist_eq u r).symm ▸ hu_lt.trans_lt hlen_lt)
    simp only [ContinuousLinearMap.toSpanSingleton_apply] at hraw
    exact hraw.trans (mul_le_mul_of_nonneg_left (Real.norm_eq_abs (u - r) ▸ hu_lt) (by positivity))
  have hRb := hR (u := bSeq n) (by rw [abs_of_pos (sub_pos.mpr (hb n))]; linarith [ha n])
  have hRa := hR (u := aSeq n) (by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (ha n))]; linarith [hb n])
  rw [dist_eq_norm, show (bSeq n - aSeq n)⁻¹ • (F (bSeq n) - F (aSeq n)) - v =
    (bSeq n - aSeq n)⁻¹ • ((F (bSeq n) - F r - (bSeq n - r) • v) -
      (F (aSeq n) - F r - (aSeq n - r) • v)) by
    symm; rw [show (F (bSeq n) - F r - (bSeq n - r) • v) -
      (F (aSeq n) - F r - (aSeq n - r) • v) = (F (bSeq n) - F (aSeq n)) - (bSeq n - aSeq n) • v by
      rw [sub_smul, sub_smul, sub_smul]; abel, smul_sub, inv_smul_smul₀ hlen_pos.ne' v],
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlen_pos.le)]
  have hsum : ‖(F (bSeq n) - F r - (bSeq n - r) • v) -
      (F (aSeq n) - F r - (aSeq n - r) • v)‖ ≤ (ε / 2) * (bSeq n - aSeq n) :=
    (norm_sub_le _ _).trans (by linarith [hRb, hRa])
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hlen_pos.le)).trans_lt
    ((by field_simp [hlen_pos.ne'] : (bSeq n - aSeq n)⁻¹ * ((ε / 2) * (bSeq n - aSeq n)) = ε / 2
      ).trans_lt (half_lt_self hε))
private lemma tendstoUniformlyOn_trajectory_of_ae_tendsto {α_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin m)}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hα : α ∈ admissibleControls A) (hα_seq : ∀ n, α_seq n ∈ admissibleControls A)
    (hae : ∀ᵐ r ∂volume.restrict (Set.Icc t T), Tendsto (fun n ↦ α_seq n r) atTop (nhds (α r))) :
    TendstoUniformlyOn (fun n ↦ trajectory f T x t (α_seq n))
      (trajectory f T x t α) atTop (Set.Icc t T) := by
  obtain ⟨L, hL, hlip⟩ := hf_lip; let y := trajectory f T x t α
  have hy_cont := continuousOn_trajectory (x := x) hf_cont hf_bdd ⟨L, hL, hlip⟩ ht0 htT hα
  have hint_α := (isCaratheodoryLipschitzOn_control ht0 htT hf_cont hf_bdd hL.le hlip hα
    ).integrableOn_comp hy_cont
  have hcara_n (n : ℕ) := isCaratheodoryLipschitzOn_control ht0 htT hf_cont hf_bdd hL.le hlip
    (hα_seq n)
  let gDiff (n : ℕ) (u : ℝ) : ℝ := ‖f (y u) (α_seq n u) - f (y u) (α u)‖
  have hgDiff_int (n : ℕ) : IntegrableOn (gDiff n) (Set.Icc t T) :=
    (((hcara_n n).integrableOn_comp hy_cont).sub hint_α).norm
  have hint_tend : Tendsto (fun n ↦ ∫ u in Set.Icc t T, gDiff n u) atTop (𝓝 0) := by
    rw [← (MeasureTheory.integral_zero ℝ ℝ : (∫ _ in Set.Icc t T, (0 : ℝ)) = 0)]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * driftBound A f)
      (fun n ↦ (hgDiff_int n).aestronglyMeasurable)
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
      (fun n ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        have h1 := norm_le_driftBound hf_bdd (y u) ((hα_seq n).2 (ht0.trans hu.1))
        have h2 := norm_le_driftBound hf_bdd (y u) (hα.2 (ht0.trans hu.1))
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        linarith [norm_sub_le (f (y u) (α_seq n u)) (f (y u) (α u))])
      (by
        filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with u hu_tend hu
        exact tendsto_iff_norm_sub_tendsto_zero.mp (((continuousOn_state_slice hf_cont (y u)) (α u)
          (hα.2 (ht0.trans hu.1))).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
            (Eventually.of_forall fun n ↦ (hα_seq n).2 (ht0.trans hu.1)))))
  have hscaled : Tendsto (fun n ↦ (∫ u in Set.Icc t T, gDiff n u) * Real.exp (L * (T - t)))
      atTop (𝓝 0) := by simpa only [zero_mul] using hint_tend.mul_const (Real.exp (L * (T - t)))
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hscaled) ε hε] with n hn r hr
  have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₂ := fun u w ↦ f w (α u)) (hcara_n n)
    (continuousOn_trajectory (x := x) hf_cont hf_bdd ⟨L, hL, hlip⟩ ht0 htT (hα_seq n))
    hy_cont hint_α
    (fun w hw ↦ (trajectory_initial f T x t (α_seq n)).symm ▸
      trajectory_eq_add_intervalIntegral (x := x) hf_cont hf_bdd ⟨L, hL, hlip⟩ ht0 htT (hα_seq n)
        w hw)
    (fun w hw ↦ (trajectory_initial f T x t α).symm ▸
      trajectory_eq_add_intervalIntegral (x := x) hf_cont hf_bdd ⟨L, hL, hlip⟩ ht0 htT hα w hw) r hr
  simp only [trajectory_initial, sub_self, norm_zero, zero_add, intervalIntegral.integral_const,
    smul_eq_mul] at hgr
  have hint_mono : (∫ u in t..r, gDiff n u) ≤ ∫ u in Set.Icc t T, gDiff n u := by
    rw [intervalIntegral.integral_of_le hr.1]
    exact setIntegral_mono_set (hgDiff_int n) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun u hu ↦ ⟨hu.1.le, hu.2.trans hr.2⟩)
  have htot_nn : 0 ≤ (∫ u in Set.Icc t T, gDiff n u) * Real.exp (L * (T - t)) :=
    mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (Real.exp_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htot_nn] at hn; rw [dist_eq_norm, norm_sub_rev]
  exact (hgr.trans (mul_le_mul hint_mono (Real.exp_le_exp.mpr (by nlinarith [hr.2, hL]))
    (Real.exp_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _))).trans_lt hn

/-- Every `α ∈ admissibleControls A` with `A` nonempty and compact can be approximated on
`[s, τ] ⊆ [t, T]` by admissible controls piecewise constant on `[s, τ)` converging a.e. on
`[s, τ]` and uniformly at the trajectory level on `[t, T]`. -/
theorem exists_piecewiseConst_admissibleControls_tendsto (hA_comp : IsCompact A)
    (hA_ne : A.Nonempty) (ht0 : 0 ≤ t) (hts : t ≤ s) (hsτ : s ≤ τ) (hτT : τ ≤ T)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ A))
    (hf_bdd : Bornology.IsBounded (Function.uncurry f '' (Set.univ ×ˢ A)))
    (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a - f y a‖ ≤ L * ‖x - y‖)
    (hα : α ∈ admissibleControls A) :
    ∃ α_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin m), (∀ n, α_seq n ∈ admissibleControls A) ∧
      (∀ n, IsPiecewiseConstControlOn A s τ (α_seq n)) ∧
      (∀ᵐ r ∂volume.restrict (Set.Icc s τ),
        Filter.Tendsto (fun n ↦ α_seq n r) Filter.atTop (nhds (α r))) ∧
      TendstoUniformlyOn (fun n ↦ trajectory f T x t (α_seq n))
        (trajectory f T x t α) Filter.atTop (Set.Icc t T) := by
  classical
  rcases hsτ.eq_or_lt with rfl | hsτ_lt
  · exact ⟨fun _ ↦ α, fun _ ↦ hα, fun _ ↦ ⟨0, fun _ ↦ s, Fin.elim0, rfl, rfl, monotone_const,
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩, Eventually.of_forall fun _ ↦ tendsto_const_nhds,
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
        Eventually.of_forall fun _ _ _ ↦ by simpa only [dist_self] using hε⟩
  have hs0 : 0 ≤ s := ht0.trans hts
  let hstep (n : ℕ) : ℝ := (τ - s) / ((n : ℝ) + 1)
  have hhstep_pos (n : ℕ) : 0 < hstep n := div_pos (sub_pos.mpr hsτ_lt) (by positivity)
  let grid (n : ℕ) (i : Fin (n + 2)) : ℝ := s + (i.val : ℝ) * hstep n
  have hgrid_zero (n : ℕ) : grid n 0 = s := by simp [grid]
  have hgrid_last (n : ℕ) : grid n (Fin.last (n + 1)) = τ := by
    simp only [grid, Fin.val_last, hstep]; push_cast
    field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]; ring
  have hgrid_mono (n : ℕ) : Monotone (grid n) := fun i j hij ↦
    add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (hhstep_pos n).le) _
  have hgrid_diff (n : ℕ) (j : Fin (n + 1)) : grid n j.succ - grid n j.castSucc = hstep n := by
    simp only [grid, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
  let avg (n : ℕ) (j : Fin (n + 1)) : EuclideanSpace ℝ (Fin m) :=
    (hstep n)⁻¹ • ∫ u in (grid n j.castSucc)..(grid n j.succ), α u
  have hex_min (n : ℕ) (j : Fin (n + 1)) : ∃ a ∈ A, IsMinOn (fun b ↦ ‖avg n j - b‖) A a :=
    hA_comp.exists_isMinOn hA_ne (continuous_const.sub continuous_id).norm.continuousOn
  let vals (n : ℕ) (j : Fin (n + 1)) := Classical.choose (hex_min n j)
  have hvals_mem (n : ℕ) (j : Fin (n + 1)) : vals n j ∈ A := (Classical.choose_spec (hex_min n j)).1
  have hvals_min (n : ℕ) (j : Fin (n + 1)) {b : EuclideanSpace ℝ (Fin m)} (hb : b ∈ A) :
      ‖avg n j - vals n j‖ ≤ ‖avg n j - b‖ := (Classical.choose_spec (hex_min n j)).2 hb
  let α_seq (n : ℕ) := pwReplace (grid n) (vals n) α
  have hα_seq_adm (n : ℕ) : α_seq n ∈ admissibleControls A := pwReplace_adm (hvals_mem n) hα
  have hIco_part (n : ℕ) {r : ℝ} (hr : r ∈ Set.Ico s τ) :
      ∃ j : Fin (n + 1), r ∈ Set.Ico (grid n j.castSucc) (grid n j.succ) :=
    mem_iUnion_Ico_of_grid (grid n) ⟨(hgrid_zero n).symm ▸ hr.1, (hgrid_last n).symm ▸ hr.2⟩
  have hα_int_sτ : IntervalIntegrable α volume s τ := by
    obtain ⟨M, _, hM⟩ := isBounded_norm_le_of_image (show Bornology.IsBounded (id '' A) by
      rw [Set.image_id]; exact hA_comp.isBounded)
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hsτ).mpr
      ((integrableOn_const (C := M) (hs := isCompact_Icc.measure_lt_top.ne)).mono'
        (aestronglyMeasurable_of_mem_admissibleControls hα hs0) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact hM (α r) (hα.2 (hs0.trans hr.1))
  have hae_sτ : ∀ᵐ r ∂volume.restrict (Set.Icc s τ),
      Tendsto (fun n ↦ α_seq n r) atTop (𝓝 (α r)) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hα_int_sτ.ae_hasDerivAt_integral,
      show ∀ᵐ r : ℝ, r ≠ s by simp [ae_iff, measure_singleton],
      show ∀ᵐ r : ℝ, r ≠ τ by simp [ae_iff, measure_singleton]] with r hdr hrs hrτ hr
    have hr_oo : r ∈ Set.Ioo s τ := ⟨hr.1.lt_of_ne' hrs, hr.2.lt_of_ne hrτ⟩
    have hdF := hdr (uIcc_of_le hsτ ▸ hr) s (uIcc_of_le hsτ ▸ left_mem_Icc.mpr hsτ)
    let jSeq (n : ℕ) : Fin (n + 1) := Classical.choose (hIco_part n ⟨hr_oo.1.le, hr_oo.2⟩)
    have hjSeq (n : ℕ) := Classical.choose_spec (hIco_part n ⟨hr_oo.1.le, hr_oo.2⟩)
    have hstek := tendsto_steklov_of_hasDerivAt hdF (fun n ↦ (hjSeq n).1) (fun n ↦ (hjSeq n).2)
      (by simp_rw [hgrid_diff]; exact tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have havg_eq (n : ℕ) : (grid n (jSeq n).succ - grid n (jSeq n).castSucc)⁻¹ •
        ((∫ w in s..grid n (jSeq n).succ, α w) - (∫ w in s..grid n (jSeq n).castSucc, α w)) =
        avg n (jSeq n) := by
      have ha_s : s ≤ grid n (jSeq n).castSucc :=
        hgrid_zero n ▸ hgrid_mono n (Fin.zero_le (jSeq n).castSucc)
      have hb_s : grid n (jSeq n).succ ≤ τ :=
        hgrid_last n ▸ hgrid_mono n (Fin.le_last (jSeq n).succ)
      have hab_s : grid n (jSeq n).castSucc ≤ grid n (jSeq n).succ :=
        hgrid_mono n (Fin.castSucc_le_succ _)
      have hi1 := hα_int_sτ.mono_set (by
        rw [uIcc_of_le ha_s, uIcc_of_le hsτ]; exact Icc_subset_Icc_right (hab_s.trans hb_s))
      have hi2 := hα_int_sτ.mono_set (by
        rw [uIcc_of_le hab_s, uIcc_of_le hsτ]; exact Icc_subset_Icc ha_s hb_s)
      rw [hgrid_diff]; dsimp only [avg]; congr 1
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]; abel
    replace hstek := hstek.congr havg_eq
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa only [mul_zero] using
        (tendsto_iff_norm_sub_tendsto_zero.mp hstek).const_mul 2))
    rw [show α_seq n r = vals n (jSeq n) from
      pwReplace_on_cell (hgrid_mono n) (vals n) α (jSeq n) (hjSeq n)]
    have hmin_r := hvals_min n (jSeq n) (hα.2 (hs0.trans hr.1))
    have htri : ‖vals n (jSeq n) - α r‖ ≤
        ‖avg n (jSeq n) - α r‖ + ‖avg n (jSeq n) - vals n (jSeq n)‖ := by
      simpa only [show (avg n (jSeq n) - α r) - (avg n (jSeq n) - vals n (jSeq n)) =
        vals n (jSeq n) - α r by abel] using
        norm_sub_le (avg n (jSeq n) - α r) (avg n (jSeq n) - vals n (jSeq n))
    linarith
  refine ⟨α_seq, hα_seq_adm, fun n ↦ ⟨n + 1, grid n, vals n, hgrid_zero n, hgrid_last n,
    hgrid_mono n, hvals_mem n, fun j _ hr ↦ pwReplace_on_cell (hgrid_mono n) (vals n) α j hr⟩,
    hae_sτ, tendstoUniformlyOn_trajectory_of_ae_tendsto ht0 ((hts.trans hsτ).trans hτT)
      hf_cont hf_bdd hf_lip hα hα_seq_adm ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_sτ] with r hr_sτ _
  by_cases hr_in : r ∈ Set.Ico s τ
  · exact hr_sτ ⟨hr_in.1, hr_in.2.le⟩
  · refine tendsto_const_nhds.congr fun n ↦ (pwReplace_out (hgrid_mono n) (vals n) α
      fun hm ↦ hr_in ⟨(hgrid_zero n) ▸ hm.1, (hgrid_last n) ▸ hm.2⟩).symm
end ControlledTrajectory

/-! ### Exact target-visiting hybrid memory dynamics (`\eqref{eq_stato}`) -/

section VisitingMemory
variable {d m N : ℕ}

/-- Switching memory trajectory `q(s) ∈ {0, 1}^N` of `\eqref{eq_stato}`. -/
noncomputable def visitingMemory (targets : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (p : Fin N → Fin 2) (t : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) : Fin N → Fin 2 := by
  classical exact fun j ↦ if ∃ τ ∈ Set.Icc t s, y τ ∈ targets j then 1 else p j

theorem visitingMemory_apply_of_exists (targets : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (p : Fin N → Fin 2) (t : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) {j : Fin N}
    (h : ∃ τ ∈ Set.Icc t s, y τ ∈ targets j) : visitingMemory targets p t y s j = 1 := by
  classical exact ite_eq_left h

theorem visitingMemory_apply_of_not_exists (targets : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (p : Fin N → Fin 2) (t : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) {j : Fin N}
    (h : ¬ ∃ τ ∈ Set.Icc t s, y τ ∈ targets j) : visitingMemory targets p t y s j = p j := by
  classical exact ite_eq_right h

private lemma fin2_le_one (z : Fin 2) : z ≤ 1 :=
  Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp z.isLt)
private lemma fin2_eq_zero_or_one (z : Fin 2) : z = 0 ∨ z = 1 :=
  match z with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl

/-- At every time `s`, `p ≤ visitingMemory targets p t y s` coordinatewise. -/
theorem le_visitingMemory (targets : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (p : Fin N → Fin 2) (t : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    p ≤ visitingMemory targets p t y s := fun j ↦ by
  by_cases h : ∃ τ ∈ Set.Icc t s, y τ ∈ targets j
  · rw [visitingMemory_apply_of_exists targets p t y s h]; exact fin2_le_one (p j)
  · rw [visitingMemory_apply_of_not_exists targets p t y s h]
/-- Monotonicity in time of `visitingMemory`. -/
theorem visitingMemory_mono (targets : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (p : Fin N → Fin 2) (t : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin d)) :
    Monotone (visitingMemory targets p t y) := fun s₁ s₂ hs j ↦ by
  by_cases h₁ : ∃ τ ∈ Set.Icc t s₁, y τ ∈ targets j
  · obtain ⟨τ, hτ, hyτ⟩ := h₁
    rw [visitingMemory_apply_of_exists targets p t y s₂ ⟨τ, ⟨hτ.1, hτ.2.trans hs⟩, hyτ⟩]
    exact fin2_le_one _
  · rw [visitingMemory_apply_of_not_exists targets p t y s₁ h₁]
    exact le_visitingMemory targets p t y s₂ j
/-- Congruence of `visitingMemory` at `s` under trajectory equality on `[t, s]`. -/
theorem visitingMemory_congr_Icc {targets : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {p : Fin N → Fin 2} {t s : ℝ} {y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : Set.EqOn y₁ y₂ (Set.Icc t s)) :
    visitingMemory targets p t y₁ s = visitingMemory targets p t y₂ s := by
  funext j; by_cases h₁ : ∃ τ ∈ Set.Icc t s, y₁ τ ∈ targets j
  · obtain ⟨τ, hτ, hyτ⟩ := h₁
    rw [visitingMemory_apply_of_exists _ _ _ _ _ ⟨τ, hτ, hyτ⟩,
      visitingMemory_apply_of_exists _ _ _ _ _ ⟨τ, hτ, h hτ ▸ hyτ⟩]
  · rw [visitingMemory_apply_of_not_exists _ _ _ _ _ h₁,
      visitingMemory_apply_of_not_exists _ _ _ _ _ fun ⟨τ, hτ, hyτ⟩ ↦ h₁ ⟨τ, hτ, (h hτ).symm ▸ hyτ⟩]
/-- Coordinate sum bound `∑ j, (p j).val ≤ N` for any discrete mode `p : Fin N → Fin 2`. -/
theorem sum_val_fin2_le (p : Fin N → Fin 2) : ∑ j : Fin N, (p j).val ≤ N := by
  simpa only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
    Finset.sum_le_card_nsmul Finset.univ (fun j : Fin N ↦ (p j).val) 1
      fun j _ ↦ Nat.lt_succ_iff.mp (p j).isLt
/-- Along any monotone sequence `ts : Fin (k + 1) → ℝ` at which `visitingMemory` switches at each
step, `k ≤ N - ∑ j, (p j).val`. -/
theorem visitingMemory_switches_le {k : ℕ}
    (targets : Fin N → Set (EuclideanSpace ℝ (Fin d))) (p : Fin N → Fin 2)
    (t : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin d)) {ts : Fin (k + 1) → ℝ} (hts : Monotone ts)
    (hsw : ∀ i : Fin k, visitingMemory targets p t y (ts i.castSucc) ≠
      visitingMemory targets p t y (ts i.succ)) :
    k ≤ N - ∑ j : Fin N, (p j).val := by
  let cnt (s : ℝ) : ℕ := ∑ j : Fin N, (visitingMemory targets p t y s j).val
  have hstep_lt (i : Fin k) : cnt (ts i.castSucc) < cnt (ts i.succ) := by
    have hle := visitingMemory_mono targets p t y (hts (Fin.castSucc_le_succ i))
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (hsw i)
    exact Finset.sum_lt_sum (fun j _ ↦ Fin.le_iff_val_le_val.mp (hle j))
      ⟨j₀, Finset.mem_univ j₀, Nat.lt_of_le_of_ne (Fin.le_iff_val_le_val.mp (hle j₀))
        fun hv ↦ hj₀ (Fin.ext hv)⟩
  have hchain (m : ℕ) (hm : m ≤ k) : cnt (ts 0) + m ≤ cnt (ts ⟨m, Nat.lt_succ_of_le hm⟩) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < k := Nat.lt_of_succ_le hm
      have h1 := ih hm_lt.le; have h2 := hstep_lt ⟨m, hm_lt⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk] at h2; omega
  have hp_le : ∑ j : Fin N, (p j).val ≤ cnt (ts 0) :=
    Finset.sum_le_sum fun j _ ↦ Fin.le_iff_val_le_val.mp (le_visitingMemory targets p t y (ts 0) j)
  have hlast_le : cnt (ts (Fin.last k)) ≤ N := sum_val_fin2_le _
  have hk_le : cnt (ts 0) + k ≤ cnt (ts (Fin.last k)) := hchain k le_rfl; omega

private lemma visitingMemory_eq_init_of_unhit {targets : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {p : Fin N → Fin 2} {t s : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {z : ℝ → EuclideanSpace ℝ (Fin d)} (hts : t ≤ s) (hzt : z t = x)
    (hunhit : ∀ τ ∈ Set.Icc t s, ∀ j, visitingMemory targets p t (fun _ ↦ x) t j = 0 →
      z τ ∉ targets j) :
    visitingMemory targets p t z s = visitingMemory targets p t (fun _ ↦ x) t := by
  let p₀ := visitingMemory targets p t (fun _ ↦ x) t
  funext j; by_cases hxj : x ∈ targets j
  · have hp₀ : p₀ j = 1 :=
      visitingMemory_apply_of_exists targets p t (fun _ ↦ x) t ⟨t, ⟨le_rfl, le_rfl⟩, hxj⟩
    change visitingMemory targets p t z s j = p₀ j; rw [hp₀]
    exact visitingMemory_apply_of_exists targets p t z s ⟨t, ⟨le_rfl, hts⟩, hzt ▸ hxj⟩
  · have hp₀ : p₀ j = p j := visitingMemory_apply_of_not_exists targets p t (fun _ ↦ x) t
      fun ⟨_, _, h⟩ ↦ hxj h
    change visitingMemory targets p t z s j = p₀ j
    rcases fin2_eq_zero_or_one (p j) with hp0 | hp1
    · rw [hp₀, visitingMemory_apply_of_not_exists targets p t z s
        fun ⟨τ, hτ, hzτ⟩ ↦ hunhit τ hτ j (hp₀.trans hp0) hzτ]
    · rw [hp₀, hp1]; exact le_antisymm (fin2_le_one _) (hp1 ▸ le_visitingMemory targets p t z s j)
private lemma visitingMemory_split {targets : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {p : Fin N → Fin 2} {t t₁ s : ℝ} {y₀ z : ℝ → EuclideanSpace ℝ (Fin d)}
    (htt₁ : t ≤ t₁) (ht₁s : t₁ ≤ s) (hz_left : Set.EqOn z y₀ (Set.Icc t t₁)) :
    visitingMemory targets p t z s =
      visitingMemory targets (visitingMemory targets p t y₀ t₁) t₁ z s := by
  funext j
  have hsplit : (∃ τ ∈ Set.Icc t s, z τ ∈ targets j) ↔
      (∃ τ ∈ Set.Icc t t₁, y₀ τ ∈ targets j) ∨ (∃ τ ∈ Set.Icc t₁ s, z τ ∈ targets j) := by
    rw [← Icc_union_Icc_eq_Icc htt₁ ht₁s]
    exact ⟨fun ⟨τ, hτ, hzτ⟩ ↦ hτ.elim (fun h1 ↦ Or.inl ⟨τ, h1, hz_left h1 ▸ hzτ⟩)
        (fun h2 ↦ Or.inr ⟨τ, h2, hzτ⟩),
      fun h ↦ h.elim (fun ⟨τ, h1, hyτ⟩ ↦ ⟨τ, Or.inl h1, (hz_left h1).symm ▸ hyτ⟩)
        (fun ⟨τ, h2, hzτ⟩ ↦ ⟨τ, Or.inr h2, hzτ⟩)⟩
  by_cases h₂ : ∃ τ ∈ Set.Icc t₁ s, z τ ∈ targets j
  · rw [visitingMemory_apply_of_exists _ _ _ _ _ (hsplit.mpr (Or.inr h₂)),
      visitingMemory_apply_of_exists _ _ _ _ _ h₂]
  · rw [visitingMemory_apply_of_not_exists _ _ _ _ _ h₂]
    by_cases h₁ : ∃ τ ∈ Set.Icc t t₁, y₀ τ ∈ targets j
    · rw [visitingMemory_apply_of_exists _ _ _ _ _ (hsplit.mpr (Or.inl h₁)),
        visitingMemory_apply_of_exists _ _ _ _ _ h₁]
    · rw [visitingMemory_apply_of_not_exists _ _ _ _ _ (fun h ↦ (hsplit.mp h).elim h₁ h₂),
        visitingMemory_apply_of_not_exists _ _ _ _ _ h₁]
private lemma continuousOn_glue_Icc {t t₁ T : ℝ} {y₀ yRem : ℝ → EuclideanSpace ℝ (Fin d)}
    (htt₁ : t ≤ t₁) (ht₁T : t₁ ≤ T) (hy₀ : ContinuousOn y₀ (Set.Icc t T))
    (hyRem : ContinuousOn yRem (Set.Icc t₁ T)) (hmatch : yRem t₁ = y₀ t₁) :
    ContinuousOn (fun s ↦ if s < t₁ then y₀ s else yRem s) (Set.Icc t T) := by
  let y (s : ℝ) := if s < t₁ then y₀ s else yRem s
  have hyL : Set.EqOn y y₀ (Set.Icc t t₁) := fun s hs ↦ by
    dsimp only [y]; rcases hs.2.eq_or_lt with rfl | hlt
    · rw [ite_eq_right (not_lt.mpr le_rfl), hmatch]
    · exact ite_eq_left hlt
  have hyR : Set.EqOn y yRem (Set.Icc t₁ T) := fun s hs ↦ ite_eq_right (not_lt.mpr hs.1)
  intro s hs; rcases lt_trichotomy s t₁ with hlt | heq | hgt
  · exact ((hy₀.mono (Icc_subset_Icc_right ht₁T) s ⟨hs.1, hlt.le⟩).congr hyL
      (hyL ⟨hs.1, hlt.le⟩)).mono_of_mem_nhdsWithin
      (by rw [← Icc_union_Icc_eq_Icc htt₁ ht₁T]
          exact mem_nhdsWithin.mpr ⟨Set.Iio t₁, isOpen_Iio, hlt, fun u ⟨hu1, hu2⟩ ↦
            ⟨(hu2.resolve_right fun h ↦ not_lt.mpr h.1 hu1).1, hu1.le⟩⟩)
  · subst s
    have h1 := (hy₀.mono (Icc_subset_Icc_right ht₁T) t₁ ⟨htt₁, le_rfl⟩).congr hyL
      (hyL ⟨htt₁, le_rfl⟩)
    have h2 := (hyRem t₁ ⟨le_rfl, ht₁T⟩).congr hyR (hyR ⟨le_rfl, ht₁T⟩)
    simpa only [Icc_union_Icc_eq_Icc htt₁ ht₁T] using h1.union h2
  · exact ((hyRem s ⟨hgt.le, hs.2⟩).congr hyR (hyR ⟨hgt.le, hs.2⟩)).mono_of_mem_nhdsWithin
      (by rw [← Icc_union_Icc_eq_Icc htt₁ ht₁T]
          exact mem_nhdsWithin.mpr ⟨Set.Ioi t₁, isOpen_Ioi, hgt, fun u ⟨hu1, hu2⟩ ↦
            ⟨hu1.le, (hu2.resolve_left fun h ↦ not_lt.mpr h.2 hu1).2⟩⟩)
private lemma isClosed_hitSet_Icc {targets : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    (htargets : ∀ j, IsCompact (targets j)) (p₀ : Fin N → Fin 2) {t T : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin d)} (hw : ContinuousOn w (Set.Icc t T)) :
    IsClosed {τ ∈ Set.Icc t T | ∃ j : Fin N, p₀ j = 0 ∧ w τ ∈ targets j} := by
  classical
  have heq : {τ ∈ Set.Icc t T | ∃ j : Fin N, p₀ j = 0 ∧ w τ ∈ targets j} =
      ⋃ j : Fin N, if p₀ j = 0 then Set.Icc t T ∩ w ⁻¹' (targets j) else ∅ := by
    ext τ; simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨hτ, j, hj0, hwτ⟩ ↦ ⟨j, by rw [ite_eq_left hj0]; exact ⟨hτ, hwτ⟩⟩,
      fun ⟨j, hj⟩ ↦ by
        by_cases hj0 : p₀ j = 0
        · rw [ite_eq_left hj0] at hj; exact ⟨hj.1, j, hj0, hj.2⟩
        · rw [ite_eq_right hj0] at hj; exact False.elim hj⟩
  rw [heq]; refine isClosed_iUnion_of_finite fun j ↦ ?_
  by_cases hj0 : p₀ j = 0
  · rw [ite_eq_left hj0]; exact hw.preimage_isClosed_of_isClosed isClosed_Icc (htargets j).isClosed
  · rw [ite_eq_right hj0]; exact isClosed_empty

/-- Trajectory of the exact target-visiting hybrid system `\eqref{eq_stato}` on `[t, T]`. -/
noncomputable def visitingTrajectory (targets : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin N → Fin 2) →
      EuclideanSpace ℝ (Fin d))
    (T : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (p : Fin N → Fin 2)
    (α : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ → EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : t ≤ T ∧ ∃ y : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn y (Set.Icc t T) ∧
      ∀ s ∈ Set.Icc t T, y s = x + ∫ r in t..s, f (y r) (α r)
        (visitingMemory targets p t y r) then Classical.choose h.2 else fun _ ↦ x
@[simp, grind =] theorem visitingTrajectory_initial
    (targets : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin N → Fin 2) →
      EuclideanSpace ℝ (Fin d))
    (T : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (p : Fin N → Fin 2)
    (α : ℝ → EuclideanSpace ℝ (Fin m)) :
    visitingTrajectory targets f T x t p α t = x := by
  classical
  by_cases h : t ≤ T ∧ ∃ y : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn y (Set.Icc t T) ∧
      ∀ s ∈ Set.Icc t T, y s = x + ∫ r in t..s, f (y r) (α r) (visitingMemory targets p t y r)
  · have heq : visitingTrajectory targets f T x t p α = Classical.choose h.2 := dite_eq_left h
    rw [heq]; simpa only [intervalIntegral.integral_same, add_zero] using
      (Classical.choose_spec h.2).2 t ⟨le_rfl, h.1⟩
  · have heq : visitingTrajectory targets f T x t p α = fun _ ↦ x := dite_eq_right h
    rw [heq]

section VisitingProperties
variable {A : Set (EuclideanSpace ℝ (Fin m))}
  {targets : Fin N → Set (EuclideanSpace ℝ (Fin d))}
  {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → (Fin N → Fin 2) →
    EuclideanSpace ℝ (Fin d)}
  {T t : ℝ} {x : EuclideanSpace ℝ (Fin d)} {p : Fin N → Fin 2}
  {α : ℝ → EuclideanSpace ℝ (Fin m)}
  (hf_cont : ∀ q, ContinuousOn (Function.uncurry fun z a ↦ f z a q) (Set.univ ×ˢ A))
  (hf_bdd : ∀ q, Bornology.IsBounded ((Function.uncurry fun z a ↦ f z a q) '' (Set.univ ×ˢ A)))
  (hf_lip : ∃ L > 0, ∀ x y, ∀ a ∈ A, ∀ q, ‖f x a q - f y a q‖ ≤ L * ‖x - y‖)
include hf_cont hf_bdd hf_lip
private lemma integrableOn_visiting {y : ℝ → EuclideanSpace ℝ (Fin d)}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hα : α ∈ admissibleControls A)
    (hy_cont : ContinuousOn y (Set.Icc t T)) :
    IntegrableOn (fun r ↦ f (y r) (α r) (visitingMemory targets p t y r)) (Set.Icc t T) := by
  classical
  obtain ⟨L, hL, hlip⟩ := hf_lip
  let qFun := visitingMemory targets p t y
  have hq_meas (q₀ : Fin N → Fin 2) : MeasurableSet {r : ℝ | qFun r = q₀} := by
    have heq : {r : ℝ | qFun r = q₀} =
        ⋂ j : Fin N, {r : ℝ | ((qFun r j).val : ℝ) = ((q₀ j).val : ℝ)} := by
      ext r; simp only [mem_ofPred_eq, mem_iInter, funext_iff, Fin.ext_iff, Nat.cast_inj]
    rw [heq]; refine MeasurableSet.iInter fun j ↦ ?_
    have hm : Monotone (fun r : ℝ ↦ ((qFun r j).val : ℝ)) := fun r₁ r₂ hr ↦ by
      dsimp only; exact_mod_cast Fin.le_iff_val_le_val.mp (visitingMemory_mono targets p t y hr j)
    exact hm.measurable (measurableSet_singleton _)
  have hsum : (fun r ↦ f (y r) (α r) (qFun r)) =
      ∑ q₀ : Fin N → Fin 2, {u : ℝ | qFun u = q₀}.indicator (fun u ↦ f (y u) (α u) q₀) := by
    ext r : 1; rw [Finset.sum_apply]
    exact Eq.symm ((Finset.sum_eq_single (qFun r)
      (fun q₀ _ hne ↦ Set.indicator_of_notMem
        (show r ∉ {u : ℝ | qFun u = q₀} from fun h ↦ hne h.symm) _)
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans
      (Set.indicator_of_mem (show r ∈ {u : ℝ | qFun u = qFun r} from rfl) _))
  rw [hsum]
  have hint_term (q₀ : Fin N → Fin 2) :
      IntegrableOn ({u : ℝ | qFun u = q₀}.indicator (fun u ↦ f (y u) (α u) q₀)) (Set.Icc t T) :=
    ((isCaratheodoryLipschitzOn_control ht0 htT (hf_cont q₀) (hf_bdd q₀) hL.le
      (fun x₁ x₂ a ha ↦ hlip x₁ x₂ a ha q₀) hα).integrableOn_comp hy_cont).indicator (hq_meas q₀)
  exact Finset.univ.induction_on (by simp [IntegrableOn]) fun q₀ s hq₀ ih ↦ by
    rw [Finset.sum_insert hq₀]; exact (hint_term q₀).add ih
private lemma eqOn_mode_trajectory_of_unhit {sStar : ℝ} {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (ht0 : 0 ≤ t) (hsStar : sStar ∈ Set.Icc t T) (hα : α ∈ admissibleControls A)
    (hz_cont : ContinuousOn z (Set.Icc t T))
    (hz_sol : ∀ s ∈ Set.Icc t T, z s = x + ∫ r in t..s, f (z r) (α r)
      (visitingMemory targets p t z r))
    (hunhit : ∀ τ ∈ Set.Ico t sStar, ∀ j,
      visitingMemory targets p t (fun _ ↦ x) t j = 0 → z τ ∉ targets j) :
    Set.EqOn z (trajectory (fun w a ↦ f w a (visitingMemory targets p t (fun _ ↦ x) t)) T x t α)
      (Set.Icc t sStar) := by
  let p₀ := visitingMemory targets p t (fun _ ↦ x) t
  obtain ⟨L, hL, hlip⟩ := hf_lip
  have hlip₀ : ∃ L' > 0, ∀ x₁ x₂, ∀ a ∈ A, ‖f x₁ a p₀ - f x₂ a p₀‖ ≤ L' * ‖x₁ - x₂‖ :=
    ⟨L, hL, fun x₁ x₂ a ha ↦ hlip x₁ x₂ a ha p₀⟩
  have hzt : z t = x := by
    simpa only [intervalIntegral.integral_same, add_zero] using
      hz_sol t ⟨le_rfl, hsStar.1.trans hsStar.2⟩
  intro s hs
  rw [← trajectory_horizon_congr (f := fun w a ↦ f w a p₀) (x := x) (hf_cont p₀) (hf_bdd p₀)
    hlip₀ ht0 hsStar.1 hsStar.2 hα hs]
  refine eqOn_trajectory_of_eq_add_intervalIntegral (f := fun w a ↦ f w a p₀) (hf_cont p₀)
    (hf_bdd p₀) hlip₀ ht0 hsStar.1 hα (hz_cont.mono (Icc_subset_Icc_right hsStar.2))
    (fun u hu ↦ ?_) hs
  rw [hz_sol u ⟨hu.1, hu.2.trans hsStar.2⟩]; congr 1; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ r : ℝ, r ≠ sStar by simp [ae_iff, measure_singleton]] with r hr_ne hru
  rw [uIoc_of_le hu.1] at hru; have hr_lt : r < sStar := (hru.2.trans hu.2).lt_of_ne hr_ne
  rw [visitingMemory_eq_init_of_unhit hru.1.le hzt fun τ hτ ↦ hunhit τ ⟨hτ.1, hτ.2.trans_lt hr_lt⟩]
variable (htargets : ∀ j, IsCompact (targets j))
include htargets
private lemma exists_visitingTrajectory_aux (hα : α ∈ admissibleControls A) :
    ∀ (k : ℕ) {t : ℝ}, 0 ≤ t → t ≤ T → ∀ (x : EuclideanSpace ℝ (Fin d)) (p : Fin N → Fin 2),
      N - ∑ j : Fin N, (visitingMemory targets p t (fun _ ↦ x) t j).val = k →
      ∃ y : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn y (Set.Icc t T) ∧
        (∀ s ∈ Set.Icc t T, y s = x + ∫ r in t..s, f (y r) (α r)
          (visitingMemory targets p t y r)) ∧
        ∀ z, ContinuousOn z (Set.Icc t T) →
          (∀ s ∈ Set.Icc t T, z s = x + ∫ r in t..s, f (z r) (α r)
            (visitingMemory targets p t z r)) → Set.EqOn z y (Set.Icc t T) := by
  classical
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro t ht0 htT x p hk
    let p₀ := visitingMemory targets p t (fun _ ↦ x) t
    obtain ⟨L, hL, hlip⟩ := hf_lip
    have hlip₀ : ∃ L' > 0, ∀ x₁ x₂, ∀ a ∈ A, ‖f x₁ a p₀ - f x₂ a p₀‖ ≤ L' * ‖x₁ - x₂‖ :=
      ⟨L, hL, fun x₁ x₂ a ha ↦ hlip x₁ x₂ a ha p₀⟩
    let y₀ := trajectory (fun w a ↦ f w a p₀) T x t α
    have hy₀_cont := continuousOn_trajectory (f := fun w a ↦ f w a p₀) (x := x) (hf_cont p₀)
      (hf_bdd p₀) hlip₀ ht0 htT hα
    let hitSet (w : ℝ → EuclideanSpace ℝ (Fin d)) : Set ℝ :=
      {τ ∈ Set.Icc t T | ∃ j : Fin N, p₀ j = 0 ∧ w τ ∈ targets j}
    have hno_early_hit {z : ℝ → EuclideanSpace ℝ (Fin d)} (hz_cont : ContinuousOn z (Set.Icc t T))
        (hz_sol : ∀ s ∈ Set.Icc t T, z s = x + ∫ r in t..s, f (z r) (α r)
          (visitingMemory targets p t z r))
        {sB : ℝ} (hsB : sB ∈ Set.Icc t T) (hy₀_clear : ∀ τ ∈ Set.Ico t sB, τ ∉ hitSet y₀) :
        ∀ τ ∈ Set.Ico t sB, ∀ j, p₀ j = 0 → z τ ∉ targets j := by
      intro τ hτ j hj0 hzτ
      have hHz_ne : (hitSet z).Nonempty := ⟨τ, ⟨hτ.1, hτ.2.le.trans hsB.2⟩, j, hj0, hzτ⟩
      have hHz_bdd : BddBelow (hitSet z) := ⟨t, fun _ h ↦ h.1.1⟩
      have hsM := (isClosed_hitSet_Icc htargets p₀ hz_cont).csInf_mem hHz_ne hHz_bdd
      have heq := eqOn_mode_trajectory_of_unhit hf_cont hf_bdd ⟨L, hL, hlip⟩ ht0 hsM.1 hα hz_cont
        hz_sol (fun u hu j' hj'0 hzu ↦
          notMem_of_lt_csInf hu.2 hHz_bdd ⟨⟨hu.1, hu.2.le.trans hsM.1.2⟩, j', hj'0, hzu⟩)
        ⟨hsM.1.1, le_rfl⟩
      obtain ⟨jS, hjS0, hzjS⟩ := hsM.2
      have hy₀_jS : y₀ (sInf (hitSet z)) ∈ targets jS := by
        have hz_eq : z (sInf (hitSet z)) = y₀ (sInf (hitSet z)) := heq; rwa [← hz_eq]
      exact hy₀_clear (sInf (hitSet z))
        ⟨hsM.1.1, (csInf_le hHz_bdd ⟨⟨hτ.1, hτ.2.le.trans hsB.2⟩, j, hj0, hzτ⟩).trans_lt hτ.2⟩
        ⟨hsM.1, jS, hjS0, hy₀_jS⟩
    by_cases hH_ne : (hitSet y₀).Nonempty
    · have hH_bdd : BddBelow (hitSet y₀) := ⟨t, fun _ h ↦ h.1.1⟩
      let t₁ := sInf (hitSet y₀)
      have ht₁_mem := (isClosed_hitSet_Icc htargets p₀ hy₀_cont).csInf_mem hH_ne hH_bdd
      have ht₁_Icc : t₁ ∈ Set.Icc t T := ht₁_mem.1; obtain ⟨j₁, hj₁_zero, hj₁_hit⟩ := ht₁_mem.2
      have hy₀_clear : ∀ τ ∈ Set.Ico t t₁, τ ∉ hitSet y₀ :=
        fun _ hτ ↦ notMem_of_lt_csInf hτ.2 hH_bdd
      let p₁ := visitingMemory targets p t y₀ t₁
      have hp₁_init : visitingMemory targets p₁ t₁ (fun _ ↦ y₀ t₁) t₁ = p₁ := by
        funext j; by_cases hj : y₀ t₁ ∈ targets j
        · exact (visitingMemory_apply_of_exists targets p₁ t₁ (fun _ ↦ y₀ t₁) t₁
            ⟨t₁, ⟨le_rfl, le_rfl⟩, hj⟩).trans
            (visitingMemory_apply_of_exists targets p t y₀ t₁ ⟨t₁, ⟨ht₁_Icc.1, le_rfl⟩, hj⟩).symm
        · exact visitingMemory_apply_of_not_exists targets p₁ t₁ (fun _ ↦ y₀ t₁) t₁
            fun ⟨_, _, h⟩ ↦ hj h
      have hp₀_le_p₁ : p₀ ≤ p₁ := fun j ↦ by
        rcases fin2_eq_zero_or_one (p₀ j) with h0 | h1
        · rw [h0]; exact Fin.zero_le _
        · rw [h1]; by_cases hxj : x ∈ targets j
          · have hp₁1 : p₁ j = 1 := visitingMemory_apply_of_exists _ _ _ _ _
              ⟨t, ⟨le_rfl, ht₁_Icc.1⟩, by simpa only [y₀, trajectory_initial] using hxj⟩
            rw [hp₁1]
          · have hpj : p j = 1 := (visitingMemory_apply_of_not_exists _ _ _ (fun _ ↦ x) _
              fun ⟨_, _, h⟩ ↦ hxj h).symm.trans h1
            exact hpj ▸ le_visitingMemory targets p t y₀ t₁ j
      have hp₁_j₁ : p₁ j₁ = 1 :=
        visitingMemory_apply_of_exists _ _ _ _ _ ⟨t₁, ⟨ht₁_Icc.1, le_rfl⟩, hj₁_hit⟩
      have hsum_lt : ∑ j : Fin N, (p₀ j).val < ∑ j : Fin N, (p₁ j).val :=
        Finset.sum_lt_sum (fun j _ ↦ Fin.le_iff_val_le_val.mp (hp₀_le_p₁ j))
          ⟨j₁, Finset.mem_univ j₁, by rw [hj₁_zero, hp₁_j₁]; decide⟩
      have hsum_le_N := sum_val_fin2_le p₁; have hk_eq : N - ∑ j : Fin N, (p₀ j).val = k := hk
      obtain ⟨yRem, hyRem_cont, hyRem_sol, hyRem_uniq⟩ :=
        ih (N - ∑ j : Fin N, (p₁ j).val) (by omega) (ht0.trans ht₁_Icc.1) ht₁_Icc.2 (y₀ t₁) p₁
          (by rw [hp₁_init])
      have hyRem_t₁ : yRem t₁ = y₀ t₁ := by
        simpa only [intervalIntegral.integral_same, add_zero] using hyRem_sol t₁ ⟨le_rfl, ht₁_Icc.2⟩
      let y (s : ℝ) := if s < t₁ then y₀ s else yRem s
      have hy_left : Set.EqOn y y₀ (Set.Icc t t₁) := fun s hs ↦ by
        dsimp only [y]; rcases hs.2.eq_or_lt with rfl | hlt
        · rw [ite_eq_right (not_lt.mpr le_rfl), hyRem_t₁]
        · exact ite_eq_left hlt
      have hy_right : Set.EqOn y yRem (Set.Icc t₁ T) := fun s hs ↦ ite_eq_right (not_lt.mpr hs.1)
      have hy_cont := continuousOn_glue_Icc ht₁_Icc.1 ht₁_Icc.2 hy₀_cont hyRem_cont hyRem_t₁
      have hy_int_left : ∀ s ∈ Set.Icc t t₁,
          y s = x + ∫ r in t..s, f (y r) (α r) (visitingMemory targets p t y r) := by
        intro s hs; rw [hy_left hs]; dsimp only [y₀]
        rw [trajectory_eq_add_intervalIntegral (f := fun w a ↦ f w a p₀) (x := x)
          (hf_cont p₀) (hf_bdd p₀) hlip₀ ht0 htT hα s ⟨hs.1, hs.2.trans ht₁_Icc.2⟩]
        congr 1; refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [show ∀ᵐ r : ℝ, r ≠ t₁ by simp [ae_iff, measure_singleton]] with r hr_ne hru
        rw [uIoc_of_le hs.1] at hru; have hr_lt : r < t₁ := (hru.2.trans hs.2).lt_of_ne hr_ne
        have hmem_r : visitingMemory targets p t y r = p₀ := by
          rw [visitingMemory_congr_Icc (hy_left.mono (Icc_subset_Icc_right hr_lt.le))]
          exact visitingMemory_eq_init_of_unhit hru.1.le (trajectory_initial _ T x t α)
            fun τ hτ j hj0 hyτ ↦ hy₀_clear τ ⟨hτ.1, hτ.2.trans_lt hr_lt⟩
              ⟨⟨hτ.1, (hτ.2.trans hr_lt.le).trans ht₁_Icc.2⟩, j, hj0, hyτ⟩
        rw [hy_left ⟨hru.1.le, hr_lt.le⟩, hmem_r]
      have hy_sol : ∀ s ∈ Set.Icc t T,
          y s = x + ∫ r in t..s, f (y r) (α r) (visitingMemory targets p t y r) := by
        have hint_y := integrableOn_visiting (targets := targets) (p := p) hf_cont hf_bdd
          ⟨L, hL, hlip⟩ ht0 htT hα hy_cont
        intro s hs; by_cases hst₁ : s ≤ t₁
        · exact hy_int_left s ⟨hs.1, hst₁⟩
        · have ht₁s : t₁ ≤ s := le_of_not_ge hst₁
          have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁_Icc.1).mpr
            (hint_y.mono_set (Icc_subset_Icc_right ht₁_Icc.2))
          have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁s).mpr
            (hint_y.mono_set (Icc_subset_Icc ht₁_Icc.1 hs.2))
          rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, ← add_assoc,
            ← hy_int_left t₁ ⟨ht₁_Icc.1, le_rfl⟩, hy_left ⟨ht₁_Icc.1, le_rfl⟩,
            hy_right ⟨ht₁s, hs.2⟩, hyRem_sol s ⟨ht₁s, hs.2⟩]
          congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [uIcc_of_le ht₁s] at hr; have hr_mem : r ∈ Set.Icc t₁ T := ⟨hr.1, hr.2.trans hs.2⟩
          change f (yRem r) (α r) (visitingMemory targets p₁ t₁ yRem r) =
            f (y r) (α r) (visitingMemory targets p t y r)
          rw [hy_right hr_mem, visitingMemory_split ht₁_Icc.1 hr.1 hy_left,
            visitingMemory_congr_Icc (hy_right.mono (Icc_subset_Icc_right hr_mem.2))]
      refine ⟨y, hy_cont, hy_sol, fun z hz_cont hz_sol ↦ ?_⟩
      have hz_left := eqOn_mode_trajectory_of_unhit hf_cont hf_bdd ⟨L, hL, hlip⟩ ht0 ht₁_Icc hα
        hz_cont hz_sol (hno_early_hit hz_cont hz_sol ht₁_Icc hy₀_clear)
      have hint_z := integrableOn_visiting (targets := targets) (p := p) hf_cont hf_bdd
        ⟨L, hL, hlip⟩ ht0 htT hα hz_cont
      have hz_right : Set.EqOn z yRem (Set.Icc t₁ T) := by
        refine hyRem_uniq z (hz_cont.mono (Icc_subset_Icc_left ht₁_Icc.1)) fun s hs ↦ ?_
        rw [eq_add_integral_right_of_split ht₁_Icc.1 hs.1 hs.2 hint_z (hz_sol t₁ ht₁_Icc)
          (hz_sol s ⟨ht₁_Icc.1.trans hs.1, hs.2⟩), hz_left ⟨ht₁_Icc.1, le_rfl⟩]
        congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hs.1] at hr; rw [visitingMemory_split ht₁_Icc.1 hr.1 hz_left]
      intro s hs; by_cases hst₁ : s ≤ t₁
      · exact (hz_left ⟨hs.1, hst₁⟩).trans (hy_left ⟨hs.1, hst₁⟩).symm
      · exact (hz_right ⟨le_of_not_ge hst₁, hs.2⟩).trans (hy_right ⟨le_of_not_ge hst₁, hs.2⟩).symm
    · have hy₀_clear_all : ∀ τ ∈ Set.Icc t T, τ ∉ hitSet y₀ := fun τ _ hm ↦ hH_ne ⟨τ, hm⟩
      have hy₀_mem : ∀ s ∈ Set.Icc t T, visitingMemory targets p t y₀ s = p₀ := fun s hs ↦
        visitingMemory_eq_init_of_unhit hs.1 (trajectory_initial _ T x t α)
          fun τ hτ j hj0 hyτ ↦ hy₀_clear_all τ ⟨hτ.1, hτ.2.trans hs.2⟩
            ⟨⟨hτ.1, hτ.2.trans hs.2⟩, j, hj0, hyτ⟩
      have hy₀_sol : ∀ s ∈ Set.Icc t T,
          y₀ s = x + ∫ r in t..s, f (y₀ r) (α r) (visitingMemory targets p t y₀ r) := by
        intro s hs; dsimp only [y₀]
        rw [trajectory_eq_add_intervalIntegral (f := fun w a ↦ f w a p₀) (x := x) (hf_cont p₀)
          (hf_bdd p₀) hlip₀ ht0 htT hα s hs]
        congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hs.1] at hr; rw [hy₀_mem r ⟨hr.1, hr.2.trans hs.2⟩]
      exact ⟨y₀, hy₀_cont, hy₀_sol, fun z hz_cont hz_sol ↦
        eqOn_mode_trajectory_of_unhit hf_cont hf_bdd ⟨L, hL, hlip⟩ ht0 ⟨htT, le_rfl⟩ hα hz_cont
          hz_sol (hno_early_hit hz_cont hz_sol ⟨htT, le_rfl⟩
            fun τ hτ ↦ hy₀_clear_all τ ⟨hτ.1, hτ.2.le⟩)⟩

private lemma visitingTrajectory_spec_aux (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hα : α ∈ admissibleControls A) :
    ContinuousOn (visitingTrajectory targets f T x t p α) (Set.Icc t T) ∧
      (∀ s ∈ Set.Icc t T, visitingTrajectory targets f T x t p α s =
        x + ∫ r in t..s, f (visitingTrajectory targets f T x t p α r) (α r)
          (visitingMemory targets p t (visitingTrajectory targets f T x t p α) r)) ∧
      ∀ z, ContinuousOn z (Set.Icc t T) →
        (∀ s ∈ Set.Icc t T, z s = x + ∫ r in t..s, f (z r) (α r)
          (visitingMemory targets p t z r)) →
        Set.EqOn z (visitingTrajectory targets f T x t p α) (Set.Icc t T) := by
  classical
  obtain ⟨y, hy_cont, hy_sol, hy_uniq⟩ := exists_visitingTrajectory_aux hf_cont hf_bdd hf_lip
    htargets hα (N - ∑ j : Fin N, (visitingMemory targets p t (fun _ ↦ x) t j).val) ht0 htT x p rfl
  have hcond : t ≤ T ∧ ∃ w : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn w (Set.Icc t T) ∧
      ∀ s ∈ Set.Icc t T, w s = x + ∫ r in t..s, f (w r) (α r) (visitingMemory targets p t w r) :=
    ⟨htT, y, hy_cont, hy_sol⟩
  have heq : visitingTrajectory targets f T x t p α = Classical.choose hcond.2 := dite_eq_left hcond
  rw [heq]; have hspec := Classical.choose_spec hcond.2
  exact ⟨hspec.1, hspec.2, fun z hz_cont hz_sol ↦
    (hy_uniq z hz_cont hz_sol).trans (hy_uniq _ hspec.1 hspec.2).symm⟩

/-- Continuity of `visitingTrajectory` on `[t, T]`. -/
theorem continuousOn_visitingTrajectory (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hα : α ∈ admissibleControls A) :
    ContinuousOn (visitingTrajectory targets f T x t p α) (Set.Icc t T) :=
  (visitingTrajectory_spec_aux hf_cont hf_bdd hf_lip htargets ht0 htT hα).1
/-- Integral equation satisfied by `visitingTrajectory` on `[t, T]`. -/
theorem visitingTrajectory_eq_add_intervalIntegral (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hα : α ∈ admissibleControls A) :
    ∀ s ∈ Set.Icc t T, visitingTrajectory targets f T x t p α s =
      x + ∫ r in t..s, f (visitingTrajectory targets f T x t p α r) (α r)
        (visitingMemory targets p t (visitingTrajectory targets f T x t p α) r) :=
  (visitingTrajectory_spec_aux hf_cont hf_bdd hf_lip htargets ht0 htT hα).2.1
/-- Uniqueness on `[t, T]` of continuous integral solutions to `\eqref{eq_stato}`. -/
theorem eqOn_visitingTrajectory_of_eq_add_intervalIntegral {z : ℝ → EuclideanSpace ℝ (Fin d)}
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hα : α ∈ admissibleControls A)
    (hz_cont : ContinuousOn z (Set.Icc t T))
    (hz_sol : ∀ s ∈ Set.Icc t T, z s = x + ∫ r in t..s, f (z r) (α r)
      (visitingMemory targets p t z r)) :
    Set.EqOn z (visitingTrajectory targets f T x t p α) (Set.Icc t T) :=
  (visitingTrajectory_spec_aux hf_cont hf_bdd hf_lip htargets ht0 htT hα).2.2 z hz_cont hz_sol
private lemma ac_and_ae_deriv_visitingTrajectory (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hα : α ∈ admissibleControls A) :
    AbsolutelyContinuousOnInterval (visitingTrajectory targets f T x t p α) t T ∧
      ∀ᵐ s ∂volume.restrict (Set.Icc t T), HasDerivAt (visitingTrajectory targets f T x t p α)
        (f (visitingTrajectory targets f T x t p α s) (α s)
          (visitingMemory targets p t (visitingTrajectory targets f T x t p α) s)) s :=
  (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral htT
    (integrableOn_visiting (targets := targets) (p := p) hf_cont hf_bdd hf_lip ht0 htT hα
      (continuousOn_visitingTrajectory (x := x) (p := p) hf_cont hf_bdd hf_lip htargets
        ht0 htT hα))).mpr fun s hs ↦ by
    rw [visitingTrajectory_initial]
    exact visitingTrajectory_eq_add_intervalIntegral hf_cont hf_bdd hf_lip htargets ht0 htT hα s hs
/-- Absolute continuity of `visitingTrajectory` on `[t, T]`. -/
theorem absolutelyContinuousOnInterval_visitingTrajectory (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hα : α ∈ admissibleControls A) :
    AbsolutelyContinuousOnInterval (visitingTrajectory targets f T x t p α) t T :=
  (ac_and_ae_deriv_visitingTrajectory hf_cont hf_bdd hf_lip htargets ht0 htT hα).1
/-- Almost-everywhere differential equation `y'(s) = f(y(s), α(s), q(s))` on `[t, T]`. -/
theorem ae_hasDerivAt_visitingTrajectory (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hα : α ∈ admissibleControls A) :
    ∀ᵐ s ∂volume.restrict (Set.Icc t T), HasDerivAt (visitingTrajectory targets f T x t p α)
      (f (visitingTrajectory targets f T x t p α s) (α s)
        (visitingMemory targets p t (visitingTrajectory targets f T x t p α) s)) s :=
  (ac_and_ae_deriv_visitingTrajectory hf_cont hf_bdd hf_lip htargets ht0 htT hα).2
/-- Global existence and uniqueness on `[t, T]` of an absolutely continuous solution to
`\eqref{eq_stato}`. -/
theorem exists_visitingTrajectory (ht0 : 0 ≤ t) (htT : t ≤ T) (hα : α ∈ admissibleControls A) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn y (Set.Icc t T) ∧
      AbsolutelyContinuousOnInterval y t T ∧
      (∀ s ∈ Set.Icc t T, y s = x + ∫ r in t..s, f (y r) (α r) (visitingMemory targets p t y r)) ∧
      ∀ z, ContinuousOn z (Set.Icc t T) →
        (∀ s ∈ Set.Icc t T, z s = x + ∫ r in t..s, f (z r) (α r)
          (visitingMemory targets p t z r)) → Set.EqOn z y (Set.Icc t T) :=
  ⟨visitingTrajectory targets f T x t p α,
    continuousOn_visitingTrajectory hf_cont hf_bdd hf_lip htargets ht0 htT hα,
    absolutelyContinuousOnInterval_visitingTrajectory hf_cont hf_bdd hf_lip htargets ht0 htT hα,
    visitingTrajectory_eq_add_intervalIntegral hf_cont hf_bdd hf_lip htargets ht0 htT hα,
    fun _ ↦ eqOn_visitingTrajectory_of_eq_add_intervalIntegral hf_cont hf_bdd hf_lip htargets
      ht0 htT hα⟩
end VisitingProperties
end VisitingMemory
end Papers.arxiv_2012_07705
