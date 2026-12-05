module

public import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.Analysis.ODE.Gronwall

/-!
# Continuous-Time Dichotomy Preliminaries for Nonautonomous Shadowing

Continuous-time linear ODE propagators on `[0, ∞)`, differentiable half-line growth rates with
monotone-differentiable fundamental theorem of calculus weight integrals, three-way exponential
trichotomies on Banach spaces, and adapted Lyapunov norms with comparison inequalities.

In Section 2 of `arXiv:2012.06797v1`, `μ : [0, ∞) → ℝ` is assumed strictly increasing and
differentiable with `μ(0) = 1` and `lim_{t → ∞} μ(t) = ∞`
(`Papers.arxiv_2012_06797.IsHalfLineMuRate`), which allows isolated points where `μ'(t) = 0`
(such as `μ(t) = 1 + t^3` at `t = 0`). The formalization keeps `IsHalfLineMuRate` faithful
without `C¹` or global `0 < μ'` assumptions, proves the norm comparison lemma (Lemma 2.1) on
`E^s(t) ∪ E^u(t)` unconditionally, and states `0 < derivWithin μ (Ici 0) t` explicitly where
positive definiteness on the central direction is required.

## Main declarations

- **Half-line ODE propagators**:
  `Papers.arxiv_2012_06797.extendHalfLineOp`, `Papers.arxiv_2012_06797.halfLineODEEvol`,
  `Papers.arxiv_2012_06797.IsHalfLineODEEvol`,
  `Papers.arxiv_2012_06797.isHalfLineODEEvol_halfLineODEEvol`,
  `Papers.arxiv_2012_06797.IsHalfLineODEEvol.of_isLinearODEEvol`,
  `Papers.arxiv_2012_06797.eq_of_isHalfLineODEEvol`,
  `Papers.arxiv_2012_06797.IsHalfLineODEEvol.eq_halfLineODEEvol`,
  `Papers.arxiv_2012_06797.IsHalfLineODEEvol.comp`,
  `Papers.arxiv_2012_06797.IsHalfLineODEEvol.hasDerivWithinAt_snd`,
  `Papers.arxiv_2012_06797.IsHalfLineODEEvol.continuousOn_fst`,
  `Papers.arxiv_2012_06797.IsHalfLineODEEvol.continuousOn_snd`,
  `Papers.arxiv_2012_06797.IsHalfLineODEEvol.exists_opNorm_bound`,
  `Papers.arxiv_2012_06797.IsHalfLineODEEvol.isHalfLineEvolutionFamily`.
- **Half-line growth rates and weight integrals**:
  `Papers.arxiv_2012_06797.IsHalfLineMuRate`,
  `Papers.arxiv_2012_06797.IsHalfLineMuRate.isHalfLineGrowthRate`,
  `Papers.arxiv_2012_06797.IsHalfLineMuRate.intervalIntegrable_derivWithin`,
  `Papers.arxiv_2012_06797.IsHalfLineMuRate.intervalIntegral_rpow_mul_derivWithin`,
  `Papers.arxiv_2012_06797.IsHalfLineMuRate.intervalIntegral_neg_rpow_mul_derivWithin`,
  `Papers.arxiv_2012_06797.IsHalfLineMuRate.integral_fwd_weight`,
  `Papers.arxiv_2012_06797.IsHalfLineMuRate.integrableOn_Ioi_bwd_weight`,
  `Papers.arxiv_2012_06797.IsHalfLineMuRate.integral_Ioi_bwd_weight`.
- **Three-way exponential trichotomy**:
  `Papers.arxiv_2012_06797.HasHalfLineTrichotomyWith`,
  `Papers.arxiv_2012_06797.HasHalfLineTrichotomyWith.opNorm_P₃_le`,
  `Papers.arxiv_2012_06797.HasHalfLineTrichotomyWith.opNorm_P₃_le_mul`,
  `Papers.arxiv_2012_06797.HasHalfLineTrichotomyWith.hasContMuDichotomyOnWith`.
- **Adapted Lyapunov norms**:
  `Papers.arxiv_2012_06797.adaptedTrichotomyNorm`,
  `Papers.arxiv_2012_06797.norm_le_adaptedTrichotomyNorm_of_mem_range`,
  `Papers.arxiv_2012_06797.norm_le_max_adaptedTrichotomyNorm`,
  `Papers.arxiv_2012_06797.adaptedTrichotomyNorm_fwd_proj_le`,
  `Papers.arxiv_2012_06797.adaptedTrichotomyNorm_bwd_proj_le`,
  `Papers.arxiv_2012_06797.adaptedTrichotomyNorm_integral_le`,
  `Papers.arxiv_2012_06797.adaptedTrichotomyNorm_intervalIntegral_le`.

## Source correspondence

- `main.tex`, Section 2 (Lemma 2.1, equations (2.1)–(2.8), lines 225–322) and the
  projection norm estimate in Section 3 (line 412).
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2012_06797

/-! ### 1. Half-line linear ODE propagators -/

section HalfLineODE

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Extension of `A : ℝ → X →L[ℝ] X` to `ℝ` by clamping `t` at `0`: `A (max t 0)`. -/
@[expose] def extendHalfLineOp (A : ℝ → X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X := A (max t 0)

lemma extendHalfLineOp_def (A : ℝ → X →L[ℝ] X) (t : ℝ) : extendHalfLineOp A t = A (max t 0) := rfl

@[simp, grind =] lemma extendHalfLineOp_apply (A : ℝ → X →L[ℝ] X) (t : ℝ) (x : X) :
    extendHalfLineOp A t x = A (max t 0) x := rfl

lemma extendHalfLineOp_of_nonneg (A : ℝ → X →L[ℝ] X) {t : ℝ} (ht : 0 ≤ t) :
    extendHalfLineOp A t = A t := by rw [extendHalfLineOp_def, max_eq_left ht]

/-- If `A` is continuous on `[0, ∞)`, then `extendHalfLineOp A` is continuous on `ℝ`. -/
theorem continuous_extendHalfLineOp {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) :
    Continuous (extendHalfLineOp A) :=
  hA.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0

/-- Half-line linear ODE propagator associated with `A : ℝ → X →L[ℝ] X`, defined via
`Dynamics.linearODEEvol (extendHalfLineOp A)`. -/
@[expose] noncomputable def halfLineODEEvol (A : ℝ → X →L[ℝ] X) (t s : ℝ) : X →L[ℝ] X :=
  Dynamics.linearODEEvol (extendHalfLineOp A) t s

lemma halfLineODEEvol_def (A : ℝ → X →L[ℝ] X) (t s : ℝ) :
    halfLineODEEvol A t s = Dynamics.linearODEEvol (extendHalfLineOp A) t s := rfl

@[simp, grind =] lemma halfLineODEEvol_apply (A : ℝ → X →L[ℝ] X) (t s : ℝ) (x : X) :
    halfLineODEEvol A t s x = Dynamics.linearODEEvol (extendHalfLineOp A) t s x := rfl

/-- `IsHalfLineODEEvol A T` states that `T(t, s)` is a propagator on `[0, ∞)` for `x' = A(t) x`,
i.e. `T(t, t) = Id` and `∂_t T(t, s) = A(t) ∘ T(t, s)` within `[0, ∞)` for all `t, s ≥ 0`. -/
@[expose] def IsHalfLineODEEvol (A : ℝ → X →L[ℝ] X) (T : ℝ → ℝ → X →L[ℝ] X) : Prop :=
  (∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X) ∧
    ∀ t ≥ 0, ∀ s ≥ 0, HasDerivWithinAt (fun τ ↦ T τ s) ((A t).comp (T t s)) (Ici 0) t

lemma isHalfLineODEEvol_def (A : ℝ → X →L[ℝ] X) (T : ℝ → ℝ → X →L[ℝ] X) :
    IsHalfLineODEEvol A T =
      ((∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X) ∧
        ∀ t ≥ 0, ∀ s ≥ 0, HasDerivWithinAt (fun τ ↦ T τ s) ((A t).comp (T t s)) (Ici 0) t) := rfl

lemma isHalfLineODEEvol_iff {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X} :
    IsHalfLineODEEvol A T ↔
      ((∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X) ∧
        ∀ t ≥ 0, ∀ s ≥ 0, HasDerivWithinAt (fun τ ↦ T τ s) ((A t).comp (T t s)) (Ici 0) t) :=
  Iff.rfl

lemma IsHalfLineODEEvol.diag {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsHalfLineODEEvol A T) {t : ℝ} (ht : 0 ≤ t) :
    T t t = ContinuousLinearMap.id ℝ X := hT.1 t ht
lemma IsHalfLineODEEvol.diag_apply {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsHalfLineODEEvol A T) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    T t t x = x := DFunLike.congr_fun (hT.diag ht) x
lemma IsHalfLineODEEvol.hasDerivWithinAt_fst {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsHalfLineODEEvol A T) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun τ ↦ T τ s) ((A t).comp (T t s)) (Ici 0) t := hT.2 t ht s hs
lemma IsHalfLineODEEvol.hasDerivWithinAt_apply {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsHalfLineODEEvol A T) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (x : X) :
    HasDerivWithinAt (fun τ ↦ T τ s x) (A t (T t s x)) (Ici 0) t := by
  simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
    (hT.hasDerivWithinAt_fst ht hs).clm_apply (hasDerivWithinAt_const t (Ici 0) x)

/-- Continuity of `t ↦ T t s` on `[0, ∞)` for a half-line ODE propagator. -/
theorem IsHalfLineODEEvol.continuousOn_fst {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsHalfLineODEEvol A T) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun t ↦ T t s) (Ici 0) :=
  fun _ ht ↦ (hT.hasDerivWithinAt_fst ht hs).continuousWithinAt

/-- Every whole-line linear ODE propagator restricts to a half-line ODE propagator. -/
theorem IsHalfLineODEEvol.of_isLinearODEEvol {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : Dynamics.IsLinearODEEvol A T) : IsHalfLineODEEvol A T :=
  ⟨fun t _ ↦ hT.diag t, fun t _ s _ ↦ (hT.hasDerivAt_fst t s).hasDerivWithinAt⟩

/-- If `T` is a whole-line ODE propagator for `B` and `B` agrees with `A` on `[0, ∞)`, then `T` is
a half-line ODE propagator for `A`. -/
theorem IsHalfLineODEEvol.of_isLinearODEEvol_eqOn {A B : ℝ → X →L[ℝ] X}
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : Dynamics.IsLinearODEEvol B T) (hBA : ∀ t ≥ 0, B t = A t) :
    IsHalfLineODEEvol A T :=
  ⟨fun t _ ↦ hT.diag t, fun t ht s _ ↦ by
    rw [← hBA t ht]; exact (hT.hasDerivAt_fst t s).hasDerivWithinAt⟩

/-- Uniqueness of half-line ODE propagators on `[0, ∞) × [0, ∞)` for `A` continuous on `[0, ∞)`. -/
theorem eq_of_isHalfLineODEEvol {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {T₁ T₂ : ℝ → ℝ → X →L[ℝ] X} (h₁ : IsHalfLineODEEvol A T₁) (h₂ : IsHalfLineODEEvol A T₂)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) : T₁ t s = T₂ t s := by
  set b := max s t
  have hsub : Icc 0 b ⊆ Ici 0 := fun _ hτ ↦ hτ.1
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.mono hsub)
  have hf : ∀ τ ∈ Icc 0 b,
      HasDerivWithinAt (fun u ↦ T₁ u s - T₂ u s) ((A τ).comp (T₁ τ s - T₂ τ s)) (Icc 0 b) τ :=
    fun τ hτ ↦ by
      rw [ContinuousLinearMap.comp_sub]
      exact ((h₁.hasDerivWithinAt_fst hτ.1 hs).sub (h₂.hasDerivWithinAt_fst hτ.1 hs)).mono hsub
  have hbound : ∀ τ ∈ Icc 0 b, ‖(A τ).comp (T₁ τ s - T₂ τ s)‖ ≤ K * ‖T₁ τ s - T₂ τ s‖ :=
    fun τ hτ ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hK τ hτ) (norm_nonneg _))
  exact sub_eq_zero.mp (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hf hbound
    ⟨hs, le_max_left s t⟩ (by rw [h₁.diag hs, h₂.diag hs, sub_self]) t ⟨ht, le_max_right s t⟩)

section Complete

variable [CompleteSpace X]

/-- For `A` continuous on `[0, ∞)`, `halfLineODEEvol A` is a half-line ODE propagator for `A`. -/
theorem isHalfLineODEEvol_halfLineODEEvol {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) :
    IsHalfLineODEEvol A (halfLineODEEvol A) :=
  IsHalfLineODEEvol.of_isLinearODEEvol_eqOn
    (Dynamics.isLinearODEEvol_linearODEEvol (continuous_extendHalfLineOp hA))
    fun _ ht ↦ extendHalfLineOp_of_nonneg A ht

/-- Every half-line ODE propagator for `A` equals `halfLineODEEvol A` on `[0, ∞) × [0, ∞)`. -/
theorem IsHalfLineODEEvol.eq_halfLineODEEvol {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : IsHalfLineODEEvol A T) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    T t s = halfLineODEEvol A t s :=
  eq_of_isHalfLineODEEvol hA hT (isHalfLineODEEvol_halfLineODEEvol hA) ht hs

/-- Cocycle law `(T t s).comp (T s r) = T t r` for `t, s, r ≥ 0`. -/
theorem IsHalfLineODEEvol.comp {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : IsHalfLineODEEvol A T)
    {t s r : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hr : 0 ≤ r) :
    (T t s).comp (T s r) = T t r := by
  rw [hT.eq_halfLineODEEvol hA ht hs, hT.eq_halfLineODEEvol hA hs hr,
    hT.eq_halfLineODEEvol hA ht hr, halfLineODEEvol_def]
  exact (Dynamics.isLinearODEEvol_linearODEEvol (continuous_extendHalfLineOp hA)).comp
    (continuous_extendHalfLineOp hA) t s r

lemma IsHalfLineODEEvol.comp_apply {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : IsHalfLineODEEvol A T)
    {t s r : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hr : 0 ≤ r) (x : X) :
    T t s (T s r x) = T t r x := DFunLike.congr_fun (hT.comp hA ht hs hr) x

/-- Invertibility `(T t s).comp (T s t) = Id` for `t, s ≥ 0`. -/
theorem IsHalfLineODEEvol.comp_symm {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : IsHalfLineODEEvol A T) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (T t s).comp (T s t) = ContinuousLinearMap.id ℝ X :=
  (hT.comp hA ht hs ht).trans (hT.diag ht)

lemma IsHalfLineODEEvol.comp_symm_apply {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : IsHalfLineODEEvol A T) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (x : X) : T t s (T s t x) = x := DFunLike.congr_fun (hT.comp_symm hA ht hs) x

/-- Second-variable derivative `∂_s T(t, s) = -(T(t, s) ∘ A(s))` within `[0, ∞)` for `t, s ≥ 0`. -/
theorem IsHalfLineODEEvol.hasDerivWithinAt_snd {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : IsHalfLineODEEvol A T) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    HasDerivWithinAt (fun σ ↦ T t σ) (-((T t s).comp (A s))) (Ici 0) s := by
  have hlin := Dynamics.isLinearODEEvol_linearODEEvol (continuous_extendHalfLineOp hA)
  have hd :=
    (hlin.hasDerivAt_snd (continuous_extendHalfLineOp hA) t s).hasDerivWithinAt (s := Ici 0)
  rw [extendHalfLineOp_of_nonneg A hs, ← halfLineODEEvol_def,
    ← hT.eq_halfLineODEEvol hA ht hs] at hd
  exact hd.congr_of_mem (fun σ hσ ↦ hT.eq_halfLineODEEvol hA ht hσ) hs

/-- Continuity of `s ↦ T t s` on `[0, ∞)` for a half-line ODE propagator. -/
theorem IsHalfLineODEEvol.continuousOn_snd {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : IsHalfLineODEEvol A T) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun s ↦ T t s) (Ici 0) :=
  fun _ hs ↦ (hT.hasDerivWithinAt_snd hA ht hs).continuousWithinAt

/-- Joint continuity of `(t, s) ↦ T t s` on `[0, ∞) × [0, ∞)`. -/
theorem IsHalfLineODEEvol.continuousOn_prod {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : IsHalfLineODEEvol A T) :
    ContinuousOn (fun p : ℝ × ℝ ↦ T p.1 p.2) (Ici 0 ×ˢ Ici 0) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ T p.1 0) (Ici 0 ×ˢ Ici 0) :=
    (hT.continuousOn_fst le_rfl).comp _root_.continuousOn_fst fun _ hp ↦ hp.1
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ T 0 p.2) (Ici 0 ×ˢ Ici 0) :=
    (hT.continuousOn_snd hA le_rfl).comp _root_.continuousOn_snd fun _ hp ↦ hp.2
  have hcomp : ContinuousOn (fun p : ℝ × ℝ ↦ (T p.1 0).comp (T 0 p.2)) (Ici 0 ×ˢ Ici 0) :=
    (ContinuousLinearMap.compL ℝ X X X).continuous₂.comp_continuousOn (h1.prodMk h2)
  exact hcomp.congr fun _ hp ↦ (hT.comp hA hp.1 le_rfl hp.2).symm

/-- Local uniform operator norm bound for `T` on `[0, b] × [0, b]`. -/
theorem IsHalfLineODEEvol.exists_opNorm_bound {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : IsHalfLineODEEvol A T) (b : ℝ) :
    ∃ M ≥ 0, ∀ t ∈ Icc 0 b, ∀ s ∈ Icc 0 b, ‖T t s‖ ≤ M := by
  have hsub : Icc 0 b ×ˢ Icc 0 b ⊆ Ici 0 ×ˢ Ici 0 :=
    prod_mono Icc_subset_Ici_self Icc_subset_Ici_self
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((hT.continuousOn_prod hA).mono hsub)
  exact ⟨max M 0, le_max_right M 0, fun t ht s hs ↦ (hM (t, s) ⟨ht, hs⟩).trans (le_max_left M 0)⟩

/-- Every half-line ODE propagator for `A` continuous on `[0, ∞)` is a half-line evolution
family in the sense of `Dynamics.IsHalfLineEvolutionFamily`. -/
theorem IsHalfLineODEEvol.isHalfLineEvolutionFamily {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {T : ℝ → ℝ → X →L[ℝ] X} (hT : IsHalfLineODEEvol A T) :
    Dynamics.IsHalfLineEvolutionFamily T := by
  rw [Dynamics.isHalfLineEvolutionFamily_iff, Dynamics.isEvolutionFamilyOn_iff]
  refine ⟨fun t ht ↦ hT.diag ht, fun t ht s hs r hr _ _ ↦ hT.comp hA ht hs hr, fun s hs v ↦ ?_⟩
  exact ((hT.continuousOn_fst hs).clm_apply continuousOn_const).mono inter_subset_left

end Complete

end HalfLineODE

/-! ### 2. Half-line growth rates and monotone-differentiable weight integrals -/

section GrowthRates

/-- `IsHalfLineMuRate μ` encodes the standing hypotheses on `μ : [0, ∞) → ℝ` (`main.tex`,
line 244): `μ` is strictly increasing and differentiable on `[0, ∞)` with `μ(0) = 1` and
`lim_{t → ∞} μ(t) = ∞`. -/
@[expose] def IsHalfLineMuRate (μ : ℝ → ℝ) : Prop :=
  StrictMonoOn μ (Ici 0) ∧ DifferentiableOn ℝ μ (Ici 0) ∧ μ 0 = 1 ∧ Tendsto μ atTop atTop

lemma isHalfLineMuRate_def (μ : ℝ → ℝ) :
    IsHalfLineMuRate μ =
      (StrictMonoOn μ (Ici 0) ∧ DifferentiableOn ℝ μ (Ici 0) ∧ μ 0 = 1 ∧
        Tendsto μ atTop atTop) := rfl

lemma isHalfLineMuRate_iff {μ : ℝ → ℝ} :
    IsHalfLineMuRate μ ↔
      (StrictMonoOn μ (Ici 0) ∧ DifferentiableOn ℝ μ (Ici 0) ∧ μ 0 = 1 ∧
        Tendsto μ atTop atTop) := Iff.rfl

lemma IsHalfLineMuRate.strictMonoOn {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ) :
    StrictMonoOn μ (Ici 0) := hμ.1
lemma IsHalfLineMuRate.differentiableOn {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ) :
    DifferentiableOn ℝ μ (Ici 0) := hμ.2.1
lemma IsHalfLineMuRate.apply_zero {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ) : μ 0 = 1 := hμ.2.2.1
lemma IsHalfLineMuRate.tendsto_atTop {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ) :
    Tendsto μ atTop atTop := hμ.2.2.2
lemma IsHalfLineMuRate.continuousOn {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ) :
    ContinuousOn μ (Ici 0) := hμ.differentiableOn.continuousOn
lemma IsHalfLineMuRate.monotoneOn {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ) :
    MonotoneOn μ (Ici 0) := hμ.strictMonoOn.monotoneOn
lemma IsHalfLineMuRate.one_le {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ μ t := by simpa only [hμ.apply_zero] using hμ.monotoneOn le_rfl ht ht
lemma IsHalfLineMuRate.pos {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ) {t : ℝ} (ht : 0 ≤ t) :
    0 < μ t := zero_lt_one.trans_le (hμ.one_le ht)
lemma IsHalfLineMuRate.ne_zero {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ) {t : ℝ} (ht : 0 ≤ t) :
    μ t ≠ 0 := (hμ.pos ht).ne'
lemma IsHalfLineMuRate.derivWithin_nonneg {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ) (t : ℝ) :
    0 ≤ derivWithin μ (Ici 0) t := hμ.monotoneOn.derivWithin_nonneg
lemma IsHalfLineMuRate.hasDerivWithinAt {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivWithinAt μ (derivWithin μ (Ici 0) t) (Ici 0) t :=
  (hμ.differentiableOn t ht).hasDerivWithinAt
lemma IsHalfLineMuRate.hasDerivAt_of_pos {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ) {t : ℝ}
    (ht : 0 < t) : HasDerivAt μ (derivWithin μ (Ici 0) t) t :=
  (hμ.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Compatibility bridge: every `IsHalfLineMuRate μ` satisfies `Dynamics.IsHalfLineGrowthRate μ`. -/
theorem IsHalfLineMuRate.isHalfLineGrowthRate {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ) :
    Dynamics.IsHalfLineGrowthRate μ := by
  rw [Dynamics.isHalfLineGrowthRate_iff]
  refine ⟨hμ.apply_zero, hμ.continuousOn, fun _ ht ↦ hμ.one_le ht, hμ.strictMonoOn.injOn,
    fun y hy ↦ ?_⟩
  rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hy1
  · exact ⟨0, le_rfl, hμ.apply_zero⟩
  · obtain ⟨B, hB⟩ := (Filter.tendsto_atTop.mp hμ.tendsto_atTop y).exists_forall_of_atTop
    have hmem : y ∈ Icc (μ 0) (μ (max B 0)) :=
      ⟨hμ.apply_zero ▸ hy1.le, hB (max B 0) (le_max_left B 0)⟩
    obtain ⟨t, ht, hty⟩ := intermediate_value_Icc (le_max_right B 0)
      (hμ.continuousOn.mono Icc_subset_Ici_self) hmem
    exact ⟨t, ht.1, hty⟩

/-- On `[a, b] ⊆ [0, ∞)`, `s ↦ derivWithin μ (Ici 0) s` is interval integrable without assuming `μ`
is `C¹`. -/
theorem IsHalfLineMuRate.intervalIntegrable_derivWithin {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ derivWithin μ (Ici 0) s) volume a b := by
  have hmono : MonotoneOn μ (uIcc a b) :=
    hμ.monotoneOn.mono (by rw [uIcc_of_le hab]; exact fun _ hx ↦ ha.trans hx.1)
  refine hmono.intervalIntegrable_deriv.congr fun s hs ↦ ?_
  rw [uIoc_of_le hab] at hs
  exact (derivWithin_of_mem_nhds (Ici_mem_nhds (ha.trans_lt hs.1))).symm

/-- Monotone-differentiable power rule FTC on `[a, b] ⊆ [0, ∞)` for any `p ≠ 0`:
`∫ s in a..b, μ s ^ (p - 1) * derivWithin μ (Ici 0) s = (μ b ^ p - μ a ^ p) / p`. -/
theorem IsHalfLineMuRate.intervalIntegral_rpow_mul_derivWithin_of_ne_zero {μ : ℝ → ℝ}
    (hμ : IsHalfLineMuRate μ) {p a b : ℝ} (hp : p ≠ 0) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, μ s ^ (p - 1) * derivWithin μ (Ici 0) s = (μ b ^ p - μ a ^ p) / p := by
  have hsub : Icc a b ⊆ Ici 0 := fun _ hx ↦ ha.trans hx.1
  have hcont_pow : ContinuousOn (fun s ↦ μ s ^ (p - 1)) (uIcc a b) :=
    ContinuousOn.rpow_const (hμ.continuousOn.mono (uIcc_of_le hab ▸ hsub))
      fun s hs ↦ Or.inl (hμ.ne_zero (hsub (uIcc_of_le hab ▸ hs)))
  have hint : IntervalIntegrable (fun s ↦ μ s ^ (p - 1) * derivWithin μ (Ici 0) s) volume a b :=
    (hμ.intervalIntegrable_derivWithin ha hab).continuousOn_mul hcont_pow
  have hF_cont : ContinuousOn (fun s ↦ μ s ^ p / p) (Icc a b) :=
    (ContinuousOn.rpow_const (hμ.continuousOn.mono hsub)
      fun s hs ↦ Or.inl (hμ.ne_zero (hsub hs))).div_const p
  have hF_deriv : ∀ s ∈ Ioo a b,
      HasDerivAt (fun s ↦ μ s ^ p / p) (μ s ^ (p - 1) * derivWithin μ (Ici 0) s) s :=
    fun s hs ↦ by
      have hs0 : 0 < s := ha.trans_lt hs.1
      have hpow : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * μ s ^ (p - 1)) (μ s) :=
        Real.hasDerivAt_rpow_const (Or.inl (hμ.ne_zero hs0.le))
      refine ((hpow.comp s (hμ.hasDerivAt_of_pos hs0)).div_const p).congr_deriv ?_
      field_simp [hp]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hF_deriv hint, sub_div]

/-- Monotone-differentiable power rule FTC on `[a, b] ⊆ [0, ∞)` for `p > 0`. -/
theorem IsHalfLineMuRate.intervalIntegral_rpow_mul_derivWithin {μ : ℝ → ℝ}
    (hμ : IsHalfLineMuRate μ) {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, μ s ^ (p - 1) * derivWithin μ (Ici 0) s = (μ b ^ p - μ a ^ p) / p :=
  hμ.intervalIntegral_rpow_mul_derivWithin_of_ne_zero hp.ne' ha hab

/-- Monotone-differentiable negative power rule FTC on `[a, b] ⊆ [0, ∞)` for `p > 0`. -/
theorem IsHalfLineMuRate.intervalIntegral_neg_rpow_mul_derivWithin {μ : ℝ → ℝ}
    (hμ : IsHalfLineMuRate μ) {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, μ s ^ (-p - 1) * derivWithin μ (Ici 0) s = (μ a ^ (-p) - μ b ^ (-p)) / p := by
  rw [hμ.intervalIntegral_rpow_mul_derivWithin_of_ne_zero (neg_ne_zero.mpr hp.ne') ha hab]
  ring

private lemma fwd_weight_eq {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ) {lam t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (μ t / μ s) ^ (-lam) * (derivWithin μ (Ici 0) s / μ s) =
      μ t ^ (-lam) * (μ s ^ (lam - 1) * derivWithin μ (Ici 0) s) := by
  have hμs : 0 < μ s := hμ.pos hs
  have hμt : 0 < μ t := hμ.pos ht
  rw [Real.div_rpow hμt.le hμs.le, Real.rpow_neg hμs.le, div_inv_eq_mul,
    show μ t ^ (-lam) * μ s ^ lam * (derivWithin μ (Ici 0) s / μ s) =
      μ t ^ (-lam) * ((μ s ^ lam * (μ s)⁻¹) * derivWithin μ (Ici 0) s) by
        rw [div_eq_mul_inv]; ring,
    ← Real.rpow_neg_one, ← Real.rpow_add hμs, sub_eq_add_neg]

private lemma bwd_weight_eq {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ) {lam t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (μ s / μ t) ^ (-lam) * (derivWithin μ (Ici 0) s / μ s) =
      μ t ^ lam * (μ s ^ (-lam - 1) * derivWithin μ (Ici 0) s) := by
  have hμs : 0 < μ s := hμ.pos hs
  have hμt : 0 < μ t := hμ.pos ht
  rw [Real.div_rpow hμs.le hμt.le, Real.rpow_neg hμt.le, div_inv_eq_mul,
    show μ s ^ (-lam) * μ t ^ lam * (derivWithin μ (Ici 0) s / μ s) =
      μ t ^ lam * ((μ s ^ (-lam) * (μ s)⁻¹) * derivWithin μ (Ici 0) s) by
        rw [div_eq_mul_inv]; ring,
    ← Real.rpow_neg_one, ← Real.rpow_add hμs, sub_eq_add_neg]

/-- Interval integrability of the forward weight `(μ t / μ s) ^ (-lam) * (μ'(s) / μ(s))` on
`[0, t]`. -/
theorem IsHalfLineMuRate.intervalIntegrable_fwd_weight {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ)
    (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun s ↦ (μ t / μ s) ^ (-lam) * (derivWithin μ (Ici 0) s / μ s)) volume 0 t := by
  have hcont : ContinuousOn (fun s ↦ μ t ^ (-lam) * μ s ^ (lam - 1)) (uIcc 0 t) :=
    continuousOn_const.mul (ContinuousOn.rpow_const
      (hμ.continuousOn.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self))
      fun s hs ↦ Or.inl (hμ.ne_zero (by rw [uIcc_of_le ht] at hs; exact hs.1)))
  refine ((hμ.intervalIntegrable_derivWithin le_rfl ht).continuousOn_mul hcont).congr
    fun s hs ↦ ?_
  rw [uIoc_of_le ht] at hs
  rw [fwd_weight_eq hμ ht hs.1.le]; ring

/-- Forward weight integral identity on `[0, t]` (`main.tex`, line 378):
`∫ s in 0..t, (μ t / μ s) ^ (-lam) * (μ'(s) / μ(s)) = (1 - 1 / μ(t)^lam) / lam`. -/
theorem IsHalfLineMuRate.integral_fwd_weight {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ)
    {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (μ t / μ s) ^ (-lam) * (derivWithin μ (Ici 0) s / μ s) =
      (1 - 1 / μ t ^ lam) / lam := by
  have hcongr : ∫ s in (0 : ℝ)..t, (μ t / μ s) ^ (-lam) * (derivWithin μ (Ici 0) s / μ s) =
      ∫ s in (0 : ℝ)..t, μ t ^ (-lam) * (μ s ^ (lam - 1) * derivWithin μ (Ici 0) s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht] at hs; exact fwd_weight_eq hμ ht hs.1
  rw [hcongr, intervalIntegral.integral_const_mul,
    hμ.intervalIntegral_rpow_mul_derivWithin hlam le_rfl ht, hμ.apply_zero, Real.one_rpow]
  have hμt : 0 < μ t := hμ.pos ht
  rw [Real.rpow_neg hμt.le, mul_div_assoc', mul_sub,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hμt _).ne', mul_one, one_div]

/-- Forward weight integral bound `∫ s in 0..t, (μ t / μ s) ^ (-lam) * (μ'(s) / μ(s)) ≤ 1 / lam`. -/
theorem IsHalfLineMuRate.integral_fwd_weight_le {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ)
    {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (μ t / μ s) ^ (-lam) * (derivWithin μ (Ici 0) s / μ s) ≤ 1 / lam := by
  rw [hμ.integral_fwd_weight hlam ht]
  have hnn : 0 ≤ 1 / μ t ^ lam := div_nonneg zero_le_one (Real.rpow_nonneg (hμ.pos ht).le _)
  exact div_le_div_of_nonneg_right (sub_le_self 1 hnn) hlam.le

private lemma intervalIntegral_bwd_weight_eq {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ)
    {lam t b : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) (htb : t ≤ b) :
    IntervalIntegrable
        (fun s ↦ (μ s / μ t) ^ (-lam) * (derivWithin μ (Ici 0) s / μ s)) volume t b ∧
      ∫ s in t..b, (μ s / μ t) ^ (-lam) * (derivWithin μ (Ici 0) s / μ s) =
        (1 - μ t ^ lam * μ b ^ (-lam)) / lam := by
  have hsub : uIcc t b ⊆ Ici 0 := by rw [uIcc_of_le htb]; exact fun _ hx ↦ ht.trans hx.1
  have hcont : ContinuousOn (fun s ↦ μ t ^ lam * μ s ^ (-lam - 1)) (uIcc t b) :=
    continuousOn_const.mul (ContinuousOn.rpow_const (hμ.continuousOn.mono hsub)
      fun s hs ↦ Or.inl (hμ.ne_zero (hsub hs)))
  have hint : IntervalIntegrable
      (fun s ↦ (μ s / μ t) ^ (-lam) * (derivWithin μ (Ici 0) s / μ s)) volume t b :=
    ((hμ.intervalIntegrable_derivWithin ht htb).continuousOn_mul hcont).congr fun s hs ↦ by
      rw [uIoc_of_le htb] at hs; rw [bwd_weight_eq hμ ht (ht.trans hs.1.le)]; ring
  have hcongr : ∫ s in t..b, (μ s / μ t) ^ (-lam) * (derivWithin μ (Ici 0) s / μ s) =
      ∫ s in t..b, μ t ^ lam * (μ s ^ (-lam - 1) * derivWithin μ (Ici 0) s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le htb] at hs; exact bwd_weight_eq hμ ht (ht.trans hs.1)
  rw [hcongr, intervalIntegral.integral_const_mul,
    hμ.intervalIntegral_neg_rpow_mul_derivWithin hlam ht htb]
  have hμt : 0 < μ t := hμ.pos ht
  refine ⟨hint, ?_⟩
  rw [mul_div_assoc', mul_sub, Real.rpow_neg hμt.le,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hμt _).ne']

/-- Improper integrability of the backward weight `(μ s / μ t) ^ (-lam) * (μ'(s) / μ(s))` on
`(t, ∞)` (`main.tex`, line 392). -/
theorem IsHalfLineMuRate.integrableOn_Ioi_bwd_weight {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ)
    {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ (μ s / μ t) ^ (-lam) * (derivWithin μ (Ici 0) s / μ s)) (Ioi t) := by
  let g : ℝ → ℝ := fun s ↦ (μ s / μ t) ^ (-lam) * (derivWithin μ (Ici 0) s / μ s)
  have hfi : ∀ b : ℝ, IntegrableOn g (Ioc t b) := fun b ↦ by
    rcases le_or_gt t b with htb | hbt
    · exact (intervalIntegral_bwd_weight_eq hμ hlam ht htb).1.1
    · rw [Ioc_eq_empty_of_le hbt.le]; exact integrableOn_empty
  have hbound : ∀ᶠ b in atTop, ∫ s in t..b, ‖g s‖ ≤ 1 / lam := by
    filter_upwards [eventually_ge_atTop t] with b htb
    have hcongr : ∫ s in t..b, ‖g s‖ = ∫ s in t..b, g s :=
      intervalIntegral.integral_congr fun s hs ↦ Real.norm_of_nonneg <| by
        rw [uIcc_of_le htb] at hs
        have hs0 : 0 ≤ s := ht.trans hs.1
        exact mul_nonneg (Real.rpow_nonneg (div_nonneg (hμ.pos hs0).le (hμ.pos ht).le) _)
          (div_nonneg (hμ.derivWithin_nonneg s) (hμ.pos hs0).le)
    rw [hcongr, (intervalIntegral_bwd_weight_eq hμ hlam ht htb).2]
    have hnn : 0 ≤ μ t ^ lam * μ b ^ (-lam) :=
      mul_nonneg (Real.rpow_nonneg (hμ.pos ht).le _)
        (Real.rpow_nonneg (hμ.pos (ht.trans htb)).le _)
    exact div_le_div_of_nonneg_right (sub_le_self 1 hnn) hlam.le
  exact integrableOn_Ioi_of_intervalIntegral_norm_bounded (1 / lam) t hfi tendsto_id hbound

/-- Backward weight improper integral identity on `(t, ∞)` (`main.tex`, line 392):
`∫ s in Ioi t, (μ s / μ t) ^ (-lam) * (μ'(s) / μ(s)) = 1 / lam`. -/
theorem IsHalfLineMuRate.integral_Ioi_bwd_weight {μ : ℝ → ℝ} (hμ : IsHalfLineMuRate μ)
    {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    ∫ s in Ioi t, (μ s / μ t) ^ (-lam) * (derivWithin μ (Ici 0) s / μ s) = 1 / lam := by
  have hint := hμ.integrableOn_Ioi_bwd_weight hlam ht
  have hlim1 := intervalIntegral_tendsto_integral_Ioi t hint tendsto_id
  have hlim2 : Tendsto (fun b : ℝ ↦ (1 - μ t ^ lam * μ b ^ (-lam)) / lam) atTop (𝓝 (1 / lam)) := by
    have hdec : Tendsto (fun b : ℝ ↦ μ b ^ (-lam)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hlam).comp hμ.tendsto_atTop
    simpa only [mul_zero, sub_zero, one_div] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.mul hdec)).div_const lam
  have hev : (fun b : ℝ ↦
      ∫ s in t..b, (μ s / μ t) ^ (-lam) * (derivWithin μ (Ici 0) s / μ s)) =ᶠ[atTop]
      fun b : ℝ ↦ (1 - μ t ^ lam * μ b ^ (-lam)) / lam := by
    filter_upwards [eventually_ge_atTop t] with b htb
    exact (intervalIntegral_bwd_weight_eq hμ hlam ht htb).2
  exact tendsto_nhds_unique (hlim1.congr' hev) hlim2

end GrowthRates

/-! ### 3. Three-way exponential trichotomy on `[0, ∞)` -/

section Trichotomy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Three-way half-line `(μ, ν)`-dichotomy / trichotomy for `T` on `[0, ∞)` with projections
`P₁, P₂, P₃`, growth rate `μ`, weight `ν`, and parameters `D > 0`, `lam > 0`, `d ≥ 0`
(conditions 1–4 of `main.tex`, lines 245–265). -/
@[expose] def HasHalfLineTrichotomyWith (T : ℝ → ℝ → X →L[ℝ] X) (P₁ P₂ P₃ : ℝ → X →L[ℝ] X)
    (μ ν : ℝ → ℝ) (D lam d : ℝ) : Prop :=
  0 < D ∧ 0 < lam ∧ 0 ≤ d ∧ (∀ t ≥ 0, 1 ≤ ν t) ∧
    (∀ t ≥ 0, P₁ t + P₂ t + P₃ t = ContinuousLinearMap.id ℝ X) ∧
    (∀ t ≥ 0, (P₁ t).comp (P₂ t) = 0 ∧ (P₁ t).comp (P₃ t) = 0 ∧
      (P₂ t).comp (P₁ t) = 0 ∧ (P₂ t).comp (P₃ t) = 0 ∧
      (P₃ t).comp (P₁ t) = 0 ∧ (P₃ t).comp (P₂ t) = 0) ∧
    (∀ t ≥ 0, ∀ s ≥ 0, (T t s).comp (P₁ s) = (P₁ t).comp (T t s) ∧
      (T t s).comp (P₂ s) = (P₂ t).comp (T t s) ∧
      (T t s).comp (P₃ s) = (P₃ t).comp (T t s)) ∧
    (∀ t ≥ 0, ∀ s ≥ 0, s ≤ t → ‖(T t s).comp (P₁ s)‖ ≤ D * (μ t / μ s) ^ (-lam) * ν s ^ d) ∧
    (∀ t ≥ 0, ∀ s ≥ 0, t ≤ s → ‖(T t s).comp (P₂ s)‖ ≤ D * (μ s / μ t) ^ (-lam) * ν s ^ d)

lemma hasHalfLineTrichotomyWith_def (T : ℝ → ℝ → X →L[ℝ] X) (P₁ P₂ P₃ : ℝ → X →L[ℝ] X)
    (μ ν : ℝ → ℝ) (D lam d : ℝ) :
    HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d =
      (0 < D ∧ 0 < lam ∧ 0 ≤ d ∧ (∀ t ≥ 0, 1 ≤ ν t) ∧
        (∀ t ≥ 0, P₁ t + P₂ t + P₃ t = ContinuousLinearMap.id ℝ X) ∧
        (∀ t ≥ 0, (P₁ t).comp (P₂ t) = 0 ∧ (P₁ t).comp (P₃ t) = 0 ∧
          (P₂ t).comp (P₁ t) = 0 ∧ (P₂ t).comp (P₃ t) = 0 ∧
          (P₃ t).comp (P₁ t) = 0 ∧ (P₃ t).comp (P₂ t) = 0) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, (T t s).comp (P₁ s) = (P₁ t).comp (T t s) ∧
          (T t s).comp (P₂ s) = (P₂ t).comp (T t s) ∧
          (T t s).comp (P₃ s) = (P₃ t).comp (T t s)) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, s ≤ t →
          ‖(T t s).comp (P₁ s)‖ ≤ D * (μ t / μ s) ^ (-lam) * ν s ^ d) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, t ≤ s →
          ‖(T t s).comp (P₂ s)‖ ≤ D * (μ s / μ t) ^ (-lam) * ν s ^ d)) := rfl

lemma hasHalfLineTrichotomyWith_iff {T : ℝ → ℝ → X →L[ℝ] X} {P₁ P₂ P₃ : ℝ → X →L[ℝ] X}
    {μ ν : ℝ → ℝ} {D lam d : ℝ} :
    HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d ↔
      (0 < D ∧ 0 < lam ∧ 0 ≤ d ∧ (∀ t ≥ 0, 1 ≤ ν t) ∧
        (∀ t ≥ 0, P₁ t + P₂ t + P₃ t = ContinuousLinearMap.id ℝ X) ∧
        (∀ t ≥ 0, (P₁ t).comp (P₂ t) = 0 ∧ (P₁ t).comp (P₃ t) = 0 ∧
          (P₂ t).comp (P₁ t) = 0 ∧ (P₂ t).comp (P₃ t) = 0 ∧
          (P₃ t).comp (P₁ t) = 0 ∧ (P₃ t).comp (P₂ t) = 0) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, (T t s).comp (P₁ s) = (P₁ t).comp (T t s) ∧
          (T t s).comp (P₂ s) = (P₂ t).comp (T t s) ∧
          (T t s).comp (P₃ s) = (P₃ t).comp (T t s)) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, s ≤ t →
          ‖(T t s).comp (P₁ s)‖ ≤ D * (μ t / μ s) ^ (-lam) * ν s ^ d) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, t ≤ s →
          ‖(T t s).comp (P₂ s)‖ ≤ D * (μ s / μ t) ^ (-lam) * ν s ^ d)) := Iff.rfl

section TrichotomyAPI

variable {T : ℝ → ℝ → X →L[ℝ] X} {P₁ P₂ P₃ : ℝ → X →L[ℝ] X} {μ ν : ℝ → ℝ} {D lam d : ℝ}

lemma HasHalfLineTrichotomyWith.D_pos
    (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) : 0 < D := h.1
lemma HasHalfLineTrichotomyWith.lam_pos
    (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) : 0 < lam := h.2.1
lemma HasHalfLineTrichotomyWith.d_nonneg
    (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) : 0 ≤ d := h.2.2.1
lemma HasHalfLineTrichotomyWith.one_le_nu (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) : 1 ≤ ν t := h.2.2.2.1 t ht
lemma HasHalfLineTrichotomyWith.one_le_nu_rpow
    (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ ν t ^ d := Real.one_le_rpow (h.one_le_nu ht) h.d_nonneg
lemma HasHalfLineTrichotomyWith.sum_proj (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) : P₁ t + P₂ t + P₃ t = ContinuousLinearMap.id ℝ X := h.2.2.2.2.1 t ht
lemma HasHalfLineTrichotomyWith.ortho₁₂ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) : (P₁ t).comp (P₂ t) = 0 := (h.2.2.2.2.2.1 t ht).1
lemma HasHalfLineTrichotomyWith.ortho₁₃ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) : (P₁ t).comp (P₃ t) = 0 := (h.2.2.2.2.2.1 t ht).2.1
lemma HasHalfLineTrichotomyWith.ortho₂₁ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) : (P₂ t).comp (P₁ t) = 0 := (h.2.2.2.2.2.1 t ht).2.2.1
lemma HasHalfLineTrichotomyWith.ortho₂₃ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) : (P₂ t).comp (P₃ t) = 0 := (h.2.2.2.2.2.1 t ht).2.2.2.1
lemma HasHalfLineTrichotomyWith.ortho₃₁ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) : (P₃ t).comp (P₁ t) = 0 := (h.2.2.2.2.2.1 t ht).2.2.2.2.1
lemma HasHalfLineTrichotomyWith.ortho₃₂ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) : (P₃ t).comp (P₂ t) = 0 := (h.2.2.2.2.2.1 t ht).2.2.2.2.2
lemma HasHalfLineTrichotomyWith.comm₁ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) : (T t s).comp (P₁ s) = (P₁ t).comp (T t s) :=
  (h.2.2.2.2.2.2.1 t ht s hs).1
lemma HasHalfLineTrichotomyWith.comm₂ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) : (T t s).comp (P₂ s) = (P₂ t).comp (T t s) :=
  (h.2.2.2.2.2.2.1 t ht s hs).2.1
lemma HasHalfLineTrichotomyWith.comm₃ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) : (T t s).comp (P₃ s) = (P₃ t).comp (T t s) :=
  (h.2.2.2.2.2.2.1 t ht s hs).2.2
lemma HasHalfLineTrichotomyWith.bound₁ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖(T t s).comp (P₁ s)‖ ≤ D * (μ t / μ s) ^ (-lam) * ν s ^ d :=
  h.2.2.2.2.2.2.2.1 t ht s hs hst
lemma HasHalfLineTrichotomyWith.bound₂ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t ≤ s) :
    ‖(T t s).comp (P₂ s)‖ ≤ D * (μ s / μ t) ^ (-lam) * ν s ^ d :=
  h.2.2.2.2.2.2.2.2 t ht s hs hts

private lemma comp_idem_of_sum_ortho {A B C : X →L[ℝ] X}
    (hsum : A + B + C = ContinuousLinearMap.id ℝ X) (hAB : A.comp B = 0) (hAC : A.comp C = 0) :
    A.comp A = A := by
  calc A.comp A = A.comp (A + B + C) := by
        rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add,
          hAB, hAC, add_zero, add_zero]
    _ = A := by rw [hsum, ContinuousLinearMap.comp_id]

/-- Idempotence `P₁(t) ∘ P₁(t) = P₁(t)`. -/
theorem HasHalfLineTrichotomyWith.idem₁ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) : (P₁ t).comp (P₁ t) = P₁ t :=
  comp_idem_of_sum_ortho (h.sum_proj ht) (h.ortho₁₂ ht) (h.ortho₁₃ ht)

/-- Idempotence `P₂(t) ∘ P₂(t) = P₂(t)`. -/
theorem HasHalfLineTrichotomyWith.idem₂ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) : (P₂ t).comp (P₂ t) = P₂ t :=
  comp_idem_of_sum_ortho (by rw [← h.sum_proj ht]; abel) (h.ortho₂₁ ht) (h.ortho₂₃ ht)

/-- Idempotence `P₃(t) ∘ P₃(t) = P₃(t)`. -/
theorem HasHalfLineTrichotomyWith.idem₃ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) : (P₃ t).comp (P₃ t) = P₃ t :=
  comp_idem_of_sum_ortho (by rw [← h.sum_proj ht]; abel) (h.ortho₃₁ ht) (h.ortho₃₂ ht)

lemma HasHalfLineTrichotomyWith.P₁_apply_P₁ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) (x : X) : P₁ t (P₁ t x) = P₁ t x := DFunLike.congr_fun (h.idem₁ ht) x
lemma HasHalfLineTrichotomyWith.P₂_apply_P₂ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) (x : X) : P₂ t (P₂ t x) = P₂ t x := DFunLike.congr_fun (h.idem₂ ht) x
lemma HasHalfLineTrichotomyWith.P₃_apply_P₃ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) (x : X) : P₃ t (P₃ t x) = P₃ t x := DFunLike.congr_fun (h.idem₃ ht) x
lemma HasHalfLineTrichotomyWith.P₁_apply_P₂ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) (x : X) : P₁ t (P₂ t x) = 0 := DFunLike.congr_fun (h.ortho₁₂ ht) x
lemma HasHalfLineTrichotomyWith.P₁_apply_P₃ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) (x : X) : P₁ t (P₃ t x) = 0 := DFunLike.congr_fun (h.ortho₁₃ ht) x
lemma HasHalfLineTrichotomyWith.P₂_apply_P₁ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) (x : X) : P₂ t (P₁ t x) = 0 := DFunLike.congr_fun (h.ortho₂₁ ht) x
lemma HasHalfLineTrichotomyWith.P₂_apply_P₃ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) (x : X) : P₂ t (P₃ t x) = 0 := DFunLike.congr_fun (h.ortho₂₃ ht) x
lemma HasHalfLineTrichotomyWith.P₃_apply_P₁ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) (x : X) : P₃ t (P₁ t x) = 0 := DFunLike.congr_fun (h.ortho₃₁ ht) x
lemma HasHalfLineTrichotomyWith.P₃_apply_P₂ (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) (x : X) : P₃ t (P₂ t x) = 0 := DFunLike.congr_fun (h.ortho₃₂ ht) x

/-- Complement relation `P₁(t) + P₂(t) = Id - P₃(t)` for `t ≥ 0`. -/
lemma HasHalfLineTrichotomyWith.P₁_add_P₂_eq_id_sub_P₃
    (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) {t : ℝ} (ht : 0 ≤ t) :
    P₁ t + P₂ t = ContinuousLinearMap.id ℝ X - P₃ t := eq_sub_of_add_eq (h.sum_proj ht)

/-- Complement relation `P₃(t) = Id - P₁(t) - P₂(t)` for `t ≥ 0`. -/
lemma HasHalfLineTrichotomyWith.P₃_eq_id_sub_P₁_sub_P₂
    (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) {t : ℝ} (ht : 0 ≤ t) :
    P₃ t = ContinuousLinearMap.id ℝ X - P₁ t - P₂ t := by rw [← h.sum_proj ht]; abel

/-- Operator norm bound `‖P₁ t‖ ≤ D * ν(t)^d` for `t ≥ 0`. -/
theorem HasHalfLineTrichotomyWith.opNorm_P₁_le
    (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    (hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X) {t : ℝ} (ht : 0 ≤ t) :
    ‖P₁ t‖ ≤ D * ν t ^ d := by
  have hb := h.bound₁ ht ht le_rfl
  rwa [hdiag t ht, ContinuousLinearMap.id_comp, div_self (hμ.ne_zero ht),
    Real.one_rpow, mul_one] at hb

/-- Operator norm bound `‖P₂ t‖ ≤ D * ν(t)^d` for `t ≥ 0`. -/
theorem HasHalfLineTrichotomyWith.opNorm_P₂_le
    (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    (hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X) {t : ℝ} (ht : 0 ≤ t) :
    ‖P₂ t‖ ≤ D * ν t ^ d := by
  have hb := h.bound₂ ht ht le_rfl
  rwa [hdiag t ht, ContinuousLinearMap.id_comp, div_self (hμ.ne_zero ht),
    Real.one_rpow, mul_one] at hb

/-- Operator norm bound `‖P₃ t‖ ≤ 2 * D * ν(t)^d + 1` for `t ≥ 0`. -/
theorem HasHalfLineTrichotomyWith.opNorm_P₃_le
    (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    (hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X) {t : ℝ} (ht : 0 ≤ t) :
    ‖P₃ t‖ ≤ 2 * D * ν t ^ d + 1 := by
  rw [h.P₃_eq_id_sub_P₁_sub_P₂ ht]
  calc ‖ContinuousLinearMap.id ℝ X - P₁ t - P₂ t‖
      ≤ ‖ContinuousLinearMap.id ℝ X - P₁ t‖ + ‖P₂ t‖ := norm_sub_le _ _
    _ ≤ (‖ContinuousLinearMap.id ℝ X‖ + ‖P₁ t‖) + ‖P₂ t‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ (1 + D * ν t ^ d) + D * ν t ^ d := by
          gcongr
          · exact ContinuousLinearMap.norm_id_le
          · exact h.opNorm_P₁_le hμ hdiag ht
          · exact h.opNorm_P₂_le hμ hdiag ht
    _ = 2 * D * ν t ^ d + 1 := by ring

/-- Central projection operator norm bound `‖P₃ t‖ ≤ (2 * D + 1) * ν(t)^d`
(`main.tex`, line 412). -/
theorem HasHalfLineTrichotomyWith.opNorm_P₃_le_mul
    (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    (hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X) {t : ℝ} (ht : 0 ≤ t) :
    ‖P₃ t‖ ≤ (2 * D + 1) * ν t ^ d :=
  (h.opNorm_P₃_le hμ hdiag ht).trans (by have := h.one_le_nu_rpow ht; linarith)

/-- Pointwise central projection norm bound `‖P₃ t x‖ ≤ (2 * D + 1) * ν(t)^d * ‖x‖`. -/
theorem HasHalfLineTrichotomyWith.norm_P₃_apply_le
    (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    (hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖P₃ t x‖ ≤ (2 * D + 1) * ν t ^ d * ‖x‖ :=
  (ContinuousLinearMap.le_opNorm (P₃ t) x).trans
    (mul_le_mul_of_nonneg_right (h.opNorm_P₃_le_mul hμ hdiag ht) (norm_nonneg x))

private lemma trichotomy_weight_transfer {D w a b : ℝ} (C : ℝ) (hD : 0 ≤ D) (hw : 0 ≤ w)
    (hb : 0 ≤ b) (hba : a ≤ C * b) : D * w * a ≤ max 1 (D * C) * w * b := by
  calc D * w * a ≤ D * w * (C * b) := by gcongr
    _ = (D * C) * w * b := by ring
    _ ≤ max 1 (D * C) * w * b := by gcongr; exact le_max_right 1 (D * C)

/-- Bridge lemma: when `P₃ = 0` on `[0, ∞)` and `ν(s)^d ≤ C * μ(s)^ε`, a half-line trichotomy
for `T` induces `Dynamics.HasContMuDichotomyOnWith (Ici 0) T P₁ μ lam ε (max 1 (D * C))`. -/
theorem HasHalfLineTrichotomyWith.hasContMuDichotomyOnWith [CompleteSpace X]
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsHalfLineMuRate μ) (hP₃ : ∀ t ≥ 0, P₃ t = 0)
    {ε C : ℝ} (hε : 0 ≤ ε) (hν : ∀ s ≥ 0, ν s ^ d ≤ C * μ s ^ ε) :
    Dynamics.HasContMuDichotomyOnWith (Ici 0) T P₁ μ lam ε (max 1 (D * C)) := by
  rw [Dynamics.hasContMuDichotomyOnWith_iff]
  have hidem : ∀ t ∈ Ici (0 : ℝ), IsIdempotentElem (P₁ t) := fun t ht ↦ by
    rw [IsIdempotentElem, ContinuousLinearMap.mul_def]; exact h.idem₁ ht
  have hker : ∀ t ∈ Ici (0 : ℝ), ∀ s ∈ Ici (0 : ℝ), s ≤ t →
      Dynamics.RestrictsToKerEquiv (T t s) (P₁ s) (P₁ t) := fun t ht s hs _ ↦ by
    rw [Dynamics.restrictsToKerEquiv_iff]
    let mkMap : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → 0 ≤ t₂ →
        LinearMap.ker (P₁ t₁ : X →ₗ[ℝ] X) →L[ℝ] LinearMap.ker (P₁ t₂ : X →ₗ[ℝ] X) :=
      fun t₁ t₂ ht₁ ht₂ ↦
        ((T t₂ t₁).comp (LinearMap.ker (P₁ t₁ : X →ₗ[ℝ] X)).subtypeL).codRestrict
          (LinearMap.ker (P₁ t₂ : X →ₗ[ℝ] X)) fun v ↦ by
            change P₁ t₂ (T t₂ t₁ v.1) = 0
            have h1 := DFunLike.congr_fun (h.comm₁ ht₂ ht₁) v.1
            simp only [ContinuousLinearMap.comp_apply] at h1
            have hv : P₁ t₁ v.1 = 0 := v.2
            rw [← h1, hv, map_zero]
    refine ⟨ContinuousLinearEquiv.equivOfInverse (mkMap s t hs ht) (mkMap t s ht hs)
      (fun v ↦ Subtype.ext (hT.comp_symm_apply hA hs ht v.1))
      (fun w ↦ Subtype.ext (hT.comp_symm_apply hA ht hs w.1)), fun _ ↦ rfl⟩
  have hfwd : ∀ t ∈ Ici (0 : ℝ), ∀ s ∈ Ici (0 : ℝ), s ≤ t →
      ‖(T t s).comp (P₁ s)‖ ≤ max 1 (D * C) * (μ t / μ s) ^ (-lam) * μ s ^ ε :=
    fun t ht s hs hst ↦ (h.bound₁ ht hs hst).trans (trichotomy_weight_transfer C h.D_pos.le
      (Real.rpow_nonneg (div_nonneg (hμ.pos ht).le (hμ.pos hs).le) _)
      (Real.rpow_nonneg (hμ.pos hs).le _) (hν s hs))
  have hbwd : ∀ t ∈ Ici (0 : ℝ), ∀ s ∈ Ici (0 : ℝ), t ≤ s →
      ‖(Dynamics.contEvolBack T P₁ t s).comp (ContinuousLinearMap.id ℝ X - P₁ s)‖ ≤
        max 1 (D * C) * (μ s / μ t) ^ (-lam) * μ s ^ ε := fun t ht s hs hts ↦ by
    have hback : (Dynamics.contEvolBack T P₁ t s).comp (ContinuousLinearMap.id ℝ X - P₁ s) =
        (T t s).comp (P₂ s) := by
      ext x
      have hP₂ : P₂ s = ContinuousLinearMap.id ℝ X - P₁ s := by
        have hsum := h.sum_proj hs
        rw [hP₃ s hs, add_zero] at hsum; exact eq_sub_of_add_eq' hsum
      have hmem : T t s (P₂ s x) ∈ LinearMap.ker (P₁ t : X →ₗ[ℝ] X) := by
        change P₁ t (T t s (P₂ s x)) = 0
        have h1 := DFunLike.congr_fun (h.comm₁ ht hs) (P₂ s x)
        simp only [ContinuousLinearMap.comp_apply] at h1
        rw [← h1, h.P₁_apply_P₂ hs x, map_zero]
      have heq := Dynamics.eq_contEvolBack_of_mem_ker (hidem s hs) (hker s hs t ht hts) hmem
        (by rw [hT.comp_symm_apply hA hs ht, hP₂])
      simpa only [ContinuousLinearMap.comp_apply] using
        (DFunLike.congr_fun (Dynamics.contEvolBack_comp_id_sub_proj T P₁ t s) x).trans heq.symm
    rw [hback]
    exact (h.bound₂ ht hs hts).trans (trichotomy_weight_transfer C h.D_pos.le
      (Real.rpow_nonneg (div_nonneg (hμ.pos hs).le (hμ.pos ht).le) _)
      (Real.rpow_nonneg (hμ.pos hs).le _) (hν s hs))
  exact ⟨h.lam_pos, hε, le_max_left 1 (D * C), hidem,
    fun t ht s hs _ ↦ h.comm₁ ht hs, hker, hfwd, hbwd⟩

/-- Specialization of `HasHalfLineTrichotomyWith.hasContMuDichotomyOnWith` when `ν = μ` and
`P₃ = 0`. -/
theorem HasHalfLineTrichotomyWith.hasContMuDichotomyOnWith_self [CompleteSpace X]
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ μ D lam d)
    (hμ : IsHalfLineMuRate μ) (hP₃ : ∀ t ≥ 0, P₃ t = 0) :
    Dynamics.HasContMuDichotomyOnWith (Ici 0) T P₁ μ lam d (max 1 D) := by
  simpa only [mul_one] using
    h.hasContMuDichotomyOnWith hA hT hμ hP₃ (C := 1) h.d_nonneg fun s _ ↦ (one_mul _).ge

/-- Specialization of `HasHalfLineTrichotomyWith.hasContMuDichotomyOnWith` in the uniform case
`d = 0` and `P₃ = 0`. -/
theorem HasHalfLineTrichotomyWith.hasContMuDichotomyOnWith_uniform [CompleteSpace X]
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (h : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam 0)
    (hμ : IsHalfLineMuRate μ) (hP₃ : ∀ t ≥ 0, P₃ t = 0) :
    Dynamics.HasContMuDichotomyOnWith (Ici 0) T P₁ μ lam 0 (max 1 D) := by
  simpa only [mul_one] using
    h.hasContMuDichotomyOnWith hA hT hμ hP₃ (C := 1) le_rfl fun s _ ↦ by
      simp only [Real.rpow_zero, mul_one, le_refl]

end TrichotomyAPI

end Trichotomy

/-! ### 4. Adapted Lyapunov norms and comparison lemma -/

section AdaptedNorm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Adapted Lyapunov norm `|x|_t` (`main.tex`, lines 275–290):
$$
  |x|_t := \sup_{s \ge t} |T(s, t) P^1(t) x| \left(\frac{\mu(s)}{\mu(t)}\right)^\lambda
    + \sup_{0 \le s \le t} |T(s, t) P^2(t) x| \left(\frac{\mu(t)}{\mu(s)}\right)^\lambda
    + \frac{\mu(t)}{\mu'(t)} |P^3(t) x|.
$$ -/
@[expose] noncomputable def adaptedTrichotomyNorm (T : ℝ → ℝ → X →L[ℝ] X)
    (P₁ P₂ P₃ : ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) (lam t : ℝ) (x : X) : ℝ :=
  sSup ((fun s : ℝ ↦ ‖T s t (P₁ t x)‖ * (μ s / μ t) ^ lam) '' Ici t) +
    sSup ((fun s : ℝ ↦ ‖T s t (P₂ t x)‖ * (μ t / μ s) ^ lam) '' Icc 0 t) +
    (μ t / derivWithin μ (Ici 0) t) * ‖P₃ t x‖

lemma adaptedTrichotomyNorm_def (T : ℝ → ℝ → X →L[ℝ] X) (P₁ P₂ P₃ : ℝ → X →L[ℝ] X)
    (μ : ℝ → ℝ) (lam t : ℝ) (x : X) :
    adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x =
      sSup ((fun s : ℝ ↦ ‖T s t (P₁ t x)‖ * (μ s / μ t) ^ lam) '' Ici t) +
        sSup ((fun s : ℝ ↦ ‖T s t (P₂ t x)‖ * (μ t / μ s) ^ lam) '' Icc 0 t) +
        (μ t / derivWithin μ (Ici 0) t) * ‖P₃ t x‖ := rfl

private lemma csSup_image_zero {S : Set ℝ} (hS : S.Nonempty) {f : ℝ → ℝ}
    (hf : ∀ s ∈ S, f s = 0) : sSup (f '' S) = 0 := by
  rw [show f '' S = {0} from Set.ext fun y ↦ ⟨by rintro ⟨s, hs, rfl⟩; exact hf s hs,
    by rintro rfl; obtain ⟨s, hs⟩ := hS; exact ⟨s, hs, hf s hs⟩⟩, csSup_singleton]

private lemma csSup_smul_eq (S : Set ℝ) (hS : S.Nonempty) {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ}
    (hf : BddAbove (f '' S)) (hg : BddAbove (g '' S)) (hfg : ∀ s ∈ S, g s = a * f s) :
    sSup (g '' S) = a * sSup (f '' S) := by
  refine le_antisymm (csSup_le (hS.image g) ?_) ((le_div_iff₀' ha).mp <| csSup_le (hS.image f) ?_)
  · rintro _ ⟨s, hs, rfl⟩; rw [hfg s hs]
    exact mul_le_mul_of_nonneg_left (le_csSup hf ⟨s, hs, rfl⟩) ha.le
  · rintro _ ⟨s, hs, rfl⟩; rw [le_div_iff₀' ha, ← hfg s hs]; exact le_csSup hg ⟨s, hs, rfl⟩

section NormProperties

variable {T : ℝ → ℝ → X →L[ℝ] X} {P₁ P₂ P₃ : ℝ → X →L[ℝ] X} {μ ν : ℝ → ℝ} {D lam d : ℝ}

private lemma term_le_of_bound {D lam : ℝ} {L : X →L[ℝ] X} {r M : ℝ} (hr : 0 < r)
    (hb : ‖L‖ ≤ D * r ^ (-lam) * M) (x : X) :
    ‖L x‖ * r ^ lam ≤ D * M * ‖x‖ := by
  have h1 : ‖L x‖ ≤ D * r ^ (-lam) * M * ‖x‖ :=
    (ContinuousLinearMap.le_opNorm L x).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg x))
  calc ‖L x‖ * r ^ lam
      ≤ (D * r ^ (-lam) * M * ‖x‖) * r ^ lam :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr.le _)
    _ = D * (r ^ (-lam) * r ^ lam) * M * ‖x‖ := by ring
    _ = D * M * ‖x‖ := by rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]

private lemma bddAbove_fwd_term (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsHalfLineMuRate μ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    BddAbove ((fun s : ℝ ↦ ‖T s t (P₁ t x)‖ * (μ s / μ t) ^ lam) '' Ici t) :=
  ⟨D * ν t ^ d * ‖x‖, by
    rintro _ ⟨s, hs, rfl⟩
    exact term_le_of_bound (div_pos (hμ.pos (ht.trans hs)) (hμ.pos ht))
      (htrich.bound₁ (ht.trans hs) ht hs) x⟩

private lemma bddAbove_bwd_term (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsHalfLineMuRate μ) (t : ℝ) (x : X) :
    BddAbove ((fun s : ℝ ↦ ‖T s t (P₂ t x)‖ * (μ t / μ s) ^ lam) '' Icc 0 t) :=
  ⟨D * ν t ^ d * ‖x‖, by
    rintro _ ⟨s, hs, rfl⟩
    exact term_le_of_bound (div_pos (hμ.pos (hs.1.trans hs.2)) (hμ.pos hs.1))
      (htrich.bound₂ hs.1 (hs.1.trans hs.2) hs.2) x⟩

private lemma fwd_sSup_nonneg (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsHalfLineMuRate μ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    0 ≤ sSup ((fun s : ℝ ↦ ‖T s t (P₁ t x)‖ * (μ s / μ t) ^ lam) '' Ici t) :=
  (mul_nonneg (norm_nonneg (T t t (P₁ t x)))
    (Real.rpow_nonneg (div_nonneg (hμ.pos ht).le (hμ.pos ht).le) lam)).trans
    (le_csSup (bddAbove_fwd_term htrich hμ ht x) ⟨t, le_rfl, rfl⟩)

private lemma bwd_sSup_nonneg (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsHalfLineMuRate μ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    0 ≤ sSup ((fun s : ℝ ↦ ‖T s t (P₂ t x)‖ * (μ t / μ s) ^ lam) '' Icc 0 t) := by
  have hle : ‖T t t (P₂ t x)‖ * (μ t / μ t) ^ lam ≤
      sSup ((fun s : ℝ ↦ ‖T s t (P₂ t x)‖ * (μ t / μ s) ^ lam) '' Icc 0 t) :=
    le_csSup (bddAbove_bwd_term htrich hμ t x) ⟨t, ⟨ht, le_rfl⟩, rfl⟩
  exact (mul_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (div_nonneg (hμ.pos ht).le (hμ.pos ht).le) lam)).trans hle

private lemma ctr_term_nonneg (hμ : IsHalfLineMuRate μ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    0 ≤ (μ t / derivWithin μ (Ici 0) t) * ‖P₃ t x‖ :=
  mul_nonneg (div_nonneg (hμ.pos ht).le (hμ.derivWithin_nonneg t)) (norm_nonneg _)

@[simp]
lemma adaptedTrichotomyNorm_zero (T : ℝ → ℝ → X →L[ℝ] X) (P₁ P₂ P₃ : ℝ → X →L[ℝ] X)
    (μ : ℝ → ℝ) (lam t : ℝ) : adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t 0 = 0 := by
  have h1 := csSup_image_zero (S := Ici t) ⟨t, le_rfl⟩
    (f := fun s : ℝ ↦ ‖T s t (P₁ t 0)‖ * (μ s / μ t) ^ lam) fun _ _ ↦ by simp
  have h2 : sSup ((fun s : ℝ ↦ ‖T s t (P₂ t 0)‖ * (μ t / μ s) ^ lam) '' Icc 0 t) = 0 := by
    by_cases ht : 0 ≤ t
    · exact csSup_image_zero (S := Icc 0 t) ⟨t, ⟨ht, le_rfl⟩⟩ fun _ _ ↦ by simp
    · rw [Icc_eq_empty_of_lt (not_le.mp ht), image_empty, Real.sSup_empty]
  rw [adaptedTrichotomyNorm_def, h1, h2]; simp

/-- Nonnegativity of `adaptedTrichotomyNorm` for `t ≥ 0`. -/
lemma adaptedTrichotomyNorm_nonneg (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsHalfLineMuRate μ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    0 ≤ adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x := by
  rw [adaptedTrichotomyNorm_def]
  exact add_nonneg (add_nonneg (fwd_sSup_nonneg htrich hμ ht x) (bwd_sSup_nonneg htrich hμ ht x))
    (ctr_term_nonneg hμ ht x)

/-- Triangle inequality for `adaptedTrichotomyNorm` at `t ≥ 0`. -/
theorem adaptedTrichotomyNorm_add_le (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsHalfLineMuRate μ) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (x + y) ≤
      adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x +
        adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t y := by
  have hsub : ∀ (S : Set ℝ), S.Nonempty → ∀ (L : ℝ → X →L[ℝ] X) (w : ℝ → ℝ),
      (∀ s ∈ S, 0 ≤ w s) → BddAbove ((fun s ↦ ‖L s x‖ * w s) '' S) →
      BddAbove ((fun s ↦ ‖L s y‖ * w s) '' S) →
      sSup ((fun s ↦ ‖L s (x + y)‖ * w s) '' S) ≤
        sSup ((fun s ↦ ‖L s x‖ * w s) '' S) + sSup ((fun s ↦ ‖L s y‖ * w s) '' S) :=
    fun S hS L w hw hbx hby ↦ csSup_le (hS.image _) <| by
      rintro _ ⟨s, hs, rfl⟩; dsimp only; rw [map_add]
      exact ((mul_le_mul_of_nonneg_right (norm_add_le _ _) (hw s hs)).trans_eq
        (add_mul _ _ _)).trans (add_le_add (le_csSup hbx ⟨s, hs, rfl⟩) (le_csSup hby ⟨s, hs, rfl⟩))
  rw [adaptedTrichotomyNorm_def, adaptedTrichotomyNorm_def, adaptedTrichotomyNorm_def]
  have h1 := hsub (Ici t) ⟨t, le_rfl⟩ (fun s ↦ (T s t).comp (P₁ t)) (fun s ↦ (μ s / μ t) ^ lam)
    (fun s hs ↦ Real.rpow_nonneg (div_nonneg (hμ.pos (ht.trans hs)).le (hμ.pos ht).le) _)
    (bddAbove_fwd_term htrich hμ ht x) (bddAbove_fwd_term htrich hμ ht y)
  have h2 := hsub (Icc 0 t) ⟨t, ⟨ht, le_rfl⟩⟩ (fun s ↦ (T s t).comp (P₂ t))
    (fun s ↦ (μ t / μ s) ^ lam)
    (fun s hs ↦ Real.rpow_nonneg (div_nonneg (hμ.pos ht).le (hμ.pos hs.1).le) _)
    (bddAbove_bwd_term htrich hμ t x) (bddAbove_bwd_term htrich hμ t y)
  have h3 : (μ t / derivWithin μ (Ici 0) t) * ‖P₃ t (x + y)‖ ≤
      (μ t / derivWithin μ (Ici 0) t) * ‖P₃ t x‖ +
        (μ t / derivWithin μ (Ici 0) t) * ‖P₃ t y‖ := by
    rw [map_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _)
      (div_nonneg (hμ.pos ht).le (hμ.derivWithin_nonneg t))
  simp only [ContinuousLinearMap.comp_apply] at h1 h2; linarith

/-- Positive homogeneity of `adaptedTrichotomyNorm` at `t ≥ 0`. -/
theorem adaptedTrichotomyNorm_smul (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsHalfLineMuRate μ) {t : ℝ} (ht : 0 ≤ t) (a : ℝ) (x : X) :
    adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (a • x) =
      |a| * adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x := by
  by_cases ha : a = 0
  · simp [ha]
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    rw [adaptedTrichotomyNorm_def, adaptedTrichotomyNorm_def, mul_add, mul_add]
    congr 1
    · congr 1
      · exact csSup_smul_eq (Ici t) ⟨t, le_rfl⟩ ha_pos (bddAbove_fwd_term htrich hμ ht x)
          (bddAbove_fwd_term htrich hμ ht (a • x)) fun s _ ↦ by
            rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs]; ring
      · exact csSup_smul_eq (Icc 0 t) ⟨t, ⟨ht, le_rfl⟩⟩ ha_pos
          (bddAbove_bwd_term htrich hμ t x) (bddAbove_bwd_term htrich hμ t (a • x)) fun s _ ↦ by
            rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs]; ring
    · rw [map_smul, norm_smul, Real.norm_eq_abs]; ring

lemma adaptedTrichotomyNorm_neg (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsHalfLineMuRate μ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (-x) = adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x := by
  simpa using adaptedTrichotomyNorm_smul htrich hμ ht (-1) x

lemma abs_adaptedTrichotomyNorm_sub_le (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsHalfLineMuRate μ) {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    |adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x -
        adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t y| ≤
      adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (x - y) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := adaptedTrichotomyNorm_add_le htrich hμ ht (x - y) y
    rw [sub_add_cancel] at h; linarith
  · have h := adaptedTrichotomyNorm_add_le htrich hμ ht (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, adaptedTrichotomyNorm_neg htrich hμ ht] at h; linarith

/-- Evaluation of `adaptedTrichotomyNorm` on `P₁(t) x`. -/
theorem adaptedTrichotomyNorm_P₁ (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₁ t x) =
      sSup ((fun s : ℝ ↦ ‖T s t (P₁ t x)‖ * (μ s / μ t) ^ lam) '' Ici t) := by
  have h2 := csSup_image_zero (S := Icc 0 t) ⟨t, ⟨ht, le_rfl⟩⟩
    (f := fun s : ℝ ↦ ‖T s t (P₂ t (P₁ t x))‖ * (μ t / μ s) ^ lam)
    fun _ _ ↦ by simp [htrich.P₂_apply_P₁ ht x]
  rw [adaptedTrichotomyNorm_def, htrich.P₁_apply_P₁ ht x, h2, htrich.P₃_apply_P₁ ht x]; simp

/-- Evaluation of `adaptedTrichotomyNorm` on `P₂(t) x`. -/
theorem adaptedTrichotomyNorm_P₂ (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₂ t x) =
      sSup ((fun s : ℝ ↦ ‖T s t (P₂ t x)‖ * (μ t / μ s) ^ lam) '' Icc 0 t) := by
  have h1 := csSup_image_zero (S := Ici t) ⟨t, le_rfl⟩
    (f := fun s : ℝ ↦ ‖T s t (P₁ t (P₂ t x))‖ * (μ s / μ t) ^ lam)
    fun _ _ ↦ by simp [htrich.P₁_apply_P₂ ht x]
  rw [adaptedTrichotomyNorm_def, h1, htrich.P₂_apply_P₂ ht x, htrich.P₃_apply_P₂ ht x]; simp

/-- Evaluation of `adaptedTrichotomyNorm` on `P₃(t) x`. -/
theorem adaptedTrichotomyNorm_P₃ (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₃ t x) =
      (μ t / derivWithin μ (Ici 0) t) * ‖P₃ t x‖ := by
  have h1 := csSup_image_zero (S := Ici t) ⟨t, le_rfl⟩
    (f := fun s : ℝ ↦ ‖T s t (P₁ t (P₃ t x))‖ * (μ s / μ t) ^ lam)
    fun _ _ ↦ by simp [htrich.P₁_apply_P₃ ht x]
  have h2 := csSup_image_zero (S := Icc 0 t) ⟨t, ⟨ht, le_rfl⟩⟩
    (f := fun s : ℝ ↦ ‖T s t (P₂ t (P₃ t x))‖ * (μ t / μ s) ^ lam)
    fun _ _ ↦ by simp [htrich.P₂_apply_P₃ ht x]
  rw [adaptedTrichotomyNorm_def, h1, h2, htrich.P₃_apply_P₃ ht x, add_zero, zero_add]

/-- Exact projection decomposition `|x|_t = |P₁(t) x|_t + |P₂(t) x|_t + |P₃(t) x|_t`. -/
theorem adaptedTrichotomyNorm_eq_add_proj
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x =
      adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₁ t x) +
        adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₂ t x) +
        adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₃ t x) := by
  rw [adaptedTrichotomyNorm_def, adaptedTrichotomyNorm_P₁ htrich ht,
    adaptedTrichotomyNorm_P₂ htrich ht, adaptedTrichotomyNorm_P₃ htrich ht]

/-- Upper norm bound for `adaptedTrichotomyNorm` in terms of `‖x‖` at `t ≥ 0`. -/
theorem adaptedTrichotomyNorm_le (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hμ : IsHalfLineMuRate μ) (hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X)
    {t : ℝ} (ht : 0 ≤ t) (x : X) :
    adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x ≤
      (2 * D * ν t ^ d + (μ t / derivWithin μ (Ici 0) t) * (2 * D + 1) * ν t ^ d) * ‖x‖ := by
  rw [adaptedTrichotomyNorm_def]
  have h1 : sSup ((fun s : ℝ ↦ ‖T s t (P₁ t x)‖ * (μ s / μ t) ^ lam) '' Ici t) ≤
      D * ν t ^ d * ‖x‖ :=
    csSup_le ⟨_, ⟨t, le_rfl, rfl⟩⟩ fun _ ⟨s, hs, hEq⟩ ↦
      hEq ▸ term_le_of_bound (div_pos (hμ.pos (ht.trans hs)) (hμ.pos ht))
        (htrich.bound₁ (ht.trans hs) ht hs) x
  have h2 : sSup ((fun s : ℝ ↦ ‖T s t (P₂ t x)‖ * (μ t / μ s) ^ lam) '' Icc 0 t) ≤
      D * ν t ^ d * ‖x‖ :=
    csSup_le ⟨_, ⟨t, ⟨ht, le_rfl⟩, rfl⟩⟩ fun _ ⟨s, hs, hEq⟩ ↦
      hEq ▸ term_le_of_bound (div_pos (hμ.pos ht) (hμ.pos hs.1))
        (htrich.bound₂ hs.1 ht hs.2) x
  have h3 : (μ t / derivWithin μ (Ici 0) t) * ‖P₃ t x‖ ≤
      (μ t / derivWithin μ (Ici 0) t) * ((2 * D + 1) * ν t ^ d * ‖x‖) :=
    mul_le_mul_of_nonneg_left (htrich.norm_P₃_apply_le hμ hdiag ht x)
      (div_nonneg (hμ.pos ht).le (hμ.derivWithin_nonneg t))
  linarith

/-- Norm comparison lemma (Lemma 2.1), part 1 (`main.tex`, equation (2.6)): for `t ≥ 0` and
`x ∈ Im P₁(t) ∪ Im P₂(t)`, `‖x‖ ≤ |x|_t` (without assuming `0 < μ'(t)`). -/
theorem norm_le_adaptedTrichotomyNorm_of_mem_range
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    (hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X) {t : ℝ} (ht : 0 ≤ t) {x : X}
    (hx : x ∈ LinearMap.range (P₁ t : X →ₗ[ℝ] X) ∨ x ∈ LinearMap.range (P₂ t : X →ₗ[ℝ] X)) :
    ‖x‖ ≤ adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x := by
  rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
  · have hP₁ : P₁ t x = x := by
      have : (P₁ t : X →ₗ[ℝ] X) y = x := hy
      rw [← this]; exact htrich.P₁_apply_P₁ ht y
    calc ‖x‖ = ‖T t t (P₁ t x)‖ * (μ t / μ t) ^ lam := by
          rw [hP₁, hdiag t ht, ContinuousLinearMap.id_apply, div_self (hμ.ne_zero ht),
            Real.one_rpow, mul_one]
      _ ≤ sSup ((fun s : ℝ ↦ ‖T s t (P₁ t x)‖ * (μ s / μ t) ^ lam) '' Ici t) :=
          le_csSup (bddAbove_fwd_term htrich hμ ht x) ⟨t, le_rfl, rfl⟩
      _ = adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₁ t x) :=
          (adaptedTrichotomyNorm_P₁ htrich ht x).symm
      _ = adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x := by rw [hP₁]
  · have hP₂ : P₂ t x = x := by
      have : (P₂ t : X →ₗ[ℝ] X) y = x := hy
      rw [← this]; exact htrich.P₂_apply_P₂ ht y
    calc ‖x‖ = ‖T t t (P₂ t x)‖ * (μ t / μ t) ^ lam := by
          rw [hP₂, hdiag t ht, ContinuousLinearMap.id_apply, div_self (hμ.ne_zero ht),
            Real.one_rpow, mul_one]
      _ ≤ sSup ((fun s : ℝ ↦ ‖T s t (P₂ t x)‖ * (μ t / μ s) ^ lam) '' Icc 0 t) :=
          le_csSup (bddAbove_bwd_term htrich hμ t x) ⟨t, ⟨ht, le_rfl⟩, rfl⟩
      _ = adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₂ t x) :=
          (adaptedTrichotomyNorm_P₂ htrich ht x).symm
      _ = adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x := by rw [hP₂]

/-- Unconditional hyperbolic-part bound `‖(Id - P₃ t) x‖ ≤ |x|_t` for `t ≥ 0`. -/
theorem norm_id_sub_P₃_le_adaptedTrichotomyNorm
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    (hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    ‖(ContinuousLinearMap.id ℝ X - P₃ t) x‖ ≤ adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x := by
  have h1 : ‖P₁ t x‖ ≤ adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₁ t x) :=
    norm_le_adaptedTrichotomyNorm_of_mem_range htrich hμ hdiag ht (Or.inl ⟨x, rfl⟩)
  have h2 : ‖P₂ t x‖ ≤ adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₂ t x) :=
    norm_le_adaptedTrichotomyNorm_of_mem_range htrich hμ hdiag ht (Or.inr ⟨x, rfl⟩)
  have h3 := adaptedTrichotomyNorm_nonneg htrich hμ ht (P₃ t x)
  rw [← htrich.P₁_add_P₂_eq_id_sub_P₃ ht, add_apply, adaptedTrichotomyNorm_eq_add_proj htrich ht x]
  exact (norm_add_le _ _).trans (by linarith)

/-- General lower norm bound (`main.tex`, line 578): when `0 < derivWithin μ (Ici 0) t`,
`‖x‖ ≤ max 1 (derivWithin μ (Ici 0) t / μ t) * |x|_t`. -/
theorem norm_le_max_adaptedTrichotomyNorm
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    (hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X)
    {t : ℝ} (ht : 0 ≤ t) (hμ' : 0 < derivWithin μ (Ici 0) t) (x : X) :
    ‖x‖ ≤ max 1 (derivWithin μ (Ici 0) t / μ t) *
      adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x := by
  set M := max 1 (derivWithin μ (Ici 0) t / μ t)
  have h1 : ‖P₁ t x‖ ≤ M * adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₁ t x) :=
    (norm_le_adaptedTrichotomyNorm_of_mem_range htrich hμ hdiag ht (Or.inl ⟨x, rfl⟩)).trans
      (le_mul_of_one_le_left (adaptedTrichotomyNorm_nonneg htrich hμ ht _) (le_max_left _ _))
  have h2 : ‖P₂ t x‖ ≤ M * adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₂ t x) :=
    (norm_le_adaptedTrichotomyNorm_of_mem_range htrich hμ hdiag ht (Or.inr ⟨x, rfl⟩)).trans
      (le_mul_of_one_le_left (adaptedTrichotomyNorm_nonneg htrich hμ ht _) (le_max_left _ _))
  have h3 : ‖P₃ t x‖ ≤ M * adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₃ t x) := by
    rw [adaptedTrichotomyNorm_P₃ htrich ht]
    calc ‖P₃ t x‖ = (derivWithin μ (Ici 0) t / μ t) *
          ((μ t / derivWithin μ (Ici 0) t) * ‖P₃ t x‖) := by
          field_simp [(hμ.pos ht).ne', hμ'.ne']
      _ ≤ M * ((μ t / derivWithin μ (Ici 0) t) * ‖P₃ t x‖) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (ctr_term_nonneg hμ ht x)
  have hxsum : x = P₁ t x + P₂ t x + P₃ t x := by
    simpa only [add_apply, ContinuousLinearMap.id_apply] using
      (DFunLike.congr_fun (htrich.sum_proj ht) x).symm
  calc ‖x‖ = ‖P₁ t x + P₂ t x + P₃ t x‖ := by conv_lhs => rw [hxsum]
    _ ≤ ‖P₁ t x‖ + ‖P₂ t x‖ + ‖P₃ t x‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ M * (adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₁ t x) +
          adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₂ t x) +
          adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₃ t x)) := by linarith
    _ = M * adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x := by
          rw [← adaptedTrichotomyNorm_eq_add_proj htrich ht x]

/-- When `P₃ t = 0`, `‖x‖ ≤ |x|_t` holds unconditionally without `0 < μ'(t)`. -/
theorem norm_le_adaptedTrichotomyNorm_of_P₃_eq_zero
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    (hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X)
    {t : ℝ} (ht : 0 ≤ t) (hP₃ : P₃ t = 0) (x : X) :
    ‖x‖ ≤ adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x := by
  simpa [hP₃] using norm_id_sub_P₃_le_adaptedTrichotomyNorm htrich hμ hdiag ht x

/-- Positive definiteness of `adaptedTrichotomyNorm` at `t ≥ 0` when `0 < μ'(t)`. -/
theorem adaptedTrichotomyNorm_eq_zero_iff
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    (hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X)
    {t : ℝ} (ht : 0 ≤ t) (hμ' : 0 < derivWithin μ (Ici 0) t) {x : X} :
    adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, adaptedTrichotomyNorm_zero]⟩
  have hle := norm_le_max_adaptedTrichotomyNorm htrich hμ hdiag ht hμ' x
  rw [hx, mul_zero] at hle; exact norm_le_zero_iff.mp hle

/-- Positive definiteness of `adaptedTrichotomyNorm` at `t ≥ 0` when `P₃ t = 0`. -/
theorem adaptedTrichotomyNorm_eq_zero_iff_of_P₃_eq_zero
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    (hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X)
    {t : ℝ} (ht : 0 ≤ t) (hP₃ : P₃ t = 0) {x : X} :
    adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, adaptedTrichotomyNorm_zero]⟩
  have hle := norm_le_adaptedTrichotomyNorm_of_P₃_eq_zero htrich hμ hdiag ht hP₃ x
  rw [hx] at hle; exact norm_le_zero_iff.mp hle

/-- Norm comparison lemma (Lemma 2.1), part 2 (`main.tex`, equation (2.7)): for `0 ≤ s ≤ t` and
`x : X`, `|T(t, s) P₁(s) x|_t ≤ D (μ(t) / μ(s))^{-lam} ν(s)^d ‖x‖`. -/
theorem adaptedTrichotomyNorm_fwd_proj_le [CompleteSpace X]
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : X) :
    adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (T t s (P₁ s x)) ≤
      D * (μ t / μ s) ^ (-lam) * ν s ^ d * ‖x‖ := by
  have ht : 0 ≤ t := hs.trans hst
  have hcomm : T t s (P₁ s x) = P₁ t (T t s x) := DFunLike.congr_fun (htrich.comm₁ ht hs) x
  rw [hcomm, adaptedTrichotomyNorm_P₁ htrich ht, ← hcomm]
  refine csSup_le ⟨_, ⟨t, le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨r, hr, rfl⟩; dsimp only
  have hr0 : 0 ≤ r := ht.trans hr
  rw [hT.comp_apply hA hr0 ht hs]
  have hμs := hμ.pos hs; have hμt := hμ.pos ht; have hμr := hμ.pos hr0
  have hratio : (μ r / μ t) ^ lam = (μ t / μ s) ^ (-lam) * (μ r / μ s) ^ lam := by
    rw [Real.rpow_neg (div_nonneg hμt.le hμs.le), Real.div_rpow hμr.le hμt.le,
      Real.div_rpow hμt.le hμs.le, Real.div_rpow hμr.le hμs.le]
    field_simp [(Real.rpow_pos_of_pos hμs _).ne', (Real.rpow_pos_of_pos hμt _).ne']
  rw [hratio, show ‖T r s (P₁ s x)‖ * ((μ t / μ s) ^ (-lam) * (μ r / μ s) ^ lam) =
      (μ t / μ s) ^ (-lam) * (‖T r s (P₁ s x)‖ * (μ r / μ s) ^ lam) by ring]
  have hb := term_le_of_bound (div_pos hμr hμs) (htrich.bound₁ hr0 hs (hst.trans hr)) x
  exact (mul_le_mul_of_nonneg_left hb
    (Real.rpow_nonneg (div_nonneg hμt.le hμs.le) _)).trans_eq (by ring)

/-- Norm comparison lemma (Lemma 2.1), part 3 (`main.tex`, equation (2.8)): for `0 ≤ t ≤ s` and
`x : X`, `|T(t, s) P₂(s) x|_t ≤ D (μ(s) / μ(t))^{-lam} ν(s)^d ‖x‖`. -/
theorem adaptedTrichotomyNorm_bwd_proj_le [CompleteSpace X]
    {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) (x : X) :
    adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (T t s (P₂ s x)) ≤
      D * (μ s / μ t) ^ (-lam) * ν s ^ d * ‖x‖ := by
  have hs : 0 ≤ s := ht.trans hts
  have hcomm : T t s (P₂ s x) = P₂ t (T t s x) := DFunLike.congr_fun (htrich.comm₂ ht hs) x
  rw [hcomm, adaptedTrichotomyNorm_P₂ htrich ht, ← hcomm]
  refine csSup_le ⟨_, ⟨t, ⟨ht, le_rfl⟩, rfl⟩⟩ ?_
  rintro _ ⟨r, hr, rfl⟩; dsimp only
  rw [hT.comp_apply hA hr.1 ht hs]
  have hμr := hμ.pos hr.1; have hμt := hμ.pos ht; have hμs := hμ.pos hs
  have hratio : (μ t / μ r) ^ lam = (μ s / μ t) ^ (-lam) * (μ s / μ r) ^ lam := by
    rw [Real.rpow_neg (div_nonneg hμs.le hμt.le), Real.div_rpow hμt.le hμr.le,
      Real.div_rpow hμs.le hμt.le, Real.div_rpow hμs.le hμr.le]
    field_simp [(Real.rpow_pos_of_pos hμs _).ne', (Real.rpow_pos_of_pos hμr _).ne']
  rw [hratio, show ‖T r s (P₂ s x)‖ * ((μ s / μ t) ^ (-lam) * (μ s / μ r) ^ lam) =
      (μ s / μ t) ^ (-lam) * (‖T r s (P₂ s x)‖ * (μ s / μ r) ^ lam) by ring]
  have hb := term_le_of_bound (div_pos hμs hμr) (htrich.bound₂ hr.1 hs (hr.2.trans hts)) x
  exact (mul_le_mul_of_nonneg_left hb
    (Real.rpow_nonneg (div_nonneg hμs.le hμt.le) _)).trans_eq (by ring)

/-- Continuity of `x ↦ adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x` for `t ≥ 0`. -/
theorem continuous_adaptedTrichotomyNorm
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    (hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t) := by
  set C := 2 * D * ν t ^ d + (μ t / derivWithin μ (Ici 0) t) * (2 * D + 1) * ν t ^ d
  have hD := htrich.D_pos.le
  have hnu := zero_le_one.trans (htrich.one_le_nu_rpow ht)
  have hμt := (hμ.pos ht).le
  have hμ' := hμ.derivWithin_nonneg t
  have hC : 0 ≤ C := by positivity
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun {y} hy ↦ ?_⟩
  rw [dist_eq_norm] at hy; rw [Real.dist_eq]
  calc |adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t y -
          adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t x|
      ≤ adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (y - x) :=
          abs_adaptedTrichotomyNorm_sub_le htrich hμ ht y x
    _ ≤ C * ‖y - x‖ := adaptedTrichotomyNorm_le htrich hμ hdiag ht (y - x)
    _ ≤ (C + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Integrability of `r ↦ |f r|_t` for a Bochner-integrable `f : ℝ → X` when `t ≥ 0`. -/
theorem integrable_adaptedTrichotomyNorm
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    (hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X) {t : ℝ} (ht : 0 ≤ t)
    {μm : Measure ℝ} {f : ℝ → X} (hf : Integrable f μm) :
    Integrable (fun r ↦ adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (f r)) μm := by
  set C := 2 * D * ν t ^ d + (μ t / derivWithin μ (Ici 0) t) * (2 * D + 1) * ν t ^ d
  refine (hf.norm.const_mul C).mono'
    ((continuous_adaptedTrichotomyNorm htrich hμ hdiag ht).comp_aestronglyMeasurable
      hf.aestronglyMeasurable) ?_
  filter_upwards with r
  rw [Real.norm_of_nonneg (adaptedTrichotomyNorm_nonneg htrich hμ ht (f r))]
  exact adaptedTrichotomyNorm_le htrich hμ hdiag ht (f r)

/-- Bochner integral inequality `|∫ r, f r ∂μm|_t ≤ ∫ r, |f r|_t ∂μm` for `t ≥ 0`. -/
theorem adaptedTrichotomyNorm_integral_le [CompleteSpace X]
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    (hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X) {t : ℝ} (ht : 0 ≤ t)
    {μm : Measure ℝ} {f : ℝ → X} (hf : Integrable f μm) :
    adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (∫ r, f r ∂μm) ≤
      ∫ r, adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (f r) ∂μm := by
  have h1_int := integrable_adaptedTrichotomyNorm htrich hμ hdiag ht ((P₁ t).integrable_comp hf)
  have h2_int := integrable_adaptedTrichotomyNorm htrich hμ hdiag ht ((P₂ t).integrable_comp hf)
  have h3_int := integrable_adaptedTrichotomyNorm htrich hμ hdiag ht ((P₃ t).integrable_comp hf)
  have h12_int : Integrable (fun r ↦
      adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₁ t (f r)) +
        adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₂ t (f r))) μm := h1_int.add h2_int
  have hsplit_fn : (fun r ↦ adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (f r)) =
      fun r ↦ adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₁ t (f r)) +
        adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₂ t (f r)) +
        adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₃ t (f r)) :=
    funext fun r ↦ adaptedTrichotomyNorm_eq_add_proj htrich ht (f r)
  have hsplit_int : ∫ r, adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (f r) ∂μm =
      (∫ r, adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₁ t (f r)) ∂μm) +
        (∫ r, adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₂ t (f r)) ∂μm) +
        (∫ r, adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₃ t (f r)) ∂μm) := by
    rw [hsplit_fn, integral_add h12_int h3_int, integral_add h1_int h2_int]
  have hstep : ∀ (L : X →L[ℝ] X) (w : ℝ), 0 ≤ w →
      w * ‖L (∫ r, f r ∂μm)‖ ≤ ∫ r, w * ‖L (f r)‖ ∂μm := fun L w hw ↦ by
    calc w * ‖L (∫ r, f r ∂μm)‖ = w * ‖∫ r, L (f r) ∂μm‖ := by rw [L.integral_comp_comm hf]
      _ ≤ w * ∫ r, ‖L (f r)‖ ∂μm := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hw
      _ = ∫ r, w * ‖L (f r)‖ ∂μm := (integral_const_mul w _).symm
  have hsSup : ∀ (S : Set ℝ) (hS : S.Nonempty) (L : ℝ → X →L[ℝ] X) (w : ℝ → ℝ)
      (g : ℝ → ℝ) (hg : Integrable g μm), (∀ s ∈ S, 0 ≤ w s) →
      (∀ s ∈ S, ∀ r, ‖L s (f r)‖ * w s ≤ g r) →
      sSup ((fun s ↦ ‖L s (∫ r, f r ∂μm)‖ * w s) '' S) ≤ ∫ r, g r ∂μm :=
    fun S hS L w g hg hw hle ↦ csSup_le (hS.image _) <| by
      rintro _ ⟨s, hs, rfl⟩; dsimp only; rw [mul_comm ‖L s _‖]
      refine (hstep (L s) (w s) (hw s hs)).trans
        (integral_mono (((L s).integrable_comp hf).norm.const_mul _) hg fun r ↦ ?_)
      rw [mul_comm]; exact hle s hs r
  have hfwd := hsSup (Ici t) ⟨t, le_rfl⟩ (fun s ↦ (T s t).comp (P₁ t)) (fun s ↦ (μ s / μ t) ^ lam)
    (fun r ↦ adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₁ t (f r))) h1_int
    (fun s hs ↦ Real.rpow_nonneg (div_nonneg (hμ.pos (ht.trans hs)).le (hμ.pos ht).le) _)
    fun s hs r ↦ by
      rw [adaptedTrichotomyNorm_P₁ htrich ht, ContinuousLinearMap.comp_apply]
      exact le_csSup (bddAbove_fwd_term htrich hμ ht (f r)) ⟨s, hs, rfl⟩
  have hbwd := hsSup (Icc 0 t) ⟨t, ⟨ht, le_rfl⟩⟩ (fun s ↦ (T s t).comp (P₂ t))
    (fun s ↦ (μ t / μ s) ^ lam)
    (fun r ↦ adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₂ t (f r))) h2_int
    (fun s hs ↦ Real.rpow_nonneg (div_nonneg (hμ.pos ht).le (hμ.pos hs.1).le) _)
    fun s hs r ↦ by
      rw [adaptedTrichotomyNorm_P₂ htrich ht, ContinuousLinearMap.comp_apply]
      exact le_csSup (bddAbove_bwd_term htrich hμ t (f r)) ⟨s, hs, rfl⟩
  have hctr : (μ t / derivWithin μ (Ici 0) t) * ‖P₃ t (∫ r, f r ∂μm)‖ ≤
      ∫ r, adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (P₃ t (f r)) ∂μm := by
    refine (hstep (P₃ t) (μ t / derivWithin μ (Ici 0) t)
      (div_nonneg (hμ.pos ht).le (hμ.derivWithin_nonneg t))).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_); dsimp only
    rw [adaptedTrichotomyNorm_P₃ htrich ht]
  simp only [ContinuousLinearMap.comp_apply] at hfwd hbwd
  rw [adaptedTrichotomyNorm_def, hsplit_int]; linarith

/-- Interval integral inequality `|∫ r in a..b, f r|_t ≤ ∫ r in a..b, |f r|_t` for `a ≤ b`
and `t ≥ 0`. -/
theorem adaptedTrichotomyNorm_intervalIntegral_le [CompleteSpace X]
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    (hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X) {t a b : ℝ} (ht : 0 ≤ t) (hab : a ≤ b)
    {f : ℝ → X} (hf : IntervalIntegrable f volume a b) :
    adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (∫ r in a..b, f r) ≤
      ∫ r in a..b, adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (f r) := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact adaptedTrichotomyNorm_integral_le htrich hμ hdiag ht
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf)

end NormProperties

end AdaptedNorm

/-! ### 5. Non-vacuity and separation witnesses -/

section Witnesses

/-- Exponential growth rate `μ(t) = e^t` satisfies `IsHalfLineMuRate`. -/
theorem isHalfLineMuRate_exp : IsHalfLineMuRate Real.exp :=
  ⟨Real.exp_strictMono.strictMonoOn _, Real.differentiable_exp.differentiableOn, Real.exp_zero,
    Real.tendsto_exp_atTop⟩

/-- Linear polynomial growth rate `μ(t) = 1 + t` satisfies `IsHalfLineMuRate`. -/
theorem isHalfLineMuRate_one_add : IsHalfLineMuRate (fun t : ℝ ↦ 1 + t) :=
  ⟨fun _ _ _ _ hab ↦ add_lt_add_right hab 1,
    (differentiable_const 1 |>.add differentiable_id).differentiableOn, add_zero 1,
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left zero_le_one) tendsto_id⟩

/-- Cubic growth rate `μ(t) = 1 + t^3` satisfies `IsHalfLineMuRate` even though its derivative at
`0` vanishes (`derivWithin (fun t ↦ 1 + t^3) (Ici 0) 0 = 0`). -/
theorem isHalfLineMuRate_one_add_cube : IsHalfLineMuRate (fun t : ℝ ↦ 1 + t ^ 3) :=
  ⟨fun _ ha _ _ hab ↦ add_lt_add_right (pow_lt_pow_left₀ hab ha (by norm_num)) 1,
    (differentiable_const 1 |>.add (differentiable_id.pow 3)).differentiableOn, by norm_num,
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop (by norm_num))⟩

/-- Negative growth-rate witness: a constant map does not satisfy `IsHalfLineMuRate`. -/
theorem not_isHalfLineMuRate_const (c : ℝ) : ¬ IsHalfLineMuRate (fun _ : ℝ ↦ c) := by
  rintro ⟨hmono, -⟩; exact lt_irrefl c (hmono le_rfl zero_le_one zero_lt_one)

/-- Positive witness: `Dynamics.expContractionEvol` is a half-line ODE propagator for `-Id`. -/
theorem isHalfLineODEEvol_expContraction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    IsHalfLineODEEvol (fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ X)
      (Dynamics.expContractionEvol (X := X)) :=
  IsHalfLineODEEvol.of_isLinearODEEvol Dynamics.isLinearODEEvol_expContractionEvol

/-- Negative `[Nontrivial]` witness: on a nontrivial normed space `X`, `0` is not a half-line ODE
propagator for `0`. -/
theorem not_isHalfLineODEEvol_zero_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] :
    ¬ IsHalfLineODEEvol (0 : ℝ → X →L[ℝ] X) (0 : ℝ → ℝ → X →L[ℝ] X) := by
  rintro ⟨hdiag, -⟩; obtain ⟨v, hv⟩ := exists_ne (0 : X)
  exact hv (DFunLike.congr_fun (hdiag 0 le_rfl).symm v)

/-- Positive `[Nontrivial]` witness for `HasHalfLineTrichotomyWith`: `Dynamics.expContractionEvol`
with `P₁ = Id`, `P₂ = 0`, `P₃ = 0`, `μ = Real.exp`, `ν = 1`, `D = 1`, `lam = 1`, `d = 0`. -/
theorem hasHalfLineTrichotomyWith_expContraction {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    HasHalfLineTrichotomyWith (Dynamics.expContractionEvol (X := X))
      (fun _ ↦ ContinuousLinearMap.id ℝ X) 0 0 Real.exp (fun _ ↦ 1) 1 1 0 := by
  refine ⟨zero_lt_one, zero_lt_one, le_rfl, fun _ _ ↦ le_rfl,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp,
    fun _ _ _ _ ↦ by simp [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp],
    fun t _ s _ _ ↦ ?_, fun _ _ _ _ _ ↦ ?_⟩
  · rw [ContinuousLinearMap.comp_id, Dynamics.expContractionEvol_def, norm_smul,
      Real.norm_of_nonneg (Real.exp_nonneg _), Real.rpow_zero, mul_one, one_mul, ← Real.exp_sub,
      ← Real.exp_mul, mul_neg_one]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le
  · simp only [Pi.zero_apply, ContinuousLinearMap.comp_zero, norm_zero, Real.rpow_zero, mul_one,
      one_mul]
    exact Real.rpow_nonneg (div_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) _

private noncomputable def p₁ : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  { toFun := fun x ↦ (x.1, 0, 0), map_add' := fun _ _ ↦ by simp
    map_smul' := fun _ _ ↦ by simp, cont := continuous_fst.prodMk continuous_const }
private noncomputable def p₂ : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  { toFun := fun x ↦ (0, x.2.1, 0), map_add' := fun _ _ ↦ by simp
    map_smul' := fun _ _ ↦ by simp
    cont := continuous_const.prodMk
      ((_root_.continuous_fst.comp _root_.continuous_snd).prodMk continuous_const) }
private noncomputable def p₃ : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  { toFun := fun x ↦ (0, 0, x.2.2), map_add' := fun _ _ ↦ by simp
    map_smul' := fun _ _ ↦ by simp
    cont := continuous_const.prodMk
      (continuous_const.prodMk (_root_.continuous_snd.comp _root_.continuous_snd)) }
private noncomputable def op₃ : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := (-p₁) + p₂
private noncomputable def ev₃ (t s : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  Real.exp (-(t - s)) • p₁ + Real.exp (t - s) • p₂ + p₃

/-- Positive genuine 3-way witness on `ℝ × ℝ × ℝ`: `ev₃` is a half-line ODE propagator for `op₃`
and admits a `HasHalfLineTrichotomyWith` with `P₁ 0 ≠ 0`, `P₂ 0 ≠ 0`, and `P₃ 0 ≠ 0`. -/
theorem exists_threeWay_halfLineTrichotomy :
    ∃ (A : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) (T : ℝ → ℝ → (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ))
      (P₁ P₂ P₃ : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)),
      ContinuousOn A (Ici 0) ∧ IsHalfLineODEEvol A T ∧
        HasHalfLineTrichotomyWith T P₁ P₂ P₃ Real.exp (fun _ ↦ 1) 1 1 0 ∧
        P₁ 0 ≠ 0 ∧ P₂ 0 ≠ 0 ∧ P₃ 0 ≠ 0 := by
  refine ⟨fun _ ↦ op₃, ev₃, fun _ ↦ p₁, fun _ ↦ p₂, fun _ ↦ p₃,
    continuousOn_const, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun t _ ↦ ContinuousLinearMap.ext fun x ↦ by simp [ev₃, p₁, p₂, p₃],
      fun t _ s _ ↦ ?_⟩
    have hd1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-(τ - s))) (-Real.exp (-(t - s))) t := by
      simpa using (((hasDerivAt_id t).sub_const s).fun_neg).exp
    have hd2 : HasDerivAt (fun τ : ℝ ↦ Real.exp (τ - s)) (Real.exp (t - s)) t := by
      simpa using ((hasDerivAt_id t).sub_const s).exp
    refine (((hd1.smul_const p₁).add (hd2.smul_const p₂)).add
      (hasDerivAt_const t p₃)).hasDerivWithinAt.congr_deriv ?_
    exact ContinuousLinearMap.ext fun x ↦ by simp [op₃, ev₃, p₁, p₂, p₃]
  · refine ⟨zero_lt_one, zero_lt_one, le_rfl, fun _ _ ↦ le_rfl,
      fun _ _ ↦ ContinuousLinearMap.ext fun x ↦ by simp [p₁, p₂, p₃],
      fun _ _ ↦ ⟨ContinuousLinearMap.ext fun x ↦ by simp [p₁, p₂],
        ContinuousLinearMap.ext fun x ↦ by simp [p₁, p₃],
        ContinuousLinearMap.ext fun x ↦ by simp [p₁, p₂],
        ContinuousLinearMap.ext fun x ↦ by simp [p₂, p₃],
        ContinuousLinearMap.ext fun x ↦ by simp [p₁, p₃],
        ContinuousLinearMap.ext fun x ↦ by simp [p₂, p₃]⟩,
      fun t _ s _ ↦ ⟨ContinuousLinearMap.ext fun x ↦ by simp [ev₃, p₁, p₂, p₃],
        ContinuousLinearMap.ext fun x ↦ by simp [ev₃, p₁, p₂, p₃],
        ContinuousLinearMap.ext fun x ↦ by simp [ev₃, p₁, p₂, p₃]⟩,
      fun t _ s _ _ ↦ ?_, fun t _ s _ _ ↦ ?_⟩
    · rw [Real.rpow_zero, mul_one, one_mul, ← Real.exp_sub, ← Real.exp_mul, mul_neg_one]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
      have hcomp : (ev₃ t s).comp p₁ x = (Real.exp (-(t - s)) * x.1, 0, 0) := by
        ext <;> simp [ev₃, p₁, p₂, p₃]
      rw [hcomp, Prod.norm_mk, Prod.norm_mk, norm_zero, max_self, max_eq_left (norm_nonneg _),
        norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), show -(t - s) = (t - s) * (-1) by ring]
      exact mul_le_mul_of_nonneg_left (norm_fst_le x) (Real.exp_nonneg _)
    · rw [Real.rpow_zero, mul_one, one_mul, ← Real.exp_sub, ← Real.exp_mul, mul_neg_one,
        show -(s - t) = t - s by ring]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
      have hcomp : (ev₃ t s).comp p₂ x = (0, Real.exp (t - s) * x.2.1, 0) := by
        ext <;> simp [ev₃, p₁, p₂, p₃]
      rw [hcomp, Prod.norm_mk, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _),
        max_eq_right (norm_nonneg _), norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left ((norm_fst_le x.2).trans (norm_snd_le x)) (Real.exp_nonneg _)
  · intro h0; have h1 := DFunLike.congr_fun h0 (1, 0, 0); simp [p₁] at h1
  · intro h0; have h1 := DFunLike.congr_fun h0 (0, 1, 0); simp [p₂] at h1
  · intro h0; have h1 := DFunLike.congr_fun h0 (0, 0, 1); simp [p₃] at h1

/-- Negative `[Nontrivial]` witness: on any nontrivial normed space `X`, the identity evolution
family `T(t, s) = Id` cannot admit a uniform (`d = 0`) half-line trichotomy with `P₃ = 0`. -/
theorem not_hasHalfLineTrichotomyWith_id_of_P₃_eq_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] {P₁ P₂ P₃ : ℝ → X →L[ℝ] X} {μ ν : ℝ → ℝ} {D lam : ℝ}
    (hμ : IsHalfLineMuRate μ) (hP₃ : ∀ t ≥ 0, P₃ t = 0) :
    ¬ HasHalfLineTrichotomyWith (fun _ _ ↦ ContinuousLinearMap.id ℝ X)
      P₁ P₂ P₃ μ ν D lam 0 := by
  intro h; obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hlim : Tendsto (fun s : ℝ ↦ D * (μ s / μ 0) ^ (-lam) * ‖v‖) atTop (𝓝 0) := by
    have hdec : Tendsto (fun s : ℝ ↦ μ s ^ (-lam)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop h.lam_pos).comp hμ.tendsto_atTop
    simpa only [hμ.apply_zero, div_one, mul_zero, zero_mul] using (hdec.const_mul D).mul_const ‖v‖
  by_cases hP₁v : P₁ 0 v = 0
  · have hP₂_const : ∀ t ≥ 0, P₂ t = P₂ 0 := fun t ht ↦ by
      simpa only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using
        (h.comm₂ ht le_rfl).symm
    have hP₂v : P₂ 0 v = v := by
      simpa only [add_apply, hP₁v, hP₃ 0 le_rfl, zero_add, add_zero, ContinuousLinearMap.id_apply]
        using DFunLike.congr_fun (h.sum_proj le_rfl) v
    have hbound : ∀ s ≥ 0, ‖v‖ ≤ D * (μ s / μ 0) ^ (-lam) * ‖v‖ := fun s hs ↦ by
      have hb := h.bound₂ le_rfl hs hs
      rw [ContinuousLinearMap.id_comp, hP₂_const s hs, Real.rpow_zero, mul_one] at hb
      have hle := ContinuousLinearMap.le_opNorm (P₂ 0) v; rw [hP₂v] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg v))
    linarith [norm_pos_iff.mpr hv,
      ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun s hs ↦ hbound s hs)]
  · have hbound : ∀ t ≥ 0, ‖P₁ 0 v‖ ≤ D * (μ t / μ 0) ^ (-lam) * ‖v‖ := fun t ht ↦ by
      have hb := h.bound₁ ht le_rfl ht
      rw [ContinuousLinearMap.id_comp, Real.rpow_zero, mul_one] at hb
      exact (ContinuousLinearMap.le_opNorm (P₁ 0) v).trans
        (mul_le_mul_of_nonneg_right hb (norm_nonneg v))
    linarith [norm_pos_iff.mpr hP₁v,
      ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun t ht ↦ hbound t ht)]

end Witnesses

end Papers.arxiv_2012_06797
