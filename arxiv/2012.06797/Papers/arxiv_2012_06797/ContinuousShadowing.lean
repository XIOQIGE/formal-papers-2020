module

public import Papers.arxiv_2012_06797.ContinuousPrelims

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Continuous-Time Nonautonomous Quasi-Shadowing and Shadowing

Formalization of the main continuous-time quasi-shadowing theorem and its shadowing corollaries
on `[0, ∞)` for semilinear nonautonomous differential equations `x' = A(t) x + f(t, x)` on a
Banach space `X` admitting a three-way `(μ, ν)`-dichotomy (trichotomy).

To handle arbitrary differentiable pseudo-trajectories `y` (without `C¹` regularity), arbitrary
strictly increasing differentiable growth rates `μ` (allowing points where `μ'(t) = 0`), and
arbitrary maps `ν ≥ 1` (without measurability), the proof applies Picard iteration to the
hyperbolic-subspace integral operator in the adapted norm `adaptedTrichotomyNorm`, factoring
integrals through `T(t, 0)` and differentiating `P₃(t) y(t)` and `(P₁(t) + P₂(t)) y(t)`
separately via the fundamental theorem of calculus.

## Main declarations

- `Papers.arxiv_2012_06797.IsHalfLineODEEvol.of_pointwise`: pointwise ODE solution criterion for
  `IsHalfLineODEEvol`.
- `Papers.arxiv_2012_06797.continuousShadowingConst`,
  `Papers.arxiv_2012_06797.continuousShadowingConst_def`,
  `Papers.arxiv_2012_06797.continuousShadowingConst_pos`,
  `Papers.arxiv_2012_06797.one_lt_continuousShadowingConst`: explicit shadowing constant
  `(2 * D + 2 * D * lam⁻¹ + 1) / (1 - (c * (2 * D + 1) + 2 * c * D * lam⁻¹))` and positivity.
- `Papers.arxiv_2012_06797.continuous_quasiShadowing_with_const`,
  `Papers.arxiv_2012_06797.continuous_quasiShadowing`: main quasi-shadowing theorem on `[0, ∞)`
  (Theorem 3.1).
- `Papers.arxiv_2012_06797.continuous_shadowing`: nonlinear shadowing corollary when `P₃ = 0`
  (Corollary 3.3).
- `Papers.arxiv_2012_06797.continuous_linear_shadowing`: linear shadowing corollary when `f = 0`
  and `P₃ = 0` (Corollary 3.4).

## Source correspondence

- `main.tex`, Section 2 (line 233) and Section 3 (lines 326–610):
  - Pointwise propagator property (line 233):
    `Papers.arxiv_2012_06797.IsHalfLineODEEvol.of_pointwise`.
  - Theorem 3.1: `Papers.arxiv_2012_06797.continuousShadowingConst`,
    `Papers.arxiv_2012_06797.continuous_quasiShadowing_with_const`,
    `Papers.arxiv_2012_06797.continuous_quasiShadowing`.
  - Corollary 3.3: `Papers.arxiv_2012_06797.continuous_shadowing`.
  - Corollary 3.4: `Papers.arxiv_2012_06797.continuous_linear_shadowing`.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2012_06797

/-! ### 1. Pointwise propagator criterion and explicit shadowing constant -/

section PrelimsAndConst

/-- If `A` is continuous on `[0, ∞)` and `T` satisfies `T(t, t) = Id` and the pointwise ODE
`∂_t (T(t, s) v) = A(t) (T(t, s) v)` within `[0, ∞)` for every `s ≥ 0` and `v : X`, then `T` is
a half-line ODE propagator for `A`. -/
theorem IsHalfLineODEEvol.of_pointwise {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) (hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X)
    (hderiv : ∀ s ≥ 0, ∀ v : X, ∀ t ≥ 0,
      HasDerivWithinAt (fun τ ↦ T τ s v) (A t (T t s v)) (Ici 0) t) :
    IsHalfLineODEEvol A T := by
  have heq : ∀ s ≥ 0, ∀ t ≥ 0, T t s = halfLineODEEvol A t s := fun s hs t ht ↦ by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    set E := halfLineODEEvol A
    have hE := isHalfLineODEEvol_halfLineODEEvol hA
    set b := max s t
    have hsub : Icc 0 b ⊆ Ici 0 := fun _ hτ ↦ hτ.1
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.mono hsub)
    have hf : ∀ τ ∈ Icc 0 b,
        HasDerivWithinAt (fun u ↦ T u s v - E u s v) (A τ (T τ s v - E τ s v)) (Icc 0 b) τ :=
      fun τ hτ ↦ by
        rw [map_sub]
        exact ((hderiv s hs v τ hτ.1).sub (hE.hasDerivWithinAt_apply hτ.1 hs v)).mono hsub
    have hbd : ∀ τ ∈ Icc 0 b, ‖A τ (T τ s v - E τ s v)‖ ≤ K * ‖T τ s v - E τ s v‖ :=
      fun τ hτ ↦ (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hK τ hτ) (norm_nonneg _))
    exact sub_eq_zero.mp (TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hf hbd
      ⟨hs, le_max_left s t⟩ (by simp only [E, hdiag s hs, hE.diag hs,
        ContinuousLinearMap.id_apply, sub_self]) t ⟨ht, le_max_right s t⟩)
  rw [isHalfLineODEEvol_iff]
  refine ⟨hdiag, fun t ht s hs ↦ ?_⟩
  have hE := (isHalfLineODEEvol_halfLineODEEvol hA).hasDerivWithinAt_fst ht hs
  rw [← heq s hs t ht] at hE
  exact hE.congr_of_mem (fun τ hτ ↦ heq s hs τ hτ) ht

/-- Explicit shadowing constant
`(2 * D + 2 * D * lam⁻¹ + 1) / (1 - (c * (2 * D + 1) + 2 * c * D * lam⁻¹))`. -/
@[expose] noncomputable def continuousShadowingConst (D lam c : ℝ) : ℝ :=
  (2 * D + 2 * D * lam⁻¹ + 1) / (1 - (c * (2 * D + 1) + 2 * c * D * lam⁻¹))

lemma continuousShadowingConst_def (D lam c : ℝ) :
    continuousShadowingConst D lam c =
      (2 * D + 2 * D * lam⁻¹ + 1) / (1 - (c * (2 * D + 1) + 2 * c * D * lam⁻¹)) := rfl

/-- Positivity of `continuousShadowingConst` under `0 < D`, `0 < lam`, and the contraction bound
`c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1`. -/
theorem continuousShadowingConst_pos {D lam c : ℝ} (hD : 0 < D) (hlam : 0 < lam)
    (hq : c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1) :
    0 < continuousShadowingConst D lam c := by
  rw [continuousShadowingConst_def]
  exact div_pos (by positivity) (sub_pos.mpr hq)

/-- Under `0 < D`, `0 < lam`, `0 ≤ c`, and `c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1`, the
explicit shadowing constant satisfies `1 < continuousShadowingConst D lam c`. -/
theorem one_lt_continuousShadowingConst {D lam c : ℝ} (hD : 0 < D) (hlam : 0 < lam) (hc : 0 ≤ c)
    (hq : c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1) :
    1 < continuousShadowingConst D lam c := by
  rw [continuousShadowingConst_def, lt_div_iff₀ (sub_pos.mpr hq)]
  have hdl : 0 < 2 * D * lam⁻¹ := by positivity
  have hq_nn : 0 ≤ c * (2 * D + 1) + 2 * c * D * lam⁻¹ := by positivity
  linarith

private lemma shadowing_const_step_eq {D lam c : ℝ}
    (hq : c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1) :
    (2 * D + 2 * D * lam⁻¹ + 1) +
      (c * (2 * D + 1) + 2 * c * D * lam⁻¹) * continuousShadowingConst D lam c =
      continuousShadowingConst D lam c := by
  set barD := 2 * D + 2 * D * lam⁻¹ + 1
  set q := c * (2 * D + 1) + 2 * c * D * lam⁻¹
  have hden : 1 - q ≠ 0 := (sub_pos.mpr hq).ne'
  calc barD + q * continuousShadowingConst D lam c
      = barD * (1 - q) / (1 - q) + (q * barD) / (1 - q) := by
        rw [mul_div_cancel_right₀ _ hden, continuousShadowingConst_def, mul_div_assoc']
    _ = (barD * (1 - q) + q * barD) / (1 - q) := (add_div _ _ _).symm
    _ = barD / (1 - q) := by congr 1; ring
    _ = continuousShadowingConst D lam c := (continuousShadowingConst_def D lam c).symm

private lemma one_add_mul_continuousShadowingConst_le {D lam c : ℝ}
    (hD : 0 < D) (hlam : 0 < lam) (hc : 0 ≤ c)
    (hq : c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1) :
    1 + c * continuousShadowingConst D lam c ≤ continuousShadowingConst D lam c := by
  set barD := 2 * D + 2 * D * lam⁻¹ + 1
  set q := c * (2 * D + 1) + 2 * c * D * lam⁻¹
  have hbar : 1 ≤ barD := by
    have : 0 ≤ 2 * D + 2 * D * lam⁻¹ := by positivity
    linarith
  have hcq : c ≤ q := by
    have h1 : 0 ≤ 2 * c * D * lam⁻¹ := by positivity
    have h2 : c ≤ c * (2 * D + 1) := le_mul_of_one_le_right hc (by linarith)
    linarith
  have hden_pos : 0 < 1 - q := sub_pos.mpr hq
  have hnum : (1 - q) + c * barD ≤ barD := by nlinarith
  calc 1 + c * continuousShadowingConst D lam c
      = (1 - q) / (1 - q) + (c * barD) / (1 - q) := by
        rw [div_self hden_pos.ne', continuousShadowingConst_def, mul_div_assoc']
    _ = ((1 - q) + c * barD) / (1 - q) := (add_div _ _ _).symm
    _ ≤ barD / (1 - q) := div_le_div_of_nonneg_right hnum hden_pos.le
    _ = continuousShadowingConst D lam c := (continuousShadowingConst_def D lam c).symm

end PrelimsAndConst

/-! ### 2. Projection continuity, measurability, integral operator, and Picard contraction -/

section Helpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma continuousOn_proj_of_comm {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    {P : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (hcomm : ∀ t ≥ 0, (T t 0).comp (P 0) = (P t).comp (T t 0)) :
    ContinuousOn P (Ici 0) := by
  have heq : ∀ t ≥ 0, P t = (T t 0).comp ((P 0).comp (T 0 t)) := fun t ht ↦ by
    calc P t = (P t).comp (ContinuousLinearMap.id ℝ X) := (ContinuousLinearMap.comp_id _).symm
      _ = (P t).comp ((T t 0).comp (T 0 t)) := by rw [hT.comp_symm hA ht le_rfl]
      _ = ((P t).comp (T t 0)).comp (T 0 t) := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = ((T t 0).comp (P 0)).comp (T 0 t) := by rw [hcomm t ht]
      _ = (T t 0).comp ((P 0).comp (T 0 t)) := ContinuousLinearMap.comp_assoc _ _ _
  have hcomp : ContinuousOn (fun t ↦ (T t 0).comp ((P 0).comp (T 0 t))) (Ici 0) :=
    (ContinuousLinearMap.compL ℝ X X X).continuous₂.comp_continuousOn
      ((hT.continuousOn_fst le_rfl).prodMk
        ((ContinuousLinearMap.compL ℝ X X X).continuous₂.comp_continuousOn
          (continuousOn_const.prodMk (hT.continuousOn_snd hA le_rfl))))
  exact hcomp.congr fun t ht ↦ heq t ht

private lemma aestronglyMeasurable_derivWithin_Ici_zero {y : ℝ → X}
    (hy : DifferentiableOn ℝ y (Ici 0)) :
    AEStronglyMeasurable (fun s ↦ derivWithin y (Ici 0) s) (volume.restrict (Ici 0)) := by
  have hmeas : AEStronglyMeasurable (fun s ↦ derivWithin y (Ici s) s) (volume.restrict (Ici 0)) :=
    (stronglyMeasurable_derivWithin_Ici y).aestronglyMeasurable.restrict
  refine hmeas.congr ((ae_restrict_mem measurableSet_Ici).mono fun s hs ↦ ?_)
  dsimp only
  rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hs_pos
  · rfl
  · have hd : DifferentiableAt ℝ y s := (hy s hs).differentiableAt (Ici_mem_nhds hs_pos)
    rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici s s self_mem_Ici),
      hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s hs)]

omit [CompleteSpace X] in
private lemma clm_apply_aestronglyMeasurable {L : ℝ → X →L[ℝ] X} {u : ℝ → X} {S : Set ℝ}
    (hL : ContinuousOn L (Ici 0)) (hu : AEStronglyMeasurable u (volume.restrict S))
    (hS : S ⊆ Ici 0) (hSm : MeasurableSet S) :
    AEStronglyMeasurable (fun s ↦ L s (u s)) (volume.restrict S) :=
  isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (((hL.mono hS).aestronglyMeasurable hSm).prodMk hu)

private noncomputable def shadowIntOp (T : ℝ → ℝ → X →L[ℝ] X) (P₁ P₂ : ℝ → X →L[ℝ] X)
    (h : ℝ → X) (t : ℝ) : X :=
  (∫ s in (0 : ℝ)..t, T t s (P₁ s (h s))) - ∫ s in Ioi t, T t s (P₂ s (h s))

private lemma shadowIntOp_integrable {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    {P₁ P₂ P₃ : ℝ → X →L[ℝ] X} {μ ν : ℝ → ℝ} {D lam d α : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    (hP₁_cont : ContinuousOn P₁ (Ici 0)) (hP₂_cont : ContinuousOn P₂ (Ici 0))
    {h : ℝ → X} (hh_meas : AEStronglyMeasurable h (volume.restrict (Ici 0)))
    (hh_bd : ∀ s ≥ 0, ‖h s‖ ≤ α * derivWithin μ (Ici 0) s / (μ s * ν s ^ d)) :
    (∀ t ≥ 0, IntervalIntegrable (fun s ↦ T t s (P₁ s (h s))) volume 0 t) ∧
    (∀ t ≥ 0, IntegrableOn (fun s ↦ T t s (P₂ s (h s))) (Ioi t)) ∧
    (∀ b ≥ 0, IntervalIntegrable (fun s ↦ T 0 s (P₁ s (h s))) volume 0 b) := by
  have hD := htrich.D_pos
  have hmeas_S : ∀ {S : Set ℝ}, S ⊆ Ici 0 → AEStronglyMeasurable h (volume.restrict S) :=
    fun hS ↦ hh_meas.mono_measure (Measure.restrict_mono hS le_rfl)
  have hf_int : ∀ t ≥ 0, IntervalIntegrable (fun s ↦ T t s (P₁ s (h s))) volume 0 t :=
    fun t ht ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      have hsub : Ioc (0 : ℝ) t ⊆ Ici 0 := Ioc_subset_Icc_self.trans Icc_subset_Ici_self
      have hm := clm_apply_aestronglyMeasurable (hT.continuousOn_snd hA ht)
        (clm_apply_aestronglyMeasurable hP₁_cont (hmeas_S hsub) hsub measurableSet_Ioc)
        hsub measurableSet_Ioc
      refine ((hμ.intervalIntegrable_fwd_weight lam ht).1.const_mul (D * α)).mono' hm
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
      have hs0 : 0 ≤ s := hs.1.le
      have hnu : 0 < ν s ^ d := zero_lt_one.trans_le (htrich.one_le_nu_rpow hs0)
      have hμs : 0 < μ s := hμ.pos hs0
      have hμt : 0 < μ t := hμ.pos ht
      change ‖((T t s).comp (P₁ s)) (h s)‖ ≤ _
      refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (htrich.bound₁ ht hs0 hs.2)
        (hh_bd s hs0) (norm_nonneg _) (by positivity))).trans_eq ?_
      field_simp [hnu.ne', hμs.ne']
  have hb_int : ∀ t ≥ 0, IntegrableOn (fun s ↦ T t s (P₂ s (h s))) (Ioi t) := fun t ht ↦ by
    have hm := clm_apply_aestronglyMeasurable (hT.continuousOn_snd hA ht)
      (clm_apply_aestronglyMeasurable hP₂_cont (hmeas_S (Ioi_subset_Ici ht))
        (Ioi_subset_Ici ht) measurableSet_Ioi) (Ioi_subset_Ici ht) measurableSet_Ioi
    refine ((hμ.integrableOn_Ioi_bwd_weight htrich.lam_pos ht).const_mul (D * α)).mono' hm
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)
    have hts : t ≤ s := (mem_Ioi.mp hs).le
    have hs0 : 0 ≤ s := ht.trans hts
    have hnu : 0 < ν s ^ d := zero_lt_one.trans_le (htrich.one_le_nu_rpow hs0)
    have hμs : 0 < μ s := hμ.pos hs0
    have hμt : 0 < μ t := hμ.pos ht
    change ‖((T t s).comp (P₂ s)) (h s)‖ ≤ _
    refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (htrich.bound₂ ht hs0 hts)
      (hh_bd s hs0) (norm_nonneg _) (by positivity))).trans_eq ?_
    field_simp [hnu.ne', hμs.ne']
  refine ⟨hf_int, hb_int, fun b hb ↦ ?_⟩
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  exact ((T 0 b).integrable_comp
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp (hf_int b hb))).congr
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
      hT.comp_apply hA le_rfl hb hs.1.le (P₁ s (h s)))

private lemma shadowIntOp_props {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    {P₁ P₂ P₃ : ℝ → X →L[ℝ] X} {μ ν : ℝ → ℝ} {D lam d α : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d) (hμ : IsHalfLineMuRate μ)
    (hP₁_cont : ContinuousOn P₁ (Ici 0)) (hP₂_cont : ContinuousOn P₂ (Ici 0))
    {h : ℝ → X} (hh_meas : AEStronglyMeasurable h (volume.restrict (Ici 0))) (hα : 0 ≤ α)
    (hh_bd : ∀ s ≥ 0, ‖h s‖ ≤ α * derivWithin μ (Ici 0) s / (μ s * ν s ^ d)) :
    (∀ t ≥ 0, IntervalIntegrable (fun s ↦ T t s (P₁ s (h s))) volume 0 t) ∧
    (∀ t ≥ 0, IntegrableOn (fun s ↦ T t s (P₂ s (h s))) (Ioi t)) ∧
    (∀ b ≥ 0, IntervalIntegrable (fun s ↦ T 0 s (P₁ s (h s))) volume 0 b) ∧
    (∀ t ≥ 0, P₃ t (shadowIntOp T P₁ P₂ h t) = 0) ∧
    (∀ t ≥ 0, adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (shadowIntOp T P₁ P₂ h t) ≤
      2 * D * lam⁻¹ * α) ∧
    (∀ t ≥ 0, shadowIntOp T P₁ P₂ h t =
      T t 0 ((∫ s in (0 : ℝ)..t, T 0 s (P₁ s (h s)) + T 0 s (P₂ s (h s))) -
        ∫ s in Ioi 0, T 0 s (P₂ s (h s)))) ∧
    ContinuousOn (shadowIntOp T P₁ P₂ h) (Ici 0) := by
  have hD := htrich.D_pos
  have hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X := fun t ht ↦ hT.diag ht
  obtain ⟨hf_int, hb_int, hf0_int⟩ :=
    shadowIntOp_integrable hA hT htrich hμ hP₁_cont hP₂_cont hh_meas hh_bd
  have hP₃ : ∀ t ≥ 0, P₃ t (shadowIntOp T P₁ P₂ h t) = 0 := fun t ht ↦ by
    rw [shadowIntOp, map_sub, ← (P₃ t).intervalIntegral_comp_comm (hf_int t ht),
      ← (P₃ t).integral_comp_comm (hb_int t ht)]
    have h1 : ∫ s in (0 : ℝ)..t, P₃ t (T t s (P₁ s (h s))) = 0 := by
      rw [intervalIntegral.integral_congr fun s hs ↦ ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le ht] at hs
      have hc := DFunLike.congr_fun (htrich.comm₃ ht hs.1) (P₁ s (h s))
      simp only [ContinuousLinearMap.comp_apply] at hc
      rw [← hc, htrich.P₃_apply_P₁ hs.1 (h s), map_zero]
    have h2 : ∫ s in Ioi t, P₃ t (T t s (P₂ s (h s))) = 0 := by
      have heq : EqOn (fun s ↦ P₃ t (T t s (P₂ s (h s)))) (fun _ ↦ 0) (Ioi t) := fun s hs ↦ by
        dsimp only
        have hs0 : 0 ≤ s := ht.trans (mem_Ioi.mp hs).le
        have hc := DFunLike.congr_fun (htrich.comm₃ ht hs0) (P₂ s (h s))
        simp only [ContinuousLinearMap.comp_apply] at hc
        rw [← hc, htrich.P₃_apply_P₂ hs0 (h s), map_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_zero]
    rw [h1, h2, sub_zero]
  have hnorm : ∀ t ≥ 0, adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (shadowIntOp T P₁ P₂ h t) ≤
      2 * D * lam⁻¹ * α := fun t ht ↦ by
    rw [shadowIntOp, sub_eq_add_neg]
    have htri := (adaptedTrichotomyNorm_add_le htrich hμ ht
      (∫ s in (0 : ℝ)..t, T t s (P₁ s (h s))) (-∫ s in Ioi t, T t s (P₂ s (h s)))).trans_eq
      (by rw [adaptedTrichotomyNorm_neg htrich hμ ht])
    have h1a := adaptedTrichotomyNorm_intervalIntegral_le htrich hμ hdiag ht ht (hf_int t ht)
    have h1b : ∫ s in (0 : ℝ)..t, adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (T t s (P₁ s (h s))) ≤
        ∫ s in (0 : ℝ)..t, (D * α) * ((μ t / μ s) ^ (-lam) * (derivWithin μ (Ici 0) s / μ s)) := by
      refine intervalIntegral.integral_mono_on ht
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
          (integrable_adaptedTrichotomyNorm htrich hμ hdiag ht
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hf_int t ht))))
        ((hμ.intervalIntegrable_fwd_weight lam ht).const_mul (D * α)) fun s hs ↦ ?_
      have hnu : 0 < ν s ^ d := zero_lt_one.trans_le (htrich.one_le_nu_rpow hs.1)
      have hμs : 0 < μ s := hμ.pos hs.1
      have hμt : 0 < μ t := hμ.pos ht
      refine (adaptedTrichotomyNorm_fwd_proj_le hA hT htrich hμ hs.1 hs.2 (h s)).trans
        ((mul_le_mul_of_nonneg_left (hh_bd s hs.1) (by positivity)).trans_eq ?_)
      field_simp [hnu.ne', hμs.ne']
    have h1c : ∫ s in (0 : ℝ)..t, (D * α) * ((μ t / μ s) ^ (-lam) *
        (derivWithin μ (Ici 0) s / μ s)) ≤ D * lam⁻¹ * α := by
      rw [intervalIntegral.integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hμ.integral_fwd_weight_le htrich.lam_pos ht)
        (by positivity)).trans_eq (by rw [one_div]; ring)
    have h2a := adaptedTrichotomyNorm_integral_le htrich hμ hdiag ht (hb_int t ht)
    have h2b : ∫ s in Ioi t, adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t (T t s (P₂ s (h s))) ≤
        ∫ s in Ioi t, (D * α) * ((μ s / μ t) ^ (-lam) * (derivWithin μ (Ici 0) s / μ s)) := by
      refine integral_mono_ae
        (integrable_adaptedTrichotomyNorm htrich hμ hdiag ht (hb_int t ht))
        ((hμ.integrableOn_Ioi_bwd_weight htrich.lam_pos ht).const_mul (D * α))
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ ?_)
      have hts : t ≤ s := (mem_Ioi.mp hs).le
      have hs0 : 0 ≤ s := ht.trans hts
      have hnu : 0 < ν s ^ d := zero_lt_one.trans_le (htrich.one_le_nu_rpow hs0)
      have hμs : 0 < μ s := hμ.pos hs0
      have hμt : 0 < μ t := hμ.pos ht
      refine (adaptedTrichotomyNorm_bwd_proj_le hA hT htrich hμ ht hts (h s)).trans
        ((mul_le_mul_of_nonneg_left (hh_bd s hs0) (by positivity)).trans_eq ?_)
      field_simp [hnu.ne', hμs.ne']
    have h2c : ∫ s in Ioi t, (D * α) * ((μ s / μ t) ^ (-lam) *
        (derivWithin μ (Ici 0) s / μ s)) = D * lam⁻¹ * α := by
      rw [integral_const_mul, hμ.integral_Ioi_bwd_weight htrich.lam_pos ht, one_div]; ring
    linarith
  have hfac : ∀ t ≥ 0, shadowIntOp T P₁ P₂ h t =
      T t 0 ((∫ s in (0 : ℝ)..t, T 0 s (P₁ s (h s)) + T 0 s (P₂ s (h s))) -
        ∫ s in Ioi 0, T 0 s (P₂ s (h s))) := fun t ht ↦ by
    have hb0_int : IntervalIntegrable (fun s ↦ T 0 s (P₂ s (h s))) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
        ((hb_int 0 le_rfl).mono_set Ioc_subset_Ioi_self)
    have hf_eq : ∫ s in (0 : ℝ)..t, T t s (P₁ s (h s)) =
        T t 0 (∫ s in (0 : ℝ)..t, T 0 s (P₁ s (h s))) := by
      rw [← (T t 0).intervalIntegral_comp_comm (hf0_int t ht)]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      exact (hT.comp_apply hA ht le_rfl hs.1 (P₁ s (h s))).symm
    have hb_eq : ∫ s in Ioi t, T t s (P₂ s (h s)) =
        T t 0 (∫ s in Ioi t, T 0 s (P₂ s (h s))) := by
      rw [← (T t 0).integral_comp_comm ((hb_int 0 le_rfl).mono_set (Ioi_subset_Ioi ht))]
      exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦
        (hT.comp_apply hA ht le_rfl (ht.trans (mem_Ioi.mp hs).le) (P₂ s (h s))).symm
    have hsplit : ∫ s in Ioi t, T 0 s (P₂ s (h s)) =
        (∫ s in Ioi 0, T 0 s (P₂ s (h s))) - ∫ s in (0 : ℝ)..t, T 0 s (P₂ s (h s)) :=
      eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi' hb0_int
        ((hb_int 0 le_rfl).mono_set (Ioi_subset_Ioi ht)))
    rw [shadowIntOp, hf_eq, hb_eq, hsplit, intervalIntegral.integral_add (hf0_int t ht) hb0_int]
    simp only [map_sub, map_add]; abel
  refine ⟨hf_int, hb_int, hf0_int, hP₃, hnorm, hfac, ?_⟩
  have hprim : ContinuousOn
      (fun t ↦ ∫ s in (0 : ℝ)..t, T 0 s (P₁ s (h s)) + T 0 s (P₂ s (h s))) (Ici 0) := by
    intro t₀ ht₀
    have hb1 : 0 ≤ t₀ + 1 := by linarith [mem_Ici.mp ht₀]
    have hint_b := (hf0_int (t₀ + 1) hb1).add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb1).mpr
        ((hb_int 0 le_rfl).mono_set Ioc_subset_Ioi_self))
    have hcont_b := intervalIntegral.continuousOn_primitive_interval' hint_b
      (left_mem_uIcc (a := (0 : ℝ)) (b := t₀ + 1))
    rw [uIcc_of_le hb1] at hcont_b
    exact (hcont_b t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio (t₀ + 1), isOpen_Iio, lt_add_one t₀,
        fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1.le⟩⟩)
  exact ((hT.continuousOn_fst le_rfl).clm_apply (hprim.sub continuousOn_const)).congr
    fun t ht ↦ hfac t ht

private lemma picard_series_fixedPoint {Φ : (ℝ → X) → ℝ → X} {P₃ : ℝ → X →L[ℝ] X}
    {q₀ a₀ M : ℝ} (hq₀_nn : 0 ≤ q₀) (hq₀_lt : q₀ < 1) (ha₀_nn : 0 ≤ a₀) (hM_nn : 0 ≤ M)
    (hstep_M : a₀ + q₀ * M ≤ M)
    (hΦ_cont : ∀ {w : ℝ → X}, ContinuousOn w (Ici 0) → (∀ s ≥ 0, ‖w s‖ ≤ M) →
      ContinuousOn (Φ w) (Ici 0))
    (hΦ_P₃ : ∀ {w : ℝ → X}, ContinuousOn w (Ici 0) → (∀ s ≥ 0, ‖w s‖ ≤ M) →
      ∀ t ≥ 0, P₃ t (Φ w t) = 0)
    (hΦ_zero : ∀ t ≥ 0, ‖Φ 0 t‖ ≤ a₀)
    (hΦ_lip : ∀ {w₁ w₂ : ℝ → X} {K : ℝ}, ContinuousOn w₁ (Ici 0) → ContinuousOn w₂ (Ici 0) →
      (∀ s ≥ 0, ‖w₁ s‖ ≤ M) → (∀ s ≥ 0, ‖w₂ s‖ ≤ M) → 0 ≤ K → (∀ s ≥ 0, ‖w₁ s - w₂ s‖ ≤ K) →
      ∀ t ≥ 0, ‖Φ w₁ t - Φ w₂ t‖ ≤ q₀ * K) :
    ∃ w : ℝ → X, ContinuousOn w (Ici 0) ∧ (∀ t ≥ 0, P₃ t (w t) = 0) ∧
      (∀ t ≥ 0, ‖w t‖ ≤ M) ∧ (∀ t ≥ 0, w t = Φ w t) := by
  let wIter : ℕ → ℝ → X := Nat.rec (fun _ ↦ 0) (fun _ prev ↦ Φ prev)
  have hzero_bd : ∀ s ≥ 0, ‖(0 : ℝ → X) s‖ ≤ M := fun _ _ ↦ by simpa using hM_nn
  have hiter : ∀ k : ℕ, ContinuousOn (wIter k) (Ici 0) ∧ (∀ t ≥ 0, P₃ t (wIter k t) = 0) ∧
      (∀ t ≥ 0, ‖wIter (k + 1) t - wIter k t‖ ≤ q₀ ^ k * a₀) ∧ (∀ t ≥ 0, ‖wIter k t‖ ≤ M) := by
    intro k
    induction k with
    | zero =>
      refine ⟨continuousOn_const, fun _ _ ↦ map_zero _, fun t ht ↦ ?_, hzero_bd⟩
      change ‖Φ 0 t - 0‖ ≤ q₀ ^ 0 * a₀
      rw [sub_zero, pow_zero, one_mul]; exact hΦ_zero t ht
    | succ k ih =>
      rcases ih with ⟨hk_cont, _, hk_step, hk_bd⟩
      have hk1_cont : ContinuousOn (wIter (k + 1)) (Ici 0) := hΦ_cont hk_cont hk_bd
      have hk1_P₃ : ∀ t ≥ 0, P₃ t (wIter (k + 1) t) = 0 := hΦ_P₃ hk_cont hk_bd
      have hk1_bd : ∀ t ≥ 0, ‖wIter (k + 1) t‖ ≤ M := fun t ht ↦ by
        have htri : ‖wIter (k + 1) t‖ ≤ ‖Φ 0 t‖ + ‖Φ (wIter k) t - Φ 0 t‖ := by
          simpa only [wIter, add_sub_cancel] using norm_add_le (Φ 0 t) (Φ (wIter k) t - Φ 0 t)
        have h2 := hΦ_lip (w₂ := 0) hk_cont continuousOn_const hk_bd hzero_bd hM_nn
          (fun s hs ↦ by simpa only [Pi.zero_apply, sub_zero] using hk_bd s hs) t ht
        exact (htri.trans (add_le_add (hΦ_zero t ht) h2)).trans hstep_M
      refine ⟨hk1_cont, hk1_P₃, fun t ht ↦ ?_, hk1_bd⟩
      exact (hΦ_lip hk1_cont hk_cont hk1_bd hk_bd (mul_nonneg (pow_nonneg hq₀_nn k) ha₀_nn)
        hk_step t ht).trans_eq (by rw [pow_succ']; ring)
  let dIter : ℕ → ℝ → X := fun k t ↦ wIter (k + 1) t - wIter k t
  have hdIter_bd : ∀ k t, t ∈ Ici (0 : ℝ) → ‖dIter k t‖ ≤ q₀ ^ k * a₀ :=
    fun k t ht ↦ (hiter k).2.2.1 t ht
  have hsum_bd : Summable (fun k : ℕ ↦ q₀ ^ k * a₀) :=
    (summable_geometric_of_lt_one hq₀_nn hq₀_lt).mul_right a₀
  let w : ℝ → X := fun t ↦ ∑' k : ℕ, dIter k t
  have hw_cont : ContinuousOn w (Ici 0) :=
    continuousOn_tsum (fun k ↦ ((hiter (k + 1)).1).sub (hiter k).1) hsum_bd hdIter_bd
  have hpart_sum : ∀ (N : ℕ) (t : ℝ), ∑ k ∈ Finset.range N, dIter k t = wIter N t := fun N t ↦ by
    induction N with
    | zero => simp [wIter]
    | succ N ih => rw [Finset.sum_range_succ, ih]; simp [dIter]
  have hw_lim : ∀ t ≥ 0, Tendsto (fun N ↦ wIter N t) atTop (𝓝 (w t)) := fun t ht ↦
    (Summable.of_norm_bounded hsum_bd fun k ↦ hdIter_bd k t ht).hasSum.tendsto_sum_nat.congr
      fun N ↦ hpart_sum N t
  have hw_P₃ : ∀ t ≥ 0, P₃ t (w t) = 0 := fun t ht ↦
    tendsto_nhds_unique (((P₃ t).continuous.tendsto (w t)).comp (hw_lim t ht))
      (tendsto_const_nhds.congr fun N ↦ ((hiter N).2.1 t ht).symm)
  have hw_bd : ∀ t ≥ 0, ‖w t‖ ≤ M := fun t ht ↦
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hw_lim t ht))
      (Eventually.of_forall fun N ↦ (hiter N).2.2.2 t ht)
  refine ⟨w, hw_cont, hw_P₃, hw_bd, fun t ht ↦ ?_⟩
  have htail_bd : ∀ N : ℕ, ∀ s ≥ 0, ‖w s - wIter N s‖ ≤ q₀ ^ N * ((1 - q₀)⁻¹ * a₀) :=
    fun N s hs ↦ by
      have hs_sum : Summable (fun k ↦ dIter k s) :=
        .of_norm_bounded hsum_bd fun k ↦ hdIter_bd k s hs
      have hsub : w s - wIter N s = ∑' k : ℕ, dIter (k + N) s := by
        refine (eq_sub_of_add_eq' ?_).symm
        rw [← hpart_sum N s]; exact hs_sum.sum_add_tsum_nat_add N
      rw [hsub]
      have hs_norm : Summable (fun k ↦ ‖dIter (k + N) s‖) :=
        .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hdIter_bd (k + N) s hs)
          (hsum_bd.comp_injective (add_left_injective N))
      refine (norm_tsum_le_tsum_norm hs_norm).trans ((hs_norm.tsum_le_tsum
        (fun k ↦ hdIter_bd (k + N) s hs)
        (hsum_bd.comp_injective (add_left_injective N))).trans_eq ?_)
      simp only [pow_add, mul_assoc]
      rw [tsum_mul_right, tsum_geometric_of_lt_one hq₀_nn hq₀_lt]; ring
  have hstep_w : ∀ N : ℕ, ‖Φ w t - wIter (N + 1) t‖ ≤ q₀ * (q₀ ^ N * ((1 - q₀)⁻¹ * a₀)) :=
    fun N ↦ hΦ_lip hw_cont (hiter N).1 hw_bd (hiter N).2.2.2
      (mul_nonneg (pow_nonneg hq₀_nn N)
        (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq₀_lt.le)) ha₀_nn)) (htail_bd N) t ht
  have htend0 : Tendsto (fun N : ℕ ↦ q₀ * (q₀ ^ N * ((1 - q₀)⁻¹ * a₀))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq₀_nn hq₀_lt).mul_const
      ((1 - q₀)⁻¹ * a₀)).const_mul q₀
  have hlim_sub : Tendsto (fun N : ℕ ↦ ‖Φ w t - wIter (N + 1) t‖) atTop (𝓝 ‖Φ w t - w t‖) :=
    (tendsto_const_nhds.sub ((hw_lim t ht).comp (tendsto_add_atTop_nat 1))).norm
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp
    (le_of_tendsto_of_tendsto hlim_sub htend0 (Eventually.of_forall hstep_w)))).symm

omit [CompleteSpace X] in
private lemma defect_meas_and_bound {A : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {μ ν : ℝ → ℝ} {d c δ M : ℝ} {y w : ℝ → X}
    (hA : ContinuousOn A (Ici 0)) (hf : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    (hμ : IsHalfLineMuRate μ) (hnu_one : ∀ t ≥ 0, 1 ≤ ν t ^ d) (hc : 0 ≤ c)
    (hf_lip : ∀ t ≥ 0, ∀ x₁ x₂ : X,
      ‖f t x₁ - f t x₂‖ ≤ c * derivWithin μ (Ici 0) t / (μ t * ν t ^ d) * ‖x₁ - x₂‖)
    (hy : DifferentiableOn ℝ y (Ici 0))
    (hy_meas : AEStronglyMeasurable (fun s ↦ derivWithin y (Ici 0) s) (volume.restrict (Ici 0)))
    (hy_pseudo : ∀ t ≥ 0,
      ‖derivWithin y (Ici 0) t - A t (y t) - f t (y t)‖ ≤
        δ * derivWithin μ (Ici 0) t / (μ t * ν t ^ d))
    (hw_cont : ContinuousOn w (Ici 0)) (hw_bd : ∀ s ≥ 0, ‖w s‖ ≤ M) :
    AEStronglyMeasurable (fun s ↦ A s (y s) + f s (y s + w s) - derivWithin y (Ici 0) s)
        (volume.restrict (Ici 0)) ∧
      ∀ s ≥ 0, ‖A s (y s) + f s (y s + w s) - derivWithin y (Ici 0) s‖ ≤
        (δ + c * M) * derivWithin μ (Ici 0) s / (μ s * ν s ^ d) := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · have hAy : ContinuousOn (fun s ↦ A s (y s)) (Ici 0) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn (hA.prodMk hy.continuousOn)
    have hfyw : ContinuousOn (fun s ↦ f s (y s + w s)) (Ici 0) :=
      hf.comp (continuousOn_id.prodMk (hy.continuousOn.add hw_cont)) fun s hs ↦ ⟨hs, mem_univ _⟩
    exact ((hAy.add hfyw).aestronglyMeasurable measurableSet_Ici).sub hy_meas
  · have h1 : ‖A s (y s) + f s (y s) - derivWithin y (Ici 0) s‖ ≤
        δ * derivWithin μ (Ici 0) s / (μ s * ν s ^ d) := by
      have hrw : A s (y s) + f s (y s) - derivWithin y (Ici 0) s =
          -(derivWithin y (Ici 0) s - A s (y s) - f s (y s)) := by abel
      rw [hrw, norm_neg]; exact hy_pseudo s hs
    have h2 : ‖f s (y s + w s) - f s (y s)‖ ≤
        (c * M) * derivWithin μ (Ici 0) s / (μ s * ν s ^ d) := by
      have hlip := hf_lip s hs (y s + w s) (y s)
      rw [add_sub_cancel_left] at hlip
      have hfac_nn : 0 ≤ c * derivWithin μ (Ici 0) s / (μ s * ν s ^ d) :=
        div_nonneg (mul_nonneg hc (hμ.derivWithin_nonneg s))
          (mul_nonneg (hμ.pos hs).le (zero_le_one.trans (hnu_one s hs)))
      exact (hlip.trans (mul_le_mul_of_nonneg_left (hw_bd s hs) hfac_nn)).trans_eq (by ring)
    have hsum : A s (y s) + f s (y s + w s) - derivWithin y (Ici 0) s =
        (A s (y s) + f s (y s) - derivWithin y (Ici 0) s) + (f s (y s + w s) - f s (y s)) := by abel
    rw [hsum]
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

private lemma exists_hyperbolic_fixedPoint {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    {P₁ P₂ P₃ : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {μ ν : ℝ → ℝ} {D lam d c : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (hf : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    (hμ : IsHalfLineMuRate μ) (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hP₁_cont : ContinuousOn P₁ (Ici 0)) (hP₂_cont : ContinuousOn P₂ (Ici 0))
    (hc : 0 ≤ c)
    (hf_lip : ∀ t ≥ 0, ∀ x₁ x₂ : X,
      ‖f t x₁ - f t x₂‖ ≤ c * derivWithin μ (Ici 0) t / (μ t * ν t ^ d) * ‖x₁ - x₂‖)
    (hq : c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1)
    {δ : ℝ} (hδ : 0 < δ) {y : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hy_meas : AEStronglyMeasurable (fun s ↦ derivWithin y (Ici 0) s) (volume.restrict (Ici 0)))
    (hy_pseudo : ∀ t ≥ 0,
      ‖derivWithin y (Ici 0) t - A t (y t) - f t (y t)‖ ≤
        δ * derivWithin μ (Ici 0) t / (μ t * ν t ^ d)) :
    let C := continuousShadowingConst D lam c
    ∃ w : ℝ → X, ContinuousOn w (Ici 0) ∧ (∀ t ≥ 0, P₃ t (w t) = 0) ∧
      (∀ t ≥ 0, ‖w t‖ ≤ C * δ) ∧
      (∀ t ≥ 0, w t = shadowIntOp T P₁ P₂
        (fun s ↦ A s (y s) + f s (y s + w s) - derivWithin y (Ici 0) s) t) := by
  intro C
  have hD := htrich.D_pos; have hlam := htrich.lam_pos
  have hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X := fun t ht ↦ hT.diag ht
  have hC_pos : 0 < C := continuousShadowingConst_pos hD hlam hq
  let g : (ℝ → X) → ℝ → X := fun w s ↦ A s (y s) + f s (y s + w s) - derivWithin y (Ici 0) s
  let overlineT : (ℝ → X) → ℝ → X := fun w ↦ shadowIntOp T P₁ P₂ (g w)
  have hnorm_of_P₃_zero : ∀ {u : X} {t : ℝ}, 0 ≤ t → P₃ t u = 0 →
      ‖u‖ ≤ adaptedTrichotomyNorm T P₁ P₂ P₃ μ lam t u := fun {u t} ht hu0 ↦ by
    simpa only [sub_apply, ContinuousLinearMap.id_apply, hu0, sub_zero] using
      norm_id_sub_P₃_le_adaptedTrichotomyNorm htrich hμ hdiag ht u
  have hg_mb : ∀ {w : ℝ → X} {M : ℝ}, ContinuousOn w (Ici 0) → (∀ s ≥ 0, ‖w s‖ ≤ M) →
      AEStronglyMeasurable (g w) (volume.restrict (Ici 0)) ∧
        ∀ s ≥ 0, ‖g w s‖ ≤ (δ + c * M) * derivWithin μ (Ici 0) s / (μ s * ν s ^ d) :=
    fun hw hwM ↦ defect_meas_and_bound hA hf hμ (fun t ht ↦ htrich.one_le_nu_rpow ht) hc hf_lip
      hy hy_meas hy_pseudo hw hwM
  have hp0 := shadowIntOp_props hA hT htrich hμ hP₁_cont hP₂_cont
    (hg_mb (w := 0) (M := 0) continuousOn_const (fun _ _ ↦ by simp)).1 hδ.le fun s hs ↦ by
      simpa using (hg_mb (w := 0) (M := 0) continuousOn_const (fun _ _ ↦ by simp)).2 s hs
  have hstep_C : 2 * D * lam⁻¹ * δ + (2 * c * D * lam⁻¹) * (C * δ) ≤ C * δ := by
    have hbar : 2 * D * lam⁻¹ * δ ≤ (2 * D + 2 * D * lam⁻¹ + 1) * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ.le
    have hqle : (2 * c * D * lam⁻¹) * (C * δ) ≤
        (c * (2 * D + 1) + 2 * c * D * lam⁻¹) * (C * δ) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC_pos.le hδ.le)
      have : 0 ≤ c * (2 * D + 1) := by positivity
      linarith
    have hC_eq : (2 * D + 2 * D * lam⁻¹ + 1) * δ +
        (c * (2 * D + 1) + 2 * c * D * lam⁻¹) * (C * δ) = C * δ := by
      calc (2 * D + 2 * D * lam⁻¹ + 1) * δ + (c * (2 * D + 1) + 2 * c * D * lam⁻¹) * (C * δ)
          = ((2 * D + 2 * D * lam⁻¹ + 1) + (c * (2 * D + 1) + 2 * c * D * lam⁻¹) * C) * δ := by ring
        _ = C * δ := by rw [shadowing_const_step_eq hq]
    linarith
  have hq₀_lt : 2 * c * D * lam⁻¹ < 1 := by
    have : 0 ≤ c * (2 * D + 1) := by positivity
    linarith
  refine picard_series_fixedPoint (Φ := overlineT) (P₃ := P₃)
    (q₀ := 2 * c * D * lam⁻¹) (a₀ := 2 * D * lam⁻¹ * δ) (M := C * δ)
    (by positivity) hq₀_lt
    (by positivity [hδ.le]) (mul_nonneg hC_pos.le hδ.le) hstep_C
    (fun hw hwM ↦ (shadowIntOp_props hA hT htrich hμ hP₁_cont hP₂_cont (hg_mb hw hwM).1
      (by positivity [hδ.le]) (hg_mb hw hwM).2).2.2.2.2.2.2)
    (fun hw hwM ↦ (shadowIntOp_props hA hT htrich hμ hP₁_cont hP₂_cont (hg_mb hw hwM).1
      (by positivity [hδ.le]) (hg_mb hw hwM).2).2.2.2.1)
    (fun t ht ↦ (hnorm_of_P₃_zero ht (hp0.2.2.2.1 t ht)).trans (hp0.2.2.2.2.1 t ht)) ?_
  intro w₁ w₂ K hw₁ hw₂ hM₁ hM₂ hK_nn hdiff t ht
  have hp₁ := shadowIntOp_props hA hT htrich hμ hP₁_cont hP₂_cont (hg_mb hw₁ hM₁).1
    (by positivity [hδ.le]) (hg_mb hw₁ hM₁).2
  have hp₂ := shadowIntOp_props hA hT htrich hμ hP₁_cont hP₂_cont (hg_mb hw₂ hM₂).1
    (by positivity [hδ.le]) (hg_mb hw₂ hM₂).2
  have heq_sub : overlineT w₁ t - overlineT w₂ t =
      shadowIntOp T P₁ P₂ (fun s ↦ f s (y s + w₁ s) - f s (y s + w₂ s)) t := by
    simp only [overlineT, shadowIntOp]
    have hf_sub : (∫ s in (0 : ℝ)..t, T t s (P₁ s (g w₁ s))) -
        ∫ s in (0 : ℝ)..t, T t s (P₁ s (g w₂ s)) =
        ∫ s in (0 : ℝ)..t, T t s (P₁ s (f s (y s + w₁ s) - f s (y s + w₂ s))) := by
      rw [← intervalIntegral.integral_sub (hp₁.1 t ht) (hp₂.1 t ht)]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        simp only [g, ← map_sub, add_sub_add_left_eq_sub, sub_sub_sub_cancel_right]
    have hb_sub : (∫ s in Ioi t, T t s (P₂ s (g w₁ s))) -
        ∫ s in Ioi t, T t s (P₂ s (g w₂ s)) =
        ∫ s in Ioi t, T t s (P₂ s (f s (y s + w₁ s) - f s (y s + w₂ s))) := by
      rw [← integral_sub (hp₁.2.1 t ht) (hp₂.2.1 t ht)]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        simp only [g, ← map_sub, add_sub_add_left_eq_sub, sub_sub_sub_cancel_right]
    rw [sub_sub_sub_comm, hf_sub, hb_sub]
  have hfd_cont : ContinuousOn (fun s ↦ f s (y s + w₁ s) - f s (y s + w₂ s)) (Ici 0) :=
    (hf.comp (continuousOn_id.prodMk (hy.continuousOn.add hw₁)) fun s hs ↦ ⟨hs, mem_univ _⟩).sub
      (hf.comp (continuousOn_id.prodMk (hy.continuousOn.add hw₂)) fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hfd_bd : ∀ s ≥ 0, ‖f s (y s + w₁ s) - f s (y s + w₂ s)‖ ≤
      (c * K) * derivWithin μ (Ici 0) s / (μ s * ν s ^ d) := fun s hs ↦ by
    have hlip := hf_lip s hs (y s + w₁ s) (y s + w₂ s)
    rw [show y s + w₁ s - (y s + w₂ s) = w₁ s - w₂ s by abel] at hlip
    have hfac_nn : 0 ≤ c * derivWithin μ (Ici 0) s / (μ s * ν s ^ d) :=
      div_nonneg (mul_nonneg hc (hμ.derivWithin_nonneg s))
        (mul_nonneg (hμ.pos hs).le (zero_le_one.trans (htrich.one_le_nu_rpow hs)))
    exact (hlip.trans (mul_le_mul_of_nonneg_left (hdiff s hs) hfac_nn)).trans_eq (by ring)
  have hp_diff := shadowIntOp_props hA hT htrich hμ hP₁_cont hP₂_cont
    (hfd_cont.aestronglyMeasurable measurableSet_Ici) (mul_nonneg hc hK_nn) hfd_bd
  refine (hnorm_of_P₃_zero ht (by rw [map_sub, hp₁.2.2.2.1 t ht, hp₂.2.2.2.1 t ht, sub_zero])).trans
    ?_
  rw [heq_sub]
  exact (hp_diff.2.2.2.2.1 t ht).trans_eq (by ring)

private lemma derivWithin_evol_snd_apply {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    {y : ℝ → X} (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (hy : DifferentiableOn ℝ y (Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun σ ↦ T 0 σ (y σ)) (T 0 s (derivWithin y (Ici 0) s - A s (y s)))
      (Ici 0) s := by
  refine ((hT.hasDerivWithinAt_snd hA le_rfl hs).clm_apply (hy s hs).hasDerivWithinAt).congr_deriv
    ?_
  simp only [neg_apply, ContinuousLinearMap.comp_apply, map_sub]; abel

private lemma hasDerivWithinAt_central_apply {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    {P₁ P₂ P₃ : ℝ → X →L[ℝ] X} {μ ν : ℝ → ℝ} {D lam d : ℝ} {y : ℝ → X}
    (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hy : DifferentiableOn ℝ y (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ P₃ τ (y τ))
      (A t (P₃ t (y t)) - P₃ t (A t (y t)) + P₃ t (derivWithin y (Ici 0) t)) (Ici 0) t := by
  have heq_u₁ : EqOn (fun τ ↦ P₃ τ (y τ)) (fun τ ↦ T τ 0 (P₃ 0 (T 0 τ (y τ)))) (Ici 0) :=
    fun τ hτ ↦ by
      dsimp only
      have hc := DFunLike.congr_fun (htrich.comm₃ hτ le_rfl) (T 0 τ (y τ))
      simp only [ContinuousLinearMap.comp_apply] at hc
      rw [hc, hT.comp_symm_apply hA hτ le_rfl]
  have hd_inner : HasDerivWithinAt (fun τ ↦ P₃ 0 (T 0 τ (y τ)))
      (P₃ 0 (T 0 t (derivWithin y (Ici 0) t - A t (y t)))) (Ici 0) t :=
    (P₃ 0).hasFDerivAt.comp_hasDerivWithinAt t (derivWithin_evol_snd_apply hA hT hy ht)
  refine (((hT.hasDerivWithinAt_fst ht le_rfl).clm_apply hd_inner).congr_of_mem heq_u₁
    ht).congr_deriv ?_
  have hc1 := DFunLike.congr_fun (htrich.comm₃ ht le_rfl) (T 0 t (y t))
  have hc2 := DFunLike.congr_fun (htrich.comm₃ ht le_rfl)
    (T 0 t (derivWithin y (Ici 0) t - A t (y t)))
  simp only [ContinuousLinearMap.comp_apply] at hc1 hc2 ⊢
  rw [hc1, hc2, hT.comp_symm_apply hA ht le_rfl, hT.comp_symm_apply hA ht le_rfl, map_sub]; abel

private lemma hasDerivWithinAt_hyperbolic_sum {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    {P₁ P₂ P₃ : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {μ ν : ℝ → ℝ} {D lam d α : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (hf : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    (hμ : IsHalfLineMuRate μ) (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hP₁_cont : ContinuousOn P₁ (Ici 0)) (hP₂_cont : ContinuousOn P₂ (Ici 0))
    {y w : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0)) (hw_cont : ContinuousOn w (Ici 0))
    (hgw_meas : AEStronglyMeasurable
      (fun s ↦ A s (y s) + f s (y s + w s) - derivWithin y (Ici 0) s) (volume.restrict (Ici 0)))
    (hα : 0 ≤ α)
    (hgw_bd : ∀ s ≥ 0, ‖A s (y s) + f s (y s + w s) - derivWithin y (Ici 0) s‖ ≤
      α * derivWithin μ (Ici 0) s / (μ s * ν s ^ d))
    (hw_fp : ∀ t ≥ 0, w t = shadowIntOp T P₁ P₂
      (fun s ↦ A s (y s) + f s (y s + w s) - derivWithin y (Ici 0) s) t) :
    ∀ t ≥ 0, HasDerivWithinAt (fun τ ↦ (P₁ τ + P₂ τ) (y τ) + w τ)
      (A t ((P₁ t + P₂ t) (y t) + w t) + (P₁ t + P₂ t) (f t (y t + w t))) (Ici 0) t := by
  let gw : ℝ → X := fun s ↦ A s (y s) + f s (y s + w s) - derivWithin y (Ici 0) s
  have hpw := shadowIntOp_props hA hT htrich hμ hP₁_cont hP₂_cont hgw_meas hα hgw_bd
  let F₁ : ℝ → X := fun s ↦ T 0 s (P₁ s (gw s))
  let F₂ : ℝ → X := fun s ↦ T 0 s (P₂ s (gw s))
  let Gf : ℝ → X := fun s ↦ T 0 s ((P₁ s + P₂ s) (f s (y s + w s)))
  have hGf_cont : ContinuousOn Gf (Ici 0) :=
    (hT.continuousOn_snd hA le_rfl).clm_apply ((hP₁_cont.add hP₂_cont).clm_apply
      (hf.comp (continuousOn_id.prodMk (hy.continuousOn.add hw_cont)) fun s hs ↦ ⟨hs, mem_univ _⟩))
  let ξ₀ : X := (P₁ 0 + P₂ 0) (y 0) - ∫ s in Ioi 0, F₂ s
  have hv_eq : ∀ t ≥ 0, (P₁ t + P₂ t) (y t) + w t = T t 0 (ξ₀ + ∫ s in (0 : ℝ)..t, Gf s) :=
    fun t ht ↦ by
      let Gy : ℝ → X := fun s ↦ T 0 s ((P₁ s + P₂ s) (A s (y s) - derivWithin y (Ici 0) s))
      have hF₁₂_int : IntervalIntegrable (fun s ↦ F₁ s + F₂ s) volume 0 t :=
        (hpw.2.2.1 t ht).add ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
          ((hpw.2.1 0 le_rfl).mono_set Ioc_subset_Ioi_self))
      have hGf_int : IntervalIntegrable Gf volume 0 t :=
        (hGf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
      have hGy_eq : ∀ s, Gy s = (F₁ s + F₂ s) - Gf s := fun s ↦ by
        simp only [Gy, F₁, F₂, Gf, gw, add_apply, map_add, map_sub]; abel
      have hGy_int : IntervalIntegrable Gy volume 0 t :=
        (hF₁₂_int.sub hGf_int).congr fun s _ ↦ (hGy_eq s).symm
      let Φ : ℝ → X := fun s ↦ -((P₁ 0 + P₂ 0) (T 0 s (y s)))
      have hΦ_cont : ContinuousOn Φ (Icc 0 t) :=
        (((P₁ 0 + P₂ 0).continuous.comp_continuousOn
          ((hT.continuousOn_snd hA le_rfl).clm_apply hy.continuousOn)).neg).mono
          Icc_subset_Ici_self
      have hΦ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt Φ (Gy s) s := fun s hs ↦ by
        have hs0 : 0 ≤ s := hs.1.le
        refine (((-(P₁ 0 + P₂ 0)).hasFDerivAt.comp_hasDerivWithinAt s
          (derivWithin_evol_snd_apply hA hT hy hs0)).hasDerivAt (Ici_mem_nhds hs.1)).congr_deriv ?_
        have hc1 := DFunLike.congr_fun (htrich.comm₁ le_rfl hs0)
          (derivWithin y (Ici 0) s - A s (y s))
        have hc2 := DFunLike.congr_fun (htrich.comm₂ le_rfl hs0)
          (derivWithin y (Ici 0) s - A s (y s))
        simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply, Gy] at hc1 hc2 ⊢
        rw [← hc1, ← hc2, ← map_add, ← map_neg]; congr 1
        rw [neg_add, ← map_neg, ← map_neg, neg_sub]
      have hGy_val : ∫ s in (0 : ℝ)..t, Gy s =
          (P₁ 0 + P₂ 0) (y 0) - (P₁ 0 + P₂ 0) (T 0 t (y t)) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hΦ_cont hΦ_deriv hGy_int]
        simp only [Φ, hT.diag_apply le_rfl]; abel
      have hF₁₂_val : ∫ s in (0 : ℝ)..t, F₁ s + F₂ s =
          ((P₁ 0 + P₂ 0) (y 0) - (P₁ 0 + P₂ 0) (T 0 t (y t))) + ∫ s in (0 : ℝ)..t, Gf s := by
        have hcongr : ∫ s in (0 : ℝ)..t, Gy s + Gf s = ∫ s in (0 : ℝ)..t, F₁ s + F₂ s :=
          intervalIntegral.integral_congr fun s _ ↦ by rw [hGy_eq s, sub_add_cancel]
        rw [← hcongr, intervalIntegral.integral_add hGy_int hGf_int, hGy_val]
      have hT_cancel : T t 0 ((P₁ 0 + P₂ 0) (T 0 t (y t))) = (P₁ t + P₂ t) (y t) := by
        have hc1 := DFunLike.congr_fun (htrich.comm₁ ht le_rfl) (T 0 t (y t))
        have hc2 := DFunLike.congr_fun (htrich.comm₂ ht le_rfl) (T 0 t (y t))
        simp only [add_apply, ContinuousLinearMap.comp_apply, map_add] at hc1 hc2 ⊢
        rw [hc1, hc2, hT.comp_symm_apply hA ht le_rfl]
      rw [hw_fp t ht, hpw.2.2.2.2.2.1 t ht, hF₁₂_val]
      rw [show ((P₁ 0 + P₂ 0) (y 0) - (P₁ 0 + P₂ 0) (T 0 t (y t)) + ∫ s in (0 : ℝ)..t, Gf s) -
          ∫ s in Ioi 0, F₂ s =
          (ξ₀ + ∫ s in (0 : ℝ)..t, Gf s) - (P₁ 0 + P₂ 0) (T 0 t (y t)) by simp only [ξ₀]; abel]
      rw [map_sub, hT_cancel]; abel
  intro t ht
  have hI_deriv : HasDerivWithinAt (fun τ ↦ ∫ s in (0 : ℝ)..τ, Gf s) (Gf t) (Ici 0) t := by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact intervalIntegral.integral_hasDerivWithinAt_right
        ((hGf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc le_rfl)
        ((hGf_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ici 0).filter_mono
          (nhdsWithin_mono _ Ioi_subset_Ici_self))
        ((hGf_cont 0 le_rfl).mono Ioi_subset_Ici_self)
    · exact (intervalIntegral.integral_hasDerivAt_right
        ((hGf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
        (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hGf_cont.mono Ioi_subset_Ici_self)
          t ht_pos)
        ((hGf_cont t ht).continuousAt (Ici_mem_nhds ht_pos))).hasDerivWithinAt
  refine (((hT.hasDerivWithinAt_fst ht le_rfl).clm_apply (hI_deriv.const_add ξ₀)).congr_of_mem
    (fun τ hτ ↦ hv_eq τ hτ) ht).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, hv_eq t ht, Gf, hT.comp_symm_apply hA ht le_rfl]

end Helpers

/-! ### 3. Main quasi-shadowing and shadowing theorems -/

section MainTheorems

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Explicit-constant continuous-time quasi-shadowing theorem on `[0, ∞)` with constant
`continuousShadowingConst D lam c`. -/
theorem continuous_quasiShadowing_with_const {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    {P₁ P₂ P₃ : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {μ ν : ℝ → ℝ} {D lam d c : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (hf : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    (hμ : IsHalfLineMuRate μ) (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hc : 0 ≤ c)
    (hf_lip : ∀ t ≥ 0, ∀ x₁ x₂ : X,
      ‖f t x₁ - f t x₂‖ ≤ c * derivWithin μ (Ici 0) t / (μ t * ν t ^ d) * ‖x₁ - x₂‖)
    (hq : c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1)
    {δ : ℝ} (hδ : 0 < δ) {y : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hy_pseudo : ∀ t ≥ 0,
      ‖derivWithin y (Ici 0) t - A t (y t) - f t (y t)‖ ≤
        δ * derivWithin μ (Ici 0) t / (μ t * ν t ^ d)) :
    let C := continuousShadowingConst D lam c
    ∃ x : ℝ → X, DifferentiableOn ℝ x (Ici 0) ∧
      (∀ t ≥ 0, P₃ t (x t - y t) = 0) ∧
      (∀ t ≥ 0, ‖x t - y t‖ ≤ C * δ) ∧
      (∀ t ≥ 0, derivWithin x (Ici 0) t - A t (x t) - f t (x t) ∈
        LinearMap.range (P₃ t : X →ₗ[ℝ] X)) ∧
      (∀ t ≥ 0, ‖derivWithin x (Ici 0) t - A t (x t) - f t (x t)‖ ≤
        C * δ * (2 * D + 1) * ν t ^ d * max 1 (derivWithin μ (Ici 0) t / μ t)) := by
  intro C
  have hD := htrich.D_pos; have hlam := htrich.lam_pos
  have hdiag : ∀ t ≥ 0, T t t = ContinuousLinearMap.id ℝ X := fun t ht ↦ hT.diag ht
  have hC_pos : 0 < C := continuousShadowingConst_pos hD hlam hq
  have hP₁_cont : ContinuousOn P₁ (Ici 0) :=
    continuousOn_proj_of_comm hA hT fun t ht ↦ htrich.comm₁ ht le_rfl
  have hP₂_cont : ContinuousOn P₂ (Ici 0) :=
    continuousOn_proj_of_comm hA hT fun t ht ↦ htrich.comm₂ ht le_rfl
  have hy_meas := aestronglyMeasurable_derivWithin_Ici_zero hy
  obtain ⟨w, hw_cont, hw_P₃, hw_bd, hw_fp⟩ := exists_hyperbolic_fixedPoint hA hT hf hμ htrich
    hP₁_cont hP₂_cont hc hf_lip hq hδ hy hy_meas hy_pseudo
  let x : ℝ → X := fun t ↦ y t + w t
  let gw : ℝ → X := fun s ↦ A s (y s) + f s (x s) - derivWithin y (Ici 0) s
  obtain ⟨hgw_meas, hgw_bd⟩ := defect_meas_and_bound hA hf hμ (fun t ht ↦ htrich.one_le_nu_rpow ht)
    hc hf_lip hy hy_meas hy_pseudo hw_cont hw_bd
  have hderiv_v := hasDerivWithinAt_hyperbolic_sum hA hT hf hμ htrich hP₁_cont hP₂_cont hy
    hw_cont hgw_meas (by positivity [hδ.le]) hgw_bd hw_fp
  have hderiv_x : ∀ t ≥ 0, HasDerivWithinAt x
      (A t (x t) + f t (x t) - P₃ t (gw t)) (Ici 0) t := fun t ht ↦ by
    have hx_split : EqOn x (fun τ ↦ P₃ τ (y τ) + ((P₁ τ + P₂ τ) (y τ) + w τ)) (Ici 0) :=
      fun τ hτ ↦ by
        dsimp only [x]
        have hs := DFunLike.congr_fun (htrich.sum_proj hτ) (y τ)
        simp only [add_apply, ContinuousLinearMap.id_apply] at hs
        rw [← add_assoc, add_comm (P₃ τ (y τ))]
        conv_rhs => rw [add_apply, hs]
    refine (((hasDerivWithinAt_central_apply hA hT htrich hy ht).add (hderiv_v t ht)).congr_of_mem
      hx_split ht).congr_deriv ?_
    have hsum_y : P₃ t (y t) + ((P₁ t + P₂ t) (y t) + w t) = x t := (hx_split ht).symm
    have hP12_f : (P₁ t + P₂ t) (f t (x t)) = f t (x t) - P₃ t (f t (x t)) := by
      rw [htrich.P₁_add_P₂_eq_id_sub_P₃ ht, sub_apply, ContinuousLinearMap.id_apply]
    calc A t (P₃ t (y t)) - P₃ t (A t (y t)) + P₃ t (derivWithin y (Ici 0) t) +
          (A t ((P₁ t + P₂ t) (y t) + w t) + (P₁ t + P₂ t) (f t (x t)))
        = (A t (P₃ t (y t)) + A t ((P₁ t + P₂ t) (y t) + w t)) + (P₁ t + P₂ t) (f t (x t)) -
            P₃ t (A t (y t)) + P₃ t (derivWithin y (Ici 0) t) := by abel
      _ = A t (P₃ t (y t) + ((P₁ t + P₂ t) (y t) + w t)) + (f t (x t) - P₃ t (f t (x t))) -
            P₃ t (A t (y t)) + P₃ t (derivWithin y (Ici 0) t) := by rw [← map_add, hP12_f]
      _ = A t (x t) + f t (x t) - P₃ t (gw t) := by
            rw [hsum_y]; simp only [gw, map_sub, map_add]; abel
  have hx_diff : DifferentiableOn ℝ x (Ici 0) := fun t ht ↦ (hderiv_x t ht).differentiableWithinAt
  have hx_deriv : ∀ t ≥ 0, derivWithin x (Ici 0) t = A t (x t) + f t (x t) - P₃ t (gw t) :=
    fun t ht ↦ (hderiv_x t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have h1_cC : 1 + c * C ≤ C := one_add_mul_continuousShadowingConst_le hD hlam hc hq
  refine ⟨x, hx_diff, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [x, add_sub_cancel_left] using hw_P₃ t ht
  · simpa only [x, add_sub_cancel_left] using hw_bd t ht
  · refine ⟨-gw t, ?_⟩
    change P₃ t (-gw t) = derivWithin x (Ici 0) t - A t (x t) - f t (x t)
    rw [hx_deriv t ht, map_neg]; abel
  · rw [hx_deriv t ht, show A t (x t) + f t (x t) - P₃ t (gw t) - A t (x t) - f t (x t) =
        -P₃ t (gw t) by abel, norm_neg]
    have hnu : 0 < ν t ^ d := zero_lt_one.trans_le (htrich.one_le_nu_rpow ht)
    have hμt : 0 < μ t := hμ.pos ht
    have hrat_nn : 0 ≤ derivWithin μ (Ici 0) t / μ t :=
      div_nonneg (hμ.derivWithin_nonneg t) hμt.le
    calc ‖P₃ t (gw t)‖
        ≤ (2 * D + 1) * ν t ^ d * ‖gw t‖ := htrich.norm_P₃_apply_le hμ hdiag ht (gw t)
      _ ≤ (2 * D + 1) * ν t ^ d *
            ((δ + c * (C * δ)) * derivWithin μ (Ici 0) t / (μ t * ν t ^ d)) :=
          mul_le_mul_of_nonneg_left (hgw_bd t ht) (by positivity [hnu.le])
      _ = (1 + c * C) * δ * (2 * D + 1) * (derivWithin μ (Ici 0) t / μ t) := by
          field_simp [hnu.ne', hμt.ne']
      _ ≤ C * δ * (2 * D + 1) * (derivWithin μ (Ici 0) t / μ t) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1_cC hδ.le) (by linarith))
            hrat_nn
      _ ≤ C * δ * (2 * D + 1) * (1 * max 1 (derivWithin μ (Ici 0) t / μ t)) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _)
            (mul_nonneg (mul_nonneg hC_pos.le hδ.le) (by linarith))
      _ ≤ C * δ * (2 * D + 1) * (ν t ^ d * max 1 (derivWithin μ (Ici 0) t / μ t)) := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (mul_nonneg hC_pos.le hδ.le) (by linarith))
          exact mul_le_mul_of_nonneg_right (htrich.one_le_nu_rpow ht)
            (le_max_of_le_left zero_le_one)
      _ = C * δ * (2 * D + 1) * ν t ^ d * max 1 (derivWithin μ (Ici 0) t / μ t) := by ring

/-- Continuous-time nonautonomous quasi-shadowing theorem on `[0, ∞)`: under the contraction
condition `c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1`, there exists `C > 0` such that every
`δ`-pseudo-trajectory `y` admits a differentiable curve `x` within `C * δ` agreeing with `y` in
the central projection, whose defect from solving `x' = A(t) x + f(t, x)` lies in `Im P₃(t)` and
satisfies the central-defect estimate. -/
theorem continuous_quasiShadowing {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    {P₁ P₂ P₃ : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {μ ν : ℝ → ℝ} {D lam d c : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (hf : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    (hμ : IsHalfLineMuRate μ) (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hc : 0 ≤ c)
    (hf_lip : ∀ t ≥ 0, ∀ x₁ x₂ : X,
      ‖f t x₁ - f t x₂‖ ≤ c * derivWithin μ (Ici 0) t / (μ t * ν t ^ d) * ‖x₁ - x₂‖)
    (hq : c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1) :
    ∃ C > 0, ∀ δ > 0, ∀ y : ℝ → X, DifferentiableOn ℝ y (Ici 0) →
      (∀ t ≥ 0, ‖derivWithin y (Ici 0) t - A t (y t) - f t (y t)‖ ≤
        δ * derivWithin μ (Ici 0) t / (μ t * ν t ^ d)) →
      ∃ x : ℝ → X, DifferentiableOn ℝ x (Ici 0) ∧
        (∀ t ≥ 0, P₃ t (x t - y t) = 0) ∧
        (∀ t ≥ 0, ‖x t - y t‖ ≤ C * δ) ∧
        (∀ t ≥ 0, derivWithin x (Ici 0) t - A t (x t) - f t (x t) ∈
          LinearMap.range (P₃ t : X →ₗ[ℝ] X)) ∧
        (∀ t ≥ 0, ‖derivWithin x (Ici 0) t - A t (x t) - f t (x t)‖ ≤
          C * δ * (2 * D + 1) * ν t ^ d * max 1 (derivWithin μ (Ici 0) t / μ t)) :=
  ⟨continuousShadowingConst D lam c,
    continuousShadowingConst_pos htrich.D_pos htrich.lam_pos hq,
    fun _ hδ _ hy hy_pseudo ↦
      continuous_quasiShadowing_with_const hA hT hf hμ htrich hc hf_lip hq hδ hy hy_pseudo⟩

/-- Continuous-time nonautonomous shadowing corollary when the central direction vanishes
(`P₃(t) = 0` for all `t ≥ 0`): every `δ`-pseudo-trajectory `y` is shadowed within `C * δ` by an
exact solution `x` of `x' = A(t) x + f(t, x)` on `[0, ∞)`. -/
theorem continuous_shadowing {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    {P₁ P₂ P₃ : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {μ ν : ℝ → ℝ} {D lam d c : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (hf : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ))
    (hμ : IsHalfLineMuRate μ) (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hP₃ : ∀ t ≥ 0, P₃ t = 0) (hc : 0 ≤ c)
    (hf_lip : ∀ t ≥ 0, ∀ x₁ x₂ : X,
      ‖f t x₁ - f t x₂‖ ≤ c * derivWithin μ (Ici 0) t / (μ t * ν t ^ d) * ‖x₁ - x₂‖)
    (hq : c * (2 * D + 1) + 2 * c * D * lam⁻¹ < 1) :
    ∃ C > 0, ∀ δ > 0, ∀ y : ℝ → X, DifferentiableOn ℝ y (Ici 0) →
      (∀ t ≥ 0, ‖derivWithin y (Ici 0) t - A t (y t) - f t (y t)‖ ≤
        δ * derivWithin μ (Ici 0) t / (μ t * ν t ^ d)) →
      ∃ x : ℝ → X, DifferentiableOn ℝ x (Ici 0) ∧
        (∀ t ≥ 0, derivWithin x (Ici 0) t = A t (x t) + f t (x t)) ∧
        (∀ t ≥ 0, ‖x t - y t‖ ≤ C * δ) := by
  obtain ⟨C, hC_pos, hqs⟩ :=
    continuous_quasiShadowing hA hT hf hμ htrich hc hf_lip hq
  refine ⟨C, hC_pos, fun δ hδ y hy hy_pseudo ↦ ?_⟩
  obtain ⟨x, hx_diff, -, hx_bd, hx_range, -⟩ := hqs δ hδ y hy hy_pseudo
  refine ⟨x, hx_diff, fun t ht ↦ ?_, hx_bd⟩
  obtain ⟨v, hv⟩ := hx_range t ht
  have hv0 : P₃ t v = 0 := by rw [hP₃ t ht, zero_apply]
  have hzero : derivWithin x (Ici 0) t - A t (x t) - f t (x t) = 0 := by
    have : (P₃ t : X →ₗ[ℝ] X) v = P₃ t v := rfl
    rw [← hv, this, hv0]
  rw [sub_sub, sub_eq_zero] at hzero
  exact hzero

/-- Continuous-time nonautonomous linear shadowing corollary (`f = 0`, `P₃ = 0`): every
`δ`-pseudo-trajectory `y` of `x' = A(t) x` is shadowed within `C * δ` by an exact solution `x` on
`[0, ∞)`. -/
theorem continuous_linear_shadowing {A : ℝ → X →L[ℝ] X} {T : ℝ → ℝ → X →L[ℝ] X}
    {P₁ P₂ P₃ : ℝ → X →L[ℝ] X} {μ ν : ℝ → ℝ} {D lam d : ℝ}
    (hA : ContinuousOn A (Ici 0)) (hT : IsHalfLineODEEvol A T)
    (hμ : IsHalfLineMuRate μ) (htrich : HasHalfLineTrichotomyWith T P₁ P₂ P₃ μ ν D lam d)
    (hP₃ : ∀ t ≥ 0, P₃ t = 0) :
    ∃ C > 0, ∀ δ > 0, ∀ y : ℝ → X, DifferentiableOn ℝ y (Ici 0) →
      (∀ t ≥ 0, ‖derivWithin y (Ici 0) t - A t (y t)‖ ≤
        δ * derivWithin μ (Ici 0) t / (μ t * ν t ^ d)) →
      ∃ x : ℝ → X, DifferentiableOn ℝ x (Ici 0) ∧
        (∀ t ≥ 0, derivWithin x (Ici 0) t = A t (x t)) ∧
        (∀ t ≥ 0, ‖x t - y t‖ ≤ C * δ) := by
  obtain ⟨C, hC_pos, hshad⟩ := continuous_shadowing (f := fun _ _ ↦ (0 : X)) (c := 0)
    hA hT continuousOn_const hμ htrich hP₃ le_rfl (fun _ _ _ _ ↦ by simp) (by norm_num)
  refine ⟨C, hC_pos, fun δ hδ y hy hy_pseudo ↦ ?_⟩
  obtain ⟨x, hx_diff, hx_sol, hx_bd⟩ := hshad δ hδ y hy fun t ht ↦ by
    simpa only [sub_zero] using hy_pseudo t ht
  exact ⟨x, hx_diff, fun t ht ↦ by simpa only [add_zero] using hx_sol t ht, hx_bd⟩

end MainTheorems

/-! ### 4. Non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness instantiating `continuous_quasiShadowing` on the nontrivial three-way
trichotomy on `ℝ × ℝ × ℝ` (with `P₁ 0 ≠ 0`, `P₂ 0 ≠ 0`, `P₃ 0 ≠ 0`) and nonlinear term
`f(t, (x₁, x₂, x₃)) = ((1/8) * sin x₁, 0, 0)`. -/
private theorem threeWay_quasiShadowing_witness :
    ∃ (A : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ))
      (P₁ P₂ P₃ : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ))
      (C : ℝ) (y x : ℝ → ℝ × ℝ × ℝ),
      P₁ 0 ≠ 0 ∧ P₂ 0 ≠ 0 ∧ P₃ 0 ≠ 0 ∧ y ≠ 0 ∧ 0 < C ∧ DifferentiableOn ℝ x (Ici 0) ∧
      (∀ t ≥ 0, P₃ t (x t - y t) = 0) ∧
      (∀ t ≥ 0, ‖x t - y t‖ ≤ C * 1) ∧
      (∀ t ≥ 0, derivWithin x (Ici 0) t - A t (x t) -
          ((1 / 8 : ℝ) * Real.sin (x t).1, (0 : ℝ), (0 : ℝ)) ∈
        LinearMap.range (P₃ t : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ))) ∧
      (∀ t ≥ 0, ‖derivWithin x (Ici 0) t - A t (x t) -
          ((1 / 8 : ℝ) * Real.sin (x t).1, (0 : ℝ), (0 : ℝ))‖ ≤
        C * 1 * (2 * 1 + 1) * (1 : ℝ) ^ (0 : ℝ) *
          max 1 (derivWithin Real.exp (Ici 0) t / Real.exp t)) := by
  obtain ⟨A, T, P₁, P₂, P₃, hA, hT, htrich, hP₁, hP₂, hP₃⟩ := exists_threeWay_halfLineTrichotomy
  let f : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) :=
    fun _ v ↦ ((1 / 8 : ℝ) * Real.sin v.1, 0, 0)
  have hf_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ × ℝ) ↦ f p.1 p.2) (Ici 0 ×ˢ univ) :=
    ((continuous_const.mul (Real.continuous_sin.comp
      (_root_.continuous_fst.comp _root_.continuous_snd))).prodMk
      (continuous_const.prodMk continuous_const)).continuousOn
  have hderiv_exp : ∀ t ≥ 0, derivWithin Real.exp (Ici 0) t = Real.exp t := fun t ht ↦
    (Real.hasDerivAt_exp t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hf_lip : ∀ t ≥ 0, ∀ v₁ v₂ : ℝ × ℝ × ℝ,
      ‖f t v₁ - f t v₂‖ ≤
        (1 / 8 : ℝ) * derivWithin Real.exp (Ici 0) t / (Real.exp t * (1 : ℝ) ^ (0 : ℝ)) *
          ‖v₁ - v₂‖ := fun t ht v₁ v₂ ↦ by
    rw [hderiv_exp t ht, Real.rpow_zero, mul_one, mul_div_cancel_right₀ _ (Real.exp_pos t).ne']
    have hsub : f t v₁ - f t v₂ = ((1 / 8 : ℝ) * (Real.sin v₁.1 - Real.sin v₂.1), 0, 0) := by
      ext <;> simp [f]; ring
    rw [hsub, Prod.norm_mk, Prod.norm_mk, norm_zero, max_self, max_eq_left (norm_nonneg _),
      norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8), Real.norm_eq_abs]
    calc (1 / 8 : ℝ) * |Real.sin v₁.1 - Real.sin v₂.1|
        ≤ (1 / 8 : ℝ) * |v₁.1 - v₂.1| :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (by norm_num)
      _ ≤ (1 / 8 : ℝ) * ‖v₁ - v₂‖ := by
          gcongr; exact norm_fst_le (v₁ - v₂)
  obtain ⟨C, hC_pos, hqs⟩ := continuous_quasiShadowing hA hT hf_cont isHalfLineMuRate_exp htrich
    (c := 1 / 8) (by norm_num) hf_lip (by norm_num)
  have hv_ex : ∃ v : ℝ × ℝ × ℝ, P₃ 0 v ≠ 0 := by
    by_contra h
    push Not at h
    exact hP₃ (ContinuousLinearMap.ext h)
  obtain ⟨v, hv⟩ := hv_ex
  let y : ℝ → ℝ × ℝ × ℝ := fun t ↦ T t 0 v
  have hy_deriv : ∀ t ≥ 0, HasDerivWithinAt y (A t (y t)) (Ici 0) t := fun t ht ↦
    hT.hasDerivWithinAt_apply ht le_rfl v
  have hy_diff : DifferentiableOn ℝ y (Ici 0) := fun t ht ↦
    (hy_deriv t ht).differentiableWithinAt
  have hy_pseudo : ∀ t ≥ 0,
      ‖derivWithin y (Ici 0) t - A t (y t) - f t (y t)‖ ≤
        (1 : ℝ) * derivWithin Real.exp (Ici 0) t / (Real.exp t * (1 : ℝ) ^ (0 : ℝ)) :=
    fun t ht ↦ by
      rw [hderiv_exp t ht, Real.rpow_zero, mul_one, mul_div_cancel_right₀ _ (Real.exp_pos t).ne',
        (hy_deriv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht), sub_self, zero_sub, norm_neg]
      have hfn : f t (y t) = ((1 / 8 : ℝ) * Real.sin (y t).1, 0, 0) := rfl
      rw [hfn, Prod.norm_mk, Prod.norm_mk, norm_zero, max_self, max_eq_left (norm_nonneg _),
        norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8), Real.norm_eq_abs]
      calc (1 / 8 : ℝ) * |Real.sin (y t).1|
          ≤ (1 / 8 : ℝ) * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by norm_num)
        _ ≤ 1 := by norm_num
  obtain ⟨x, hx_diff, hx_P₃, hx_bd, hx_range, hx_est⟩ :=
    hqs 1 zero_lt_one y hy_diff hy_pseudo
  refine ⟨A, P₁, P₂, P₃, C, y, x, hP₁, hP₂, hP₃, ?_, hC_pos, hx_diff, hx_P₃, hx_bd, ?_, ?_⟩
  · intro h0
    have hy0 : y 0 = v := hT.diag_apply le_rfl v
    have h00 : y 0 = 0 := congrFun h0 0
    rw [← hy0, h00, map_zero] at hv
    exact hv rfl
  · intro t ht
    simpa [f] using hx_range t ht
  · intro t ht
    simpa [f] using hx_est t ht

/-- Non-vacuity witness instantiating `continuous_shadowing` on `Dynamics.expContractionEvol`
with `P₃ = 0` and linear perturbation `f(t, x) = (1/8) • x` on any Banach space `X`. -/
private theorem expContraction_shadowing_witness {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (v : X) :
    ∃ C > 0, ∃ x : ℝ → X, DifferentiableOn ℝ x (Ici 0) ∧
      (∀ t ≥ 0, derivWithin x (Ici 0) t =
        (-ContinuousLinearMap.id ℝ X) (x t) + (1 / 8 : ℝ) • x t) ∧
      (∀ t ≥ 0, ‖x t - v‖ ≤ C * (‖v‖ + 1)) := by
  let A : ℝ → X →L[ℝ] X := fun _ ↦ -ContinuousLinearMap.id ℝ X
  let f : ℝ → X → X := fun _ u ↦ (1 / 8 : ℝ) • u
  have hf_cont : ContinuousOn (fun p : ℝ × X ↦ f p.1 p.2) (Ici 0 ×ˢ univ) :=
    (continuous_const.smul continuous_snd).continuousOn
  have hderiv_exp : ∀ t ≥ 0, derivWithin Real.exp (Ici 0) t = Real.exp t := fun t ht ↦
    (Real.hasDerivAt_exp t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hf_lip : ∀ t ≥ 0, ∀ u₁ u₂ : X,
      ‖f t u₁ - f t u₂‖ ≤
        (1 / 8 : ℝ) * derivWithin Real.exp (Ici 0) t / (Real.exp t * (1 : ℝ) ^ (0 : ℝ)) *
          ‖u₁ - u₂‖ := fun t ht u₁ u₂ ↦ by
    rw [hderiv_exp t ht, Real.rpow_zero, mul_one, mul_div_cancel_right₀ _ (Real.exp_pos t).ne']
    simp only [f, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    rfl
  obtain ⟨C, hC_pos, hshad⟩ := continuous_shadowing continuousOn_const
    (isHalfLineODEEvol_expContraction (X := X)) hf_cont isHalfLineMuRate_exp
    (hasHalfLineTrichotomyWith_expContraction (X := X)) (fun _ _ ↦ rfl) (c := 1 / 8)
    (by norm_num) hf_lip (by norm_num)
  have hy_pseudo : ∀ t ≥ 0,
      ‖derivWithin (fun _ : ℝ ↦ v) (Ici 0) t - A t v - f t v‖ ≤
        (‖v‖ + 1) * derivWithin Real.exp (Ici 0) t / (Real.exp t * (1 : ℝ) ^ (0 : ℝ)) :=
    fun t ht ↦ by
      rw [hderiv_exp t ht, Real.rpow_zero, mul_one, mul_div_cancel_right₀ _ (Real.exp_pos t).ne',
        (hasDerivWithinAt_const t (Ici 0) v).derivWithin (uniqueDiffOn_Ici 0 t ht)]
      have heq : (0 : X) - A t v - f t v = (7 / 8 : ℝ) • v := by
        simp only [A, f, neg_apply, ContinuousLinearMap.id_apply]
        module
      rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 8)]
      nlinarith [norm_nonneg v]
  obtain ⟨x, hx_diff, hx_sol, hx_bd⟩ := hshad (‖v‖ + 1) (by positivity) (fun _ ↦ v)
    (differentiableOn_const v) hy_pseudo
  exact ⟨C, hC_pos, x, hx_diff, hx_sol, hx_bd⟩

end Witnesses

end Papers.arxiv_2012_06797
