module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. Grzesik, "How $Not$ to Compute a
   Fourier Transform", arXiv:2001.11987 (v1), https://arxiv.org/abs/2001.11987. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Papers.arxiv_2001_11987.Defs
public import Papers.arxiv_2001_11987.GreensFunctionFourier

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier

/-!
# Section 4 (Parts 3–4): 1D Uniqueness, Explicit Green's Transform, and Recovery of Eq. (1)

Formalization of Parts 3–4 of Section 4 (Equations (23)–(24)) of *How Not to Compute a Fourier
Transform* (`arXiv:2001.11987v1`), establishing:

1. **1D Distributional Uniqueness and Explicit Formula (Eq. (23))**:
   for `Im s < 0`, `eq_zero_of_laplacian_add_sq_eq_zero` proves uniqueness in `𝓢'(ℝ, ℂ)` via
   Fourier multipliers, yielding `helmholtzGreen1DFourier k w y = helmholtzGreen1DExplicit k w y`
   everywhere on `ℝ`.
2. **Evaluation at `y = 0` and Recovery of Eq. (1) (Eq. (24))**:
   `helmholtzGreen1DFourier k w 0 = (I / 2) * L(k, w)`, so `-2 i G̃(w, 0) = L(k, w) = (s(k, w))⁻¹`.

## Source correspondence

* `arXiv:2001.11987v1`, Section 4, Equations (23)–(24).
-/

public section

noncomputable section

open Complex Filter Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Real RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2001_11987

/-! ### Part 3: Explicit Solution, Distributional Uniqueness, and Eq. (23) -/

/-- Explicit 1D Fourier transform of the 2D Helmholtz Green's function (Eq. (23)):
`G̃_explicit(k, w, y) = (i / (2 √(k^2 - w^2))) exp (-i √(k^2 - w^2) |y|)`. -/
@[expose] def helmholtzGreen1DExplicit (k w : ℂ) (y : ℝ) : ℂ :=
  (Complex.I / (2 * branchSqrtSubSq k w)) *
    Complex.exp (-Complex.I * branchSqrtSubSq k w * ((|y| : ℝ) : ℂ))

/-- Unfolding formula for `helmholtzGreen1DExplicit`. -/
theorem helmholtzGreen1DExplicit_def (k w : ℂ) (y : ℝ) :
    helmholtzGreen1DExplicit k w y =
      (Complex.I / (2 * branchSqrtSubSq k w)) *
        Complex.exp (-Complex.I * branchSqrtSubSq k w * ((|y| : ℝ) : ℂ)) :=
  rfl

private lemma continuous_helmholtzGreen1DExplicit (k w : ℂ) :
    Continuous (helmholtzGreen1DExplicit k w) := by
  rw [show helmholtzGreen1DExplicit k w = fun y : ℝ ↦ (Complex.I / (2 * branchSqrtSubSq k w)) *
      Complex.exp (-Complex.I * branchSqrtSubSq k w * ((|y| : ℝ) : ℂ)) from
    funext (helmholtzGreen1DExplicit_def k w)]
  fun_prop

private lemma exists_norm_helmholtzGreen1DExplicit_le {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) :
    ∃ C ≥ 0, ∀ y : ℝ, ‖helmholtzGreen1DExplicit k w y‖ ≤ C := by
  let s : ℂ := branchSqrtSubSq k w
  have hs_im : s.im < 0 := branchSqrtSubSq_im_neg_of_stripDomain hk hw
  refine ⟨‖Complex.I / (2 * s)‖, norm_nonneg _, fun y ↦ ?_⟩
  rw [helmholtzGreen1DExplicit_def, norm_mul, Complex.norm_exp]
  have hre : (-Complex.I * s * ((|y| : ℝ) : ℂ)).re = s.im * |y| := by simp
  have hexp : Real.exp (-Complex.I * s * ((|y| : ℝ) : ℂ)).re ≤ 1 := by
    rw [hre, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hs_im.le (abs_nonneg y)
  exact mul_le_of_le_one_right (norm_nonneg _) hexp

private def explicitBoundedContinuousToTempered (f : ℝ → ℂ) (hf_cont : Continuous f) (C : ℝ)
    (hC0 : 0 ≤ C) (hf_bd : ∀ y : ℝ, ‖f y‖ ≤ C) : 𝓢'(ℝ, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ ℂ <|
    SchwartzMap.mkCLMtoNormedSpace
      (fun ψ : 𝓢(ℝ, ℂ) ↦ ∫ y : ℝ, ψ y * f y)
      (fun φ ψ ↦ by
        have hint : ∀ u : 𝓢(ℝ, ℂ), Integrable (fun y : ℝ ↦ u y * f y) := fun u ↦
          ((u.integrable (μ := volume)).norm.const_mul C).mono'
            (u.continuous.mul hf_cont).aestronglyMeasurable
            (.of_forall fun y ↦ by
              rw [norm_mul, mul_comm C]
              exact mul_le_mul_of_nonneg_left (hf_bd y) (norm_nonneg _))
        simp_rw [add_apply, add_mul]
        exact integral_add (hint φ) (hint ψ))
      (fun c ψ ↦ by
        simp_rw [smul_apply, smul_eq_mul, mul_assoc]
        exact integral_const_mul c _)
      ⟨{(0, 0), (2, 0)}, 4 * C * ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ),
        mul_nonneg (mul_nonneg (by norm_num) hC0) (integral_nonneg fun _ ↦ by positivity),
        fun ψ ↦ by
          let S : ℝ := (({(0, 0), (2, 0)} : Finset (ℕ × ℕ)).sup
            (schwartzSeminormFamily ℂ ℝ ℂ)) ψ
          have hS0 : ∀ y : ℝ, ‖ψ y‖ ≤ S := fun y ↦ by
            have h := SchwartzMap.le_seminorm ℂ 0 0 ψ y
            rw [norm_iteratedFDeriv_zero, pow_zero, one_mul] at h
            exact h.trans (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
              (Finset.mem_insert_self (0, 0) {(2, 0)})) ψ)
          have hS2 : ∀ y : ℝ, ‖y‖ ^ 2 * ‖ψ y‖ ≤ S := fun y ↦ by
            have h := SchwartzMap.le_seminorm ℂ 2 0 ψ y
            rw [norm_iteratedFDeriv_zero] at h
            exact h.trans (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self (2, 0)))) ψ)
          have hint_pow : Integrable (fun y : ℝ ↦ (1 + ‖y‖) ^ (-2 : ℝ)) :=
            integrable_one_add_norm (E := ℝ) (by rw [Module.finrank_self]; norm_num)
          have hint_lhs : Integrable (fun y : ℝ ↦ ψ y * f y) :=
            ((ψ.integrable (μ := volume)).norm.const_mul C).mono'
              (ψ.continuous.mul hf_cont).aestronglyMeasurable
              (.of_forall fun y ↦ by
                rw [norm_mul, mul_comm C]
                exact mul_le_mul_of_nonneg_left (hf_bd y) (norm_nonneg _))
          have hpt : ∀ y : ℝ, ‖ψ y * f y‖ ≤ (4 * C * S) * (1 + ‖y‖) ^ (-2 : ℝ) := fun y ↦ by
            have h1 : (1 + ‖y‖) ^ 2 * ‖ψ y‖ ≤ 4 * S := by
              have hy : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (‖y‖ - 1)]
              calc (1 + ‖y‖) ^ 2 * ‖ψ y‖ ≤ 2 * (1 + ‖y‖ ^ 2) * ‖ψ y‖ := by gcongr
                _ = 2 * (‖ψ y‖ + ‖y‖ ^ 2 * ‖ψ y‖) := by ring
                _ ≤ 2 * (S + S) := by
                    gcongr
                    · exact hS0 y
                    · exact hS2 y
                _ = 4 * S := by ring
            have hypos : (0 : ℝ) < (1 + ‖y‖) ^ 2 := by positivity
            have hψ_le : ‖ψ y‖ ≤ (4 * S) * (1 + ‖y‖) ^ (-2 : ℝ) := by
              rw [Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ hypos]
              linarith
            rw [norm_mul]
            calc ‖ψ y‖ * ‖f y‖
                ≤ ((4 * S) * (1 + ‖y‖) ^ (-2 : ℝ)) * C :=
                  mul_le_mul hψ_le (hf_bd y) (norm_nonneg _) (by positivity)
              _ = (4 * C * S) * (1 + ‖y‖) ^ (-2 : ℝ) := by ring
          calc ‖∫ y : ℝ, ψ y * f y‖
              ≤ ∫ y : ℝ, ‖ψ y * f y‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ y : ℝ, (4 * C * S) * (1 + ‖y‖) ^ (-2 : ℝ) :=
                integral_mono hint_lhs.norm (hint_pow.const_mul _) hpt
            _ = (4 * C * ∫ y : ℝ, (1 + ‖y‖) ^ (-2 : ℝ)) * S := by
                rw [integral_const_mul]; ring⟩

/-- The explicit 1D Green's solution `helmholtzGreen1DExplicit k w` as a tempered distribution in
`𝓢'(ℝ, ℂ)` when `Im k < 0` and `|Im w| < |Im k|`. -/
def helmholtzGreen1DExplicitTempered {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) : 𝓢'(ℝ, ℂ) :=
  explicitBoundedContinuousToTempered (helmholtzGreen1DExplicit k w)
    (continuous_helmholtzGreen1DExplicit k w)
    (exists_norm_helmholtzGreen1DExplicit_le hk hw).choose
    (exists_norm_helmholtzGreen1DExplicit_le hk hw).choose_spec.1
    (exists_norm_helmholtzGreen1DExplicit_le hk hw).choose_spec.2

/-- Evaluation of `helmholtzGreen1DExplicitTempered hk hw` on a 1D Schwartz test function. -/
@[simp, grind =]
theorem helmholtzGreen1DExplicitTempered_apply {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) (ψ : 𝓢(ℝ, ℂ)) :
    helmholtzGreen1DExplicitTempered hk hw ψ =
      ∫ y : ℝ, ψ y * helmholtzGreen1DExplicit k w y := by
  rfl

private lemma integral_Ioi_laplacian_add_sq_mul_exp {s : ℂ} (hs : s.im < 0) (ψ : 𝓢(ℝ, ℂ)) :
    ∫ y in Ioi (0 : ℝ), (Δ (ψ : ℝ → ℂ) y + s ^ 2 * ψ y) *
        Complex.exp (-Complex.I * s * (y : ℂ)) =
      -(deriv ψ 0 + Complex.I * s * ψ 0) := by
  let E : ℝ → ℂ := fun y ↦ Complex.exp (-Complex.I * s * (y : ℂ))
  have hE_d : ∀ y : ℝ, HasDerivAt E (-Complex.I * s * E y) y := fun y ↦ by
    have h1 := ((hasDerivAt_id' y).ofReal_comp).const_mul (-Complex.I * s)
    exact (h1.cexp).congr_deriv (by dsimp [E]; ring)
  have hE_bd : ∀ y : ℝ, 0 ≤ y → ‖E y‖ ≤ 1 := fun y hy ↦ by
    dsimp [E]
    rw [Complex.norm_exp, show (-Complex.I * s * (y : ℂ)).re = s.im * y by simp,
      Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg hs.le hy
  let K : ℝ → ℂ := fun y ↦ deriv ψ y * E y + Complex.I * s * ψ y * E y
  have hK_cont : ContinuousWithinAt K (Ici 0) 0 := by
    have hcont : Continuous K :=
      (((ψ.smooth ⊤).continuous_deriv (by simp)).mul (by fun_prop : Continuous E)).add
        ((continuous_const.mul ψ.continuous).mul (by fun_prop : Continuous E))
    exact hcont.continuousWithinAt
  have hK_deriv : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivAt K ((Δ (ψ : ℝ → ℂ) y + s ^ 2 * ψ y) * E y) y := fun y _ ↦ by
    have hdψ1 : HasDerivAt ψ (deriv ψ y) y := ψ.hasDerivAt y
    have hdψ2 : HasDerivAt (deriv ψ) (deriv (deriv ψ) y) y := (ψ.derivCLM ℂ ℂ).hasDerivAt y
    have hA := hdψ2.fun_mul (hE_d y)
    have hB := (hdψ1.const_mul (Complex.I * s)).fun_mul (hE_d y)
    refine (hA.fun_add hB).congr_deriv ?_
    rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ', iteratedDeriv_one]
    calc deriv (deriv ψ) y * E y + deriv ψ y * (-Complex.I * s * E y) +
          (Complex.I * s * deriv ψ y * E y +
            Complex.I * s * ψ y * (-Complex.I * s * E y))
        = (deriv (deriv ψ) y - (Complex.I * Complex.I) * s ^ 2 * ψ y) * E y := by ring
      _ = (deriv (deriv ψ) y + s ^ 2 * ψ y) * E y := by rw [Complex.I_mul_I]; ring
  have hK_int : IntegrableOn (fun y : ℝ ↦ (Δ (ψ : ℝ → ℂ) y + s ^ 2 * ψ y) * E y) (Ioi 0) := by
    have hint1 : Integrable (fun y : ℝ ↦ Δ (ψ : ℝ → ℂ) y + s ^ 2 * ψ y) := by
      have h := (Δ ψ + s ^ 2 • ψ).integrable (μ := volume)
      exact h.congr (.of_forall fun y ↦ by simp [SchwartzMap.laplacian_apply, smul_eq_mul])
    have hint1_on : Integrable (fun y : ℝ ↦ Δ (ψ : ℝ → ℂ) y + s ^ 2 * ψ y)
        (volume.restrict (Ioi 0)) := hint1.integrableOn
    refine hint1_on.norm.mono' ?_ ?_
    · exact ((hint1.aestronglyMeasurable.restrict).mul
        (by fun_prop : Continuous E).aestronglyMeasurable.restrict)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hE_bd y hy.le)
  have hK_top : Tendsto K atTop (𝓝 0) := by
    have hψ_top : Tendsto (ψ : ℝ → ℂ) atTop (𝓝 0) :=
      ψ.tendsto_cocompact.mono_left (atTop_le_cocompact)
    have hdψ_top : Tendsto (deriv ψ) atTop (𝓝 0) :=
      (ψ.derivCLM ℂ ℂ).tendsto_cocompact.mono_left (atTop_le_cocompact)
    refine squeeze_zero_norm' (a := fun y : ℝ ↦ ‖deriv ψ y‖ + ‖s‖ * ‖ψ y‖) ?_
      (by simpa using hdψ_top.norm.add (hψ_top.norm.const_mul ‖s‖))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y (hy : 0 ≤ y)
    dsimp only [K]
    calc ‖deriv ψ y * E y + Complex.I * s * ψ y * E y‖
        ≤ ‖deriv ψ y * E y‖ + ‖Complex.I * s * ψ y * E y‖ := norm_add_le _ _
      _ = ‖deriv ψ y‖ * ‖E y‖ + ‖s‖ * ‖ψ y‖ * ‖E y‖ := by
          simp [Complex.norm_I]
      _ ≤ ‖deriv ψ y‖ * 1 + ‖s‖ * ‖ψ y‖ * 1 := by
          gcongr
          · exact hE_bd y hy
          · exact hE_bd y hy
      _ = ‖deriv ψ y‖ + ‖s‖ * ‖ψ y‖ := by ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hK_cont hK_deriv hK_int hK_top
  rw [hftc, zero_sub]
  simp [K, E]

private lemma ae_eq_Iio_compl_Ioi : (Ioi (0 : ℝ))ᶜ =ᵐ[volume] Iio (0 : ℝ) := by
  have hIic : (Ioi (0 : ℝ))ᶜ = Iic (0 : ℝ) := Set.compl_Ioi
  rw [hIic]
  exact MeasureTheory.Iio_ae_eq_Iic.symm

private lemma helmholtzGreen1DExplicitTempered_pde {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) :
    Δ (helmholtzGreen1DExplicitTempered hk hw) +
        (k ^ 2 - w ^ 2) • helmholtzGreen1DExplicitTempered hk hw =
      TemperedDistribution.delta 0 := by
  ext ψ
  simp only [add_apply, smul_apply, smul_eq_mul,
    TemperedDistribution.laplacian_apply_apply, helmholtzGreen1DExplicitTempered_apply,
    TemperedDistribution.delta_apply]
  let s : ℂ := branchSqrtSubSq k w
  have hs_im : s.im < 0 := branchSqrtSubSq_im_neg_of_stripDomain hk hw
  have hs_ne : s ≠ 0 := branchSqrtSubSq_ne_zero_of_stripDomain hk hw
  have hs_sq : s ^ 2 = k ^ 2 - w ^ 2 := branchSqrtSubSq_sq k w
  let c : ℂ := Complex.I / (2 * s)
  have hint1 : Integrable (fun y : ℝ ↦ (Δ ψ) y * helmholtzGreen1DExplicit k w y) := by
    obtain ⟨C, _, hbd⟩ := exists_norm_helmholtzGreen1DExplicit_le hk hw
    exact (((Δ ψ).integrable (μ := volume)).norm.const_mul C).mono'
      ((Δ ψ).continuous.mul (continuous_helmholtzGreen1DExplicit k w)).aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [norm_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hbd y) (norm_nonneg _))
  have hint2 : Integrable (fun y : ℝ ↦ ψ y * helmholtzGreen1DExplicit k w y) := by
    obtain ⟨C, _, hbd⟩ := exists_norm_helmholtzGreen1DExplicit_le hk hw
    exact ((ψ.integrable (μ := volume)).norm.const_mul C).mono'
      (ψ.continuous.mul (continuous_helmholtzGreen1DExplicit k w)).aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [norm_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hbd y) (norm_nonneg _))
  have hint : Integrable (fun y : ℝ ↦
      (Δ (ψ : ℝ → ℂ) y + (k ^ 2 - w ^ 2) * ψ y) * helmholtzGreen1DExplicit k w y) := by
    refine (hint1.add (hint2.const_mul (k ^ 2 - w ^ 2))).congr (.of_forall fun y ↦ ?_)
    simp only [Pi.add_apply, SchwartzMap.laplacian_apply]
    ring
  have hsplit : (∫ y : ℝ, (Δ (ψ : ℝ → ℂ) y + (k ^ 2 - w ^ 2) * ψ y) *
        helmholtzGreen1DExplicit k w y) =
      (∫ y in Ioi (0 : ℝ), (Δ (ψ : ℝ → ℂ) y + (k ^ 2 - w ^ 2) * ψ y) *
          helmholtzGreen1DExplicit k w y) +
        (∫ y in Iio (0 : ℝ), (Δ (ψ : ℝ → ℂ) y + (k ^ 2 - w ^ 2) * ψ y) *
          helmholtzGreen1DExplicit k w y) := by
    rw [← MeasureTheory.integral_add_compl measurableSet_Ioi hint]
    congr 1
    exact MeasureTheory.setIntegral_congr_set ae_eq_Iio_compl_Ioi
  have hpos : (∫ y in Ioi (0 : ℝ), (Δ (ψ : ℝ → ℂ) y + (k ^ 2 - w ^ 2) * ψ y) *
        helmholtzGreen1DExplicit k w y) =
      c * (-(deriv ψ 0 + Complex.I * s * ψ 0)) := by
    rw [show (∫ y in Ioi (0 : ℝ), (Δ (ψ : ℝ → ℂ) y + (k ^ 2 - w ^ 2) * ψ y) *
          helmholtzGreen1DExplicit k w y) =
        c * ∫ y in Ioi (0 : ℝ), (Δ (ψ : ℝ → ℂ) y + s ^ 2 * ψ y) *
          Complex.exp (-Complex.I * s * (y : ℂ)) by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      rw [helmholtzGreen1DExplicit_def, abs_of_pos hy, hs_sq]
      dsimp [s, c]; ring]
    rw [integral_Ioi_laplacian_add_sq_mul_exp hs_im ψ]
  let ψ_neg : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv
      ψ
  have hψ_neg_apply : ∀ y : ℝ, ψ_neg y = ψ (-y) := fun _ ↦ rfl
  have hψ_neg_deriv0 : deriv ψ_neg 0 = -deriv ψ 0 := by
    have hd : HasDerivAt (fun y : ℝ ↦ ψ (-y)) (-deriv ψ 0) 0 := by
      have h := (ψ.hasDerivAt (-0)).scomp 0 (hasDerivAt_neg (0 : ℝ))
      simpa [Function.comp_def] using h
    exact hd.deriv
  have hψ_neg_lap : ∀ y : ℝ, Δ (ψ_neg : ℝ → ℂ) y = Δ (ψ : ℝ → ℂ) (-y) := fun y ↦ by
    rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real,
      InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ', iteratedDeriv_one,
      iteratedDeriv_succ', iteratedDeriv_one]
    have hd1 : deriv (ψ_neg : ℝ → ℂ) = fun t : ℝ ↦ -deriv ψ (-t) := funext fun t ↦ by
      have h := ((ψ.hasDerivAt (-t)).scomp t (hasDerivAt_neg t)).congr_of_eventuallyEq
        (.of_forall fun u ↦ hψ_neg_apply u)
      simpa using h.deriv
    rw [hd1]
    have hcoe : ((ψ.derivCLM ℂ ℂ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = deriv (ψ : ℝ → ℂ) :=
      funext fun t ↦ by simp [SchwartzMap.derivCLM_apply]
    have hd2 := (((ψ.derivCLM ℂ ℂ).hasDerivAt (-y)).scomp y (hasDerivAt_neg y)).fun_neg
    have hd2' := hd2.congr_of_eventuallyEq (.of_forall fun t ↦ by
      change -deriv ψ (-t) = -(⇑(ψ.derivCLM ℂ ℂ) ∘ Neg.neg) t
      simp [hcoe])
    simpa [hcoe] using hd2'.deriv
  have hneg : (∫ y in Iio (0 : ℝ), (Δ (ψ : ℝ → ℂ) y + (k ^ 2 - w ^ 2) * ψ y) *
        helmholtzGreen1DExplicit k w y) =
      c * (deriv ψ 0 - Complex.I * s * ψ 0) := by
    have hcomp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun y : ℝ ↦ (Δ (ψ : ℝ → ℂ) y + (k ^ 2 - w ^ 2) * ψ y) *
        helmholtzGreen1DExplicit k w y) (Iio (0 : ℝ))
    have hpre : ((fun y : ℝ ↦ -y) ⁻¹' Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext y; simp
    rw [hpre] at hcomp
    rw [← hcomp, show (∫ y in Ioi (0 : ℝ), (Δ (ψ : ℝ → ℂ) (-y) + (k ^ 2 - w ^ 2) * ψ (-y)) *
          helmholtzGreen1DExplicit k w (-y)) =
        c * ∫ y in Ioi (0 : ℝ), (Δ (ψ_neg : ℝ → ℂ) y + s ^ 2 * ψ_neg y) *
          Complex.exp (-Complex.I * s * (y : ℂ)) by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      rw [helmholtzGreen1DExplicit_def, abs_neg, abs_of_pos hy, hs_sq, hψ_neg_lap y,
        hψ_neg_apply y]
      dsimp [s, c]; ring]
    rw [integral_Ioi_laplacian_add_sq_mul_exp hs_im ψ_neg, hψ_neg_deriv0, hψ_neg_apply 0,
      neg_zero]
    ring_nf
  have hcombine : (∫ y : ℝ, (Δ ψ) y * helmholtzGreen1DExplicit k w y) +
      (k ^ 2 - w ^ 2) * ∫ y : ℝ, ψ y * helmholtzGreen1DExplicit k w y =
      ∫ y : ℝ, (Δ (ψ : ℝ → ℂ) y + (k ^ 2 - w ^ 2) * ψ y) *
        helmholtzGreen1DExplicit k w y := by
    rw [← integral_const_mul (k ^ 2 - w ^ 2),
      ← integral_add hint1 (hint2.const_mul (k ^ 2 - w ^ 2))]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [SchwartzMap.laplacian_apply]
    ring
  rw [hcombine, hsplit, hpos, hneg]
  have heq_mul : c * (-(deriv ψ 0 + Complex.I * s * ψ 0)) +
      c * (deriv ψ 0 - Complex.I * s * ψ 0) =
      (Complex.I / (2 * s)) * (-2 * Complex.I * s * ψ 0) := by
    dsimp [c]; ring
  rw [heq_mul]
  field_simp [hs_ne]
  rw [Complex.I_sq]; ring

/-! ### Part 3B: Tempered Multiplier Growth and 1D Distributional Uniqueness -/

private lemma lower_bound_norm_sq_sub_real_sq {s : ℂ} (hs : s.im < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ : ℝ, δ ≤ ‖s ^ 2 - ((2 * Real.pi : ℂ) * (ξ : ℂ)) ^ 2‖ := by
  let t : ℝ → ℝ := fun ξ ↦ (2 * Real.pi * ξ) ^ 2
  have ht_nonneg : ∀ ξ : ℝ, 0 ≤ t ξ := fun _ ↦ sq_nonneg _
  by_cases hre : s.re = 0
  · refine ⟨s.im ^ 2, sq_pos_of_ne_zero hs.ne, fun ξ ↦ ?_⟩
    have hre_sub : (s ^ 2 - ((2 * Real.pi : ℂ) * (ξ : ℂ)) ^ 2).re = -(s.im ^ 2 + t ξ) := by
      simp [sq, t, hre]; ring
    calc s.im ^ 2 ≤ s.im ^ 2 + t ξ := le_add_of_nonneg_right (ht_nonneg ξ)
      _ = |(s ^ 2 - ((2 * Real.pi : ℂ) * (ξ : ℂ)) ^ 2).re| := by
          rw [hre_sub, abs_neg, abs_of_nonneg (add_nonneg (sq_nonneg _) (ht_nonneg ξ))]
      _ ≤ ‖s ^ 2 - ((2 * Real.pi : ℂ) * (ξ : ℂ)) ^ 2‖ := Complex.abs_re_le_norm _
  · refine ⟨|2 * s.re * s.im|, abs_pos.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hre) hs.ne),
        fun ξ ↦ ?_⟩
    have him_sub : (s ^ 2 - ((2 * Real.pi : ℂ) * (ξ : ℂ)) ^ 2).im = 2 * s.re * s.im := by
      simp [sq]; ring
    rw [← him_sub]
    exact Complex.abs_im_le_norm _

private lemma hasTemperateGrowth_inv_sub_sq {s : ℂ} (hs : s.im < 0) :
    (fun ξ : ℝ ↦ (s ^ 2 - ((2 * Real.pi : ℂ) * (ξ : ℂ)) ^ 2)⁻¹).HasTemperateGrowth := by
  obtain ⟨δ, hδ, hbd⟩ := lower_bound_norm_sq_sub_real_sq hs
  let P : ℝ → ℂ := fun ξ ↦ s ^ 2 - ((2 * Real.pi : ℂ) * (ξ : ℂ)) ^ 2
  let m : ℝ → ℂ := fun ξ ↦ (P ξ)⁻¹
  have hP_ne : ∀ ξ : ℝ, P ξ ≠ 0 := fun ξ h0 ↦ by
    have h := hbd ξ; rw [show s ^ 2 - ((2 * Real.pi : ℂ) * (ξ : ℂ)) ^ 2 = P ξ from rfl, h0,
      norm_zero] at h; linarith
  have hm_bd : ∀ ξ : ℝ, ‖m ξ‖ ≤ δ⁻¹ := fun ξ ↦ by
    dsimp [m, P]
    rw [norm_inv]
    exact inv_anti₀ hδ (hbd ξ)
  have hP_smooth : ContDiff ℝ ∞ P :=
    contDiff_const.sub ((contDiff_const.mul Complex.ofRealCLM.contDiff).pow 2)
  have hm_smooth : ContDiff ℝ ∞ m := hP_smooth.inv hP_ne
  let R : ℝ → ℂ := fun ξ ↦ 2 * ((2 * Real.pi : ℂ) ^ 2) * (ξ : ℂ)
  have hR_temp : R.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const _).mul Complex.hasTemperateGrowth_ofReal
  have hP_deriv : ∀ ξ : ℝ, HasDerivAt P (-R ξ) ξ := fun ξ ↦ by
    have h1 := (((hasDerivAt_id' ξ).ofReal_comp).const_mul (2 * Real.pi : ℂ)).pow 2
    exact ((hasDerivAt_const ξ (s ^ 2)).fun_sub h1).congr_deriv (by dsimp [R]; ring)
  have hm_deriv : ∀ ξ : ℝ, HasDerivAt m (R ξ * m ξ ^ 2) ξ := fun ξ ↦ by
    have h := (hP_deriv ξ).inv (hP_ne ξ)
    refine h.congr_deriv ?_
    dsimp [m]; ring_nf
  have h_ind : ∀ n : ℕ, ∀ (Q : ℝ → ℂ) (k : ℕ), Q.HasTemperateGrowth →
      ∃ d : ℕ, ∃ C : ℝ, ∀ ξ : ℝ, ‖iteratedDeriv n (fun x ↦ Q x * m x ^ k) ξ‖ ≤
        C * (1 + ‖ξ‖) ^ d := by
    intro n
    induction n with
    | zero =>
      intro Q k hQ
      obtain ⟨d, C, hC⟩ := hQ.2 0
      refine ⟨d, max C 0 * (δ⁻¹) ^ k, fun ξ ↦ ?_⟩
      rw [iteratedDeriv_zero, norm_mul, norm_pow]
      have hQ0 : ‖Q ξ‖ ≤ max C 0 * (1 + ‖ξ‖) ^ d := by
        simpa using (hC ξ).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
      calc ‖Q ξ‖ * ‖m ξ‖ ^ k ≤ (max C 0 * (1 + ‖ξ‖) ^ d) * (δ⁻¹) ^ k :=
            mul_le_mul hQ0 (pow_le_pow_left₀ (norm_nonneg _) (hm_bd ξ) k) (by positivity)
              (by positivity)
        _ = max C 0 * (δ⁻¹) ^ k * (1 + ‖ξ‖) ^ d := by ring
    | succ n ih =>
      intro Q k hQ
      let Q₁ : ℝ → ℂ := fun x ↦ fderiv ℝ Q x 1
      let Q₂ : ℝ → ℂ := fun x ↦ (k : ℂ) * Q x * R x
      have hQ₁ : Q₁.HasTemperateGrowth := hQ.fderiv_apply 1
      have hQ₂ : Q₂.HasTemperateGrowth :=
        ((Function.HasTemperateGrowth.const (k : ℂ)).mul hQ).mul hR_temp
      obtain ⟨d₁, C₁, hbd₁⟩ := ih Q₁ k hQ₁
      obtain ⟨d₂, C₂, hbd₂⟩ := ih Q₂ (k + 1) hQ₂
      have hderiv_eq : deriv (fun x ↦ Q x * m x ^ k) =
          (fun x ↦ Q₁ x * m x ^ k) + (fun x ↦ Q₂ x * m x ^ (k + 1)) := by
        ext x
        have hQd : HasDerivAt Q (Q₁ x) x :=
          ((hQ.1.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt x
            (hasDerivAt_id' x)).congr_deriv (by simp [Q₁])
        have hmk := (hm_deriv x).pow k
        refine (hQd.fun_mul hmk).deriv.trans ?_
        cases k with
        | zero => simp [Q₂]
        | succ k' =>
          simp only [Pi.add_apply, Pi.pow_apply, Q₂, Nat.cast_succ, Nat.add_sub_cancel, pow_succ]
          ring
      have hf1 : ContDiff ℝ ∞ (fun x ↦ Q₁ x * m x ^ k) := hQ₁.1.mul (hm_smooth.pow k)
      have hf2 : ContDiff ℝ ∞ (fun x ↦ Q₂ x * m x ^ (k + 1)) := hQ₂.1.mul (hm_smooth.pow (k + 1))
      refine ⟨max d₁ d₂, max C₁ 0 + max C₂ 0, fun ξ ↦ ?_⟩
      rw [iteratedDeriv_succ', hderiv_eq,
        iteratedDeriv_add (hf1.contDiffAt.of_le (mod_cast le_top))
          (hf2.contDiffAt.of_le (mod_cast le_top))]
      have hnorm_1 : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg ξ)
      calc ‖iteratedDeriv n (fun x ↦ Q₁ x * m x ^ k) ξ +
            iteratedDeriv n (fun x ↦ Q₂ x * m x ^ (k + 1)) ξ‖
          ≤ ‖iteratedDeriv n (fun x ↦ Q₁ x * m x ^ k) ξ‖ +
              ‖iteratedDeriv n (fun x ↦ Q₂ x * m x ^ (k + 1)) ξ‖ := norm_add_le _ _
        _ ≤ C₁ * (1 + ‖ξ‖) ^ d₁ + C₂ * (1 + ‖ξ‖) ^ d₂ := add_le_add (hbd₁ ξ) (hbd₂ ξ)
        _ ≤ max C₁ 0 * (1 + ‖ξ‖) ^ max d₁ d₂ + max C₂ 0 * (1 + ‖ξ‖) ^ max d₁ d₂ := by
            gcongr
            · exact le_max_left C₁ 0
            · exact le_max_left d₁ d₂
            · exact le_max_left C₂ 0
            · exact le_max_right d₁ d₂
        _ = (max C₁ 0 + max C₂ 0) * (1 + ‖ξ‖) ^ max d₁ d₂ := by ring
  refine ⟨hm_smooth, fun n ↦ ?_⟩
  obtain ⟨d, C, hC⟩ := h_ind n (fun _ ↦ 1) 1 (Function.HasTemperateGrowth.const 1)
  refine ⟨d, C, fun ξ ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simpa [m] using hC ξ

/-- **1D Distributional Uniqueness**: If `s : ℂ` satisfies `Im s < 0` and `u : 𝓢'(ℝ, ℂ)` solves
`Δ u + s ^ 2 • u = 0`, then `u = 0`. -/
theorem eq_zero_of_laplacian_add_sq_eq_zero {s : ℂ} (hs : s.im < 0) (u : 𝓢'(ℝ, ℂ))
    (hu : Δ u + s ^ 2 • u = 0) : u = 0 := by
  let P : ℝ → ℂ := fun ξ ↦ s ^ 2 - ((2 * Real.pi : ℂ) * (ξ : ℂ)) ^ 2
  let m : ℝ → ℂ := fun ξ ↦ (P ξ)⁻¹
  have hP_ne : ∀ ξ : ℝ, P ξ ≠ 0 := by
    obtain ⟨δ, _, hbd⟩ := lower_bound_norm_sq_sub_real_sq hs
    intro ξ h0
    have h := hbd ξ
    rw [show s ^ 2 - ((2 * Real.pi : ℂ) * (ξ : ℂ)) ^ 2 = P ξ from rfl, h0, norm_zero] at h
    linarith
  have hP_temp : P.HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (s ^ 2)).sub
      (((Function.HasTemperateGrowth.const (2 * Real.pi : ℂ)).mul
        Complex.hasTemperateGrowth_ofReal).pow 2)
  have hm_temp : m.HasTemperateGrowth := hasTemperateGrowth_inv_sub_sq hs
  have hpde_eq : Δ u + s ^ 2 • u = TemperedDistribution.fourierMultiplierCLM ℂ P u := by
    have hnorm : (fun ξ : ℝ ↦ Complex.ofReal (‖ξ‖ ^ 2)).HasTemperateGrowth :=
      Complex.hasTemperateGrowth_ofReal.comp (Function.hasTemperateGrowth_norm_sq ℝ)
    have h1 :
        (fun ξ : ℝ ↦ (-(2 * Real.pi) ^ 2 : ℂ) * Complex.ofReal (‖ξ‖ ^ 2)).HasTemperateGrowth :=
      (Function.HasTemperateGrowth.const _).mul hnorm
    have h2 : (fun _ : ℝ ↦ s ^ 2).HasTemperateGrowth := Function.HasTemperateGrowth.const _
    have hsum : (fun ξ : ℝ ↦ (-(2 * Real.pi) ^ 2 : ℂ) * Complex.ofReal (‖ξ‖ ^ 2)) +
        (fun _ : ℝ ↦ s ^ 2) = P := by
      ext ξ
      simp only [Pi.add_apply, P, Real.norm_eq_abs, sq_abs]
      push_cast; ring
    rw [← hsum, TemperedDistribution.fourierMultiplierCLM_add h1 h2, add_apply,
      show (fun ξ : ℝ ↦ (-(2 * Real.pi) ^ 2 : ℂ) * Complex.ofReal (‖ξ‖ ^ 2)) =
        (-(2 * Real.pi) ^ 2 : ℂ) • (fun ξ : ℝ ↦ Complex.ofReal (‖ξ‖ ^ 2)) by rfl,
      TemperedDistribution.fourierMultiplierCLM_smul hnorm (-(2 * Real.pi) ^ 2 : ℂ),
      TemperedDistribution.fourierMultiplierCLM_const (F := ℂ) (s ^ 2),
      smul_apply, smul_apply, ContinuousLinearMap.id_apply,
      TemperedDistribution.laplacian_eq_fourierMultiplierCLM (E := ℝ) (F := ℂ) u]
    congr 1
    ext ψ
    simp only [smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast; ring
  have happ := congrArg (TemperedDistribution.fourierMultiplierCLM ℂ m) hu
  rw [map_zero, hpde_eq,
    TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hP_temp hm_temp u] at happ
  have hmul_one : P * m = fun _ : ℝ ↦ (1 : ℂ) := by
    ext ξ
    simp only [Pi.mul_apply, m, mul_inv_cancel₀ (hP_ne ξ)]
  rw [hmul_one, TemperedDistribution.fourierMultiplierCLM_const,
    smul_apply, one_smul, ContinuousLinearMap.id_apply] at happ
  exact happ

/-- Distributional equality `G̃(w, ·) = G̃_explicit(k, w, ·)` in `𝓢'(ℝ, ℂ)` (Eq. (23)). -/
theorem helmholtzGreen1DFourierTempered_eq_explicit {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) :
    helmholtzGreen1DFourierTempered hk hw = helmholtzGreen1DExplicitTempered hk hw := by
  have hdiff_pde :
      Δ (helmholtzGreen1DFourierTempered hk hw - helmholtzGreen1DExplicitTempered hk hw) +
        (branchSqrtSubSq k w) ^ 2 •
          (helmholtzGreen1DFourierTempered hk hw - helmholtzGreen1DExplicitTempered hk hw) = 0 := by
    ext ψ
    have h1 := congrArg (fun T : 𝓢'(ℝ, ℂ) ↦ T ψ) (helmholtzGreen1DFourierTempered_pde hk hw)
    have h2 := congrArg (fun T : 𝓢'(ℝ, ℂ) ↦ T ψ) (helmholtzGreen1DExplicitTempered_pde hk hw)
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul,
      TemperedDistribution.laplacian_apply_apply, branchSqrtSubSq_sq, zero_apply] at h1 h2 ⊢
    linear_combination h1 - h2
  exact sub_eq_zero.mp (eq_zero_of_laplacian_add_sq_eq_zero
    (branchSqrtSubSq_im_neg_of_stripDomain hk hw) _ hdiff_pde)

/-- **Equation (23)** (`arXiv:2001.11987v1`): for `Im k < 0`, `StripDomain k w`, and all `y : ℝ`,
`G̃(w, y) = (i / (2 √(k^2 - w^2))) exp (-i √(k^2 - w^2) |y|)`. -/
theorem helmholtzGreen1DFourier_eq {k w : ℂ} (hk : k.im < 0) (hw : StripDomain k w) (y : ℝ) :
    helmholtzGreen1DFourier k w y =
      (Complex.I / (2 * branchSqrtSubSq k w)) *
        Complex.exp (-Complex.I * branchSqrtSubSq k w * ((|y| : ℝ) : ℂ)) := by
  let d : ℝ → ℂ := fun t ↦ helmholtzGreen1DFourier k w t - helmholtzGreen1DExplicit k w t
  have hd_cont : Continuous d :=
    (continuous_helmholtzGreen1DFourier hk hw).sub (continuous_helmholtzGreen1DExplicit k w)
  have hae : ∀ᵐ t ∂volume, d t = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hd_cont.locallyIntegrable
      fun g hg_diff hg_supp ↦ ?_
    let φ : 𝓢(ℝ, ℂ) := (hg_supp.toSchwartzMap hg_diff).postcompCLM Complex.ofRealCLM
    have h0 := congrArg (fun u : 𝓢'(ℝ, ℂ) ↦ u φ)
      (helmholtzGreen1DFourierTempered_eq_explicit hk hw)
    simp only [helmholtzGreen1DFourierTempered_apply, helmholtzGreen1DExplicitTempered_apply] at h0
    have hint1 : Integrable (fun t : ℝ ↦ φ t * helmholtzGreen1DFourier k w t) := by
      obtain ⟨C, _, hbd⟩ := exists_norm_helmholtzGreen1DFourier_le hk hw
      exact ((φ.integrable (μ := volume)).norm.const_mul C).mono'
        (φ.continuous.mul (continuous_helmholtzGreen1DFourier hk hw)).aestronglyMeasurable
        (.of_forall fun t ↦ by
          change ‖φ t * helmholtzGreen1DFourier k w t‖ ≤ C * ‖φ t‖
          rw [norm_mul, mul_comm C]
          exact mul_le_mul_of_nonneg_left (hbd t) (norm_nonneg _))
    have hint2 : Integrable (fun t : ℝ ↦ φ t * helmholtzGreen1DExplicit k w t) := by
      obtain ⟨C, _, hbd⟩ := exists_norm_helmholtzGreen1DExplicit_le hk hw
      exact ((φ.integrable (μ := volume)).norm.const_mul C).mono'
        (φ.continuous.mul (continuous_helmholtzGreen1DExplicit k w)).aestronglyMeasurable
        (.of_forall fun t ↦ by
          change ‖φ t * helmholtzGreen1DExplicit k w t‖ ≤ C * ‖φ t‖
          rw [norm_mul, mul_comm C]
          exact mul_le_mul_of_nonneg_left (hbd t) (norm_nonneg _))
    have hsub := sub_eq_zero.mpr h0
    rw [← integral_sub hint1 hint2] at hsub
    refine (integral_congr_ae (.of_forall fun t ↦ ?_)).trans hsub
    simp [φ, d, Complex.real_smul, mul_sub]
  have heq : d = 0 := (hd_cont.ae_eq_iff_eq volume continuous_zero).mp hae
  exact sub_eq_zero.mp (congrFun heq y)

/-! ### Part 4: Evaluation at `y = 0` and Recovery of Equation (1) (Eq. (24)) -/

/-- Exact relation between `G̃(w, 0)` and `L(k, w)` (Eq. (24)):
`G̃(w, 0) = (i / 2) * L(k, w)`. -/
theorem helmholtzGreen1DFourier_zero_eq {k w : ℂ} (hk : k.im < 0) (hw : StripDomain k w) :
    helmholtzGreen1DFourier k w 0 = (Complex.I / 2) * hankelCosTransform k w := by
  rw [helmholtzGreen1DFourier_def, hankelCosTransform_def]
  have hint : Integrable (fun x : ℝ ↦ Complex.exp (Complex.I * w * (x : ℂ)) *
      helmholtzGreen2D k (WithLp.toLp 2 ![x, 0])) :=
    integrable_helmholtzGreen1DFourier_integrand hk hw 0
  have hsplit : (∫ x : ℝ, Complex.exp (Complex.I * w * (x : ℂ)) *
        helmholtzGreen2D k (WithLp.toLp 2 ![x, 0])) =
      (∫ x in Ioi (0 : ℝ), Complex.exp (Complex.I * w * (x : ℂ)) *
          helmholtzGreen2D k (WithLp.toLp 2 ![x, 0])) +
        (∫ x in Iio (0 : ℝ), Complex.exp (Complex.I * w * (x : ℂ)) *
          helmholtzGreen2D k (WithLp.toLp 2 ![x, 0])) := by
    rw [← MeasureTheory.integral_add_compl measurableSet_Ioi hint]
    congr 1
    exact MeasureTheory.setIntegral_congr_set ae_eq_Iio_compl_Ioi
  have hnorm_x : ∀ x : ℝ, ‖(WithLp.toLp 2 ![x, 0] : EuclideanSpace ℝ (Fin 2))‖ = |x| := fun x ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hneg : (∫ x in Iio (0 : ℝ), Complex.exp (Complex.I * w * (x : ℂ)) *
        helmholtzGreen2D k (WithLp.toLp 2 ![x, 0])) =
      ∫ x in Ioi (0 : ℝ), Complex.exp (-Complex.I * w * (x : ℂ)) *
        helmholtzGreen2D k (WithLp.toLp 2 ![x, 0]) := by
    have hcomp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x : ℝ ↦ Complex.exp (Complex.I * w * (x : ℂ)) *
        helmholtzGreen2D k (WithLp.toLp 2 ![x, 0])) (Iio (0 : ℝ))
    have hpre : ((fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext x; simp
    rw [hpre] at hcomp
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [helmholtzGreen2D_def, helmholtzGreen2D_def, hnorm_x (-x), hnorm_x x, abs_neg]
    push_cast
    ring_nf
  have hint_pos : IntegrableOn (fun x : ℝ ↦ Complex.exp (Complex.I * w * (x : ℂ)) *
      helmholtzGreen2D k (WithLp.toLp 2 ![x, 0])) (Ioi 0) := hint.integrableOn
  have hint_neg : IntegrableOn (fun x : ℝ ↦ Complex.exp (-Complex.I * w * (x : ℂ)) *
      helmholtzGreen2D k (WithLp.toLp 2 ![x, 0])) (Ioi 0) := by
    have hw' : StripDomain k (-w) := by simpa [stripDomain_def] using hw
    exact (integrable_helmholtzGreen1DFourier_integrand hk hw' 0).integrableOn.congr_fun
      (fun x _ ↦ by
        dsimp only
        rw [show Complex.I * (-w) * (x : ℂ) = -Complex.I * w * (x : ℂ) by ring])
      measurableSet_Ioi
  rw [hsplit, hneg, ← integral_add hint_pos hint_neg, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
  rw [helmholtzGreen2D_def, hnorm_x x, abs_of_pos hx, Complex.cos]
  calc Complex.exp (Complex.I * w * (x : ℂ)) * ((Complex.I / 4) * hankelH2 0 (k * (x : ℂ))) +
        Complex.exp (-Complex.I * w * (x : ℂ)) * ((Complex.I / 4) * hankelH2 0 (k * (x : ℂ)))
      = (Complex.I / 2) * (hankelH2 0 (k * (x : ℂ)) *
          ((Complex.exp (w * (x : ℂ) * Complex.I) +
            Complex.exp (-(w * (x : ℂ)) * Complex.I)) / 2)) := by
        rw [show Complex.I * w * (x : ℂ) = w * (x : ℂ) * Complex.I by ring,
          show -Complex.I * w * (x : ℂ) = -(w * (x : ℂ)) * Complex.I by ring]
        ring

/-- **Equation (24)** (`arXiv:2001.11987v1`): evaluating `G̃(w, 0)` from Eq. (23) recovers
`L(k, w) = -2 i G̃(w, 0) = (branchSqrtSubSq k w)⁻¹` for `Im k < 0` and `StripDomain k w`. -/
theorem hankelCosTransform_eq_of_greensFunction {k w : ℂ} (hk : k.im < 0)
    (hw : StripDomain k w) :
    -2 * Complex.I * helmholtzGreen1DFourier k w 0 = hankelCosTransform k w ∧
      hankelCosTransform k w = (branchSqrtSubSq k w)⁻¹ := by
  have h1 : -2 * Complex.I * helmholtzGreen1DFourier k w 0 = hankelCosTransform k w := by
    rw [helmholtzGreen1DFourier_zero_eq hk hw]
    calc -2 * Complex.I * ((Complex.I / 2) * hankelCosTransform k w)
        = -(Complex.I * Complex.I) * hankelCosTransform k w := by ring
      _ = hankelCosTransform k w := by rw [Complex.I_mul_I]; ring
  have h2 : hankelCosTransform k w = (branchSqrtSubSq k w)⁻¹ := by
    rw [← h1, helmholtzGreen1DFourier_eq hk hw 0]
    simp only [abs_zero, ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    have hs : branchSqrtSubSq k w ≠ 0 := branchSqrtSubSq_ne_zero_of_stripDomain hk hw
    field_simp [hs]
    rw [Complex.I_sq]; ring
  exact ⟨h1, h2⟩

end Papers.arxiv_2001_11987

end
