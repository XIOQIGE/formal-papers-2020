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

public import Papers.arxiv_2001_11987.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Auxiliary Laplace Integrals and Diagonal Slice ODE (Eqs. (10)–(18))

Elementary Laplace–trigonometric integrals, logarithmic integration by parts, harmonicity and
scaling reduction of the auxiliary Laplace integral `M(β, ξ)`, the inhomogeneous second-order
ODE for the slice `N(η) = M(η, 1)`, and the Abel-regularized sine integral evaluation for the
paper *How Not to Compute a Fourier Transform* (`arXiv:2001.11987v1`).

## Main declarations

* `Papers.arxiv_2001_11987.integrableOn_exp_neg_mul_cos`,
  `Papers.arxiv_2001_11987.integral_exp_neg_mul_cos`,
  `Papers.arxiv_2001_11987.tendsto_integral_exp_neg_mul_cos`:
  integrability, evaluation `β / (1 + β^2)`, and `β ↓ 0+` limit for `e^{-β x} cos(x)` (Eq. (10)).
* `Papers.arxiv_2001_11987.integrableOn_exp_neg_mul_sin_div`,
  `Papers.arxiv_2001_11987.integrableOn_exp_neg_mul_cos_mul_log`,
  `Papers.arxiv_2001_11987.integral_exp_neg_mul_cos_mul_log`:
  integrability and logarithmic integration by parts (Eq. (11)).
* `Papers.arxiv_2001_11987.harmonic_laplaceSinLog`,
  `Papers.arxiv_2001_11987.laplaceSinLog_scaling`,
  `Papers.arxiv_2001_11987.deriv_deriv_mul_laplaceSinLogSlice`,
  `Papers.arxiv_2001_11987.exists_constants_laplaceSinLogSlice_eq`,
  `Papers.arxiv_2001_11987.tendsto_mul_laplaceSinLogSlice`:
  harmonicity of `M(β, ξ)`, scaling identity, second-order ODE for `(1 + η^2) N(η)`, closed
  form of `N(η)`, and vanishing of `β N(β)` as `β ↓ 0+` (Eqs. (12)–(18)).
* `Papers.arxiv_2001_11987.integral_exp_neg_mul_sin_div_eq`,
  `Papers.arxiv_2001_11987.tendsto_integral_exp_neg_mul_sin_div`:
  closed-form evaluation `π / 2 - arctan(β)` and limit `π / 2` for `e^{-β x} (sin x / x)`.

## Source correspondence

* `arXiv:2001.11987v1`, Section 3, Equations (10)–(18) and Footnotes 6–7.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2001_11987

/-! ### Elementary Laplace Integrals and Integration by Parts (Eqs. (10)–(11)) -/

private lemma integrableOn_exp_neg {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-β * x)) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((1 : ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent zero_lt_one
  simp only [sub_self, Real.rpow_zero, mul_one] at h1
  have h2 := (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u)) 0 hβ).2
    (by simpa [mul_zero] using h1)
  refine h2.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  ring_nf

private lemma integral_exp_neg_eq {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-a * x) = a⁻¹ := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t) / (-a)) (Real.exp (-a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (-a * Real.exp (-a * x)) x :=
      ((hasDerivAt_id' x).const_mul (-a)).exp.congr_deriv (by ring)
    exact (h1.div_const (-a)).congr_deriv (by field_simp [ha.ne'])
  have htop : Tendsto (fun t : ℝ ↦ Real.exp (-a * t) / (-a)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    simpa using h0.div_const (-a)
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg ha) htop]
  simp [div_neg]

private lemma integrableOn_pow_mul_exp_neg_mul_abs_log {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-β * x) * |Real.log x|) (Ioi 0) := by
  have h_half : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * Real.exp (-β * x)) (Ioi 0) := by
    have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((1 / 2 : ℝ) - 1)) (Ioi 0) :=
      Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ ((1 / 2 : ℝ) - 1)) 0 hβ).2
      (by simpa [mul_zero] using h1)
    have h3 : IntegrableOn (fun x : ℝ ↦
        β ^ (1 / 2 : ℝ) * (Real.exp (-(β * x)) * (β * x) ^ ((1 / 2 : ℝ) - 1))) (Ioi 0) :=
      h2.const_mul (β ^ (1 / 2 : ℝ))
    refine h3.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.mul_rpow hβ.le hx.le, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
    have hpow : β ^ (1 / 2 : ℝ) * β ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hβ, add_neg_cancel, Real.rpow_zero]
    rw [neg_mul]
    linear_combination (Real.exp (-(β * x)) * x ^ (-(1 / 2 : ℝ))) * hpow
  have hpow : IntegrableOn (fun x : ℝ ↦ x ^ (n + 1) * Real.exp (-β * x)) (Ioi 0) := by
    have hg := Real.GammaIntegral_convergent (s := ((n + 2 : ℕ) : ℝ)) (by positivity)
    have h2 := (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (((n + 2 : ℕ) : ℝ) - 1)) 0 hβ).2
      (by simpa [mul_zero] using hg)
    have h3 : IntegrableOn (fun x : ℝ ↦
        β⁻¹ ^ (n + 1) *
          (Real.exp (-(β * x)) * (β * x) ^ (((n + 2 : ℕ) : ℝ) - 1))) (Ioi 0) :=
      h2.const_mul (β⁻¹ ^ (n + 1))
    refine h3.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [show (((n + 2 : ℕ) : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, mul_pow, inv_pow]
    have hpow_ne : β ^ (n + 1) ≠ 0 := pow_ne_zero _ hβ.ne'
    rw [neg_mul]
    field_simp [hpow_ne]
  refine ((h_half.const_mul 2).add hpow).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases le_or_gt x 1 with hx1 | hx1
  · have hxn : x ^ n ≤ 1 := pow_le_one₀ hx.le hx1
    have hlog_le : |Real.log x| ≤ 2 * x ^ (-(1 / 2 : ℝ)) := by
      rw [abs_of_nonpos (Real.log_nonpos hx.le hx1)]
      have h1 : -Real.log x = 2 * Real.log (x ^ (-(1 / 2 : ℝ))) := by
        rw [Real.log_rpow hx]; ring
      have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-(1 / 2 : ℝ)))
      linarith
    calc x ^ n * Real.exp (-β * x) * |Real.log x|
        ≤ 1 * Real.exp (-β * x) * (2 * x ^ (-(1 / 2 : ℝ))) := by gcongr
      _ = 2 * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-β * x)) := by ring
      _ ≤ 2 * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-β * x)) + x ^ (n + 1) * Real.exp (-β * x) := by
          linarith [show 0 ≤ x ^ (n + 1) * Real.exp (-β * x) by positivity]
  · rw [abs_of_nonneg (Real.log_nonneg hx1.le)]
    have hlog_le : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx]
    calc x ^ n * Real.exp (-β * x) * Real.log x
        ≤ x ^ n * Real.exp (-β * x) * x := by gcongr
      _ = x ^ (n + 1) * Real.exp (-β * x) := by rw [pow_succ]; ring
      _ ≤ 2 * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-β * x)) + x ^ (n + 1) * Real.exp (-β * x) := by
          linarith [show 0 ≤ 2 * (x ^ (-(1 / 2 : ℝ)) * Real.exp (-β * x)) by positivity]

/-- Integrability of `e^{-β x} cos(x)` on `(0, ∞)` for `β > 0`. -/
theorem integrableOn_exp_neg_mul_cos {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-β * x) * Real.cos x) (Ioi 0) := by
  refine (integrableOn_exp_neg hβ).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one x)

/-- Elementary Laplace transform of cosine (Eq. (10)):
`∫₀^∞ e^{-β x} cos(x) dx = β / (1 + β^2)` for `β > 0`. -/
theorem integral_exp_neg_mul_cos {β : ℝ} (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.cos x = β / (1 + β ^ 2) := by
  have hint := integrableOn_exp_neg_mul_cos hβ
  let g : ℝ → ℝ := fun x ↦ Real.exp (-β * x) * (Real.sin x - β * Real.cos x) / (1 + β ^ 2)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (Real.exp (-β * x) * Real.cos x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-β * t)) (-β * Real.exp (-β * x)) x :=
      ((hasDerivAt_id' x).const_mul (-β)).exp.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin t - β * Real.cos t)
        (Real.cos x - β * (-Real.sin x)) x :=
      (Real.hasDerivAt_sin x).fun_sub ((Real.hasDerivAt_cos x).const_mul β)
    refine ((h1.fun_mul h2).div_const (1 + β ^ 2)).congr_deriv ?_
    have hden : 1 + β ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have htop : Tendsto g atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-β * x) * ((1 + |β|) / (1 + β ^ 2)))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ))).mul_const
        ((1 + |β|) / (1 + β ^ 2))
    refine squeeze_zero_norm' ?_ hexp0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : 0 < 1 + β ^ 2)]
    have hsc : |Real.sin x - β * Real.cos x| ≤ 1 + |β| := by
      calc |Real.sin x - β * Real.cos x|
          ≤ |Real.sin x| + |β * Real.cos x| := abs_sub _ _
        _ ≤ 1 + |β| * 1 := by
            rw [abs_mul]
            exact add_le_add (Real.abs_sin_le_one x)
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (abs_nonneg β))
        _ = 1 + |β| := by ring
    calc Real.exp (-β * x) * |Real.sin x - β * Real.cos x| / (1 + β ^ 2)
        ≤ Real.exp (-β * x) * (1 + |β|) / (1 + β ^ 2) := by gcongr
      _ = Real.exp (-β * x) * ((1 + |β|) / (1 + β ^ 2)) := by ring
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [hftc]
  dsimp only [g]
  simp only [mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, mul_one, zero_sub, one_mul]
  ring

/-- Vanishing of the Abel cosine integral as `β ↓ 0+` (Eq. (10)). -/
theorem tendsto_integral_exp_neg_mul_cos :
    Tendsto (fun β : ℝ ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.cos x) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun β : ℝ ↦ β / (1 + β ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun β : ℝ ↦ β / (1 + β ^ 2)) :=
      continuous_id.div (continuous_const.add (continuous_pow 2)) fun β ↦ by positivity
    have h0 : ContinuousAt (fun β : ℝ ↦ β / (1 + β ^ 2)) 0 := hc.continuousAt
    simpa using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  exact (integral_exp_neg_mul_cos hβ).symm

/-- Integrability of `e^{-β x} (sin x / x)` on `(0, ∞)` for `β > 0`. -/
theorem integrableOn_exp_neg_mul_sin_div {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-β * x) * (Real.sin x / x)) (Ioi 0) := by
  refine (integrableOn_exp_neg hβ).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hx]
  have hsin_le : |Real.sin x| / x ≤ 1 :=
    (div_le_one hx).mpr (Real.abs_sin_le_abs.trans_eq (abs_of_pos hx))
  exact mul_le_of_le_one_right (Real.exp_pos _).le hsin_le

/-- Integrability of `e^{-β x} cos(x) log(x)` on `(0, ∞)` for `β > 0`. -/
theorem integrableOn_exp_neg_mul_cos_mul_log {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-β * x) * Real.cos x * Real.log x) (Ioi 0) := by
  have h0 := integrableOn_pow_mul_exp_neg_mul_abs_log hβ 0
  simp only [pow_zero, one_mul] at h0
  refine h0.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-β * x) * |Real.cos x| * |Real.log x|
      ≤ Real.exp (-β * x) * 1 * |Real.log x| := by gcongr; exact Real.abs_cos_le_one x
    _ = Real.exp (-β * x) * |Real.log x| := by ring

/-- Integration-by-parts identity for `∫₀^∞ e^{-β x} cos(x) log(x) dx` (Eq. (11)). -/
theorem integral_exp_neg_mul_cos_mul_log {β : ℝ} (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.cos x * Real.log x =
      β * laplaceSinLogSlice β - ∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * (Real.sin x / x) := by
  have hcos_int := integrableOn_exp_neg_mul_cos_mul_log hβ
  have hsin_int :
      IntegrableOn (fun x : ℝ ↦ Real.exp (-β * x) * Real.sin x * Real.log x) (Ioi 0) := by
    simpa using integrableOn_exp_neg_mul_sin_mul_log hβ 1
  have hsinc_int := integrableOn_exp_neg_mul_sin_div hβ
  let f : ℝ → ℝ := fun x ↦ Real.exp (-β * x) * Real.sin x * Real.log x
  let f' : ℝ → ℝ := fun x ↦
    Real.exp (-β * x) * Real.cos x * Real.log x -
      β * (Real.exp (-β * x) * Real.sin x * Real.log x) +
      Real.exp (-β * x) * (Real.sin x / x)
  have hf_cont : ContinuousWithinAt f (Ici 0) 0 := by
    rw [ContinuousWithinAt, show f 0 = 0 by simp [f]]
    have hIci : 𝓝[Ici (0 : ℝ)] 0 = pure (0 : ℝ) ⊔ 𝓝[>] 0 := by
      rw [show Ici (0 : ℝ) = insert 0 (Ioi 0) by ext x; simp [le_iff_eq_or_lt, eq_comm],
        nhdsWithin_insert]
    have hlim : Tendsto (fun x : ℝ ↦ |Real.log x * x ^ (1 : ℝ)|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).abs
    have hbound : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_one]
      have hexp1 : Real.exp (-β * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hsin1 : |Real.sin x| ≤ x := Real.abs_sin_le_abs.trans_eq (abs_of_pos hx)
      calc Real.exp (-β * x) * |Real.sin x| * |Real.log x|
          ≤ 1 * x * |Real.log x| := by gcongr
        _ = |Real.log x * x| := by rw [abs_mul, abs_of_pos hx]; ring
    rw [hIci, tendsto_sup]
    exact ⟨by simpa [f] using tendsto_pure_nhds f 0, hbound⟩
  have hf_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x := by
    intro x (hx : 0 < x)
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-β * t)) (-β * Real.exp (-β * x)) x :=
      ((hasDerivAt_id' x).const_mul (-β)).exp.congr_deriv (by ring)
    have h2 : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
    have h3 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx.ne'
    refine ((h1.fun_mul h2).fun_mul h3).congr_deriv ?_
    dsimp only [f']
    rw [div_eq_mul_inv]
    ring
  have hf'_int : IntegrableOn f' (Ioi 0) :=
    (hcos_int.sub (hsin_int.const_mul β)).add hsinc_int
  have hf_top : Tendsto f atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-β * x) * x) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr fun u ↦ by simp
      have hdiv : Tendsto (fun x : ℝ ↦ (β * x) * Real.exp (-(β * x)) / β) atTop (𝓝 (0 / β)) :=
        (h0.comp (tendsto_id.const_mul_atTop hβ)).div_const β
      rw [zero_div] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      field_simp [hβ.ne']
    refine squeeze_zero_norm' ?_ hexp0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x (hx1 : 1 ≤ x)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.log_nonneg hx1)]
    have hlog_le : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
    calc Real.exp (-β * x) * |Real.sin x| * Real.log x
        ≤ Real.exp (-β * x) * 1 * x := by
          gcongr
          · exact Real.log_nonneg hx1
          · exact Real.abs_sin_le_one x
      _ = Real.exp (-β * x) * x := by ring
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hf_cont hf_deriv hf'_int hf_top
  simp only [f, Real.sin_zero, mul_zero, zero_mul, sub_zero] at hftc
  have hlin : ∫ x in Ioi (0 : ℝ), f' x =
      (∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.cos x * Real.log x) -
        β * (∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.sin x * Real.log x) +
        (∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * (Real.sin x / x)) := by
    dsimp only [f']
    have hsub_int : IntegrableOn (fun x : ℝ ↦
        Real.exp (-β * x) * Real.cos x * Real.log x -
          β * (Real.exp (-β * x) * Real.sin x * Real.log x)) (Ioi 0) :=
      hcos_int.sub (hsin_int.const_mul β)
    have hadd := integral_add hsub_int hsinc_int
    have hsub := integral_sub hcos_int (hsin_int.const_mul β)
    have hmul : ∫ x in Ioi (0 : ℝ), β * (Real.exp (-β * x) * Real.sin x * Real.log x) =
        β * ∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.sin x * Real.log x :=
      integral_const_mul _ _
    rw [hadd, hsub, hmul]
  rw [laplaceSinLogSlice_def]
  linarith

/-! ### Auxiliary Laplace Integral `M(β, ξ)` and Slice `N(η)` (Eqs. (12)–(18)) -/

private lemma integrableOn_exp_neg_mul_pow_mul_trig_mul_log {β : ℝ} (hβ : 0 < β) (ξ : ℝ)
    (n : ℕ) (isSin : Bool) :
    IntegrableOn (fun x : ℝ ↦
        Real.exp (-β * x) * x ^ n * (if isSin then Real.sin (ξ * x) else Real.cos (ξ * x)) *
          Real.log x)
      (Ioi 0) := by
  refine (integrableOn_pow_mul_exp_neg_mul_abs_log hβ n).mono'
    (by fun_prop : Measurable _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow,
    abs_of_pos hx]
  have htrig : |if isSin then Real.sin (ξ * x) else Real.cos (ξ * x)| ≤ 1 := by
    cases isSin <;> simp [Real.abs_cos_le_one, Real.abs_sin_le_one]
  calc Real.exp (-β * x) * x ^ n *
          |if isSin then Real.sin (ξ * x) else Real.cos (ξ * x)| * |Real.log x|
      ≤ Real.exp (-β * x) * x ^ n * 1 * |Real.log x| := by gcongr
    _ = x ^ n * Real.exp (-β * x) * |Real.log x| := by ring

private lemma hasDerivAt_laplaceSinLog_fst {β : ℝ} (hβ : 0 < β) (ξ : ℝ) :
    HasDerivAt (fun b : ℝ ↦ laplaceSinLog b ξ)
      (-∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * x * Real.sin (ξ * x) * Real.log x) β := by
  let F : ℝ → ℝ → ℝ := fun b x ↦ Real.exp (-b * x) * Real.sin (ξ * x) * Real.log x
  let F' : ℝ → ℝ → ℝ := fun b x ↦ -(Real.exp (-b * x) * x * Real.sin (ξ * x) * Real.log x)
  have hint0 : Integrable (F β) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_neg_mul_sin_mul_log hβ ξ
  have hint1 : Integrable (F' β) (volume.restrict (Ioi 0)) := by
    have h : Integrable (fun x : ℝ ↦
        Real.exp (-β * x) * x * Real.sin (ξ * x) * Real.log x) (volume.restrict (Ioi 0)) := by
      simpa [IntegrableOn, pow_one] using
        integrableOn_exp_neg_mul_pow_mul_trig_mul_log hβ ξ 1 true
    exact h.neg
  have hbd : Integrable (fun x : ℝ ↦ x ^ 1 * Real.exp (-(β / 2) * x) * |Real.log x|)
      (volume.restrict (Ioi 0)) :=
    integrableOn_pow_mul_exp_neg_mul_abs_log (half_pos hβ) 1
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Ioi_mem_nhds (half_lt_self hβ))
    (Eventually.of_forall fun b ↦ (by fun_prop : Measurable (F b)).aestronglyMeasurable)
    hint0 hint1.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) b (hb : β / 2 < b)
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos hx, pow_one]
      have hexp : Real.exp (-b * x) ≤ Real.exp (-(β / 2) * x) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc Real.exp (-b * x) * x * |Real.sin (ξ * x)| * |Real.log x|
          ≤ Real.exp (-(β / 2) * x) * x * 1 * |Real.log x| := by
            gcongr; exact Real.abs_sin_le_one _
        _ = x * Real.exp (-(β / 2) * x) * |Real.log x| := by ring)
    hbd
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ b _
      dsimp only [F, F']
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * x)) (-x * Real.exp (-b * x)) b := by
        have h := ((hasDerivAt_id' b).fun_neg.mul_const x).exp
        simpa [neg_mul] using h.congr_deriv (by ring)
      exact ((h1.mul_const (Real.sin (ξ * x))).mul_const (Real.log x)).congr_deriv (by ring))
  rw [show (∫ x in Ioi (0 : ℝ), F' β x) =
      -∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * x * Real.sin (ξ * x) * Real.log x from
    integral_neg _] at hdiff
  simpa [laplaceSinLog_def, F] using hdiff.2

private lemma hasDerivAt_laplaceSinLog_fst_snd {β : ℝ} (hβ : 0 < β) (ξ : ℝ) :
    HasDerivAt (fun b : ℝ ↦ deriv (fun b' : ℝ ↦ laplaceSinLog b' ξ) b)
      (∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * x ^ 2 * Real.sin (ξ * x) * Real.log x) β := by
  let G : ℝ → ℝ :=
    fun b ↦ -∫ x in Ioi (0 : ℝ), Real.exp (-b * x) * x * Real.sin (ξ * x) * Real.log x
  have hcongr : (fun b : ℝ ↦ deriv (fun b' : ℝ ↦ laplaceSinLog b' ξ) b) =ᶠ[𝓝 β] G := by
    filter_upwards [Ioi_mem_nhds hβ] with b (hb : 0 < b)
    exact (hasDerivAt_laplaceSinLog_fst hb ξ).deriv
  let F : ℝ → ℝ → ℝ := fun b x ↦ Real.exp (-b * x) * x * Real.sin (ξ * x) * Real.log x
  let F' : ℝ → ℝ → ℝ := fun b x ↦ -(Real.exp (-b * x) * x ^ 2 * Real.sin (ξ * x) * Real.log x)
  have hint0 : Integrable (F β) (volume.restrict (Ioi 0)) := by
    simpa [IntegrableOn, F, pow_one] using
      integrableOn_exp_neg_mul_pow_mul_trig_mul_log hβ ξ 1 true
  have hint1 : Integrable (F' β) (volume.restrict (Ioi 0)) := by
    have h : Integrable (fun x : ℝ ↦
        Real.exp (-β * x) * x ^ 2 * Real.sin (ξ * x) * Real.log x) (volume.restrict (Ioi 0)) := by
      simpa [IntegrableOn] using integrableOn_exp_neg_mul_pow_mul_trig_mul_log hβ ξ 2 true
    exact h.neg
  have hbd : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(β / 2) * x) * |Real.log x|)
      (volume.restrict (Ioi 0)) :=
    integrableOn_pow_mul_exp_neg_mul_abs_log (half_pos hβ) 2
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Ioi_mem_nhds (half_lt_self hβ))
    (Eventually.of_forall fun b ↦ (by fun_prop : Measurable (F b)).aestronglyMeasurable)
    hint0 hint1.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) b (hb : β / 2 < b)
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_pow, abs_of_pos hx]
      have hexp : Real.exp (-b * x) ≤ Real.exp (-(β / 2) * x) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc Real.exp (-b * x) * x ^ 2 * |Real.sin (ξ * x)| * |Real.log x|
          ≤ Real.exp (-(β / 2) * x) * x ^ 2 * 1 * |Real.log x| := by
            gcongr; exact Real.abs_sin_le_one _
        _ = x ^ 2 * Real.exp (-(β / 2) * x) * |Real.log x| := by ring)
    hbd
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ b _
      dsimp only [F, F']
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * x)) (-x * Real.exp (-b * x)) b := by
        have h := ((hasDerivAt_id' b).fun_neg.mul_const x).exp
        simpa [neg_mul] using h.congr_deriv (by ring)
      exact (((h1.mul_const x).mul_const (Real.sin (ξ * x))).mul_const (Real.log x)).congr_deriv
        (by ring))
  rw [show (∫ x in Ioi (0 : ℝ), F' β x) =
      -∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * x ^ 2 * Real.sin (ξ * x) * Real.log x from
    integral_neg _] at hdiff
  exact (hdiff.2.neg.congr_deriv (neg_neg _)).congr_of_eventuallyEq hcongr

private lemma hasDerivAt_laplaceSinLog_snd {β : ℝ} (hβ : 0 < β) (ξ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ laplaceSinLog β s)
      (∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * x * Real.cos (ξ * x) * Real.log x) ξ := by
  let F : ℝ → ℝ → ℝ := fun s x ↦ Real.exp (-β * x) * Real.sin (s * x) * Real.log x
  let F' : ℝ → ℝ → ℝ := fun s x ↦ Real.exp (-β * x) * x * Real.cos (s * x) * Real.log x
  have hint0 : Integrable (F ξ) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_neg_mul_sin_mul_log hβ ξ
  have hint1 : Integrable (F' ξ) (volume.restrict (Ioi 0)) := by
    simpa [IntegrableOn, F', pow_one] using
      integrableOn_exp_neg_mul_pow_mul_trig_mul_log hβ ξ 1 false
  have hbd : Integrable (fun x : ℝ ↦ x ^ 1 * Real.exp (-β * x) * |Real.log x|)
      (volume.restrict (Ioi 0)) :=
    integrableOn_pow_mul_exp_neg_mul_abs_log hβ 1
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    univ_mem
    (Eventually.of_forall fun s ↦ (by fun_prop : Measurable (F s)).aestronglyMeasurable)
    hint0 hint1.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) s _
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos hx, pow_one]
      calc Real.exp (-β * x) * x * |Real.cos (s * x)| * |Real.log x|
          ≤ Real.exp (-β * x) * x * 1 * |Real.log x| := by
            gcongr; exact Real.abs_cos_le_one _
        _ = x * Real.exp (-β * x) * |Real.log x| := by ring)
    hbd
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ s _
      dsimp only [F, F']
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (t * x)) (Real.cos (s * x) * x) s :=
        ((hasDerivAt_id' s).mul_const x).sin.congr_deriv (by ring)
      exact (((h1.const_mul (Real.exp (-β * x))).mul_const (Real.log x))).congr_deriv (by ring))
  simpa [laplaceSinLog_def, F, F'] using hdiff.2

private lemma hasDerivAt_laplaceSinLog_snd_snd {β : ℝ} (hβ : 0 < β) (ξ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun s' : ℝ ↦ laplaceSinLog β s') s)
      (-∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * x ^ 2 * Real.sin (ξ * x) * Real.log x) ξ := by
  let G : ℝ → ℝ := fun s ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * x * Real.cos (s * x) * Real.log x
  have hcongr : (fun s : ℝ ↦ deriv (fun s' : ℝ ↦ laplaceSinLog β s') s) =ᶠ[𝓝 ξ] G :=
    Eventually.of_forall fun s ↦ (hasDerivAt_laplaceSinLog_snd hβ s).deriv
  let F : ℝ → ℝ → ℝ := fun s x ↦ Real.exp (-β * x) * x * Real.cos (s * x) * Real.log x
  let F' : ℝ → ℝ → ℝ := fun s x ↦ -(Real.exp (-β * x) * x ^ 2 * Real.sin (s * x) * Real.log x)
  have hint0 : Integrable (F ξ) (volume.restrict (Ioi 0)) := by
    simpa [IntegrableOn, F, pow_one] using
      integrableOn_exp_neg_mul_pow_mul_trig_mul_log hβ ξ 1 false
  have hint1 : Integrable (F' ξ) (volume.restrict (Ioi 0)) := by
    have h : Integrable (fun x : ℝ ↦
        Real.exp (-β * x) * x ^ 2 * Real.sin (ξ * x) * Real.log x) (volume.restrict (Ioi 0)) := by
      simpa [IntegrableOn] using integrableOn_exp_neg_mul_pow_mul_trig_mul_log hβ ξ 2 true
    exact h.neg
  have hbd : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-β * x) * |Real.log x|)
      (volume.restrict (Ioi 0)) :=
    integrableOn_pow_mul_exp_neg_mul_abs_log hβ 2
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    univ_mem
    (Eventually.of_forall fun s ↦ (by fun_prop : Measurable (F s)).aestronglyMeasurable)
    hint0 hint1.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) s _
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_pow, abs_of_pos hx]
      calc Real.exp (-β * x) * x ^ 2 * |Real.sin (s * x)| * |Real.log x|
          ≤ Real.exp (-β * x) * x ^ 2 * 1 * |Real.log x| := by
            gcongr; exact Real.abs_sin_le_one _
        _ = x ^ 2 * Real.exp (-β * x) * |Real.log x| := by ring)
    hbd
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _ s _
      dsimp only [F, F']
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos (t * x)) (-Real.sin (s * x) * x) s :=
        ((hasDerivAt_id' s).mul_const x).cos.congr_deriv (by ring)
      exact (((h1.const_mul (Real.exp (-β * x) * x)).mul_const (Real.log x))).congr_deriv
        (by ring))
  rw [show (∫ x in Ioi (0 : ℝ), F' ξ x) =
      -∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * x ^ 2 * Real.sin (ξ * x) * Real.log x from
    integral_neg _] at hdiff
  exact hdiff.2.congr_of_eventuallyEq hcongr

/-- Laplace equation `M_{ββ} + M_{ξξ} = 0` on `{β > 0} × ℝ` (Eqs. (13)–(14)). -/
theorem harmonic_laplaceSinLog {β : ℝ} (hβ : 0 < β) (ξ : ℝ) :
    deriv (fun b : ℝ ↦ deriv (fun b' : ℝ ↦ laplaceSinLog b' ξ) b) β +
      deriv (fun s : ℝ ↦ deriv (fun s' : ℝ ↦ laplaceSinLog β s') s) ξ = 0 := by
  rw [(hasDerivAt_laplaceSinLog_fst_snd hβ ξ).deriv,
    (hasDerivAt_laplaceSinLog_snd_snd hβ ξ).deriv, add_neg_cancel]

private lemma integral_exp_neg_mul_sin {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-a * x) * Real.sin x = 1 / (1 + a ^ 2) := by
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x) * Real.sin x) (Ioi 0) := by
    refine (integrableOn_exp_neg ha).mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one x)
  let g : ℝ → ℝ := fun x ↦ -(Real.exp (-a * x) * (a * Real.sin x + Real.cos x) / (1 + a ^ 2))
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (Real.exp (-a * x) * Real.sin x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t)) (-a * Real.exp (-a * x)) x :=
      ((hasDerivAt_id' x).const_mul (-a)).exp.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ a * Real.sin t + Real.cos t)
        (a * Real.cos x + (-Real.sin x)) x :=
      ((Real.hasDerivAt_sin x).const_mul a).fun_add (Real.hasDerivAt_cos x)
    refine ((h1.fun_mul h2).div_const (1 + a ^ 2)).fun_neg.congr_deriv ?_
    have hden : 1 + a ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have htop : Tendsto g atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-a * x) * ((|a| + 1) / (1 + a ^ 2)))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).mul_const
        ((|a| + 1) / (1 + a ^ 2))
    refine squeeze_zero_norm' ?_ hexp0
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : 0 < 1 + a ^ 2)]
    have hsc : |a * Real.sin x + Real.cos x| ≤ |a| + 1 := by
      calc |a * Real.sin x + Real.cos x|
          ≤ |a * Real.sin x| + |Real.cos x| := abs_add_le _ _
        _ ≤ |a| * 1 + 1 := by
            rw [abs_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) (abs_nonneg a))
              (Real.abs_cos_le_one x)
        _ = |a| + 1 := by ring
    calc Real.exp (-a * x) * |a * Real.sin x + Real.cos x| / (1 + a ^ 2)
        ≤ Real.exp (-a * x) * (|a| + 1) / (1 + a ^ 2) := by gcongr
      _ = Real.exp (-a * x) * ((|a| + 1) / (1 + a ^ 2)) := by ring
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop
  rw [hftc]
  dsimp only [g]
  simp only [mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, zero_add, one_mul,
    sub_neg_eq_add]

/-- Scaling identity in the first quadrant `β > 0, ξ > 0` (Eq. (15)):
`M(β, ξ) = ξ⁻¹ N(β / ξ) - ξ log(ξ) / (β^2 + ξ^2)`. -/
theorem laplaceSinLog_scaling {β ξ : ℝ} (hβ : 0 < β) (hξ : 0 < ξ) :
    laplaceSinLog β ξ =
      ξ⁻¹ * laplaceSinLogSlice (β / ξ) - ξ * Real.log ξ / (β ^ 2 + ξ ^ 2) := by
  rw [laplaceSinLog_def, laplaceSinLogSlice_def]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ Real.exp (-(β / ξ) * u) * Real.sin u * Real.log (u / ξ)) (0 : ℝ) hξ
  simp only [mul_zero] at hsub
  have heq1 : (∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * Real.sin (ξ * x) * Real.log x) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-(β / ξ) * (ξ * x)) * Real.sin (ξ * x) *
        Real.log ((ξ * x) / ξ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [mul_div_cancel_left₀ x hξ.ne', show -(β / ξ) * (ξ * x) = -β * x by field_simp [hξ.ne']]
  rw [heq1, hsub, smul_eq_mul]
  have hint1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(β / ξ) * u) * Real.sin u * Real.log u)
      (Ioi 0) := by
    simpa using integrableOn_exp_neg_mul_sin_mul_log (div_pos hβ hξ) 1
  have hint2 : IntegrableOn (fun u : ℝ ↦ (Real.exp (-(β / ξ) * u) * Real.sin u) * Real.log ξ)
      (Ioi 0) := by
    refine ((integrableOn_exp_neg (div_pos hβ hξ)).mul_const (|Real.log ξ|)).mono'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(β / ξ) * u) * |Real.sin u| * |Real.log ξ|
        ≤ Real.exp (-(β / ξ) * u) * 1 * |Real.log ξ| := by gcongr; exact Real.abs_sin_le_one u
      _ = Real.exp (-(β / ξ) * u) * |Real.log ξ| := by ring
  have heq2 : (∫ u in Ioi (0 : ℝ), Real.exp (-(β / ξ) * u) * Real.sin u * Real.log (u / ξ)) =
      ∫ u in Ioi (0 : ℝ), (Real.exp (-(β / ξ) * u) * Real.sin u * Real.log u -
        (Real.exp (-(β / ξ) * u) * Real.sin u) * Real.log ξ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [Real.log_div hu.ne' hξ.ne']
    ring
  rw [heq2, integral_sub hint1 hint2, integral_mul_const,
    integral_exp_neg_mul_sin (div_pos hβ hξ)]
  have hden : β ^ 2 + ξ ^ 2 ≠ 0 := by positivity
  field_simp [hξ.ne', hden]
  ring

private lemma hasDerivAt_laplaceSinLogSlice {η : ℝ} (hη : 0 < η) :
    HasDerivAt laplaceSinLogSlice
      (-∫ x in Ioi (0 : ℝ), Real.exp (-η * x) * x * Real.sin x * Real.log x) η := by
  have hslice : laplaceSinLogSlice = fun b' : ℝ ↦ laplaceSinLog b' 1 := by
    ext b'
    simp only [laplaceSinLogSlice_def, laplaceSinLog_def, one_mul]
  rw [hslice]
  simpa using hasDerivAt_laplaceSinLog_fst hη 1

private lemma hasDerivAt_deriv_laplaceSinLogSlice {η : ℝ} (hη : 0 < η) :
    HasDerivAt (deriv laplaceSinLogSlice)
      (∫ x in Ioi (0 : ℝ), Real.exp (-η * x) * x ^ 2 * Real.sin x * Real.log x) η := by
  have hslice : laplaceSinLogSlice = fun b' : ℝ ↦ laplaceSinLog b' 1 := by
    ext b'
    simp only [laplaceSinLogSlice_def, laplaceSinLog_def, one_mul]
  rw [hslice]
  simpa using hasDerivAt_laplaceSinLog_fst_snd hη 1

/-- Inhomogeneous second-order ODE satisfied by `N(η) = M(η, 1)` on `η > 0` (Eq. (16)):
`((1 + η^2) N(η))'' = (1 + η^2)⁻¹ - 4 (1 + η^2)^(-2)`. -/
theorem deriv_deriv_mul_laplaceSinLogSlice {η : ℝ} (hη : 0 < η) :
    deriv (deriv (fun s : ℝ ↦ (1 + s ^ 2) * laplaceSinLogSlice s)) η =
      (1 + η ^ 2)⁻¹ - 4 * (1 + η ^ 2) ^ (-2 : ℤ) := by
  let N1 := deriv laplaceSinLogSlice η
  let N2 := deriv (deriv laplaceSinLogSlice) η
  have hN_d : ∀ {t : ℝ}, 0 < t → HasDerivAt laplaceSinLogSlice (deriv laplaceSinLogSlice t) t :=
    fun {t} ht ↦ (hasDerivAt_laplaceSinLogSlice ht).deriv ▸ hasDerivAt_laplaceSinLogSlice ht
  have hN1_d : ∀ {t : ℝ}, 0 < t →
      HasDerivAt (deriv laplaceSinLogSlice) (deriv (deriv laplaceSinLogSlice) t) t :=
    fun {t} ht ↦ (hasDerivAt_deriv_laplaceSinLogSlice ht).deriv ▸
      hasDerivAt_deriv_laplaceSinLogSlice ht
  let A_fn : ℝ → ℝ := fun s ↦ s⁻¹ * laplaceSinLogSlice (η / s)
  let A_fn' : ℝ → ℝ := fun s ↦
    -(s ^ 2)⁻¹ * laplaceSinLogSlice (η / s) - η * (s ^ 3)⁻¹ * deriv laplaceSinLogSlice (η / s)
  let B_fn : ℝ → ℝ := fun s ↦ (s * Real.log s) * (η ^ 2 + s ^ 2)⁻¹
  let B_fn' : ℝ → ℝ := fun s ↦
    (Real.log s + 1) * (η ^ 2 + s ^ 2)⁻¹ +
      (s * Real.log s) * (-2 * s * ((η ^ 2 + s ^ 2) ^ 2)⁻¹)
  have hA1 : ∀ {s : ℝ}, 0 < s → HasDerivAt A_fn (A_fn' s) s := by
    intro s hs
    have hd_inv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs.ne'
    have hd_arg : HasDerivAt (fun t : ℝ ↦ η / t) (-η / s ^ 2) s := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hs.ne').const_mul η
    have hd_N : HasDerivAt (fun t : ℝ ↦ laplaceSinLogSlice (η / t))
        (deriv laplaceSinLogSlice (η / s) * (-η / s ^ 2)) s :=
      (hN_d (div_pos hη hs)).comp s hd_arg
    refine (hd_inv.fun_mul hd_N).congr_deriv ?_
    dsimp only [A_fn']
    field_simp [hs.ne']
    ring
  have hA2 : HasDerivAt A_fn' (2 * laplaceSinLogSlice η + 4 * η * N1 + η ^ 2 * N2) 1 := by
    have hd_s2 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)⁻¹) 2 1 := by
      have h := ((hasDerivAt_pow 2 (1 : ℝ)).inv (by norm_num : (1 : ℝ) ^ 2 ≠ 0)).fun_neg
      convert h using 1; norm_num
    have hd_s3 : HasDerivAt (fun t : ℝ ↦ η * (t ^ 3)⁻¹) (-3 * η) 1 := by
      have h := ((hasDerivAt_pow 3 (1 : ℝ)).inv (by norm_num : (1 : ℝ) ^ 3 ≠ 0)).const_mul η
      convert h using 1; norm_num; ring
    have hd_arg : HasDerivAt (fun t : ℝ ↦ η / t) (-η) 1 := by
      have h := (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).const_mul η
      convert h using 1 <;> simp [div_eq_mul_inv]
    have hd_N : HasDerivAt (fun t : ℝ ↦ laplaceSinLogSlice (η / t)) (N1 * (-η)) 1 :=
      (by simpa [N1] using hN_d hη : HasDerivAt laplaceSinLogSlice N1 (η / 1)).comp 1 hd_arg
    have hd_N1 : HasDerivAt (fun t : ℝ ↦ deriv laplaceSinLogSlice (η / t)) (N2 * (-η)) 1 :=
      (by simpa [N2] using hN1_d hη :
        HasDerivAt (deriv laplaceSinLogSlice) N2 (η / 1)).comp 1 hd_arg
    refine ((hd_s2.fun_mul hd_N).fun_sub (hd_s3.fun_mul hd_N1)).congr_deriv ?_
    simp only [div_one, inv_one, one_pow, mul_one, N1]
    ring
  have hB1 : ∀ {s : ℝ}, 0 < s → HasDerivAt B_fn (B_fn' s) s := by
    intro s hs
    have hd_slog : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log s + 1) s := by
      refine ((hasDerivAt_id' s).fun_mul (Real.hasDerivAt_log hs.ne')).congr_deriv ?_
      field_simp [hs.ne']
    have hden_ne : η ^ 2 + s ^ 2 ≠ 0 := by positivity
    have hd_den : HasDerivAt (fun t : ℝ ↦ η ^ 2 + t ^ 2) (2 * s) s := by
      simpa using ((hasDerivAt_pow 2 s).const_add (η ^ 2))
    have hd_inv : HasDerivAt (fun t : ℝ ↦ (η ^ 2 + t ^ 2)⁻¹)
        (-2 * s * ((η ^ 2 + s ^ 2) ^ 2)⁻¹) s := by
      refine (hd_den.inv hden_ne).congr_deriv ?_
      ring
    exact hd_slog.fun_mul hd_inv
  have hB2 : HasDerivAt B_fn' ((1 + η ^ 2)⁻¹ - 4 * (1 + η ^ 2) ^ (-2 : ℤ)) 1 := by
    have hd_log1 : HasDerivAt (fun t : ℝ ↦ Real.log t + 1) 1 1 := by
      simpa using (Real.hasDerivAt_log one_ne_zero).add_const (1 : ℝ)
    have hden1 : η ^ 2 + (1 : ℝ) ^ 2 ≠ 0 := by positivity
    have hd_inv1 : HasDerivAt (fun t : ℝ ↦ (η ^ 2 + t ^ 2)⁻¹)
        (-2 * ((η ^ 2 + 1) ^ 2)⁻¹) 1 := by
      have hd_den : HasDerivAt (fun t : ℝ ↦ η ^ 2 + t ^ 2) 2 1 := by
        convert (hasDerivAt_pow 2 (1 : ℝ)).const_add (η ^ 2) using 1; norm_num
      convert hd_den.inv hden1 using 1; ring
    have hd_slog1 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) 1 1 :=
      ((hasDerivAt_id' (1 : ℝ)).fun_mul (Real.hasDerivAt_log one_ne_zero)).congr_deriv (by simp)
    have hd_tail : HasDerivAt (fun t : ℝ ↦ -2 * t * ((η ^ 2 + t ^ 2) ^ 2)⁻¹)
        ((-2) * ((η ^ 2 + 1) ^ 2)⁻¹ + (-2) * (-(2 * (η ^ 2 + 1) * 2) / ((η ^ 2 + 1) ^ 2) ^ 2))
        1 := by
      have hd_lin : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) 1 := by
        simpa using (hasDerivAt_id' (1 : ℝ)).const_mul (-2 : ℝ)
      have hd_sq : HasDerivAt (fun t : ℝ ↦ (η ^ 2 + t ^ 2) ^ 2) (2 * (η ^ 2 + 1) * 2) 1 := by
        have hd_den : HasDerivAt (fun t : ℝ ↦ η ^ 2 + t ^ 2) 2 1 := by
          convert (hasDerivAt_pow 2 (1 : ℝ)).const_add (η ^ 2) using 1; norm_num
        convert hd_den.pow 2 using 1; ring
      convert hd_lin.fun_mul (hd_sq.inv (pow_ne_zero 2 hden1)) using 1
      simp
    refine ((hd_log1.fun_mul hd_inv1).fun_add (hd_slog1.fun_mul hd_tail)).congr_deriv ?_
    simp only [Real.log_one, zero_add, one_pow, mul_one, one_mul, zero_mul, add_zero]
    rw [zpow_neg, show (1 + η ^ 2 : ℝ) = η ^ 2 + 1 by ring]
    norm_num
    ring
  have hM_snd_congr : (fun s : ℝ ↦ deriv (fun s' : ℝ ↦ laplaceSinLog η s') s) =ᶠ[𝓝 1]
      (fun s : ℝ ↦ A_fn' s - B_fn' s) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s (hs : 0 < s)
    have hscale : (fun s' : ℝ ↦ laplaceSinLog η s') =ᶠ[𝓝 s] (fun s' : ℝ ↦ A_fn s' - B_fn s') := by
      filter_upwards [Ioi_mem_nhds hs] with s' (hs' : 0 < s')
      exact laplaceSinLog_scaling hη hs'
    rw [hscale.deriv_eq]
    exact ((hA1 hs).fun_sub (hB1 hs)).deriv
  have hM_snd_snd : deriv (fun s : ℝ ↦ deriv (fun s' : ℝ ↦ laplaceSinLog η s') s) 1 =
      (2 * laplaceSinLogSlice η + 4 * η * N1 + η ^ 2 * N2) -
        ((1 + η ^ 2)⁻¹ - 4 * (1 + η ^ 2) ^ (-2 : ℤ)) :=
    ((hA2.fun_sub hB2).congr_of_eventuallyEq hM_snd_congr).deriv
  have hharm := harmonic_laplaceSinLog hη 1
  have hM_fst_fst : deriv (fun b : ℝ ↦ deriv (fun b' : ℝ ↦ laplaceSinLog b' 1) b) η = N2 := by
    have hslice : laplaceSinLogSlice = fun b' : ℝ ↦ laplaceSinLog b' 1 := by
      ext b'
      simp only [laplaceSinLogSlice_def, laplaceSinLog_def, one_mul]
    dsimp only [N2]
    rw [hslice]
  rw [hM_fst_fst, hM_snd_snd] at hharm
  let H1 : ℝ → ℝ := fun s ↦ 2 * s * laplaceSinLogSlice s + (1 + s ^ 2) * deriv laplaceSinLogSlice s
  have hH_congr : deriv (fun s : ℝ ↦ (1 + s ^ 2) * laplaceSinLogSlice s) =ᶠ[𝓝 η] H1 := by
    filter_upwards [Ioi_mem_nhds hη] with s (hs : 0 < s)
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s).const_add (1 : ℝ)
    exact (hd1.fun_mul (hN_d hs)).deriv
  have hH2 : HasDerivAt H1 (2 * laplaceSinLogSlice η + 4 * η * N1 + (1 + η ^ 2) * N2) η := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 η := by
      simpa using (hasDerivAt_id' η).const_mul (2 : ℝ)
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * η) η := by
      simpa using (hasDerivAt_pow 2 η).const_add (1 : ℝ)
    refine ((hd1.fun_mul (hN_d hη)).fun_add (hd2.fun_mul (hN1_d hη))).congr_deriv ?_
    dsimp only [N1, N2]
    ring
  rw [(hH2.congr_of_eventuallyEq hH_congr).deriv]
  linarith

/-- Closed-form integration of Eq. (16) on `η > 0` (Eq. (17)): there exist constants `C, D : ℝ`
such that `N(η) = (C + D η - (1/2) log(1 + η^2) - η arctan(η)) / (1 + η^2)` for all `η > 0`. -/
theorem exists_constants_laplaceSinLogSlice_eq :
    ∃ C D : ℝ, ∀ {η : ℝ}, 0 < η →
      laplaceSinLogSlice η =
        (C + D * η - (1 / 2) * Real.log (1 + η ^ 2) - η * Real.arctan η) / (1 + η ^ 2) := by
  let P : ℝ → ℝ := fun η ↦ -(1 / 2) * Real.log (1 + η ^ 2) - η * Real.arctan η
  let P1 : ℝ → ℝ := fun η ↦ -Real.arctan η - 2 * η * (1 + η ^ 2)⁻¹
  have hP_d : ∀ η : ℝ, HasDerivAt P (P1 η) η := by
    intro η
    have hden : 1 + η ^ 2 ≠ 0 := by positivity
    have hd_den : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * η) η := by
      simpa using (hasDerivAt_pow 2 η).const_add (1 : ℝ)
    have hd_log : HasDerivAt (fun t : ℝ ↦ -(1 / 2) * Real.log (1 + t ^ 2))
        (-(1 / 2) * ((1 + η ^ 2)⁻¹ * (2 * η))) η :=
      ((Real.hasDerivAt_log hden).comp η hd_den).const_mul (-(1 / 2))
    have hd_arc : HasDerivAt (fun t : ℝ ↦ t * Real.arctan t)
        (1 * Real.arctan η + η * (1 + η ^ 2)⁻¹) η :=
      (hasDerivAt_id' η).fun_mul (Real.hasDerivAt_arctan' η)
    refine (hd_log.fun_sub hd_arc).congr_deriv ?_
    dsimp only [P1]
    ring
  have hP1_d : ∀ η : ℝ, HasDerivAt P1 ((1 + η ^ 2)⁻¹ - 4 * (1 + η ^ 2) ^ (-2 : ℤ)) η := by
    intro η
    have hden : 1 + η ^ 2 ≠ 0 := by positivity
    have hd_arc : HasDerivAt (fun t : ℝ ↦ -Real.arctan t) (-(1 + η ^ 2)⁻¹) η :=
      (Real.hasDerivAt_arctan' η).fun_neg
    have hd_lin : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 η := by
      simpa using (hasDerivAt_id' η).const_mul (2 : ℝ)
    have hd_den : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * η) η := by
      simpa using (hasDerivAt_pow 2 η).const_add (1 : ℝ)
    have hd_inv : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (-(2 * η) / (1 + η ^ 2) ^ 2) η :=
      hd_den.inv hden
    refine (hd_arc.fun_sub (hd_lin.fun_mul hd_inv)).congr_deriv ?_
    rw [zpow_neg]
    field_simp [hden]
    ring
  let Q : ℝ → ℝ := fun η ↦ (1 + η ^ 2) * laplaceSinLogSlice η - P η
  have hQ_diff : DifferentiableOn ℝ Q (Ioi 0) := by
    intro η (hη : 0 < η)
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * η) η := by
      simpa using (hasDerivAt_pow 2 η).const_add (1 : ℝ)
    exact ((hd1.fun_mul (hasDerivAt_laplaceSinLogSlice hη)).fun_sub (hP_d η)).differentiableAt
      |>.differentiableWithinAt
  have hderivQ_congr : ∀ {η : ℝ}, 0 < η → deriv Q =ᶠ[𝓝 η]
      (fun t : ℝ ↦ deriv (fun s : ℝ ↦ (1 + s ^ 2) * laplaceSinLogSlice s) t - P1 t) := by
    intro η hη
    filter_upwards [Ioi_mem_nhds hη] with t (ht : 0 < t)
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
    have hN := hasDerivAt_laplaceSinLogSlice ht
    have hN1 : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) * laplaceSinLogSlice s)
        (2 * t * laplaceSinLogSlice t + (1 + t ^ 2) * deriv laplaceSinLogSlice t) t := by
      simpa [hN.deriv] using hd1.fun_mul hN
    rw [show deriv (fun s : ℝ ↦ (1 + s ^ 2) * laplaceSinLogSlice s) t =
        2 * t * laplaceSinLogSlice t + (1 + t ^ 2) * deriv laplaceSinLogSlice t from hN1.deriv]
    exact (hN1.fun_sub (hP_d t)).deriv
  have hN2_deriv : ∀ {η : ℝ}, 0 < η →
      HasDerivAt (deriv (fun s : ℝ ↦ (1 + s ^ 2) * laplaceSinLogSlice s))
        (deriv (deriv (fun s : ℝ ↦ (1 + s ^ 2) * laplaceSinLogSlice s)) η) η := by
    intro η hη
    let H1 : ℝ → ℝ :=
      fun s ↦ 2 * s * laplaceSinLogSlice s + (1 + s ^ 2) * deriv laplaceSinLogSlice s
    have hH_congr : deriv (fun s : ℝ ↦ (1 + s ^ 2) * laplaceSinLogSlice s) =ᶠ[𝓝 η] H1 := by
      filter_upwards [Ioi_mem_nhds hη] with s (hs : 0 < s)
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s).const_add (1 : ℝ)
      have hN := hasDerivAt_laplaceSinLogSlice hs
      simpa [H1, hN.deriv] using (hd1.fun_mul hN).deriv
    have hd_2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 η := by
      simpa using (hasDerivAt_id' η).const_mul (2 : ℝ)
    have hd_sq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * η) η := by
      simpa using (hasDerivAt_pow 2 η).const_add (1 : ℝ)
    have hH2 := (hd_2t.fun_mul (hasDerivAt_laplaceSinLogSlice hη)).fun_add
      (hd_sq.fun_mul (hasDerivAt_deriv_laplaceSinLogSlice hη))
    have hd := hH2.congr_of_eventuallyEq hH_congr
    rw [hd.deriv]
    exact hd
  have hQ1_diff : DifferentiableOn ℝ (deriv Q) (Ioi 0) := by
    intro η (hη : 0 < η)
    exact (((hN2_deriv hη).fun_sub (hP1_d η)).congr_of_eventuallyEq
      (hderivQ_congr hη)).differentiableAt.differentiableWithinAt
  have hQ2_zero : (Ioi (0 : ℝ)).EqOn (deriv (deriv Q)) 0 := by
    intro η (hη : 0 < η)
    simp only [Pi.zero_apply]
    rw [(((hN2_deriv hη).fun_sub (hP1_d η)).congr_of_eventuallyEq (hderivQ_congr hη)).deriv,
      deriv_deriv_mul_laplaceSinLogSlice hη, sub_self]
  obtain ⟨D, hD⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
    hQ1_diff hQ2_zero
  let R_fn : ℝ → ℝ := fun η ↦ Q η - D * η
  have hR_diff : DifferentiableOn ℝ R_fn (Ioi 0) :=
    hQ_diff.sub ((differentiableOn_id).const_mul D)
  have hR1_zero : (Ioi (0 : ℝ)).EqOn (deriv R_fn) 0 := by
    intro η (hη : 0 < η)
    have hdQ : HasDerivAt Q (deriv Q η) η :=
      (hQ_diff.differentiableAt (Ioi_mem_nhds hη)).hasDerivAt
    have hdD : HasDerivAt (fun t : ℝ ↦ D * t) D η := by
      simpa using (hasDerivAt_id' η).const_mul D
    simp only [Pi.zero_apply]
    rw [(hdQ.fun_sub hdD).deriv, hD η hη, sub_self]
  obtain ⟨C, hC⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
    hR_diff hR1_zero
  refine ⟨C, D, fun {η} hη ↦ ?_⟩
  have hEq : Q η - D * η = C := hC η hη
  have hden : 1 + η ^ 2 ≠ 0 := by positivity
  dsimp only [Q, P] at hEq
  rw [eq_div_iff hden]
  linarith

/-- Vanishing of `β M(β, 1) = β N(β)` as `β ↓ 0+` (Eq. (18)). -/
theorem tendsto_mul_laplaceSinLogSlice :
    Tendsto (fun β : ℝ ↦ β * laplaceSinLogSlice β) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, D, hN⟩ := exists_constants_laplaceSinLogSlice_eq
  let rhs : ℝ → ℝ := fun β ↦
    β * ((C + D * β - (1 / 2) * Real.log (1 + β ^ 2) - β * Real.arctan β) / (1 + β ^ 2))
  have hcont : Continuous rhs := by
    dsimp only [rhs]
    refine continuous_id.mul (Continuous.div ?_ (continuous_const.add (continuous_pow 2))
      fun β ↦ by positivity)
    exact ((continuous_const.add (continuous_const.mul continuous_id)).sub
      (continuous_const.mul ((continuous_const.add (continuous_pow 2)).log
        fun β ↦ show (1 : ℝ) + β ^ 2 ≠ 0 by positivity))).sub
      (continuous_id.mul Real.continuous_arctan)
  have hlim : Tendsto rhs (𝓝[>] 0) (𝓝 0) := by
    have h0 : ContinuousAt rhs 0 := hcont.continuousAt
    simpa [rhs] using h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  rw [hN hβ]

/-! ### Abel-Regularized Sine Integral -/

/-- Exact closed form `∫₀^∞ e^{-β x} (sin x / x) dx = π / 2 - arctan(β)` for `β > 0`. -/
theorem integral_exp_neg_mul_sin_div_eq {β : ℝ} (hβ : 0 < β) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * (Real.sin x / x) = Real.pi / 2 - Real.arctan β := by
  let I : ℝ → ℝ := fun b ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-b * x) * (Real.sin x / x)
  have hI_deriv : ∀ b ∈ Ioi (0 : ℝ), HasDerivAt I (-(1 + b ^ 2)⁻¹) b := by
    intro b (hb : 0 < b)
    let F : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-t * x) * (Real.sin x / x)
    let F' : ℝ → ℝ → ℝ := fun t x ↦ -(Real.exp (-t * x) * Real.sin x)
    have hint0 : Integrable (F b) (volume.restrict (Ioi 0)) :=
      integrableOn_exp_neg_mul_sin_div hb
    have hint1 : Integrable (F' b) (volume.restrict (Ioi 0)) := by
      refine (integrableOn_exp_neg hb).mono'
        (by fun_prop : Measurable (F' b)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      dsimp only [F']
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one x)
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (Ioi_mem_nhds (half_lt_self hb))
      (Eventually.of_forall fun t ↦ (by fun_prop : Measurable (F t)).aestronglyMeasurable)
      hint0 hint1.aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) t (ht : b / 2 < t)
        dsimp only [F']
        rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-t * x) ≤ Real.exp (-(b / 2) * x) :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc Real.exp (-t * x) * |Real.sin x|
            ≤ Real.exp (-(b / 2) * x) * 1 := by gcongr; exact Real.abs_sin_le_one x
          _ = Real.exp (-(b / 2) * x) := mul_one _)
      (integrableOn_exp_neg (half_pos hb))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) t _
        dsimp only [F, F']
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * x)) (-x * Real.exp (-t * x)) t := by
          have h := ((hasDerivAt_id' t).fun_neg.mul_const x).exp
          simpa [neg_mul] using h.congr_deriv (by ring)
        refine (h1.mul_const (Real.sin x / x)).congr_deriv ?_
        field_simp [hx.ne'])
    have hval : ∫ x in Ioi (0 : ℝ), F' b x = -(1 + b ^ 2)⁻¹ := by
      dsimp only [F']
      rw [integral_neg, integral_exp_neg_mul_sin hb, one_div]
    rw [hval] at hdiff
    exact hdiff.2
  let J : ℝ → ℝ := fun b ↦ Real.pi / 2 - Real.arctan b
  have hJ_deriv : ∀ b : ℝ, HasDerivAt J (-(1 + b ^ 2)⁻¹) b := fun b ↦ by
    simpa [J] using (Real.hasDerivAt_arctan' b).const_sub (Real.pi / 2)
  have hdiff_on : DifferentiableOn ℝ (fun b : ℝ ↦ I b - J b) (Ioi 0) :=
    fun b hb ↦ ((hI_deriv b hb).fun_sub (hJ_deriv b)).differentiableAt.differentiableWithinAt
  have hderiv_zero : (Ioi (0 : ℝ)).EqOn (deriv (fun b : ℝ ↦ I b - J b)) 0 := by
    intro b hb
    simp only [Pi.zero_apply]
    rw [((hI_deriv b hb).fun_sub (hJ_deriv b)).deriv, sub_self]
  obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi 0).isPreconnected
    hdiff_on hderiv_zero
  have hI_top : Tendsto I atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b (hb : 0 < b)
    dsimp only [I]
    calc ‖∫ x in Ioi (0 : ℝ), Real.exp (-b * x) * (Real.sin x / x)‖
        ≤ ∫ x in Ioi (0 : ℝ), ‖Real.exp (-b * x) * (Real.sin x / x)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-b * x) := by
          refine setIntegral_mono_on (integrableOn_exp_neg_mul_sin_div hb).norm
            (integrableOn_exp_neg hb) measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hx]
          exact mul_le_of_le_one_right (Real.exp_pos _).le
            ((div_le_one hx).mpr (Real.abs_sin_le_abs.trans_eq (abs_of_pos hx)))
      _ = b⁻¹ := integral_exp_neg_eq hb
  have hJ_top : Tendsto J atTop (𝓝 0) := by
    have h1 := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have hsub := (tendsto_const_nhds (x := Real.pi / 2)).sub h1
    simpa [J] using hsub
  have hconst_lim : Tendsto (fun _ : ℝ ↦ c) atTop (𝓝 0) := by
    have hsub : Tendsto (fun b : ℝ ↦ I b - J b) atTop (𝓝 0) := by
      simpa using hI_top.sub hJ_top
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    exact hc b hb
  have hc0 : c = 0 := tendsto_nhds_unique tendsto_const_nhds hconst_lim
  have hEq : I β - J β = 0 := hc0 ▸ hc β hβ
  dsimp only [I, J] at hEq
  linarith

/-- Abel-regularized sine integral limit `∫₀^∞ e^{-β x} (sin x / x) dx → π / 2` as `β ↓ 0+`. -/
theorem tendsto_integral_exp_neg_mul_sin_div :
    Tendsto (fun β : ℝ ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-β * x) * (Real.sin x / x))
      (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
  have h0 : ContinuousAt Real.arctan 0 := Real.continuous_arctan.continuousAt
  have hlim : Tendsto (fun β : ℝ ↦ Real.pi / 2 - Real.arctan β) (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    have h1 := (tendsto_const_nhds (x := Real.pi / 2)).sub
      (h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    simpa using h1
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
  exact (integral_exp_neg_mul_sin_div_eq hβ).symm

end Papers.arxiv_2001_11987

end
