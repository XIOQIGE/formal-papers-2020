module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Vasudevarao Allu,
   Himadri Halder, "Improved Bohr inequalities for certain class of harmonic univalent
   functions", arXiv:2012.07837, https://arxiv.org/abs/2012.07837v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07837.ExtremalFunction

import PaperLib.Analysis.Complex.PositiveRealPart
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Sharp Coefficient, Derivative, Jacobian, Growth, and Univalence Estimates on $P_H^0(M)$

This module proves Lemma 1.4 (sharp Maclaurin coefficient inequalities
$|a_n| + |b_n| \le 2M / (n(n - 1))$), the derivative and complex Jacobian upper bounds,
Lemma 1.5 (sharp upper and lower growth bounds on `Metric.ball (0 : ℂ) 1`),
close-to-convex univalence and sense-preservation on `Metric.ball (0 : ℂ) 1` for
`0 < M ≤ 1 / (2 * Real.log 2)`, and loss of injectivity of `extremalFunction M` on
`Metric.ball (0 : ℂ) 1` whenever `M > 1 / (2 * Real.log 2)`.

## Main declarations

* `Papers.arxiv_2012_07837.IsInHarmonicClassP0.norm_analyticCoeff_add_norm_coanalyticCoeff_le`,
  `Papers.arxiv_2012_07837.IsInHarmonicClassP0.abs_norm_sub_norm_le`,
  `Papers.arxiv_2012_07837.IsInHarmonicClassP0.norm_analyticCoeff_le`,
  `Papers.arxiv_2012_07837.IsInHarmonicClassP0.norm_coanalyticCoeff_le`,
  `Papers.arxiv_2012_07837.norm_analyticCoeff_add_norm_coanalyticCoeff_extremalFunction`: sharp
  coefficient inequalities and sharpness on `extremalFunction M`.
* `Papers.arxiv_2012_07837.IsInHarmonicClassP0.norm_deriv_add_norm_deriv_le`,
  `Papers.arxiv_2012_07837.IsInHarmonicClassP0.abs_complexJacobian_le`,
  `Papers.arxiv_2012_07837.norm_deriv_extremalFunction_ofReal`: derivative and complex Jacobian
  upper bounds (unconditional for all `M > 0`).
* `Papers.arxiv_2012_07837.IsInHarmonicClassP0.norm_le`,
  `Papers.arxiv_2012_07837.IsInHarmonicClassP0.norm_le_tsum`,
  `Papers.arxiv_2012_07837.IsInHarmonicClassP0.re_conj_mul_ge`,
  `Papers.arxiv_2012_07837.IsInHarmonicClassP0.norm_ge`,
  `Papers.arxiv_2012_07837.IsInHarmonicClassP0.norm_ge_tsum`: upper and lower growth estimates.
* `Papers.arxiv_2012_07837.IsInHarmonicClassP0.injOn_ball_of_le`,
  `Papers.arxiv_2012_07837.IsInHarmonicClassP0.isSensePreservingOn_of_le`,
  `Papers.arxiv_2012_07837.not_injOn_extremalFunction_ball_of_gt`: exact univalence threshold
  `0 < M ≤ 1 / (2 * Real.log 2)`.

## Source correspondence

In `Ahamed-Allu-Halder-P2.tex` (`arXiv:2012.07837v1`):
* Lemma 1.4 (lines 308–319):
  `IsInHarmonicClassP0.norm_analyticCoeff_add_norm_coanalyticCoeff_le`,
  `IsInHarmonicClassP0.abs_norm_sub_norm_le`, `IsInHarmonicClassP0.norm_analyticCoeff_le`,
  `IsInHarmonicClassP0.norm_coanalyticCoeff_le`,
  `norm_analyticCoeff_add_norm_coanalyticCoeff_extremalFunction`.
* Lemma 1.5 and  (lines 320–327):
  `IsInHarmonicClassP0.norm_le`, `IsInHarmonicClassP0.norm_le_tsum`,
  `IsInHarmonicClassP0.re_conj_mul_ge`, `IsInHarmonicClassP0.norm_ge`,
  `IsInHarmonicClassP0.norm_ge_tsum`.
*  (lines 739–741): `IsInHarmonicClassP0.norm_deriv_add_norm_deriv_le`,
  `IsInHarmonicClassP0.abs_complexJacobian_le`, `norm_deriv_extremalFunction_ofReal`.

## Formalization Notes

1. In  (line 552), the lower growth bound from  is misquoted with an
   extraneous factor of `2` inside the series; `IsInHarmonicClassP0.norm_ge_tsum` proves the sharp
   bound without the extra factor.
2. In  (line 740), the intermediate inequality $|J_f(z)| \le |h'(z)|^2 - |g'(z)|^2$
   only holds when $J_f(z) \ge 0$ (which fails on $\mathcal{P}_{\mathcal{H}}^0(M)$ when
   $M > 1 / (2 \ln 2)$); `IsInHarmonicClassP0.abs_complexJacobian_le` proves the target upper bound
   $|J_f(z)| \le (1 - 2M \ln(1 - |z|))^2$ unconditionally for all $M > 0$ via
   $||h'|^2 - |g'|^2| \le (|h'| + |g'|)^2$.
3. Although the title and abstract describe $\mathcal{P}_{\mathcal{H}}^0(M)$ for all $M > 0$ as a
   univalent class, `IsInHarmonicClassP0.injOn_ball_of_le` and
   `not_injOn_extremalFunction_ball_of_gt` show that univalence holds on the whole class if and
   only if $0 < M \le 1 / (2 \ln 2)$.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2012_07837

private lemma taylorCoeffAtZero_id_mul_iteratedDeriv_two {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) {n : ℕ} (hn : 2 ≤ n) :
    Complex.taylorCoeffAtZero (fun z ↦ z * iteratedDeriv 2 H z) (n - 1) =
      (n : ℂ) * ((n : ℂ) - 1) * Complex.taylorCoeffAtZero H n := by
  have hdiff : DifferentiableOn ℂ H (ball (0 : ℂ) 1) := hH.differentiableOn
  have hdiff' : DifferentiableOn ℂ (deriv H) (ball (0 : ℂ) 1) := hH.deriv.differentiableOn
  have hdiff'' : DifferentiableOn ℂ (iteratedDeriv 2 H) (ball (0 : ℂ) 1) := by
    have heq : EqOn (iteratedDeriv 2 H) (deriv (deriv H)) (ball (0 : ℂ) 1) := fun z _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hH.deriv.deriv.differentiableOn.congr heq
  have hderiv_H : ∀ k : ℕ, Complex.taylorCoeffAtZero (iteratedDeriv 2 H) k =
      ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * Complex.taylorCoeffAtZero H (k + 2) := by
    intro k
    have heq : EqOn (iteratedDeriv 2 H) (deriv (deriv H)) (ball (0 : ℂ) 1) := fun z _ ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [Complex.taylorCoeffAtZero_congr heq k, Complex.taylorCoeffAtZero_deriv hdiff' k,
      Complex.taylorCoeffAtZero_deriv hdiff (k + 1)]
    push_cast
    ring
  have hsum_prod : ∀ z ∈ ball (0 : ℂ) 1,
      HasSum (fun m : ℕ ↦
        (if m = 0 then (0 : ℂ) else Complex.taylorCoeffAtZero (iteratedDeriv 2 H) (m - 1)) * z ^ m)
        (z * iteratedDeriv 2 H z) := by
    intro z hz
    have h0 := (Complex.hasSum_taylorCoeffAtZero_mul_pow hdiff'' hz).mul_left z
    have h1 : HasSum (fun k : ℕ ↦ Complex.taylorCoeffAtZero (iteratedDeriv 2 H) k * z ^ (k + 1))
        (z * iteratedDeriv 2 H z) := h0.congr_fun fun k ↦ by rw [pow_succ']; ring
    rw [← hasSum_nat_add_iff' 1]
    simpa using h1
  let c : ℕ → ℂ := fun m ↦
    if m = 0 then (0 : ℂ) else Complex.taylorCoeffAtZero (iteratedDeriv 2 H) (m - 1)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hp : HasFPowerSeriesAt (fun z ↦ z * iteratedDeriv 2 H z) p 0 := hasFPowerSeriesAt_iff.mpr <|
    (eventually_of_mem (ball_mem_nhds 0 zero_lt_one) hsum_prod).mono fun z hz ↦ by
      rw [zero_add]
      exact hz.congr_fun fun m ↦ by
        dsimp [p]
        rw [FormalMultilinearSeries.coeff_ofScalars]
        ring
  have hcoeff : Complex.taylorCoeffAtZero (fun z ↦ z * iteratedDeriv 2 H z) (n - 1) =
      c (n - 1) := by
    simpa [p, Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using congrArg
      (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff (n - 1))
      (hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp)
  rw [hcoeff]
  dsimp [c]
  rw [ite_eq_right (by omega : n - 1 ≠ 0)]
  have hidx : n - 1 - 1 + 2 = n := by omega
  rw [hderiv_H (n - 1 - 1), hidx]
  have hc1 : ((n - 1 - 1 + 2 : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast hidx
  have hc2 : ((n - 1 - 1 + 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
    have hnat : n - 1 - 1 + 1 = n - 1 := by omega
    rw [hnat, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hc2]

private lemma isNormalizedCaratheodory_one_add_div_of_re_gt {M : ℝ} (hM : 0 < M) {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hre : ∀ z ∈ ball (0 : ℂ) 1, -M < (z * iteratedDeriv 2 H z).re) :
    Complex.IsNormalizedCaratheodory (fun z ↦ 1 + (z * iteratedDeriv 2 H z) / (M : ℂ)) := by
  have hdiff : DifferentiableOn ℂ (fun z ↦ 1 + (z * iteratedDeriv 2 H z) / (M : ℂ))
      (ball (0 : ℂ) 1) := by
    have h2 : DifferentiableOn ℂ (iteratedDeriv 2 H) (ball (0 : ℂ) 1) :=
      hH.deriv.deriv.differentiableOn.congr fun z _ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (differentiableOn_const 1).add ((differentiableOn_id.mul h2).div_const _)
  rw [Complex.isNormalizedCaratheodory_iff, Complex.isCaratheodoryOnDisc_iff]
  refine ⟨⟨hdiff, fun z hz ↦ ?_⟩, by simp⟩
  rw [Complex.add_re, Complex.one_re, Complex.div_ofReal_re]
  have hdiv : -1 < (z * iteratedDeriv 2 H z).re / M := by
    rw [lt_div_iff₀ hM]
    linarith [hre z hz]
  linarith

private lemma norm_sub_mul_le_of_isInHarmonicClassP0 {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {u : ℂ} (hu : ‖u‖ = 1) {n : ℕ} (hn : 2 ≤ n) :
    ‖analyticCoeff f n - u * coanalyticCoeff f n‖ ≤
      2 * M / ((n : ℝ) * ((n : ℝ) - 1)) := by
  obtain ⟨hM, _, hineq⟩ := hf
  let H : ℂ → ℂ := fun z ↦ analyticPart f z - u * coanalyticPart f z
  have hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) :=
    (analyticOnNhd_analyticPart f).sub (analyticOnNhd_const.mul (analyticOnNhd_coanalyticPart f))
  have hH2 : ∀ z ∈ ball (0 : ℂ) 1,
      iteratedDeriv 2 H z =
        iteratedDeriv 2 (analyticPart f) z - u * iteratedDeriv 2 (coanalyticPart f) z := by
    intro z hz
    have h1 : deriv H =ᶠ[𝓝 z]
        fun w ↦ deriv (analyticPart f) w - u * deriv (coanalyticPart f) w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have haw := (analyticOnNhd_analyticPart f w hw).differentiableAt
      have hbw := (analyticOnNhd_coanalyticPart f w hw).differentiableAt
      exact (haw.hasDerivAt.sub (hbw.hasDerivAt.const_mul u)).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_one, h1.deriv_eq]
    have ha' := (analyticOnNhd_analyticPart f).deriv z hz |>.differentiableAt
    have hb' := (analyticOnNhd_coanalyticPart f).deriv z hz |>.differentiableAt
    rw [iteratedDeriv_succ', iteratedDeriv_one, iteratedDeriv_succ', iteratedDeriv_one]
    exact (ha'.hasDerivAt.sub (hb'.hasDerivAt.const_mul u)).deriv
  have hre : ∀ z ∈ ball (0 : ℂ) 1, -M < (z * iteratedDeriv 2 H z).re := by
    intro z hz
    have hmain := hineq z hz
    rw [hH2 z hz, mul_sub, Complex.sub_re]
    have hnorm_u : ‖z * (u * iteratedDeriv 2 (coanalyticPart f) z)‖ =
        ‖z * iteratedDeriv 2 (coanalyticPart f) z‖ := by
      rw [show z * (u * iteratedDeriv 2 (coanalyticPart f) z) =
        u * (z * iteratedDeriv 2 (coanalyticPart f) z) by ring, norm_mul, hu, one_mul]
    have hre_le := Complex.re_le_norm (z * (u * iteratedDeriv 2 (coanalyticPart f) z))
    rw [hnorm_u] at hre_le
    linarith
  let p : ℂ → ℂ := fun z ↦ 1 + (z * iteratedDeriv 2 H z) / (M : ℂ)
  have hp : Complex.IsNormalizedCaratheodory p :=
    isNormalizedCaratheodory_one_add_div_of_re_gt hM hH hre
  have hbound := hp.norm_iteratedDeriv_zero_div_factorial_le (n := n - 1) (by omega)
  have hp_coeff : iteratedDeriv (n - 1) p 0 / (((n - 1).factorial : ℕ) : ℂ) =
      Complex.taylorCoeffAtZero p (n - 1) := by
    rw [Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm]
  have hp_taylor : Complex.taylorCoeffAtZero p (n - 1) =
      Complex.taylorCoeffAtZero (fun z ↦ z * iteratedDeriv 2 H z) (n - 1) / (M : ℂ) := by
    have hfun : p = fun z ↦ 1 + (M : ℂ)⁻¹ * (z * iteratedDeriv 2 H z) := by
      ext z; dsimp [p]; ring
    have hdiff : DifferentiableOn ℂ (fun z ↦ z * iteratedDeriv 2 H z) (ball (0 : ℂ) 1) :=
      differentiableOn_id.mul (hH.deriv.deriv.differentiableOn.congr fun z _ ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one])
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ),
        HasSum (fun k : ℕ ↦
          ((if k = 0 then (1 : ℂ) else 0) +
            (M : ℂ)⁻¹ * Complex.taylorCoeffAtZero (fun w ↦ w * iteratedDeriv 2 H w) k) * z ^ k)
          (p z) := by
      filter_upwards [ball_mem_nhds 0 zero_lt_one] with z hz
      have hs1 : HasSum (fun k : ℕ ↦ (if k = 0 then (1 : ℂ) else 0) * z ^ k) 1 := by
        refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun k ↦ ?_
        rcases k with _ | k <;> simp
      have hs2 := (Complex.hasSum_taylorCoeffAtZero_mul_pow hdiff hz).mul_left ((M : ℂ)⁻¹)
      have htot := hs1.add hs2
      rw [hfun]
      exact htot.congr_fun fun k ↦ by ring
    let q := FormalMultilinearSeries.ofScalars ℂ fun k ↦
      (if k = 0 then (1 : ℂ) else 0) +
        (M : ℂ)⁻¹ * Complex.taylorCoeffAtZero (fun w ↦ w * iteratedDeriv 2 H w) k
    have hqp : HasFPowerSeriesAt p q 0 := hasFPowerSeriesAt_iff.mpr <| hev.mono fun z hz ↦ by
      rw [zero_add]
      exact hz.congr_fun fun k ↦ by
        dsimp [q]
        rw [FormalMultilinearSeries.coeff_ofScalars]
        ring
    have hc : Complex.taylorCoeffAtZero p (n - 1) =
        (if n - 1 = 0 then (1 : ℂ) else 0) +
          (M : ℂ)⁻¹ * Complex.taylorCoeffAtZero (fun w ↦ w * iteratedDeriv 2 H w) (n - 1) := by
      simpa [q, Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using congrArg
        (fun s : FormalMultilinearSeries ℂ ℂ ℂ ↦ s.coeff (n - 1))
        (hqp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hqp)
    rw [hc, ite_eq_right (by omega : n - 1 ≠ 0), zero_add, div_eq_inv_mul]
  have hH_taylor : Complex.taylorCoeffAtZero H n =
      analyticCoeff f n - u * coanalyticCoeff f n := by
    let q := FormalMultilinearSeries.ofScalars ℂ fun k ↦
      analyticCoeff f k - u * coanalyticCoeff f k
    have hqp : HasFPowerSeriesAt H q 0 := hasFPowerSeriesAt_iff.mpr <|
      (eventually_of_mem (ball_mem_nhds 0 zero_lt_one) fun z hz ↦
        (hasSum_analyticCoeff_mul_pow f hz).sub
          ((hasSum_coanalyticCoeff_mul_pow f hz).mul_left u)).mono fun z hz ↦ by
            rw [zero_add]
            exact hz.congr_fun fun k ↦ by
              dsimp [q]
              rw [FormalMultilinearSeries.coeff_ofScalars]
              ring
    simpa [q, Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using congrArg
      (fun s : FormalMultilinearSeries ℂ ℂ ℂ ↦ s.coeff n)
      (hqp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hqp)
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  rw [hp_coeff, hp_taylor, taylorCoeffAtZero_id_mul_iteratedDeriv_two hH hn, hH_taylor,
    norm_div, norm_mul, norm_mul, Complex.norm_of_nonneg hM.le,
    show (n : ℂ) = (((n : ℝ) : ℂ)) from rfl,
    show (((n : ℝ) : ℂ) - 1) = (((n : ℝ) - 1 : ℝ) : ℂ) from by push_cast; rfl,
    Complex.norm_of_nonneg (Nat.cast_nonneg n),
    Complex.norm_of_nonneg (sub_nonneg.mpr h1n)] at hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  rw [div_le_iff₀ hM] at hbound
  rw [le_div_iff₀ hn_pos]
  linarith

/-- Sharp sum of coefficient moduli for `IsInHarmonicClassP0 M f`:
`|a_n| + |b_n| ≤ 2 * M / (n * (n - 1))` for all `n ≥ 2`. -/
theorem IsInHarmonicClassP0.norm_analyticCoeff_add_norm_coanalyticCoeff_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {n : ℕ} (hn : 2 ≤ n) :
    ‖analyticCoeff f n‖ + ‖coanalyticCoeff f n‖ ≤
      2 * M / ((n : ℝ) * ((n : ℝ) - 1)) := by
  let a := analyticCoeff f n
  let b := coanalyticCoeff f n
  by_cases hb : b = 0
  · have h := norm_sub_mul_le_of_isInHarmonicClassP0 hf (u := 1) (by norm_num) hn
    simpa [a, b, hb] using h
  · by_cases ha : a = 0
    · have h := norm_sub_mul_le_of_isInHarmonicClassP0 hf (u := 1) (by norm_num) hn
      simpa [a, b, ha] using h
    · let u : ℂ := -(a / ‖a‖) * (conj b / ‖b‖)
      have hu : ‖u‖ = 1 := by
        have ha_ne : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
        have hb_ne : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
        dsimp [u]
        rw [norm_mul, norm_neg, norm_div, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg a), Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg b), Complex.norm_conj,
          div_self ha_ne, div_self hb_ne, mul_one]
      have hsub : a - u * b = (1 + ‖b‖ / ‖a‖) * a := by
        have hb_ne : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
        have ha_ne : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
        have hcb : conj b * b = (‖b‖ : ℂ) ^ 2 := Complex.conj_mul' b
        dsimp [u]
        calc
          a - (-(a / (‖a‖ : ℂ)) * (conj b / (‖b‖ : ℂ))) * b
            = a + (a / (‖a‖ : ℂ)) * ((conj b * b) / (‖b‖ : ℂ)) := by ring
          _ = a + (a / (‖a‖ : ℂ)) * ((‖b‖ : ℂ) ^ 2 / (‖b‖ : ℂ)) := by rw [hcb]
          _ = a + (a / (‖a‖ : ℂ)) * (‖b‖ : ℂ) := by
              rw [sq, mul_div_cancel_right₀ _ hb_ne]
          _ = (1 + (‖b‖ : ℂ) / (‖a‖ : ℂ)) * a := by
              field_simp [ha_ne]
      have hnorm : ‖a - u * b‖ = ‖a‖ + ‖b‖ := by
        have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
        have hpos : 0 ≤ 1 + ‖b‖ / ‖a‖ := by positivity
        rw [hsub, show (1 + (‖b‖ : ℂ) / (‖a‖ : ℂ)) = ((1 + ‖b‖ / ‖a‖ : ℝ) : ℂ) by push_cast; rfl,
          norm_mul, Complex.norm_of_nonneg hpos]
        field_simp [ha_pos.ne']
      simpa [a, b, hnorm] using norm_sub_mul_le_of_isInHarmonicClassP0 hf hu hn

/-- Absolute difference of coefficient moduli for `IsInHarmonicClassP0 M f`:
`||a_n| - |b_n|| ≤ 2 * M / (n * (n - 1))` for all `n ≥ 2`. -/
theorem IsInHarmonicClassP0.abs_norm_sub_norm_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {n : ℕ} (hn : 2 ≤ n) :
    |‖analyticCoeff f n‖ - ‖coanalyticCoeff f n‖| ≤
      2 * M / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hadd := hf.norm_analyticCoeff_add_norm_coanalyticCoeff_le hn
  have h1 : |‖analyticCoeff f n‖ - ‖coanalyticCoeff f n‖| ≤
      ‖analyticCoeff f n‖ + ‖coanalyticCoeff f n‖ := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [norm_nonneg (analyticCoeff f n), norm_nonneg (coanalyticCoeff f n)]
  exact h1.trans hadd

/-- Analytic coefficient bound for `IsInHarmonicClassP0 M f`:
`|a_n| ≤ 2 * M / (n * (n - 1))` for all `n ≥ 2`. -/
theorem IsInHarmonicClassP0.norm_analyticCoeff_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {n : ℕ} (hn : 2 ≤ n) :
    ‖analyticCoeff f n‖ ≤ 2 * M / ((n : ℝ) * ((n : ℝ) - 1)) :=
  (le_add_of_nonneg_right (norm_nonneg (coanalyticCoeff f n))).trans
    (hf.norm_analyticCoeff_add_norm_coanalyticCoeff_le hn)

/-- Co-analytic coefficient bound for `IsInHarmonicClassP0 M f`:
`|b_n| ≤ 2 * M / (n * (n - 1))` for all `n ≥ 2`. -/
theorem IsInHarmonicClassP0.norm_coanalyticCoeff_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {n : ℕ} (hn : 2 ≤ n) :
    ‖coanalyticCoeff f n‖ ≤ 2 * M / ((n : ℝ) * ((n : ℝ) - 1)) :=
  (le_add_of_nonneg_left (norm_nonneg (analyticCoeff f n))).trans
    (hf.norm_analyticCoeff_add_norm_coanalyticCoeff_le hn)

/-- Sharpness of the Maclaurin coefficient sum bound on `extremalFunction M` (`0 < M`, `n ≥ 2`). -/
theorem norm_analyticCoeff_add_norm_coanalyticCoeff_extremalFunction {M : ℝ} (hM : 0 < M)
    {n : ℕ} (hn : 2 ≤ n) :
    ‖analyticCoeff (extremalFunction M) n‖ + ‖coanalyticCoeff (extremalFunction M) n‖ =
      2 * M / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  rw [analyticCoeff_extremalFunction, coanalyticCoeff_extremalFunction, norm_zero, add_zero,
    ite_eq_right (by omega : n ≠ 0), ite_eq_right (by omega : n ≠ 1), norm_div, norm_mul,
    Complex.norm_ofNat, Complex.norm_of_nonneg hM.le, norm_mul,
    show (n : ℂ) = (((n : ℝ) : ℂ)) from rfl,
    show (((n : ℝ) : ℂ) - 1) = (((n : ℝ) - 1 : ℝ) : ℂ) from by push_cast; rfl,
    Complex.norm_of_nonneg (Nat.cast_nonneg n),
    Complex.norm_of_nonneg (sub_nonneg.mpr h1n)]

/-- Derivative upper bound: for `IsInHarmonicClassP0 M f` and `z ∈ Metric.ball (0 : ℂ) 1`,
`‖deriv (analyticPart f) z‖ + ‖deriv (coanalyticPart f) z‖ ≤ 1 - 2 * M * Real.log (1 - ‖z‖)`. -/
theorem IsInHarmonicClassP0.norm_deriv_add_norm_deriv_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (analyticPart f) z‖ + ‖deriv (coanalyticPart f) z‖ ≤
      1 - 2 * M * Real.log (1 - ‖z‖) := by
  have hz_abs : |‖z‖| < 1 := by rw [abs_norm]; exact mem_ball_zero_iff.mp hz
  have hdiff_a := (analyticOnNhd_analyticPart f).differentiableOn
  have hdiff_b := (analyticOnNhd_coanalyticPart f).differentiableOn
  have hda : ‖deriv (analyticPart f) z‖ ≤
      1 + ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ‖analyticCoeff f (k + 2)‖ * ‖z‖ ^ (k + 1) := by
    have hmaj := Complex.norm_apply_le_bohrMajorant
      (analyticOnNhd_analyticPart f).deriv.differentiableOn hz
    have hsplit := Complex.bohrMajorant_eq_norm_zero_add_tsum
      (analyticOnNhd_analyticPart f).deriv.differentiableOn hz_abs
    rw [hsplit] at hmaj
    have h0 : deriv (analyticPart f) 0 = 1 :=
      hf.isNormalizedHarmonicZero.analyticPart_and_coanalyticPart_at_zero.2.1
    rw [h0, norm_one] at hmaj
    refine hmaj.trans_eq ?_
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [Complex.taylorCoeffAtZero_deriv hdiff_a (k + 1), norm_mul,
      show ((k + 1 : ℕ) : ℂ) + 1 = (((k + 2 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by positivity)]
    rfl
  have hdb : ‖deriv (coanalyticPart f) z‖ ≤
      ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ‖coanalyticCoeff f (k + 2)‖ * ‖z‖ ^ (k + 1) := by
    have hmaj := Complex.norm_apply_le_bohrMajorant
      (analyticOnNhd_coanalyticPart f).deriv.differentiableOn hz
    have hsplit := Complex.bohrMajorant_eq_norm_zero_add_tsum
      (analyticOnNhd_coanalyticPart f).deriv.differentiableOn hz_abs
    rw [hsplit] at hmaj
    have h0 : deriv (coanalyticPart f) 0 = 0 :=
      hf.isNormalizedHarmonicZero.analyticPart_and_coanalyticPart_at_zero.2.2.2
    rw [h0, norm_zero, zero_add] at hmaj
    refine hmaj.trans_eq ?_
    refine tsum_congr fun k ↦ ?_
    rw [Complex.taylorCoeffAtZero_deriv hdiff_b (k + 1), norm_mul,
      show ((k + 1 : ℕ) : ℂ) + 1 = (((k + 2 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by positivity)]
    rfl
  have hsa :
      Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ‖analyticCoeff f (k + 2)‖ * ‖z‖ ^ (k + 1) := by
    have h := (summable_nat_add_iff 1).mpr
      (Complex.summable_norm_taylorCoeffAtZero_mul_pow
        (analyticOnNhd_analyticPart f).deriv.differentiableOn hz_abs)
    refine h.congr fun k ↦ ?_
    rw [Complex.taylorCoeffAtZero_deriv hdiff_a (k + 1), norm_mul,
      show ((k + 1 : ℕ) : ℂ) + 1 = (((k + 2 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by positivity)]
    rfl
  have hsb :
      Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * ‖coanalyticCoeff f (k + 2)‖ * ‖z‖ ^ (k + 1) := by
    have h := (summable_nat_add_iff 1).mpr
      (Complex.summable_norm_taylorCoeffAtZero_mul_pow
        (analyticOnNhd_coanalyticPart f).deriv.differentiableOn hz_abs)
    refine h.congr fun k ↦ ?_
    rw [Complex.taylorCoeffAtZero_deriv hdiff_b (k + 1), norm_mul,
      show ((k + 1 : ℕ) : ℂ) + 1 = (((k + 2 : ℕ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by positivity)]
    rfl
  have hs_log : HasSum (fun k : ℕ ↦ (2 * M / ((k + 1 : ℕ) : ℝ)) * ‖z‖ ^ (k + 1))
      (-2 * M * Real.log (1 - ‖z‖)) := by
    have h := (Real.hasSum_pow_div_log_of_abs_lt_one hz_abs).mul_left (2 * M)
    have h1 : (fun k : ℕ ↦ 2 * M * (‖z‖ ^ (k + 1) / ((k : ℝ) + 1))) =
        fun k : ℕ ↦ (2 * M / ((k + 1 : ℕ) : ℝ)) * ‖z‖ ^ (k + 1) := by
      ext k; push_cast; ring
    have h2 : 2 * M * -Real.log (1 - ‖z‖) = -2 * M * Real.log (1 - ‖z‖) := by ring
    rwa [h1, h2] at h
  have hsum_le : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) *
      (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) * ‖z‖ ^ (k + 1)) ≤
      -2 * M * Real.log (1 - ‖z‖) := by
    rw [← hs_log.tsum_eq]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) ?_ hs_log.summable
    · have hk := hf.norm_analyticCoeff_add_norm_coanalyticCoeff_le (n := k + 2) (by omega)
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2 : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by positivity
      have hterm : ((k + 2 : ℕ) : ℝ) * (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) ≤
          2 * M / ((k + 1 : ℕ) : ℝ) := by
        have hk_cast : (((k + 2 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hk_cast] at hk
        calc
          ((k + 2 : ℕ) : ℝ) * (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖)
            ≤ ((k + 2 : ℕ) : ℝ) * (2 * M / (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hk hk2
          _ = 2 * M / ((k + 1 : ℕ) : ℝ) := by
              have hk2_ne : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hk2_ne, hk1.ne']
      exact mul_le_mul_of_nonneg_right hterm (pow_nonneg (norm_nonneg z) _)
    · exact (hsa.add hsb).congr fun k ↦ by ring
  have hcomb : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ‖analyticCoeff f (k + 2)‖ * ‖z‖ ^ (k + 1)) +
      (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) * ‖coanalyticCoeff f (k + 2)‖ * ‖z‖ ^ (k + 1)) =
      ∑' k : ℕ, ((k + 2 : ℕ) : ℝ) *
        (‖analyticCoeff f (k + 2)‖ + ‖coanalyticCoeff f (k + 2)‖) * ‖z‖ ^ (k + 1) := by
    rw [← hsa.tsum_add hsb]
    refine tsum_congr fun k ↦ by ring
  linarith

/-- **Complex Jacobian upper bound** on $P_H^0(M)$ (unconditional for all
`M > 0`): `|Complex.complexJacobian f z| ≤ (1 - 2 * M * Real.log (1 - ‖z‖)) ^ 2` for all
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsInHarmonicClassP0.abs_complexJacobian_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    |Complex.complexJacobian f z| ≤ (1 - 2 * M * Real.log (1 - ‖z‖)) ^ 2 := by
  rw [complexJacobian_eq_analyticPart_coanalyticPart hf.isNormalizedHarmonicZero.1.1 hz]
  have ha_nn : 0 ≤ ‖deriv (analyticPart f) z‖ := norm_nonneg _
  have hb_nn : 0 ≤ ‖deriv (coanalyticPart f) z‖ := norm_nonneg _
  have h1 : |‖deriv (analyticPart f) z‖ ^ 2 - ‖deriv (coanalyticPart f) z‖ ^ 2| ≤
      (‖deriv (analyticPart f) z‖ + ‖deriv (coanalyticPart f) z‖) ^ 2 := by
    rw [abs_sub_le_iff]
    constructor <;> nlinarith
  have h2 := hf.norm_deriv_add_norm_deriv_le hz
  exact h1.trans (pow_le_pow_left₀ (add_nonneg ha_nn hb_nn) h2 2)

/-- Sharpness of derivative and Jacobian upper bounds on `extremalFunction M` at `z = (r : ℂ)`
for `0 ≤ r < 1` and `0 < M`. -/
theorem norm_deriv_extremalFunction_ofReal {M r : ℝ} (hM : 0 < M) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖deriv (extremalFunction M) (r : ℂ)‖ = 1 - 2 * M * Real.log (1 - r) ∧
      |Complex.complexJacobian (extremalFunction M) (r : ℂ)| =
        (1 - 2 * M * Real.log (1 - r)) ^ 2 := by
  have hz_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0]; exact hr1
  have hder : deriv (extremalFunction M) (r : ℂ) = ((1 - 2 * M * Real.log (1 - r) : ℝ) : ℂ) := by
    rw [deriv_extremalFunction (one_sub_mem_slitPlane_of_mem_ball hz_mem),
      show (1 - (r : ℂ)) = ((1 - r : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log (by linarith)]
    push_cast; ring
  have hpos : 0 ≤ 1 - 2 * M * Real.log (1 - r) := by
    have hlog : Real.log (1 - r) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    nlinarith [hM]
  have hn : ‖deriv (extremalFunction M) (r : ℂ)‖ = 1 - 2 * M * Real.log (1 - r) := by
    rw [hder, Complex.norm_of_nonneg hpos]
  refine ⟨hn, ?_⟩
  rw [Complex.complexJacobian_of_differentiableAt
    ((analyticOnNhd_extremalFunction M) _ hz_mem).differentiableAt, hn,
    abs_of_nonneg (sq_nonneg _)]

/-- Upper growth bound (series form): for `IsInHarmonicClassP0 M f` and
`z ∈ Metric.ball (0 : ℂ) 1`,
`‖f z‖ ≤ ‖z‖ + 2 * M * ∑' n : ℕ, ‖z‖ ^ (n + 2) / ((n + 2) * (n + 1))`. -/
theorem IsInHarmonicClassP0.norm_le_tsum {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ‖z‖ + 2 * M *
      ∑' n : ℕ, ‖z‖ ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
  have hz_abs : |‖z‖| < 1 := by rw [abs_norm]; exact mem_ball_zero_iff.mp hz
  have hdecomp := hf.isNormalizedHarmonicZero.eq_add_tsum_add_conj_tsum hz
  have h_sum_a : Summable fun n : ℕ ↦ ‖analyticCoeff f (n + 2) * z ^ (n + 2)‖ := by
    have h := (summable_nat_add_iff 2).mpr
      (Complex.summable_norm_taylorCoeffAtZero_mul_pow
        (analyticOnNhd_analyticPart f).differentiableOn hz_abs)
    exact h.congr fun n ↦ by simp [analyticCoeff_def, norm_pow]
  have h_sum_b : Summable fun n : ℕ ↦ ‖coanalyticCoeff f (n + 2) * z ^ (n + 2)‖ := by
    have h := (summable_nat_add_iff 2).mpr
      (Complex.summable_norm_taylorCoeffAtZero_mul_pow
        (analyticOnNhd_coanalyticPart f).differentiableOn hz_abs)
    exact h.congr fun n ↦ by simp [coanalyticCoeff_def, norm_pow]
  have h_log := hasSum_pow_div_nat_mul_log hz_abs
  have h_bound : ‖f z‖ ≤ ‖z‖ +
      ∑' n : ℕ, (‖analyticCoeff f (n + 2)‖ + ‖coanalyticCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) := by
    have htri : ‖z + (∑' n : ℕ, analyticCoeff f (n + 2) * z ^ (n + 2)) +
          conj (∑' n : ℕ, coanalyticCoeff f (n + 2) * z ^ (n + 2))‖ ≤
        ‖z‖ + (‖∑' n : ℕ, analyticCoeff f (n + 2) * z ^ (n + 2)‖ +
          ‖∑' n : ℕ, coanalyticCoeff f (n + 2) * z ^ (n + 2)‖) := by
      have h1 := norm_add_le (z + ∑' n : ℕ, analyticCoeff f (n + 2) * z ^ (n + 2))
        (conj (∑' n : ℕ, coanalyticCoeff f (n + 2) * z ^ (n + 2)))
      have h2 := norm_add_le z (∑' n : ℕ, analyticCoeff f (n + 2) * z ^ (n + 2))
      rw [Complex.norm_conj] at h1
      linarith
    have hts : (∑' n : ℕ, ‖analyticCoeff f (n + 2) * z ^ (n + 2)‖) +
        (∑' n : ℕ, ‖coanalyticCoeff f (n + 2) * z ^ (n + 2)‖) =
        ∑' n : ℕ, (‖analyticCoeff f (n + 2)‖ + ‖coanalyticCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2) := by
      rw [← h_sum_a.tsum_add h_sum_b]
      refine tsum_congr fun n ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, add_mul]
    rw [hdecomp, ← hts]
    have hnorm_le : ‖∑' n : ℕ, analyticCoeff f (n + 2) * z ^ (n + 2)‖ +
        ‖∑' n : ℕ, coanalyticCoeff f (n + 2) * z ^ (n + 2)‖ ≤
        ∑' n : ℕ, ‖analyticCoeff f (n + 2) * z ^ (n + 2)‖ +
          ∑' n : ℕ, ‖coanalyticCoeff f (n + 2) * z ^ (n + 2)‖ :=
      add_le_add (norm_tsum_le_tsum_norm h_sum_a) (norm_tsum_le_tsum_norm h_sum_b)
    linarith
  have h_tail : (∑' n : ℕ, (‖analyticCoeff f (n + 2)‖ + ‖coanalyticCoeff f (n + 2)‖) *
      ‖z‖ ^ (n + 2)) ≤
      2 * M * ∑' n : ℕ, ‖z‖ ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ (h_log.summable.mul_left (2 * M))
    · have hn := hf.norm_analyticCoeff_add_norm_coanalyticCoeff_le (n := n + 2) (by omega)
      have hcast : (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) =
          (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by push_cast; ring
      rw [hcast] at hn
      calc
        (‖analyticCoeff f (n + 2)‖ + ‖coanalyticCoeff f (n + 2)‖) * ‖z‖ ^ (n + 2)
          ≤ (2 * M / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) * ‖z‖ ^ (n + 2) :=
            mul_le_mul_of_nonneg_right hn (pow_nonneg (norm_nonneg z) _)
        _ = 2 * M * (‖z‖ ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) := by ring
    · exact ((summable_nat_add_iff 2).mpr
        (summable_norm_analyticCoeff_add_norm_coanalyticCoeff_mul_pow f hz_abs))
  linarith

/-- Upper growth bound (closed form): for `IsInHarmonicClassP0 M f` and
`z ∈ Metric.ball (0 : ℂ) 1`,
`‖f z‖ ≤ ‖z‖ + 2 * M * (‖z‖ + (1 - ‖z‖) * Real.log (1 - ‖z‖))`. -/
theorem IsInHarmonicClassP0.norm_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ‖z‖ + 2 * M * (‖z‖ + (1 - ‖z‖) * Real.log (1 - ‖z‖)) := by
  have hz_abs : |‖z‖| < 1 := by rw [abs_norm]; exact mem_ball_zero_iff.mp hz
  have hts := hf.norm_le_tsum hz
  rw [tsum_pow_div_nat_mul_eq_log hz_abs] at hts
  exact hts

/-- Radial lower bound on `(deriv H (r • u)).re` for analytic `H` on `Metric.ball (0 : ℂ) 1`
satisfying `H 0 = 0`, `deriv H 0 = 1`, and `-M < (w * iteratedDeriv 2 H w).re`. -/
theorem re_deriv_ge_of_re_id_mul_iteratedDeriv_two_gt {M : ℝ} (hM : 0 < M) {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (hd0 : deriv H 0 = 1)
    (hre : ∀ w ∈ ball (0 : ℂ) 1, -M < (w * iteratedDeriv 2 H w).re)
    {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 - 2 * M * Real.log (1 + r) ≤ (deriv H ((r : ℂ) * u)).re := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · simp [hd0]
  let p : ℂ → ℂ := fun w ↦ 1 + (w * iteratedDeriv 2 H w) / (M : ℂ)
  have hp : Complex.IsNormalizedCaratheodory p :=
    isNormalizedCaratheodory_one_add_div_of_re_gt hM hH hre
  have hp_car : Complex.IsCaratheodoryOnDisc p := (Complex.isNormalizedCaratheodory_iff.mp hp).1
  have hp_zero : p 0 = 1 := (Complex.isNormalizedCaratheodory_iff.mp hp).2
  have hrad : (deriv H ((r : ℂ) * u)).re - 1 =
      ∫ t in (0 : ℝ)..r, (u * deriv (deriv H) ((t : ℂ) * u)).re := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
        HasDerivAt (fun s : ℝ ↦ (deriv H ((s : ℂ) * u)).re)
          (u * deriv (deriv H) ((t : ℂ) * u)).re t := by
      intro t ht
      rw [uIcc_of_le hr0] at ht
      have htu : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1, hu, mul_one]
        exact ht.2.trans_lt hr1
      have hd1 : HasDerivAt (deriv H) (deriv (deriv H) ((t : ℂ) * u)) ((t : ℂ) * u) :=
        (hH.deriv ((t : ℂ) * u) htu).differentiableAt.hasDerivAt
      have hd2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * u) u t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const u
      have hcomp := (hd1.scomp t hd2).congr_deriv (by rw [smul_eq_mul])
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
    have hcont : ContinuousOn (fun t : ℝ ↦ (u * deriv (deriv H) ((t : ℂ) * u)).re) (uIcc 0 r) := by
      rw [uIcc_of_le hr0]
      have htu : ∀ t ∈ Icc (0 : ℝ) r, (t : ℂ) * u ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1, hu, mul_one]
        exact ht.2.trans_lt hr1
      exact Complex.continuous_re.comp_continuousOn
        (continuousOn_const.mul (hH.deriv.deriv.continuousOn.comp (by fun_prop) htu))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    simpa [hd0] using hftc.symm
  have hpt : ∀ t ∈ Ioo (0 : ℝ) r,
      -(2 * M / (1 + t)) ≤ (u * deriv (deriv H) ((t : ℂ) * u)).re := by
    intro t ht
    have htu : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1.le, hu, mul_one]
      exact ht.2.trans hr1
    have hcar := hp_car.re_zero_mul_one_sub_div_one_add_le_re htu
    have hp0 : (p 0).re = 1 := by simp [hp_zero]
    have hnorm_tu : ‖(t : ℂ) * u‖ = t := by
      rw [norm_mul, Complex.norm_of_nonneg ht.1.le, hu, mul_one]
    have hpre : (p ((t : ℂ) * u)).re =
        1 + t * (u * deriv (deriv H) ((t : ℂ) * u)).re / M := by
      have hp_eq : p ((t : ℂ) * u) =
          1 + ((t : ℂ) * (u * deriv (deriv H) ((t : ℂ) * u))) / (M : ℂ) := by
        dsimp [p]
        rw [iteratedDeriv_succ', iteratedDeriv_one]
        ring
      rw [hp_eq, Complex.add_re, Complex.one_re, Complex.div_ofReal_re, Complex.re_ofReal_mul]
    rw [hp0, hnorm_tu, one_mul, hpre] at hcar
    have hdiv : -2 * t / (1 + t) ≤ t * (u * deriv (deriv H) ((t : ℂ) * u)).re / M := by
      have h1t_pos : 0 < 1 + t := by linarith [ht.1]
      have h1 : (1 - t) / (1 + t) - 1 = -2 * t / (1 + t) := by
        field_simp [h1t_pos.ne']; ring
      linarith
    have h2 : t * (-(2 * M / (1 + t))) ≤ t * (u * deriv (deriv H) ((t : ℂ) * u)).re := by
      have h1 : -2 * t / (1 + t) * M = t * (-(2 * M / (1 + t))) := by ring
      have h3 : t * (u * deriv (deriv H) ((t : ℂ) * u)).re / M * M =
          t * (u * deriv (deriv H) ((t : ℂ) * u)).re := by
        field_simp [hM.ne']
      nlinarith [mul_le_mul_of_nonneg_right hdiv hM.le]
    exact le_of_mul_le_mul_left h2 ht.1
  have hint_rhs : ∫ t in (0 : ℝ)..r, -(2 * M / (1 + t)) = -2 * M * Real.log (1 + r) := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) r,
        HasDerivAt (fun s : ℝ ↦ -2 * M * Real.log (1 + s)) (-(2 * M / (1 + t))) t := by
      intro t ht
      rw [uIcc_of_le hr0] at ht
      have h1t : 1 + t ≠ 0 := by linarith [ht.1]
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_log h1t).comp t ((hasDerivAt_id t).const_add 1)
      exact (hlog.const_mul (-2 * M)).congr_deriv (by rw [div_eq_mul_inv]; ring)
    have hcont : ContinuousOn (fun t : ℝ ↦ -(2 * M / (1 + t))) (uIcc 0 r) := by
      rw [uIcc_of_le hr0]
      exact (continuousOn_const.div (by fun_prop) fun t ht ↦ by linarith [ht.1]).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    simpa using hftc
  have hint_le : ∫ t in (0 : ℝ)..r, -(2 * M / (1 + t)) ≤
      ∫ t in (0 : ℝ)..r, (u * deriv (deriv H) ((t : ℂ) * u)).re := by
    have hc_l : ContinuousOn (fun t : ℝ ↦ -(2 * M / (1 + t))) (uIcc 0 r) := by
      rw [uIcc_of_le hr0]
      exact (continuousOn_const.div (by fun_prop) fun t ht ↦ by linarith [ht.1]).neg
    have hc_r : ContinuousOn (fun t : ℝ ↦ (u * deriv (deriv H) ((t : ℂ) * u)).re) (uIcc 0 r) := by
      rw [uIcc_of_le hr0]
      have htu : ∀ t ∈ Icc (0 : ℝ) r, (t : ℂ) * u ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1, hu, mul_one]
        exact ht.2.trans_lt hr1
      exact Complex.continuous_re.comp_continuousOn
        (continuousOn_const.mul (hH.deriv.deriv.continuousOn.comp (by fun_prop) htu))
    refine intervalIntegral.integral_mono_on hr0 hc_l.intervalIntegrable hc_r.intervalIntegrable
      fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with h0_eq | ht0
    · rw [← h0_eq]
      have h0_l : ContinuousWithinAt (fun s : ℝ ↦ -(2 * M / (1 + s))) (Ioo 0 r) 0 :=
        (ContinuousAt.neg (continuousAt_const.div (by fun_prop) (by norm_num))).continuousWithinAt
      have h0_r : ContinuousWithinAt (fun s : ℝ ↦ (u * deriv (deriv H) ((s : ℂ) * u)).re)
          (Ioo 0 r) 0 :=
        (hc_r 0 (by rw [uIcc_of_le hr0]; exact ⟨le_rfl, hr0⟩)).mono
          (by rw [uIcc_of_le hr0]; exact Ioo_subset_Icc_self)
      have hnb : (𝓝[Ioo 0 r] (0 : ℝ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ioo hr_pos.ne]; exact ⟨le_rfl, hr0⟩)
      refine le_of_tendsto_of_tendsto h0_l.tendsto h0_r.tendsto ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hpt s hs
    · rcases eq_or_lt_of_le ht.2 with hr_eq | htr
      · rw [hr_eq]
        have h0_l : ContinuousWithinAt (fun s : ℝ ↦ -(2 * M / (1 + s))) (Ioo 0 r) r :=
          (ContinuousAt.neg (continuousAt_const.div (by fun_prop) (by linarith))).continuousWithinAt
        have h0_r : ContinuousWithinAt (fun s : ℝ ↦ (u * deriv (deriv H) ((s : ℂ) * u)).re)
            (Ioo 0 r) r :=
          (hc_r r (by rw [uIcc_of_le hr0]; exact ⟨hr0, le_rfl⟩)).mono
            (by rw [uIcc_of_le hr0]; exact Ioo_subset_Icc_self)
        have hnb : (𝓝[Ioo 0 r] r).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ioo hr_pos.ne]; exact ⟨hr0, le_rfl⟩)
        refine le_of_tendsto_of_tendsto h0_l.tendsto h0_r.tendsto ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact hpt s hs
      · exact hpt t ⟨ht0, htr⟩
  linarith

private lemma re_deriv_sub_ge_and_re_deriv_add_ge {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) (u : ℂ) (hu : ‖u‖ = 1) (c : ℂ) (hc : ‖c‖ = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    1 - 2 * M * Real.log (1 + r) ≤
      (deriv (fun w ↦ analyticPart f w + c * coanalyticPart f w) ((r : ℂ) * u)).re := by
  obtain ⟨hM, hf_zero, hineq⟩ := hf
  let H : ℂ → ℂ := fun w ↦ analyticPart f w + c * coanalyticPart f w
  have hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) :=
    (analyticOnNhd_analyticPart f).add (analyticOnNhd_const.mul (analyticOnNhd_coanalyticPart f))
  have hd0 : deriv H 0 = 1 := by
    have h1 : deriv H =ᶠ[𝓝 (0 : ℂ)]
        fun w ↦ deriv (analyticPart f) w + c * deriv (coanalyticPart f) w := by
      filter_upwards [ball_mem_nhds 0 zero_lt_one] with w hw
      have haw := (analyticOnNhd_analyticPart f w hw).differentiableAt
      have hbw := (analyticOnNhd_coanalyticPart f w hw).differentiableAt
      exact (haw.hasDerivAt.add (hbw.hasDerivAt.const_mul c)).deriv
    rw [h1.eq_of_nhds]
    obtain ⟨_, hdan0, _, hdco0⟩ := hf_zero.analyticPart_and_coanalyticPart_at_zero
    simp [hdan0, hdco0]
  have hre : ∀ w ∈ ball (0 : ℂ) 1, -M < (w * iteratedDeriv 2 H w).re := by
    intro w hw
    have hH2 : iteratedDeriv 2 H w =
        iteratedDeriv 2 (analyticPart f) w + c * iteratedDeriv 2 (coanalyticPart f) w := by
      have h1 : deriv H =ᶠ[𝓝 w]
          fun y ↦ deriv (analyticPart f) y + c * deriv (coanalyticPart f) y := by
        filter_upwards [isOpen_ball.mem_nhds hw] with y hy
        have hay := (analyticOnNhd_analyticPart f y hy).differentiableAt
        have hby := (analyticOnNhd_coanalyticPart f y hy).differentiableAt
        exact (hay.hasDerivAt.add (hby.hasDerivAt.const_mul c)).deriv
      rw [iteratedDeriv_succ', iteratedDeriv_one, h1.deriv_eq,
        iteratedDeriv_succ', iteratedDeriv_one, iteratedDeriv_succ', iteratedDeriv_one]
      have ha' := ((analyticOnNhd_analyticPart f).deriv w hw).differentiableAt
      have hb' := ((analyticOnNhd_coanalyticPart f).deriv w hw).differentiableAt
      exact (ha'.hasDerivAt.add (hb'.hasDerivAt.const_mul c)).deriv
    rw [hH2, mul_add, Complex.add_re]
    have hnorm : ‖w * (c * iteratedDeriv 2 (coanalyticPart f) w)‖ =
        ‖w * iteratedDeriv 2 (coanalyticPart f) w‖ := by
      rw [show w * (c * iteratedDeriv 2 (coanalyticPart f) w) =
        c * (w * iteratedDeriv 2 (coanalyticPart f) w) by ring, norm_mul, hc, one_mul]
    have hre_ge : -‖w * iteratedDeriv 2 (coanalyticPart f) w‖ ≤
        (w * (c * iteratedDeriv 2 (coanalyticPart f) w)).re := by
      rw [← hnorm]
      exact (abs_le.mp (Complex.abs_re_le_norm _)).1
    linarith [hineq w hw]
  exact re_deriv_ge_of_re_id_mul_iteratedDeriv_two_gt hM hH hd0 hre hu hr0 hr1

/-- Pointwise radial derivative lower bound for `IsInHarmonicClassP0 M f` (for all `M > 0`):
at every `z = t * u` (`0 ≤ t < 1`, `‖u‖ = 1`), `1 - 2 * M * Real.log (1 + t) ≤
(deriv (analyticPart f) (t * u)).re - ‖deriv (coanalyticPart f) (t * u)‖`. -/
theorem IsInHarmonicClassP0.one_sub_two_mul_log_le_re_deriv_sub_norm_deriv {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    1 - 2 * M * Real.log (1 + t) ≤
      (deriv (analyticPart f) ((t : ℂ) * u)).re - ‖deriv (coanalyticPart f) ((t : ℂ) * u)‖ := by
  have htu : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht0, hu, mul_one]; exact ht1
  let b : ℂ := deriv (coanalyticPart f) ((t : ℂ) * u)
  by_cases hb : b = 0
  · have h := re_deriv_sub_ge_and_re_deriv_add_ge hf u hu 1 (by norm_num) ht0 ht1
    have hd : deriv (fun w ↦ analyticPart f w + 1 * coanalyticPart f w) ((t : ℂ) * u) =
        deriv (analyticPart f) ((t : ℂ) * u) + 1 * b :=
      ((analyticOnNhd_analyticPart f _ htu).differentiableAt.hasDerivAt.add
        ((analyticOnNhd_coanalyticPart f _ htu).differentiableAt.hasDerivAt.const_mul 1)).deriv
    rw [hd, hb, mul_zero, add_zero] at h
    simpa [b, hb] using h
  · let c : ℂ := -(conj b / ‖b‖)
    have hc : ‖c‖ = 1 := by
      have hb_ne : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
      dsimp [c]
      rw [norm_neg, norm_div, Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg b),
        div_self hb_ne]
    have h := re_deriv_sub_ge_and_re_deriv_add_ge hf u hu c hc ht0 ht1
    have hd : deriv (fun w ↦ analyticPart f w + c * coanalyticPart f w) ((t : ℂ) * u) =
        deriv (analyticPart f) ((t : ℂ) * u) + c * b :=
      ((analyticOnNhd_analyticPart f _ htu).differentiableAt.hasDerivAt.add
        ((analyticOnNhd_coanalyticPart f _ htu).differentiableAt.hasDerivAt.const_mul c)).deriv
    have hcb : c * b = -(‖b‖ : ℂ) := by
      have hb_ne : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
      dsimp [c]
      calc
        -(conj b / (‖b‖ : ℂ)) * b = -(conj b * b) / (‖b‖ : ℂ) := by ring
        _ = -((‖b‖ : ℂ) ^ 2) / (‖b‖ : ℂ) := by rw [Complex.conj_mul']
        _ = -(‖b‖ : ℂ) := by rw [sq, neg_div, mul_div_cancel_right₀ _ hb_ne]
    rw [hd, hcb, Complex.add_re, Complex.neg_re, Complex.ofReal_re] at h
    exact h

/-- **Pointwise radial inner-product lower bound** for `IsInHarmonicClassP0 M f`
(unconditional for all `M > 0`): for every `z ∈ Metric.ball (0 : ℂ) 1`,
`‖z‖ * (‖z‖ + 2 * M * (‖z‖ - (1 + ‖z‖) * Real.log (1 + ‖z‖))) ≤ (conj z * f z).re`. -/
theorem IsInHarmonicClassP0.re_conj_mul_ge {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ * (‖z‖ + 2 * M * (‖z‖ - (1 + ‖z‖) * Real.log (1 + ‖z‖))) ≤ (conj z * f z).re := by
  by_cases hz0 : z = 0
  · simp [hz0, hf.isNormalizedHarmonicZero.1.2.1]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let u : ℂ := z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_of_nonneg hz_pos.le, div_self hz_pos.ne']
  have hzu : (‖z‖ : ℂ) * u = z := by
    have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
    dsimp [u]; field_simp [hne]
  let h := analyticPart f
  let g := coanalyticPart f
  let ψ : ℝ → ℂ := fun t ↦ conj u * (h ((t : ℂ) * u) + conj (g ((t : ℂ) * u)))
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) ‖z‖,
      HasDerivAt (fun s : ℝ ↦ (ψ s).re)
        ((deriv h ((t : ℂ) * u)).re + (conj u ^ 2 * conj (deriv g ((t : ℂ) * u))).re) t := by
    intro t ht
    rw [uIcc_of_le hz_pos.le] at ht
    have htu : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1, hu, mul_one]
      exact ht.2.trans_lt hz_lt
    have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * u) u t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const u
    have hdh : HasDerivAt (fun s : ℝ ↦ h ((s : ℂ) * u)) (deriv h ((t : ℂ) * u) * u) t :=
      (((analyticOnNhd_analyticPart f _ htu).differentiableAt.hasDerivAt).scomp t
        hline).congr_deriv (by rw [smul_eq_mul, mul_comm])
    have hdg : HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) * u)) (deriv g ((t : ℂ) * u) * u) t :=
      (((analyticOnNhd_coanalyticPart f _ htu).differentiableAt.hasDerivAt).scomp t
        hline).congr_deriv (by rw [smul_eq_mul, mul_comm])
    have hdg_c : HasDerivAt (fun s : ℝ ↦ conj (g ((s : ℂ) * u)))
        (conj (deriv g ((t : ℂ) * u) * u)) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hdg
    have hψ : HasDerivAt ψ (conj u * (deriv h ((t : ℂ) * u) * u +
        conj (deriv g ((t : ℂ) * u) * u))) t := (hdh.add hdg_c).const_mul (conj u)
    have hcuu : conj u * u = 1 := by rw [Complex.conj_mul', hu]; norm_num
    have hre_deriv : (conj u * (deriv h ((t : ℂ) * u) * u +
        conj (deriv g ((t : ℂ) * u) * u))).re =
        (deriv h ((t : ℂ) * u)).re + (conj u ^ 2 * conj (deriv g ((t : ℂ) * u))).re := by
      rw [map_mul, mul_add, Complex.add_re]
      congr 1
      · rw [show conj u * (deriv h ((t : ℂ) * u) * u) = deriv h ((t : ℂ) * u) * (conj u * u) by
          ring, hcuu, mul_one]
      · rw [show conj u * (conj (deriv g ((t : ℂ) * u)) * conj u) =
          conj u ^ 2 * conj (deriv g ((t : ℂ) * u)) by ring]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hψ).congr_deriv hre_deriv
  have hcont_l : ContinuousOn (fun t : ℝ ↦ 1 - 2 * M * Real.log (1 + t)) (uIcc 0 ‖z‖) := by
    rw [uIcc_of_le hz_pos.le]
    refine continuousOn_const.sub (continuousOn_const.mul ?_)
    refine Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) fun t ht ↦ ?_
    exact ne_of_gt (by linarith [ht.1])
  have hcont_r : ContinuousOn (fun t : ℝ ↦
      (deriv h ((t : ℂ) * u)).re + (conj u ^ 2 * conj (deriv g ((t : ℂ) * u))).re)
      (uIcc 0 ‖z‖) := by
    rw [uIcc_of_le hz_pos.le]
    have htu : ∀ t ∈ Icc (0 : ℝ) ‖z‖, (t : ℂ) * u ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1, hu, mul_one]
      exact ht.2.trans_lt hz_lt
    have hc1 : ContinuousOn (fun t : ℝ ↦ (deriv h ((t : ℂ) * u)).re) (Icc 0 ‖z‖) :=
      Complex.continuous_re.comp_continuousOn
        ((analyticOnNhd_analyticPart f).deriv.continuousOn.comp (by fun_prop) htu)
    have hc2 : ContinuousOn (fun t : ℝ ↦ (conj u ^ 2 * conj (deriv g ((t : ℂ) * u))).re)
        (Icc 0 ‖z‖) :=
      Complex.continuous_re.comp_continuousOn (continuousOn_const.mul
        (Complex.conjCLE.continuous.comp_continuousOn
          ((analyticOnNhd_coanalyticPart f).deriv.continuousOn.comp (by fun_prop) htu)))
    exact hc1.add hc2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_r.intervalIntegrable
  have hψ0 : (ψ 0).re = 0 := by
    dsimp [ψ]
    obtain ⟨han0, _, hco0, _⟩ := hf.isNormalizedHarmonicZero.analyticPart_and_coanalyticPart_at_zero
    simp [h, g, han0, hco0]
  have hψz : (ψ ‖z‖).re = (conj u * f z).re := by
    dsimp [ψ, h, g]
    rw [hzu, eq_analyticPart_add_conj_coanalyticPart hf.isNormalizedHarmonicZero.1.1 hz]
  have hint_lhs : ∫ t in (0 : ℝ)..‖z‖, (1 - 2 * M * Real.log (1 + t)) =
      ‖z‖ + 2 * M * (‖z‖ - (1 + ‖z‖) * Real.log (1 + ‖z‖)) := by
    have hd_ant : ∀ t ∈ uIcc (0 : ℝ) ‖z‖,
        HasDerivAt (fun s : ℝ ↦ s + 2 * M * (s - (1 + s) * Real.log (1 + s)))
          (1 - 2 * M * Real.log (1 + t)) t := by
      intro t ht
      rw [uIcc_of_le hz_pos.le] at ht
      have h1t : 1 + t ≠ 0 := by linarith [ht.1]
      have h1s : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log h1t).comp t h1s
      have hmul : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s))
          (1 * Real.log (1 + t) + (1 + t) * (1 + t)⁻¹) t := h1s.mul hlog
      have hmul' : HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.log (1 + s))
          (Real.log (1 + t) + 1) t := hmul.congr_deriv (by rw [one_mul, mul_inv_cancel₀ h1t])
      have hsub := ((hasDerivAt_id t).sub hmul').const_mul (2 * M)
      exact ((hasDerivAt_id t).add hsub).congr_deriv (by ring)
    have hftc_l := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_ant hcont_l.intervalIntegrable
    simpa using hftc_l
  have hint_mono : ∫ t in (0 : ℝ)..‖z‖, (1 - 2 * M * Real.log (1 + t)) ≤
      ∫ t in (0 : ℝ)..‖z‖,
        ((deriv h ((t : ℂ) * u)).re + (conj u ^ 2 * conj (deriv g ((t : ℂ) * u))).re) := by
    refine intervalIntegral.integral_mono_on hz_pos.le hcont_l.intervalIntegrable
      hcont_r.intervalIntegrable fun t ht ↦ ?_
    have hlow := hf.one_sub_two_mul_log_le_re_deriv_sub_norm_deriv hu ht.1 (ht.2.trans_lt hz_lt)
    have hnorm_term : ‖conj u ^ 2 * conj (deriv g ((t : ℂ) * u))‖ =
        ‖deriv g ((t : ℂ) * u)‖ := by
      rw [norm_mul, norm_pow, Complex.norm_conj, hu, one_pow, one_mul, Complex.norm_conj]
    have hre_term : -‖deriv g ((t : ℂ) * u)‖ ≤
        (conj u ^ 2 * conj (deriv g ((t : ℂ) * u))).re := by
      rw [← hnorm_term]
      exact (abs_le.mp (Complex.abs_re_le_norm _)).1
    dsimp [h, g] at *
    linarith
  have huf : ‖z‖ + 2 * M * (‖z‖ - (1 + ‖z‖) * Real.log (1 + ‖z‖)) ≤ (conj u * f z).re := by
    linarith [hftc, hψ0, hψz, hint_lhs, hint_mono]
  have hconj_z : conj z = (‖z‖ : ℂ) * conj u := by
    calc
      conj z = conj ((‖z‖ : ℂ) * u) := by rw [hzu]
      _ = conj (‖z‖ : ℂ) * conj u := map_mul _ _ _
      _ = (‖z‖ : ℂ) * conj u := by rw [Complex.conj_ofReal]
  have hre_mul : (conj z * f z).re = ‖z‖ * (conj u * f z).re := by
    rw [hconj_z, mul_assoc, Complex.re_ofReal_mul]
  rw [hre_mul]
  exact mul_le_mul_of_nonneg_left huf hz_pos.le

/-- Lower growth bound (closed form): for `IsInHarmonicClassP0 M f` (for any `M > 0`) and
`z ∈ Metric.ball (0 : ℂ) 1`,
`‖z‖ + 2 * M * (‖z‖ - (1 + ‖z‖) * Real.log (1 + ‖z‖)) ≤ ‖f z‖`. -/
theorem IsInHarmonicClassP0.norm_ge {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ + 2 * M * (‖z‖ - (1 + ‖z‖) * Real.log (1 + ‖z‖)) ≤ ‖f z‖ := by
  by_cases hz0 : z = 0
  · simp [hz0, hf.isNormalizedHarmonicZero.1.2.1]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hre := hf.re_conj_mul_ge hz
    have hle : (conj z * f z).re ≤ ‖z‖ * ‖f z‖ :=
      (Complex.re_le_norm (conj z * f z)).trans_eq (by rw [norm_mul, Complex.norm_conj])
    exact le_of_mul_le_mul_left (hre.trans hle) hz_pos

/-- Lower growth bound (series form): for `IsInHarmonicClassP0 M f` and
`z ∈ Metric.ball (0 : ℂ) 1`,
`‖z‖ + 2 * M * ∑' n : ℕ, (-1) ^ (n + 1) * ‖z‖ ^ (n + 2) / ((n + 2) * (n + 1)) ≤ ‖f z‖`. -/
theorem IsInHarmonicClassP0.norm_ge_tsum {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ + 2 * M *
      ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * ‖z‖ ^ (n + 2) / (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
      ‖f z‖ := by
  rw [tsum_alternating_pow_div_nat_mul_eq_log (norm_nonneg z) (mem_ball_zero_iff.mp hz).le]
  exact hf.norm_ge hz

/-- **Local close-to-convex univalence on subdisks:** for any `M > 0`, every `f ∈ P_H^0(M)` is
injective on `Metric.ball (0 : ℂ) r` whenever `r ≤ 1` and `r ≤ Real.exp (1 / (2 * M)) - 1`. -/
theorem IsInHarmonicClassP0.injOn_ball_of_le_exp_sub_one {M r : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) (hr1 : r ≤ 1) (hr_exp : r ≤ Real.exp (1 / (2 * M)) - 1) :
    Set.InjOn f (ball (0 : ℂ) r) := by
  intro z₁ hz₁ z₂ hz₂ heq
  by_contra hne
  let δ : ℂ := z₁ - z₂
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
  have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ
  let v : ℂ := δ / (‖δ‖ : ℂ)
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_div, Complex.norm_of_nonneg hδ_pos.le, div_self hδ_pos.ne']
  let h := analyticPart f
  let g := coanalyticPart f
  let φ : ℝ → ℂ := fun t ↦ conj v * (h (z₂ + (t : ℂ) * δ) + conj (g (z₂ + (t : ℂ) * δ)))
  have hseg_r : ∀ t ∈ Icc (0 : ℝ) 1, z₂ + (t : ℂ) * δ ∈ ball (0 : ℂ) r := by
    intro t ht
    have hconv := convex_ball (0 : ℂ) r hz₂ hz₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hsmul : (1 - t) • z₂ + t • z₁ = z₂ + (t : ℂ) * δ := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, δ]; ring
    rwa [hsmul] at hconv
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z₂ + (t : ℂ) * δ ∈ ball (0 : ℂ) 1 :=
    fun t ht ↦ ball_subset_ball hr1 (hseg_r t ht)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (φ s).re)
        (‖δ‖ * ((deriv h (z₂ + (t : ℂ) * δ)).re +
          (conj v ^ 2 * conj (deriv g (z₂ + (t : ℂ) * δ))).re)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hwt : z₂ + (t : ℂ) * δ ∈ ball (0 : ℂ) 1 := hseg t ht
    have hline : HasDerivAt (fun s : ℝ ↦ z₂ + (s : ℂ) * δ) δ t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const δ).const_add z₂
    have hdh : HasDerivAt (fun s : ℝ ↦ h (z₂ + (s : ℂ) * δ)) (deriv h (z₂ + (t : ℂ) * δ) * δ) t :=
      (((analyticOnNhd_analyticPart f _ hwt).differentiableAt.hasDerivAt).scomp t
        hline).congr_deriv (by rw [smul_eq_mul, mul_comm])
    have hdg : HasDerivAt (fun s : ℝ ↦ g (z₂ + (s : ℂ) * δ)) (deriv g (z₂ + (t : ℂ) * δ) * δ) t :=
      (((analyticOnNhd_coanalyticPart f _ hwt).differentiableAt.hasDerivAt).scomp t
        hline).congr_deriv (by rw [smul_eq_mul, mul_comm])
    have hdg_c : HasDerivAt (fun s : ℝ ↦ conj (g (z₂ + (s : ℂ) * δ)))
        (conj (deriv g (z₂ + (t : ℂ) * δ) * δ)) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hdg
    have hφ : HasDerivAt φ (conj v * (deriv h (z₂ + (t : ℂ) * δ) * δ +
        conj (deriv g (z₂ + (t : ℂ) * δ) * δ))) t := (hdh.add hdg_c).const_mul (conj v)
    have hδv : δ = (‖δ‖ : ℂ) * v := by
      have hne' : (‖δ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
      dsimp [v]; field_simp [hne']
    have hcvv : conj v * v = 1 := by rw [Complex.conj_mul', hv]; norm_num
    have hderiv_eq : (conj v * (deriv h (z₂ + (t : ℂ) * δ) * δ +
        conj (deriv g (z₂ + (t : ℂ) * δ) * δ))).re =
        ‖δ‖ * ((deriv h (z₂ + (t : ℂ) * δ)).re +
          (conj v ^ 2 * conj (deriv g (z₂ + (t : ℂ) * δ))).re) := by
      have halg : conj v * (deriv h (z₂ + (t : ℂ) * δ) * δ +
          conj (deriv g (z₂ + (t : ℂ) * δ) * δ)) =
          (‖δ‖ : ℂ) * (deriv h (z₂ + (t : ℂ) * δ) * (conj v * v) +
            conj v ^ 2 * conj (deriv g (z₂ + (t : ℂ) * δ))) := by
        have hterm1 : deriv h (z₂ + (t : ℂ) * δ) * δ =
            deriv h (z₂ + (t : ℂ) * δ) * ((‖δ‖ : ℂ) * v) := by
          congr 1
        have hterm2 : conj (deriv g (z₂ + (t : ℂ) * δ) * δ) =
            conj (deriv g (z₂ + (t : ℂ) * δ)) * ((‖δ‖ : ℂ) * conj v) := by
          calc
            conj (deriv g (z₂ + (t : ℂ) * δ) * δ)
              = conj (deriv g (z₂ + (t : ℂ) * δ) * ((‖δ‖ : ℂ) * v)) := by congr 2
            _ = conj (deriv g (z₂ + (t : ℂ) * δ)) * ((‖δ‖ : ℂ) * conj v) := by
                rw [map_mul, map_mul, Complex.conj_ofReal]
        rw [hterm1, hterm2]
        ring
      rw [halg, Complex.re_ofReal_mul, hcvv, mul_one, Complex.add_re]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hφ).congr_deriv hderiv_eq
  have hcont : ContinuousOn (fun t : ℝ ↦
      ‖δ‖ * ((deriv h (z₂ + (t : ℂ) * δ)).re +
        (conj v ^ 2 * conj (deriv g (z₂ + (t : ℂ) * δ))).re)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have hc1 : ContinuousOn (fun t : ℝ ↦ (deriv h (z₂ + (t : ℂ) * δ)).re) (Icc 0 1) :=
      Complex.continuous_re.comp_continuousOn
        ((analyticOnNhd_analyticPart f).deriv.continuousOn.comp (by fun_prop) hseg)
    have hc2 : ContinuousOn (fun t : ℝ ↦ (conj v ^ 2 * conj (deriv g (z₂ + (t : ℂ) * δ))).re)
        (Icc 0 1) :=
      Complex.continuous_re.comp_continuousOn (continuousOn_const.mul
        (Complex.conjCLE.continuous.comp_continuousOn
          ((analyticOnNhd_coanalyticPart f).deriv.continuousOn.comp (by fun_prop) hseg)))
    exact continuousOn_const.mul (hc1.add hc2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hφ01 : (φ 1).re - (φ 0).re = 0 := by
    have h0 : z₂ + ((0 : ℝ) : ℂ) * δ = z₂ := by simp
    have h1 : z₂ + ((1 : ℝ) : ℂ) * δ = z₁ := by simp [δ]
    dsimp [φ, h, g]
    simp only [Complex.ofReal_zero, Complex.ofReal_one] at h0 h1
    rw [h0, h1, ← eq_analyticPart_add_conj_coanalyticPart hf.isNormalizedHarmonicZero.1.1
        (ball_subset_ball hr1 hz₁),
      ← eq_analyticPart_add_conj_coanalyticPart hf.isNormalizedHarmonicZero.1.1
        (ball_subset_ball hr1 hz₂),
      heq, sub_self]
  have hpos_integrand : ∀ t ∈ Icc (0 : ℝ) 1,
      0 < ‖δ‖ * ((deriv h (z₂ + (t : ℂ) * δ)).re +
        (conj v ^ 2 * conj (deriv g (z₂ + (t : ℂ) * δ))).re) := by
    intro t ht
    have hwt := hseg t ht
    have hwt_r := hseg_r t ht
    have hw_lt : ‖z₂ + (t : ℂ) * δ‖ < 1 := mem_ball_zero_iff.mp hwt
    have hw_lt_r : ‖z₂ + (t : ℂ) * δ‖ < r := mem_ball_zero_iff.mp hwt_r
    have hw_nn : 0 ≤ ‖z₂ + (t : ℂ) * δ‖ := norm_nonneg _
    let w := z₂ + (t : ℂ) * δ
    have hpos_val : 0 < (deriv h w).re - ‖deriv g w‖ := by
      by_cases hw0 : w = 0
      · obtain ⟨_, hdan0, _, hdco0⟩ :=
          hf.isNormalizedHarmonicZero.analyticPart_and_coanalyticPart_at_zero
        rw [hw0, hdan0, hdco0]; norm_num
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        let u := w / (‖w‖ : ℂ)
        have hu : ‖u‖ = 1 := by
          dsimp [u]
          rw [norm_div, Complex.norm_of_nonneg hw_nn, div_self hw_pos.ne']
        have hwu : (‖w‖ : ℂ) * u = w := by
          have hne' : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
          dsimp [u]; field_simp [hne']
        have hlow := hf.one_sub_two_mul_log_le_re_deriv_sub_norm_deriv hu hw_nn hw_lt
        rw [hwu] at hlow
        have hw_exp : 1 + ‖w‖ < Real.exp (1 / (2 * M)) := by linarith
        have hlog_lt : Real.log (1 + ‖w‖) < 1 / (2 * M) := by
          simpa [Real.log_exp] using Real.log_lt_log (by linarith) hw_exp
        have h2M_pos : 0 < 2 * M := mul_pos two_pos hf.pos
        have hmul_lt : 2 * M * Real.log (1 + ‖w‖) < 1 := by
          rwa [← lt_div_iff₀' h2M_pos]
        have hstrict : 0 < 1 - 2 * M * Real.log (1 + ‖w‖) := sub_pos.mpr hmul_lt
        exact hstrict.trans_le hlow
    have hnorm_term : ‖conj v ^ 2 * conj (deriv g w)‖ = ‖deriv g w‖ := by
      rw [norm_mul, norm_pow, Complex.norm_conj, hv, one_pow, one_mul, Complex.norm_conj]
    have hre_term : -‖deriv g w‖ ≤ (conj v ^ 2 * conj (deriv g w)).re := by
      rw [← hnorm_term]
      exact (abs_le.mp (Complex.abs_re_le_norm _)).1
    exact mul_pos hδ_pos (by linarith)
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1,
      ‖δ‖ * ((deriv h (z₂ + (t : ℂ) * δ)).re +
        (conj v ^ 2 * conj (deriv g (z₂ + (t : ℂ) * δ))).re) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      hcont.intervalIntegrable (fun t ht ↦ hpos_integrand t ⟨ht.1.le, ht.2.le⟩) zero_lt_one
  linarith [hftc, hφ01, hint_pos]

/-- **Close-to-convex univalence on `Metric.ball (0 : ℂ) 1`:** for `0 < M ≤ 1 / (2 * Real.log 2)`,
every `f ∈ P_H^0(M)` is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem IsInHarmonicClassP0.injOn_ball_of_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) (hM : M ≤ 1 / (2 * Real.log 2)) :
    Set.InjOn f (ball (0 : ℂ) 1) := by
  refine hf.injOn_ball_of_le_exp_sub_one le_rfl ?_
  have h2M : 0 < 2 * M := mul_pos two_pos hf.pos
  have hlog2 : Real.log 2 ≤ 1 / (2 * M) := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hM
    rw [le_div_iff₀ h2M]
    linarith
  have hexp : (2 : ℝ) ≤ Real.exp (1 / (2 * M)) := by
    simpa [Real.exp_log two_pos] using Real.exp_le_exp.mpr hlog2
  linarith

/-- **Sense-preservation on `Metric.ball (0 : ℂ) 1`:** for `0 < M ≤ 1 / (2 * Real.log 2)`,
every `f ∈ P_H^0(M)` is sense-preserving on `Metric.ball (0 : ℂ) 1`. -/
theorem IsInHarmonicClassP0.isSensePreservingOn_of_le {M : ℝ} {f : ℂ → ℂ}
    (hf : IsInHarmonicClassP0 M f) (hM : M ≤ 1 / (2 * Real.log 2)) :
    Complex.IsSensePreservingOn f (ball (0 : ℂ) 1) := by
  intro z hz
  rw [planarWirtingerDeriv_eq_deriv_analyticPart hf.isNormalizedHarmonicZero.1.1 hz,
    planarWirtingerDerivBar_eq_conj_deriv_coanalyticPart hf.isNormalizedHarmonicZero.1.1 hz,
    Complex.norm_conj]
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpos : 0 < (deriv (analyticPart f) z).re - ‖deriv (coanalyticPart f) z‖ := by
    by_cases hz0 : z = 0
    · obtain ⟨_, hdan0, _, hdco0⟩ :=
        hf.isNormalizedHarmonicZero.analyticPart_and_coanalyticPart_at_zero
      rw [hz0, hdan0, hdco0]; norm_num
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let u := z / (‖z‖ : ℂ)
      have hu : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_div, Complex.norm_of_nonneg hz_pos.le, div_self hz_pos.ne']
      have hzu : (‖z‖ : ℂ) * u = z := by
        have hne' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz_pos.ne'
        dsimp [u]; field_simp [hne']
      have hlow := hf.one_sub_two_mul_log_le_re_deriv_sub_norm_deriv hu hz_pos.le hz_lt
      rw [hzu] at hlow
      have hlog2 : Real.log (1 + ‖z‖) < Real.log 2 :=
        Real.log_lt_log (by linarith [norm_nonneg z]) (by linarith)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hM_mul : 2 * M * Real.log 2 ≤ 1 := by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hM
        linarith
      have h2M_pos : 0 < 2 * M := mul_pos two_pos hf.pos
      have hstrict : 0 < 1 - 2 * M * Real.log (1 + ‖z‖) := by nlinarith
      exact hstrict.trans_le hlow
  exact lt_of_lt_of_le (by linarith) (Complex.re_le_norm (deriv (analyticPart f) z))

/-- **Loss of univalence above the threshold:** whenever `1 / (2 * Real.log 2) < M`, the extremal
function `extremalFunction M` (which belongs to `IsInHarmonicClassP0 M`) is NOT injective on
`Metric.ball (0 : ℂ) 1`. -/
theorem not_injOn_extremalFunction_ball_of_gt {M : ℝ} (hM : 1 / (2 * Real.log 2) < M) :
    ¬ Set.InjOn (extremalFunction M) (ball (0 : ℂ) 1) := by
  intro hinj
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM_pos : 0 < M := lt_trans (div_pos one_pos (by positivity)) hM
  let r₀ : ℝ := Real.exp (1 / (2 * M)) - 1
  have hr₀_pos : 0 < r₀ := by
    dsimp [r₀]
    have hexp : 1 < Real.exp (1 / (2 * M)) :=
      Real.one_lt_exp_iff.mpr (div_pos one_pos (by positivity))
    linarith
  have hr₀_lt : r₀ < 1 := by
    have hlt : 1 / (2 * M) < Real.log 2 := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)).mp hM
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * M)]
      linarith
    have hexp : Real.exp (1 / (2 * M)) < 2 := by
      simpa [Real.exp_log two_pos] using Real.exp_strictMono hlt
    dsimp [r₀]; linarith
  let z₀ : ℂ := -(r₀ : ℂ)
  have hz₀_mem : z₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_of_nonneg hr₀_pos.le]; exact hr₀_lt
  have hd_zero : deriv (extremalFunction M) z₀ = 0 := by
    rw [deriv_extremalFunction (one_sub_mem_slitPlane_of_mem_ball hz₀_mem)]
    have h1z : 1 - z₀ = ((Real.exp (1 / (2 * M)) : ℝ) : ℂ) := by
      dsimp [z₀, r₀]; push_cast; ring
    rw [h1z, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
    have hM_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
    push_cast; field_simp [hM_ne]; ring
  have hdiff_on : DifferentiableOn ℂ (extremalFunction M) (ball (0 : ℂ) 1) :=
    (analyticOnNhd_extremalFunction M).differentiableOn
  exact (TauCeti.deriv_ne_zero_of_injOn hdiff_on isOpen_ball hinj hz₀_mem) hd_zero

end Papers.arxiv_2012_07837
