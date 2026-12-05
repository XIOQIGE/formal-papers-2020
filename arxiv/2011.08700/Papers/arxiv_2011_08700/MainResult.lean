module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milutin Obradović and Nikola Tuneski, "On a conjecture for the fifth coefficients for the class
\mathcal{U}(\lambda)", arXiv:2011.08700, https://arxiv.org/abs/2011.08700. Original paper
copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/
public import Papers.arxiv_2011_08700.Defs

import PaperLib.Analysis.UnivalentFunctions.LeverenzForm
import PaperLib.Analysis.UnivalentFunctions.SchwarzCoeff
import Papers.arxiv_2011_08700.Coefficients

/-!
# Sharp Fifth Coefficient Estimate for the Class $\mathcal{U}(\lambda)$

This module establishes the main fifth-coefficient estimate and sharpness theorem for functions in
the class $\mathcal{U}(\lambda)$ (`Papers.arxiv_2011_08700.IsClassU`) whose difference quotient
`dslope f 0` satisfies the subordination $f(z)/z \prec 1 / ((1 + z)(1 + \lambda z))$ (Eq. (1)) on
`Metric.ball (0 : ℂ) 1` (`arXiv:2011.08700`, `main.tex`).

Specifically, for $\lambda_0 \le \lambda \le 1$ (where $\lambda_0 \approx 0.400436$ is the unique
positive root `Papers.arxiv_2011_08700.lambdaZero` of
$9\lambda^4 - 3\lambda^3 + \lambda^2 + 2\lambda - 1 = 0$), every normalized analytic function $f$
with `dslope f 0` subordinate to `Papers.arxiv_2011_08700.extremalSubordTarget lam` satisfies
`‖iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)‖ ≤ 1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4`,
and equality is attained by the extremal function `Papers.arxiv_2011_08700.extremalClassU lam`.

## Main declarations

- `Papers.arxiv_2011_08700.fifthCoeff_norm_le_of_isSubordinate`: fifth-coefficient bound for
  `Complex.IsNormalizedAnalytic f` satisfying
  `IsSubordinate (dslope f 0) (extremalSubordTarget lam)` when `lambdaZero ≤ lam ≤ 1`.
- `Papers.arxiv_2011_08700.fifthCoeff_norm_le`: main fifth-coefficient estimate for `IsClassU lam f`
  satisfying `IsSubordinate (dslope f 0) (extremalSubordTarget lam)` when `lambdaZero ≤ lam ≤ 1`.
- `Papers.arxiv_2011_08700.fifthCoeff_sharp`: sharpness witness
  `Papers.arxiv_2011_08700.extremalClassU lam` attaining
  `‖a₅‖ = 1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4` for `0 < lam ≤ 1`.
- `Papers.arxiv_2011_08700.fifthCoeff_bound_and_sharp`: combined bound-and-sharpness theorem on
  `[lambdaZero, 1]`.

## Source correspondence

In `arXiv:2011.08700` (`main.tex`):

- Section 2, Theorem 1 (fifth-coefficient estimate and sharpness, proved via Lemma 1 / Eq. (2),
  Lemma 2, and Eq. (3)–Eq. (10)):
  `Papers.arxiv_2011_08700.fifthCoeff_norm_le_of_isSubordinate`,
  `Papers.arxiv_2011_08700.fifthCoeff_norm_le`, `Papers.arxiv_2011_08700.fifthCoeff_sharp`,
  `Papers.arxiv_2011_08700.fifthCoeff_bound_and_sharp`.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2011_08700

private lemma norm_add_sq_sub_norm_sq (a b : ℂ) :
    ‖a + b‖ ^ 2 - ‖b‖ ^ 2 = ‖a‖ ^ 2 + 2 * (a * starRingEnd ℂ b).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_two_mul_add_sq_sub (a b : ℂ) :
    ‖2 * a + b‖ ^ 2 - ‖b‖ ^ 2 = 4 * ‖a‖ ^ 2 + 4 * (b * starRingEnd ℂ a).re := by
  rw [norm_add_sq_sub_norm_sq (2 * a) b]
  have h2 : ‖2 * a‖ ^ 2 = 4 * ‖a‖ ^ 2 := by
    rw [norm_mul, Complex.norm_ofNat, mul_pow]
    norm_num
  have hre : (2 * a * starRingEnd ℂ b).re = 2 * (b * starRingEnd ℂ a).re := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  linarith only [h2, hre]

private lemma leverenz_four_bound {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p)
    (z₀ z₁ z₂ z₃ : ℂ) :
    ‖deriv p 0 * z₀ + iteratedDeriv 2 p 0 / 2 * z₁ +
        iteratedDeriv 3 p 0 / 6 * z₂ + iteratedDeriv 4 p 0 / 24 * z₃‖ ^ 2 ≤
      4 * (‖z₀‖ ^ 2 + ((deriv p 0 * z₁ + iteratedDeriv 2 p 0 / 2 * z₂ +
            iteratedDeriv 3 p 0 / 6 * z₃) * starRingEnd ℂ z₀).re +
          ‖z₁‖ ^ 2 + ((deriv p 0 * z₂ + iteratedDeriv 2 p 0 / 2 * z₃) * starRingEnd ℂ z₁).re +
          ‖z₂‖ ^ 2 + ((deriv p 0 * z₃) * starRingEnd ℂ z₂).re + ‖z₃‖ ^ 2) := by
  let z : ℕ → ℂ := fun k ↦ match k with
    | 0 => z₀
    | 1 => z₁
    | 2 => z₂
    | 3 => z₃
    | _ => 0
  have hz : ∀ k, 3 < k → z k = 0 := fun k hk ↦ by
    rcases k with _ | _ | _ | _ | k
    · omega
    · omega
    · omega
    · omega
    · rfl
  have hlev := hp.leverenz_finset_nonneg (N := 3) hz
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hlev
  have hp1 : iteratedDeriv (0 + 1) p 0 / ((0 + 1).factorial : ℂ) = deriv p 0 := by
    simp [iteratedDeriv_one]
  have hp2 : iteratedDeriv (1 + 1) p 0 / ((1 + 1).factorial : ℂ) = iteratedDeriv 2 p 0 / 2 := by
    norm_num [Nat.factorial]
  have hp3 : iteratedDeriv (2 + 1) p 0 / ((2 + 1).factorial : ℂ) = iteratedDeriv 3 p 0 / 6 := by
    norm_num [Nat.factorial]
  have hp4 : iteratedDeriv (3 + 1) p 0 / ((3 + 1).factorial : ℂ) = iteratedDeriv 4 p 0 / 24 := by
    norm_num [Nat.factorial]
  simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero, Nat.reduceAdd, z] at hlev
  rw [hp1, hp2, hp3, hp4] at hlev
  have h0 := norm_two_mul_add_sq_sub z₀
    (deriv p 0 * z₁ + iteratedDeriv 2 p 0 / 2 * z₂ + iteratedDeriv 3 p 0 / 6 * z₃)
  have h1 := norm_two_mul_add_sq_sub z₁
    (deriv p 0 * z₂ + iteratedDeriv 2 p 0 / 2 * z₃)
  have h2 := norm_two_mul_add_sq_sub z₂ (deriv p 0 * z₃)
  have h3 : ‖2 * z₃‖ ^ 2 = 4 * ‖z₃‖ ^ 2 := by
    rw [norm_mul, Complex.norm_ofNat, mul_pow]
    norm_num
  linarith only [hlev, h0, h1, h2, h3]

private lemma rem_quad_identity_aux (a b d e : ℝ) (c₁ c₂ : ℂ) :
    let z₁ : ℂ := (a : ℂ) * c₂ + (b : ℂ) * c₁ ^ 2
    let z₂ : ℂ := (d : ℂ) * c₁
    let z₃ : ℂ := (e : ℂ)
    let p₁ : ℂ := 2 * c₁
    let p₂ : ℂ := 2 * (c₂ + c₁ ^ 2)
    ‖z₁‖ ^ 2 + ((p₁ * z₂ + p₂ * z₃) * starRingEnd ℂ z₁).re +
      ‖z₂‖ ^ 2 + ((p₁ * z₃) * starRingEnd ℂ z₂).re + ‖z₃‖ ^ 2 =
    (a ^ 2 + 2 * a * e) * ‖c₂‖ ^ 2 +
      (b ^ 2 + 2 * (d + e) * b) * ‖c₁‖ ^ 4 +
      (d ^ 2 + 2 * d * e) * ‖c₁‖ ^ 2 +
      2 * (a * b + b * e + a * (d + e)) * (c₂ * starRingEnd ℂ (c₁ ^ 2)).re +
      e ^ 2 := by
  dsimp only
  rw [show ‖c₁‖ ^ 4 = (‖c₁‖ ^ 2) ^ 2 by ring, show c₁ ^ 2 = c₁ * c₁ by ring,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

private lemma rem_quad_identity (lam : ℝ) (c₁ c₂ : ℂ) :
    let L : ℂ := (lam : ℂ)
    let z₁ : ℂ := L ^ 2 * c₂ + (3 * L ^ 3 - 2 * L ^ 2) * c₁ ^ 2
    let z₂ : ℂ := 2 * L ^ 2 * c₁
    let z₃ : ℂ := 1 + L
    let p₁ : ℂ := 2 * c₁
    let p₂ : ℂ := 2 * (c₂ + c₁ ^ 2)
    ‖z₁‖ ^ 2 + ((p₁ * z₂ + p₂ * z₃) * starRingEnd ℂ z₁).re +
      ‖z₂‖ ^ 2 + ((p₁ * z₃) * starRingEnd ℂ z₂).re + ‖z₃‖ ^ 2 =
    lam ^ 2 * (lam ^ 2 + 2 * lam + 2) * ‖c₂‖ ^ 2 +
      (3 * lam ^ 3 - 2 * lam ^ 2) * (3 * lam ^ 3 + 2 * lam ^ 2 + 2 * lam + 2) * ‖c₁‖ ^ 4 +
      4 * lam ^ 2 * (lam ^ 2 + lam + 1) * ‖c₁‖ ^ 2 +
      2 * lam ^ 2 * (3 * lam ^ 3 + 3 * lam ^ 2 + 2 * lam - 1) *
        (c₂ * starRingEnd ℂ (c₁ ^ 2)).re +
      (1 + lam) ^ 2 := by
  have haux := rem_quad_identity_aux (lam ^ 2) (3 * lam ^ 3 - 2 * lam ^ 2) (2 * lam ^ 2)
    (1 + lam) c₁ c₂
  have hz1 : ((lam ^ 2 : ℝ) : ℂ) * c₂ + ((3 * lam ^ 3 - 2 * lam ^ 2 : ℝ) : ℂ) * c₁ ^ 2 =
      (lam : ℂ) ^ 2 * c₂ + (3 * (lam : ℂ) ^ 3 - 2 * (lam : ℂ) ^ 2) * c₁ ^ 2 := by
    push_cast
    ring
  have hz2 : ((2 * lam ^ 2 : ℝ) : ℂ) * c₁ = 2 * (lam : ℂ) ^ 2 * c₁ := by
    push_cast
    ring
  have hz3 : ((1 + lam : ℝ) : ℂ) = 1 + (lam : ℂ) := by
    push_cast
    rfl
  dsimp only at haux ⊢
  rw [hz1, hz2, hz3] at haux
  rw [haux]
  ring

private lemma fifthCoeff_poly_factor (lam t : ℝ) :
    lam ^ 2 * (lam ^ 2 + 2 * lam + 2) * (1 - t) ^ 2 +
      (3 * lam ^ 3 - 2 * lam ^ 2) * (3 * lam ^ 3 + 2 * lam ^ 2 + 2 * lam + 2) * t ^ 2 +
      4 * lam ^ 2 * (lam ^ 2 + lam + 1) * t +
      2 * lam ^ 2 * (3 * lam ^ 3 + 3 * lam ^ 2 + 2 * lam - 1) * (1 - t) * t +
      (1 + lam) ^ 2 - (3 * lam ^ 3 + lam + 1) ^ 2 =
    -(1 - t) * lam ^ 2 *
      (2 * fifthCoeffThresholdPoly lam + 3 * lam ^ 2 * (3 * lam + 1) * (1 - lam) * (1 - t)) := by
  rw [fifthCoeffThresholdPoly_apply]
  ring

/-- **Fifth-coefficient bound under subordination.** If `lambdaZero ≤ lam ≤ 1`,
`f ∈ Complex.IsNormalizedAnalytic`, and `dslope f 0` is subordinate to
`Papers.arxiv_2011_08700.extremalSubordTarget lam` on `Metric.ball (0 : ℂ) 1`, then
`‖iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)‖ ≤ 1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4`. -/
theorem fifthCoeff_norm_le_of_isSubordinate {lam : ℝ} {f : ℂ → ℂ} (hlam0 : lambdaZero ≤ lam)
    (hlam1 : lam ≤ 1) (hfA : IsNormalizedAnalytic f)
    (hsub : IsSubordinate (dslope f 0) (extremalSubordTarget lam)) :
    ‖iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)‖ ≤ 1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4 := by
  have hlam_pos : 0 < lam := lambdaZero_pos.trans_le hlam0
  have h1lam_nn : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  obtain ⟨ω₀, hω₀, hsub_eq⟩ := isSubordinate_iff.mp hsub
  let ω : ℂ → ℂ := fun z ↦ -ω₀ z
  have hω : IsSchwarzMap ω := hω₀.neg
  have hsub_ω : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z = 1 / ((1 - ω z) * (1 - (lam : ℂ) * ω z)) := fun z hz ↦ by
    rw [hsub_eq hz, Function.comp_apply, extremalSubordTarget_apply]
    simp only [ω]
    congr 1
    ring
  let p : ℂ → ℂ := fun z ↦ (1 + ω z) / (1 - ω z)
  have hp : IsNormalizedCaratheodory p :=
    isNormalizedCaratheodory_iff_exists_schwarz.mpr
      ⟨ω, hω.differentiableOn, hω.map_zero, fun z hz ↦ hω.norm_le_norm hz, fun _ _ ↦ rfl⟩
  obtain ⟨hp₁, hp₂, hp₃, hp₄⟩ := caratheodory_cayleySchwarz_coeffs_one_to_four hω (fun _ _ ↦ rfl)
  have ha₅ := fifthCoeff_of_eq_subord hfA hω hlam_pos.le hlam1 hsub_ω
  let c₁ : ℂ := deriv ω 0
  let c₂ : ℂ := iteratedDeriv 2 ω 0 / 2
  let c₃ : ℂ := iteratedDeriv 3 ω 0 / 6
  let a₅ : ℂ := iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)
  let L : ℂ := (lam : ℂ)
  let z₀ : ℂ := L ^ 2 * (1 - L) ^ 2 * c₁ ^ 3
  let z₁ : ℂ := L ^ 2 * c₂ + (3 * L ^ 3 - 2 * L ^ 2) * c₁ ^ 2
  let z₂ : ℂ := 2 * L ^ 2 * c₁
  let z₃ : ℂ := 1 + L
  have hlev := leverenz_four_bound hp z₀ z₁ z₂ z₃
  have hL_eq : deriv p 0 * z₀ + iteratedDeriv 2 p 0 / 2 * z₁ +
      iteratedDeriv 3 p 0 / 6 * z₂ + iteratedDeriv 4 p 0 / 24 * z₃ = 2 * a₅ := by
    rw [hp₁, hp₂, hp₃, hp₄]
    dsimp only [a₅, z₀, z₁, z₂, z₃, L, c₁, c₂, c₃]
    rw [ha₅]
    ring
  have hLHS : ‖deriv p 0 * z₀ + iteratedDeriv 2 p 0 / 2 * z₁ +
      iteratedDeriv 3 p 0 / 6 * z₂ + iteratedDeriv 4 p 0 / 24 * z₃‖ ^ 2 = 4 * ‖a₅‖ ^ 2 := by
    rw [hL_eq, norm_mul, Complex.norm_ofNat, mul_pow]
    norm_num
  have hp123_eq : deriv p 0 * z₁ + iteratedDeriv 2 p 0 / 2 * z₂ +
      iteratedDeriv 3 p 0 / 6 * z₃ =
      2 * (1 + L) * (c₃ + ((2 + 3 * lam ^ 2 / (1 + lam) : ℝ) : ℂ) * c₁ * c₂ +
        ((1 + 3 * lam ^ 3 / (1 + lam) : ℝ) : ℂ) * c₁ ^ 3) := by
    have hden : (1 : ℂ) + (lam : ℂ) ≠ 0 := by
      rw [show (1 : ℂ) + (lam : ℂ) = ((1 + lam : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    rw [hp₁, hp₂, hp₃]
    dsimp only [z₁, z₂, z₃, L, c₁, c₂, c₃]
    push_cast
    field_simp [hden]
    ring
  obtain ⟨hμ_ge, hμ_le, hν⟩ := prokhorovThreshold_of_lambdaZero_le hlam0 hlam1
  have hprok := hω.norm_prokhorovSzynal_le hμ_ge hμ_le hν
  have hprok_norm : ‖deriv p 0 * z₁ + iteratedDeriv 2 p 0 / 2 * z₂ +
      iteratedDeriv 3 p 0 / 6 * z₃‖ ≤ 2 * (3 * lam ^ 3 + lam + 1) := by
    rw [hp123_eq, norm_mul, norm_mul, Complex.norm_ofNat,
      show 1 + L = ((1 + lam : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    calc 2 * (1 + lam) * ‖c₃ + ((2 + 3 * lam ^ 2 / (1 + lam) : ℝ) : ℂ) * c₁ * c₂ +
          ((1 + 3 * lam ^ 3 / (1 + lam) : ℝ) : ℂ) * c₁ ^ 3‖
        ≤ 2 * (1 + lam) * (1 + 3 * lam ^ 3 / (1 + lam)) := by gcongr
      _ = 2 * (3 * lam ^ 3 + lam + 1) := by
          have hden : 1 + lam ≠ 0 := by linarith
          field_simp [hden]
          ring
  have hz₀_norm : ‖z₀‖ = lam ^ 2 * (1 - lam) ^ 2 * ‖c₁‖ ^ 3 := by
    dsimp only [z₀, L]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
      show (1 : ℂ) - (lam : ℂ) = ((1 - lam : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le,
      Real.norm_of_nonneg h1lam_nn]
  have hterm_z₀ : ((deriv p 0 * z₁ + iteratedDeriv 2 p 0 / 2 * z₂ +
      iteratedDeriv 3 p 0 / 6 * z₃) * starRingEnd ℂ z₀).re ≤
      2 * (3 * lam ^ 3 + lam + 1) * (lam ^ 2 * (1 - lam) ^ 2 * ‖c₁‖ ^ 3) := by
    calc ((deriv p 0 * z₁ + iteratedDeriv 2 p 0 / 2 * z₂ +
          iteratedDeriv 3 p 0 / 6 * z₃) * starRingEnd ℂ z₀).re
        ≤ ‖(deriv p 0 * z₁ + iteratedDeriv 2 p 0 / 2 * z₂ +
            iteratedDeriv 3 p 0 / 6 * z₃) * starRingEnd ℂ z₀‖ := Complex.re_le_norm _
      _ = ‖deriv p 0 * z₁ + iteratedDeriv 2 p 0 / 2 * z₂ +
            iteratedDeriv 3 p 0 / 6 * z₃‖ * ‖z₀‖ := by rw [norm_mul, Complex.norm_conj]
      _ ≤ 2 * (3 * lam ^ 3 + lam + 1) * (lam ^ 2 * (1 - lam) ^ 2 * ‖c₁‖ ^ 3) := by
          rw [hz₀_norm]
          exact mul_le_mul_of_nonneg_right hprok_norm (by positivity)
  have hrem_id : ‖z₁‖ ^ 2 + ((deriv p 0 * z₂ + iteratedDeriv 2 p 0 / 2 * z₃) *
      starRingEnd ℂ z₁).re + ‖z₂‖ ^ 2 + (deriv p 0 * z₃ * starRingEnd ℂ z₂).re + ‖z₃‖ ^ 2 =
      lam ^ 2 * (lam ^ 2 + 2 * lam + 2) * ‖c₂‖ ^ 2 +
        (3 * lam ^ 3 - 2 * lam ^ 2) * (3 * lam ^ 3 + 2 * lam ^ 2 + 2 * lam + 2) * ‖c₁‖ ^ 4 +
        4 * lam ^ 2 * (lam ^ 2 + lam + 1) * ‖c₁‖ ^ 2 +
        2 * lam ^ 2 * (3 * lam ^ 3 + 3 * lam ^ 2 + 2 * lam - 1) *
          (c₂ * starRingEnd ℂ (c₁ ^ 2)).re +
        (1 + lam) ^ 2 := by
    rw [hp₁, hp₂]
    exact rem_quad_identity lam c₁ c₂
  have hc₁_le : ‖c₁‖ ≤ 1 := by
    simpa [c₁, dslope_same] using hω.norm_dslope_le_one (mem_ball_self one_pos)
  set t : ℝ := ‖c₁‖ ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := by nlinarith only [hc₁_le, norm_nonneg c₁, show t = ‖c₁‖ ^ 2 from rfl]
  have hc₂_le : ‖c₂‖ ≤ 1 - t := by
    simpa [c₂, c₁, t] using hω.norm_coeff_two_le
  have hc₂_sq : ‖c₂‖ ^ 2 ≤ (1 - t) ^ 2 := by
    nlinarith only [hc₂_le, norm_nonneg c₂, ht1]
  have hcross_pos := three_cube_add_pos_of_lambdaZero_le hlam0
  have hcross_le : (c₂ * starRingEnd ℂ (c₁ ^ 2)).re ≤ (1 - t) * t := by
    calc (c₂ * starRingEnd ℂ (c₁ ^ 2)).re
        ≤ ‖c₂ * starRingEnd ℂ (c₁ ^ 2)‖ := Complex.re_le_norm _
      _ = ‖c₂‖ * t := by rw [norm_mul, Complex.norm_conj, norm_pow]
      _ ≤ (1 - t) * t := mul_le_mul_of_nonneg_right hc₂_le ht0
  have hrem_bd : ‖z₁‖ ^ 2 + ((deriv p 0 * z₂ + iteratedDeriv 2 p 0 / 2 * z₃) *
      starRingEnd ℂ z₁).re + ‖z₂‖ ^ 2 + (deriv p 0 * z₃ * starRingEnd ℂ z₂).re + ‖z₃‖ ^ 2 ≤
      (3 * lam ^ 3 + lam + 1) ^ 2 +
        (lam ^ 2 * (lam ^ 2 + 2 * lam + 2) * (1 - t) ^ 2 +
          (3 * lam ^ 3 - 2 * lam ^ 2) * (3 * lam ^ 3 + 2 * lam ^ 2 + 2 * lam + 2) * t ^ 2 +
          4 * lam ^ 2 * (lam ^ 2 + lam + 1) * t +
          2 * lam ^ 2 * (3 * lam ^ 3 + 3 * lam ^ 2 + 2 * lam - 1) * (1 - t) * t +
          (1 + lam) ^ 2 - (3 * lam ^ 3 + lam + 1) ^ 2) := by
    rw [hrem_id, show ‖c₁‖ ^ 4 = t ^ 2 by dsimp [t]; ring]
    have hcoeff1 : 0 ≤ lam ^ 2 * (lam ^ 2 + 2 * lam + 2) := by positivity
    have hcoeff2 : 0 ≤ 2 * lam ^ 2 * (3 * lam ^ 3 + 3 * lam ^ 2 + 2 * lam - 1) :=
      mul_nonneg (by positivity) hcross_pos.le
    have hterm1 := mul_le_mul_of_nonneg_left hc₂_sq hcoeff1
    have hterm2 := mul_le_mul_of_nonneg_left hcross_le hcoeff2
    linarith only [hterm1, hterm2]
  have hF_nonpos : lam ^ 2 * (lam ^ 2 + 2 * lam + 2) * (1 - t) ^ 2 +
      (3 * lam ^ 3 - 2 * lam ^ 2) * (3 * lam ^ 3 + 2 * lam ^ 2 + 2 * lam + 2) * t ^ 2 +
      4 * lam ^ 2 * (lam ^ 2 + lam + 1) * t +
      2 * lam ^ 2 * (3 * lam ^ 3 + 3 * lam ^ 2 + 2 * lam - 1) * (1 - t) * t +
      (1 + lam) ^ 2 - (3 * lam ^ 3 + lam + 1) ^ 2 ≤ 0 := by
    rw [fifthCoeff_poly_factor lam t]
    have hP := fifthCoeffThresholdPoly_nonneg_of_lambdaZero_le hlam0
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hpos_prod : 0 ≤ (1 - t) * lam ^ 2 *
        (2 * fifthCoeffThresholdPoly lam + 3 * lam ^ 2 * (3 * lam + 1) * (1 - lam) * (1 - t)) := by
      positivity
    linarith only [hpos_prod]
  have hsq_bound : 4 * ‖a₅‖ ^ 2 ≤
      4 * (lam ^ 2 * (1 - lam) ^ 2 * ‖c₁‖ ^ 3 + (3 * lam ^ 3 + lam + 1)) ^ 2 := by
    rw [← hLHS]
    calc ‖deriv p 0 * z₀ + iteratedDeriv 2 p 0 / 2 * z₁ +
          iteratedDeriv 3 p 0 / 6 * z₂ + iteratedDeriv 4 p 0 / 24 * z₃‖ ^ 2
        ≤ 4 * (‖z₀‖ ^ 2 + ((deriv p 0 * z₁ + iteratedDeriv 2 p 0 / 2 * z₂ +
              iteratedDeriv 3 p 0 / 6 * z₃) * starRingEnd ℂ z₀).re +
            (‖z₁‖ ^ 2 + ((deriv p 0 * z₂ + iteratedDeriv 2 p 0 / 2 * z₃) *
              starRingEnd ℂ z₁).re + ‖z₂‖ ^ 2 +
              (deriv p 0 * z₃ * starRingEnd ℂ z₂).re + ‖z₃‖ ^ 2)) := by
          linarith only [hlev]
      _ ≤ 4 * ((lam ^ 2 * (1 - lam) ^ 2 * ‖c₁‖ ^ 3) ^ 2 +
            2 * (3 * lam ^ 3 + lam + 1) * (lam ^ 2 * (1 - lam) ^ 2 * ‖c₁‖ ^ 3) +
            (3 * lam ^ 3 + lam + 1) ^ 2) := by
          rw [hz₀_norm]
          linarith only [hterm_z₀, hrem_bd, hF_nonpos]
      _ = 4 * (lam ^ 2 * (1 - lam) ^ 2 * ‖c₁‖ ^ 3 + (3 * lam ^ 3 + lam + 1)) ^ 2 := by ring
  have hc₁_cube_le : ‖c₁‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hc₁_le
  have hlin_le : lam ^ 2 * (1 - lam) ^ 2 * ‖c₁‖ ^ 3 + (3 * lam ^ 3 + lam + 1) ≤
      1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4 := by
    calc lam ^ 2 * (1 - lam) ^ 2 * ‖c₁‖ ^ 3 + (3 * lam ^ 3 + lam + 1)
        ≤ lam ^ 2 * (1 - lam) ^ 2 * 1 + (3 * lam ^ 3 + lam + 1) := by gcongr
      _ = 1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4 := by ring
  have hlin_nn : 0 ≤ lam ^ 2 * (1 - lam) ^ 2 * ‖c₁‖ ^ 3 + (3 * lam ^ 3 + lam + 1) := by
    positivity
  have hsq_le : ‖a₅‖ ^ 2 ≤ (1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4) ^ 2 := by
    have h1 : (lam ^ 2 * (1 - lam) ^ 2 * ‖c₁‖ ^ 3 + (3 * lam ^ 3 + lam + 1)) ^ 2 ≤
        (1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4) ^ 2 := by
      nlinarith only [hlin_le, hlin_nn]
    linarith only [hsq_bound, h1]
  have hrhs_nn : 0 ≤ 1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4 := by positivity
  change ‖a₅‖ ≤ 1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4
  nlinarith only [hsq_le, hrhs_nn, norm_nonneg a₅]

/-- **Fifth-coefficient bound for the class $\mathcal{U}(\lambda)$.** If `lambdaZero ≤ lam ≤ 1`,
`f` belongs to `Papers.arxiv_2011_08700.IsClassU lam`, and `dslope f 0` is subordinate to
`Papers.arxiv_2011_08700.extremalSubordTarget lam`, then
`‖iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)‖ ≤ 1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4`. -/
theorem fifthCoeff_norm_le {lam : ℝ} {f : ℂ → ℂ} (hlam0 : lambdaZero ≤ lam) (hlam1 : lam ≤ 1)
    (hfU : IsClassU lam f) (hsub : IsSubordinate (dslope f 0) (extremalSubordTarget lam)) :
    ‖iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)‖ ≤ 1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4 :=
  fifthCoeff_norm_le_of_isSubordinate hlam0 hlam1 hfU.isNormalizedAnalytic hsub

/-- **Sharpness of the fifth-coefficient estimate.** For `0 < lam ≤ 1`, the extremal function
`Papers.arxiv_2011_08700.extremalClassU lam` belongs to `Papers.arxiv_2011_08700.IsClassU lam`, has
`dslope` subordinate to `Papers.arxiv_2011_08700.extremalSubordTarget lam`, and attains fifth
coefficient norm `1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4`. -/
theorem fifthCoeff_sharp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    ∃ f : ℂ → ℂ, IsClassU lam f ∧
      IsSubordinate (dslope f 0) (extremalSubordTarget lam) ∧
      ‖iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)‖ = 1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4 := by
  refine ⟨extremalClassU lam, isClassU_extremalClassU hlam0 hlam1,
    isSubordinate_dslope_extremalClassU hlam0.le hlam1, ?_⟩
  rw [extremalClassU_def lam, fifthCoeff_extremal_formula hlam0.le hlam1]
  have hcast : (1 + (lam : ℂ) + (lam : ℂ) ^ 2 + (lam : ℂ) ^ 3 + (lam : ℂ) ^ 4) =
      ((1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Combined fifth-coefficient bound and sharpness theorem for $\mathcal{U}(\lambda)$.** For
`lambdaZero ≤ lam ≤ 1`, every `f` in `Papers.arxiv_2011_08700.IsClassU lam` whose difference
quotient `dslope f 0` is subordinate to `Papers.arxiv_2011_08700.extremalSubordTarget lam` satisfies
`‖iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)‖ ≤ 1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4`, and
equality is achieved within this subclass. -/
theorem fifthCoeff_bound_and_sharp {lam : ℝ} (hlam0 : lambdaZero ≤ lam) (hlam1 : lam ≤ 1) :
    (∀ f : ℂ → ℂ, IsClassU lam f →
      IsSubordinate (dslope f 0) (extremalSubordTarget lam) →
      ‖iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)‖ ≤ 1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4) ∧
      ∃ f : ℂ → ℂ, IsClassU lam f ∧
        IsSubordinate (dslope f 0) (extremalSubordTarget lam) ∧
        ‖iteratedDeriv 5 f 0 / (Nat.factorial 5 : ℂ)‖ = 1 + lam + lam ^ 2 + lam ^ 3 + lam ^ 4 :=
  ⟨fun _ hfU hsub ↦ fifthCoeff_norm_le hlam0 hlam1 hfU hsub,
    fifthCoeff_sharp (lambdaZero_pos.trans_le hlam0) hlam1⟩

private theorem extremalClassU_half_witness :
    lambdaZero ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1 ∧
      IsClassU (1 / 2) (extremalClassU (1 / 2)) ∧
      IsSubordinate (dslope (extremalClassU (1 / 2)) 0) (extremalSubordTarget (1 / 2)) ∧
      ‖iteratedDeriv 5 (extremalClassU (1 / 2)) 0 / (Nat.factorial 5 : ℂ)‖ = 31 / 16 := by
  have hlam0 : lambdaZero ≤ (1 / 2 : ℝ) := by linarith [lambdaZero_bounds.2]
  have hlam1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine ⟨hlam0, hlam1, isClassU_extremalClassU (by norm_num) hlam1,
    isSubordinate_dslope_extremalClassU (by norm_num) hlam1, ?_⟩
  rw [extremalClassU_def, fifthCoeff_extremal_formula (by norm_num) hlam1]
  have hval : (1 + ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) ^ 2 +
      ((1 / 2 : ℝ) : ℂ) ^ 3 + ((1 / 2 : ℝ) : ℂ) ^ 4) = ((31 / 16 : ℝ) : ℂ) := by
    norm_num
  rw [hval, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]

end Papers.arxiv_2011_08700
