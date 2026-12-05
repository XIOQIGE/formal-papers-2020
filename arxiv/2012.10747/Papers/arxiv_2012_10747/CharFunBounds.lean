module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Alexey A. Naumov, and
Vladimir V. Ulyanov, "Two-sided inequalities for the density function's maximum of weighted sum
of chi-square variables", arXiv:2012.10747 (v1, 2020-12-19), https://arxiv.org/abs/2012.10747.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2012_10747.WeightedChiSqDefs
public import TauCeti.Probability.Distributions.NoncentralChiSquared.CharFun

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Characteristic-Function Bounds for Weighted Chi-Squared Sums

Exact characteristic-function and modulus formulas, Statulyavichus variance lower bounds, concave
logarithmic box estimates, certified binomial polynomial and improper integral bounds for
$(1 + u^2)^{-3/4}$, and Fourier-inversion upper bounds for the essential density supremum of
finite weighted sums of shifted squared standard normal random variables

$$W_a = \sum_{k=1}^{n} \lambda_k (Z_k - a_k)^2$$

from Sergey G. Bobkov, Alexey A. Naumov, and Vladimir V. Ulyanov, *Two-sided inequalities for the
density function's maximum of weighted sum of chi-square variables*
(`BNU_Arxiv_2020.tex`, `arXiv:2012.10747v1`).

## Main declarations

* `ProbabilityTheory.charFun_map_sub_sq_gaussianReal`,
  `ProbabilityTheory.norm_charFun_map_sub_sq_gaussianReal`,
  `ProbabilityTheory.charFun_weightedChiSq`,
  `ProbabilityTheory.norm_charFun_weightedChiSq`: exact characteristic functions and moduli of a
  shifted squared standard Gaussian law and of `ProbabilityTheory.weightedChiSq`.
* `ProbabilityTheory.weightedChiSq_lower_essSup`,
  `ProbabilityTheory.weightedChiSq_lower_of_ne_top`,
  `ProbabilityTheory.weightedChiSq_lower`: general variance-based lower bounds on
  `ProbabilityTheory.densityEssSup` and `ProbabilityTheory.densityMax` of `W_a`.
* `ProbabilityTheory.sum_log_one_add_ge_of_le_div`,
  `ProbabilityTheory.norm_charFun_centralWeightedChiSq_le`,
  `ProbabilityTheory.integrable_rpow_one_add_mul_sq`,
  `ProbabilityTheory.centralWeightedChiSq_m4_le_half`,
  `ProbabilityTheory.centralWeightedChiSq_m3_lt`: concave-logarithm simplex/box inequality,
  centered characteristic-function upper bound $|f(t)| \le (1 + 4t^2/m)^{-m/4}$, integrability for
  $m \ge 3$, and the Fourier-inversion density bounds $M(W_0) \le 1/2$ ($m = 4$) and
  $M(W_0) < 0.723$ ($m = 3$).
* `ProbabilityTheory.one_add_rpow_neg_three_fourths_le_quad`,
  `ProbabilityTheory.one_add_rpow_neg_three_fourths_le_deg6`,
  `ProbabilityTheory.integral_Ioi_one_one_add_sq_rpow_neg_three_fourths`,
  `ProbabilityTheory.integral_Ioi_one_one_add_sq_rpow_neg_three_fourths_le`,
  `ProbabilityTheory.integral_Ioi_zero_one_add_sq_rpow_neg_three_fourths_le`: certified binomial
  polynomial upper bounds for $(1 + y)^{-3/4}$, exact inversion identity on $(1, \infty)$, and
  certified rational upper bounds on $(1, \infty)$ and $(0, \infty)$.
* `ProbabilityTheory.theorem2_unit_upper`: unit-normalized Fourier-inversion upper bound
  $M(W_a) \le 2 / \sqrt{1 + B_1}$ under $\sum_k \lambda_k^2 = 1$ and $\lambda_1^2 \le 1/3$.

## Source correspondence

* `BNU_Arxiv_2020.tex` (`arXiv:2012.10747v1`):
  - Section 3 (`\label{lowg}`, `\label{lowerg}`, lines 280–309):
    `ProbabilityTheory.weightedChiSq_lower_essSup`,
    `ProbabilityTheory.weightedChiSq_lower_of_ne_top`,
    `ProbabilityTheory.weightedChiSq_lower`.
  - Section 3 (`\label{L1}`, `\label{char}`, lines 315–419):
    `ProbabilityTheory.sum_log_one_add_ge_of_le_div`,
    `ProbabilityTheory.norm_charFun_centralWeightedChiSq_le`,
    `ProbabilityTheory.integrable_rpow_one_add_mul_sq`,
    `ProbabilityTheory.centralWeightedChiSq_m4_le_half`,
    `ProbabilityTheory.one_add_rpow_neg_three_fourths_le_quad`,
    `ProbabilityTheory.one_add_rpow_neg_three_fourths_le_deg6`,
    `ProbabilityTheory.integral_Ioi_one_one_add_sq_rpow_neg_three_fourths`,
    `ProbabilityTheory.integral_Ioi_one_one_add_sq_rpow_neg_three_fourths_le`,
    `ProbabilityTheory.integral_Ioi_zero_one_add_sq_rpow_neg_three_fourths_le`,
    `ProbabilityTheory.centralWeightedChiSq_m3_lt`.
  - Section 2 and Section 4 (`\label{2}`, `\label{char2}`, `\label{char3}`, lines 218–233 and
    592–745): `ProbabilityTheory.charFun_map_sub_sq_gaussianReal`,
    `ProbabilityTheory.norm_charFun_map_sub_sq_gaussianReal`,
    `ProbabilityTheory.charFun_weightedChiSq`,
    `ProbabilityTheory.norm_charFun_weightedChiSq`,
    `ProbabilityTheory.theorem2_unit_upper`.

## Formalization notes

* In `arXiv:2012.10747v1`, Section 4 (line 634), the displayed formula for
  $\mathbb{E}\,e^{it(Z - a)^2}$ writes $\exp\{a^2 \frac{it}{1 - it}\}$ in place of
  $\exp\{a^2 \frac{it}{1 - 2it}\}$; the immediately following modulus identity on lines 638–639
  uses the intended denominator $1 - 2it$
  (`Papers.«arxiv_2012_10747».charFun_map_sub_sq_gaussianReal`,
  `Papers.«arxiv_2012_10747».norm_charFun_map_sub_sq_gaussianReal`).
* In `arXiv:2012.10747v1`, Section 4 (lines 663–671 and 731–738), relaxing
  $3\log(1 + 4t^2/3)$ on line 663 to $3\log(1 + t^2)$ leads on line 737 to the integral
  $\int_{\sqrt{3}/2}^\infty (1 + t^2)^{-3/4}\,dt \approx 1.8750$, which exceeds the intermediate
  numerical figure $1.68$. Retaining the sharper factor $(1 + 4t^2/3)^{-3/4}$ already proved on
  line 663 yields
  $\int_{\sqrt{3}/2}^\infty (1 + 4t^2/3)^{-3/4}\,dt = \frac{\sqrt{3}}{2}\int_1^\infty
  (1 + u^2)^{-3/4}\,du < 1.552$ together with $\sqrt{1 + B_1}\,e^{-3B_1/4} \le 1$, establishing
  the stated conclusion $M(W_a) \le 2 / \sqrt{A_1 + B_1}$
  (`Papers.«arxiv_2012_10747».theorem2_unit_upper`).
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.«arxiv_2012_10747»

/-! ### Exact characteristic-function and modulus formulas -/

/-- Characteristic function of `(Z - b) ^ 2` for `Z ~ N(0, 1)`, expressed with the principal
complex square-root branch `(1 - 2 i t) ^ (-1 / 2)`. -/
theorem charFun_map_sub_sq_gaussianReal (b t : ℝ) :
    charFun ((gaussianReal 0 1).map (fun z : ℝ ↦ (z - b) ^ 2)) t =
      (1 - 2 * Complex.I * t) ^ (-(1 : ℂ) / 2) *
        Complex.exp ((b : ℂ) ^ 2 * Complex.I * t / (1 - 2 * Complex.I * t)) := by
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hmap := (hasLaw_sub_sq_noncentralChiSquared hlaw b).map_eq
  dsimp only [id_eq] at hmap
  rw [hmap, TauCeti.Probability.charFun_noncentralChiSquaredMeasure zero_le_one]
  have hb : (((‖b‖₊ ^ 2 : ℝ≥0) : ℝ) : ℂ) = (b : ℂ) ^ 2 := by
    rw [NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs, Complex.ofReal_pow]
  rw [Complex.ofReal_one, hb]

/-- Modulus of the characteristic function of `(Z - b) ^ 2` for `Z ~ N(0, 1)`. -/
theorem norm_charFun_map_sub_sq_gaussianReal (b t : ℝ) :
    ‖charFun ((gaussianReal 0 1).map (fun z : ℝ ↦ (z - b) ^ 2)) t‖ =
      (1 + 4 * t ^ 2) ^ (-(1 : ℝ) / 4) * Real.exp (-2 * b ^ 2 * t ^ 2 / (1 + 4 * t ^ 2)) := by
  rw [charFun_map_sub_sq_gaussianReal, norm_mul, Complex.norm_exp]
  have hexp_pow : (-(1 : ℂ) / 2) = (((-(1 : ℝ) / 2) : ℝ) : ℂ) := by push_cast; ring
  have hnorm_base : ‖(1 : ℂ) - 2 * Complex.I * t‖ = (1 + 4 * t ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [Complex.norm_def, Real.sqrt_eq_rpow]
    congr 1
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.re_ofNat, Complex.I_re, Complex.im_ofNat, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
    ring
  have hpow : ‖(1 - 2 * Complex.I * t) ^ (-(1 : ℂ) / 2)‖ = (1 + 4 * t ^ 2) ^ (-(1 : ℝ) / 4) := by
    rw [hexp_pow, Complex.norm_cpow_real, hnorm_base, ← Real.rpow_mul (by positivity)]
    norm_num
  have hre : ((b : ℂ) ^ 2 * Complex.I * t / (1 - 2 * Complex.I * t)).re =
      -2 * b ^ 2 * t ^ 2 / (1 + 4 * t ^ 2) := by
    have hz_eq : (b : ℂ) ^ 2 * Complex.I * t = ((b ^ 2 * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hw_eq : (1 : ℂ) - 2 * Complex.I * t = ((1 : ℝ) : ℂ) + ((-2 * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hw_re : ((1 : ℂ) - 2 * Complex.I * t).re = 1 := by simp [hw_eq]
    have hw_im : ((1 : ℂ) - 2 * Complex.I * t).im = -2 * t := by simp [hw_eq]
    have hw_nsq : Complex.normSq ((1 : ℂ) - 2 * Complex.I * t) = 1 + 4 * t ^ 2 := by
      rw [Complex.normSq_apply, hw_re, hw_im]; ring
    rw [Complex.div_re, hz_eq]
    have hz_re : (((b ^ 2 * t : ℝ) : ℂ) * Complex.I).re = 0 := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hz_im : (((b ^ 2 * t : ℝ) : ℂ) * Complex.I).im = b ^ 2 * t := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hz_re, hz_im, hw_re, hw_im, hw_nsq]
    ring
  rw [hpow, hre]

/-- Characteristic function of a weighted sum of shifted squared independent standard Gaussian
random variables `weightedChiSq Z lam a`. -/
theorem charFun_weightedChiSq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) (lam a : Fin n → ℝ) (t : ℝ) :
    charFun (P.map (weightedChiSq Z lam a)) t =
      ∏ k : Fin n, charFun ((gaussianReal 0 1).map (fun z : ℝ ↦ (z - a k) ^ 2)) (lam k * t) := by
  let T : Fin n → Ω → ℝ := fun k ω ↦ lam k * (Z k ω - a k) ^ 2
  have hT_indep : iIndepFun T P := by
    change iIndepFun (fun k ↦ (fun x : ℝ ↦ lam k * (x - a k) ^ 2) ∘ Z k) P
    exact hindep.comp (fun k x ↦ lam k * (x - a k) ^ 2) (fun _ ↦ by fun_prop)
  have hT_meas : ∀ k, AEMeasurable (T k) P := fun k ↦
    (((hlaw k).aemeasurable.sub_const (a k)).pow_const 2).const_mul (lam k)
  rw [weightedChiSq_def]
  have hprod := congrFun (hT_indep.charFun_map_fun_sum_eq_prod hT_meas) t
  rw [Finset.prod_apply] at hprod
  rw [hprod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hsq_meas : AEMeasurable (fun ω ↦ (Z k ω - a k) ^ 2) P :=
    ((hlaw k).aemeasurable.sub_const (a k)).pow_const 2
  dsimp only [T]
  rw [charFun_map_mul_comp hsq_meas (lam k) t]
  have hmap : P.map (fun ω ↦ (Z k ω - a k) ^ 2) =
      (gaussianReal 0 1).map (fun z : ℝ ↦ (z - a k) ^ 2) := by
    rw [← (hlaw k).map_eq,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hlaw k).aemeasurable]
    rfl
  rw [hmap]

/-- Modulus of the characteristic function of `weightedChiSq Z lam a` for independent standard
Gaussian random variables `Z`. -/
theorem norm_charFun_weightedChiSq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) (lam a : Fin n → ℝ) (t : ℝ) :
    ‖charFun (P.map (weightedChiSq Z lam a)) t‖ =
      (∏ k : Fin n, (1 + 4 * (lam k * t) ^ 2) ^ (-(1 : ℝ) / 4)) *
        Real.exp (-2 * ∑ k : Fin n, a k ^ 2 * (lam k * t) ^ 2 / (1 + 4 * (lam k * t) ^ 2)) := by
  rw [charFun_weightedChiSq hindep hlaw lam a t, norm_prod]
  simp_rw [norm_charFun_map_sub_sq_gaussianReal, Finset.prod_mul_distrib, ← Real.exp_sum,
    Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-! ### Variance-based density lower bounds -/

/-- When `densityEssSup (P.map (weightedChiSq Z lam a)) ≠ ⊤`, the real essential density supremum
`densityMax` satisfies `(4 * √3 * √(A_1 + B_1))⁻¹ ≤ densityMax (P.map (weightedChiSq Z lam a))`. -/
theorem weightedChiSq_lower {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {lam : Fin n → ℝ}
    (hpos : ∀ k, 0 < lam k) (a : Fin n → ℝ)
    (hM : densityEssSup (P.map (weightedChiSq Z lam a)) ≠ ⊤) :
    (4 * Real.sqrt 3 * Real.sqrt (weightedChiSqA1 lam + weightedChiSqB1 lam a))⁻¹ ≤
      densityMax (P.map (weightedChiSq Z lam a)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : HasPDF (weightedChiSq Z lam a) P := hasPDF_weightedChiSq hn hindep hlaw hpos a
  have hstat := one_div_twelve_le_densityMax_sq_mul_variance
    (memLp_two_weightedChiSq hlaw lam a) hM
  rw [variance_weightedChiSq hindep hlaw lam a] at hstat
  set S : ℝ := weightedChiSqA1 lam + weightedChiSqB1 lam a
  have hA1_pos : 0 < weightedChiSqA1 lam := weightedChiSqA1_pos hn fun k ↦ (hpos k).ne'
  have hS_pos : 0 < S := add_pos_of_pos_of_nonneg hA1_pos (weightedChiSqB1_nonneg lam a)
  have hvar_le : 2 * weightedChiSqA1 lam + 4 * weightedChiSqB1 lam a ≤ 4 * S := by
    dsimp [S]; linarith
  set M : ℝ := densityMax (P.map (weightedChiSq Z lam a))
  have hM_nn : 0 ≤ M := densityMax_nonneg _
  have h12 : (1 / 12 : ℝ) ≤ M ^ 2 * (4 * S) :=
    hstat.trans (mul_le_mul_of_nonneg_left hvar_le (sq_nonneg M))
  have hden_pos : 0 < 4 * Real.sqrt 3 * Real.sqrt S := by positivity
  have hsq : ((4 * Real.sqrt 3 * Real.sqrt S)⁻¹) ^ 2 ≤ M ^ 2 := by
    have hden_sq : (4 * Real.sqrt 3 * Real.sqrt S) ^ 2 = 48 * S := by
      calc (4 * Real.sqrt 3 * Real.sqrt S) ^ 2
          = 16 * (Real.sqrt 3) ^ 2 * (Real.sqrt S) ^ 2 := by ring
        _ = 16 * 3 * S := by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hS_pos.le]
        _ = 48 * S := by ring
    rw [inv_pow, hden_sq, inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  nlinarith [inv_nonneg.mpr hden_pos.le]

/-- Real-power formulation of `ProbabilityTheory.weightedChiSq_lower`: under
`densityEssSup (P.map (weightedChiSq Z lam a)) ≠ ⊤`,
`(4 * √3)⁻¹ * (A_1 + B_1) ^ (-1 / 2) ≤ densityMax (P.map (weightedChiSq Z lam a))`. -/
theorem weightedChiSq_lower_of_ne_top {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {lam : Fin n → ℝ}
    (hpos : ∀ k, 0 < lam k) (a : Fin n → ℝ)
    (hM : densityEssSup (P.map (weightedChiSq Z lam a)) ≠ ⊤) :
    (4 * Real.sqrt 3)⁻¹ * (weightedChiSqA1 lam + weightedChiSqB1 lam a) ^ (-(1 / 2 : ℝ)) ≤
      densityMax (P.map (weightedChiSq Z lam a)) := by
  have hS_pos : 0 < weightedChiSqA1 lam + weightedChiSqB1 lam a :=
    add_pos_of_pos_of_nonneg (weightedChiSqA1_pos hn fun k ↦ (hpos k).ne')
      (weightedChiSqB1_nonneg lam a)
  have heq : (4 * Real.sqrt 3)⁻¹ *
      (weightedChiSqA1 lam + weightedChiSqB1 lam a) ^ (-(1 / 2 : ℝ)) =
      (4 * Real.sqrt 3 * Real.sqrt (weightedChiSqA1 lam + weightedChiSqB1 lam a))⁻¹ := by
    rw [show (-(1 / 2 : ℝ)) = -((1 / 2 : ℝ)) by ring, Real.rpow_neg hS_pos.le,
      ← Real.sqrt_eq_rpow, mul_inv, mul_inv, mul_assoc]
    ring
  rw [heq]
  exact weightedChiSq_lower hn hindep hlaw hpos a hM

/-- Unconditional extended-nonnegative lower bound on the essential density supremum of
`weightedChiSq Z lam a` for `1 ≤ n` and strictly positive weights `lam`. -/
theorem weightedChiSq_lower_essSup {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {lam : Fin n → ℝ}
    (hpos : ∀ k, 0 < lam k) (a : Fin n → ℝ) :
    ENNReal.ofReal ((4 * Real.sqrt 3 *
      Real.sqrt (weightedChiSqA1 lam + weightedChiSqB1 lam a))⁻¹) ≤
      densityEssSup (P.map (weightedChiSq Z lam a)) := by
  by_cases hM : densityEssSup (P.map (weightedChiSq Z lam a)) = ⊤
  · rw [hM]; exact le_top
  · rw [← ofReal_densityMax hM]
    exact ENNReal.ofReal_le_ofReal (weightedChiSq_lower hn hindep hlaw hpos a hM)

/-! ### Concave-logarithm box inequality and centered characteristic-function bounds -/

/-- Concave-logarithm inequality on the hypercube-simplex intersection
`{u : Fin n → ℝ | 0 ≤ u_k ≤ 1 / m ∧ ∑ k, u_k = 1}`: for every `c ≥ 0` and `m ≥ 1`,
`m * log (1 + c / m) ≤ ∑ k, log (1 + c * u k)`. -/
theorem sum_log_one_add_ge_of_le_div {n m : ℕ} (hm : 1 ≤ m) {u : Fin n → ℝ}
    (hu0 : ∀ k, 0 ≤ u k) (hum : ∀ k, u k ≤ 1 / (m : ℝ)) (hsum : ∑ k, u k = 1)
    {c : ℝ} (hc : 0 ≤ c) :
    (m : ℝ) * Real.log (1 + c / m) ≤ ∑ k : Fin n, Real.log (1 + c * u k) := by
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hterm : ∀ k : Fin n,
      ((m : ℝ) * u k) * Real.log (1 + c / m) ≤ Real.log (1 + c * u k) := by
    intro k
    have ha : 0 ≤ (m : ℝ) * u k := mul_nonneg hm_pos.le (hu0 k)
    have hmu_le : (m : ℝ) * u k ≤ 1 := by
      calc (m : ℝ) * u k ≤ (m : ℝ) * (1 / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (hum k) hm_pos.le
        _ = 1 := by field_simp
    have h1c_pos : 0 < 1 + c / (m : ℝ) := by positivity
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr h1c_pos)
      (Set.mem_Ioi.mpr zero_lt_one) ha (sub_nonneg.mpr hmu_le) (by ring)
    have hcomb : ((m : ℝ) * u k) • (1 + c / (m : ℝ)) + (1 - (m : ℝ) * u k) • (1 : ℝ) =
        1 + c * u k := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [hcomb] at hconc
    simpa only [smul_eq_mul, Real.log_one, mul_zero, add_zero] using hconc
  calc (m : ℝ) * Real.log (1 + c / m)
      = (∑ k : Fin n, (m : ℝ) * u k) * Real.log (1 + c / m) := by
        rw [← Finset.mul_sum, hsum, mul_one]
    _ = ∑ k : Fin n, ((m : ℝ) * u k) * Real.log (1 + c / m) := Finset.sum_mul _ _ _
    _ ≤ ∑ k : Fin n, Real.log (1 + c * u k) := Finset.sum_le_sum fun k _ ↦ hterm k

private lemma prod_one_add_four_mul_sq_rpow_le {n m : ℕ} (hm : 1 ≤ m) {alpha : Fin n → ℝ}
    (hsum : ∑ k, alpha k ^ 2 = 1) (hbdd : ∀ k, alpha k ^ 2 ≤ 1 / (m : ℝ)) (t : ℝ) :
    (∏ k : Fin n, (1 + 4 * (alpha k * t) ^ 2) ^ (-(1 : ℝ) / 4)) ≤
      (1 + 4 * t ^ 2 / m) ^ (-((m : ℝ) / 4)) := by
  have hm_pos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlog := sum_log_one_add_ge_of_le_div hm (fun k ↦ sq_nonneg (alpha k)) hbdd hsum
    (by positivity : 0 ≤ 4 * t ^ 2)
  have hprod_eq : (∏ k : Fin n, (1 + 4 * (alpha k * t) ^ 2) ^ (-(1 : ℝ) / 4)) =
      Real.exp (-(1 / 4 : ℝ) * ∑ k : Fin n, Real.log (1 + 4 * t ^ 2 * alpha k ^ 2)) := by
    have hfac : ∀ k : Fin n, (1 + 4 * (alpha k * t) ^ 2) ^ (-(1 : ℝ) / 4) =
        Real.exp (-(1 / 4 : ℝ) * Real.log (1 + 4 * t ^ 2 * alpha k ^ 2)) := by
      intro k
      have harg : 1 + 4 * (alpha k * t) ^ 2 = 1 + 4 * t ^ 2 * alpha k ^ 2 := by ring
      rw [harg, Real.rpow_def_of_pos (by positivity)]
      ring_nf
    simp_rw [hfac, ← Real.exp_sum, ← Finset.mul_sum]
  rw [hprod_eq, Real.rpow_def_of_pos (by positivity)]
  exact Real.exp_le_exp.mpr (by linarith)

/-- Upper bound on the modulus of the characteristic function of a centered weighted chi-square
sum `weightedChiSq Z alpha 0` with `∑ k, alpha k ^ 2 = 1` and `alpha k ^ 2 ≤ 1 / m`. -/
theorem norm_charFun_centralWeightedChiSq_le {n m : ℕ} (hm : 1 ≤ m) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {alpha : Fin n → ℝ}
    (hsum : ∑ k, alpha k ^ 2 = 1) (hbdd : ∀ k, alpha k ^ 2 ≤ 1 / (m : ℝ)) (t : ℝ) :
    ‖charFun (P.map (weightedChiSq Z alpha 0)) t‖ ≤
      (1 + 4 * t ^ 2 / m) ^ (-((m : ℝ) / 4)) := by
  rw [norm_charFun_weightedChiSq hindep hlaw alpha 0 t]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    zero_div, Finset.sum_const_zero, mul_zero, Real.exp_zero, mul_one]
  exact prod_one_add_four_mul_sq_rpow_le hm hsum hbdd t

/-- For `3 ≤ m` and `0 < c`, the function `t ↦ (1 + c * t ^ 2) ^ (-m / 4)` is Lebesgue integrable
on `ℝ`. -/
theorem integrable_rpow_one_add_mul_sq {m : ℕ} (hm : 3 ≤ m) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ (1 + c * t ^ 2) ^ (-((m : ℝ) / 4))) volume := by
  have hnr : (Module.finrank ℝ ℝ : ℝ) < (m : ℝ) / 2 := by
    rw [Module.finrank_self, Nat.cast_one]
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    linarith
  have hbase : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (-((m : ℝ) / 4))) volume := by
    refine (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) hnr).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]
    ring_nf
  have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  refine (hbase.comp_mul_left' hsc).congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [mul_pow, Real.sq_sqrt hc.le]

private lemma integrable_charFun_of_norm_le {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ}
    (hg : Integrable g volume) (hle : ∀ t, ‖charFun μ t‖ ≤ g t) :
    Integrable (charFun μ) volume :=
  hg.mono' measurable_charFun.aestronglyMeasurable (Filter.Eventually.of_forall hle)

private lemma integral_norm_charFun_eq_two_mul_Ioi (μ : Measure ℝ)
    (hint : Integrable (charFun μ) volume) :
    ∫ t : ℝ, ‖charFun μ t‖ = 2 * ∫ t in Set.Ioi (0 : ℝ), ‖charFun μ t‖ := by
  have h_eq : ∫ t : ℝ in Set.Iic 0, ‖charFun μ t‖ = ∫ t : ℝ in Set.Ioi 0, ‖charFun μ t‖ := by
    simpa [neg_zero] using (integral_comp_neg_Ioi (0 : ℝ) (fun t : ℝ ↦ ‖charFun μ t‖)).symm.trans
      (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [charFun_neg, RCLike.norm_conj])
  rw [← integral_add_compl measurableSet_Ioi hint.norm, compl_Ioi, h_eq, two_mul]

/-- Centered weighted chi-square Fourier-inversion density bound in the `m = 4` regime
(`∑ k, alpha k ^ 2 = 1` and `∀ k, alpha k ^ 2 ≤ 1 / 4`): the law has finite essential density
supremum bounded by `1 / 2`, its inversion density `charFunDensity` is pointwise bounded by
`1 / 2`, and the law equals `volume.withDensity (ENNReal.ofReal ∘ charFunDensity)`. -/
theorem centralWeightedChiSq_m4_le_half {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {alpha : Fin n → ℝ}
    (hsum : ∑ k, alpha k ^ 2 = 1) (hbdd : ∀ k, alpha k ^ 2 ≤ 1 / 4) :
    densityEssSup (P.map (weightedChiSq Z alpha 0)) ≠ ⊤ ∧
      densityMax (P.map (weightedChiSq Z alpha 0)) ≤ 1 / 2 ∧
      (∀ x, (P.map (weightedChiSq Z alpha 0)).charFunDensity x ≤ 1 / 2) ∧
      P.map (weightedChiSq Z alpha 0) =
        volume.withDensity fun x ↦
          ENNReal.ofReal ((P.map (weightedChiSq Z alpha 0)).charFunDensity x) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set μ : Measure ℝ := P.map (weightedChiSq Z alpha 0)
  have hcf_le : ∀ t : ℝ, ‖charFun μ t‖ ≤ (1 + t ^ 2)⁻¹ := by
    intro t
    have h := norm_charFun_centralWeightedChiSq_le (m := 4) (by norm_num) hindep hlaw hsum
      (by simpa using hbdd) t
    have hrhs : (1 + 4 * t ^ 2 / (4 : ℕ)) ^ (-((4 : ℕ) / 4 : ℝ)) = (1 + t ^ 2)⁻¹ := by
      have h1 : 1 + 4 * t ^ 2 / (4 : ℝ) = 1 + t ^ 2 := by ring
      have h2 : -((4 : ℝ) / 4) = (-1 : ℝ) := by norm_num
      push_cast; rw [h1, h2, Real.rpow_neg_one]
    exact h.trans_eq hrhs
  have hint : Integrable (charFun μ) volume :=
    integrable_charFun_of_norm_le integrable_inv_one_add_sq hcf_le
  have hint_le : (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ t‖ ≤ 1 / 2 := by
    have hmono : ∫ t : ℝ, ‖charFun μ t‖ ≤ Real.pi :=
      (integral_mono hint.norm integrable_inv_one_add_sq hcf_le).trans_eq
        integral_univ_inv_one_add_sq
    calc (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ t‖
        ≤ (2 * Real.pi)⁻¹ * Real.pi := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = 1 / 2 := by have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp
  exact ⟨densityEssSup_ne_top_of_integrable_charFun hint,
    (densityMax_le_of_integrable_charFun hint).trans hint_le,
    fun x ↦ (Measure.charFunDensity_le μ x).trans hint_le,
    Measure.eq_withDensity_charFunDensity hint⟩

/-! ### Certified binomial polynomial and improper integral bounds for `(1 + u ^ 2) ^ (-3 / 4)` -/

private lemma one_add_rpow_neg_three_fourths_le_of_deriv {P P' : ℝ → ℝ} (hP0 : P 0 = 1)
    (hd : ∀ x : ℝ, HasDerivAt P (P' x) x)
    (hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 + x) * P' x + (3 / 4 : ℝ) * P x) {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) ^ (-(3 / 4 : ℝ)) ≤ P y := by
  let F : ℝ → ℝ := fun x ↦ P x * (1 + x) ^ (3 / 4 : ℝ)
  let F' : ℝ → ℝ := fun x ↦
    ((1 + x) * P' x + (3 / 4 : ℝ) * P x) * (1 + x) ^ (-(1 / 4 : ℝ))
  have hP_cont : Continuous P := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hF_cont : ContinuousOn F (Set.Ici 0) :=
    hP_cont.continuousOn.mul ((continuous_const.add continuous_id).continuousOn.rpow_const
      fun x hx ↦ Or.inl (by change 1 + x ≠ 0; have hx0 : 0 ≤ x := Set.mem_Ici.mp hx; linarith))
  have hF_deriv : ∀ x ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt F (F' x) (interior (Set.Ici (0 : ℝ))) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx1 : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    have hrpow : HasDerivAt (fun z : ℝ ↦ (1 + z) ^ (3 / 4 : ℝ))
        ((3 / 4 : ℝ) * (1 + x) ^ (-(1 / 4 : ℝ))) x := by
      have h1 := ((hasDerivAt_id x).const_add 1).rpow_const (p := (3 / 4 : ℝ)) (Or.inl hx1.ne')
      simpa [show (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) by norm_num] using h1
    have hmul := (hd x).mul hrpow
    have hval : P' x * (1 + x) ^ (3 / 4 : ℝ) + P x * ((3 / 4 : ℝ) * (1 + x) ^ (-(1 / 4 : ℝ))) =
        F' x := by
      have hsplit : (1 + x) ^ (3 / 4 : ℝ) = (1 + x) * (1 + x) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_one_add' hx1.le (by norm_num)]
        norm_num
      dsimp [F']; rw [hsplit]; ring
    rw [hval] at hmul
    exact hmul.hasDerivWithinAt
  have hF'_nn : ∀ x ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ F' x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    have h1x : 0 ≤ 1 + x := by linarith
    exact mul_nonneg (hnn x hx0) (Real.rpow_nonneg h1x _)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hF_cont hF_deriv hF'_nn
  have h0y : F 0 ≤ F y := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
  have hF0 : F 0 = 1 := by simp [F, hP0]
  rw [hF0] at h0y
  have hy1 : 0 < 1 + y := by linarith
  calc (1 + y) ^ (-(3 / 4 : ℝ))
      = 1 * (1 + y) ^ (-(3 / 4 : ℝ)) := (one_mul _).symm
    _ ≤ F y * (1 + y) ^ (-(3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right h0y (Real.rpow_nonneg hy1.le _)
    _ = P y * ((1 + y) ^ (3 / 4 : ℝ) * (1 + y) ^ (-(3 / 4 : ℝ))) := by dsimp [F]; ring
    _ = P y := by rw [← Real.rpow_add hy1, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Certified quadratic binomial upper bound `(1 + y) ^ (-3 / 4) ≤ 1 - (3 / 4) y + (21 / 32) y ^ 2`
for all `y ≥ 0`. -/
theorem one_add_rpow_neg_three_fourths_le_quad {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) ^ (-(3 / 4 : ℝ)) ≤ 1 - (3 / 4 : ℝ) * y + (21 / 32 : ℝ) * y ^ 2 := by
  refine one_add_rpow_neg_three_fourths_le_of_deriv
    (P := fun x ↦ 1 - (3 / 4 : ℝ) * x + (21 / 32 : ℝ) * x ^ 2)
    (P' := fun x ↦ -(3 / 4 : ℝ) + (21 / 16 : ℝ) * x)
    (by norm_num) (fun x ↦ ?_) (fun x _ ↦ ?_) hy
  · have h := ((hasDerivAt_const x (1 : ℝ)).fun_sub
      ((hasDerivAt_id' x).const_mul (3 / 4 : ℝ))).fun_add
      ((hasDerivAt_pow 2 x).const_mul (21 / 32 : ℝ))
    convert h using 1
    ring
  · have hid : (1 + x) * (-(3 / 4 : ℝ) + (21 / 16 : ℝ) * x) +
        (3 / 4 : ℝ) * (1 - (3 / 4 : ℝ) * x + (21 / 32 : ℝ) * x ^ 2) =
        (231 / 128 : ℝ) * x ^ 2 := by ring
    rw [hid]; positivity

/-- Certified degree-6 binomial Taylor upper bound for `(1 + y) ^ (-3 / 4)` valid for all
`y ≥ 0`. -/
theorem one_add_rpow_neg_three_fourths_le_deg6 {y : ℝ} (hy : 0 ≤ y) :
    (1 + y) ^ (-(3 / 4 : ℝ)) ≤
      1 - (3 / 4 : ℝ) * y + (21 / 32 : ℝ) * y ^ 2 - (77 / 128 : ℝ) * y ^ 3 +
        (1155 / 2048 : ℝ) * y ^ 4 - (4389 / 8192 : ℝ) * y ^ 5 +
        (33649 / 65536 : ℝ) * y ^ 6 := by
  refine one_add_rpow_neg_three_fourths_le_of_deriv
    (P := fun x ↦ 1 - (3 / 4 : ℝ) * x + (21 / 32 : ℝ) * x ^ 2 - (77 / 128 : ℝ) * x ^ 3 +
      (1155 / 2048 : ℝ) * x ^ 4 - (4389 / 8192 : ℝ) * x ^ 5 + (33649 / 65536 : ℝ) * x ^ 6)
    (P' := fun x ↦ -(3 / 4 : ℝ) + (21 / 16 : ℝ) * x - (231 / 128 : ℝ) * x ^ 2 +
      (1155 / 512 : ℝ) * x ^ 3 - (21945 / 8192 : ℝ) * x ^ 4 + (100947 / 32768 : ℝ) * x ^ 5)
    (by norm_num) (fun x ↦ ?_) (fun x _ ↦ ?_) hy
  · have h := ((((((hasDerivAt_const x (1 : ℝ)).fun_sub
      ((hasDerivAt_id' x).const_mul (3 / 4 : ℝ))).fun_add
      ((hasDerivAt_pow 2 x).const_mul (21 / 32 : ℝ))).fun_sub
      ((hasDerivAt_pow 3 x).const_mul (77 / 128 : ℝ))).fun_add
      ((hasDerivAt_pow 4 x).const_mul (1155 / 2048 : ℝ))).fun_sub
      ((hasDerivAt_pow 5 x).const_mul (4389 / 8192 : ℝ))).fun_add
      ((hasDerivAt_pow 6 x).const_mul (33649 / 65536 : ℝ))
    convert h using 1
    ring
  · have hid : (1 + x) * (-(3 / 4 : ℝ) + (21 / 16 : ℝ) * x - (231 / 128 : ℝ) * x ^ 2 +
          (1155 / 512 : ℝ) * x ^ 3 - (21945 / 8192 : ℝ) * x ^ 4 +
          (100947 / 32768 : ℝ) * x ^ 5) +
        (3 / 4 : ℝ) * (1 - (3 / 4 : ℝ) * x + (21 / 32 : ℝ) * x ^ 2 - (77 / 128 : ℝ) * x ^ 3 +
          (1155 / 2048 : ℝ) * x ^ 4 - (4389 / 8192 : ℝ) * x ^ 5 +
          (33649 / 65536 : ℝ) * x ^ 6) =
        (908523 / 262144 : ℝ) * x ^ 6 := by ring
    rw [hid]; positivity

/-- Change-of-variables identity `u = v ^ (-2)` transforming the improper tail integral
`∫_{1}^{∞} (1 + u ^ 2) ^ (-3 / 4) du` into the proper interval integral
`2 * ∫_{0}^{1} (1 + v ^ 4) ^ (-3 / 4) dv`. -/
theorem integral_Ioi_one_one_add_sq_rpow_neg_three_fourths :
    ∫ u in Set.Ioi (1 : ℝ), (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) =
      2 * ∫ v in (0 : ℝ)..1, (1 + v ^ 4) ^ (-(3 / 4 : ℝ)) := by
  let f : ℝ → ℝ := fun v ↦ (v ^ 2)⁻¹
  let f' : ℝ → ℝ := fun v ↦ -2 / v ^ 3
  have himg : f '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (1 : ℝ) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi, f]
    constructor
    · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩
      exact one_lt_inv_iff₀.mpr ⟨sq_pos_of_pos hv0, by nlinarith⟩
    · intro hu
      have hu0 : 0 < u := zero_lt_one.trans hu
      refine ⟨(Real.sqrt u)⁻¹, ⟨by positivity, ?_⟩, ?_⟩
      · exact inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; linarith)
      · rw [inv_pow, inv_inv, Real.sq_sqrt hu0.le]
  have hf_deriv : ∀ v ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt f (f' v) (Set.Ioo (0 : ℝ) 1) v := by
    intro v hv
    have hd : HasDerivAt f (f' v) v := by
      convert (hasDerivAt_pow 2 v).inv (pow_ne_zero 2 hv.1.ne') using 1
      dsimp [f']; field_simp
    exact hd.hasDerivWithinAt
  have hf_inj : Set.InjOn f (Set.Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have hsq : x ^ 2 = y ^ 2 := inv_inj.mp hxy
    nlinarith [hx.1, hy.1]
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hf_deriv hf_inj]
  have hcongr : ∫ v in Set.Ioo (0 : ℝ) 1, |f' v| • (1 + (f v) ^ 2) ^ (-(3 / 4 : ℝ)) =
      ∫ v in Set.Ioo (0 : ℝ) 1, 2 * (1 + v ^ 4) ^ (-(3 / 4 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    have hv0 : 0 < v := hv.1
    have hv_ne : v ≠ 0 := hv0.ne'
    have habs : |f' v| = 2 / v ^ 3 := by
      dsimp [f']; rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    have hinside : 1 + (f v) ^ 2 = (v ^ 4)⁻¹ * (1 + v ^ 4) := by
      dsimp [f]; field_simp; ring
    have hv4_rpow : ((v ^ 4)⁻¹) ^ (-(3 / 4 : ℝ)) = v ^ 3 := by
      have h1 : (v ^ 4)⁻¹ = v ^ (-4 : ℝ) := by
        rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hv0.le, Real.rpow_natCast]
      rw [h1, ← Real.rpow_mul hv0.le, show (-4 : ℝ) * -(3 / 4 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    dsimp only [smul_eq_mul]
    rw [habs, hinside, Real.mul_rpow (by positivity) (by positivity), hv4_rpow]
    field_simp
  rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma intervalIntegral_one_add_pow_rpow_neg_three_fourths_le_deg6
    (p : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    ∫ x in (0 : ℝ)..b, (1 + x ^ p) ^ (-(3 / 4 : ℝ)) ≤
      b - (3 / 4 : ℝ) * b ^ (p + 1) / (p + 1) +
        (21 / 32 : ℝ) * b ^ (2 * p + 1) / (2 * p + 1) -
        (77 / 128 : ℝ) * b ^ (3 * p + 1) / (3 * p + 1) +
        (1155 / 2048 : ℝ) * b ^ (4 * p + 1) / (4 * p + 1) -
        (4389 / 8192 : ℝ) * b ^ (5 * p + 1) / (5 * p + 1) +
        (33649 / 65536 : ℝ) * b ^ (6 * p + 1) / (6 * p + 1) := by
  let Q : ℝ → ℝ := fun x ↦
    1 - (3 / 4 : ℝ) * x ^ p + (21 / 32 : ℝ) * (x ^ p) ^ 2 - (77 / 128 : ℝ) * (x ^ p) ^ 3 +
      (1155 / 2048 : ℝ) * (x ^ p) ^ 4 - (4389 / 8192 : ℝ) * (x ^ p) ^ 5 +
      (33649 / 65536 : ℝ) * (x ^ p) ^ 6
  let G : ℝ → ℝ := fun x ↦
    x - (3 / 4 : ℝ) * x ^ (p + 1) / (p + 1) +
      (21 / 32 : ℝ) * x ^ (2 * p + 1) / (2 * p + 1) -
      (77 / 128 : ℝ) * x ^ (3 * p + 1) / (3 * p + 1) +
      (1155 / 2048 : ℝ) * x ^ (4 * p + 1) / (4 * p + 1) -
      (4389 / 8192 : ℝ) * x ^ (5 * p + 1) / (5 * p + 1) +
      (33649 / 65536 : ℝ) * x ^ (6 * p + 1) / (6 * p + 1)
  have hf : IntervalIntegrable (fun x : ℝ ↦ (1 + x ^ p) ^ (-(3 / 4 : ℝ))) volume 0 b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hb]
    exact ((continuous_const.add (continuous_pow p)).continuousOn).rpow_const fun x hx ↦
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hx.1 p)))
  have hQ_cont : Continuous Q := by dsimp [Q]; fun_prop
  have hmono : ∫ x in (0 : ℝ)..b, (1 + x ^ p) ^ (-(3 / 4 : ℝ)) ≤ ∫ x in (0 : ℝ)..b, Q x :=
    intervalIntegral.integral_mono_on hb hf (hQ_cont.intervalIntegrable 0 b) fun x hx ↦
      one_add_rpow_neg_three_fourths_le_deg6 (pow_nonneg hx.1 p)
  have hd_term : ∀ (k : ℕ) (x : ℝ),
      HasDerivAt (fun z : ℝ ↦ z ^ (k * p + 1) / (k * p + 1 : ℝ)) ((x ^ p) ^ k) x := by
    intro k x
    have hkp : (k * p + 1 : ℝ) ≠ 0 := by positivity
    have h := (hasDerivAt_pow (k * p + 1) x).div_const (k * p + 1 : ℝ)
    convert h using 1
    rw [Nat.add_sub_cancel, ← pow_mul, mul_comm p k]
    push_cast
    rw [mul_div_cancel_left₀ _ hkp]
  have hG_deriv : ∀ x ∈ Set.uIcc 0 b, HasDerivAt G (Q x) x := by
    intro x _
    have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ (p + 1) / (p + 1 : ℝ)) (x ^ p) x := by
      simpa using hd_term 1 x
    have h := ((((((hasDerivAt_id' x).fun_sub (hd1.const_mul (3 / 4 : ℝ))).fun_add
        ((hd_term 2 x).const_mul (21 / 32 : ℝ))).fun_sub
        ((hd_term 3 x).const_mul (77 / 128 : ℝ))).fun_add
        ((hd_term 4 x).const_mul (1155 / 2048 : ℝ))).fun_sub
        ((hd_term 5 x).const_mul (4389 / 8192 : ℝ))).fun_add
        ((hd_term 6 x).const_mul (33649 / 65536 : ℝ))
    convert h using 1
    ext z; dsimp [G]; ring
  have hintG := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
    (hQ_cont.intervalIntegrable 0 b)
  have hG0 : G 0 = 0 := by simp [G]
  rw [hintG, hG0, sub_zero] at hmono
  exact hmono

private lemma intervalIntegral_one_add_pow_rpow_neg_three_fourths_le_shifted_quad
    (p : ℕ) {a b r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hr : 0 ≤ r)
    (hrA : 1 ≤ r ^ 4 * (1 + a ^ p) ^ 3) :
    ∫ x in a..b, (1 + x ^ p) ^ (-(3 / 4 : ℝ)) ≤
      r * ((1 + (3 / 4 : ℝ) * a ^ p / (1 + a ^ p) +
            (21 / 32 : ℝ) * a ^ (2 * p) / (1 + a ^ p) ^ 2) * (b - a) -
          ((3 / 4 : ℝ) / (1 + a ^ p) +
            (21 / 16 : ℝ) * a ^ p / (1 + a ^ p) ^ 2) *
            (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) +
          ((21 / 32 : ℝ) / (1 + a ^ p) ^ 2) *
            (b ^ (2 * p + 1) - a ^ (2 * p + 1)) / (2 * p + 1)) := by
  set A : ℝ := 1 + a ^ p
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hAr_le : A ^ (-(3 / 4 : ℝ)) ≤ r := by
    have hpow4 : (A ^ (-(3 / 4 : ℝ))) ^ 4 ≤ r ^ 4 := by
      have hlhs : (A ^ (-(3 / 4 : ℝ))) ^ 4 = (A ^ 3)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le,
          show -(3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hA_pos.le, Real.rpow_natCast]
      rw [hlhs, inv_le_iff_one_le_mul₀ (by positivity)]
      exact hrA
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hr hpow4
  let c₀ : ℝ := 1 + (3 / 4 : ℝ) * a ^ p / A + (21 / 32 : ℝ) * a ^ (2 * p) / A ^ 2
  let c₁ : ℝ := -((3 / 4 : ℝ) / A + (21 / 16 : ℝ) * a ^ p / A ^ 2)
  let c₂ : ℝ := (21 / 32 : ℝ) / A ^ 2
  let Q : ℝ → ℝ := fun x ↦ r * (c₀ + c₁ * x ^ p + c₂ * x ^ (2 * p))
  let G : ℝ → ℝ := fun x ↦
    r * (c₀ * x + c₁ * (x ^ (p + 1) / (p + 1 : ℝ)) + c₂ * (x ^ (2 * p + 1) / (2 * p + 1 : ℝ)))
  have hInt_f : IntervalIntegrable (fun x : ℝ ↦ (1 + x ^ p) ^ (-(3 / 4 : ℝ))) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact ((continuous_const.add (continuous_pow p)).continuousOn).rpow_const fun x hx ↦
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg (ha.trans hx.1) p)))
  have hQ_cont : Continuous Q := by dsimp [Q]; fun_prop
  have hpt : ∀ x ∈ Set.Icc a b, (1 + x ^ p) ^ (-(3 / 4 : ℝ)) ≤ Q x := by
    intro x hx
    have hap : a ^ p ≤ x ^ p := pow_le_pow_left₀ ha hx.1 p
    set y : ℝ := (x ^ p - a ^ p) / A
    have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr hap) hA_pos.le
    have hsplit : 1 + x ^ p = A * (1 + y) := by
      dsimp [A, y]; have hAne : 1 + a ^ p ≠ 0 := hA_pos.ne'; field_simp; ring
    have hexp : 1 - (3 / 4 : ℝ) * y + (21 / 32 : ℝ) * y ^ 2 =
        c₀ + c₁ * x ^ p + c₂ * x ^ (2 * p) := by
      have ha2 : a ^ (2 * p) = (a ^ p) ^ 2 := by rw [mul_comm 2 p, pow_mul]
      have hx2 : x ^ (2 * p) = (x ^ p) ^ 2 := by rw [mul_comm 2 p, pow_mul]
      dsimp [y, c₀, c₁, c₂]; rw [ha2, hx2]; have hAne : A ≠ 0 := hA_pos.ne'; field_simp; ring
    rw [hsplit, Real.mul_rpow hA_pos.le (by positivity)]
    calc A ^ (-(3 / 4 : ℝ)) * (1 + y) ^ (-(3 / 4 : ℝ))
        ≤ r * (1 - (3 / 4 : ℝ) * y + (21 / 32 : ℝ) * y ^ 2) :=
          mul_le_mul hAr_le (one_add_rpow_neg_three_fourths_le_quad hy0) (by positivity) hr
      _ = Q x := by dsimp [Q]; rw [hexp]
  have hmono := intervalIntegral.integral_mono_on hab hInt_f (hQ_cont.intervalIntegrable a b) hpt
  have hG_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt G (Q x) x := by
    intro x _
    have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ (p + 1) / (p + 1 : ℝ)) (x ^ p) x := by
      have hp1 : (p + 1 : ℝ) ≠ 0 := by positivity
      convert (hasDerivAt_pow (p + 1) x).div_const (p + 1 : ℝ) using 1
      push_cast; field_simp
    have hd2 : HasDerivAt (fun z : ℝ ↦ z ^ (2 * p + 1) / (2 * p + 1 : ℝ)) (x ^ (2 * p)) x := by
      have hp2 : (2 * p + 1 : ℝ) ≠ 0 := by positivity
      convert (hasDerivAt_pow (2 * p + 1) x).div_const (2 * p + 1 : ℝ) using 1
      push_cast; field_simp
    have hd_in := (((hasDerivAt_id' x).const_mul c₀).fun_add
      (hd1.const_mul c₁)).fun_add (hd2.const_mul c₂)
    convert hd_in.const_mul r using 1
    dsimp [Q]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hQ_cont.intervalIntegrable a b)]
    at hmono
  refine hmono.trans_eq ?_
  dsimp [G, c₀, c₁, c₂, A]; ring

private lemma integral_Ioi_one_one_add_sq_rpow_neg_three_fourths_le_17914 :
    ∫ u in Set.Ioi (1 : ℝ), (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) ≤ (17914 : ℝ) / 10000 := by
  rw [integral_Ioi_one_one_add_sq_rpow_neg_three_fourths]
  have hcont : Continuous (fun v : ℝ ↦ (1 + v ^ 4) ^ (-(3 / 4 : ℝ))) :=
    (continuous_const.add (continuous_pow 4)).rpow_const fun v ↦
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg (sq_nonneg v) 2 |>
        fun _ ↦ by positivity)))
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun v : ℝ ↦ (1 + v ^ 4) ^ (-(3 / 4 : ℝ)))
      volume a b := fun a b ↦ hcont.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (4 / 5)) (hint (4 / 5) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (4 / 5) (17 / 20))
      (hint (17 / 20) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (17 / 20) (19 / 20))
      (hint (19 / 20) 1)]
  have h0 := intervalIntegral_one_add_pow_rpow_neg_three_fourths_le_deg6 4
    (b := (4 / 5 : ℝ)) (by norm_num)
  have h1 := intervalIntegral_one_add_pow_rpow_neg_three_fourths_le_shifted_quad 4
    (a := (4 / 5 : ℝ)) (b := (17 / 20 : ℝ)) (r := (773 / 1000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := intervalIntegral_one_add_pow_rpow_neg_three_fourths_le_shifted_quad 4
    (a := (17 / 20 : ℝ)) (b := (19 / 20 : ℝ)) (r := (36489 / 50000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := intervalIntegral_one_add_pow_rpow_neg_three_fourths_le_shifted_quad 4
    (a := (19 / 20 : ℝ)) (b := 1) (r := (15991 / 25000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h0 h1 h2 h3 ⊢
  linarith

/-- Certified rational upper bound `∫_{1}^{∞} (1 + u ^ 2) ^ (-3 / 4) du ≤ 1792 / 1000`. -/
theorem integral_Ioi_one_one_add_sq_rpow_neg_three_fourths_le :
    ∫ u in Set.Ioi (1 : ℝ), (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) ≤ (1792 : ℝ) / 1000 :=
  integral_Ioi_one_one_add_sq_rpow_neg_three_fourths_le_17914.trans (by norm_num)

/-- Certified rational upper bound `∫_{0}^{∞} (1 + u ^ 2) ^ (-3 / 4) du ≤ 26224 / 10000`. -/
theorem integral_Ioi_zero_one_add_sq_rpow_neg_three_fourths_le :
    ∫ u in Set.Ioi (0 : ℝ), (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) ≤ (26224 : ℝ) / 10000 := by
  have hint_all : Integrable (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) volume := by
    have h := integrable_rpow_one_add_mul_sq (m := 3) (by norm_num) (c := 1) zero_lt_one
    simpa [show -((3 : ℕ) : ℝ) / 4 = -(3 / 4 : ℝ) by norm_num] using h
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    hint_all.integrableOn hint_all.integrableOn,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hcont : Continuous (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) :=
    (continuous_const.add (continuous_pow 2)).rpow_const fun u ↦
      Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u)))
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(3 / 4 : ℝ)))
      volume a b := fun a b ↦ hcont.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (5 / 8)) (hint (5 / 8) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (5 / 8) (3 / 4))
      (hint (3 / 4) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (3 / 4) (7 / 8))
      (hint (7 / 8) 1)]
  have h0 := intervalIntegral_one_add_pow_rpow_neg_three_fourths_le_deg6 2
    (b := (5 / 8 : ℝ)) (by norm_num)
  have h1 := intervalIntegral_one_add_pow_rpow_neg_three_fourths_le_shifted_quad 2
    (a := (5 / 8 : ℝ)) (b := (3 / 4 : ℝ)) (r := (7809 / 10000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := intervalIntegral_one_add_pow_rpow_neg_three_fourths_le_shifted_quad 2
    (a := (3 / 4 : ℝ)) (b := (7 / 8 : ℝ)) (r := (14311 / 20000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := intervalIntegral_one_add_pow_rpow_neg_three_fourths_le_shifted_quad 2
    (a := (7 / 8 : ℝ)) (b := 1) (r := (65287 / 100000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have htail := integral_Ioi_one_one_add_sq_rpow_neg_three_fourths_le_17914
  norm_num at h0 h1 h2 h3 ⊢
  linarith

private lemma integral_Ioi_zero_rpow_neg_three_fourths_scaled :
    ∫ t in Set.Ioi (0 : ℝ), (1 + 4 * t ^ 2 / 3) ^ (-(3 / 4 : ℝ)) =
      (Real.sqrt 3 / 2) * ∫ u in Set.Ioi (0 : ℝ), (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) := by
  have hb : 0 < 2 / Real.sqrt 3 := by positivity
  have hcomp : ∀ t : ℝ, (1 + 4 * t ^ 2 / 3) ^ (-(3 / 4 : ℝ)) =
      (1 + (2 / Real.sqrt 3 * t) ^ 2) ^ (-(3 / 4 : ℝ)) := by
    intro t; congr 2; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  simp_rw [hcomp]
  have hsc := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) 0 hb
  rw [mul_zero, smul_eq_mul, inv_div] at hsc
  exact hsc

/-- Centered weighted chi-square Fourier-inversion density bound in the `m = 3` regime
(`∑ k, alpha k ^ 2 = 1` and `∀ k, alpha k ^ 2 ≤ 1 / 3`): the law has finite essential density
supremum, `densityMax (P.map (weightedChiSq Z alpha 0)) < 0.723`, its inversion density
`charFunDensity` is pointwise strictly below `0.723`, and the law equals
`volume.withDensity (ENNReal.ofReal ∘ charFunDensity)`. -/
theorem centralWeightedChiSq_m3_lt {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {alpha : Fin n → ℝ}
    (hsum : ∑ k, alpha k ^ 2 = 1) (hbdd : ∀ k, alpha k ^ 2 ≤ 1 / 3) :
    densityEssSup (P.map (weightedChiSq Z alpha 0)) ≠ ⊤ ∧
      densityMax (P.map (weightedChiSq Z alpha 0)) < 0.723 ∧
      (∀ x, (P.map (weightedChiSq Z alpha 0)).charFunDensity x < 0.723) ∧
      P.map (weightedChiSq Z alpha 0) =
        volume.withDensity fun x ↦
          ENNReal.ofReal ((P.map (weightedChiSq Z alpha 0)).charFunDensity x) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set μ : Measure ℝ := P.map (weightedChiSq Z alpha 0)
  let g : ℝ → ℝ := fun t ↦ (1 + 4 * t ^ 2 / 3) ^ (-(3 / 4 : ℝ))
  have hg_int : Integrable g volume := by
    have h := integrable_rpow_one_add_mul_sq (m := 3) (by norm_num) (c := 4 / 3) (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [g]; ring_nf
  have hcf_le : ∀ t : ℝ, ‖charFun μ t‖ ≤ g t := by
    intro t
    have h := norm_charFun_centralWeightedChiSq_le (m := 3) (by norm_num) hindep hlaw hsum
      (by simpa using hbdd) t
    simpa [g] using h
  have hint : Integrable (charFun μ) volume := integrable_charFun_of_norm_le hg_int hcf_le
  have hpi_le :
      (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ t‖ ≤ Real.pi⁻¹ * ∫ t in Set.Ioi (0 : ℝ), g t := by
    calc (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ t‖
        = Real.pi⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ‖charFun μ t‖ := by
          rw [integral_norm_charFun_eq_two_mul_Ioi μ hint]
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp
      _ ≤ Real.pi⁻¹ * ∫ t in Set.Ioi (0 : ℝ), g t :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint.norm.integrableOn hg_int.integrableOn measurableSet_Ioi
              fun t _ ↦ hcf_le t)
            (by positivity)
  have hsqrt3 : Real.sqrt 3 < 17321 / 10000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hI0 := integral_Ioi_zero_one_add_sq_rpow_neg_three_fourths_le
  have hI0_nn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) :=
    setIntegral_nonneg measurableSet_Ioi fun u _ ↦ by positivity
  have hg_lt : ∫ t in Set.Ioi (0 : ℝ), g t < (17321 / 20000 : ℝ) * (26224 / 10000) := by
    dsimp [g]; rw [integral_Ioi_zero_rpow_neg_three_fourths_scaled]
    calc (Real.sqrt 3 / 2) * ∫ u in Set.Ioi (0 : ℝ), (1 + u ^ 2) ^ (-(3 / 4 : ℝ))
        ≤ (Real.sqrt 3 / 2) * (26224 / 10000) := mul_le_mul_of_nonneg_left hI0 (by positivity)
      _ < (17321 / 20000 : ℝ) * (26224 / 10000) := by linarith
  have hpi_inv : Real.pi⁻¹ < (3.141592 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) Real.pi_gt_d6
  have hg_nn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), g t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ by dsimp [g]; positivity
  have hint_lt : (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ t‖ < 0.723 := by
    calc (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ t‖
        ≤ Real.pi⁻¹ * ∫ t in Set.Ioi (0 : ℝ), g t := hpi_le
      _ < (3.141592 : ℝ)⁻¹ * ((17321 / 20000 : ℝ) * (26224 / 10000)) := by nlinarith [Real.pi_pos]
      _ < 0.723 := by norm_num
  exact ⟨densityEssSup_ne_top_of_integrable_charFun hint,
    (densityMax_le_of_integrable_charFun hint).trans_lt hint_lt,
    fun x ↦ (Measure.charFunDensity_le μ x).trans_lt hint_lt,
    Measure.eq_withDensity_charFunDensity hint⟩

/-! ### Unit-normalized non-centered characteristic-function upper bound -/

private lemma convexOn_Ici_inv_one_add : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ (1 + x)⁻¹) := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_Ici, smul_eq_mul] at hx hy ⊢
  have hx1 : 0 < 1 + x := by linarith
  have hy1 : 0 < 1 + y := by linarith
  have hxy1 : 0 < 1 + (a * x + b * y) := by nlinarith
  rw [← sub_nonneg]
  have hdiff : a * (1 + x)⁻¹ + b * (1 + y)⁻¹ - (1 + (a * x + b * y))⁻¹ =
      (a * (1 + y) * (1 + (a * x + b * y)) + b * (1 + x) * (1 + (a * x + b * y)) -
        (1 + x) * (1 + y)) / ((1 + x) * (1 + y) * (1 + (a * x + b * y))) := by
    field_simp
  rw [hdiff]
  refine div_nonneg ?_ (by positivity)
  have hnum : a * (1 + y) * (1 + (a * x + b * y)) + b * (1 + x) * (1 + (a * x + b * y)) -
      (1 + x) * (1 + y) =
      a * b * (x - y) ^ 2 +
        (a + b - 1) * ((1 + x) * (1 + y) + a * x * (1 + y) + b * y * (1 + x)) +
        a * b * (x * (1 + y) + y * (1 + x) - x * y) -
        a * b * (x * (1 + y) + y * (1 + x) - x * y) := by
    have h1 : (a + b) * (1 + x) * (1 + y) = (1 + x) * (1 + y) := by rw [hab, one_mul]
    have h2 : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
    nlinarith [hab]
  have hnum' : a * (1 + y) * (1 + (a * x + b * y)) + b * (1 + x) * (1 + (a * x + b * y)) -
      (1 + x) * (1 + y) = a * b * (x - y) ^ 2 := by
    have ha_b : a = 1 - b := by linarith
    rw [ha_b]
    ring
  rw [hnum']
  exact mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)

private lemma exp_neg_three_fourths_le_inv_sqrt_one_add {B : ℝ} (hB : 0 ≤ B) :
    Real.exp (-3 * B / 4) ≤ 1 / Real.sqrt (1 + B) := by
  have h1B : 0 < 1 + B := by linarith
  have hsq : Real.sqrt (1 + B) ≤ 1 + 3 * B / 4 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg B]
  have hexp : 1 + 3 * B / 4 ≤ Real.exp (3 * B / 4) := by
    linarith [Real.add_one_le_exp (3 * B / 4)]
  rw [show -3 * B / 4 = -(3 * B / 4) by ring, Real.exp_neg, one_div]
  exact inv_anti₀ (Real.sqrt_pos.mpr h1B) (hsq.trans hexp)

private lemma theorem2_unit_low_freq_integral_le {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    {lam a : Fin n → ℝ} (hmono : Antitone lam) (hpos : ∀ k, 0 < lam k)
    (hint : Integrable (charFun μ) volume)
    (hcf_prod : ∀ t : ℝ, ‖charFun μ t‖ ≤
      (1 + 4 * t ^ 2 / 3) ^ (-(3 / 4 : ℝ)) *
        Real.exp (-2 * ∑ k : Fin n, a k ^ 2 * (lam k * t) ^ 2 / (1 + 4 * (lam k * t) ^ 2))) :
    ∫ t in Set.Ioc (0 : ℝ) (2 * lam ⟨0, hn⟩)⁻¹, ‖charFun μ t‖ ≤
      (322 / 100 : ℝ) / Real.sqrt (1 + weightedChiSqB1 lam a) := by
  have : NeZero n := ⟨by omega⟩
  let g : ℝ → ℝ := fun t ↦ (1 + 4 * t ^ 2 / 3) ^ (-(3 / 4 : ℝ))
  let k₀ : Fin n := ⟨0, hn⟩
  set B1 : ℝ := weightedChiSqB1 lam a
  set T : ℝ := (2 * lam k₀)⁻¹
  have hB1_nn : 0 ≤ B1 := weightedChiSqB1_nonneg lam a
  have h1B1_pos : 0 < 1 + B1 := by linarith
  have hlam_le_k₀ : ∀ k : Fin n, lam k ≤ lam k₀ := fun k ↦ hmono (Fin.zero_le k)
  have hg_int : Integrable g volume := by
    have h := integrable_rpow_one_add_mul_sq (m := 3) (by norm_num) (c := 4 / 3) (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [g]; ring_nf
  have hreg1_pt : ∀ t ∈ Set.Ioc (0 : ℝ) T, ‖charFun μ t‖ ≤ g t * Real.exp (-B1 * t ^ 2) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have hsum_lb : B1 * t ^ 2 ≤
        2 * ∑ k : Fin n, a k ^ 2 * (lam k * t) ^ 2 / (1 + 4 * (lam k * t) ^ 2) := by
      dsimp [B1]
      rw [weightedChiSqB1_def, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hprod_le : lam k * t ≤ 1 / 2 := by
        calc lam k * t ≤ lam k₀ * T := mul_le_mul (hlam_le_k₀ k) ht.2 ht0 (hpos k₀).le
          _ = 1 / 2 := by dsimp [T]; have hne : lam k₀ ≠ 0 := (hpos k₀).ne'; field_simp
      have hprod_nn : 0 ≤ lam k * t := mul_nonneg (hpos k).le ht0
      have hden_le : 1 + 4 * (lam k * t) ^ 2 ≤ 2 := by nlinarith
      have hden_pos : 0 < 1 + 4 * (lam k * t) ^ 2 := by positivity
      calc lam k ^ 2 * a k ^ 2 * t ^ 2 = 2 * (a k ^ 2 * (lam k * t) ^ 2 / 2) := by ring
        _ ≤ 2 * (a k ^ 2 * (lam k * t) ^ 2 / (1 + 4 * (lam k * t) ^ 2)) := by gcongr
    have hexp_le : Real.exp
        (-2 * ∑ k : Fin n, a k ^ 2 * (lam k * t) ^ 2 / (1 + 4 * (lam k * t) ^ 2)) ≤
        Real.exp (-B1 * t ^ 2) := Real.exp_le_exp.mpr (by linarith)
    exact (hcf_prod t).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  have hg_exp_int : Integrable (fun t : ℝ ↦ g t * Real.exp (-B1 * t ^ 2)) volume := by
    refine hg_int.mono' ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
    · exact hg_int.aestronglyMeasurable.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by dsimp [g]; positivity)]
      have hexp1 : Real.exp (-B1 * t ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg t]
      calc g t * Real.exp (-B1 * t ^ 2) ≤ g t * 1 :=
            mul_le_mul_of_nonneg_left hexp1 (by dsimp [g]; positivity)
        _ = g t := mul_one _
  have hstep1 : ∫ t in Set.Ioc (0 : ℝ) T, ‖charFun μ t‖ ≤
      ∫ t in Set.Ioi (0 : ℝ), g t * Real.exp (-B1 * t ^ 2) :=
    (setIntegral_mono_on hint.norm.integrableOn hg_exp_int.integrableOn
      measurableSet_Ioc hreg1_pt).trans
      (setIntegral_mono_set hg_exp_int.integrableOn
        (Filter.Eventually.of_forall fun t ↦ by dsimp [g]; positivity)
        (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr Set.Ioc_subset_Ioi_self, measure_empty])))
  rcases le_or_gt B1 1 with hB1_le | hB1_gt
  · have hle_g : ∫ t in Set.Ioi (0 : ℝ), g t * Real.exp (-B1 * t ^ 2) ≤
        ∫ t in Set.Ioi (0 : ℝ), g t := by
      refine setIntegral_mono_on hg_exp_int.integrableOn hg_int.integrableOn measurableSet_Ioi
        fun t _ ↦ ?_
      have hexp1 : Real.exp (-B1 * t ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg t]
      calc g t * Real.exp (-B1 * t ^ 2) ≤ g t * 1 :=
            mul_le_mul_of_nonneg_left hexp1 (by dsimp [g]; positivity)
        _ = g t := mul_one _
    have hsqrt3 : Real.sqrt 3 ≤ 17321 / 10000 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsqrt1B : Real.sqrt (1 + B1) ≤ 14143 / 10000 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hg_num : ∫ t in Set.Ioi (0 : ℝ), g t ≤ (2272 : ℝ) / 1000 := by
      dsimp [g]; rw [integral_Ioi_zero_rpow_neg_three_fourths_scaled]
      have hI0 := integral_Ioi_zero_one_add_sq_rpow_neg_three_fourths_le
      have hI0_nn : 0 ≤ ∫ u in Set.Ioi (0 : ℝ), (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) :=
        setIntegral_nonneg measurableSet_Ioi fun u _ ↦ by positivity
      nlinarith
    have hdiv : (2272 : ℝ) / 1000 ≤ (322 / 100 : ℝ) / Real.sqrt (1 + B1) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr h1B1_pos)]; nlinarith
    exact hstep1.trans (hle_g.trans (hg_num.trans hdiv))
  · have hgauss_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-B1 * t ^ 2)) (Set.Ioi 0) :=
      (integrable_exp_neg_mul_sq (zero_lt_one.trans hB1_gt)).integrableOn
    have hle_gauss : ∫ t in Set.Ioi (0 : ℝ), g t * Real.exp (-B1 * t ^ 2) ≤
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-B1 * t ^ 2) := by
      refine setIntegral_mono_on hg_exp_int.integrableOn hgauss_int measurableSet_Ioi
        fun t _ ↦ ?_
      have hbase1 : 1 ≤ 1 + 4 * t ^ 2 / 3 := by linarith [sq_nonneg t]
      have hg1 : g t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hbase1 (by norm_num)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hg1 (Real.exp_pos _).le
    rw [integral_gaussian_Ioi B1] at hle_gauss
    have hgauss_le : Real.sqrt (Real.pi / B1) / 2 ≤ (322 / 100 : ℝ) / Real.sqrt (1 + B1) := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr h1B1_pos)]
      have hprod : Real.sqrt (Real.pi / B1) * Real.sqrt (1 + B1) ≤ Real.sqrt 8 := by
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
        have hB1_pos : 0 < B1 := zero_lt_one.trans hB1_gt
        rw [div_mul_eq_mul_div, div_le_iff₀ hB1_pos]
        nlinarith
      have hsqrt8 : Real.sqrt 8 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      linarith
    exact hstep1.trans (hle_gauss.trans hgauss_le)

private lemma theorem2_unit_high_freq_integral_le {n : ℕ} (hn : 1 ≤ n) {μ : Measure ℝ}
    {lam a : Fin n → ℝ} (hpos : ∀ k, 0 < lam k) (hlam_sq_le : ∀ k, lam k ^ 2 ≤ 1 / (3 : ℝ))
    (hint : Integrable (charFun μ) volume)
    (hcf_prod : ∀ t : ℝ, ‖charFun μ t‖ ≤
      (1 + 4 * t ^ 2 / 3) ^ (-(3 / 4 : ℝ)) *
        Real.exp (-2 * ∑ k : Fin n, a k ^ 2 * (lam k * t) ^ 2 / (1 + 4 * (lam k * t) ^ 2))) :
    ∫ t in Set.Ioi (2 * lam ⟨0, hn⟩)⁻¹, ‖charFun μ t‖ ≤
      (1553 / 1000 : ℝ) / Real.sqrt (1 + weightedChiSqB1 lam a) := by
  let g : ℝ → ℝ := fun t ↦ (1 + 4 * t ^ 2 / 3) ^ (-(3 / 4 : ℝ))
  let k₀ : Fin n := ⟨0, hn⟩
  set B1 : ℝ := weightedChiSqB1 lam a
  set T : ℝ := (2 * lam k₀)⁻¹
  have hB1_nn : 0 ≤ B1 := weightedChiSqB1_nonneg lam a
  have hg_int : Integrable g volume := by
    have h := integrable_rpow_one_add_mul_sq (m := 3) (by norm_num) (c := 4 / 3) (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [g]; ring_nf
  have hT_ge : Real.sqrt 3 / 2 ≤ T := by
    have hlam0_pos : 0 < lam k₀ := hpos k₀
    have h2lam : 2 * lam k₀ ≤ 2 / Real.sqrt 3 := by
      have hsq : (2 * lam k₀) ^ 2 ≤ (2 / Real.sqrt 3) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith [hlam_sq_le k₀]
      have hs3 : 0 < Real.sqrt 3 := by positivity
      nlinarith [mul_pos two_pos hlam0_pos, div_pos two_pos hs3]
    dsimp [T]
    have hinv := inv_anti₀ (mul_pos two_pos hlam0_pos) h2lam
    rwa [inv_div] at hinv
  have hreg2_pt : ∀ t ∈ Set.Ioi T, ‖charFun μ t‖ ≤ g t * Real.exp (-3 * B1 / 4) := by
    intro t ht
    have ht_ge : Real.sqrt 3 / 2 ≤ t := hT_ge.trans (Set.mem_Ioi.mp ht).le
    have ht_sq : 3 / 4 ≤ t ^ 2 := by
      have h1 : (Real.sqrt 3 / 2) ^ 2 ≤ t ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
      rw [div_pow, Real.sq_sqrt (by norm_num)] at h1; linarith
    have hexp_le : Real.exp
        (-2 * ∑ k : Fin n, a k ^ 2 * (lam k * t) ^ 2 / (1 + 4 * (lam k * t) ^ 2)) ≤
        Real.exp (-3 * B1 / 4) := by
      rcases eq_or_lt_of_le hB1_nn with hB0 | hB_pos
      · rw [← hB0, mul_zero, zero_div, Real.exp_le_exp]
        have hsum_nn : 0 ≤ ∑ k : Fin n, a k ^ 2 * (lam k * t) ^ 2 / (1 + 4 * (lam k * t) ^ 2) :=
          Finset.sum_nonneg fun k _ ↦ by positivity
        linarith
      · let w : Fin n → ℝ := fun k ↦ lam k ^ 2 * a k ^ 2 / B1
        let p : Fin n → ℝ := fun k ↦ 4 * (lam k * t) ^ 2
        have hw0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w k := fun k _ ↦ by
          dsimp [w]; positivity
        have hw1 : ∑ k ∈ (Finset.univ : Finset (Fin n)), w k = 1 := by
          rw [← Finset.sum_div]; exact div_self hB_pos.ne'
        have hp0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), p k ∈ Set.Ici (0 : ℝ) := fun k _ ↦
          Set.mem_Ici.mpr (show 0 ≤ 4 * (lam k * t) ^ 2 by positivity)
        have hjensen := convexOn_Ici_inv_one_add.map_sum_le hw0 hw1 hp0
        simp only [smul_eq_mul] at hjensen
        have hwp_le : ∑ k : Fin n, w k * p k ≤ 4 * t ^ 2 / 3 := by
          calc ∑ k : Fin n, w k * p k ≤ ∑ k : Fin n, w k * (4 * t ^ 2 / 3) := by
                refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_
                  (hw0 k (Finset.mem_univ k))
                dsimp [p]; have hk := hlam_sq_le k; nlinarith [sq_nonneg t]
            _ = (∑ k : Fin n, w k) * (4 * t ^ 2 / 3) := (Finset.sum_mul _ _ _).symm
            _ = 4 * t ^ 2 / 3 := by rw [hw1, one_mul]
        have hwp_nn : 0 ≤ ∑ k : Fin n, w k * p k :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw0 k (Finset.mem_univ k))
            (by dsimp [p]; positivity)
        have hinv_le : (1 + 4 * t ^ 2 / 3)⁻¹ ≤ (1 + ∑ k : Fin n, w k * p k)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith)
        have hsum_eq : B1 * t ^ 2 * ∑ k : Fin n, w k * (1 + p k)⁻¹ =
            ∑ k : Fin n, a k ^ 2 * (lam k * t) ^ 2 / (1 + 4 * (lam k * t) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [w, p]; have hBne : B1 ≠ 0 := hB_pos.ne'; field_simp
        have hsum_ge : B1 * t ^ 2 / (1 + 4 * t ^ 2 / 3) ≤
            ∑ k : Fin n, a k ^ 2 * (lam k * t) ^ 2 / (1 + 4 * (lam k * t) ^ 2) := by
          rw [div_eq_mul_inv, ← hsum_eq]
          exact mul_le_mul_of_nonneg_left (hinv_le.trans hjensen) (by positivity)
        have hrat : (3 / 8 : ℝ) ≤ t ^ 2 / (1 + 4 * t ^ 2 / 3) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have h38 : 3 * B1 / 4 ≤ 2 * (B1 * t ^ 2 / (1 + 4 * t ^ 2 / 3)) := by
          have := mul_le_mul_of_nonneg_left hrat (by positivity : 0 ≤ 2 * B1)
          linarith [show 2 * B1 * (t ^ 2 / (1 + 4 * t ^ 2 / 3)) =
            2 * (B1 * t ^ 2 / (1 + 4 * t ^ 2 / 3)) by ring]
        exact Real.exp_le_exp.mpr (by linarith)
    exact (hcf_prod t).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
  have hg_const_int : Integrable (fun t : ℝ ↦ g t * Real.exp (-3 * B1 / 4)) volume :=
    hg_int.mul_const _
  have hstep1 : ∫ t in Set.Ioi T, ‖charFun μ t‖ ≤
      (∫ t in Set.Ioi (Real.sqrt 3 / 2), g t) * Real.exp (-3 * B1 / 4) := by
    calc ∫ t in Set.Ioi T, ‖charFun μ t‖
        ≤ ∫ t in Set.Ioi T, g t * Real.exp (-3 * B1 / 4) :=
          setIntegral_mono_on hint.norm.integrableOn hg_const_int.integrableOn
            measurableSet_Ioi hreg2_pt
      _ ≤ ∫ t in Set.Ioi (Real.sqrt 3 / 2), g t * Real.exp (-3 * B1 / 4) :=
          setIntegral_mono_set hg_const_int.integrableOn
            (Filter.Eventually.of_forall fun t ↦ by dsimp [g]; positivity)
            (ae_subset.mpr (by
              rw [Set.sdiff_eq_empty.mpr (Set.Ioi_subset_Ioi hT_ge), measure_empty]))
      _ = (∫ t in Set.Ioi (Real.sqrt 3 / 2), g t) * Real.exp (-3 * B1 / 4) :=
          integral_mul_const _ _
  have hg_tail : ∫ t in Set.Ioi (Real.sqrt 3 / 2), g t =
      (Real.sqrt 3 / 2) * ∫ u in Set.Ioi (1 : ℝ), (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) := by
    have hb : 0 < 2 / Real.sqrt 3 := by positivity
    have hcomp : ∀ t : ℝ, g t = (1 + (2 / Real.sqrt 3 * t) ^ 2) ^ (-(3 / 4 : ℝ)) := by
      intro t; dsimp [g]; congr 2; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
    simp_rw [hcomp]
    have hsc := integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) (Real.sqrt 3 / 2) hb
    have hba : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 := by
      have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'; field_simp
    rw [hba, smul_eq_mul, inv_div] at hsc
    exact hsc
  have hsqrt3 : Real.sqrt 3 ≤ 1733 / 1000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hI1 := integral_Ioi_one_one_add_sq_rpow_neg_three_fourths_le
  have hI1_nn : 0 ≤ ∫ u in Set.Ioi (1 : ℝ), (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) :=
    setIntegral_nonneg measurableSet_Ioi fun u _ ↦ by positivity
  have hg_tail_le : ∫ t in Set.Ioi (Real.sqrt 3 / 2), g t ≤ 1553 / 1000 := by
    rw [hg_tail]; nlinarith
  calc ∫ t in Set.Ioi T, ‖charFun μ t‖
      ≤ (∫ t in Set.Ioi (Real.sqrt 3 / 2), g t) * Real.exp (-3 * B1 / 4) := hstep1
    _ ≤ (1553 / 1000 : ℝ) * (1 / Real.sqrt (1 + B1)) :=
        mul_le_mul hg_tail_le (exp_neg_three_fourths_le_inv_sqrt_one_add hB1_nn)
          (Real.exp_pos _).le (by norm_num)
    _ = (1553 / 1000 : ℝ) / Real.sqrt (1 + B1) := by ring

/-- Unit-normalized non-centered density upper bound: if `Z` is an independent standard Gaussian
tuple, `lam` is antitone and strictly positive with `weightedChiSqA1 lam = 1` and
`lam ⟨0, hn⟩ ^ 2 ≤ 1 / 3`, then for any shift vector `a`,
`densityEssSup (P.map (weightedChiSq Z lam a)) ≠ ⊤` and
`densityMax (P.map (weightedChiSq Z lam a)) ≤ 2 / √(1 + weightedChiSqB1 lam a)`. -/
theorem theorem2_unit_upper {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {lam : Fin n → ℝ}
    (hmono : Antitone lam) (hpos : ∀ k, 0 < lam k) (hA1 : weightedChiSqA1 lam = 1)
    (hdom : lam ⟨0, hn⟩ ^ 2 ≤ 1 / 3) (a : Fin n → ℝ) :
    densityEssSup (P.map (weightedChiSq Z lam a)) ≠ ⊤ ∧
      densityMax (P.map (weightedChiSq Z lam a)) ≤
        2 / Real.sqrt (1 + weightedChiSqB1 lam a) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : NeZero n := ⟨by omega⟩
  set μ : Measure ℝ := P.map (weightedChiSq Z lam a)
  set B1 : ℝ := weightedChiSqB1 lam a
  let k₀ : Fin n := ⟨0, hn⟩
  have hlam_sq_le : ∀ k : Fin n, lam k ^ 2 ≤ 1 / (3 : ℝ) := fun k ↦ by
    have hk_le : lam k ≤ lam k₀ := hmono (Fin.zero_le k)
    exact (by nlinarith [hpos k] : lam k ^ 2 ≤ lam k₀ ^ 2).trans hdom
  have hsum_sq : ∑ k : Fin n, lam k ^ 2 = 1 := by rwa [← weightedChiSqA1_def]
  let g : ℝ → ℝ := fun t ↦ (1 + 4 * t ^ 2 / 3) ^ (-(3 / 4 : ℝ))
  have hg_int : Integrable g volume := by
    have h := integrable_rpow_one_add_mul_sq (m := 3) (by norm_num) (c := 4 / 3) (by norm_num)
    refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [g]; ring_nf
  have hcf_prod : ∀ t : ℝ, ‖charFun μ t‖ ≤
      g t * Real.exp (-2 * ∑ k : Fin n, a k ^ 2 * (lam k * t) ^ 2 / (1 + 4 * (lam k * t) ^ 2)) := by
    intro t
    rw [norm_charFun_weightedChiSq hindep hlaw lam a t]
    have hp := prod_one_add_four_mul_sq_rpow_le (m := 3) (by norm_num) hsum_sq
      (by simpa using hlam_sq_le) t
    exact mul_le_mul_of_nonneg_right (by simpa [g] using hp) (Real.exp_pos _).le
  have hcf_le_g : ∀ t : ℝ, ‖charFun μ t‖ ≤ g t := by
    intro t
    have hexp_le : Real.exp
        (-2 * ∑ k : Fin n, a k ^ 2 * (lam k * t) ^ 2 / (1 + 4 * (lam k * t) ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hsum_nn : 0 ≤ ∑ k : Fin n, a k ^ 2 * (lam k * t) ^ 2 / (1 + 4 * (lam k * t) ^ 2) :=
        Finset.sum_nonneg fun k _ ↦ by positivity
      linarith
    calc ‖charFun μ t‖ ≤ g t *
          Real.exp (-2 * ∑ k : Fin n, a k ^ 2 * (lam k * t) ^ 2 / (1 + 4 * (lam k * t) ^ 2)) :=
            hcf_prod t
      _ ≤ g t * 1 := mul_le_mul_of_nonneg_left hexp_le (by dsimp [g]; positivity)
      _ = g t := mul_one _
  have hint : Integrable (charFun μ) volume := integrable_charFun_of_norm_le hg_int hcf_le_g
  refine ⟨densityEssSup_ne_top_of_integrable_charFun hint, ?_⟩
  set T : ℝ := (2 * lam k₀)⁻¹
  have hT_pos : 0 < T := by
    have hlam0_pos : 0 < lam k₀ := hpos k₀
    dsimp [T]; positivity
  have hreg1_int := theorem2_unit_low_freq_integral_le hn hmono hpos hint hcf_prod
  have hreg2_int := theorem2_unit_high_freq_integral_le hn hpos hlam_sq_le hint hcf_prod
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) T ∪ Set.Ioi T :=
    (Set.Ioc_union_Ioi_eq_Ioi hT_pos.le).symm
  have hIoi_le : ∫ t in Set.Ioi (0 : ℝ), ‖charFun μ t‖ ≤
      (4773 / 1000 : ℝ) / Real.sqrt (1 + B1) := by
    rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.norm.integrableOn hint.norm.integrableOn]
    calc (∫ t in Set.Ioc (0 : ℝ) T, ‖charFun μ t‖) + ∫ t in Set.Ioi T, ‖charFun μ t‖
        ≤ (322 / 100 : ℝ) / Real.sqrt (1 + B1) + (1553 / 1000 : ℝ) / Real.sqrt (1 + B1) :=
          add_le_add hreg1_int hreg2_int
      _ = (4773 / 1000 : ℝ) / Real.sqrt (1 + B1) := by ring
  have hpi_inv : Real.pi⁻¹ ≤ (1 / 3 : ℝ) := by
    rw [one_div]; exact inv_anti₀ (by norm_num) Real.pi_gt_three.le
  calc densityMax μ ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ t‖ :=
        densityMax_le_of_integrable_charFun hint
    _ = Real.pi⁻¹ * ∫ t in Set.Ioi (0 : ℝ), ‖charFun μ t‖ := by
        rw [integral_norm_charFun_eq_two_mul_Ioi μ hint]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp
    _ ≤ (1 / 3 : ℝ) * ((4773 / 1000 : ℝ) / Real.sqrt (1 + B1)) :=
        mul_le_mul hpi_inv hIoi_le
          (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _) (by norm_num)
    _ ≤ 2 / Real.sqrt (1 + B1) := by
        have hconst : (1 / 3 : ℝ) * (4773 / 1000 : ℝ) ≤ 2 := by norm_num
        calc (1 / 3 : ℝ) * ((4773 / 1000 : ℝ) / Real.sqrt (1 + B1))
            = ((1 / 3 : ℝ) * (4773 / 1000 : ℝ)) / Real.sqrt (1 + B1) := by ring
          _ ≤ 2 / Real.sqrt (1 + B1) := div_le_div_of_nonneg_right hconst (Real.sqrt_nonneg _)

end Papers.«arxiv_2012_10747»
