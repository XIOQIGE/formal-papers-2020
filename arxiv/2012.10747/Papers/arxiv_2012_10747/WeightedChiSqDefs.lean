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

public import PaperLib.Probability.Density.Basic
public import PaperLib.Probability.Density.Convolution
public import PaperLib.Probability.Density.Statulyavichus
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Weighted Chi-Squared Sums: Definitions, Moments, and Constants

Definitions, basic algebraic scaling laws, numerical constants, laws, moments, variance formulas,
and Lebesgue density existence for finite weighted sums of shifted squared standard normal random
variables

$$W_a = \sum_{k=1}^{n} \lambda_k (Z_k - a_k)^2$$

from Sergey G. Bobkov, Alexey A. Naumov, and Vladimir V. Ulyanov, *Two-sided inequalities for the
density function's maximum of weighted sum of chi-square variables*
(`BNU_Arxiv_2020.tex`, `arXiv:2012.10747v1`).

## Main declarations

* `ProbabilityTheory.weightedChiSq`, `ProbabilityTheory.weightedChiSq_def`,
  `ProbabilityTheory.weightedChiSq_apply`, `ProbabilityTheory.weightedChiSq_zero_shift`,
  `ProbabilityTheory.weightedChiSq_scale`, `ProbabilityTheory.weightedChiSq_nonneg`:
  the weighted sum of shifted squared random variables and its algebraic properties.
* `ProbabilityTheory.weightedChiSqA1`, `ProbabilityTheory.weightedChiSqA1_def`,
  `ProbabilityTheory.weightedChiSqA1_nonneg`, `ProbabilityTheory.weightedChiSqA1_pos`,
  `ProbabilityTheory.weightedChiSqA1_scale`: sum of squared weights $A_1 = \sum_k \lambda_k^2$.
* `ProbabilityTheory.weightedChiSqA2`, `ProbabilityTheory.weightedChiSqA2_def`,
  `ProbabilityTheory.weightedChiSqA2_one`, `ProbabilityTheory.weightedChiSqA2_nonneg`,
  `ProbabilityTheory.weightedChiSqA2_pos`, `ProbabilityTheory.weightedChiSqA1_eq_sq_add_A2`,
  `ProbabilityTheory.weightedChiSqA2_succ`, `ProbabilityTheory.weightedChiSqA2_scale`:
  tail sum of squared weights $A_2 = \sum_{k \ge 2} \lambda_k^2$.
* `ProbabilityTheory.weightedChiSqB1`, `ProbabilityTheory.weightedChiSqB1_def`,
  `ProbabilityTheory.weightedChiSqB1_nonneg`, `ProbabilityTheory.weightedChiSqB1_zero_shift`,
  `ProbabilityTheory.weightedChiSqB1_scale`: shift-weighted sum $B_1 = \sum_k \lambda_k^2 a_k^2$.
* `ProbabilityTheory.theorem1LowerConst`, `ProbabilityTheory.theorem1LowerConst_def`,
  `ProbabilityTheory.theorem1LowerConst_pos`, `ProbabilityTheory.theorem1LowerConst_gt`,
  `ProbabilityTheory.theorem1UpperConst`, `ProbabilityTheory.theorem1UpperConst_def`,
  `ProbabilityTheory.theorem1UpperConst_pos`, `ProbabilityTheory.theorem1UpperConst_lt`:
  the absolute constants $c_0 = (4 e^2 \sqrt{2\pi})^{-1} > 0.013$ and
  $c_1 = 2 / \sqrt{\pi} < 1.129$.
* `ProbabilityTheory.aemeasurable_weightedChiSq`,
  `ProbabilityTheory.hasLaw_sub_sq_noncentralChiSquared`,
  `ProbabilityTheory.memLp_two_sub_sq_of_hasLaw_gaussianReal`,
  `ProbabilityTheory.memLp_two_weightedChiSq`, `ProbabilityTheory.integral_weightedChiSq`,
  `ProbabilityTheory.variance_weightedChiSq`, `ProbabilityTheory.hasPDF_const_mul_sub_sq`,
  `ProbabilityTheory.hasPDF_weightedChiSq`,
  `ProbabilityTheory.three_le_of_antitone_sq_le_sumSq_div_three`:
  distributional laws, $L^2$-integrability, expectation, variance, Lebesgue density existence, and
  the dimension lower bound under non-dominating leading weight.

## Source correspondence

* `BNU_Arxiv_2020.tex` (`arXiv:2012.10747v1`):
  - Section 2 (`\label{1}`, lines 165–194): `W_0` (`ProbabilityTheory.weightedChiSq` at `a = 0`),
    `A_1` (`ProbabilityTheory.weightedChiSqA1`), `A_2` (`ProbabilityTheory.weightedChiSqA2`),
    `c_0` (`ProbabilityTheory.theorem1LowerConst`), and `c_1`
    (`ProbabilityTheory.theorem1UpperConst`).
  - Section 2 (`\label{2}`, lines 196–243): `W_a` (`ProbabilityTheory.weightedChiSq`),
    `B_1` (`ProbabilityTheory.weightedChiSqB1`), and the dimension consequence
    `λ_1^2 ≤ A_1 / 3 → 3 ≤ n` (`ProbabilityTheory.three_le_of_antitone_sq_le_sumSq_div_three`).
  - Section 3 (`\label{lowg}`, lines 280–309): moments and variance of `(Z - b) ^ 2` and `W_a`
    (`ProbabilityTheory.hasLaw_sub_sq_noncentralChiSquared`,
    `ProbabilityTheory.integral_weightedChiSq`, `ProbabilityTheory.variance_weightedChiSq`), plus
    Lebesgue density existence (`ProbabilityTheory.hasPDF_weightedChiSq`).

-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.«arxiv_2012_10747»

/-! ### Weighted chi-square sums and parameter functionals -/

/-- Weighted sum of shifted squared random variables `∑ k : Fin n, lam k * (Z k ω - a k) ^ 2`. -/
noncomputable def weightedChiSq {n : ℕ} {Ω : Type*} (Z : Fin n → Ω → ℝ) (lam a : Fin n → ℝ)
    (ω : Ω) : ℝ :=
  ∑ k : Fin n, lam k * (Z k ω - a k) ^ 2

/-- Unfolding formula for `ProbabilityTheory.weightedChiSq`. -/
theorem weightedChiSq_def {n : ℕ} {Ω : Type*} (Z : Fin n → Ω → ℝ) (lam a : Fin n → ℝ) :
    weightedChiSq Z lam a = fun ω ↦ ∑ k : Fin n, lam k * (Z k ω - a k) ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.weightedChiSq`. -/
@[simp]
theorem weightedChiSq_apply {n : ℕ} {Ω : Type*} (Z : Fin n → Ω → ℝ) (lam a : Fin n → ℝ)
    (ω : Ω) :
    weightedChiSq Z lam a ω = ∑ k : Fin n, lam k * (Z k ω - a k) ^ 2 :=
  rfl

/-- Specialization of `ProbabilityTheory.weightedChiSq` to zero shift `a = 0`. -/
theorem weightedChiSq_zero_shift {n : ℕ} {Ω : Type*} (Z : Fin n → Ω → ℝ) (lam : Fin n → ℝ) :
    weightedChiSq Z lam 0 = fun ω ↦ ∑ k : Fin n, lam k * Z k ω ^ 2 := by
  ext ω
  simp

/-- Scaling all weights of `ProbabilityTheory.weightedChiSq` by `c` scales the sum by `c`. -/
theorem weightedChiSq_scale {n : ℕ} {Ω : Type*} (Z : Fin n → Ω → ℝ)
    (lam a : Fin n → ℝ) (c : ℝ) :
    weightedChiSq Z (fun k ↦ c * lam k) a = fun ω ↦ c * weightedChiSq Z lam a ω := by
  ext ω
  simp [mul_assoc, Finset.mul_sum]

/-- When all weights `lam k` are nonnegative, `ProbabilityTheory.weightedChiSq` is pointwise
nonnegative. -/
theorem weightedChiSq_nonneg {n : ℕ} {Ω : Type*} {Z : Fin n → Ω → ℝ} {lam a : Fin n → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) (ω : Ω) :
    0 ≤ weightedChiSq Z lam a ω := by
  rw [weightedChiSq_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam k) (sq_nonneg _)

/-- Sum of squared weights `∑ k : Fin n, lam k ^ 2`. -/
noncomputable def weightedChiSqA1 {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, lam k ^ 2

/-- Unfolding formula for `ProbabilityTheory.weightedChiSqA1`. -/
theorem weightedChiSqA1_def {n : ℕ} (lam : Fin n → ℝ) :
    weightedChiSqA1 lam = ∑ k : Fin n, lam k ^ 2 :=
  rfl

/-- `ProbabilityTheory.weightedChiSqA1` is always nonnegative. -/
theorem weightedChiSqA1_nonneg {n : ℕ} (lam : Fin n → ℝ) : 0 ≤ weightedChiSqA1 lam :=
  Finset.sum_nonneg fun k _ ↦ sq_nonneg (lam k)

/-- `ProbabilityTheory.weightedChiSqA1` is strictly positive when `1 ≤ n` and every weight is
nonzero. -/
theorem weightedChiSqA1_pos {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ} (hlam : ∀ k, lam k ≠ 0) :
    0 < weightedChiSqA1 lam := by
  rw [weightedChiSqA1_def]
  have hterm : 0 < lam ⟨0, hn⟩ ^ 2 := sq_pos_of_ne_zero (hlam ⟨0, hn⟩)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg (lam k)) (Finset.mem_univ (⟨0, hn⟩ : Fin n)))

/-- Scaling all weights by `c` scales `ProbabilityTheory.weightedChiSqA1` by `c ^ 2`. -/
theorem weightedChiSqA1_scale {n : ℕ} (lam : Fin n → ℝ) (c : ℝ) :
    weightedChiSqA1 (fun k ↦ c * lam k) = c ^ 2 * weightedChiSqA1 lam := by
  simp [weightedChiSqA1_def, mul_pow, Finset.mul_sum]

/-- Tail sum of squared weights `∑ k : Fin n, if (k : ℕ) = 0 then 0 else lam k ^ 2`. -/
noncomputable def weightedChiSqA2 {n : ℕ} (lam : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, if (k : ℕ) = 0 then 0 else lam k ^ 2

/-- Unfolding formula for `ProbabilityTheory.weightedChiSqA2`. -/
theorem weightedChiSqA2_def {n : ℕ} (lam : Fin n → ℝ) :
    weightedChiSqA2 lam = ∑ k : Fin n, if (k : ℕ) = 0 then 0 else lam k ^ 2 :=
  rfl

/-- For a single weight (`n = 1`), `ProbabilityTheory.weightedChiSqA2` vanishes. -/
@[simp]
theorem weightedChiSqA2_one (lam : Fin 1 → ℝ) : weightedChiSqA2 lam = 0 := by
  simp [weightedChiSqA2_def]

/-- `ProbabilityTheory.weightedChiSqA2` is always nonnegative. -/
theorem weightedChiSqA2_nonneg {n : ℕ} (lam : Fin n → ℝ) : 0 ≤ weightedChiSqA2 lam := by
  rw [weightedChiSqA2_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact sq_nonneg (lam k)

/-- `ProbabilityTheory.weightedChiSqA2` is strictly positive when `2 ≤ n` and every weight is
strictly positive. -/
theorem weightedChiSqA2_pos {n : ℕ} (hn : 2 ≤ n) {lam : Fin n → ℝ} (hpos : ∀ k, 0 < lam k) :
    0 < weightedChiSqA2 lam := by
  rw [weightedChiSqA2_def]
  let k₁ : Fin n := ⟨1, by omega⟩
  have hk₁ : (k₁ : ℕ) ≠ 0 := by simp [k₁]
  have hterm : 0 < if (k₁ : ℕ) = 0 then 0 else lam k₁ ^ 2 := by
    rw [ite_eq_right hk₁]
    exact sq_pos_of_pos (hpos k₁)
  refine lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun k : Fin n ↦
    if (k : ℕ) = 0 then 0 else lam k ^ 2) (fun k _ ↦ ?_) (Finset.mem_univ k₁))
  split_ifs
  · exact le_rfl
  · exact sq_nonneg (lam k)

/-- Splitting `ProbabilityTheory.weightedChiSqA1` into the leading square `lam ⟨0, hn⟩ ^ 2` plus
`ProbabilityTheory.weightedChiSqA2`. -/
theorem weightedChiSqA1_eq_sq_add_A2 {n : ℕ} (hn : 0 < n) (lam : Fin n → ℝ) :
    weightedChiSqA1 lam = lam ⟨0, hn⟩ ^ 2 + weightedChiSqA2 lam := by
  cases n with
  | zero => omega
  | succ m =>
    rw [weightedChiSqA1_def, weightedChiSqA2_def, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp

/-- For `n + 1` weights, `ProbabilityTheory.weightedChiSqA2` equals
`ProbabilityTheory.weightedChiSqA1` applied to `Fin.tail lam`. -/
theorem weightedChiSqA2_succ {n : ℕ} (lam : Fin (n + 1) → ℝ) :
    weightedChiSqA2 lam = weightedChiSqA1 (Fin.tail lam) := by
  rw [weightedChiSqA2_def, weightedChiSqA1_def, Fin.sum_univ_succ]
  simp [Fin.tail]

/-- Scaling all weights by `c` scales `ProbabilityTheory.weightedChiSqA2` by `c ^ 2`. -/
theorem weightedChiSqA2_scale {n : ℕ} (lam : Fin n → ℝ) (c : ℝ) :
    weightedChiSqA2 (fun k ↦ c * lam k) = c ^ 2 * weightedChiSqA2 lam := by
  rw [weightedChiSqA2_def, weightedChiSqA2_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Shift-weighted sum of squared weights `∑ k : Fin n, lam k ^ 2 * a k ^ 2`. -/
noncomputable def weightedChiSqB1 {n : ℕ} (lam a : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n, lam k ^ 2 * a k ^ 2

/-- Unfolding formula for `ProbabilityTheory.weightedChiSqB1`. -/
theorem weightedChiSqB1_def {n : ℕ} (lam a : Fin n → ℝ) :
    weightedChiSqB1 lam a = ∑ k : Fin n, lam k ^ 2 * a k ^ 2 :=
  rfl

/-- `ProbabilityTheory.weightedChiSqB1` is always nonnegative. -/
theorem weightedChiSqB1_nonneg {n : ℕ} (lam a : Fin n → ℝ) : 0 ≤ weightedChiSqB1 lam a :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- At zero shift `a = 0`, `ProbabilityTheory.weightedChiSqB1` vanishes. -/
@[simp]
theorem weightedChiSqB1_zero_shift {n : ℕ} (lam : Fin n → ℝ) : weightedChiSqB1 lam 0 = 0 := by
  simp [weightedChiSqB1_def]

/-- Scaling all weights by `c` scales `ProbabilityTheory.weightedChiSqB1` by `c ^ 2`. -/
theorem weightedChiSqB1_scale {n : ℕ} (lam a : Fin n → ℝ) (c : ℝ) :
    weightedChiSqB1 (fun k ↦ c * lam k) a = c ^ 2 * weightedChiSqB1 lam a := by
  rw [weightedChiSqB1_def, weightedChiSqB1_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-! ### Absolute constants for centered two-sided bounds -/

/-- Lower-bound absolute constant `(4 * Real.exp 2 * Real.sqrt (2 * Real.pi))⁻¹` in the
centered weighted chi-square density maximum bound. -/
noncomputable def theorem1LowerConst : ℝ :=
  (4 * Real.exp 2 * Real.sqrt (2 * Real.pi))⁻¹

/-- Unfolding formula for `ProbabilityTheory.theorem1LowerConst`. -/
theorem theorem1LowerConst_def :
    theorem1LowerConst = (4 * Real.exp 2 * Real.sqrt (2 * Real.pi))⁻¹ :=
  rfl

/-- `ProbabilityTheory.theorem1LowerConst` is strictly positive. -/
theorem theorem1LowerConst_pos : 0 < theorem1LowerConst := by
  rw [theorem1LowerConst_def]
  positivity

/-- Numerical lower bound `0.013 < ProbabilityTheory.theorem1LowerConst`. -/
theorem theorem1LowerConst_gt : (0.013 : ℝ) < theorem1LowerConst := by
  rw [theorem1LowerConst_def, lt_inv_comm₀ (by norm_num) (by positivity)]
  have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < 2.72 ^ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← sq]
    exact pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le two_ne_zero
  have hsqrt : Real.sqrt (2 * Real.pi) < 2.52 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d2]
  nlinarith [Real.exp_pos 2, Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)]

/-- Upper-bound absolute constant `2 / Real.sqrt Real.pi` in the centered weighted chi-square
density maximum bound. -/
noncomputable def theorem1UpperConst : ℝ :=
  2 / Real.sqrt Real.pi

/-- Unfolding formula for `ProbabilityTheory.theorem1UpperConst`. -/
theorem theorem1UpperConst_def : theorem1UpperConst = 2 / Real.sqrt Real.pi :=
  rfl

/-- `ProbabilityTheory.theorem1UpperConst` is strictly positive. -/
theorem theorem1UpperConst_pos : 0 < theorem1UpperConst := by
  rw [theorem1UpperConst_def]
  positivity

/-- Numerical upper bound `ProbabilityTheory.theorem1UpperConst < 1.129`. -/
theorem theorem1UpperConst_lt : theorem1UpperConst < (1.129 : ℝ) := by
  rw [theorem1UpperConst_def, div_lt_iff₀ (Real.sqrt_pos.mpr Real.pi_pos)]
  have hsqrt : 2 / (1.129 : ℝ) < Real.sqrt Real.pi := by
    apply Real.lt_sqrt_of_sq_lt
    exact lt_trans (by norm_num) Real.pi_gt_d4
  linarith

/-! ### Distributional laws, moments, variance, and densities -/

/-- A weighted chi-square sum of random variables with Gaussian laws is `P`-a.e. measurable. -/
theorem aemeasurable_weightedChiSq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin n → Ω → ℝ} (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) (lam a : Fin n → ℝ) :
    AEMeasurable (weightedChiSq Z lam a) P := by
  rw [weightedChiSq_def]
  refine Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ ?_
  exact (((hlaw k).aemeasurable.sub_const (a k)).pow_const 2).const_mul (lam k)

/-- For a standard Gaussian random variable `Z` and shift `b`, `(Z - b) ^ 2` has the noncentral
chi-squared law of degree `1` and noncentrality `‖b‖₊ ^ 2`. -/
theorem hasLaw_sub_sq_noncentralChiSquared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (b : ℝ) :
    HasLaw (fun ω ↦ (Z ω - b) ^ 2)
      (TauCeti.Probability.noncentralChiSquaredMeasure 1 (‖b‖₊ ^ 2)) P := by
  have hsub : HasLaw (fun ω ↦ Z ω - b) (gaussianReal (-b) 1) P := by
    simpa only [zero_sub] using gaussianReal_sub_const hZ b
  have hsq : HasLaw (fun x : ℝ ↦ x ^ 2)
      (TauCeti.Probability.noncentralChiSquaredMeasure 1 (‖b‖₊ ^ 2)) (gaussianReal (-b) 1) := by
    refine HasLaw.mk (by fun_prop) ?_
    simpa only [nnNorm_neg] using TauCeti.Probability.gaussianReal_map_sq_noncentral (-b)
  exact hsq.fun_comp hsub

/-- For a standard Gaussian random variable `Z` and shift `b`, `(Z - b) ^ 2` belongs to
`L²(P)`. -/
theorem memLp_two_sub_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) (b : ℝ) :
    MemLp (fun ω ↦ (Z ω - b) ^ 2) 2 P := by
  have hmem : MemLp (id : ℝ → ℝ) 2
      (TauCeti.Probability.noncentralChiSquaredMeasure 1 (‖b‖₊ ^ 2)) := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    simpa only [id_eq] using
      TauCeti.Probability.integrable_pow_noncentralChiSquaredMeasure 1 (‖b‖₊ ^ 2) 2
  exact (hasLaw_sub_sq_noncentralChiSquared hZ b).memLp hmem

/-- A weighted chi-square sum of standard Gaussian random variables belongs to `L²(P)`. -/
theorem memLp_two_weightedChiSq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin n → Ω → ℝ} (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) (lam a : Fin n → ℝ) :
    MemLp (weightedChiSq Z lam a) 2 P := by
  rw [weightedChiSq_def]
  exact memLp_finsetSum Finset.univ fun k _ ↦
    (memLp_two_sub_sq_of_hasLaw_gaussianReal (hlaw k) (a k)).const_mul (lam k)

/-- Expectation of a weighted chi-square sum of standard Gaussian random variables. -/
theorem integral_weightedChiSq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin n → Ω → ℝ} (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) (lam a : Fin n → ℝ) :
    P[weightedChiSq Z lam a] = ∑ k : Fin n, lam k * (1 + a k ^ 2) := by
  have hint : ∀ k : Fin n, Integrable (fun ω ↦ lam k * (Z k ω - a k) ^ 2) P := fun k ↦
    ((hasLaw_sub_sq_noncentralChiSquared (hlaw k) (a k)).integrable
      (TauCeti.Probability.integrable_id_noncentralChiSquaredMeasure 1 _)).const_mul (lam k)
  simp_rw [weightedChiSq_apply]
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul,
    TauCeti.Probability.integral_of_hasLaw_noncentralChiSquaredMeasure zero_le_one
      (hasLaw_sub_sq_noncentralChiSquared (hlaw k) (a k))]
  simp

/-- Variance of a weighted chi-square sum of independent standard Gaussian random variables. -/
theorem variance_weightedChiSq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) (lam a : Fin n → ℝ) :
    Var[weightedChiSq Z lam a; P] = 2 * weightedChiSqA1 lam + 4 * weightedChiSqB1 lam a := by
  let T : Fin n → Ω → ℝ := fun k ω ↦ lam k * (Z k ω - a k) ^ 2
  have hsum : weightedChiSq Z lam a = ∑ k : Fin n, T k := by
    ext ω
    simp [T]
  have hT_indep : iIndepFun T P := by
    change iIndepFun (fun k ↦ (fun x : ℝ ↦ lam k * (x - a k) ^ 2) ∘ Z k) P
    exact hindep.comp (fun k x ↦ lam k * (x - a k) ^ 2) (fun _ ↦ by fun_prop)
  have hT_lp : ∀ k ∈ (Finset.univ : Finset (Fin n)), MemLp (T k) 2 P := fun k _ ↦
    (memLp_two_sub_sq_of_hasLaw_gaussianReal (hlaw k) (a k)).const_mul (lam k)
  rw [hsum, IndepFun.variance_sum hT_lp fun i _ j _ hij ↦ hT_indep.indepFun hij]
  have hterm : ∀ k : Fin n, Var[T k; P] = 2 * lam k ^ 2 + 4 * (lam k ^ 2 * a k ^ 2) := by
    intro k
    change Var[fun ω ↦ lam k * (Z k ω - a k) ^ 2; P] = _
    rw [variance_const_mul,
      TauCeti.Probability.variance_of_hasLaw_noncentralChiSquaredMeasure zero_le_one
        (hasLaw_sub_sq_noncentralChiSquared (hlaw k) (a k))]
    simp only [NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, weightedChiSqA1_def,
    weightedChiSqB1_def]

/-- For a standard Gaussian random variable `Z`, nonzero `c : ℝ`, and shift `b : ℝ`,
`c * (Z - b) ^ 2` admits a Lebesgue probability density function. -/
theorem hasPDF_const_mul_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    HasPDF (fun ω ↦ c * (Z ω - b) ^ 2) P := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hW : HasPDF (fun ω ↦ (Z ω - b) ^ 2) P :=
    TauCeti.Probability.hasPDF_of_hasLaw_noncentralChiSquaredMeasure one_pos
      (hasLaw_sub_sq_noncentralChiSquared hZ b)
  exact pdf.quasiMeasurePreserving_hasPDF' (fun ω ↦ (Z ω - b) ^ 2)
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hc)

/-- A weighted chi-square sum of `n ≥ 1` independent standard Gaussian random variables with
strictly positive weights admits a Lebesgue probability density function. -/
theorem hasPDF_weightedChiSq {n : ℕ} (hn : 1 ≤ n) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Fin n → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) {lam : Fin n → ℝ}
    (hpos : ∀ k, 0 < lam k) (a : Fin n → ℝ) :
    HasPDF (weightedChiSq Z lam a) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let T : Fin n → Ω → ℝ := fun k ω ↦ lam k * (Z k ω - a k) ^ 2
  have hT_meas : ∀ k, AEMeasurable (T k) P := fun k ↦
    (((hlaw k).aemeasurable.sub_const (a k)).pow_const 2).const_mul (lam k)
  have hT_indep : iIndepFun T P := by
    change iIndepFun (fun k ↦ (fun x : ℝ ↦ lam k * (x - a k) ^ 2) ∘ Z k) P
    exact hindep.comp (fun k x ↦ lam k * (x - a k) ^ 2) (fun _ ↦ by fun_prop)
  let k₀ : Fin n := ⟨0, hn⟩
  have hpartial : ∀ s : Finset (Fin n), k₀ ∉ s → HasPDF (T k₀ + ∑ i ∈ s, T i) P := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      simpa [T] using hasPDF_const_mul_sub_sq (hlaw k₀) (hpos k₀).ne' (a k₀)
    | @insert j s hj ih =>
      intro hk₀_ins
      have hk₀_s : k₀ ∉ s := fun hk ↦ hk₀_ins (Finset.mem_insert_of_mem hk)
      have hjk₀ : j ≠ k₀ := fun hjk ↦ hk₀_ins (hjk ▸ Finset.mem_insert_self j s)
      have hpdf_U : HasPDF (∑ i ∈ insert k₀ s, T i) P := by
        rw [Finset.sum_insert hk₀_s]
        exact ih hk₀_s
      have hj_U : j ∉ insert k₀ s := by
        simp [hjk₀, hj]
      have hind_Uj : IndepFun (∑ i ∈ insert k₀ s, T i) (T j) P :=
        hT_indep.indepFun_finsetSum_of_notMem₀ hT_meas hj_U
      have hadd : (∑ i ∈ insert k₀ s, T i) + T j = T k₀ + ∑ i ∈ insert j s, T i := by
        rw [Finset.sum_insert hk₀_s, Finset.sum_insert hj]
        ext ω
        simp only [Pi.add_apply, Finset.sum_apply]
        ring
      rw [← hadd]
      exact hind_Uj.hasPDF_add_left (hT_meas j)
  have hfull : T k₀ + ∑ i ∈ Finset.univ.erase k₀, T i = weightedChiSq Z lam a := by
    rw [Finset.add_sum_erase Finset.univ T (Finset.mem_univ k₀)]
    ext ω
    simp [T]
  rw [← hfull]
  exact hpartial (Finset.univ.erase k₀) (Finset.notMem_erase k₀ Finset.univ)

/-- For antitone strictly positive weights `lam : Fin n → ℝ` (`1 ≤ n`), if the largest squared
weight satisfies `lam ⟨0, hn⟩ ^ 2 ≤ weightedChiSqA1 lam / 3`, then necessarily `3 ≤ n`. -/
theorem three_le_of_antitone_sq_le_sumSq_div_three {n : ℕ} (hn : 1 ≤ n) {lam : Fin n → ℝ}
    (hmono : Antitone lam) (hpos : ∀ k, 0 < lam k)
    (hdom : lam ⟨0, hn⟩ ^ 2 ≤ weightedChiSqA1 lam / 3) :
    3 ≤ n := by
  by_contra hlt
  have h12 : n = 1 ∨ n = 2 := by omega
  rcases h12 with rfl | rfl
  · have hA1 : weightedChiSqA1 lam = lam 0 ^ 2 := by
      rw [weightedChiSqA1_def, Fin.sum_univ_one]
    have h0 : 0 < lam 0 ^ 2 := sq_pos_of_pos (hpos 0)
    change lam 0 ^ 2 ≤ weightedChiSqA1 lam / 3 at hdom
    linarith
  · have hA1 : weightedChiSqA1 lam = lam 0 ^ 2 + lam 1 ^ 2 := by
      rw [weightedChiSqA1_def, Fin.sum_univ_two]
    have h10 : lam 1 ≤ lam 0 := hmono (Fin.zero_le 1)
    have hsq : lam 1 ^ 2 ≤ lam 0 ^ 2 := by
      nlinarith [hpos 1]
    have h0 : 0 < lam 0 ^ 2 := sq_pos_of_pos (hpos 0)
    change lam 0 ^ 2 ≤ weightedChiSqA1 lam / 3 at hdom
    linarith

end Papers.«arxiv_2012_10747»
