module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Silwal, "A Concentration Inequality
   for the Facility Location Problem", arXiv:2012.04488 (v2), https://arxiv.org/abs/2012.04488.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04488.InsertionAndMartingale

/-!
# Strong Concentration for Uniform Points and Non-Vacuity (`\label{thm:strong}`)

This module specializes the martingale concentration bounds of `InsertionAndMartingale` to i.i.d.
uniform points in $[0, 1]^2$, proving Theorem 3.3 (`\label{thm:strong}`, lines 330–370), the
$n^{1/6}$-scale fluctuation bound from Section 1 (lines 151–153), large-deviation prefactor-1
corollaries, and joint non-vacuity witnesses for both the uniform unit-square setting and the
general-domain / general-distribution setting (lines 263–265, 351–359) of `arXiv:2012.04488v2`
(Sandeep Silwal, *A Concentration Inequality for the Facility Location Problem*):

1. **Uniform Sub-Gaussian MGF Bound**:
   - `integral_exp_mul_facilityLocationCost_sub_expectation_le`.
2. **Theorem 3.3 (`\label{thm:strong}`) and Section 1 Fluctuation Scale**:
   - One-sided tails (`strong_concentration_facilityLocationCost_upper_tail`,
     `strong_concentration_facilityLocationCost_lower_tail`) with prefactor `1` and constant
     `1300142`.
   - Two-sided bounds (`strong_concentration_facilityLocationCost`,
     `strong_concentration_facilityLocationCost_scaled`,
     `exists_const_strong_concentration_facilityLocationCost`) with prefactor `2` for all $t \ge 0$.
   - Large-deviation prefactor-1 corollaries
     (`strong_concentration_facilityLocationCost_large_dev`,
     `strong_concentration_facilityLocationCost_scaled_large_dev`,
     `exists_const_strong_concentration_facilityLocationCost_scaled_large_dev`).
3. **Intended-Domain and General-Domain Non-Vacuity Witnesses**:
   - `benchmarkConfig8`, `benchmarkConfig8_mem_unitSquare`, and
     `intended_domain_joint_nonvacuity_witness` (`[0, 1]^2`, `n = 8`).
   - `unitCube3`, `benchmarkConfig3_4`, `benchmarkConfig3_4_mem_unitCube3`,
     `cube3TwoPointMeasure`, `isProbabilityMeasure_cube3TwoPointMeasure`,
     `ae_mem_unitCube3_cube3TwoPointMeasure`, and `general_domain_joint_nonvacuity_witness`
     (`d = 3`, `D = unitCube3`, `n = 4`).

## Main declarations

* `Papers.«arxiv-2012.04488».integral_exp_mul_facilityLocationCost_sub_expectation_le`
* `Papers.«arxiv-2012.04488».strong_concentration_facilityLocationCost_upper_tail`,
  `Papers.«arxiv-2012.04488».strong_concentration_facilityLocationCost_lower_tail`,
  `Papers.«arxiv-2012.04488».strong_concentration_facilityLocationCost`,
  `Papers.«arxiv-2012.04488».strong_concentration_facilityLocationCost_scaled`,
  `Papers.«arxiv-2012.04488».exists_const_strong_concentration_facilityLocationCost`
* `Papers.«arxiv-2012.04488».strong_concentration_facilityLocationCost_large_dev`,
  `Papers.«arxiv-2012.04488».strong_concentration_facilityLocationCost_scaled_large_dev`
* Large-deviation existential bound:
`Papers.«arxiv-2012.04488».exists_const_strong_concentration_facilityLocationCost_scaled_large_dev`
* `Papers.«arxiv-2012.04488».benchmarkConfig8`,
  `Papers.«arxiv-2012.04488».benchmarkConfig8_mem_unitSquare`,
  `Papers.«arxiv-2012.04488».intended_domain_joint_nonvacuity_witness`
* `Papers.«arxiv-2012.04488».unitCube3`, `Papers.«arxiv-2012.04488».benchmarkConfig3_4`,
  `Papers.«arxiv-2012.04488».benchmarkConfig3_4_mem_unitCube3`,
  `Papers.«arxiv-2012.04488».cube3TwoPointMeasure`,
  `Papers.«arxiv-2012.04488».isProbabilityMeasure_cube3TwoPointMeasure`,
  `Papers.«arxiv-2012.04488».ae_mem_unitCube3_cube3TwoPointMeasure`,
  `Papers.«arxiv-2012.04488».general_domain_joint_nonvacuity_witness`

## Source correspondence

* `main.tex` (`arXiv:2012.04488v2`):
  - Section 1 (lines 151–153): `strong_concentration_facilityLocationCost_scaled`,
    `exists_const_strong_concentration_facilityLocationCost_scaled_large_dev`.
  - `\label{thm:strong}` (Theorem 3.3, lines 330–370):
    `strong_concentration_facilityLocationCost_upper_tail`,
    `strong_concentration_facilityLocationCost_lower_tail`,
    `strong_concentration_facilityLocationCost`,
    `strong_concentration_facilityLocationCost_large_dev`.
  - General-domain and general-distribution remarks (lines 263–265, 351–359):
    `unitCube3`, `benchmarkConfig3_4`, `cube3TwoPointMeasure`,
    `general_domain_joint_nonvacuity_witness`.

## Formalization Notes

See `Papers/arxiv-2012.04488/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2012.04488/PrefactorCounterexamples.lean` for discussion of the omitted prefactor `2`
in Theorem 3.3 and Section 1 (lines 151–153).
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_04488

private noncomputable def uniformRadiusEnvelope (m : ℕ) : ℝ :=
  49 * ((m : ℝ) + 1) ^ (-(1 / 3 : ℝ))

private lemma uniformRadiusEnvelope_bound (m : ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ unitSquare) :
    ∫ W, pointRadius (Fin.cons p W) p ∂Measure.pi (fun _ : Fin m ↦ uniformSquareMeasure) ≤
      uniformRadiusEnvelope m := by
  rw [← uniformSampleMeasure_def]
  exact integral_pointRadius_cons_le m hp

private lemma sum_uniformRadiusEnvelope_sq_le (n : ℕ) :
    ∑ i ∈ Finset.range n, (uniformRadiusEnvelope i) ^ 2 ≤
      49 ^ 2 * (3 * (n : ℝ) ^ (1 / 3 : ℝ)) := by
  have hsum_eq : ∑ i ∈ Finset.range n, (uniformRadiusEnvelope i) ^ 2 =
      49 ^ 2 * ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ (-(2 / 3 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hpow : (((i : ℝ) + 1) ^ (-(1 / 3 : ℝ))) ^ 2 = ((i : ℝ) + 1) ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hi_pos.le]
      norm_num
    dsimp only [uniformRadiusEnvelope]
    rw [mul_pow, hpow]
  rw [hsum_eq]
  exact mul_le_mul_of_nonneg_left (sum_rpow_neg_two_thirds_le n) (by positivity)

/-- Sub-Gaussian exponential-moment bound for `facilityLocationCost` under `uniformSampleMeasure n`:
for every `n : ℕ` and `t : ℝ`,
$\mathbb{E}[\exp(t (C_n - \mathbb{E}[C_n]))] \le
  \exp\left(\frac{3 \cdot 931^2}{8} t^2 n^{1/3}\right)$. -/
theorem integral_exp_mul_facilityLocationCost_sub_expectation_le (n : ℕ) (t : ℝ) :
    ∫ X, Real.exp (t * (facilityLocationCost X -
      ∫ X', facilityLocationCost X' ∂uniformSampleMeasure n)) ∂uniformSampleMeasure n ≤
      Real.exp ((3 * 931 ^ 2 / 8 : ℝ) * t ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ)) := by
  have hmgf := integral_exp_mul_facilityLocationCost_sub_expectation_le_iid
    uniformSquareMeasure ae_mem_unitSquare_uniformSquareMeasure
    uniformRadiusEnvelope uniformRadiusEnvelope_bound n t
  rw [← uniformSampleMeasure_def] at hmgf
  refine hmgf.trans (Real.exp_le_exp.mpr ?_)
  have hcoeff_nn : 0 ≤ (19 ^ 2 / 8 : ℝ) * t ^ 2 := by positivity
  calc (19 ^ 2 / 8 : ℝ) * t ^ 2 * ∑ i ∈ Finset.range n, (uniformRadiusEnvelope i) ^ 2
      ≤ (19 ^ 2 / 8 : ℝ) * t ^ 2 * (49 ^ 2 * (3 * (n : ℝ) ^ (1 / 3 : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_uniformRadiusEnvelope_sq_le n) hcoeff_nn
    _ = (3 * 931 ^ 2 / 8 : ℝ) * t ^ 2 * (n : ℝ) ^ (1 / 3 : ℝ) := by ring

/-- Upper-tail strong concentration bound around the expectation for `n ≥ 1` i.i.d. uniform points
in $[0, 1]^2$: for $t \ge 0$,
$\Pr(C_n - \mathbb{E}[C_n] \ge t) \le \exp(-t^2 / (1300142 n^{1/3}))$. -/
theorem strong_concentration_facilityLocationCost_upper_tail {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 ≤ t) :
    (uniformSampleMeasure n).real
      {X | t ≤ facilityLocationCost X -
        ∫ X', facilityLocationCost X' ∂uniformSampleMeasure n} ≤
      Real.exp (-(t ^ 2) / (1300142 * (n : ℝ) ^ (1 / 3 : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  set V : ℝ := 49 ^ 2 * (3 * (n : ℝ) ^ (1 / 3 : ℝ))
  have hV_pos : 0 < V := by positivity
  have hbase := strong_concentration_general_iid_upper_tail hn uniformSquareMeasure
    ae_mem_unitSquare_uniformSquareMeasure uniformRadiusEnvelope uniformRadiusEnvelope_bound
    hV_pos (sum_uniformRadiusEnvelope_sq_le n) ht
  rw [← uniformSampleMeasure_def] at hbase
  refine hbase.trans (Real.exp_le_exp.mpr ?_)
  have hV_le : (19 ^ 2 / 2 : ℝ) * V ≤ 1300142 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp only [V]
    nlinarith
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hV_le

/-- Lower-tail strong concentration bound around the expectation for `n ≥ 1` i.i.d. uniform points
in $[0, 1]^2$: for $t \ge 0$,
$\Pr(C_n - \mathbb{E}[C_n] \le -t) \le \exp(-t^2 / (1300142 n^{1/3}))$. -/
theorem strong_concentration_facilityLocationCost_lower_tail {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 ≤ t) :
    (uniformSampleMeasure n).real
      {X | t ≤ (∫ X', facilityLocationCost X' ∂uniformSampleMeasure n) -
        facilityLocationCost X} ≤
      Real.exp (-(t ^ 2) / (1300142 * (n : ℝ) ^ (1 / 3 : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  set V : ℝ := 49 ^ 2 * (3 * (n : ℝ) ^ (1 / 3 : ℝ))
  have hV_pos : 0 < V := by positivity
  have hbase := strong_concentration_general_iid_lower_tail hn uniformSquareMeasure
    ae_mem_unitSquare_uniformSquareMeasure uniformRadiusEnvelope uniformRadiusEnvelope_bound
    hV_pos (sum_uniformRadiusEnvelope_sq_le n) ht
  rw [← uniformSampleMeasure_def] at hbase
  refine hbase.trans (Real.exp_le_exp.mpr ?_)
  have hV_le : (19 ^ 2 / 2 : ℝ) * V ≤ 1300142 * (n : ℝ) ^ (1 / 3 : ℝ) := by
    dsimp only [V]
    nlinarith
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hV_le

/-- **Theorem 3.3 (`\label{thm:strong}`, sharp constant `2`)**: two-sided strong concentration of
the facility location cost around its expectation for `n ≥ 1` i.i.d. uniform points in $[0, 1]^2$:
for all $t \ge 0$,
$\Pr(|C_n - \mathbb{E}[C_n]| \ge t) \le 2 \exp(-t^2 / (1300142 n^{1/3}))$. -/
theorem strong_concentration_facilityLocationCost {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 ≤ t) :
    (uniformSampleMeasure n).real
      {X | t ≤ |facilityLocationCost X -
        ∫ X', facilityLocationCost X' ∂uniformSampleMeasure n|} ≤
      2 * Real.exp (-(t ^ 2) / (1300142 * (n : ℝ) ^ (1 / 3 : ℝ))) := by
  set μbar : ℝ := ∫ X', facilityLocationCost X' ∂uniformSampleMeasure n
  have hsub : {X : Fin n → EuclideanSpace ℝ (Fin 2) | t ≤ |facilityLocationCost X - μbar|} ⊆
      {X | t ≤ facilityLocationCost X - μbar} ∪ {X | t ≤ μbar - facilityLocationCost X} := by
    intro X hX
    rcases le_abs.mp (show t ≤ |facilityLocationCost X - μbar| from hX) with h | h
    · exact Or.inl h
    · exact Or.inr (show t ≤ μbar - facilityLocationCost X by linarith)
  have hunion := (measureReal_mono (μ := uniformSampleMeasure n) hsub).trans
    (measureReal_union_le _ _)
  have hup := strong_concentration_facilityLocationCost_upper_tail hn ht
  have hlo := strong_concentration_facilityLocationCost_lower_tail hn ht
  linarith

/-- Strong concentration of the facility location cost in the $n^{1/6}$ fluctuation scale
(Section 1, lines 151–153): for `n ≥ 1` and $t \ge 0$,
$\Pr(|C_n - \mathbb{E}[C_n]| \ge t n^{1/6}) \le 2 \exp(-t^2 / 1300142)$. -/
theorem strong_concentration_facilityLocationCost_scaled {n : ℕ} (hn : 0 < n)
    {t : ℝ} (ht : 0 ≤ t) :
    (uniformSampleMeasure n).real
      {X | t * (n : ℝ) ^ (1 / 6 : ℝ) ≤ |facilityLocationCost X -
        ∫ X', facilityLocationCost X' ∂uniformSampleMeasure n|} ≤
      2 * Real.exp (-(t ^ 2) / 1300142) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpow6_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hrpow3_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have h1 := strong_concentration_facilityLocationCost hn (mul_nonneg ht hrpow6_pos.le)
  refine h1.trans_eq ?_
  congr 2
  have hsq : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
    norm_num
  rw [mul_pow, hsq]
  field_simp [hrpow3_pos.ne']

/-- Existential universal-constant form of Theorem 3.3 (`\label{thm:strong}`): there exists
$C > 0$ such that for every `n ≥ 1` and $t \ge 0$,
$\Pr(|C_n - \mathbb{E}[C_n]| \ge t) \le 2 \exp(-t^2 / (C n^{1/3}))$. -/
theorem exists_const_strong_concentration_facilityLocationCost :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ}, 0 < n → ∀ {t : ℝ}, 0 ≤ t →
        (uniformSampleMeasure n).real
          {X | t ≤ |facilityLocationCost X -
            ∫ X', facilityLocationCost X' ∂uniformSampleMeasure n|} ≤
          2 * Real.exp (-(t ^ 2) / (C * (n : ℝ) ^ (1 / 3 : ℝ))) :=
  ⟨1300142, by norm_num, fun hn _ ht ↦ strong_concentration_facilityLocationCost hn ht⟩

private lemma two_mul_exp_le_exp_of_strong_threshold {N C t : ℝ} (hN : 0 < N) (hC : 0 < C)
    (hsq : 2 * C * Real.log 2 * N ≤ t ^ 2) :
    2 * Real.exp (-(t ^ 2) / (C * N)) ≤ Real.exp (-(t ^ 2) / (2 * C * N)) := by
  have hdiv : Real.log 2 ≤ t ^ 2 / (2 * C * N) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith [hsq])
  have hexp_half : Real.exp (-(t ^ 2) / (2 * C * N)) ≤ 1 / 2 := by
    have h1 : Real.exp (-(t ^ 2) / (2 * C * N)) ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at h1
    exact h1.trans_eq (by norm_num)
  have hsplit : Real.exp (-(t ^ 2) / (C * N)) =
      Real.exp (-(t ^ 2) / (2 * C * N)) * Real.exp (-(t ^ 2) / (2 * C * N)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  nlinarith [Real.exp_pos (-(t ^ 2) / (2 * C * N))]

/-- Large-deviation prefactor-1 form of Theorem 3.3 (`\label{thm:strong}`): when
$\sqrt{2600284 \log 2}\, n^{1/6} \le t$,
$\Pr(|C_n - \mathbb{E}[C_n]| \ge t) \le \exp(-t^2 / (2600284 n^{1/3}))$. -/
theorem strong_concentration_facilityLocationCost_large_dev {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : Real.sqrt (2600284 * Real.log 2) * (n : ℝ) ^ (1 / 6 : ℝ) ≤ t) :
    (uniformSampleMeasure n).real
      {X | t ≤ |facilityLocationCost X -
        ∫ X', facilityLocationCost X' ∂uniformSampleMeasure n|} ≤
      Real.exp (-(t ^ 2) / (2600284 * (n : ℝ) ^ (1 / 3 : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpow6_nn : 0 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg hn_pos.le _
  have ht_nn : 0 ≤ t := (mul_nonneg (Real.sqrt_nonneg _) hrpow6_nn).trans ht
  have hbase := strong_concentration_facilityLocationCost hn ht_nn
  have hrpow3_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hsq : 2 * 1300142 * Real.log 2 * (n : ℝ) ^ (1 / 3 : ℝ) ≤ t ^ 2 := by
    have hpow := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hrpow6_nn) ht 2
    have h13 : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
    rw [mul_pow, Real.sq_sqrt (by positivity), h13] at hpow
    linarith
  have hexp := two_mul_exp_le_exp_of_strong_threshold hrpow3_pos (by norm_num : (0 : ℝ) < 1300142)
    hsq
  refine hbase.trans (hexp.trans_eq ?_)
  congr 2; ring

/-- Large-deviation prefactor-1 form on the $n^{1/6}$ fluctuation scale (Section 1, lines 151–153):
when $\sqrt{2600284 \log 2} \le t$,
$\Pr(|C_n - \mathbb{E}[C_n]| \ge t n^{1/6}) \le \exp(-t^2 / 2600284)$. -/
theorem strong_concentration_facilityLocationCost_scaled_large_dev {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : Real.sqrt (2600284 * Real.log 2) ≤ t) :
    (uniformSampleMeasure n).real
      {X | t * (n : ℝ) ^ (1 / 6 : ℝ) ≤ |facilityLocationCost X -
        ∫ X', facilityLocationCost X' ∂uniformSampleMeasure n|} ≤
      Real.exp (-(t ^ 2) / 2600284) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpow6_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have hrpow3_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
  have h1 := strong_concentration_facilityLocationCost_large_dev hn
    (mul_le_mul_of_nonneg_right ht hrpow6_pos.le)
  refine h1.trans_eq ?_
  congr 1
  have hsq : ((n : ℝ) ^ (1 / 6 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / 6 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
    norm_num
  rw [mul_pow, hsq]
  field_simp [hrpow3_pos.ne']

/-- Existential universal-constant large-deviation prefactor-1 bound on the $n^{1/6}$ scale
(Section 1, lines 151–153): there exist $c, T > 0$ such that for all `n ≥ 1` and $t \ge T$,
$\Pr(|C_n - \mathbb{E}[C_n]| \ge t n^{1/6}) \le \exp(-c t^2)$. -/
theorem exists_const_strong_concentration_facilityLocationCost_scaled_large_dev :
    ∃ c T : ℝ, 0 < c ∧ 0 < T ∧
      ∀ {n : ℕ}, 0 < n → ∀ {t : ℝ}, T ≤ t →
        (uniformSampleMeasure n).real
          {X | t * (n : ℝ) ^ (1 / 6 : ℝ) ≤ |facilityLocationCost X -
            ∫ X', facilityLocationCost X' ∂uniformSampleMeasure n|} ≤
          Real.exp (-c * t ^ 2) := by
  refine ⟨1 / 2600284, Real.sqrt (2600284 * Real.log 2), by norm_num,
    Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num))), fun hn _ ht ↦ ?_⟩
  refine (strong_concentration_facilityLocationCost_scaled_large_dev hn ht).trans_eq ?_
  congr 1; ring

/-! ### 3. Intended-Domain and General-Domain Non-Vacuity Witnesses -/

/-- Concrete $8$-point configuration in $[0, 1]^2$ used to witness joint satisfiability of the
paper's geometric and probabilistic theorems on a genuine non-degenerate sample size (`n = 8`). -/
noncomputable def benchmarkConfig8 : Fin 8 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(i.1 : ℝ) / 8, ((7 - i.1 : ℕ) : ℝ) / 8]

/-- Every point of `benchmarkConfig8` lies in the unit square $[0, 1]^2$. -/
theorem benchmarkConfig8_mem_unitSquare (i : Fin 8) :
    benchmarkConfig8 i ∈ unitSquare := by
  have hi : i.1 < 8 := i.2
  rw [mem_unitSquare_iff]
  intro k
  fin_cases k
  · change (i.1 : ℝ) / 8 ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast hi.le)⟩
  · change ((7 - i.1 : ℕ) : ℝ) / 8 ∈ Set.Icc (0 : ℝ) 1
    have hle : 7 - i.1 ≤ 8 := by omega
    exact ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast hle)⟩

/-- Joint intended-domain non-vacuity witness for `n = 8`: the configuration `benchmarkConfig8` and
the $8$-point uniform sample space `uniformSampleMeasure 8` simultaneously satisfy the deterministic
radius approximation bounds, the $\Theta(n^{2/3})$ expectation bounds, and the weak and strong
Gaussian concentration inequalities. -/
theorem intended_domain_joint_nonvacuity_witness :
    (∀ i : Fin 8, benchmarkConfig8 i ∈ unitSquare) ∧
    0 < facilityLocationCost benchmarkConfig8 ∧
    (1 / 3 : ℝ) * (∑ i : Fin 8, pointRadius benchmarkConfig8 (benchmarkConfig8 i)) ≤
      facilityLocationCost benchmarkConfig8 ∧
    facilityLocationCost benchmarkConfig8 ≤
      3 * (∑ i : Fin 8, pointRadius benchmarkConfig8 (benchmarkConfig8 i)) ∧
    (1 / 24 : ℝ) * (8 : ℝ) ^ (2 / 3 : ℝ) ≤
      ∫ X, facilityLocationCost X ∂uniformSampleMeasure 8 ∧
    ∫ X, facilityLocationCost X ∂uniformSampleMeasure 8 ≤
      5 * (8 : ℝ) ^ (2 / 3 : ℝ) ∧
    (∃ M : ℝ, ((uniformSampleMeasure 8).map facilityLocationCost).IsMedian M ∧
      (uniformSampleMeasure 8).real {X | 1 ≤ |facilityLocationCost X - M|} ≤
        2 * Real.exp (-(1 ^ 2) / (21660 * (8 : ℝ) ^ (2 / 3 : ℝ)))) ∧
    (uniformSampleMeasure 8).real
      {X | 1 ≤ |facilityLocationCost X -
        ∫ X', facilityLocationCost X' ∂uniformSampleMeasure 8|} ≤
      2 * Real.exp (-(1 ^ 2) / (1300142 * (8 : ℝ) ^ (1 / 3 : ℝ))) := by
  have h8 : 0 < (8 : ℕ) := by decide
  have hmem := benchmarkConfig8_mem_unitSquare
  have hbounds := facilityLocationCost_bounds h8 hmem
  have hexp := expectation_facilityLocationCost_bounds h8
  let M : ℝ := ((uniformSampleMeasure 8).map facilityLocationCost).quantile 2⁻¹
  have hM : ((uniformSampleMeasure 8).map facilityLocationCost).IsMedian M :=
    Measure.isMedian_quantile_half _
  have hpos_sum : 0 < ∑ i : Fin 8, pointRadius benchmarkConfig8 (benchmarkConfig8 i) :=
    Finset.sum_pos (fun i _ ↦ pointRadius_pos benchmarkConfig8 i) Finset.univ_nonempty
  refine ⟨hmem, by linarith [hbounds.1], hbounds.1, hbounds.2, hexp.1, hexp.2,
    ⟨M, hM, weak_concentration_facilityLocationCost h8 hM zero_le_one⟩,
    strong_concentration_facilityLocationCost h8 zero_le_one⟩

/-- The three-dimensional unit cube $[0, 1]^3$ in `EuclideanSpace ℝ (Fin 3)`. -/
def unitCube3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ i : Fin 3, p i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitCube3`. -/
theorem unitCube3_def :
    unitCube3 = {p : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, p i ∈ Set.Icc (0 : ℝ) 1} := by
  rfl

/-- Membership characterization for `unitCube3`. -/
@[simp, grind =]
theorem mem_unitCube3_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ unitCube3 ↔ ∀ i : Fin 3, 0 ≤ p i ∧ p i ≤ 1 := by
  rfl

private lemma zero_mem_unitCube3 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ unitCube3 :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

private lemma isClosed_unitCube3 : IsClosed unitCube3 := by
  have hEq : unitCube3 =
      (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹'
        (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1) := by
    ext p
    simp only [unitCube3_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi,
      Set.mem_univ, forall_true_left]
    rfl
  rw [hEq]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage
    (EuclideanSpace.equiv (Fin 3) ℝ).continuous

private lemma measurableSet_unitCube3 : MeasurableSet unitCube3 :=
  isClosed_unitCube3.measurableSet

/-- Concrete non-degenerate $4$-point configuration in `unitCube3`:
$(0, 0, 0)$, $(1/2, 0, 0)$, $(0, 1/2, 0)$, $(0, 0, 1/2)$. -/
noncomputable def benchmarkConfig3_4 : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![0,
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1 / 2, 0, 0],
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1 / 2, 0],
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 0, 1 / 2]]

/-- Every point of `benchmarkConfig3_4` lies in the three-dimensional unit cube
`unitCube3`. -/
theorem benchmarkConfig3_4_mem_unitCube3 (i : Fin 4) :
    benchmarkConfig3_4 i ∈ unitCube3 := by
  rw [mem_unitCube3_iff]
  intro k
  fin_cases i
  · change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1; norm_num
  · fin_cases k
    · change 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1; norm_num
    · change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1; norm_num
    · change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1; norm_num
  · fin_cases k
    · change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1; norm_num
    · change 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1; norm_num
    · change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1; norm_num
  · fin_cases k
    · change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1; norm_num
    · change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1; norm_num
    · change 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 1; norm_num

/-- Symmetric two-point probability measure on `unitCube3` supported on
`{0, (1/2, 0, 0)}`. -/
noncomputable def cube3TwoPointMeasure : Measure (EuclideanSpace ℝ (Fin 3)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (benchmarkConfig3_4 1)

/-- Definitional unfolding of `cube3TwoPointMeasure`. -/
theorem cube3TwoPointMeasure_def :
    cube3TwoPointMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (benchmarkConfig3_4 1) := by
  rfl

/-- `cube3TwoPointMeasure` is a probability measure on `EuclideanSpace ℝ (Fin 3)`. -/
instance isProbabilityMeasure_cube3TwoPointMeasure :
    IsProbabilityMeasure cube3TwoPointMeasure :=
  ⟨by
    rw [cube3TwoPointMeasure_def, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      measure_univ, measure_univ, mul_one, one_div, ENNReal.inv_two_add_inv_two]⟩

/-- Almost every point under `cube3TwoPointMeasure` belongs to `unitCube3`. -/
theorem ae_mem_unitCube3_cube3TwoPointMeasure :
    ∀ᵐ x ∂cube3TwoPointMeasure, x ∈ unitCube3 := by
  rw [ae_iff]
  change cube3TwoPointMeasure unitCube3ᶜ = 0
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ unitCube3ᶜ := fun h ↦ h zero_mem_unitCube3
  have h1 : benchmarkConfig3_4 1 ∉ unitCube3ᶜ :=
    fun h ↦ h (benchmarkConfig3_4_mem_unitCube3 1)
  rw [cube3TwoPointMeasure_def, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ measurableSet_unitCube3.compl,
    Measure.dirac_apply' _ measurableSet_unitCube3.compl,
    Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, mul_zero, add_zero]

/-- Joint general-domain (`d = 3`, `D = unitCube3`, `n = 4`) non-vacuity witness: the
configuration `benchmarkConfig3_4` and i.i.d. product measure over `cube3TwoPointMeasure`
simultaneously satisfy the deterministic radius approximation bounds
(`facilityLocationCostIn_bounds`), general-domain weak concentration
(`weak_concentration_general_domain`), and general-domain i.i.d. strong concentration
(`strong_concentration_general_domain_iid`). -/
theorem general_domain_joint_nonvacuity_witness :
    (∀ i : Fin 4, benchmarkConfig3_4 i ∈ unitCube3) ∧
    0 < facilityLocationCostIn unitCube3 benchmarkConfig3_4 ∧
    (1 / 3 : ℝ) * ∑ i : Fin 4, pointRadius benchmarkConfig3_4 (benchmarkConfig3_4 i) ≤
      facilityLocationCostIn unitCube3 benchmarkConfig3_4 ∧
    facilityLocationCostIn unitCube3 benchmarkConfig3_4 ≤
      3 * ∑ i : Fin 4, pointRadius benchmarkConfig3_4 (benchmarkConfig3_4 i) ∧
    (∃ M : ℝ,
      ((Measure.pi (fun _ : Fin 4 ↦ cube3TwoPointMeasure)).map
        (facilityLocationCostIn unitCube3)).IsMedian M ∧
      (Measure.pi (fun _ : Fin 4 ↦ cube3TwoPointMeasure)).real
        {X | 1 ≤ |facilityLocationCostIn unitCube3 X - M|} ≤
        2 * Real.exp (-(1 ^ 2) / (1444 * 4))) ∧
    (Measure.pi (fun _ : Fin 4 ↦ cube3TwoPointMeasure)).real
      {X | 1 ≤ |facilityLocationCostIn unitCube3 X -
        ∫ X', facilityLocationCostIn unitCube3 X'
          ∂Measure.pi (fun _ : Fin 4 ↦ cube3TwoPointMeasure)|} ≤
      2 * Real.exp (-(1 ^ 2) / ((19 ^ 2 / 2 : ℝ) * 4)) := by
  have h4 : 0 < (4 : ℕ) := by decide
  have hmem := benchmarkConfig3_4_mem_unitCube3
  have hbounds := facilityLocationCostIn_bounds (D := unitCube3) h4 hmem
  have hpos_sum : 0 < ∑ i : Fin 4, pointRadius benchmarkConfig3_4 (benchmarkConfig3_4 i) :=
    Finset.sum_pos (fun i _ ↦ pointRadius_pos benchmarkConfig3_4 i) Finset.univ_nonempty
  let P3 : Measure (Fin 4 → EuclideanSpace ℝ (Fin 3)) :=
    Measure.pi (fun _ : Fin 4 ↦ cube3TwoPointMeasure)
  let M3 : ℝ := (P3.map (facilityLocationCostIn unitCube3)).quantile 2⁻¹
  have hM3 : (P3.map (facilityLocationCostIn unitCube3)).IsMedian M3 :=
    Measure.isMedian_quantile_half _
  have hs_rad : ∀ X : Fin 4 → EuclideanSpace ℝ (Fin 3), (∀ i, X i ∈ unitCube3) →
      ∑ i : Fin 4, (pointRadius X (X i)) ^ 2 ≤ (4 : ℝ) := fun X _ ↦ by
    calc ∑ i : Fin 4, (pointRadius X (X i)) ^ 2
        ≤ ∑ _ : Fin 4, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦
            by nlinarith [pointRadius_nonneg X (X i), pointRadius_le_one X i]
      _ = 4 := by norm_num
  have hweak := weak_concentration_general_domain h4 (fun _ : Fin 4 ↦ cube3TwoPointMeasure)
    (fun _ ↦ ae_mem_unitCube3_cube3TwoPointMeasure) hs_rad hM3 zero_le_one
  have hφ : ∀ (m : ℕ) {p : EuclideanSpace ℝ (Fin 3)}, p ∈ unitCube3 →
      ∫ W, pointRadius (Fin.cons p W) p
        ∂Measure.pi (fun _ : Fin m ↦ cube3TwoPointMeasure) ≤ (1 : ℝ) := by
    intro m p _
    have hle : ∀ W : Fin m → EuclideanSpace ℝ (Fin 3),
        pointRadius (Fin.cons p W) p ≤ 1 := fun W ↦ by
      simpa using pointRadius_le_one (Fin.cons p W) (0 : Fin (m + 1))
    have hint : Integrable
        (fun W : Fin m → EuclideanSpace ℝ (Fin 3) ↦ pointRadius (Fin.cons p W) p)
        (Measure.pi (fun _ : Fin m ↦ cube3TwoPointMeasure)) :=
      Integrable.of_bound (measurable_pointRadius_cons m p).aestronglyMeasurable 1
        (ae_of_all _ fun W ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pointRadius_nonneg _ _)]
          exact hle W)
    calc ∫ W, pointRadius (Fin.cons p W) p
          ∂Measure.pi (fun _ : Fin m ↦ cube3TwoPointMeasure)
        ≤ ∫ _W, (1 : ℝ) ∂Measure.pi (fun _ : Fin m ↦ cube3TwoPointMeasure) :=
          integral_mono hint (integrable_const 1) hle
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hstrong := strong_concentration_general_domain_iid h4 cube3TwoPointMeasure
    ae_mem_unitCube3_cube3TwoPointMeasure (fun _ ↦ (1 : ℝ)) hφ
    (by norm_num : (0 : ℝ) < 4) (by norm_num : ∑ i ∈ Finset.range 4, ((1 : ℝ)) ^ 2 ≤ 4)
    zero_le_one
  refine ⟨hmem, by linarith [hbounds.1], hbounds.1, hbounds.2, ⟨M3, hM3, hweak⟩, hstrong⟩

end Papers.arxiv_2012_04488
