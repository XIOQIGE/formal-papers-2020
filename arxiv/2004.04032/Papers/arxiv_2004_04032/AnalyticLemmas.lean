module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumaira Hafeez, Rashid Farooq, "On energy
   ordering of vertex-disjoint bicyclic sidigraphs", arXiv:2004.04032 (v1),
   https://arxiv.org/abs/2004.04032. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Calculus.MonotoneRatio.BernoulliSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytic Monotonicity and Trigonometric Bounds for Bicyclic Sidigraph Energies

This module establishes all single-variable monotonicity lemmas, trigonometric Taylor and
cotangent bounds, rational monotonicity estimates, and midpoint comparison inequalities needed
for ordering the energies of vertex-disjoint bicyclic signed digraphs.

## Main declarations

* **Monotonicity of trigonometric cycle-energy combinations**:
  `Papers.arxiv_2004_04032.lem1`, `Papers.arxiv_2004_04032.lem2`,
  `Papers.arxiv_2004_04032.lem3`, `Papers.arxiv_2004_04032.lem3_right`,
  `Papers.arxiv_2004_04032.lem4`, `Papers.arxiv_2004_04032.lem5`,
  `Papers.arxiv_2004_04032.lemn1`, `Papers.arxiv_2004_04032.lem6`,
  `Papers.arxiv_2004_04032.lemn2_part1`, `Papers.arxiv_2004_04032.lemn2_part2`,
  `Papers.arxiv_2004_04032.lemn2_part2_of_six_le`, `Papers.arxiv_2004_04032.lemn2_part3`,
  `Papers.arxiv_2004_04032.lemn2_part3_of_six_le`, `Papers.arxiv_2004_04032.lemn2`,
  `Papers.arxiv_2004_04032.lemn2_of_six_le`, `Papers.arxiv_2004_04032.lemn3`.
* **Trigonometric and rational comparison bounds**:
  `Papers.arxiv_2004_04032.lem7`, `Papers.arxiv_2004_04032.sin_bounds_Ioo`,
  `Papers.arxiv_2004_04032.inequality_repaired`,
  `Papers.arxiv_2004_04032.inequality_counterexample`.
* **Single-variable cycle-energy monotonicity and midpoint comparison helpers**:
  `Papers.arxiv_2004_04032.cot_pi_div_strictMonoOn`,
  `Papers.arxiv_2004_04032.inv_sin_pi_div_strictMonoOn`,
  `Papers.arxiv_2004_04032.inv_sin_pi_div_two_mul_strictMonoOn`,
  `Papers.arxiv_2004_04032.cot_lt_inv_sin_of_ge_two`,
  `Papers.arxiv_2004_04032.cot_lt_inv_sin_of_gt_two`,
  `Papers.arxiv_2004_04032.cot_mid_lt_csc_mid`,
  `Papers.arxiv_2004_04032.cot_mid_lt_csc_mid_two`,
  `Papers.arxiv_2004_04032.csc_four_add_cot_lt_two_add_csc`,
  `Papers.arxiv_2004_04032.csc_four_add_csc_lt_two_add_csc`,
  `Papers.arxiv_2004_04032.csc_four_add_csc_sub5_lt_two_add_csc_sub3`.

## Source correspondence

* `main.tex` (Section 2, `arXiv:2004.04032v1`):
  - Lemma 2.2: `lem1`.
  - Lemma 2.3: `lem2`.
  - Lemma 2.4: `lem3`, `lem3_right`.
  - Lemma 2.5: `lem4`.
  - Lemma 2.6: `lem5`.
  - Lemma 2.7: `lemn1`.
  - Lemma 2.8: `lem6`.
  - Lemma 2.9: `lemn2_part1`, `lemn2_part2`, `lemn2_part2_of_six_le`,
    `lemn2_part3`, `lemn2_part3_of_six_le`, `lemn2`, `lemn2_of_six_le`.
  - Lemma 2.10: `lemn3`.
  - Lemma 2.11: `lem7`.
  - Equation (2.4): `sin_bounds_Ioo`.
  - Lemma 2.12: `inequality_repaired` (with `inequality_counterexample`).

## Formalization notes

* Lemma 2.12 in `arXiv:2004.04032v1` omits the sign condition
  `\pi^2 < e d^2` ensuring positivity of `e d^2 - \pi^2` (for instance `d = 1`, `z = 4`, `e = 1`
  makes the left-hand side positive and the right-hand side negative; see
  `inequality_counterexample`). The repaired version `inequality_repaired` restores
  `\pi^2 < e d^2`.
-/

public section

open scoped Real

namespace Papers.arxiv_2004_04032

/-! ### Auxiliary angle, derivative, and Bernoulli-series lemmas -/

private lemma pi_div_mem_Ioc_of_two_le {z : ℝ} (hz : 2 ≤ z) :
    π / z ∈ Set.Ioc 0 (π / 2) :=
  ⟨div_pos Real.pi_pos (by linarith), div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hz⟩

private lemma pi_div_mem_Ioo_of_one_lt {z : ℝ} (hz : 1 < z) :
    π / z ∈ Set.Ioo 0 π :=
  ⟨div_pos Real.pi_pos (by linarith), div_lt_self Real.pi_pos hz⟩

private lemma sin_pi_div_pos {z : ℝ} (hz : 1 < z) : 0 < Real.sin (π / z) :=
  Real.sin_pos_of_mem_Ioo (pi_div_mem_Ioo_of_one_lt hz)

private lemma strictMonoOn_Icc_of_hasDerivAt_pos {a b : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ z ∈ Set.Icc a b, HasDerivAt f (f' z) z)
    (hpos : ∀ z ∈ Set.Ioo a b, 0 < f' z) :
    StrictMonoOn f (Set.Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt) fun z hz ↦ ?_
  rw [interior_Icc] at hz
  rw [(hd z (Set.Ioo_subset_Icc_self hz)).deriv]
  exact hpos z hz

private lemma strictAntiOn_Icc_of_hasDerivAt_neg {a b : ℝ} {f f' : ℝ → ℝ}
    (hd : ∀ z ∈ Set.Icc a b, HasDerivAt f (f' z) z)
    (hneg : ∀ z ∈ Set.Ioo a b, f' z < 0) :
    StrictAntiOn f (Set.Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b)
    (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt) fun z hz ↦ ?_
  rw [interior_Icc] at hz
  rw [(hd z (Set.Ioo_subset_Icc_self hz)).deriv]
  exact hneg z hz

private noncomputable def cotDerivTerm (z : ℝ) : ℝ :=
  (π / z ^ 2) / Real.sin (π / z) ^ 2

private noncomputable def cscDerivTerm (z : ℝ) : ℝ :=
  (π / z ^ 2) * Real.cos (π / z) / Real.sin (π / z) ^ 2

private lemma hasDerivAt_pi_div {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ π / t) (-π / z ^ 2) z := by
  have heq : (fun t : ℝ ↦ π / t) = fun t : ℝ ↦ π * t⁻¹ := funext fun t ↦ div_eq_mul_inv π t
  rw [heq]
  exact (((hasDerivAt_id' z).inv hz).const_mul π).congr_deriv (by ring)

private lemma hasDerivAt_cot_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    HasDerivAt Real.cot (-1 / Real.sin x ^ 2) x := by
  have hsin : Real.sin x ≠ 0 := (Real.sin_pos_of_mem_Ioo hx).ne'
  have hcot : Real.cot = fun t : ℝ ↦ Real.cos t / Real.sin t := funext Real.cot_eq_cos_div_sin
  rw [hcot]
  refine ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hsin).congr_deriv ?_
  have hcs := Real.sin_sq_add_cos_sq x
  field_simp [hsin]
  linear_combination -hcs

private lemma hasDerivAt_cot_pi_div {z : ℝ} (hz : 1 < z) :
    HasDerivAt (fun t : ℝ ↦ Real.cot (π / t)) (cotDerivTerm z) z := by
  have hz_ne : z ≠ 0 := by linarith
  have hpi : π / z ∈ Set.Ioo 0 π := pi_div_mem_Ioo_of_one_lt hz
  refine ((hasDerivAt_cot_of_mem_Ioo hpi).comp z (hasDerivAt_pi_div hz_ne)).congr_deriv ?_
  simp only [cotDerivTerm]
  ring

private lemma hasDerivAt_inv_sin_pi_div {z : ℝ} (hz : 1 < z) :
    HasDerivAt (fun t : ℝ ↦ 1 / Real.sin (π / t)) (cscDerivTerm z) z := by
  have hz_ne : z ≠ 0 := by linarith
  have hsin : Real.sin (π / z) ≠ 0 := (sin_pi_div_pos hz).ne'
  have hd_sin : HasDerivAt (fun t : ℝ ↦ Real.sin (π / t))
      (Real.cos (π / z) * (-π / z ^ 2)) z :=
    (Real.hasDerivAt_sin (π / z)).comp z (hasDerivAt_pi_div hz_ne)
  refine ((hasDerivAt_const z (1 : ℝ)).div hd_sin hsin).congr_deriv ?_
  simp only [cscDerivTerm]
  ring

private lemma hasDerivAt_cot_pi_div_sub {n z : ℝ} (hz : 1 < n - z) :
    HasDerivAt (fun t : ℝ ↦ Real.cot (π / (n - t))) (-cotDerivTerm (n - z)) z := by
  have hsub : HasDerivAt (fun t : ℝ ↦ n - t) (-1) z := (hasDerivAt_id' z).const_sub n
  refine ((hasDerivAt_cot_pi_div hz).comp z hsub).congr_deriv ?_
  ring

private lemma hasDerivAt_inv_sin_pi_div_sub {n z : ℝ} (hz : 1 < n - z) :
    HasDerivAt (fun t : ℝ ↦ 1 / Real.sin (π / (n - t))) (-cscDerivTerm (n - z)) z := by
  have hsub : HasDerivAt (fun t : ℝ ↦ n - t) (-1) z := (hasDerivAt_id' z).const_sub n
  refine ((hasDerivAt_inv_sin_pi_div hz).comp z hsub).congr_deriv ?_
  ring

private lemma hasDerivAt_inv_sin_pi_div_two_mul {z : ℝ} (hz : 1 / 2 < z) :
    HasDerivAt (fun t : ℝ ↦ 1 / Real.sin (π / (2 * t))) (2 * cscDerivTerm (2 * z)) z := by
  have hmul : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 z := by
    simpa using (hasDerivAt_id' z).const_mul 2
  refine ((hasDerivAt_inv_sin_pi_div (by linarith)).comp z hmul).congr_deriv ?_
  ring

private lemma hasDerivAt_inv_sin_pi_div_two_mul_sub {n z : ℝ} (hz : 1 / 2 < n - z) :
    HasDerivAt (fun t : ℝ ↦ 1 / Real.sin (π / (2 * (n - t))))
      (-2 * cscDerivTerm (2 * (n - z))) z := by
  have hsub : HasDerivAt (fun t : ℝ ↦ n - t) (-1) z := (hasDerivAt_id' z).const_sub n
  refine ((hasDerivAt_inv_sin_pi_div_two_mul hz).comp z hsub).congr_deriv ?_
  ring

private noncomputable def cscSeriesCoeff (k : ℕ) : ℝ :=
  2 * ((2 : ℝ) ^ (2 * k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
    ((2 * (k + 1)).factorial : ℝ)

private lemma cscSeriesCoeff_pos (k : ℕ) : 0 < cscSeriesCoeff k := by
  have hB : 0 < |(bernoulli (2 * (k + 1)) : ℝ)| :=
    PaperLib.Real.abs_bernoulli_two_mul_pos (by omega)
  have h2 : 0 < (2 : ℝ) ^ (2 * k + 1) - 1 := by
    have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 * k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hfac : (0 : ℝ) < ((2 * (k + 1)).factorial : ℝ) := by positivity
  unfold cscSeriesCoeff
  positivity

private noncomputable def cosDivSinSqCoeff (k : ℕ) : ℝ :=
  (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 2) * |(bernoulli (2 * (k + 1)) : ℝ)| /
    ((2 * (k + 1)).factorial : ℝ)

private lemma cosDivSinSqCoeff_pos (k : ℕ) : 0 < cosDivSinSqCoeff k := by
  have hB : 0 < |(bernoulli (2 * (k + 1)) : ℝ)| :=
    PaperLib.Real.abs_bernoulli_two_mul_pos (by omega)
  have h2 : 0 < (2 : ℝ) ^ (2 * (k + 1)) - 2 := by
    have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * (k + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hfac : (0 : ℝ) < ((2 * (k + 1)).factorial : ℝ) := by positivity
  unfold cosDivSinSqCoeff
  positivity

private lemma hasSum_one_sub_sq_mul_cos_div_sin_sq {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    HasSum (fun k : ℕ ↦ cosDivSinSqCoeff k * x ^ (2 * (k + 1)))
      (1 - x ^ 2 * Real.cos x / Real.sin x ^ 2) := by
  have hx_ne : x ≠ 0 := hx.1.ne'
  convert (PaperLib.Real.hasSum_inv_sq_sub_cos_div_sin_sq hx).mul_right (x ^ 2) using 1
  · ext k
    simp only [cosDivSinSqCoeff, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    ring
  · field_simp [hx_ne]

private lemma z_mul_sin_pi_div_strictMonoOn_Ioi_one :
    StrictMonoOn (fun z : ℝ ↦ z * Real.sin (π / z)) (Set.Ioi 1) := by
  intro u (hu : 1 < u) v (hv : 1 < v) huv
  have hx_v : π / v ∈ Set.Ioo 0 π := pi_div_mem_Ioo_of_one_lt hv
  have hx_u : π / u ∈ Set.Ioo 0 π := pi_div_mem_Ioo_of_one_lt hu
  have hlt_x : π / v < π / u := div_lt_div_of_pos_left Real.pi_pos (by linarith) huv
  have hsum_v : HasSum (fun k : ℕ ↦ cscSeriesCoeff k * (π / v) ^ (2 * (k + 1)))
      ((π / v) / Real.sin (π / v) - 1) :=
    PaperLib.Real.hasSum_div_sin_sub_one hx_v
  have hsum_u : HasSum (fun k : ℕ ↦ cscSeriesCoeff k * (π / u) ^ (2 * (k + 1)))
      ((π / u) / Real.sin (π / u) - 1) :=
    PaperLib.Real.hasSum_div_sin_sub_one hx_u
  have hlt_ratio : (π / v) / Real.sin (π / v) < (π / u) / Real.sin (π / u) := by
    have hlt_sum := hasSum_lt
      (fun k ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx_v.1.le hlt_x.le (2 * (k + 1))) (cscSeriesCoeff_pos k).le)
      (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hlt_x hx_v.1.le (by decide)) (cscSeriesCoeff_pos 0))
      hsum_v hsum_u
    linarith
  have hpos_v : 0 < (π / v) / Real.sin (π / v) := div_pos hx_v.1 (sin_pi_div_pos hv)
  have hinv_lt := one_div_lt_one_div_of_lt hpos_v hlt_ratio
  have hmul_lt := mul_lt_mul_of_pos_left hinv_lt Real.pi_pos
  have hu_ne : u ≠ 0 := by linarith
  have hv_ne : v ≠ 0 := by linarith
  have hrew_u : π * (1 / ((π / u) / Real.sin (π / u))) = u * Real.sin (π / u) := by
    field_simp [hu_ne, Real.pi_ne_zero]
  have hrew_v : π * (1 / ((π / v) / Real.sin (π / v))) = v * Real.sin (π / v) := by
    field_simp [hv_ne, Real.pi_ne_zero]
  rwa [hrew_u, hrew_v] at hmul_lt

private lemma cotDerivTerm_strictAntiOn : StrictAntiOn cotDerivTerm (Set.Ioi 1) := by
  intro u (hu : 1 < u) v (hv : 1 < v) huv
  have hmono : u * Real.sin (π / u) < v * Real.sin (π / v) :=
    z_mul_sin_pi_div_strictMonoOn_Ioi_one hu hv huv
  have hpos_u : 0 < u * Real.sin (π / u) := mul_pos (by linarith) (sin_pi_div_pos hu)
  have hsq_lt : (u * Real.sin (π / u)) ^ 2 < (v * Real.sin (π / v)) ^ 2 :=
    pow_lt_pow_left₀ hmono hpos_u.le (by decide)
  have hdiv_lt : π / (v * Real.sin (π / v)) ^ 2 < π / (u * Real.sin (π / u)) ^ 2 :=
    div_lt_div_of_pos_left Real.pi_pos (sq_pos_of_pos hpos_u) hsq_lt
  have hrew : ∀ t : ℝ, cotDerivTerm t = π / (t * Real.sin (π / t)) ^ 2 := fun t ↦ by
    simp only [cotDerivTerm]
    ring
  rwa [← hrew u, ← hrew v] at hdiv_lt

private lemma cscDerivTerm_strictMonoOn : StrictMonoOn cscDerivTerm (Set.Ioi 1) := by
  intro u (hu : 1 < u) v (hv : 1 < v) huv
  have hx_v : π / v ∈ Set.Ioo 0 π := pi_div_mem_Ioo_of_one_lt hv
  have hx_u : π / u ∈ Set.Ioo 0 π := pi_div_mem_Ioo_of_one_lt hu
  have hlt_x : π / v < π / u := div_lt_div_of_pos_left Real.pi_pos (by linarith) huv
  have hlt_sum := hasSum_lt
    (fun k ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx_v.1.le hlt_x.le (2 * (k + 1))) (cosDivSinSqCoeff_pos k).le)
    (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hlt_x hx_v.1.le (by decide)) (cosDivSinSqCoeff_pos 0))
    (hasSum_one_sub_sq_mul_cos_div_sin_sq hx_v)
    (hasSum_one_sub_sq_mul_cos_div_sin_sq hx_u)
  have hlt_prod :
      (π / u) ^ 2 * Real.cos (π / u) / Real.sin (π / u) ^ 2 <
        (π / v) ^ 2 * Real.cos (π / v) / Real.sin (π / v) ^ 2 := by
    linarith
  have hdiv_lt := div_lt_div_of_pos_right hlt_prod Real.pi_pos
  have hrew : ∀ t : ℝ, cscDerivTerm t =
      ((π / t) ^ 2 * Real.cos (π / t) / Real.sin (π / t) ^ 2) / π := fun t ↦ by
    simp only [cscDerivTerm]
    field_simp [Real.pi_ne_zero]
  rwa [← hrew u, ← hrew v] at hdiv_lt

private lemma one_div_pi_lt_cotDerivTerm {z : ℝ} (hz : 1 < z) :
    1 / π < cotDerivTerm z := by
  have hx : π / z ∈ Set.Ioo 0 π := pi_div_mem_Ioo_of_one_lt hz
  have hsin_pos : 0 < Real.sin (π / z) := Real.sin_pos_of_mem_Ioo hx
  have hsin_lt : Real.sin (π / z) < π / z := Real.sin_lt hx.1
  have hsq_lt : Real.sin (π / z) ^ 2 < (π / z) ^ 2 :=
    pow_lt_pow_left₀ hsin_lt hsin_pos.le (by decide)
  have hlt_one : 1 < (π / z) ^ 2 / Real.sin (π / z) ^ 2 :=
    (one_lt_div (sq_pos_of_pos hsin_pos)).mpr hsq_lt
  have hdiv_lt := div_lt_div_of_pos_right hlt_one Real.pi_pos
  have hrew : ((π / z) ^ 2 / Real.sin (π / z) ^ 2) / π = cotDerivTerm z := by
    simp only [cotDerivTerm]
    field_simp [Real.pi_ne_zero]
  rwa [hrew] at hdiv_lt

private lemma cscDerivTerm_lt_one_div_pi {z : ℝ} (hz : 1 < z) :
    cscDerivTerm z < 1 / π := by
  have hx : π / z ∈ Set.Ioo 0 π := pi_div_mem_Ioo_of_one_lt hz
  have hsum := hasSum_one_sub_sq_mul_cos_div_sin_sq hx
  have h0_pos : 0 < cosDivSinSqCoeff 0 * (π / z) ^ (2 * (0 + 1)) :=
    mul_pos (cosDivSinSqCoeff_pos 0) (by positivity [hx.1])
  have h0_le : cosDivSinSqCoeff 0 * (π / z) ^ (2 * (0 + 1)) ≤
      1 - (π / z) ^ 2 * Real.cos (π / z) / Real.sin (π / z) ^ 2 := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.le_tsum 0 fun k _ ↦ mul_nonneg (cosDivSinSqCoeff_pos k).le
      (by positivity [hx.1])
  have hlt_one : (π / z) ^ 2 * Real.cos (π / z) / Real.sin (π / z) ^ 2 < 1 := by linarith
  have hdiv_lt := div_lt_div_of_pos_right hlt_one Real.pi_pos
  have hrew : ((π / z) ^ 2 * Real.cos (π / z) / Real.sin (π / z) ^ 2) / π = cscDerivTerm z := by
    simp only [cscDerivTerm]
    field_simp [Real.pi_ne_zero]
  rwa [hrew] at hdiv_lt

private lemma cscDerivTerm_lt_cotDerivTerm {w z : ℝ} (hw : 1 < w) (hz : 1 < z) :
    cscDerivTerm w < cotDerivTerm z :=
  (cscDerivTerm_lt_one_div_pi hw).trans (one_div_pi_lt_cotDerivTerm hz)

/-! ### Section 2 analytic monotonicity lemmas -/

/-- For every real `n > 4`, the function `z ↦ 2 * (cot (π / z) + cot (π / (n - z)))` is strictly
increasing on `[2, n / 2]` and strictly decreasing on `[n / 2, n - 2]`. -/
theorem lem1 {n : ℝ} (hn : 4 < n) :
    StrictMonoOn (fun z : ℝ ↦ 2 * (Real.cot (π / z) + Real.cot (π / (n - z))))
      (Set.Icc 2 (n / 2)) ∧
    StrictAntiOn (fun z : ℝ ↦ 2 * (Real.cot (π / z) + Real.cot (π / (n - z))))
      (Set.Icc (n / 2) (n - 2)) := by
  let f : ℝ → ℝ := fun z ↦ 2 * (Real.cot (π / z) + Real.cot (π / (n - z)))
  let f' : ℝ → ℝ := fun z ↦ 2 * (cotDerivTerm z - cotDerivTerm (n - z))
  have hd : ∀ z ∈ Set.Icc 2 (n - 2), HasDerivAt f (f' z) z := fun z hz ↦ by
    have h1 := hasDerivAt_cot_pi_div (by linarith [hz.1] : 1 < z)
    have h2 := hasDerivAt_cot_pi_div_sub (n := n) (by linarith [hz.2] : 1 < n - z)
    exact ((h1.add h2).const_mul 2).congr_deriv (by simp only [f']; ring)
  constructor
  · refine strictMonoOn_Icc_of_hasDerivAt_pos
      (fun z hz ↦ hd z ⟨hz.1, by linarith [hz.2, hn]⟩) fun z hz ↦ ?_
    have hz1 : (1 : ℝ) < z := by linarith [hz.1]
    have hnz1 : (1 : ℝ) < n - z := by linarith [hz.2, hn]
    have hlt_zn : z < n - z := by linarith [hz.2]
    have hgt := cotDerivTerm_strictAntiOn hz1 hnz1 hlt_zn
    simp only [f']; linarith
  · refine strictAntiOn_Icc_of_hasDerivAt_neg
      (fun z hz ↦ hd z ⟨by linarith [hz.1, hn], hz.2⟩) fun z hz ↦ ?_
    have hnz1 : (1 : ℝ) < n - z := by linarith [hz.2]
    have hz1 : (1 : ℝ) < z := by linarith [hz.1, hn]
    have hlt_nz : n - z < z := by linarith [hz.1]
    have hlt := cotDerivTerm_strictAntiOn hnz1 hz1 hlt_nz
    simp only [f']; linarith

/-- For every real `n`, the function `z ↦ 2 * (cot (π / z) + 1 / sin (π / (n - z)))` is strictly
increasing on `[2, n - 2]`. -/
theorem lem6 {n : ℝ} :
    StrictMonoOn (fun z : ℝ ↦ 2 * (Real.cot (π / z) + 1 / Real.sin (π / (n - z))))
      (Set.Icc 2 (n - 2)) := by
  let f : ℝ → ℝ := fun z ↦ 2 * (Real.cot (π / z) + 1 / Real.sin (π / (n - z)))
  let f' : ℝ → ℝ := fun z ↦ 2 * (cotDerivTerm z - cscDerivTerm (n - z))
  refine strictMonoOn_Icc_of_hasDerivAt_pos (f := f) (f' := f') (fun z hz ↦ ?_) fun z hz ↦ ?_
  · have h1 := hasDerivAt_cot_pi_div (by linarith [hz.1] : 1 < z)
    have h2 := hasDerivAt_inv_sin_pi_div_sub (n := n) (by linarith [hz.2] : 1 < n - z)
    exact ((h1.add h2).const_mul 2).congr_deriv (by simp only [f']; ring)
  · have hlt := cscDerivTerm_lt_cotDerivTerm (by linarith [hz.2] : 1 < n - z)
      (by linarith [hz.1] : 1 < z)
    simp only [f']; linarith

/-- For every real `n`, the function `z ↦ 2 * (1 / sin (π / z) + cot (π / (n - z)))` is strictly
decreasing on `[2, n - 2]`. -/
theorem lem2 {n : ℝ} :
    StrictAntiOn (fun z : ℝ ↦ 2 * (1 / Real.sin (π / z) + Real.cot (π / (n - z))))
      (Set.Icc 2 (n - 2)) := by
  intro u hu v hv huv
  have hv_mem : n - v ∈ Set.Icc 2 (n - 2) := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hu_mem : n - u ∈ Set.Icc 2 (n - 2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hmono := lem6 hv_mem hu_mem (by linarith : n - v < n - u)
  dsimp only at hmono ⊢
  have hsym : ∀ t : ℝ, 2 * (1 / Real.sin (π / t) + Real.cot (π / (n - t))) =
      2 * (Real.cot (π / (n - t)) + 1 / Real.sin (π / (n - (n - t)))) := fun t ↦ by
    rw [sub_sub_cancel, add_comm]
  rw [hsym u, hsym v]
  exact hmono

/-- For every real `n > 4`, the function `z ↦ 2 * (1 / sin (π / z) + 1 / sin (π / (n - z)))` is
strictly decreasing on `[2, n / 2]`. -/
theorem lem3 {n : ℝ} (hn : 4 < n) :
    StrictAntiOn (fun z : ℝ ↦ 2 * (1 / Real.sin (π / z) + 1 / Real.sin (π / (n - z))))
      (Set.Icc 2 (n / 2)) := by
  let f : ℝ → ℝ := fun z ↦ 2 * (1 / Real.sin (π / z) + 1 / Real.sin (π / (n - z)))
  let f' : ℝ → ℝ := fun z ↦ 2 * (cscDerivTerm z - cscDerivTerm (n - z))
  refine strictAntiOn_Icc_of_hasDerivAt_neg (f := f) (f' := f') (fun z hz ↦ ?_) fun z hz ↦ ?_
  · have h1 := hasDerivAt_inv_sin_pi_div (by linarith [hz.1] : 1 < z)
    have h2 := hasDerivAt_inv_sin_pi_div_sub (n := n) (by linarith [hz.2, hn] : 1 < n - z)
    exact ((h1.add h2).const_mul 2).congr_deriv (by simp only [f']; ring)
  · have hz1 : (1 : ℝ) < z := by linarith [hz.1]
    have hnz1 : (1 : ℝ) < n - z := by linarith [hz.2, hn]
    have hlt_zn : z < n - z := by linarith [hz.2]
    have hlt := cscDerivTerm_strictMonoOn hz1 hnz1 hlt_zn
    simp only [f']; linarith

/-- For every real `n > 4`, the function `z ↦ 2 * (1 / sin (π / z) + 1 / sin (π / (n - z)))` is
strictly increasing on `[n / 2, n - 2]`. -/
theorem lem3_right {n : ℝ} (hn : 4 < n) :
    StrictMonoOn (fun z : ℝ ↦ 2 * (1 / Real.sin (π / z) + 1 / Real.sin (π / (n - z))))
      (Set.Icc (n / 2) (n - 2)) := by
  intro u hu v hv huv
  have hv_mem : n - v ∈ Set.Icc 2 (n / 2) := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hu_mem : n - u ∈ Set.Icc 2 (n / 2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hanti := lem3 hn hv_mem hu_mem (by linarith : n - v < n - u)
  dsimp only at hanti ⊢
  have hsym : ∀ t : ℝ, 2 * (1 / Real.sin (π / t) + 1 / Real.sin (π / (n - t))) =
      2 * (1 / Real.sin (π / (n - t)) + 1 / Real.sin (π / (n - (n - t)))) := fun t ↦ by
    rw [sub_sub_cancel, add_comm]
  rw [hsym u, hsym v]
  exact hanti

/-- The function `z ↦ z * sin (π / z)` is strictly increasing on `[2, ∞)`. -/
theorem lem4 : StrictMonoOn (fun z : ℝ ↦ z * Real.sin (π / z)) (Set.Ici 2) :=
  z_mul_sin_pi_div_strictMonoOn_Ioi_one.mono fun z (hz : 2 ≤ z) ↦ (by linarith : 1 < z)

/-- The functions `z ↦ (π / z ^ 2) * cos (π / (2 * z)) / sin (π / (2 * z)) ^ 2` and
`z ↦ (π / z ^ 2) * cos (π / z) / sin (π / z) ^ 2` are strictly increasing on `[2, ∞)`. -/
theorem lemn1 :
    StrictMonoOn
      (fun z : ℝ ↦ (π / z ^ 2) * Real.cos (π / (2 * z)) / Real.sin (π / (2 * z)) ^ 2)
      (Set.Ici 2) ∧
    StrictMonoOn (fun z : ℝ ↦ (π / z ^ 2) * Real.cos (π / z) / Real.sin (π / z) ^ 2)
      (Set.Ici 2) := by
  constructor
  · intro u (hu : 2 ≤ u) v (hv : 2 ≤ v) huv
    have hlt := cscDerivTerm_strictMonoOn (by linarith : (1 : ℝ) < 2 * u)
      (by linarith : (1 : ℝ) < 2 * v) (by linarith)
    have hmul := mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 4)
    have hrew : ∀ t : ℝ, 4 * cscDerivTerm (2 * t) =
        (π / t ^ 2) * Real.cos (π / (2 * t)) / Real.sin (π / (2 * t)) ^ 2 := fun t ↦ by
      simp only [cscDerivTerm]
      ring
    dsimp only
    rwa [← hrew u, ← hrew v]
  · exact cscDerivTerm_strictMonoOn.mono fun z (hz : 2 ≤ z) ↦ (by linarith : 1 < z)

/-- For every real `n`, `z ↦ (π / z ^ 2) * cos (π / z) / sin (π / z) ^ 2` is strictly
increasing on `[2, n - 2]`. -/
theorem lem5 {n : ℝ} :
    StrictMonoOn (fun z : ℝ ↦ (π / z ^ 2) * Real.cos (π / z) / Real.sin (π / z) ^ 2)
      (Set.Icc 2 (n - 2)) :=
  lemn1.2.mono Set.Icc_subset_Ici_self

/-- For every real `n > 4`, `z ↦ 1 / sin (π / (2 * z)) + 1 / sin (π / (2 * (n - z)))` is strictly
decreasing on `[2, n / 2]` and strictly increasing on `[n / 2, n - 2]`. -/
theorem lemn2_part1 {n : ℝ} (hn : 4 < n) :
    StrictAntiOn (fun z : ℝ ↦ 1 / Real.sin (π / (2 * z)) + 1 / Real.sin (π / (2 * (n - z))))
      (Set.Icc 2 (n / 2)) ∧
    StrictMonoOn (fun z : ℝ ↦ 1 / Real.sin (π / (2 * z)) + 1 / Real.sin (π / (2 * (n - z))))
      (Set.Icc (n / 2) (n - 2)) := by
  let f : ℝ → ℝ := fun z ↦ 1 / Real.sin (π / (2 * z)) + 1 / Real.sin (π / (2 * (n - z)))
  let f' : ℝ → ℝ := fun z ↦ 2 * (cscDerivTerm (2 * z) - cscDerivTerm (2 * (n - z)))
  have hd : ∀ z ∈ Set.Icc 2 (n - 2), HasDerivAt f (f' z) z := fun z hz ↦ by
    have h1 := hasDerivAt_inv_sin_pi_div_two_mul (by linarith [hz.1] : 1 / 2 < z)
    have h2 := hasDerivAt_inv_sin_pi_div_two_mul_sub (n := n) (by linarith [hz.2] : 1 / 2 < n - z)
    exact (h1.add h2).congr_deriv (by simp only [f']; ring)
  constructor
  · refine strictAntiOn_Icc_of_hasDerivAt_neg
      (fun z hz ↦ hd z ⟨hz.1, by linarith [hz.2, hn]⟩) fun z hz ↦ ?_
    have hz1 : (1 : ℝ) < 2 * z := by linarith [hz.1]
    have hnz1 : (1 : ℝ) < 2 * (n - z) := by linarith [hz.2, hn]
    have hlt_zn : 2 * z < 2 * (n - z) := by linarith [hz.2]
    have hlt := cscDerivTerm_strictMonoOn hz1 hnz1 hlt_zn
    simp only [f']; linarith
  · refine strictMonoOn_Icc_of_hasDerivAt_pos
      (fun z hz ↦ hd z ⟨by linarith [hz.1, hn], hz.2⟩) fun z hz ↦ ?_
    have hnz1 : (1 : ℝ) < 2 * (n - z) := by linarith [hz.2]
    have hz1 : (1 : ℝ) < 2 * z := by linarith [hz.1, hn]
    have hlt_nz : 2 * (n - z) < 2 * z := by linarith [hz.1]
    have hlt := cscDerivTerm_strictMonoOn hnz1 hz1 hlt_nz
    simp only [f']; linarith

/-- For every real `n > 4`, `z ↦ 2 / sin (π / z) + 1 / sin (π / (2 * (n - z)))` is strictly
decreasing on `[2, 2 * n / 3]` and strictly increasing on `[2 * n / 3, n - 2]`. -/
theorem lemn2_part2 {n : ℝ} (hn : 4 < n) :
    StrictAntiOn (fun z : ℝ ↦ 2 / Real.sin (π / z) + 1 / Real.sin (π / (2 * (n - z))))
      (Set.Icc 2 (2 * n / 3)) ∧
    StrictMonoOn (fun z : ℝ ↦ 2 / Real.sin (π / z) + 1 / Real.sin (π / (2 * (n - z))))
      (Set.Icc (2 * n / 3) (n - 2)) := by
  let f : ℝ → ℝ := fun z ↦ 2 / Real.sin (π / z) + 1 / Real.sin (π / (2 * (n - z)))
  let f' : ℝ → ℝ := fun z ↦ 2 * (cscDerivTerm z - cscDerivTerm (2 * (n - z)))
  have hd : ∀ z : ℝ, 1 < z → 1 / 2 < n - z → HasDerivAt f (f' z) z := fun z hz hnz ↦ by
    have h1 := (hasDerivAt_inv_sin_pi_div hz).const_mul 2
    have h2 := hasDerivAt_inv_sin_pi_div_two_mul_sub (n := n) hnz
    have heq : (fun t : ℝ ↦ 2 * (1 / Real.sin (π / t)) + 1 / Real.sin (π / (2 * (n - t)))) = f := by
      ext t; simp only [f]; ring
    rw [← heq]
    exact (h1.add h2).congr_deriv (by simp only [f']; ring)
  constructor
  · refine strictAntiOn_Icc_of_hasDerivAt_neg
      (fun z hz ↦ hd z (by linarith [hz.1]) (by linarith [hz.2, hn])) fun z hz ↦ ?_
    have hz1 : (1 : ℝ) < z := by linarith [hz.1]
    have hnz1 : (1 : ℝ) < 2 * (n - z) := by linarith [hz.2, hn]
    have hlt_zn : z < 2 * (n - z) := by linarith [hz.2]
    have hlt := cscDerivTerm_strictMonoOn hz1 hnz1 hlt_zn
    simp only [f']; linarith
  · refine strictMonoOn_Icc_of_hasDerivAt_pos
      (fun z hz ↦ hd z (by linarith [hz.1, hn]) (by linarith [hz.2])) fun z hz ↦ ?_
    have hnz1 : (1 : ℝ) < 2 * (n - z) := by linarith [hz.2]
    have hz1 : (1 : ℝ) < z := by linarith [hz.1, hn]
    have hlt_nz : 2 * (n - z) < z := by linarith [hz.1]
    have hlt := cscDerivTerm_strictMonoOn hnz1 hz1 hlt_nz
    simp only [f']; linarith

/-- Specialization of `lemn2_part2` to `6 ≤ n`. -/
theorem lemn2_part2_of_six_le {n : ℝ} (hn : 6 ≤ n) :
    StrictAntiOn (fun z : ℝ ↦ 2 / Real.sin (π / z) + 1 / Real.sin (π / (2 * (n - z))))
      (Set.Icc 2 (2 * n / 3)) ∧
    StrictMonoOn (fun z : ℝ ↦ 2 / Real.sin (π / z) + 1 / Real.sin (π / (2 * (n - z))))
      (Set.Icc (2 * n / 3) (n - 2)) :=
  lemn2_part2 (by linarith : 4 < n)

/-- For every real `n > 4`, `z ↦ 1 / sin (π / (2 * z)) + 2 / sin (π / (n - z))` is strictly
decreasing on `[2, n / 3]` and strictly increasing on `[n / 3, n - 2]`. -/
theorem lemn2_part3 {n : ℝ} (hn : 4 < n) :
    StrictAntiOn (fun z : ℝ ↦ 1 / Real.sin (π / (2 * z)) + 2 / Real.sin (π / (n - z)))
      (Set.Icc 2 (n / 3)) ∧
    StrictMonoOn (fun z : ℝ ↦ 1 / Real.sin (π / (2 * z)) + 2 / Real.sin (π / (n - z)))
      (Set.Icc (n / 3) (n - 2)) := by
  have h2 := lemn2_part2 hn
  have hsym : ∀ t : ℝ, 1 / Real.sin (π / (2 * t)) + 2 / Real.sin (π / (n - t)) =
      2 / Real.sin (π / (n - t)) + 1 / Real.sin (π / (2 * (n - (n - t)))) := fun t ↦ by
    rw [sub_sub_cancel, add_comm]
  constructor
  · intro u hu v hv huv
    have hv_mem : n - v ∈ Set.Icc (2 * n / 3) (n - 2) := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hu_mem : n - u ∈ Set.Icc (2 * n / 3) (n - 2) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hmono := h2.2 hv_mem hu_mem (by linarith : n - v < n - u)
    dsimp only at hmono ⊢
    rw [hsym u, hsym v]
    exact hmono
  · intro u hu v hv huv
    have hv_mem : n - v ∈ Set.Icc 2 (2 * n / 3) := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hu_mem : n - u ∈ Set.Icc 2 (2 * n / 3) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hanti := h2.1 hv_mem hu_mem (by linarith : n - v < n - u)
    dsimp only at hanti ⊢
    rw [hsym u, hsym v]
    exact hanti

/-- Specialization of `lemn2_part3` to `6 ≤ n`. -/
theorem lemn2_part3_of_six_le {n : ℝ} (hn : 6 ≤ n) :
    StrictAntiOn (fun z : ℝ ↦ 1 / Real.sin (π / (2 * z)) + 2 / Real.sin (π / (n - z)))
      (Set.Icc 2 (n / 3)) ∧
    StrictMonoOn (fun z : ℝ ↦ 1 / Real.sin (π / (2 * z)) + 2 / Real.sin (π / (n - z)))
      (Set.Icc (n / 3) (n - 2)) :=
  lemn2_part3 (by linarith : 4 < n)

/-- Combined monotonicity statements for the three mixed-period cosecant sums when `4 < n`. -/
theorem lemn2 {n : ℝ} (hn : 4 < n) :
    (StrictAntiOn (fun z : ℝ ↦ 1 / Real.sin (π / (2 * z)) + 1 / Real.sin (π / (2 * (n - z))))
        (Set.Icc 2 (n / 2)) ∧
      StrictMonoOn (fun z : ℝ ↦ 1 / Real.sin (π / (2 * z)) + 1 / Real.sin (π / (2 * (n - z))))
        (Set.Icc (n / 2) (n - 2))) ∧
    (StrictAntiOn (fun z : ℝ ↦ 2 / Real.sin (π / z) + 1 / Real.sin (π / (2 * (n - z))))
        (Set.Icc 2 (2 * n / 3)) ∧
      StrictMonoOn (fun z : ℝ ↦ 2 / Real.sin (π / z) + 1 / Real.sin (π / (2 * (n - z))))
        (Set.Icc (2 * n / 3) (n - 2))) ∧
    (StrictAntiOn (fun z : ℝ ↦ 1 / Real.sin (π / (2 * z)) + 2 / Real.sin (π / (n - z)))
        (Set.Icc 2 (n / 3)) ∧
      StrictMonoOn (fun z : ℝ ↦ 1 / Real.sin (π / (2 * z)) + 2 / Real.sin (π / (n - z)))
        (Set.Icc (n / 3) (n - 2))) :=
  ⟨lemn2_part1 hn, lemn2_part2 hn, lemn2_part3 hn⟩

/-- Specialization of `lemn2` to `6 ≤ n`. -/
theorem lemn2_of_six_le {n : ℝ} (hn : 6 ≤ n) :
    (StrictAntiOn (fun z : ℝ ↦ 1 / Real.sin (π / (2 * z)) + 1 / Real.sin (π / (2 * (n - z))))
        (Set.Icc 2 (n / 2)) ∧
      StrictMonoOn (fun z : ℝ ↦ 1 / Real.sin (π / (2 * z)) + 1 / Real.sin (π / (2 * (n - z))))
        (Set.Icc (n / 2) (n - 2))) ∧
    (StrictAntiOn (fun z : ℝ ↦ 2 / Real.sin (π / z) + 1 / Real.sin (π / (2 * (n - z))))
        (Set.Icc 2 (2 * n / 3)) ∧
      StrictMonoOn (fun z : ℝ ↦ 2 / Real.sin (π / z) + 1 / Real.sin (π / (2 * (n - z))))
        (Set.Icc (2 * n / 3) (n - 2))) ∧
    (StrictAntiOn (fun z : ℝ ↦ 1 / Real.sin (π / (2 * z)) + 2 / Real.sin (π / (n - z)))
        (Set.Icc 2 (n / 3)) ∧
      StrictMonoOn (fun z : ℝ ↦ 1 / Real.sin (π / (2 * z)) + 2 / Real.sin (π / (n - z)))
        (Set.Icc (n / 3) (n - 2))) :=
  lemn2 (by linarith)

/-- For every real `n`, `z ↦ 2 * cot (π / z) + 1 / sin (π / (2 * (n - z)))` is strictly
increasing on `[2, n - 2]`. -/
theorem lemn3 {n : ℝ} :
    StrictMonoOn (fun z : ℝ ↦ 2 * Real.cot (π / z) + 1 / Real.sin (π / (2 * (n - z))))
      (Set.Icc 2 (n - 2)) := by
  let f : ℝ → ℝ := fun z ↦ 2 * Real.cot (π / z) + 1 / Real.sin (π / (2 * (n - z)))
  let f' : ℝ → ℝ := fun z ↦ 2 * (cotDerivTerm z - cscDerivTerm (2 * (n - z)))
  refine strictMonoOn_Icc_of_hasDerivAt_pos (f := f) (f' := f') (fun z hz ↦ ?_) fun z hz ↦ ?_
  · have h1 := (hasDerivAt_cot_pi_div (by linarith [hz.1] : 1 < z)).const_mul 2
    have h2 := hasDerivAt_inv_sin_pi_div_two_mul_sub (n := n) (by linarith [hz.2] : 1 / 2 < n - z)
    exact (h1.add h2).congr_deriv (by simp only [f']; ring)
  · have hlt := cscDerivTerm_lt_cotDerivTerm (by linarith [hz.2] : 1 < 2 * (n - z))
      (by linarith [hz.1] : 1 < z)
    simp only [f']; linarith

/-! ### Trigonometric bounds and repaired rational monotonicity -/

private noncomputable def cotSeriesCoeff (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * (k + 1)) * |(bernoulli (2 * (k + 1)) : ℝ)| / ((2 * (k + 1)).factorial : ℝ)

private lemma cotSeriesCoeff_nonneg (k : ℕ) : 0 ≤ cotSeriesCoeff k := by
  unfold cotSeriesCoeff
  positivity

private lemma cotSeriesCoeff_zero : cotSeriesCoeff 0 = 1 / 3 := by
  simp only [cotSeriesCoeff, Nat.zero_add, mul_one]
  rw [bernoulli_two]
  norm_num [Nat.factorial]

/-- Two-sided cotangent bounds on `(0, π / 2]`:
`1 / z - 0.429 * z ≤ cot z ≤ 1 / z - z / 3`. -/
theorem lem7 {z : ℝ} (hz : z ∈ Set.Ioc 0 (π / 2)) :
    1 / z - 0.429 * z ≤ Real.cot z ∧ Real.cot z ≤ 1 / z - z / 3 := by
  have hz_ioo : z ∈ Set.Ioo 0 π := ⟨hz.1, lt_of_le_of_lt hz.2 (half_lt_self Real.pi_pos)⟩
  have hz_ne : z ≠ 0 := hz.1.ne'
  have hsum_z : HasSum (fun k : ℕ ↦ cotSeriesCoeff k * z ^ (2 * k + 1)) (1 / z - Real.cot z) :=
    PaperLib.Real.hasSum_inv_sub_cot hz_ioo
  constructor
  · have hpi2_ioo : π / 2 ∈ Set.Ioo 0 π := ⟨Real.pi_div_two_pos, half_lt_self Real.pi_pos⟩
    have hsum_z_div :
        HasSum (fun k : ℕ ↦ cotSeriesCoeff k * z ^ (2 * k)) ((1 / z - Real.cot z) / z) := by
      convert hsum_z.div_const z using 1
      ext k
      rw [pow_succ, cotSeriesCoeff]
      have hfac_ne : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hz_ne, hfac_ne]
    have hsum_pi2_div :
        HasSum (fun k : ℕ ↦ cotSeriesCoeff k * (π / 2) ^ (2 * k))
          ((1 / (π / 2) - Real.cot (π / 2)) / (π / 2)) := by
      convert (PaperLib.Real.hasSum_inv_sub_cot hpi2_ioo).div_const (π / 2) using 1
      ext k
      rw [pow_succ, cotSeriesCoeff]
      have hfac_ne : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := by positivity
      field_simp [Real.pi_div_two_pos.ne', hfac_ne]
    have hle_sum : (1 / z - Real.cot z) / z ≤ (1 / (π / 2) - Real.cot (π / 2)) / (π / 2) :=
      hasSum_le (fun k ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hz.1.le hz.2 (2 * k)) (cotSeriesCoeff_nonneg k)) hsum_z_div hsum_pi2_div
    have hcot_pi2 : Real.cot (π / 2) = 0 := by
      rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
    have hval : (1 / (π / 2) - Real.cot (π / 2)) / (π / 2) = 4 / π ^ 2 := by
      rw [hcot_pi2, sub_zero]
      field_simp [Real.pi_ne_zero]
      ring
    have hpi_gt : (3.1415 : ℝ) < π := Real.pi_gt_d4
    have hnum_le : 4 / π ^ 2 ≤ 0.429 := by
      rw [div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
      nlinarith
    have hdiv_le : (1 / z - Real.cot z) / z ≤ 0.429 := hle_sum.trans (hval ▸ hnum_le)
    rw [div_le_iff₀ hz.1] at hdiv_le
    linarith
  · have h0_le : cotSeriesCoeff 0 * z ^ (2 * 0 + 1) ≤ 1 / z - Real.cot z := by
      rw [← hsum_z.tsum_eq]
      exact hsum_z.summable.le_tsum 0 fun k _ ↦
        mul_nonneg (cotSeriesCoeff_nonneg k) (pow_nonneg hz.1.le _)
    rw [cotSeriesCoeff_zero, mul_zero, zero_add, pow_one] at h0_le
    linarith

/-- Two-sided sine bounds on `(0, π / 2)`: `z - z ^ 3 / 6 ≤ sin z ≤ z`. -/
theorem sin_bounds_Ioo {z : ℝ} (hz : z ∈ Set.Ioo 0 (π / 2)) :
    z - z ^ 3 / 6 ≤ Real.sin z ∧ Real.sin z ≤ z :=
  ⟨(Real.sin_gt_sub_cube hz.1).le, Real.sin_le hz.1.le⟩

/-- Repaired monotonicity inequality for `z ↦ π * z / (e * z ^ 2 - π ^ 2)` under the missing
positivity hypothesis `π ^ 2 < e * d ^ 2`. -/
theorem inequality_repaired {z d e : ℝ} (hdz : d ≤ z) (hd : 0 < d) (he : 0 < e)
    (hpi : π ^ 2 < e * d ^ 2) :
    π * z / (e * z ^ 2 - π ^ 2) ≤ π * d / (e * d ^ 2 - π ^ 2) := by
  have hd_den : 0 < e * d ^ 2 - π ^ 2 := sub_pos.mpr hpi
  have hz_den : 0 < e * z ^ 2 - π ^ 2 := by
    have hsq : d ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hd.le hdz 2
    nlinarith
  rw [div_le_div_iff₀ hz_den hd_den]
  have hid : π * d * (e * z ^ 2 - π ^ 2) - π * z * (e * d ^ 2 - π ^ 2) =
      π * (z - d) * (e * d * z + π ^ 2) := by ring
  have hpi_nn : 0 ≤ π := Real.pi_pos.le
  have hzd : 0 ≤ z - d := sub_nonneg.mpr hdz
  have hnonneg : 0 ≤ π * (z - d) * (e * d * z + π ^ 2) := by
    have h1 : 0 ≤ e * d * z := mul_nonneg (mul_nonneg he.le hd.le) (by linarith)
    have h2 : 0 ≤ π ^ 2 := sq_nonneg π
    exact mul_nonneg (mul_nonneg hpi_nn hzd) (add_nonneg h1 h2)
  linarith

/-- Counterexample showing that `d ≤ z`, `0 < d`, and `0 < e` with non-zero denominators do not
imply `π * z / (e * z ^ 2 - π ^ 2) ≤ π * d / (e * d ^ 2 - π ^ 2)` when `e * d ^ 2 < π ^ 2`. -/
theorem inequality_counterexample :
    ∃ z d e : ℝ, d ≤ z ∧ 0 < d ∧ 0 < e ∧
      e * z ^ 2 - π ^ 2 ≠ 0 ∧ e * d ^ 2 - π ^ 2 ≠ 0 ∧
      ¬ (π * z / (e * z ^ 2 - π ^ 2) ≤ π * d / (e * d ^ 2 - π ^ 2)) := by
  have hpi_gt : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have hpi_lt : π < 3.1416 := Real.pi_lt_d4
  refine ⟨4, 1, 1, by norm_num, by norm_num, by norm_num, by nlinarith, by nlinarith, ?_⟩
  have hlhs_pos : 0 < π * 4 / (1 * 4 ^ 2 - π ^ 2) :=
    div_pos (by positivity [Real.pi_pos]) (by nlinarith)
  have hrhs_neg : π * 1 / (1 * 1 ^ 2 - π ^ 2) < 0 :=
    div_neg_of_pos_of_neg (by positivity [Real.pi_pos]) (by nlinarith)
  linarith

/-! ### Single-variable cycle-energy monotonicity and midpoint comparison helpers -/

/-- The function `z ↦ cot (π / z)` is strictly increasing on `[2, ∞)`. -/
theorem cot_pi_div_strictMonoOn :
    StrictMonoOn (fun z : ℝ ↦ Real.cot (π / z)) (Set.Ici 2) := by
  intro u (hu : 2 ≤ u) v (hv : 2 ≤ v) huv
  have hu_pos : 0 < u := by linarith
  have hxu : π / u ∈ Set.Ioc 0 (π / 2) := pi_div_mem_Ioc_of_two_le hu
  have hxv : π / v ∈ Set.Ioc 0 (π / 2) := pi_div_mem_Ioc_of_two_le hv
  have hlt : π / v < π / u := div_lt_div_of_pos_left Real.pi_pos hu_pos huv
  have hsin_u : 0 < Real.sin (π / u) := sin_pi_div_pos (by linarith)
  have hsin_v : 0 < Real.sin (π / v) := sin_pi_div_pos (by linarith)
  have hdiff : 0 < Real.sin (π / u - π / v) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hlt) (by linarith [hxu.2, hxv.1, Real.pi_pos])
  rw [Real.sin_sub] at hdiff
  dsimp only
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_lt_div_iff₀ hsin_u hsin_v]
  linarith

/-- The function `z ↦ 1 / sin (π / z)` is strictly increasing on `[2, ∞)`. -/
theorem inv_sin_pi_div_strictMonoOn :
    StrictMonoOn (fun z : ℝ ↦ 1 / Real.sin (π / z)) (Set.Ici 2) := by
  intro u (hu : 2 ≤ u) v (hv : 2 ≤ v) huv
  have hxu : π / u ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [(pi_div_mem_Ioc_of_two_le hu).1, Real.pi_pos], (pi_div_mem_Ioc_of_two_le hu).2⟩
  have hxv : π / v ∈ Set.Icc (-(π / 2)) (π / 2) :=
    ⟨by linarith [(pi_div_mem_Ioc_of_two_le hv).1, Real.pi_pos], (pi_div_mem_Ioc_of_two_le hv).2⟩
  have hsin_lt : Real.sin (π / v) < Real.sin (π / u) :=
    Real.strictMonoOn_sin hxv hxu (div_lt_div_of_pos_left Real.pi_pos (by linarith) huv)
  exact one_div_lt_one_div_of_lt (sin_pi_div_pos (by linarith)) hsin_lt

/-- The function `z ↦ 1 / sin (π / (2 * z))` is strictly increasing on `[1, ∞)`. -/
theorem inv_sin_pi_div_two_mul_strictMonoOn :
    StrictMonoOn (fun z : ℝ ↦ 1 / Real.sin (π / (2 * z))) (Set.Ici 1) := by
  intro u (hu : 1 ≤ u) v (hv : 1 ≤ v) huv
  exact inv_sin_pi_div_strictMonoOn (by linarith : (2 : ℝ) ≤ 2 * u) (by linarith : (2 : ℝ) ≤ 2 * v)
    (by linarith)

/-- For every real `z ≥ 2`, `cot (π / z) < 1 / sin (π / z)`. -/
theorem cot_lt_inv_sin_of_ge_two {z : ℝ} (hz : 2 ≤ z) :
    Real.cot (π / z) < 1 / Real.sin (π / z) := by
  have hx : π / z ∈ Set.Ioc 0 (π / 2) := pi_div_mem_Ioc_of_two_le hz
  have hsin : 0 < Real.sin (π / z) := sin_pi_div_pos (by linarith)
  have hcos : Real.cos (π / z) < 1 := by
    simpa only [Real.cos_zero] using
      Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
        ⟨hx.1.le, hx.2.trans (half_le_self Real.pi_pos.le)⟩ hx.1
  rw [Real.cot_eq_cos_div_sin]
  exact div_lt_div_of_pos_right hcos hsin

/-- For every real `z > 2`, `cot (π / z) < 1 / sin (π / z)`. -/
theorem cot_lt_inv_sin_of_gt_two {z : ℝ} (hz : 2 < z) :
    Real.cot (π / z) < 1 / Real.sin (π / z) :=
  cot_lt_inv_sin_of_ge_two hz.le

private lemma cot_pi_div_lt_div_pi {z : ℝ} (hz : 2 ≤ z) : Real.cot (π / z) < z / π := by
  have hx : π / z ∈ Set.Ioc 0 (π / 2) := pi_div_mem_Ioc_of_two_le hz
  have hcot_le := (lem7 hx).2
  have hlt : 1 / (π / z) - (π / z) / 3 < z / π := by
    rw [one_div_div]
    linarith [hx.1]
  exact hcot_le.trans_lt hlt

private lemma div_pi_le_inv_sin_pi_div {z : ℝ} (hz : 1 < z) :
    z / π ≤ 1 / Real.sin (π / z) := by
  have hx : π / z ∈ Set.Ioo 0 π := pi_div_mem_Ioo_of_one_lt hz
  have hsin_pos : 0 < Real.sin (π / z) := Real.sin_pos_of_mem_Ioo hx
  have hsin_le : Real.sin (π / z) ≤ π / z := Real.sin_le hx.1.le
  calc
    z / π = 1 / (π / z) := by rw [one_div_div]
    _ ≤ 1 / Real.sin (π / z) := one_div_le_one_div_of_le hsin_pos hsin_le

/-- Midpoint comparison at shift `1` versus `3`: for `10 ≤ n`,
`2 * (cot (π / (n / 2 - 1)) + cot (π / (n / 2 + 1))) <
  2 * (1 / sin (π / (n / 2 - 3)) + 1 / sin (π / (n / 2 + 3)))`. -/
theorem cot_mid_lt_csc_mid {n : ℝ} (hn : 10 ≤ n) :
    2 * (Real.cot (π / (n / 2 - 1)) + Real.cot (π / (n / 2 + 1))) <
      2 * (1 / Real.sin (π / (n / 2 - 3)) + 1 / Real.sin (π / (n / 2 + 3))) := by
  have hc1 := cot_pi_div_lt_div_pi (by linarith : 2 ≤ n / 2 - 1)
  have hc2 := cot_pi_div_lt_div_pi (by linarith : 2 ≤ n / 2 + 1)
  have hs1 := div_pi_le_inv_sin_pi_div (by linarith : 1 < n / 2 - 3)
  have hs2 := div_pi_le_inv_sin_pi_div (by linarith : 1 < n / 2 + 3)
  have heq : 2 * ((n / 2 - 1) / π + (n / 2 + 1) / π) =
      2 * ((n / 2 - 3) / π + (n / 2 + 3) / π) := by ring
  linarith

/-- Midpoint comparison at shift `2` versus `0`: for `8 ≤ n`,
`2 * (cot (π / (n / 2 - 2)) + cot (π / (n / 2 + 2))) < 4 / sin (π / (n / 2))`. -/
theorem cot_mid_lt_csc_mid_two {n : ℝ} (hn : 8 ≤ n) :
    2 * (Real.cot (π / (n / 2 - 2)) + Real.cot (π / (n / 2 + 2))) <
      4 / Real.sin (π / (n / 2)) := by
  have hc1 := cot_pi_div_lt_div_pi (by linarith : 2 ≤ n / 2 - 2)
  have hc2 := cot_pi_div_lt_div_pi (by linarith : 2 ≤ n / 2 + 2)
  have hs := div_pi_le_inv_sin_pi_div (by linarith : 1 < n / 2)
  have heq : 2 * ((n / 2 - 2) / π + (n / 2 + 2) / π) = 4 * ((n / 2) / π) := by ring
  have hrhs : 4 / Real.sin (π / (n / 2)) = 4 * (1 / Real.sin (π / (n / 2))) := by ring
  linarith

private lemma inv_sin_pi_div_four : 1 / Real.sin (π / 4) = √2 := by
  rw [Real.sin_pi_div_four]
  have hsqrt_ne : √2 ≠ 0 := by positivity
  rw [one_div_div]
  calc
    2 / √2 = (√2) ^ 2 / √2 := by rw [Real.sq_sqrt (by norm_num)]
    _ = √2 := by field_simp [hsqrt_ne]

private lemma inv_sin_pi_div_two : 1 / Real.sin (π / 2) = 1 := by
  rw [Real.sin_pi_div_two, div_one]

/-- Comparison between `(4, n - 4)` with cotangent on `n - 4` and `(2, n - 2)` with cosecant
on `n - 2`, for `8 ≤ n`. -/
theorem csc_four_add_cot_lt_two_add_csc {n : ℝ} (hn : 8 ≤ n) :
    2 * (1 / Real.sin (π / 4) + Real.cot (π / (n - 4))) <
      2 * (1 / Real.sin (π / 2) + 1 / Real.sin (π / (n - 2))) := by
  have hcot : Real.cot (π / (n - 4)) < (n - 4) / π :=
    cot_pi_div_lt_div_pi (by linarith)
  have hcsc : (n - 2) / π ≤ 1 / Real.sin (π / (n - 2)) :=
    div_pi_le_inv_sin_pi_div (by linarith)
  have hsqrt_lt : √2 < 1.415 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hpi_lt : π < 3.1416 := Real.pi_lt_d4
  have h4_div_pi : 4 / (3.1416 : ℝ) < 4 / π :=
    div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi_lt
  have heq_l : 2 * (√2 + (n - 4) / π) = 2 * ((n - 2) / π) + (2 * √2 - 4 / π) := by ring
  have heq_r : 2 * (1 + (n - 2) / π) = 2 * ((n - 2) / π) + 2 := by ring
  rw [inv_sin_pi_div_four, inv_sin_pi_div_two]
  linarith

/-- Comparison between `(4, n - 4)` with cosecants and `(2, n - 2)` with cosecants,
for `8 ≤ n`. -/
theorem csc_four_add_csc_lt_two_add_csc {n : ℝ} (hn : 8 ≤ n) :
    2 * (1 / Real.sin (π / 4) + 1 / Real.sin (π / (n - 4))) <
      2 * (1 / Real.sin (π / 2) + 1 / Real.sin (π / (n - 2))) := by
  have hz_ge : (4 : ℝ) ≤ n - 4 := by linarith
  have hx_pos : 0 < π / (n - 4) := div_pos Real.pi_pos (by linarith)
  have hpi_lt : π < 3.1416 := Real.pi_lt_d4
  have hx_lt_one : π / (n - 4) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hsin_gt : π / (n - 4) - (π / (n - 4)) ^ 3 / 6 < Real.sin (π / (n - 4)) :=
    Real.sin_gt_sub_cube hx_pos
  have hsq_lt : (π / (n - 4)) ^ 2 < 1 := by
    have hpow : (π / (n - 4)) ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hx_lt_one hx_pos.le (by decide)
    linarith
  have hsub_pos : 0 < π / (n - 4) - (π / (n - 4)) ^ 3 / 6 := by nlinarith
  have hinv_lt : 1 / Real.sin (π / (n - 4)) < 1 / (π / (n - 4) - (π / (n - 4)) ^ 3 / 6) :=
    one_div_lt_one_div_of_lt hsub_pos hsin_gt
  have hden_pos : 0 < 6 * (n - 4) ^ 2 - π ^ 2 := by
    have hsq_ge : (4 : ℝ) ^ 2 ≤ (n - 4) ^ 2 := pow_le_pow_left₀ (by norm_num) hz_ge 2
    have hpi_sq : π ^ 2 < (3.1416 : ℝ) ^ 2 := pow_lt_pow_left₀ hpi_lt Real.pi_pos.le (by decide)
    linarith [show (3.1416 : ℝ) ^ 2 < 6 * 4 ^ 2 by norm_num]
  have hrew : 1 / (π / (n - 4) - (π / (n - 4)) ^ 3 / 6) =
      (n - 4) / π + π * (n - 4) / (6 * (n - 4) ^ 2 - π ^ 2) := by
    have hn4_ne : n - 4 ≠ 0 := by linarith
    have hmul_ne : 6 * (n - 4) ^ 2 - π ^ 2 ≠ 0 := hden_pos.ne'
    have hden_eq : π / (n - 4) - (π / (n - 4)) ^ 3 / 6 =
        π * (6 * (n - 4) ^ 2 - π ^ 2) / (6 * (n - 4) ^ 3) := by
      field_simp [hn4_ne]
    rw [hden_eq, one_div_div]
    field_simp [Real.pi_ne_zero, hmul_ne, hn4_ne]
    ring
  have h96_pi_pos : (0 : ℝ) < 6 * 4 ^ 2 - π ^ 2 := by
    have hpi_sq : π ^ 2 < (3.1416 : ℝ) ^ 2 := pow_lt_pow_left₀ hpi_lt Real.pi_pos.le (by decide)
    linarith [show (3.1416 : ℝ) ^ 2 < 6 * 4 ^ 2 by norm_num]
  have hrat : π * (n - 4) / (6 * (n - 4) ^ 2 - π ^ 2) ≤
      π * 4 / (6 * 4 ^ 2 - π ^ 2) :=
    inequality_repaired hz_ge (by norm_num) (by norm_num) (by linarith)
  have hcsc : (n - 2) / π ≤ 1 / Real.sin (π / (n - 2)) :=
    div_pi_le_inv_sin_pi_div (by linarith)
  have hsqrt_lt : √2 < 1.415 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have h4_div_pi : 4 / (3.1416 : ℝ) < 4 / π :=
    div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi_lt
  have h96_pos : (0 : ℝ) < 6 * 4 ^ 2 - (3.1416 : ℝ) ^ 2 := by norm_num
  have h8pi_lt : π * 4 / (6 * 4 ^ 2 - π ^ 2) <
      (3.1416 : ℝ) * 4 / (6 * 4 ^ 2 - (3.1416 : ℝ) ^ 2) := by
    rw [div_lt_div_iff₀ h96_pi_pos h96_pos]
    nlinarith [Real.pi_pos]
  have hnum_gap : 2 * (1.415 : ℝ) + 2 * ((3.1416 : ℝ) * 4 / (6 * 4 ^ 2 - (3.1416 : ℝ) ^ 2)) <
      2 + 4 / (3.1416 : ℝ) := by norm_num
  have heq_l : 2 * (√2 + ((n - 4) / π + π * 4 / (6 * 4 ^ 2 - π ^ 2))) =
      2 * ((n - 2) / π) + (2 * √2 - 4 / π + 2 * (π * 4 / (6 * 4 ^ 2 - π ^ 2))) := by ring
  have heq_r : 2 * (1 + (n - 2) / π) = 2 * ((n - 2) / π) + 2 := by ring
  rw [inv_sin_pi_div_four, inv_sin_pi_div_two]
  linarith

/-- Shifted cosecant comparison between `(4, n - 5)` and `(2, n - 3)`, for `9 ≤ n`. -/
theorem csc_four_add_csc_sub5_lt_two_add_csc_sub3 {n : ℝ} (hn : 9 ≤ n) :
    2 * (1 / Real.sin (π / 4) + 1 / Real.sin (π / (n - 5))) <
      2 * (1 / Real.sin (π / 2) + 1 / Real.sin (π / (n - 3))) := by
  have h := csc_four_add_csc_lt_two_add_csc (n := n - 1) (by linarith)
  simpa only [show n - 1 - 4 = n - 5 by ring, show n - 1 - 2 = n - 3 by ring] using h

end Papers.arxiv_2004_04032
