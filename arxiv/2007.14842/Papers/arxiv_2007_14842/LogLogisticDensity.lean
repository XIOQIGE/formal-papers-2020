module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavlina K. Jordanova, Milan Stehlík,
   "Distribution sensitive estimators of the index of regular variation based on ratios of order
   statistics", arXiv:2007.14842v1, https://arxiv.org/abs/2007.14842, DOI:
   https://doi.org/10.1063/5.0033940. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
public import Papers.arxiv_2007_14842.BivariateDensity

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Distributions.OrderStatistic.Joint

/-!
# Finite-Sample Density of the Scaled Log-Logistic Tail-Index Estimator (Theorem 1)

This module formalizes Theorem 1 (unnumbered display) of Pavlina K. Jordanova and Milan Stehlík,
*"Distribution sensitive estimators of the index of regular variation based on ratios of order
statistics"* (`arXiv:2007.14842v1`, AMiTaNS '20):

* `logLogisticScaledStatPDF` and `logLogisticScaledStatHypergeomPDF`: improper-integral and
  `{}_2F_1(is, is; 2is; 1 - s^{2x})` Gauss hypergeometric expressions for the density of
  `α * Q_{i,s}^{LL*}`;
* `logLogisticScaledStatPDF_eq_hypergeom`: equivalence of the two density formulas for `x > 0`;
* `map_mul_logLogisticLogRatioStat`: exact Lebesgue probability density theorem for
  `α * Q_{i,s}^{LL*}` under i.i.d. `Log-Logistic(α; 0, 1)` sampling.

## Main declarations

* `Papers.arxiv_2007_14842.logLogisticScaledStatPDF`,
  `Papers.arxiv_2007_14842.logLogisticScaledStatPDF_def`
* `Papers.arxiv_2007_14842.logLogisticScaledStatHypergeomPDF`,
  `Papers.arxiv_2007_14842.logLogisticScaledStatHypergeomPDF_def`
* `Papers.arxiv_2007_14842.logLogisticScaledStatPDF_eq_hypergeom`
* `Papers.arxiv_2007_14842.map_mul_logLogisticLogRatioStat`

## Source correspondence

Corresponds to Section 2 (`arXiv_AMITANS_2020_April.tex`, lines 79–87, Theorem 1 and its
unnumbered display) of `arXiv:2007.14842v1`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped ENNReal Function NNReal

namespace Papers.arxiv_2007_14842

/-! ### 1. Theorem 1: Finite-Sample Density of `α * Q_{i,s}^{LL*}` -/

section Theorem1

/-- Exact probability density function of `α * Q_{i,s}^{LL*}` in improper-integral form
(Theorem 1, unnumbered display first line, of `arXiv:2007.14842v1`). -/
def logLogisticScaledStatPDF (i s : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else
    2 * Real.log s *
      (((sampleSize i s).factorial : ℝ) /
        ((((i - 1).factorial : ℝ) ^ 2) * ((i * (s - 1) - 1).factorial : ℝ))) *
      (s : ℝ) ^ (-(2 * (i : ℝ) * x)) *
      (1 - (s : ℝ) ^ (-(2 * x))) ^ (i * (s - 1) - 1) *
      ∫ z in Set.Ioi (0 : ℝ),
        z ^ (i * s - 1) /
          ((1 + z) ^ (i * s) * (1 + z * (s : ℝ) ^ (-(2 * x))) ^ (i * s))

theorem logLogisticScaledStatPDF_def (i s : ℕ) (x : ℝ) :
    logLogisticScaledStatPDF i s x =
      if x ≤ 0 then 0 else
        2 * Real.log s *
          (((sampleSize i s).factorial : ℝ) /
            ((((i - 1).factorial : ℝ) ^ 2) * ((i * (s - 1) - 1).factorial : ℝ))) *
          (s : ℝ) ^ (-(2 * (i : ℝ) * x)) *
          (1 - (s : ℝ) ^ (-(2 * x))) ^ (i * (s - 1) - 1) *
          ∫ z in Set.Ioi (0 : ℝ),
            z ^ (i * s - 1) /
              ((1 + z) ^ (i * s) * (1 + z * (s : ℝ) ^ (-(2 * x))) ^ (i * s)) := by
  unfold logLogisticScaledStatPDF; rfl

/-- Exact probability density function of `α * Q_{i,s}^{LL*}` in `{}_2F_1` Gauss hypergeometric
form (Theorem 1, unnumbered display second line, of `arXiv:2007.14842v1`). -/
def logLogisticScaledStatHypergeomPDF (i s : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else
    2 * Real.log s *
      (((sampleSize i s).factorial : ℝ) * (((i * s - 1).factorial : ℝ) ^ 2) *
        (s : ℝ) ^ (2 * x * (i : ℝ) * ((s : ℝ) - 1)) *
        (1 - (s : ℝ) ^ (-(2 * x))) ^ (i * (s - 1) - 1)) /
      (((i * (s - 1) - 1).factorial : ℝ) * (((i - 1).factorial : ℝ) ^ 2) *
        ((2 * i * s - 1).factorial : ℝ)) *
      Real.ordinaryHypergeometricPfaff (i * s) (i * s) (2 * i * s) (1 - (s : ℝ) ^ (2 * x))

theorem logLogisticScaledStatHypergeomPDF_def (i s : ℕ) (x : ℝ) :
    logLogisticScaledStatHypergeomPDF i s x =
      if x ≤ 0 then 0 else
        2 * Real.log s *
          (((sampleSize i s).factorial : ℝ) * (((i * s - 1).factorial : ℝ) ^ 2) *
            (s : ℝ) ^ (2 * x * (i : ℝ) * ((s : ℝ) - 1)) *
            (1 - (s : ℝ) ^ (-(2 * x))) ^ (i * (s - 1) - 1)) /
          (((i * (s - 1) - 1).factorial : ℝ) * (((i - 1).factorial : ℝ) ^ 2) *
            ((2 * i * s - 1).factorial : ℝ)) *
          Real.ordinaryHypergeometricPfaff (i * s) (i * s) (2 * i * s)
            (1 - (s : ℝ) ^ (2 * x)) := by
  unfold logLogisticScaledStatHypergeomPDF; rfl

/-- Equivalence of the improper-integral and `{}_2F_1` Gauss hypergeometric representations of the
density of `α * Q_{i,s}^{LL*}` for `x > 0` (`arXiv:2007.14842v1`, Theorem 1). -/
theorem logLogisticScaledStatPDF_eq_hypergeom {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s) {x : ℝ}
    (hx : 0 < x) :
    logLogisticScaledStatPDF i s x = logLogisticScaledStatHypergeomPDF i s x := by
  rw [logLogisticScaledStatPDF_def, logLogisticScaledStatHypergeomPDF_def,
    ite_eq_right (not_le.mpr hx), ite_eq_right (not_le.mpr hx),
    Real.ordinaryHypergeometricPfaff_def]
  set m : ℕ := i * s
  have hm1 : 1 ≤ m := Nat.mul_pos hi (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hs1 : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hs2x_pos : (0 : ℝ) < (s : ℝ) ^ (2 * x) := Real.rpow_pos_of_pos hs_pos _
  have hsm2x_pos : (0 : ℝ) < (s : ℝ) ^ (-(2 * x)) := Real.rpow_pos_of_pos hs_pos _
  have hsm2x_lt : (s : ℝ) ^ (-(2 * x)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hs1 (by linarith)
  have hc_sub : 2 * (i : ℝ) * (s : ℝ) - (i : ℝ) * (s : ℝ) = (m : ℝ) := by simp [m]; ring
  have hcast_m : (i : ℝ) * (s : ℝ) = (m : ℝ) := by simp [m]
  have hcast_2m : 2 * (i : ℝ) * (s : ℝ) = 2 * (m : ℝ) := by simp [m]; ring
  rw [hc_sub, hcast_m, hcast_2m]
  have h1_sub_p : 1 - (1 - (s : ℝ) ^ (2 * x)) = (s : ℝ) ^ (2 * x) := by ring
  have hs_rpow : ((s : ℝ) ^ (2 * x)) ^ (-(m : ℝ)) = (s : ℝ) ^ (-(2 * x * (m : ℝ))) := by
    rw [← Real.rpow_mul hs_pos.le]
    congr 1
    ring
  let y : ℝ := (1 - (s : ℝ) ^ (2 * x)) / ((1 - (s : ℝ) ^ (2 * x)) - 1)
  have hy_eq : y = 1 - (s : ℝ) ^ (-(2 * x)) := by
    have hprod : (s : ℝ) ^ (2 * x) * (s : ℝ) ^ (-(2 * x)) = 1 := by
      rw [← Real.rpow_add hs_pos]; simp
    dsimp only [y]
    rw [show (1 - (s : ℝ) ^ (2 * x)) - 1 = -((s : ℝ) ^ (2 * x)) by ring,
      div_eq_iff (neg_ne_zero.mpr hs2x_pos.ne')]
    linear_combination -hprod
  have hy_abs : |y| < 1 := by
    rw [hy_eq, abs_lt]
    constructor <;> linarith
  change _ = _ * ((1 - (1 - (s : ℝ) ^ (2 * x))) ^ (-(m : ℝ)) *
    ordinaryHypergeometric (m : ℝ) (m : ℝ) (2 * (m : ℝ)) y)
  rw [h1_sub_p, hs_rpow,
    Real.ordinaryHypergeometric_eq_euler_integral (m : ℝ) hm_pos (by linarith [hm_pos]) hy_abs]
  have hm_sub : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm1, Nat.cast_one]
  have h2m_sub : 2 * (m : ℝ) - (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
    rw [← hm_sub]; ring
  have hint_ioo :
      (∫ t in (0 : ℝ)..1,
        t ^ ((m : ℝ) - 1) * (1 - t) ^ (2 * (m : ℝ) - (m : ℝ) - 1) * (1 - y * t) ^ (-(m : ℝ))) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        t ^ (m - 1) * (1 - t) ^ (m - 1) / (1 - y * t) ^ m := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hyt_lt : y * t < 1 := by
      have habs : |y * t| < 1 := by
        rw [abs_mul, abs_of_pos ht.1]
        exact (mul_le_of_le_one_right (abs_nonneg y) ht.2.le).trans_lt hy_abs
      exact (abs_lt.mp habs).2
    rw [hm_sub, h2m_sub, Real.rpow_natCast, Real.rpow_natCast,
      Real.rpow_neg (sub_nonneg.mpr hyt_lt.le), Real.rpow_natCast, div_eq_mul_inv]
  let φ : ℝ → ℝ := fun z ↦ z / (1 + z)
  have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [φ, Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz0 : 0 < z := hz
      exact ⟨div_pos hz0 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    · rintro ⟨ht0, ht1⟩
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      refine ⟨t / (1 - t), div_pos ht0 h1t, ?_⟩
      have hden : 1 + t / (1 - t) ≠ 0 := by positivity
      field_simp [h1t.ne', hden]
      ring
  have hφ_mono : MonotoneOn φ (Set.Ioi (0 : ℝ)) := by
    intro a ha b hb hab
    have ha0 : 0 < a := ha
    have hb0 : 0 < b := hb
    dsimp only [φ]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hφ_deriv : ∀ z ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt φ (1 / (1 + z) ^ 2) (Set.Ioi (0 : ℝ)) z := by
    intro z hz
    have hz0 : 0 < z := hz
    have h1z : 1 + z ≠ 0 := by linarith
    have hd := (hasDerivAt_id z).div ((hasDerivAt_id z).const_add 1) h1z
    refine hd.hasDerivWithinAt.congr_deriv ?_
    simp only [id_eq]
    field_simp [h1z]
    ring
  have hsub_int :
      (∫ t in Set.Ioo (0 : ℝ) 1,
        t ^ (m - 1) * (1 - t) ^ (m - 1) / (1 - y * t) ^ m) =
      ∫ z in Set.Ioi (0 : ℝ),
        z ^ (m - 1) / ((1 + z) ^ m * (1 + z * (s : ℝ) ^ (-(2 * x))) ^ m) := by
    rw [← hφ_img, MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
      measurableSet_Ioi hφ_deriv hφ_mono]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hz0 : (0 : ℝ) < z := hz
    have h1z : (0 : ℝ) < 1 + z := by linarith
    have h1_sub : 1 - φ z = 1 / (1 + z) := by
      dsimp only [φ]
      field_simp [h1z.ne']
      ring
    have h1_yt : 1 - y * φ z = (1 + z * (s : ℝ) ^ (-(2 * x))) / (1 + z) := by
      dsimp only [φ]
      rw [hy_eq]
      field_simp [h1z.ne']
      ring
    dsimp only [smul_eq_mul]
    rw [h1_sub, h1_yt]
    dsimp only [φ]
    rw [div_pow, div_pow, div_pow]
    have h2m_split : (1 + z) ^ 2 * ((1 + z) ^ (m - 1) * (1 + z) ^ (m - 1)) =
        (1 + z) ^ m * (1 + z) ^ m := by
      have hexp : 2 + (m - 1) + (m - 1) = m + m := by omega
      calc (1 + z) ^ 2 * ((1 + z) ^ (m - 1) * (1 + z) ^ (m - 1))
          = (1 + z) ^ (2 + (m - 1) + (m - 1)) := by rw [pow_add, pow_add, mul_assoc]
        _ = (1 + z) ^ (m + m) := by rw [hexp]
        _ = (1 + z) ^ m * (1 + z) ^ m := by rw [pow_add]
    have h1z_ne : (1 + z) ≠ 0 := h1z.ne'
    have h1zs_ne : (1 + z * (s : ℝ) ^ (-(2 * x))) ^ m ≠ 0 := by positivity
    calc 1 / (1 + z) ^ 2 *
          (z ^ (m - 1) / (1 + z) ^ (m - 1) * (1 ^ (m - 1) / (1 + z) ^ (m - 1)) /
            ((1 + z * (s : ℝ) ^ (-(2 * x))) ^ m / (1 + z) ^ m))
        = z ^ (m - 1) * (1 + z) ^ m /
            (((1 + z) ^ 2 * ((1 + z) ^ (m - 1) * (1 + z) ^ (m - 1))) *
              (1 + z * (s : ℝ) ^ (-(2 * x))) ^ m) := by
          rw [one_pow]
          field_simp [h1z_ne, h1zs_ne]
      _ = z ^ (m - 1) / ((1 + z) ^ m * (1 + z * (s : ℝ) ^ (-(2 * x))) ^ m) := by
          rw [h2m_split]
          field_simp [h1z_ne, h1zs_ne]
  have hGm : Real.Gamma (m : ℝ) = ((m - 1).factorial : ℝ) := by
    rw [show (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hm1],
      Real.Gamma_nat_eq_factorial]
  have hG2m : Real.Gamma (2 * (m : ℝ)) = ((2 * m - 1).factorial : ℝ) := by
    have h2m : 1 ≤ 2 * m := by omega
    rw [show 2 * (m : ℝ) = ((2 * m - 1 : ℕ) : ℝ) + 1 by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel h2m]; push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  rw [hint_ioo, hsub_int, show 2 * (m : ℝ) - (m : ℝ) = (m : ℝ) by ring, hGm, hG2m]
  have hfac_m1 : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
  have hfac_2m1 : ((2 * m - 1).factorial : ℝ) ≠ 0 := by positivity
  have hfac_i1 : ((i - 1).factorial : ℝ) ≠ 0 := by positivity
  have hfac_is1 : ((i * (s - 1) - 1).factorial : ℝ) ≠ 0 := by positivity
  have hs_exp :
      (s : ℝ) ^ (2 * x * (i : ℝ) * ((s : ℝ) - 1)) * (s : ℝ) ^ (-(2 * x * (m : ℝ))) =
        (s : ℝ) ^ (-(2 * (i : ℝ) * x)) := by
    rw [← Real.rpow_add hs_pos]
    congr 1
    simp only [m, Nat.cast_mul]
    ring
  have h2m_eq : 2 * i * s - 1 = 2 * m - 1 := by simp [m, Nat.mul_assoc]
  rw [h2m_eq]
  change _ = _ * ((s : ℝ) ^ (-(2 * x * (m : ℝ))) *
    (((2 * m - 1).factorial : ℝ) /
      (((m - 1).factorial : ℝ) * ((m - 1).factorial : ℝ)) *
      ∫ z in Set.Ioi (0 : ℝ),
        z ^ (m - 1) / ((1 + z) ^ m * (1 + z * (s : ℝ) ^ (-(2 * x))) ^ m)))
  have h_reassoc :
      2 * Real.log s *
          (((sampleSize i s).factorial : ℝ) * (((m - 1).factorial : ℝ) ^ 2) *
            (s : ℝ) ^ (2 * x * (i : ℝ) * ((s : ℝ) - 1)) *
            (1 - (s : ℝ) ^ (-(2 * x))) ^ (i * (s - 1) - 1)) /
          (((i * (s - 1) - 1).factorial : ℝ) * (((i - 1).factorial : ℝ) ^ 2) *
            ((2 * m - 1).factorial : ℝ)) *
          ((s : ℝ) ^ (-(2 * x * (m : ℝ))) *
            (((2 * m - 1).factorial : ℝ) /
              (((m - 1).factorial : ℝ) * ((m - 1).factorial : ℝ)) *
              ∫ z in Set.Ioi (0 : ℝ),
                z ^ (m - 1) / ((1 + z) ^ m * (1 + z * (s : ℝ) ^ (-(2 * x))) ^ m))) =
        2 * Real.log s *
          (((sampleSize i s).factorial : ℝ) /
            ((((i - 1).factorial : ℝ) ^ 2) * ((i * (s - 1) - 1).factorial : ℝ))) *
          ((s : ℝ) ^ (2 * x * (i : ℝ) * ((s : ℝ) - 1)) * (s : ℝ) ^ (-(2 * x * (m : ℝ)))) *
          (1 - (s : ℝ) ^ (-(2 * x))) ^ (i * (s - 1) - 1) *
          ∫ z in Set.Ioi (0 : ℝ),
            z ^ (m - 1) / ((1 + z) ^ m * (1 + z * (s : ℝ) ^ (-(2 * x))) ^ m) := by
    field_simp [hfac_m1, hfac_2m1, hfac_i1, hfac_is1]
  rw [h_reassoc, hs_exp]

private lemma alpha_mul_logLogisticLogRatio_quantile {α : ℝ} (hα : 0 < α) {s : ℕ}
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo u 1) :
    α * (Real.log (((v / (1 - v)) ^ (1 / α)) / ((u / (1 - u)) ^ (1 / α))) / Real.log s / 2) =
      Real.log (v * (1 - u) / (u * (1 - v))) / (2 * Real.log s) := by
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hv0 : 0 < v := hu.1.trans hv.1
  have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
  have hqu : 0 < u / (1 - u) := div_pos hu.1 hu1
  have hqv : 0 < v / (1 - v) := div_pos hv0 hv1
  have hdiv_rpow : ((v / (1 - v)) ^ (1 / α)) / ((u / (1 - u)) ^ (1 / α)) =
      ((v / (1 - v)) / (u / (1 - u))) ^ (1 / α) := by
    rw [Real.div_rpow hqv.le hqu.le]
  have hquot : (v / (1 - v)) / (u / (1 - u)) = v * (1 - u) / (u * (1 - v)) := by
    field_simp [hu.1.ne', hu1.ne', hv1.ne']
  rw [hdiv_rpow, hquot, Real.log_rpow (div_pos (mul_pos hv0 hu1) (mul_pos hu.1 hv1))]
  field_simp [hα.ne']

/-- **Theorem 1** (`arXiv:2007.14842v1`, lines 79–87): for `1 ≤ i`, `2 ≤ s`, and
i.i.d. `Log-Logistic(α; 0, 1)` observations (`α > 0`), the probability distribution of
`α * Q_{i,s}^{LL*}` has Lebesgue density `logLogisticScaledStatPDF i s`. -/
theorem map_mul_logLogisticLogRatioStat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    {α : ℝ} (hα : 0 < α) (hlaw : P.map (X 0) = logLogisticMeasure 1 α)
    {i s : ℕ} (hi : 1 ≤ i) (hs : 2 ≤ s) :
    P.map (fun ω ↦ α * logLogisticLogRatioStat X i s ω) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (logLogisticScaledStatPDF i s x)) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hs1 : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hlogs_pos : 0 < Real.log s := Real.log_pos hs1
  let Q : ℝ → ℝ := fun u ↦ (u / (1 - u)) ^ (1 / α)
  have hQ_meas : Measurable Q := by
    dsimp only [Q]; fun_prop
  have hQ_mono : MonotoneOn Q (Ioo (0 : ℝ) 1) := by
    intro u hu v hv huv
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hv1 : 0 < 1 - v := sub_pos.mpr hv.2
    have hfrac : u / (1 - u) ≤ v / (1 - v) := by
      rw [div_le_div_iff₀ hu1 hv1]
      nlinarith
    exact Real.rpow_le_rpow (div_nonneg hu.1.le hu1.le) hfrac (one_div_nonneg.mpr hα.le)
  have hmeas_stat : Measurable (fun ω ↦ α * logLogisticLogRatioStat X i s ω) := by
    have hpref : Measurable (prefixTuple X (sampleSize i s)) := by
      rw [measurable_pi_iff]
      intro j
      simp_rw [prefixTuple_apply]
      exact hmeas j.val
    have hest : Measurable (fun x : Fin (sampleSize i s) → ℝ ↦
        α * logLogisticLogRatioEstimator i s x) := by
      simp_rw [logLogisticLogRatioEstimator_def, paretoLogRatioEstimator_def,
        logOrderStatRatio_def, lowerOrderStat_of_valid hi hs, upperOrderStat_of_valid hi hs]
      have hm1 := TauCeti.measurable_orderStatistic (α := ℝ)
        (⟨i - 1, sub_one_lt_sampleSize hi hs⟩ : Fin (sampleSize i s))
      have hm2 := TauCeti.measurable_orderStatistic (α := ℝ)
        (⟨i * s - 1, mul_sub_one_lt_sampleSize hi hs⟩ : Fin (sampleSize i s))
      fun_prop
    simp_rw [logLogisticLogRatioStat_apply]
    exact hest.comp hpref
  ext A hA
  rw [withDensity_apply _ hA, ← lintegral_indicator_one hA,
    lintegral_map (measurable_one.indicator hA) hmeas_stat]
  let g : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    A.indicator 1 (α * (Real.log (p.2 / p.1) / Real.log s / 2))
  have hg : Measurable g := by
    dsimp only [g]
    exact (measurable_const.indicator hA).comp (by fun_prop)
  have hstep1 := lintegral_bivariate_quantile_orderStat hQ_meas hQ_mono
    (logLogisticMeasure_eq_map_uniformMeasure hα) hindep hident hmeas hlaw hi hs hg
  have hstat_eq :
      (fun ω ↦ A.indicator (1 : ℝ → ℝ≥0∞) (α * logLogisticLogRatioStat X i s ω)) =
      fun ω ↦ g (lowerOrderStat i s (prefixTuple X (sampleSize i s) ω),
                 upperOrderStat i s (prefixTuple X (sampleSize i s) ω)) := by
    ext ω
    simp only [g, logLogisticLogRatioStat_apply, logLogisticLogRatioEstimator_def,
      paretoLogRatioEstimator_def, logOrderStatRatio_def]
  rw [hstat_eq, hstep1]
  have hinner_u : ∀ u ∈ Ioo (0 : ℝ) 1,
      (∫⁻ v in Ioo u 1, ENNReal.ofReal (bivariateOrderStatPDF i s u v) * g (Q u, Q v) ∂volume) =
      ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (2 * Real.log s * u * (1 - u) * (s : ℝ) ^ (2 * x) /
          (1 - u + u * (s : ℝ) ^ (2 * x)) ^ 2 *
          bivariateOrderStatPDF i s u
            (u * (s : ℝ) ^ (2 * x) / (1 - u + u * (s : ℝ) ^ (2 * x)))) *
          A.indicator 1 x ∂volume := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    let ψ : ℝ → ℝ := fun x ↦ u * (s : ℝ) ^ (2 * x) / (1 - u + u * (s : ℝ) ^ (2 * x))
    have hψ_den : ∀ x : ℝ, 0 < 1 - u + u * (s : ℝ) ^ (2 * x) := fun x ↦ by
      have := Real.rpow_pos_of_pos hs_pos (2 * x)
      positivity
    have hψ_img : ψ '' Ioi (0 : ℝ) = Ioo u 1 := by
      ext v
      simp only [ψ, Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx0 : 0 < x := hx
        have hs2x : 1 < (s : ℝ) ^ (2 * x) := Real.one_lt_rpow hs1 (by linarith)
        have hden := hψ_den x
        refine ⟨?_, ?_⟩
        · rw [lt_div_iff₀ hden]
          have : 0 < u * (1 - u) * ((s : ℝ) ^ (2 * x) - 1) :=
            mul_pos (mul_pos hu0 hu1) (sub_pos.mpr hs2x)
          linarith
        · rw [div_lt_one hden]; linarith [hu1]
      · rintro ⟨huv, hv1⟩
        have hv0 : 0 < v := hu0.trans huv
        have h1v : 0 < 1 - v := sub_pos.mpr hv1
        have hratio : 1 < v * (1 - u) / (u * (1 - v)) := by
          rw [one_lt_div (mul_pos hu0 h1v)]; nlinarith
        refine ⟨Real.log (v * (1 - u) / (u * (1 - v))) / (2 * Real.log s),
          div_pos (Real.log_pos hratio) (by positivity), ?_⟩
        have hexp_eq : (s : ℝ) ^ (2 * (Real.log (v * (1 - u) / (u * (1 - v))) /
            (2 * Real.log s))) = v * (1 - u) / (u * (1 - v)) := by
          have harg : 2 * (Real.log (v * (1 - u) / (u * (1 - v))) / (2 * Real.log s)) =
              Real.log (v * (1 - u) / (u * (1 - v))) / Real.log s := by ring
          rw [harg, Real.rpow_def_of_pos hs_pos, mul_div_cancel₀ _ hlogs_pos.ne',
            Real.exp_log (div_pos (mul_pos hv0 hu1) (mul_pos hu0 h1v))]
        rw [hexp_eq]
        have hd : 1 - u + u * (v * (1 - u) / (u * (1 - v))) ≠ 0 := by
          have : 0 < 1 - u + u * (v * (1 - u) / (u * (1 - v))) := by positivity
          exact this.ne'
        field_simp [hu0.ne', hu1.ne', h1v.ne', hd]
        ring
    have hψ_mono : MonotoneOn ψ (Ioi (0 : ℝ)) := by
      intro x _ y _ hxy
      have hx_pow : (s : ℝ) ^ (2 * x) ≤ (s : ℝ) ^ (2 * y) :=
        Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith)
      dsimp only [ψ]
      rw [div_le_div_iff₀ (hψ_den x) (hψ_den y)]
      have : 0 ≤ u * (1 - u) * ((s : ℝ) ^ (2 * y) - (s : ℝ) ^ (2 * x)) :=
        mul_nonneg (mul_nonneg hu0.le hu1.le) (sub_nonneg.mpr hx_pow)
      linarith
    have hψ_deriv : ∀ x ∈ Ioi (0 : ℝ),
        HasDerivWithinAt ψ
          (2 * Real.log s * u * (1 - u) * (s : ℝ) ^ (2 * x) /
            (1 - u + u * (s : ℝ) ^ (2 * x)) ^ 2) (Ioi (0 : ℝ)) x := by
      intro x _
      have hd_pow : HasDerivAt (fun t : ℝ ↦ (s : ℝ) ^ (2 * t))
          (Real.log s * 2 * (s : ℝ) ^ (2 * x)) x := by
        have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
          simpa using (hasDerivAt_id x).const_mul 2
        exact hd2.const_rpow hs_pos
      have hd_num : HasDerivAt (fun t : ℝ ↦ u * (s : ℝ) ^ (2 * t))
          (u * (Real.log s * 2 * (s : ℝ) ^ (2 * x))) x := hd_pow.const_mul u
      have hd_den : HasDerivAt (fun t : ℝ ↦ 1 - u + u * (s : ℝ) ^ (2 * t))
          (u * (Real.log s * 2 * (s : ℝ) ^ (2 * x))) x := hd_num.const_add (1 - u)
      have hd_quot := hd_num.div hd_den (hψ_den x).ne'
      refine hd_quot.hasDerivWithinAt.congr_deriv ?_
      field_simp [(hψ_den x).ne']
      ring
    rw [← hψ_img, MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
      measurableSet_Ioi hψ_deriv hψ_mono]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hv_mem : ψ x ∈ Ioo u 1 := hψ_img ▸ mem_image_of_mem ψ hx
    have hderiv_nonneg : 0 ≤ 2 * Real.log s * u * (1 - u) * (s : ℝ) ^ (2 * x) /
        (1 - u + u * (s : ℝ) ^ (2 * x)) ^ 2 := by
      have := Real.rpow_pos_of_pos hs_pos (2 * x)
      positivity
    have hpdf_nonneg : 0 ≤ bivariateOrderStatPDF i s u (ψ x) :=
      bivariateOrderStatPDF_nonneg i s hu0.le hv_mem.1.le hv_mem.2.le
    rw [← mul_assoc, ← ENNReal.ofReal_mul hderiv_nonneg]
    congr 1
    dsimp only [g, Q]
    rw [alpha_mul_logLogisticLogRatio_quantile hα hu hv_mem]
    congr 1
    have hden := hψ_den x
    have h1_sub : 1 - ψ x = (1 - u) / (1 - u + u * (s : ℝ) ^ (2 * x)) := by
      dsimp only [ψ]; field_simp [hden.ne']; ring
    rw [h1_sub]
    dsimp only [ψ]
    have hs2x_pos : 0 < (s : ℝ) ^ (2 * x) := Real.rpow_pos_of_pos hs_pos _
    have hratio_eq : u * (s : ℝ) ^ (2 * x) / (1 - u + u * (s : ℝ) ^ (2 * x)) * (1 - u) /
        (u * ((1 - u) / (1 - u + u * (s : ℝ) ^ (2 * x)))) = (s : ℝ) ^ (2 * x) := by
      field_simp [hu.1.ne', hu1.ne', hden.ne']
    rw [hratio_eq, Real.log_rpow hs_pos]
    field_simp [hlogs_pos.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner_u]
  let K : ℝ → ℝ → ℝ≥0∞ := fun u x ↦
    ENNReal.ofReal (2 * Real.log s * u * (1 - u) * (s : ℝ) ^ (2 * x) /
      (1 - u + u * (s : ℝ) ^ (2 * x)) ^ 2 *
      bivariateOrderStatPDF i s u
        (u * (s : ℝ) ^ (2 * x) / (1 - u + u * (s : ℝ) ^ (2 * x)))) *
      A.indicator 1 x
  have hK_meas : Measurable (Function.uncurry K) := by
    dsimp only [K, Function.uncurry]
    have hpdf_meas : Measurable (fun p : ℝ × ℝ ↦ bivariateOrderStatPDF i s p.1 p.2) := by
      simp_rw [bivariateOrderStatPDF_def]; fun_prop
    have hm1 : Measurable (fun p : ℝ × ℝ ↦
        p.1 * (s : ℝ) ^ (2 * p.2) / (1 - p.1 + p.1 * (s : ℝ) ^ (2 * p.2))) := by fun_prop
    have hm2 : Measurable (fun p : ℝ × ℝ ↦
        bivariateOrderStatPDF i s p.1
          (p.1 * (s : ℝ) ^ (2 * p.2) / (1 - p.1 + p.1 * (s : ℝ) ^ (2 * p.2)))) :=
      hpdf_meas.comp (measurable_fst.prodMk hm1)
    exact ((ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      ((measurable_const.indicator hA).comp measurable_snd))
  have htonelli :
      (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ x in Ioi (0 : ℝ), K u x ∂volume ∂volume) =
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) 1, K u x ∂volume ∂volume := by
    let K' : ℝ × ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)).indicator (Function.uncurry K)
    have hprod_meas : Measurable K' := hK_meas.indicator (measurableSet_Ioo.prod measurableSet_Ioi)
    have h1 : (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ x in Ioi (0 : ℝ), K u x ∂volume ∂volume) =
        ∫⁻ p : ℝ × ℝ, K' p ∂(volume.prod volume) := by
      rw [lintegral_prod _ hprod_meas.aemeasurable]
      have hinner : ∀ u : ℝ, (∫⁻ x : ℝ, K' (u, x) ∂volume) =
          (Ioo (0 : ℝ) 1).indicator (fun u ↦ ∫⁻ x in Ioi (0 : ℝ), K u x ∂volume) u := by
        intro u
        by_cases hu : u ∈ Ioo (0 : ℝ) 1
        · rw [indicator_of_mem hu, ← lintegral_indicator measurableSet_Ioi]
          congr 1 with x
          dsimp only [K']
          by_cases hx : x ∈ Ioi (0 : ℝ)
          · rw [indicator_of_mem (show (u, x) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) from ⟨hu, hx⟩),
              indicator_of_mem hx]
            rfl
          · rw [indicator_of_notMem
                (show (u, x) ∉ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) from fun h ↦ hx h.2),
              indicator_of_notMem hx]
        · rw [indicator_of_notMem hu]
          have h0 : ∀ x : ℝ, K' (u, x) = 0 := fun x ↦ by
            dsimp only [K']
            exact indicator_of_notMem
              (show (u, x) ∉ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) from fun h ↦ hu h.1) _
          simp_rw [h0]
          simp
      simp_rw [hinner]
      rw [lintegral_indicator measurableSet_Ioo]
    have h2 : (∫⁻ x in Ioi (0 : ℝ), ∫⁻ u in Ioo (0 : ℝ) 1, K u x ∂volume ∂volume) =
        ∫⁻ p : ℝ × ℝ, K' p ∂(volume.prod volume) := by
      rw [lintegral_prod_symm _ hprod_meas.aemeasurable]
      have hinner : ∀ x : ℝ, (∫⁻ u : ℝ, K' (u, x) ∂volume) =
          (Ioi (0 : ℝ)).indicator (fun x ↦ ∫⁻ u in Ioo (0 : ℝ) 1, K u x ∂volume) x := by
        intro x
        by_cases hx : x ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioo]
          congr 1 with u
          dsimp only [K']
          by_cases hu : u ∈ Ioo (0 : ℝ) 1
          · rw [indicator_of_mem (show (u, x) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) from ⟨hu, hx⟩),
              indicator_of_mem hu]
            rfl
          · rw [indicator_of_notMem
                (show (u, x) ∉ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) from fun h ↦ hu h.1),
              indicator_of_notMem hu]
        · rw [indicator_of_notMem hx]
          have h0 : ∀ u : ℝ, K' (u, x) = 0 := fun u ↦ by
            dsimp only [K']
            exact indicator_of_notMem
              (show (u, x) ∉ Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ) from fun h ↦ hx h.2) _
          simp_rw [h0]
          simp
      simp_rw [hinner]
      rw [lintegral_indicator measurableSet_Ioi]
    exact h1.trans h2.symm
  change (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ x in Ioi (0 : ℝ), K u x ∂volume ∂volume) = _
  rw [htonelli]
  have houter_x : ∀ x ∈ Ioi (0 : ℝ),
      (∫⁻ u in Ioo (0 : ℝ) 1, K u x ∂volume) =
      ENNReal.ofReal (logLogisticScaledStatPDF i s x) * A.indicator 1 x := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hsm2x_pos : 0 < (s : ℝ) ^ (-(2 * x)) := Real.rpow_pos_of_pos hs_pos _
    have hsm2x_lt : (s : ℝ) ^ (-(2 * x)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hs1 (by linarith)
    let a : ℝ := (s : ℝ) ^ (-(2 * x))
    have ha_pos : 0 < a := hsm2x_pos
    let φ : ℝ → ℝ := fun z ↦ z * a / (1 + z * a)
    have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
      ext u
      simp only [φ, Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz0 : 0 < z := hz
        exact ⟨div_pos (mul_pos hz0 ha_pos) (by positivity),
          (div_lt_one (by positivity)).mpr (by linarith)⟩
      · rintro ⟨hu0, hu1⟩
        have hu_sub : 0 < 1 - u := sub_pos.mpr hu1
        refine ⟨u / ((1 - u) * a), div_pos hu0 (mul_pos hu_sub ha_pos), ?_⟩
        field_simp [hu_sub.ne', ha_pos.ne']
        ring
    have hφ_mono : MonotoneOn φ (Set.Ioi (0 : ℝ)) := by
      intro z₁ hz₁ z₂ hz₂ hz12
      have hz₁0 : 0 < z₁ := hz₁
      have hz₂0 : 0 < z₂ := hz₂
      dsimp only [φ]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [ha_pos]
    have hφ_deriv : ∀ z ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt φ (a / (1 + z * a) ^ 2) (Set.Ioi (0 : ℝ)) z := by
      intro z hz
      have hz0 : 0 < z := hz
      have h1za : 1 + z * a ≠ 0 := by positivity
      have hd1 : HasDerivAt (fun t : ℝ ↦ t * a) a z := by
        simpa using (hasDerivAt_id z).mul_const a
      have hd2 : HasDerivAt (fun t : ℝ ↦ 1 + t * a) a z := hd1.const_add 1
      have hd := hd1.div hd2 h1za
      refine hd.hasDerivWithinAt.congr_deriv ?_
      field_simp [h1za]
      ring
    dsimp only [K]
    rw [lintegral_mul_const' _ _ (by simp only [Set.indicator]; split_ifs <;> simp), ← hφ_img,
      MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
        measurableSet_Ioi hφ_deriv hφ_mono]
    congr 1
    have hsub_u :
        (∫⁻ z in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (a / (1 + z * a) ^ 2) *
            ENNReal.ofReal (2 * Real.log s * φ z * (1 - φ z) * (s : ℝ) ^ (2 * x) /
              (1 - φ z + φ z * (s : ℝ) ^ (2 * x)) ^ 2 *
              bivariateOrderStatPDF i s (φ z)
                (φ z * (s : ℝ) ^ (2 * x) / (1 - φ z + φ z * (s : ℝ) ^ (2 * x)))) ∂volume) =
        ∫⁻ z in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (2 * Real.log s *
            (((sampleSize i s).factorial : ℝ) /
              ((((i - 1).factorial : ℝ) ^ 2) * ((i * (s - 1) - 1).factorial : ℝ))) *
            (s : ℝ) ^ (-(2 * (i : ℝ) * x)) *
            (1 - (s : ℝ) ^ (-(2 * x))) ^ (i * (s - 1) - 1) *
            (z ^ (i * s - 1) /
              ((1 + z) ^ (i * s) * (1 + z * (s : ℝ) ^ (-(2 * x))) ^ (i * s)))) ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      have hz0 : (0 : ℝ) < z := hz
      have h1z : (0 : ℝ) < 1 + z := by linarith
      have hs2x_pos : 0 < (s : ℝ) ^ (2 * x) := Real.rpow_pos_of_pos hs_pos _
      have h1za_pos : 0 < 1 + z * a := by positivity
      have hφ_mem : φ z ∈ Set.Ioo (0 : ℝ) 1 := hφ_img ▸ mem_image_of_mem φ hz
      have h1φ0 : 0 < 1 - φ z := sub_pos.mpr hφ_mem.2
      have hden_phi : 0 < 1 - φ z + φ z * (s : ℝ) ^ (2 * x) := by positivity
      have hinner_nonneg : 0 ≤ 2 * Real.log s * φ z * (1 - φ z) * (s : ℝ) ^ (2 * x) /
          (1 - φ z + φ z * (s : ℝ) ^ (2 * x)) ^ 2 *
          bivariateOrderStatPDF i s (φ z)
            (φ z * (s : ℝ) ^ (2 * x) / (1 - φ z + φ z * (s : ℝ) ^ (2 * x))) := by
        have hφ0 : 0 < φ z := hφ_mem.1
        have hprod_pos : 0 < φ z * (1 - φ z) := mul_pos hφ0 h1φ0
        have hv_ge : φ z ≤ φ z * (s : ℝ) ^ (2 * x) / (1 - φ z + φ z * (s : ℝ) ^ (2 * x)) := by
          rw [le_div_iff₀ hden_phi]
          have hs2x_ge : 1 ≤ (s : ℝ) ^ (2 * x) := Real.one_le_rpow hs1.le (by linarith)
          nlinarith [hprod_pos, hs2x_ge]
        have hv_le : φ z * (s : ℝ) ^ (2 * x) / (1 - φ z + φ z * (s : ℝ) ^ (2 * x)) ≤ 1 := by
          rw [div_le_one hden_phi]; linarith
        have := bivariateOrderStatPDF_nonneg i s hφ0.le hv_ge hv_le
        positivity
      have ha_div_nn : 0 ≤ a / (1 + z * a) ^ 2 := by positivity
      rw [← ENNReal.ofReal_mul ha_div_nn]
      congr 1
      have hprod_s : a * (s : ℝ) ^ (2 * x) = 1 := by
        dsimp only [a]; rw [← Real.rpow_add hs_pos]; simp
      have h1_phi : 1 - φ z = 1 / (1 + z * a) := by
        dsimp only [φ]; field_simp [h1za_pos.ne']; ring
      have hden_id : 1 - φ z + φ z * (s : ℝ) ^ (2 * x) = (1 + z) / (1 + z * a) := by
        dsimp only [φ]
        rw [eq_div_iff h1za_pos.ne']
        calc (1 - z * a / (1 + z * a) + z * a / (1 + z * a) * (s : ℝ) ^ (2 * x)) * (1 + z * a)
            = 1 + z * (a * (s : ℝ) ^ (2 * x)) := by field_simp [h1za_pos.ne']; ring
          _ = 1 + z := by rw [hprod_s, mul_one]
      have hv_id : φ z * (s : ℝ) ^ (2 * x) / (1 - φ z + φ z * (s : ℝ) ^ (2 * x)) =
          z / (1 + z) := by
        rw [hden_id]
        dsimp only [φ]
        rw [eq_div_iff h1z.ne']
        calc z * a / (1 + z * a) * (s : ℝ) ^ (2 * x) / ((1 + z) / (1 + z * a)) * (1 + z)
            = z * (a * (s : ℝ) ^ (2 * x)) := by field_simp [h1za_pos.ne', h1z.ne']
          _ = z := by rw [hprod_s, mul_one]
      have hv_sub_id :
          φ z * (s : ℝ) ^ (2 * x) / (1 - φ z + φ z * (s : ℝ) ^ (2 * x)) - φ z =
          z * (1 - a) / ((1 + z) * (1 + z * a)) := by
        rw [hv_id]
        dsimp only [φ]
        field_simp [h1z.ne', h1za_pos.ne']
        ring
      have h1_v_id :
          1 - φ z * (s : ℝ) ^ (2 * x) / (1 - φ z + φ z * (s : ℝ) ^ (2 * x)) =
          1 / (1 + z) := by
        rw [hv_id]
        field_simp [h1z.ne']
        ring
      have hjac_id :
          2 * Real.log s * φ z * (1 - φ z) * (s : ℝ) ^ (2 * x) /
            (1 - φ z + φ z * (s : ℝ) ^ (2 * x)) ^ 2 =
          2 * Real.log s * z / (1 + z) ^ 2 := by
        rw [hden_id, h1_phi]
        dsimp only [φ]
        rw [eq_div_iff (pow_ne_zero 2 h1z.ne')]
        calc 2 * Real.log s * (z * a / (1 + z * a)) * (1 / (1 + z * a)) * (s : ℝ) ^ (2 * x) /
              ((1 + z) / (1 + z * a)) ^ 2 * (1 + z) ^ 2
            = 2 * Real.log s * z * (a * (s : ℝ) ^ (2 * x)) := by
              field_simp [h1za_pos.ne', h1z.ne']
          _ = 2 * Real.log s * z := by rw [hprod_s, mul_one]
      rw [bivariateOrderStatPDF_def, hjac_id, hv_sub_id, h1_v_id]
      dsimp only [φ]
      rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow]
      have hpow_z : z ^ (i - 1) * z ^ (i * (s - 1) - 1) * z = z ^ (i * s - 1) := by
        have h1 : i - 1 + (i * (s - 1) - 1) + 1 = i * s - 1 := by
          have : i * (s - 1) + i = i * s := by
            calc i * (s - 1) + i = i * (s - 1 + 1) := by ring
              _ = i * s := by rw [Nat.sub_add_cancel (by omega)]
          have his : 1 ≤ i * s := Nat.mul_pos hi (by omega)
          have his1 : 1 ≤ i * (s - 1) := Nat.mul_pos hi (by omega)
          omega
        calc z ^ (i - 1) * z ^ (i * (s - 1) - 1) * z
            = z ^ (i - 1 + (i * (s - 1) - 1) + 1) := by rw [pow_add, pow_add, pow_one]
          _ = z ^ (i * s - 1) := by rw [h1]
      have hpow_1z : (1 + z) ^ 2 * (1 + z) ^ (i * (s - 1) - 1) * (1 + z) ^ (i - 1) =
          (1 + z) ^ (i * s) := by
        have h1 : 2 + (i * (s - 1) - 1) + (i - 1) = i * s := by
          have : i * (s - 1) + i = i * s := by
            calc i * (s - 1) + i = i * (s - 1 + 1) := by ring
              _ = i * s := by rw [Nat.sub_add_cancel (by omega)]
          have his1 : 1 ≤ i * (s - 1) := Nat.mul_pos hi (by omega)
          omega
        calc (1 + z) ^ 2 * (1 + z) ^ (i * (s - 1) - 1) * (1 + z) ^ (i - 1)
            = (1 + z) ^ (2 + (i * (s - 1) - 1) + (i - 1)) := by rw [pow_add, pow_add]
          _ = (1 + z) ^ (i * s) := by rw [h1]
      have hpow_1za : (1 + z * a) ^ 2 * (1 + z * a) ^ (i - 1) *
          (1 + z * a) ^ (i * (s - 1) - 1) = (1 + z * a) ^ (i * s) := by
        have h1 : 2 + (i - 1) + (i * (s - 1) - 1) = i * s := by
          have : i * (s - 1) + i = i * s := by
            calc i * (s - 1) + i = i * (s - 1 + 1) := by ring
              _ = i * s := by rw [Nat.sub_add_cancel (by omega)]
          have his1 : 1 ≤ i * (s - 1) := Nat.mul_pos hi (by omega)
          omega
        calc (1 + z * a) ^ 2 * (1 + z * a) ^ (i - 1) * (1 + z * a) ^ (i * (s - 1) - 1)
            = (1 + z * a) ^ (2 + (i - 1) + (i * (s - 1) - 1)) := by rw [pow_add, pow_add]
          _ = (1 + z * a) ^ (i * s) := by rw [h1]
      have hpow_a : a * a ^ (i - 1) = (s : ℝ) ^ (-(2 * (i : ℝ) * x)) := by
        dsimp only [a]
        rw [← Real.rpow_natCast ((s : ℝ) ^ (-(2 * x))), ← Real.rpow_mul hs_pos.le,
          ← Real.rpow_add hs_pos]
        congr 1
        rw [Nat.cast_sub hi, Nat.cast_one]
        ring
      have h1z_ne : (1 + z) ≠ 0 := h1z.ne'
      have h1za_ne : (1 + z * a) ≠ 0 := h1za_pos.ne'
      have halg :
          (a / (1 + z * a) ^ 2) *
            (2 * Real.log s * z / (1 + z) ^ 2 *
              (((sampleSize i s).factorial : ℝ) /
                ((((i - 1).factorial : ℝ) ^ 2) * ((i * (s - 1) - 1).factorial : ℝ)) *
                (z ^ (i - 1) * a ^ (i - 1) / (1 + z * a) ^ (i - 1)) *
                (z ^ (i * (s - 1) - 1) * (1 - a) ^ (i * (s - 1) - 1) /
                  ((1 + z) ^ (i * (s - 1) - 1) * (1 + z * a) ^ (i * (s - 1) - 1))) *
                (1 ^ (i - 1) / (1 + z) ^ (i - 1)))) =
          2 * Real.log s *
            (((sampleSize i s).factorial : ℝ) /
              ((((i - 1).factorial : ℝ) ^ 2) * ((i * (s - 1) - 1).factorial : ℝ))) *
            (a * a ^ (i - 1)) *
            (1 - a) ^ (i * (s - 1) - 1) *
            ((z ^ (i - 1) * z ^ (i * (s - 1) - 1) * z) /
              (((1 + z) ^ 2 * (1 + z) ^ (i * (s - 1) - 1) * (1 + z) ^ (i - 1)) *
                ((1 + z * a) ^ 2 * (1 + z * a) ^ (i - 1) *
                  (1 + z * a) ^ (i * (s - 1) - 1)))) := by
        field_simp [h1z_ne, h1za_ne]
        ring
      rw [halg, hpow_z, hpow_1z, hpow_1za, hpow_a]
    rw [hsub_u, logLogisticScaledStatPDF_def, ite_eq_right (not_le.mpr hx0)]
    let c : ℝ := 2 * Real.log s *
      (((sampleSize i s).factorial : ℝ) /
        ((((i - 1).factorial : ℝ) ^ 2) * ((i * (s - 1) - 1).factorial : ℝ))) *
      (s : ℝ) ^ (-(2 * (i : ℝ) * x)) *
      (1 - (s : ℝ) ^ (-(2 * x))) ^ (i * (s - 1) - 1)
    have hc_nonneg : 0 ≤ c := by
      have : 0 ≤ 1 - (s : ℝ) ^ (-(2 * x)) := by linarith
      dsimp only [c]; positivity
    have hfactor :
        (∫⁻ z in Ioi (0 : ℝ),
          ENNReal.ofReal (c * (z ^ (i * s - 1) /
            ((1 + z) ^ (i * s) * (1 + z * (s : ℝ) ^ (-(2 * x))) ^ (i * s)))) ∂volume) =
        ENNReal.ofReal c *
          ∫⁻ z in Ioi (0 : ℝ),
            ENNReal.ofReal (z ^ (i * s - 1) /
              ((1 + z) ^ (i * s) * (1 + z * (s : ℝ) ^ (-(2 * x))) ^ (i * s))) ∂volume := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      have hpos : 0 ≤ z ^ (i * s - 1) /
          ((1 + z) ^ (i * s) * (1 + z * (s : ℝ) ^ (-(2 * x))) ^ (i * s)) := by
        have hz0 : 0 < z := hz
        positivity
      exact ENNReal.ofReal_mul hc_nonneg
    rw [hfactor, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [ENNReal.ofReal_mul hc_nonneg]
    · have hint_dom : IntegrableOn (fun z : ℝ ↦ (s : ℝ) ^ (2 * x * (i : ℝ) * (s : ℝ)) *
          (1 + z) ^ (-2 : ℝ)) (Set.Ioi (0 : ℝ)) := by
        refine Integrable.const_mul ?_ _
        have hmp := (measurePreserving_add_left volume (1 : ℝ)).integrableOn_comp_preimage
          (MeasurableEquiv.addLeft (1 : ℝ)).measurableEmbedding
          (f := fun t : ℝ ↦ t ^ (-2 : ℝ)) (s := Set.Ioi (1 : ℝ))
        have hpre : (fun z : ℝ ↦ 1 + z) ⁻¹' Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) := by
          ext z; simp
        rw [hpre] at hmp
        exact hmp.mpr (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) zero_lt_one)
      have haes : AEStronglyMeasurable
          (fun z : ℝ ↦ z ^ (i * s - 1) /
            ((1 + z) ^ (i * s) * (1 + z * (s : ℝ) ^ (-(2 * x))) ^ (i * s)))
          (volume.restrict (Set.Ioi (0 : ℝ))) :=
        ((by fun_prop : Measurable fun z : ℝ ↦ z ^ (i * s - 1)).div
          (by fun_prop)).aestronglyMeasurable
      refine hint_dom.mono' haes ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz0 : (0 : ℝ) < z := hz
      have h1z : (0 : ℝ) < 1 + z := by linarith
      have h1zs : (0 : ℝ) < 1 + z * (s : ℝ) ^ (-(2 * x)) := by positivity
      have hnonneg : 0 ≤ z ^ (i * s - 1) /
          ((1 + z) ^ (i * s) * (1 + z * (s : ℝ) ^ (-(2 * x))) ^ (i * s)) := by positivity
      rw [Real.norm_of_nonneg hnonneg]
      have h1 : z ^ (i * s - 1) ≤ (1 + z) ^ (i * s - 1) :=
        pow_le_pow_left₀ hz0.le (by linarith) _
      have h2 : (1 + z) ^ (i * s) = (1 + z) ^ (i * s - 1) * (1 + z) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.mul_pos hi (by omega)), pow_succ]
      have h3 : (1 + z) * (s : ℝ) ^ (-(2 * x)) ≤ 1 + z * (s : ℝ) ^ (-(2 * x)) := by
        nlinarith [hsm2x_lt]
      have h4 : ((1 + z) * (s : ℝ) ^ (-(2 * x))) ^ (i * s) ≤
          (1 + z * (s : ℝ) ^ (-(2 * x))) ^ (i * s) :=
        pow_le_pow_left₀ (by positivity) h3 _
      have h5 : (1 + z) ^ 2 ≤ (1 + z) * (1 + z) ^ (i * s) := by
        rw [sq]
        have his1 : 1 ≤ i * s := Nat.mul_pos hi (by omega)
        have : (1 + z) ^ 1 ≤ (1 + z) ^ (i * s) :=
          pow_le_pow_right₀ (by linarith) his1
        rw [pow_one] at this
        nlinarith
      have h6 : (((s : ℝ) ^ (-(2 * x))) ^ (i * s))⁻¹ =
          (s : ℝ) ^ (2 * x * (i : ℝ) * (s : ℝ)) := by
        rw [← Real.rpow_natCast ((s : ℝ) ^ (-(2 * x))), ← Real.rpow_mul hs_pos.le,
          ← Real.rpow_neg hs_pos.le]
        congr 1
        rw [Nat.cast_mul]; ring
      rw [div_le_iff₀ (by positivity)]
      calc z ^ (i * s - 1)
          ≤ (1 + z) ^ (i * s - 1) := h1
        _ ≤ (s : ℝ) ^ (2 * x * (i : ℝ) * (s : ℝ)) *
              (((1 + z) ^ (-2 : ℝ) * (1 + z) ^ 2) * (1 + z) ^ (i * s - 1)) *
              (((s : ℝ) ^ (-(2 * x))) ^ (i * s)) := by
            rw [Real.rpow_neg h1z.le, Real.rpow_two, inv_mul_cancel₀ (pow_ne_zero 2 h1z.ne'),
              one_mul]
            have hinv_cancel : (s : ℝ) ^ (2 * x * (i : ℝ) * (s : ℝ)) *
                ((s : ℝ) ^ (-(2 * x))) ^ (i * s) = 1 := by
              rw [← h6, inv_mul_cancel₀]
              exact pow_ne_zero _ hsm2x_pos.ne'
            calc (1 + z) ^ (i * s - 1)
                = 1 * (1 + z) ^ (i * s - 1) := (one_mul _).symm
              _ = ((s : ℝ) ^ (2 * x * (i : ℝ) * (s : ℝ)) *
                    ((s : ℝ) ^ (-(2 * x))) ^ (i * s)) * (1 + z) ^ (i * s - 1) := by
                  rw [hinv_cancel]
              _ ≤ (s : ℝ) ^ (2 * x * (i : ℝ) * (s : ℝ)) * (1 + z) ^ (i * s - 1) *
                    ((s : ℝ) ^ (-(2 * x))) ^ (i * s) := le_of_eq (by ring)
        _ ≤ (s : ℝ) ^ (2 * x * (i : ℝ) * (s : ℝ)) * (1 + z) ^ (-2 : ℝ) *
              ((1 + z) ^ (i * s) * (1 + z * (s : ℝ) ^ (-(2 * x))) ^ (i * s)) := by
            have hstep_a : (1 + z) ^ 2 * (1 + z) ^ (i * s - 1) ≤
                (1 + z) ^ (i * s) * (1 + z) ^ (i * s) := by
              calc (1 + z) ^ 2 * (1 + z) ^ (i * s - 1)
                  ≤ ((1 + z) * (1 + z) ^ (i * s)) * (1 + z) ^ (i * s - 1) :=
                    mul_le_mul_of_nonneg_right h5 (pow_nonneg h1z.le _)
                _ = (1 + z) ^ (i * s) * ((1 + z) ^ (i * s - 1) * (1 + z)) := by ring
                _ = (1 + z) ^ (i * s) * (1 + z) ^ (i * s) := by rw [← h2]
            have hstep_b : (1 + z) ^ (i * s) * ((s : ℝ) ^ (-(2 * x))) ^ (i * s) ≤
                (1 + z * (s : ℝ) ^ (-(2 * x))) ^ (i * s) := by
              rw [← mul_pow]; exact h4
            have hnonneg_pref : 0 ≤ (s : ℝ) ^ (2 * x * (i : ℝ) * (s : ℝ)) * (1 + z) ^ (-2 : ℝ) :=
              by positivity
            calc (s : ℝ) ^ (2 * x * (i : ℝ) * (s : ℝ)) *
                  (((1 + z) ^ (-2 : ℝ) * (1 + z) ^ 2) * (1 + z) ^ (i * s - 1)) *
                  (((s : ℝ) ^ (-(2 * x))) ^ (i * s))
                = ((s : ℝ) ^ (2 * x * (i : ℝ) * (s : ℝ)) * (1 + z) ^ (-2 : ℝ)) *
                    ((1 + z) ^ 2 * (1 + z) ^ (i * s - 1)) *
                    (((s : ℝ) ^ (-(2 * x))) ^ (i * s)) := by ring
              _ ≤ ((s : ℝ) ^ (2 * x * (i : ℝ) * (s : ℝ)) * (1 + z) ^ (-2 : ℝ)) *
                    ((1 + z) ^ (i * s) * (1 + z) ^ (i * s)) *
                    (((s : ℝ) ^ (-(2 * x))) ^ (i * s)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hstep_a hnonneg_pref) (by positivity)
              _ = ((s : ℝ) ^ (2 * x * (i : ℝ) * (s : ℝ)) * (1 + z) ^ (-2 : ℝ)) *
                    ((1 + z) ^ (i * s) *
                      ((1 + z) ^ (i * s) * ((s : ℝ) ^ (-(2 * x))) ^ (i * s))) := by ring
              _ ≤ ((s : ℝ) ^ (2 * x * (i : ℝ) * (s : ℝ)) * (1 + z) ^ (-2 : ℝ)) *
                    ((1 + z) ^ (i * s) * (1 + z * (s : ℝ) ^ (-(2 * x))) ^ (i * s)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hstep_b (by positivity)) hnonneg_pref
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      have hz0 : 0 < z := hz
      positivity
  rw [setLIntegral_congr_fun measurableSet_Ioi houter_x,
    ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hA]
  congr 1 with x
  by_cases hx : x ∈ Set.Ioi (0 : ℝ)
  · rw [indicator_of_mem hx]
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA, indicator_of_mem hxA, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hxA, indicator_of_notMem hxA, mul_zero]
  · rw [indicator_of_notMem hx]
    have hle : x ≤ 0 := not_lt.mp hx
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA, logLogisticScaledStatPDF_def, ite_eq_left hle, ENNReal.ofReal_zero]
    · rw [indicator_of_notMem hxA]

end Theorem1

end Papers.arxiv_2007_14842
