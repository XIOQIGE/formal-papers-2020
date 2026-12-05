module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Xin Dong, "Boundary asymptotics of
   the relative Bergman kernel metric for curves", arXiv:2005.11826v3,
   https://arxiv.org/abs/2005.11826, DOI: https://doi.org/10.1007/s00526-022-02347-9. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HyperellipticPeriod.RiemannBilinear
public import Papers.arxiv_2005_11826.AsymptoticEngine
public import Papers.arxiv_2005_11826.Basic
public import Papers.arxiv_2005_11826.CuspIIPeriodA

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cusp II Degeneration: $B$-Period Asymptotics (Repaired Lemmas 8.2 & 7.3)

This module proves all $B$-period asymptotics for the Cusp II family
$y^2 = x (x - \lambda^2)(x - \lambda) \prod_{k=0}^{2g-3} (x - a_k)$ as $\lambda \to 0$ along
`𝓝[≠] (0 : ℂ)`, corresponding to Lemmas 8.2 and 7.3 of Robert Xin Dong, *"Boundary asymptotics of
the relative Bergman kernel metric for curves"* (`arXiv:2005.11826v3`).

## Main results

- `cuspII_periodB_zero_zero_mul_const_isBigO`: `B_{0,0}(λ) * C₀(λ) - 2 * log ‖λ‖ = O(1)`.
- `cuspII_periodB_div_periodA_zero_zero_isBigO`:
  `B_{0,0}(λ) / A_{0,0}(λ) - (-I / π) * log ‖λ‖ = O(1)`.
- `cuspII_periodB_succ_zero_mul_const_isBigO`, `cuspII_periodB_succ_zero_ratio_tendsto`,
  `cuspII_periodB_succ_zero_norm_tendsto`, `cuspII_periodB_succ_zero_isBigO`,
  `cuspII_periodB_succ_zero_isBigO_half`: exact repaired asymptotics for `B_{i.succ, 0}(λ)` with
  the true Euler Beta integral factor `cuspIIBeta i.val` (`2` for `i = 0`, `4 / 3` for `i = 1`,
  repairing the missing factor in Lemmas 7.3 and 8.2).
- `cuspII_periodB_zero_succ_isBigO`, `cuspII_periodB_succ_succ_isBigO`: `O(‖λ‖)` convergence of
  outer $B$-period columns to `cuspIIB0Col a m` and `B_0 i m`.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators Interval Real

noncomputable section

namespace Papers.arxiv_2005_11826

/-! ### 1. Elementary bounds along the inner odd spiral segment `λ² → λ` -/

section InnerSegHelpers

private lemma cpow_half_one_sub_ne_zero {w : ℂ} (hw : ‖w‖ < 1) :
    (1 - w) ^ ((1 : ℂ) / 2) ≠ 0 := by
  intro h0
  have hsq := cuspII_cpow_half_sq (1 - w)
  rw [h0, zero_pow two_ne_zero] at hsq
  have : ‖w‖ = 1 := by
    rw [show w = 1 from (sub_eq_zero.mp hsq.symm).symm, norm_one]
  linarith

private lemma norm_one_sub_cpow_neg_half_sub_one_le_mul {w : ℂ} (hw : ‖w‖ < 1) :
    ‖(1 - w) ^ (-(1 / 2 : ℂ)) - 1‖ ≤ 4 * ‖w‖ / Real.sqrt (1 - ‖w‖) := by
  have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr hw
  have hsq_pos : 0 < Real.sqrt (1 - ‖w‖) := Real.sqrt_pos.mpr h1w
  have hsq_le : Real.sqrt (1 - ‖w‖) ≤ 1 :=
    (Real.sqrt_le_sqrt (by linarith [norm_nonneg w])).trans_eq Real.sqrt_one
  rcases le_or_gt ‖w‖ (1 / 2) with hhalf | hhalf
  · exact (norm_cpow_neg_half_sub_one_le hhalf).trans
      ((le_div_iff₀ hsq_pos).mpr (by nlinarith [norm_nonneg w]))
  · exact (cuspII_norm_one_sub_cpow_neg_half_sub_one_le hw).trans <| by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hsq_pos.le)

private lemma ae_Ioo_uIoc : ∀ᵐ t ∂volume.restrict (Ι (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht hIoc
  exact ⟨hIoc.1, lt_of_le_of_ne hIoc.2 ht⟩

private lemma ae_Ioo_Icc : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)),
    compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht0 ht1 hIcc
  exact ⟨lt_of_le_of_ne hIcc.1 (Ne.symm ht0), lt_of_le_of_ne hIcc.2 ht1⟩

private lemma intervalIntegrable_rpow_neg_half :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 1 ∧
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) volume 0 1 ∧
    (∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ))) = 2 ∧
    (∫ t in (0 : ℝ)..1, (1 - t) ^ (-(1 / 2 : ℝ))) = 2 := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    (by simpa using h1.comp_sub_left 1 :
      IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) volume 1 0).symm
  have hv1 : (∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ))) = 2 := by
    rw [integral_rpow (Or.inl (by norm_num))]; norm_num
  have hv2 : (∫ t in (0 : ℝ)..1, (1 - t) ^ (-(1 / 2 : ℝ))) = 2 := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) 1
      (a := 0) (b := 1)
    simp only [sub_zero, sub_self] at hcomp; rw [hcomp, hv1]
  exact ⟨h1, h2, hv1, hv2⟩

private lemma innerSeg_norm {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) (lam : ℂ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨1, by omega⟩ t‖ =
      (1 - t) * ‖lam‖ ^ 2 + t * ‖lam‖ := by
  rw [Hyperelliptic.norm_spiralSeg_eq _ _ ht]
  change (1 - t) * ‖cuspIIRoots a lam ⟨1, by omega⟩‖ +
      t * ‖cuspIIRoots a lam ⟨2, by omega⟩‖ = _
  rw [cuspIIRoots_one (by omega : 1 ≤ g), cuspIIRoots_two (by omega : 1 ≤ g), norm_pow]

private lemma innerSeg_norm_bounds {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) {lam : ℂ}
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖lam‖ ^ 2 < ‖Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨1, by omega⟩ t‖ ∧
      ‖Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨1, by omega⟩ t‖ < ‖lam‖ := by
  rw [innerSeg_norm hg a lam (Ioo_subset_Icc_self ht)]
  have hlt : ‖lam‖ ^ 2 < ‖lam‖ := by nlinarith
  exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

private lemma innerSeg_inv_spiralSqrt_eq {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    {lam : ℂ} (hord : Hyperelliptic.IsOrderedModuli (cuspIIRoots a lam))
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) (hC₀_ne : cuspIILeadingConst hg a lam ≠ 0)
    (ha_lt : ∀ k : Fin (2 * g - 2), ‖lam‖ < ‖a k‖) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let γ := Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨1, by omega⟩ t
    cuspIILeadingConst hg a lam / Hyperelliptic.spiralSqrt 1 (cuspIIRoots a lam) γ =
      γ⁻¹ * (1 - lam ^ 2 / γ) ^ (-(1 / 2 : ℂ)) * (1 - γ / lam) ^ (-(1 / 2 : ℂ)) *
        ∏ k : Fin (2 * g - 2), (1 - γ / a k) ^ (-(1 / 2 : ℂ)) := by
  intro γ
  have hnb := innerSeg_norm_bounds hg a hlam0 hlam1 ht
  have hγ_ne : γ ≠ 0 := norm_pos_iff.mp ((sq_pos_of_pos hlam0).trans hnb.1)
  have hfac := spiralSqrt_cuspIIRoots_inner hg hord hnb.1 hnb.2
  have hsq1 : (1 - lam ^ 2 / γ) ^ ((1 : ℂ) / 2) ≠ 0 :=
    cpow_half_one_sub_ne_zero (by
      rw [norm_div, norm_pow, div_lt_one ((sq_pos_of_pos hlam0).trans hnb.1)]; exact hnb.1)
  have hsq2 : (1 - γ / lam) ^ ((1 : ℂ) / 2) ≠ 0 :=
    cpow_half_one_sub_ne_zero (by rw [norm_div, div_lt_one hlam0]; exact hnb.2)
  have hsqP : (∏ k : Fin (2 * g - 2), (1 - γ / a k) ^ ((1 : ℂ) / 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ cpow_half_one_sub_ne_zero (by
      rw [norm_div, div_lt_one (hlam0.trans (ha_lt k))]; exact hnb.2.trans (ha_lt k))
  dsimp only [γ] at hγ_ne hsq1 hsq2 hsqP ⊢
  rw [hfac]
  simp only [cuspII_cpow_neg_half_eq_inv, Finset.prod_inv_distrib]
  field_simp [hC₀_ne, hγ_ne, hsq1, hsq2, hsqP]

private lemma innerSeg_rho_pos {r t : ℝ} (hr0 : 0 < r) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (1 - t) * r ^ 2 + t * r := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [pow_pos hr0 2]
  · have : 0 ≤ (1 - t) * r ^ 2 := mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _)
    linarith [mul_pos ht0 hr0]

private lemma inv_sqrt_one_sub_le_two_rpow {r t x : ℝ} (hr12 : r < 1 / 2)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hx : 1 - x = (1 - t) * (1 - r)) :
    (Real.sqrt (1 - x))⁻¹ ≤ 2 * (1 - t) ^ (-(1 / 2 : ℝ)) := by
  have hsq : (1 / 2 : ℝ) * Real.sqrt (1 - t) ≤ Real.sqrt (1 - x) := by
    calc (1 / 2 : ℝ) * Real.sqrt (1 - t) = Real.sqrt ((1 / 4 : ℝ) * (1 - t)) := by
          rw [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (1 - x) := Real.sqrt_le_sqrt (by rw [hx]; nlinarith only [hr12, ht.2])
  rw [Real.rpow_neg (sub_nonneg.mpr ht.2.le), ← Real.sqrt_eq_rpow]
  exact (inv_anti₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr ht.2))) hsq).trans_eq
    (by rw [mul_inv]; norm_num)

private lemma inv_sqrt_one_sub_le_two_of_le_half {r t x : ℝ} (hr18 : r < 1 / 8)
    (hth : t ≤ 1 / 2) (hx : 1 - x = (1 - t) * (1 - r)) :
    (Real.sqrt (1 - x))⁻¹ ≤ 2 := by
  have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (1 - x) := by
    calc (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (1 - x) := Real.sqrt_le_sqrt (by rw [hx]; nlinarith only [hr18, hth])
  exact (inv_anti₀ (by norm_num) hsq).trans_eq (by norm_num)

private lemma innerSeg_logDeriv {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) {lam : ℂ}
    (hlam0 : 0 < ‖lam‖) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨1, by omega⟩ t /
        Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨1, by omega⟩ t =
      (((‖lam‖ - ‖lam‖ ^ 2 : ℝ) : ℂ) /
        ((((1 - t) * ‖lam‖ ^ 2 + t * ‖lam‖ : ℝ) : ℂ))) +
      Complex.I * ((Complex.arg lam - Complex.arg (lam ^ 2) : ℝ) : ℂ) := by
  set r := cuspIIRoots a lam
  have hr1 : r (⟨1, by omega⟩ : Fin (2 * g)).castSucc = lam ^ 2 :=
    cuspIIRoots_one (by omega : 1 ≤ g) a lam
  have hr2 : r (⟨1, by omega⟩ : Fin (2 * g)).succ = lam :=
    cuspIIRoots_two (by omega : 1 ≤ g) a lam
  have harg1 : Hyperelliptic.spiralArg r (⟨1, by omega⟩ : Fin (2 * g)).castSucc =
      Complex.arg (lam ^ 2) := by
    rw [Hyperelliptic.spiralArg_def, ite_eq_right_iff.mpr (by intro h; simp at h), hr1]
  have harg2 : Hyperelliptic.spiralArg r (⟨1, by omega⟩ : Fin (2 * g)).succ =
      Complex.arg lam := by
    rw [Hyperelliptic.spiralArg_def, ite_eq_right_iff.mpr (by intro h; simp at h), hr2]
  rw [Hyperelliptic.spiralSegDeriv_def, Hyperelliptic.spiralSeg_def, hr1, hr2, harg1, harg2,
    norm_pow]
  set ρc : ℂ := (((1 - t) * ‖lam‖ ^ 2 + t * ‖lam‖ : ℝ) : ℂ)
  have hρ_ne : ρc ≠ 0 := Complex.ofReal_ne_zero.mpr (innerSeg_rho_pos hlam0 ht).ne'
  set E := Complex.exp (Complex.I *
    (((1 - t) * Complex.arg (lam ^ 2) + t * Complex.arg lam : ℝ) : ℂ))
  have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
  field_simp [hρ_ne, hE_ne]

private lemma norm_innerSeg_logDeriv_le {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) {lam : ℂ}
    (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨1, by omega⟩ t /
        Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨1, by omega⟩ t‖ ≤
      (‖lam‖ - ‖lam‖ ^ 2) / ((1 - t) * ‖lam‖ ^ 2 + t * ‖lam‖) + 2 * Real.pi := by
  rw [innerSeg_logDeriv hg a hlam0 ht]
  have hρ_pos := innerSeg_rho_pos hlam0 ht
  have harg : |Complex.arg lam - Complex.arg (lam ^ 2)| ≤ 2 * Real.pi :=
    (abs_sub _ _).trans (by linarith [Complex.abs_arg_le_pi lam, Complex.abs_arg_le_pi (lam ^ 2)])
  calc _ ≤ ‖((‖lam‖ - ‖lam‖ ^ 2 : ℝ) : ℂ) / ((((1 - t) * ‖lam‖ ^ 2 + t * ‖lam‖ : ℝ) : ℂ))‖ +
          ‖Complex.I * ((Complex.arg lam - Complex.arg (lam ^ 2) : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = (‖lam‖ - ‖lam‖ ^ 2) / ((1 - t) * ‖lam‖ ^ 2 + t * ‖lam‖) +
          |Complex.arg lam - Complex.arg (lam ^ 2)| := by
          rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by nlinarith : 0 ≤ ‖lam‖ - ‖lam‖ ^ 2), abs_of_pos hρ_pos, norm_mul,
            Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := by linarith

private lemma norm_innerSegDeriv_div_lam_le {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    {lam : ℂ} (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨1, by omega⟩ t / lam‖ ≤
      1 + 2 * Real.pi := by
  set ρ := (1 - t) * ‖lam‖ ^ 2 + t * ‖lam‖
  have hρ_pos : 0 < ρ := innerSeg_rho_pos hlam0 ht
  have hγ_ne : Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨1, by omega⟩ t ≠ 0 := by
    rw [← norm_pos_iff, innerSeg_norm hg a lam ht]; exact hρ_pos
  have hfac : Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨1, by omega⟩ t / lam =
      (Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨1, by omega⟩ t /
        Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨1, by omega⟩ t) *
        (Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨1, by omega⟩ t / lam) := by
    field_simp [hγ_ne]
  have hρ_le : ρ ≤ ‖lam‖ := by
    have : ‖lam‖ ^ 2 ≤ ‖lam‖ := by nlinarith
    dsimp only [ρ]; nlinarith [ht.1, ht.2]
  rw [hfac, norm_mul, norm_div _ lam, innerSeg_norm hg a lam ht]
  calc _ ≤ ((‖lam‖ - ‖lam‖ ^ 2) / ρ + 2 * Real.pi) * (ρ / ‖lam‖) :=
        mul_le_mul_of_nonneg_right (norm_innerSeg_logDeriv_le hg a hlam0 hlam1 ht)
          (div_nonneg hρ_pos.le hlam0.le)
    _ = (1 - ‖lam‖) + 2 * Real.pi * (ρ / ‖lam‖) := by field_simp [hρ_pos.ne', hlam0.ne']
    _ ≤ 1 + 2 * Real.pi := by nlinarith [Real.pi_pos, (div_le_one hlam0).mpr hρ_le]

private lemma integral_innerSeg_logDeriv_bound {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    {lam : ℂ} (hlam0 : 0 < ‖lam‖) :
    ‖(-2 : ℂ) * (∫ t in (0 : ℝ)..1,
        Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨1, by omega⟩ t /
          Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨1, by omega⟩ t) -
        ((2 * Real.log ‖lam‖ : ℝ) : ℂ)‖ ≤ 4 * Real.pi := by
  let ρ : ℝ → ℝ := fun t ↦ (1 - t) * ‖lam‖ ^ 2 + t * ‖lam‖
  have hρ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ρ t := fun t ht ↦ innerSeg_rho_pos hlam0 ht
  have hcongr : (∫ t in (0 : ℝ)..1,
      Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨1, by omega⟩ t /
        Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨1, by omega⟩ t) =
      ∫ t in (0 : ℝ)..1, (((‖lam‖ - ‖lam‖ ^ 2 : ℝ) : ℂ) / ((ρ t : ℝ) : ℂ) +
        Complex.I * ((Complex.arg lam - Complex.arg (lam ^ 2) : ℝ) : ℂ)) :=
    intervalIntegral.integral_congr fun t ht ↦
      innerSeg_logDeriv hg a hlam0 (Set.uIcc_of_le (zero_le_one (α := ℝ)) ▸ ht)
  have hcont1 : ContinuousOn (fun t : ℝ ↦ ((‖lam‖ - ‖lam‖ ^ 2 : ℝ) : ℂ) / ((ρ t : ℝ) : ℂ))
      (uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.div (Complex.continuous_ofReal.comp_continuousOn (by fun_prop))
      fun t ht ↦ Complex.ofReal_ne_zero.mpr (hρ_pos t ht).ne'
  have hreal_int : (∫ t in (0 : ℝ)..1, (‖lam‖ - ‖lam‖ ^ 2) / ρ t) = -Real.log ‖lam‖ := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.log (ρ s)) ((‖lam‖ - ‖lam‖ ^ 2) / ρ t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const (‖lam‖ ^ 2)
      exact ((h1.fun_add ((hasDerivAt_id t).mul_const ‖lam‖)).congr_deriv (by ring)).log
        (hρ_pos t ht).ne'
    have hint_r : IntervalIntegrable (fun t : ℝ ↦ (‖lam‖ - ‖lam‖ ^ 2) / ρ t) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le zero_le_one]
        exact continuousOn_const.div (by fun_prop) fun t ht ↦ (hρ_pos t ht).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_r]
    simp only [ρ, sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero, Real.log_pow]
    push_cast; ring
  have hcx_int : (∫ t in (0 : ℝ)..1, ((‖lam‖ - ‖lam‖ ^ 2 : ℝ) : ℂ) / ((ρ t : ℝ) : ℂ)) =
      (-(Real.log ‖lam‖) : ℂ) := by
    rw [show (fun t : ℝ ↦ ((‖lam‖ - ‖lam‖ ^ 2 : ℝ) : ℂ) / ((ρ t : ℝ) : ℂ)) =
        fun t : ℝ ↦ (((‖lam‖ - ‖lam‖ ^ 2) / ρ t : ℝ) : ℂ) from
      funext fun _ ↦ (Complex.ofReal_div _ _).symm,
      intervalIntegral.integral_ofReal, hreal_int, Complex.ofReal_neg]
  rw [hcongr, intervalIntegral.integral_add hcont1.intervalIntegrable intervalIntegrable_const,
    hcx_int, intervalIntegral.integral_const, sub_zero, one_smul]
  have hsimp : (-2 : ℂ) * (-(Real.log ‖lam‖ : ℂ) +
      Complex.I * ((Complex.arg lam - Complex.arg (lam ^ 2) : ℝ) : ℂ)) -
      ((2 * Real.log ‖lam‖ : ℝ) : ℂ) =
      (-2 : ℂ) * Complex.I * ((Complex.arg lam - Complex.arg (lam ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  rw [hsimp, norm_mul, norm_mul, norm_neg, norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  have harg : |Complex.arg lam - Complex.arg (lam ^ 2)| ≤ 2 * Real.pi :=
    (abs_sub _ _).trans (by linarith [Complex.abs_arg_le_pi lam, Complex.abs_arg_le_pi (lam ^ 2)])
  linarith

private lemma integral_inner_sqrt_deriv_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let ρ : ℝ → ℝ := fun t ↦ (1 - t) * r ^ 2 + t * r
    IntervalIntegrable (fun t : ℝ ↦
      (r ^ 2 * (r - r ^ 2)) / (ρ t ^ 2 * Real.sqrt (1 - r ^ 2 / ρ t))) volume 0 1 ∧
    (∫ t in (0 : ℝ)..1,
      (r ^ 2 * (r - r ^ 2)) / (ρ t ^ 2 * Real.sqrt (1 - r ^ 2 / ρ t))) ≤ 2 := by
  intro ρ
  let f : ℝ → ℝ := fun t ↦ (r ^ 2 * (r - r ^ 2)) / (ρ t ^ 2 * Real.sqrt (1 - r ^ 2 / ρ t))
  let h : ℝ → ℝ := fun t ↦ 2 * Real.sqrt (1 - r ^ 2 / ρ t)
  have hr_sq : r ^ 2 < r := by nlinarith only [hr0, hr1]
  have hρ_pos : ∀ t ∈ Icc (0 : ℝ) 1, r ^ 2 ≤ ρ t := fun t ht ↦ by
    dsimp only [ρ]; nlinarith only [hr_sq, ht.1]
  have hρ_gt0 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ρ t := fun t ht ↦
    lt_of_lt_of_le (sq_pos_of_pos hr0) (hρ_pos t (Ioo_subset_Icc_self ht))
  have h1m : ∀ t ∈ Icc (0 : ℝ) 1, 1 - r ^ 2 / ρ t = t * (r - r ^ 2) / ρ t := fun t ht ↦ by
    have hpos : 0 < ρ t := lt_of_lt_of_le (sq_pos_of_pos hr0) (hρ_pos t ht)
    field_simp [hpos.ne']; dsimp only [ρ]; ring
  have hint : IntervalIntegrable f volume 0 1 := by
    have hmeas : AEStronglyMeasurable f (volume.restrict (Ι (0 : ℝ) 1)) := by
      have hcont : ContinuousOn f (Ioo 0 1) := by
        refine continuousOn_const.div ((ContinuousOn.pow (by fun_prop) 2).mul
          (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub
            (continuousOn_const.div (by fun_prop) fun t ht ↦ (hρ_gt0 t ht).ne')))) fun t ht ↦ ?_
        have hpos := hρ_gt0 t ht
        have h1pos : 0 < 1 - r ^ 2 / ρ t := by
          rw [h1m t (Ioo_subset_Icc_self ht)]
          exact div_pos (mul_pos ht.1 (by linarith only [hr_sq])) hpos
        exact mul_ne_zero (pow_ne_zero 2 hpos.ne') (Real.sqrt_pos.mpr h1pos).ne'
      rw [show volume.restrict (Ι (0 : ℝ) 1) = volume.restrict (Ioo 0 1) by
        rw [Set.uIoc_of_le zero_le_one]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    refine (intervalIntegrable_rpow_neg_half.1.const_mul ((r * Real.sqrt (1 - r))⁻¹)).mono_fun'
      hmeas ?_
    filter_upwards [ae_Ioo_uIoc] with t ht
    have hpos := hρ_gt0 t ht
    have hρ_le : ρ t ≤ r := by dsimp only [ρ]; nlinarith only [hr_sq, ht.2]
    have h1ge : t * (1 - r) ≤ 1 - r ^ 2 / ρ t := by
      rw [h1m t (Ioo_subset_Icc_self ht), le_div_iff₀ hpos]
      have hmul := mul_le_mul_of_nonneg_left hρ_le (mul_nonneg ht.1.le (sub_nonneg.mpr hr1.le))
      linarith only [hmul]
    have hsq_pos : 0 < Real.sqrt (t * (1 - r)) := Real.sqrt_pos.mpr (mul_pos ht.1 (sub_pos.mpr hr1))
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
      (mul_nonneg (sq_nonneg r) (by linarith only [hr_sq]))
      (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)))]
    have hden_ge : r ^ 4 * Real.sqrt (t * (1 - r)) ≤ ρ t ^ 2 * Real.sqrt (1 - r ^ 2 / ρ t) :=
      mul_le_mul (by nlinarith only [hr0, hρ_pos t (Ioo_subset_Icc_self ht)])
        (Real.sqrt_le_sqrt h1ge) hsq_pos.le (sq_nonneg _)
    calc f t ≤ (r ^ 2 * r) / (r ^ 4 * Real.sqrt (t * (1 - r))) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by nlinarith only [hr0])
            (sq_nonneg r)) (mul_pos (pow_pos hr0 4) hsq_pos) hden_ge
      _ = (r * Real.sqrt (1 - r))⁻¹ * t ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul ht.1.le]
          have hs1r : 0 < Real.sqrt (1 - r) := Real.sqrt_pos.mpr (sub_pos.mpr hr1)
          have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
          field_simp [hr0.ne', hs1r.ne', hst.ne']
  have hcont : ContinuousOn h (Icc 0 1) :=
    continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.sub (continuousOn_const.div (by fun_prop) fun t ht ↦
        (lt_of_lt_of_le (sq_pos_of_pos hr0) (hρ_pos t ht)).ne')))
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (f t) t := fun t ht ↦ by
    have hpos : 0 < ρ t := lt_of_lt_of_le (sq_pos_of_pos hr0) (hρ_pos t (Ioo_subset_Icc_self ht))
    have h1pos : 0 < 1 - r ^ 2 / ρ t := by
      rw [h1m t (Ioo_subset_Icc_self ht)]
      exact div_pos (mul_pos ht.1 (by linarith only [hr_sq])) hpos
    have hρd : HasDerivAt ρ (r - r ^ 2) t :=
      ((((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const (r ^ 2)).fun_add
        ((hasDerivAt_id t).mul_const r)).congr_deriv (by ring)
    have hquot : HasDerivAt (fun s : ℝ ↦ 1 - r ^ 2 / ρ s) (r ^ 2 * (r - r ^ 2) / ρ t ^ 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub
        ((hasDerivAt_const t (r ^ 2)).fun_div hρd hpos.ne')).congr_deriv
        (by field_simp [hpos.ne']; ring)
    refine (((Real.hasDerivAt_sqrt h1pos.ne').comp t hquot).const_mul 2).congr_deriv ?_
    have hsq_ne : Real.sqrt (1 - r ^ 2 / ρ t) ≠ 0 := (Real.sqrt_pos.mpr h1pos).ne'
    dsimp only [f]; field_simp [hpos.ne', hsq_ne]
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  have h0 : h 0 = 0 := by simp [h, ρ, div_self (pow_ne_zero 2 hr0.ne')]
  have h1 : h 1 = 2 * Real.sqrt (1 - r) := by
    simp only [h, ρ, sub_self, zero_mul, one_mul, zero_add]; congr 2; field_simp [hr0.ne']
  rw [h0, h1, sub_zero]
  have hle1 : Real.sqrt (1 - r) ≤ 1 := (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
  linarith

end InnerSegHelpers

/-! ### 2. Entry `B_{0, 0}(λ)` and logarithmic blowup of `B_{0, 0}(λ) / A_{0, 0}(λ)` -/

section PeriodBZeroZero

private lemma cuspII_B00_alg_bound {r t C₁ C₂ : ℝ} (hr0 : 0 < r) (hr18 : r < 1 / 8)
    (hC₂ : 0 < C₂) (ht : t ∈ Ioo (0 : ℝ) 1) {L w₁ w₂ P : ℂ}
    (hL : ‖L‖ ≤ (r - r ^ 2) / ((1 - t) * r ^ 2 + t * r) + 2 * Real.pi)
    (hw₁ : ‖w₁‖ = r ^ 2 / ((1 - t) * r ^ 2 + t * r))
    (hw₂ : ‖w₂‖ = ((1 - t) * r ^ 2 + t * r) / r)
    (hP1 : ‖P‖ ≤ C₁) (hP2 : ‖P - 1‖ ≤ C₂ * ((1 - t) * r ^ 2 + t * r)) :
    let ρ := (1 - t) * r ^ 2 + t * r
    let h' := (r ^ 2 * (r - r ^ 2)) / (ρ ^ 2 * Real.sqrt (1 - r ^ 2 / ρ))
    ‖L * ((1 - w₁) ^ (-(1 / 2 : ℂ)) * (1 - w₂) ^ (-(1 / 2 : ℂ)) * P - 1)‖ ≤
      C₁ * (8 * h' + 16 * Real.pi * t ^ (-(1 / 2 : ℝ)) +
          (6 + 4 * Real.pi) * (1 - t) ^ (-(1 / 2 : ℝ))) +
        C₁ * (8 * (1 + 2 * Real.pi) * (1 - t) ^ (-(1 / 2 : ℝ))) +
        C₂ * (1 + 2 * Real.pi) := by
  intro ρ h'
  have hr_sq : r ^ 2 < r := by nlinarith only [hr0, hr18]
  have hρ_gt : r ^ 2 < ρ := by dsimp only [ρ]; nlinarith only [hr_sq, ht.1]
  have hρ_pos : 0 < ρ := (sq_pos_of_pos hr0).trans hρ_gt
  have hρ_lt : ρ < r := by dsimp only [ρ]; nlinarith only [hr_sq, ht.2]
  change ‖L‖ ≤ (r - r ^ 2) / ρ + 2 * Real.pi at hL
  change ‖w₁‖ = r ^ 2 / ρ at hw₁
  change ‖w₂‖ = ρ / r at hw₂
  change ‖P - 1‖ ≤ C₂ * ρ at hP2
  have hL_nn : 0 ≤ (r - r ^ 2) / ρ + 2 * Real.pi :=
    add_nonneg (div_nonneg (by linarith only [hr_sq]) hρ_pos.le) (by positivity)
  have hw₁_lt : ‖w₁‖ < 1 := by rw [hw₁, div_lt_one hρ_pos]; exact hρ_gt
  have hw₂_lt : ‖w₂‖ < 1 := by rw [hw₂, div_lt_one hr0]; exact hρ_lt
  have h1mw₂ : 1 - ‖w₂‖ = (1 - t) * (1 - r) := by
    rw [hw₂]; field_simp [hr0.ne']; dsimp only [ρ]; ring
  have h1mw₁ : 1 - ‖w₁‖ = t * (r - r ^ 2) / ρ := by
    rw [hw₁]; field_simp [hρ_pos.ne']; dsimp only [ρ]; ring
  set f₁ : ℂ := (1 - w₁) ^ (-(1 / 2 : ℂ))
  set f₂ : ℂ := (1 - w₂) ^ (-(1 / 2 : ℂ))
  have ht_nn : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.1.le _
  have h1mt_nn : 0 ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
  have hsq1mt : (Real.sqrt (1 - ‖w₂‖))⁻¹ ≤ 2 * (1 - t) ^ (-(1 / 2 : ℝ)) :=
    inv_sqrt_one_sub_le_two_rpow (by linarith only [hr18]) ht h1mw₂
  have hterm3 : ‖L‖ * ‖P - 1‖ ≤ C₂ * (1 + 2 * Real.pi) := by
    calc ‖L‖ * ‖P - 1‖ ≤ ((r - r ^ 2) / ρ + 2 * Real.pi) * (C₂ * ρ) :=
          mul_le_mul hL hP2 (norm_nonneg _) hL_nn
      _ = C₂ * (r - r ^ 2 + 2 * Real.pi * ρ) := by field_simp [hρ_pos.ne']
      _ ≤ C₂ * (1 + 2 * Real.pi) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [Real.pi_pos, hr0, hr18, hρ_lt]) hC₂.le
  have hterm2 : ‖L‖ * ‖f₂ - 1‖ * ‖P‖ ≤
      C₁ * (8 * (1 + 2 * Real.pi) * (1 - t) ^ (-(1 / 2 : ℝ))) := by
    have hf2 : ‖f₂ - 1‖ ≤ 4 * (ρ / r) * (2 * (1 - t) ^ (-(1 / 2 : ℝ))) := by
      have h1 := norm_one_sub_cpow_neg_half_sub_one_le_mul hw₂_lt
      rw [div_eq_mul_inv] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hsq1mt (by positivity)).trans_eq (by rw [hw₂]))
    have hmul : ‖L‖ * (ρ / r) ≤ 1 + 2 * Real.pi := by
      calc ‖L‖ * (ρ / r) ≤ ((r - r ^ 2) / ρ + 2 * Real.pi) * (ρ / r) :=
            mul_le_mul_of_nonneg_right hL (div_nonneg hρ_pos.le hr0.le)
        _ = (1 - r) + 2 * Real.pi * (ρ / r) := by field_simp [hρ_pos.ne', hr0.ne']
        _ ≤ 1 + 2 * Real.pi := by
            have : ρ / r ≤ 1 := (div_le_one hr0).mpr hρ_lt.le
            nlinarith only [Real.pi_pos, hr0, this]
    have h12 : ‖L‖ * ‖f₂ - 1‖ ≤ 8 * (1 + 2 * Real.pi) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
      calc ‖L‖ * ‖f₂ - 1‖ ≤ ‖L‖ * (4 * (ρ / r) * (2 * (1 - t) ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hf2 (norm_nonneg _)
        _ = 8 * (‖L‖ * (ρ / r)) * (1 - t) ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hmul]) h1mt_nn
    exact (mul_le_mul h12 hP1 (norm_nonneg _)
      (mul_nonneg (by linarith only [Real.pi_pos]) h1mt_nn)).trans_eq (by ring)
  have hterm1 : ‖L‖ * ‖f₁ - 1‖ * ‖f₂‖ * ‖P‖ ≤
      C₁ * (8 * h' + 16 * Real.pi * t ^ (-(1 / 2 : ℝ)) +
        (6 + 4 * Real.pi) * (1 - t) ^ (-(1 / 2 : ℝ))) := by
    have hh'_nn : 0 ≤ h' := div_nonneg (mul_nonneg (sq_nonneg r) (by linarith only [hr_sq]))
      (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    have hcore : ‖L‖ * ‖f₁ - 1‖ * ‖f₂‖ ≤
        8 * h' + 16 * Real.pi * t ^ (-(1 / 2 : ℝ)) +
          (6 + 4 * Real.pi) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
      rcases le_or_gt t (1 / 2) with hth | hth
      · have hf2_le : ‖f₂‖ ≤ 2 := (cuspII_norm_one_sub_cpow_neg_half_le hw₂_lt).trans
          (inv_sqrt_one_sub_le_two_of_le_half hr18 hth h1mw₂)
        have hpart1 : ((r - r ^ 2) / ρ) * ‖f₁ - 1‖ ≤ 4 * h' := by
          have h1 := norm_one_sub_cpow_neg_half_sub_one_le_mul hw₁_lt; rw [hw₁] at h1
          exact (mul_le_mul_of_nonneg_left h1 (div_nonneg (by linarith only [hr_sq]) hρ_pos.le)
            ).trans_eq (by dsimp only [h']; field_simp [hρ_pos.ne'])
        have hpart2 : 2 * Real.pi * ‖f₁ - 1‖ ≤ 8 * Real.pi * t ^ (-(1 / 2 : ℝ)) := by
          have hge : (1 / 4 : ℝ) * t ≤ 1 - ‖w₁‖ := by
            rw [h1mw₁, le_div_iff₀ hρ_pos]
            have : (1 / 4 : ℝ) * ρ ≤ r - r ^ 2 := by nlinarith only [hr0, hr18, hρ_lt]
            nlinarith only [ht.1, this]
          have hsq : (1 / 2 : ℝ) * Real.sqrt t ≤ Real.sqrt (1 - ‖w₁‖) := by
            calc (1 / 2 : ℝ) * Real.sqrt t = Real.sqrt ((1 / 4 : ℝ) * t) := by
                  rw [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
                    Real.sqrt_sq (by norm_num)]
              _ ≤ Real.sqrt (1 - ‖w₁‖) := Real.sqrt_le_sqrt hge
          have hinv : (Real.sqrt (1 - ‖w₁‖))⁻¹ ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
            exact (inv_anti₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr ht.1)) hsq).trans_eq
              (by rw [mul_inv]; norm_num)
          exact (mul_le_mul_of_nonneg_left
            ((cuspII_norm_one_sub_cpow_neg_half_sub_one_le hw₁_lt).trans
              (mul_le_mul_of_nonneg_left hinv zero_le_two)) (by positivity)).trans_eq (by ring)
        have h12 : ‖L‖ * ‖f₁ - 1‖ ≤ 4 * h' + 8 * Real.pi * t ^ (-(1 / 2 : ℝ)) :=
          ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (by ring)).trans
            (add_le_add hpart1 hpart2)
        have hnn := mul_nonneg (by linarith only [Real.pi_pos] : (0 : ℝ) ≤ 6 + 4 * Real.pi) h1mt_nn
        have hm := mul_le_mul h12 hf2_le (norm_nonneg _)
          (add_nonneg (by linarith only [hh'_nn]) (mul_nonneg (by positivity) ht_nn))
        linarith only [hm, hnn]
      · have hρ_ge : (1 / 2 : ℝ) * r ≤ ρ := by dsimp only [ρ]; nlinarith only [hr0, ht.2, hth]
        have hw₁_half : ‖w₁‖ ≤ 1 / 2 := by
          rw [hw₁, div_le_iff₀ hρ_pos]; nlinarith only [hr0, hr18, hρ_ge]
        have hf1_le : ‖f₁ - 1‖ ≤ 1 :=
          (norm_cpow_neg_half_sub_one_le hw₁_half).trans (by linarith only [hw₁_half])
        have hL_le : ‖L‖ ≤ 3 + 2 * Real.pi := by
          have : (r - r ^ 2) / ρ ≤ 3 := by rw [div_le_iff₀ hρ_pos]; nlinarith only [hr0, hρ_ge]
          linarith only [hL, this]
        have hnn := add_nonneg (by linarith only [hh'_nn] : (0 : ℝ) ≤ 8 * h')
          (mul_nonneg (by positivity : (0 : ℝ) ≤ 16 * Real.pi) ht_nn)
        have hm := mul_le_mul (mul_le_mul hL_le hf1_le (norm_nonneg _) (by positivity))
          ((cuspII_norm_one_sub_cpow_neg_half_le hw₂_lt).trans hsq1mt) (norm_nonneg _)
          (by positivity)
        linarith only [hm, hnn]
    have hcore_nn : 0 ≤ 8 * h' + 16 * Real.pi * t ^ (-(1 / 2 : ℝ)) +
        (6 + 4 * Real.pi) * (1 - t) ^ (-(1 / 2 : ℝ)) :=
      add_nonneg (add_nonneg (by linarith only [hh'_nn]) (mul_nonneg (by positivity) ht_nn))
        (mul_nonneg (by linarith only [Real.pi_pos]) h1mt_nn)
    exact (mul_le_mul hcore hP1 (norm_nonneg _) hcore_nn).trans_eq (by ring)
  calc ‖L * (f₁ * f₂ * P - 1)‖
      = ‖L‖ * ‖(f₁ - 1) * f₂ * P + (f₂ - 1) * P + (P - 1)‖ := by
        rw [norm_mul, show f₁ * f₂ * P - 1 = (f₁ - 1) * f₂ * P + (f₂ - 1) * P + (P - 1) by ring]
    _ ≤ ‖L‖ * (‖(f₁ - 1) * f₂ * P‖ + ‖(f₂ - 1) * P‖ + ‖P - 1‖) :=
        mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) (norm_nonneg _)
    _ = ‖L‖ * ‖f₁ - 1‖ * ‖f₂‖ * ‖P‖ + ‖L‖ * ‖f₂ - 1‖ * ‖P‖ + ‖L‖ * ‖P - 1‖ := by
        simp only [norm_mul]; ring
    _ ≤ _ := by linarith only [hterm1, hterm2, hterm3]

/-- Leading logarithmic asymptotic of `B_{0, 0}(λ) * C₀(λ)` as `λ → 0`:
`B_{0, 0}(λ) * C₀(λ) - 2 * log ‖λ‖ = O(1)`. -/
theorem cuspII_periodB_zero_zero_mul_const_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    (fun lam : ℂ ↦
        Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩ *
          cuspIILeadingConst hg a lam - ((2 * Real.log ‖lam‖ : ℝ) : ℂ))
      =O[𝓝[≠] 0] (fun _ : ℂ ↦ (1 : ℝ)) := by
  obtain ⟨δ, hδ, C₁, C₂, hC₁, hC₂, hP⟩ :=
    cuspII_norm_prod_one_sub_cpow_neg_half_bounds a ha.1
  have hball_mem : Metric.ball (0 : ℂ) (min (1 / 8) (min δ ‖a ⟨0, by omega⟩‖)) ∈ 𝓝 (0 : ℂ) :=
    Metric.ball_mem_nhds 0 (lt_min (by norm_num) (lt_min hδ (ha.1 ⟨0, by omega⟩)))
  refine Asymptotics.IsBigO.of_bound
    (4 * Real.pi + 2 * (C₁ * (16 + 32 * Real.pi + 2 * (6 + 4 * Real.pi)) +
      C₁ * (2 * (8 * (1 + 2 * Real.pi))) + C₂ * (1 + 2 * Real.pi))) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds hball_mem, eventually_cuspII_ordered hg ha]
    with lam hlam_ne hball ⟨hlam0, _, _, hord⟩
  rw [mem_ball_zero_iff] at hball
  have hlam18 : ‖lam‖ < 1 / 8 := lt_of_lt_of_le hball (min_le_left _ _)
  have hlam1 : ‖lam‖ < 1 := by linarith
  have hlamδ : ‖lam‖ < δ := lt_of_lt_of_le hball ((min_le_right _ _).trans (min_le_left _ _))
  have hlama : ‖lam‖ < ‖a ⟨0, by omega⟩‖ :=
    lt_of_lt_of_le hball ((min_le_right _ _).trans (min_le_right _ _))
  have ha_lt : ∀ k : Fin (2 * g - 2), ‖lam‖ < ‖a k‖ := fun k ↦
    hlama.trans_le (ha.2.monotone (show (⟨0, by omega⟩ : Fin (2 * g - 2)) ≤ k from Nat.zero_le _))
  have hC₀_ne : cuspIILeadingConst hg a lam ≠ 0 :=
    cuspIILeadingConst_ne_zero hg ha hlam0 hlam1 hlama
  set r := ‖lam‖
  let γ : ℝ → ℂ := Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨1, by omega⟩
  let γ' : ℝ → ℂ := Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨1, by omega⟩
  let ρ : ℝ → ℝ := fun t ↦ (1 - t) * r ^ 2 + t * r
  let G : ℝ → ℂ := fun t ↦
    (1 - lam ^ 2 / γ t) ^ (-(1 / 2 : ℂ)) * (1 - γ t / lam) ^ (-(1 / 2 : ℂ)) *
      ∏ k : Fin (2 * g - 2), (1 - γ t / a k) ^ (-(1 / 2 : ℂ))
  have hcongr_ae : ∀ᵐ t ∂volume.restrict (Ι (0 : ℝ) 1),
      (γ t) ^ 0 / Hyperelliptic.spiralSqrt 1 (cuspIIRoots a lam) (γ t) * γ' t *
        cuspIILeadingConst hg a lam = (γ' t / γ t) * G t := by
    filter_upwards [ae_Ioo_uIoc] with t ht
    have hfac := innerSeg_inv_spiralSqrt_eq hg hord hlam0 hlam1 hC₀_ne ha_lt ht
    dsimp only [G]
    rw [pow_zero, show (1 : ℂ) / Hyperelliptic.spiralSqrt 1 (cuspIIRoots a lam) (γ t) * γ' t *
      cuspIILeadingConst hg a lam =
      (cuspIILeadingConst hg a lam / Hyperelliptic.spiralSqrt 1 (cuspIIRoots a lam) (γ t)) * γ' t
      by ring, hfac]; ring
  have hB_eq : Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩ *
      cuspIILeadingConst hg a lam = (-2 : ℂ) * ∫ t in (0 : ℝ)..1, (γ' t / γ t) * G t := by
    rw [Hyperelliptic.periodB_apply, mul_assoc, ← intervalIntegral.integral_mul_const]
    exact congrArg ((-2 : ℂ) * ·)
      (intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hcongr_ae))
  have hint_full : IntervalIntegrable (fun t : ℝ ↦ (γ' t / γ t) * G t) volume 0 1 :=
    ((Hyperelliptic.intervalIntegrable_periodB (c := 1) one_ne_zero hord
      ⟨0, by omega⟩ ⟨0, by omega⟩).mul_const (cuspIILeadingConst hg a lam)).congr_ae hcongr_ae
  have hint_log : IntervalIntegrable (fun t : ℝ ↦ γ' t / γ t) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact (Hyperelliptic.continuous_spiralSegDeriv _ _).continuousOn.div
      (Hyperelliptic.continuous_spiralSeg _ _).continuousOn fun t ht ↦ by
        rw [← norm_pos_iff, innerSeg_norm hg a lam ht]; exact innerSeg_rho_pos hlam0 ht
  have hsplit : Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩ *
      cuspIILeadingConst hg a lam - ((2 * Real.log ‖lam‖ : ℝ) : ℂ) =
      ((-2 : ℂ) * (∫ t in (0 : ℝ)..1, γ' t / γ t) - ((2 * Real.log ‖lam‖ : ℝ) : ℂ)) +
      (-2 : ℂ) * ∫ t in (0 : ℝ)..1, (γ' t / γ t) * (G t - 1) := by
    have hsub : (∫ t in (0 : ℝ)..1, (γ' t / γ t) * (G t - 1)) =
        (∫ t in (0 : ℝ)..1, (γ' t / γ t) * G t) - ∫ t in (0 : ℝ)..1, γ' t / γ t := by
      rw [← intervalIntegral.integral_sub hint_full hint_log]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hB_eq, hsub]; ring
  let h' : ℝ → ℝ := fun t ↦ (r ^ 2 * (r - r ^ 2)) / (ρ t ^ 2 * Real.sqrt (1 - r ^ 2 / ρ t))
  obtain ⟨hh'_int, hh'_le⟩ := integral_inner_sqrt_deriv_le hlam0 hlam1
  obtain ⟨ht_int, h1mt_int, ht_val, h1mt_val⟩ := intervalIntegrable_rpow_neg_half
  let Bfun : ℝ → ℝ := fun t ↦
    C₁ * (8 * h' t + 16 * Real.pi * t ^ (-(1 / 2 : ℝ)) +
        (6 + 4 * Real.pi) * (1 - t) ^ (-(1 / 2 : ℝ))) +
      C₁ * (8 * (1 + 2 * Real.pi) * (1 - t) ^ (-(1 / 2 : ℝ))) +
      C₂ * (1 + 2 * Real.pi)
  have hB1 := (((hh'_int.const_mul 8).add (ht_int.const_mul (16 * Real.pi))).add
    (h1mt_int.const_mul (6 + 4 * Real.pi))).const_mul C₁
  have hB2 := (h1mt_int.const_mul (8 * (1 + 2 * Real.pi))).const_mul C₁
  have hBfun_le : (∫ t in (0 : ℝ)..1, Bfun t) ≤
      C₁ * (16 + 32 * Real.pi + 2 * (6 + 4 * Real.pi)) +
      C₁ * (2 * (8 * (1 + 2 * Real.pi))) + C₂ * (1 + 2 * Real.pi) := by
    dsimp only [Bfun]
    rw [intervalIntegral.integral_add (hB1.add hB2) intervalIntegrable_const,
      intervalIntegral.integral_add hB1 hB2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((hh'_int.const_mul 8).add (ht_int.const_mul (16 * Real.pi)))
        (h1mt_int.const_mul (6 + 4 * Real.pi)),
      intervalIntegral.integral_add (hh'_int.const_mul 8) (ht_int.const_mul (16 * Real.pi)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, ht_val, h1mt_val]
    nlinarith [hC₁, hh'_le]
  have herr_norm : ‖∫ t in (0 : ℝ)..1, (γ' t / γ t) * (G t - 1)‖ ≤
      C₁ * (16 + 32 * Real.pi + 2 * (6 + 4 * Real.pi)) +
      C₁ * (2 * (8 * (1 + 2 * Real.pi))) + C₂ * (1 + 2 * Real.pi) := by
    have hint_diff : IntervalIntegrable (fun t : ℝ ↦ (γ' t / γ t) * (G t - 1)) volume 0 1 :=
      (hint_full.sub hint_log).congr fun _ _ ↦ by ring
    calc ‖∫ t in (0 : ℝ)..1, (γ' t / γ t) * (G t - 1)‖
        ≤ ∫ t in (0 : ℝ)..1, ‖(γ' t / γ t) * (G t - 1)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, Bfun t := by
          refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_diff.norm
            ((hB1.add hB2).add intervalIntegrable_const) ?_
          filter_upwards [ae_Ioo_Icc] with t ht
          have hnb := innerSeg_norm_bounds hg a hlam0 hlam1 ht
          have hγ_norm := innerSeg_norm hg a lam (Ioo_subset_Icc_self ht)
          have hP_b := hP (γ t) (hnb.2.le.trans hlamδ.le)
          exact cuspII_B00_alg_bound hlam0 hlam18 hC₂ ht
            (norm_innerSeg_logDeriv_le hg a hlam0 hlam1 (Ioo_subset_Icc_self ht))
            (by rw [norm_div, norm_pow, hγ_norm]) (by rw [norm_div, hγ_norm])
            hP_b.2.1 (by rw [← hγ_norm]; exact hP_b.2.2)
      _ ≤ _ := hBfun_le
  rw [hsplit, norm_one, mul_one]
  calc _ ≤ ‖(-2 : ℂ) * (∫ t in (0 : ℝ)..1, γ' t / γ t) - ((2 * Real.log ‖lam‖ : ℝ) : ℂ)‖ +
          ‖(-2 : ℂ) * ∫ t in (0 : ℝ)..1, (γ' t / γ t) * (G t - 1)‖ := norm_add_le _ _
    _ ≤ _ := by
        rw [norm_mul, norm_neg, norm_ofNat]
        linarith [integral_innerSeg_logDeriv_bound hg a hlam0]

/-- Logarithmic blowup of the `(0, 0)` period ratio:
`B_{0, 0}(λ) / A_{0, 0}(λ) = (-I / π) * log ‖λ‖ + O(1)` as `λ → 0` along `𝓝[≠] 0`. -/
theorem cuspII_periodB_div_periodA_zero_zero_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) :
    (fun lam : ℂ ↦
        Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩ /
          Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩ -
        (-(Complex.I / (Real.pi : ℂ)) * (Real.log ‖lam‖ : ℂ)))
      =O[𝓝[≠] 0] (fun _ : ℂ ↦ (1 : ℝ)) := by
  have hA := cuspII_periodA_zero_zero_mul_const_isBigO hg ha
  have hB := cuspII_periodB_zero_zero_mul_const_isBigO hg ha
  obtain ⟨CA, hCA_ev⟩ := hA.bound
  obtain ⟨CB, hCB_ev⟩ := hB.bound
  have hlog_ev : ∀ᶠ lam : ℂ in 𝓝[≠] 0, ‖lam‖ * |Real.log ‖lam‖| ≤ 1 := by
    have h0 := (isLittleO_rpow_inv_log one_pos).tendsto_div_nhds_zero.eventually
      (ge_mem_nhds one_pos)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos),
      h0] with lam hlam_ne hball hle
    rw [mem_ball_zero_iff] at hball
    rw [Real.rpow_one, div_inv_eq_mul] at hle
    rwa [abs_of_neg (Real.log_neg (norm_pos_iff.mpr hlam_ne) hball)]
  have hA_lim : Tendsto (fun lam : ℂ ↦
      Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩ *
        cuspIILeadingConst hg a lam) (𝓝[≠] 0) (𝓝 (2 * (Real.pi : ℂ) * Complex.I)) := by
    have h0 := hA.trans_tendsto
      (by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds)
    simpa using h0.add_const (2 * (Real.pi : ℂ) * Complex.I)
  have hA_lb : ∀ᶠ lam : ℂ in 𝓝[≠] 0,
      Real.pi ≤ ‖Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩ *
        cuspIILeadingConst hg a lam‖ := by
    have hnorm_lim : Tendsto (fun lam : ℂ ↦
        ‖Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩ *
          cuspIILeadingConst hg a lam‖) (𝓝[≠] 0) (𝓝 (2 * Real.pi)) := by
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_I] using hA_lim.norm
    exact hnorm_lim.eventually (le_mem_nhds (by linarith [Real.pi_pos]))
  have hball_mem : Metric.ball (0 : ℂ) (min 1 ‖a ⟨0, by omega⟩‖) ∈ 𝓝 (0 : ℂ) :=
    Metric.ball_mem_nhds 0 (lt_min one_pos (ha.1 ⟨0, by omega⟩))
  refine Asymptotics.IsBigO.of_bound
    ((CB * (2 * Real.pi) + 2 * max CA 0) / (2 * Real.pi ^ 2)) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball_mem,
    hCA_ev, hCB_ev, hlog_ev, hA_lb] with lam hlam_ne hball hCA hCB hlog hAlb
  rw [mem_ball_zero_iff] at hball
  have hlam0 : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  have hC₀_ne : cuspIILeadingConst hg a lam ≠ 0 :=
    cuspIILeadingConst_ne_zero hg ha hlam0 (lt_of_lt_of_le hball (min_le_left _ _))
      (lt_of_lt_of_le hball (min_le_right _ _))
  set A := Hyperelliptic.periodA 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩
  set B := Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩
  set C₀ := cuspIILeadingConst hg a lam
  have hAC_ne : A * C₀ ≠ 0 := norm_pos_iff.mp (Real.pi_pos.trans_le hAlb)
  have hA_ne : A ≠ 0 := left_ne_zero_of_mul hAC_ne
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hpiI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero
  have hdiff : B / A - (-(Complex.I / (Real.pi : ℂ)) * (Real.log ‖lam‖ : ℂ)) =
      ((B * C₀ - ((2 * Real.log ‖lam‖ : ℝ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) -
        ((2 * Real.log ‖lam‖ : ℝ) : ℂ) * (A * C₀ - 2 * (Real.pi : ℂ) * Complex.I)) /
        ((A * C₀) * (2 * (Real.pi : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    field_simp [hA_ne, hC₀_ne, hAC_ne, hpiI_ne, hpi_ne]
    ring_nf; simp only [Complex.I_sq]; ring
  have hpiI_norm : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  rw [hdiff, norm_div, norm_mul, norm_one, mul_one, hpiI_norm]
  have hCA_norm : ‖A * C₀ - 2 * (Real.pi : ℂ) * Complex.I‖ ≤ max CA 0 * ‖lam‖ := by
    rw [Real.norm_of_nonneg hlam0.le] at hCA
    exact hCA.trans (mul_le_mul_of_nonneg_right (le_max_left CA 0) hlam0.le)
  have hCB_norm : ‖B * C₀ - ((2 * Real.log ‖lam‖ : ℝ) : ℂ)‖ ≤ CB := by
    simpa [norm_one] using hCB
  have hnum : ‖(B * C₀ - ((2 * Real.log ‖lam‖ : ℝ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) -
      ((2 * Real.log ‖lam‖ : ℝ) : ℂ) * (A * C₀ - 2 * (Real.pi : ℂ) * Complex.I)‖ ≤
      CB * (2 * Real.pi) + 2 * max CA 0 := by
    calc _ ≤ ‖(B * C₀ - ((2 * Real.log ‖lam‖ : ℝ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)‖ +
            ‖((2 * Real.log ‖lam‖ : ℝ) : ℂ) * (A * C₀ - 2 * (Real.pi : ℂ) * Complex.I)‖ :=
            norm_sub_le _ _
      _ = ‖B * C₀ - ((2 * Real.log ‖lam‖ : ℝ) : ℂ)‖ * (2 * Real.pi) +
            (2 * |Real.log ‖lam‖|) * ‖A * C₀ - 2 * (Real.pi : ℂ) * Complex.I‖ := by
            rw [norm_mul (B * C₀ - _), norm_mul (((2 * Real.log ‖lam‖ : ℝ) : ℂ)), hpiI_norm,
              Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      _ ≤ CB * (2 * Real.pi) + (2 * |Real.log ‖lam‖|) * (max CA 0 * ‖lam‖) :=
            add_le_add (mul_le_mul_of_nonneg_right hCB_norm (by positivity))
              (mul_le_mul_of_nonneg_left hCA_norm (by positivity))
      _ = CB * (2 * Real.pi) + (2 * max CA 0) * (‖lam‖ * |Real.log ‖lam‖|) := by ring
      _ ≤ CB * (2 * Real.pi) + 2 * max CA 0 := by nlinarith [le_max_right CA 0]
  have hden : 2 * Real.pi ^ 2 ≤ ‖A * C₀‖ * (2 * Real.pi) := by nlinarith [Real.pi_pos]
  have hCB_nn : 0 ≤ CB := (norm_nonneg _).trans hCB_norm
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

end PeriodBZeroZero

/-! ### 3. Holomorphic Beta antiderivative and repaired `B_{i.succ, 0}(λ)` asymptotics -/

section PeriodBSuccZero

private def cuspIIBetaPrim (n : ℕ) (w : ℂ) : ℂ :=
  -(1 - w) ^ ((1 : ℂ) / 2) *
    ∑ j ∈ Finset.range (n + 1),
      (Nat.choose n j : ℂ) * (-1 : ℂ) ^ j * (2 / (2 * (j : ℂ) + 1)) * (1 - w) ^ j

private lemma cuspIIBetaPrim_one (n : ℕ) : cuspIIBetaPrim n 1 = 0 := by
  simp [cuspIIBetaPrim]

private lemma hasDerivAt_cuspIIBetaPrim {n : ℕ} {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt (cuspIIBetaPrim n) (w ^ n * (1 - w) ^ (-(1 / 2 : ℂ))) w := by
  have h1w : 1 - w ∈ Complex.slitPlane := one_sub_mem_slitPlane_of_norm_lt_one hw
  have hrew : cuspIIBetaPrim n = fun z : ℂ ↦
      ∑ j ∈ Finset.range (n + 1),
        ((Nat.choose n j : ℂ) * (-1 : ℂ) ^ j * (-(2 / (2 * (j : ℂ) + 1)))) *
          ((1 - z) ^ ((1 : ℂ) / 2) * (1 - z) ^ j) := by
    ext z; simp only [cuspIIBetaPrim, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hrew]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      HasDerivAt (fun z : ℂ ↦
        ((Nat.choose n j : ℂ) * (-1 : ℂ) ^ j * (-(2 / (2 * (j : ℂ) + 1)))) *
          ((1 - z) ^ ((1 : ℂ) / 2) * (1 - z) ^ j))
        ((Nat.choose n j : ℂ) * (-1 : ℂ) ^ j * (1 - w) ^ j * (1 - w) ^ (-(1 / 2 : ℂ))) w := by
    intro j _
    have hsub : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) w := by
      simpa using (hasDerivAt_const w (1 : ℂ)).fun_sub (hasDerivAt_id w)
    have hd_sqrt : HasDerivAt (fun z : ℂ ↦ (1 - z) ^ ((1 : ℂ) / 2))
        (-((1 : ℂ) / 2) * (1 - w) ^ (-(1 / 2 : ℂ))) w :=
      (hsub.cpow_const (c := ((1 : ℂ) / 2)) h1w).congr_deriv
        (by rw [show ((1 : ℂ) / 2) - 1 = -(1 / 2 : ℂ) by ring]; ring)
    have hd_pow : HasDerivAt (fun z : ℂ ↦ (1 - z) ^ j) (-(j : ℂ) * (1 - w) ^ (j - 1)) w := by
      simpa using (hsub.fun_pow j)
    refine ((hd_sqrt.fun_mul hd_pow).const_mul
      ((Nat.choose n j : ℂ) * (-1 : ℂ) ^ j * (-(2 / (2 * (j : ℂ) + 1))))).congr_deriv ?_
    have h2j1 : (2 * (j : ℂ) + 1) ≠ 0 := by
      rw [show (2 * (j : ℂ) + 1) = ((2 * j + 1 : ℕ) : ℂ) by push_cast; ring]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hhalf_eq : (1 - w) ^ ((1 : ℂ) / 2) = (1 - w) * (1 - w) ^ (-(1 / 2 : ℂ)) := by
      rw [cuspII_cpow_neg_half_eq_inv, eq_mul_inv_iff_mul_eq₀ (cpow_half_one_sub_ne_zero hw),
        ← sq, cuspII_cpow_half_sq]
    cases j with
    | zero => simp only [Nat.cast_zero, mul_zero, zero_add, neg_zero, pow_zero, mul_one]; ring
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [hhalf_eq]
      have hrel : -((1 : ℂ) / 2) * (1 - w) ^ (-(1 / 2 : ℂ)) * (1 - w) ^ (m + 1) +
          (1 - w) * (1 - w) ^ (-(1 / 2 : ℂ)) * (-((m + 1 : ℕ) : ℂ) * (1 - w) ^ m) =
          -(((2 * ((m + 1 : ℕ) : ℂ) + 1) / 2)) * (1 - w) ^ (m + 1) *
            (1 - w) ^ (-(1 / 2 : ℂ)) := by
        rw [show (1 - w) * (1 - w) ^ (-(1 / 2 : ℂ)) * (-((m + 1 : ℕ) : ℂ) * (1 - w) ^ m) =
          -((m + 1 : ℕ) : ℂ) * ((1 - w) * (1 - w) ^ m) * (1 - w) ^ (-(1 / 2 : ℂ)) by ring,
          ← pow_succ']; push_cast; ring
      rw [hrel]; field_simp [h2j1]
  refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
  have hbinom : (∑ j ∈ Finset.range (n + 1),
      (Nat.choose n j : ℂ) * (-1 : ℂ) ^ j * (1 - w) ^ j) = w ^ n := by
    have h1 := add_pow (-(1 - w)) (1 : ℂ) n
    rw [show -(1 - w) + 1 = w by ring] at h1
    rw [h1]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, show -(1 - w) = (-1 : ℂ) * (1 - w) by ring, mul_pow]; ring
  rw [← hbinom, Finset.sum_mul]

private lemma continuousAt_cuspIIBetaPrim_one (n : ℕ) : ContinuousAt (cuspIIBetaPrim n) 1 := by
  have hsqrt : ContinuousAt (fun w : ℂ ↦ -(1 - w) ^ ((1 : ℂ) / 2)) 1 := by
    rw [ContinuousAt, show -(1 - (1 : ℂ)) ^ ((1 : ℂ) / 2) = 0 by simp,
      tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun w : ℂ ↦ ‖-(1 - w) ^ ((1 : ℂ) / 2)‖) = fun w : ℂ ↦ Real.sqrt ‖1 - w‖ := by
      ext w; rw [norm_neg]
      by_cases h : 1 - w = 0
      · simp [h]
      · have hsq := congrArg norm (cuspII_cpow_half_sq (1 - w))
        rw [norm_pow] at hsq
        nlinarith [Real.sq_sqrt (norm_nonneg (1 - w)), norm_nonneg ((1 - w) ^ ((1 : ℂ) / 2)),
          Real.sqrt_nonneg ‖1 - w‖]
    rw [hnorm]
    have hcont : Continuous (fun w : ℂ ↦ Real.sqrt ‖1 - w‖) := by fun_prop
    simpa using hcont.tendsto (1 : ℂ)
  exact hsqrt.mul (by fun_prop)

private lemma cuspIIBetaPrim_zero (n : ℕ) : cuspIIBetaPrim n 0 = -(cuspIIBeta n : ℂ) := by
  let F : ℝ → ℂ := fun t ↦ cuspIIBetaPrim n (t : ℂ)
  have hcont : ContinuousOn F (Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · have h1 : ContinuousAt (cuspIIBetaPrim n) ((1 : ℝ) : ℂ) := by
        simpa using continuousAt_cuspIIBetaPrim_one n
      exact (h1.comp (f := Complex.ofReal)
        (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ)))).continuousWithinAt
    · have hnorm : ‖(t : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht1
      exact ((hasDerivAt_cuspIIBetaPrim hnorm).continuousAt.comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt F (((t ^ n / Real.sqrt (1 - t) : ℝ) : ℂ)) t := fun t ht ↦ by
    have hnorm : ‖(t : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
    refine ((hasDerivAt_cuspIIBetaPrim (n := n) hnorm).comp_ofReal).congr_deriv ?_
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hcpow : (1 - (t : ℂ)) ^ (-(1 / 2 : ℂ)) = (((Real.sqrt (1 - t))⁻¹ : ℝ) : ℂ) := by
      rw [show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
        show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow h1t.le, Real.rpow_neg h1t.le, ← Real.sqrt_eq_rpow]
    rw [hcpow, Complex.ofReal_div, Complex.ofReal_pow, div_eq_mul_inv, Complex.ofReal_inv]
  have hint : IntervalIntegrable (fun t : ℝ ↦ ((t ^ n / Real.sqrt (1 - t) : ℝ) : ℂ)) volume 0 1 :=
    ⟨Complex.ofRealCLM.integrable_comp (intervalIntegrable_cuspIIBeta n).1,
      Complex.ofRealCLM.integrable_comp (intervalIntegrable_cuspIIBeta n).2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint
  rw [intervalIntegral.integral_ofReal, ← cuspIIBeta_def] at hftc
  have hF1 : F 1 = 0 := by simp [F, cuspIIBetaPrim_one]
  have hF0 : F 0 = cuspIIBetaPrim n 0 := by simp [F]
  rw [hF1, hF0, zero_sub] at hftc
  exact neg_eq_iff_eq_neg.mp hftc.symm

private lemma norm_cuspIIBetaPrim_add_beta_le (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖cuspIIBetaPrim n w + (cuspIIBeta n : ℂ)‖ ≤ Real.sqrt 2 * ‖w‖ := by
  have hdiff : ∀ z ∈ closedBall (0 : ℂ) (1 / 2),
      HasDerivWithinAt (cuspIIBetaPrim n) (z ^ n * (1 - z) ^ (-(1 / 2 : ℂ)))
        (closedBall (0 : ℂ) (1 / 2)) z := fun z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz
    exact (hasDerivAt_cuspIIBetaPrim (by linarith)).hasDerivWithinAt
  have hbound : ∀ z ∈ closedBall (0 : ℂ) (1 / 2),
      ‖z ^ n * (1 - z) ^ (-(1 / 2 : ℂ))‖ ≤ Real.sqrt 2 := fun z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz
    have hz1 : ‖z‖ < 1 := by linarith
    have hsq : (Real.sqrt (1 - ‖z‖))⁻¹ ≤ Real.sqrt 2 :=
      (inv_anti₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2))
        (Real.sqrt_le_sqrt (by linarith : (1 / 2 : ℝ) ≤ 1 - ‖z‖))).trans_eq
        (by rw [one_div, Real.sqrt_inv, inv_inv])
    rw [norm_mul, norm_pow]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hz1.le)
      ((cuspII_norm_one_sub_cpow_neg_half_le hz1).trans hsq) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff hbound
    (convex_closedBall (0 : ℂ) (1 / 2))
    (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; norm_num)) (mem_closedBall_zero_iff.mpr hw)
  rwa [cuspIIBetaPrim_zero, sub_neg_eq_add, sub_zero] at hmvt

private lemma cuspII_Bsucc_alg_bound {r t C₁ C₂ : ℝ} (hr0 : 0 < r) (hr18 : r < 1 / 8)
    (hC₂ : 0 < C₂) (ht : t ∈ Ioo (0 : ℝ) 1) (n : ℕ) {w w' w₁ P : ℂ}
    (hw : ‖w‖ = ((1 - t) * r ^ 2 + t * r) / r)
    (hw' : ‖w'‖ ≤ 1 + 2 * Real.pi)
    (hw₁ : ‖w₁‖ = r ^ 2 / ((1 - t) * r ^ 2 + t * r))
    (hP1 : ‖P‖ ≤ C₁) (hP2 : ‖P - 1‖ ≤ C₂ * ((1 - t) * r ^ 2 + t * r)) :
    ‖w ^ n * (1 - w) ^ (-(1 / 2 : ℂ)) * w' * ((1 - w₁) ^ (-(1 / 2 : ℂ)) * P - 1)‖ ≤
      (1 + 2 * Real.pi) * Real.sqrt r *
        (C₁ * 16 * (t ^ (-(1 / 2 : ℝ)) + (1 - t) ^ (-(1 / 2 : ℝ))) +
          C₂ * 2 * (1 - t) ^ (-(1 / 2 : ℝ))) := by
  set ρ := (1 - t) * r ^ 2 + t * r
  have hr_sq : r ^ 2 < r := by nlinarith only [hr0, hr18]
  have hρ_gt : r ^ 2 < ρ := by dsimp only [ρ]; nlinarith only [hr_sq, ht.1]
  have hρ_pos : 0 < ρ := (sq_pos_of_pos hr0).trans hρ_gt
  have hρ_lt : ρ < r := by dsimp only [ρ]; nlinarith only [hr_sq, ht.2]
  have hw_lt : ‖w‖ < 1 := by rw [hw, div_lt_one hr0]; exact hρ_lt
  have hw₁_lt : ‖w₁‖ < 1 := by rw [hw₁, div_lt_one hρ_pos]; exact hρ_gt
  have h1mw : 1 - ‖w‖ = (1 - t) * (1 - r) := by rw [hw]; dsimp only [ρ]; field_simp [hr0.ne']; ring
  have h1mw₁ : 1 - ‖w₁‖ = t * (r - r ^ 2) / ρ := by
    rw [hw₁]; field_simp [hρ_pos.ne']; dsimp only [ρ]; ring
  have ht_nn : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.1.le _
  have h1mt_nn : 0 ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
  have hsq1mt : ‖(1 - w) ^ (-(1 / 2 : ℂ))‖ ≤ 2 * (1 - t) ^ (-(1 / 2 : ℝ)) :=
    (cuspII_norm_one_sub_cpow_neg_half_le hw_lt).trans
      (inv_sqrt_one_sub_le_two_rpow (by linarith only [hr18]) ht h1mw)
  set f₁ : ℂ := (1 - w₁) ^ (-(1 / 2 : ℂ))
  have hf1_le : ‖f₁ - 1‖ ≤ 4 * Real.sqrt 2 * Real.sqrt r * t ^ (-(1 / 2 : ℝ)) := by
    have hrr : (1 / 2 : ℝ) * r ≤ r - r ^ 2 := by nlinarith only [hr0, hr18]
    have hrr_pos : 0 < r - r ^ 2 := by linarith only [hr0, hrr]
    have hden_ge := Real.sqrt_le_sqrt <| mul_le_mul (mul_le_mul_of_nonneg_left hrr ht.1.le)
      hρ_gt.le (sq_nonneg r) (mul_nonneg ht.1.le hrr_pos.le)
    have hden_eq : Real.sqrt (t * ((1 / 2 : ℝ) * r) * r ^ 2) =
        (Real.sqrt 2)⁻¹ * (Real.sqrt t * (r * Real.sqrt r)) := by
      rw [show t * ((1 / 2 : ℝ) * r) * r ^ 2 = (1 / 2 : ℝ) * (t * (r ^ 2 * r)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_mul ht.1.le, Real.sqrt_mul (sq_nonneg r),
        Real.sqrt_sq hr0.le, one_div, Real.sqrt_inv]
    have hpos_lhs : 0 < (Real.sqrt 2)⁻¹ * (Real.sqrt t * (r * Real.sqrt r)) :=
      mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr two_pos))
        (mul_pos (Real.sqrt_pos.mpr ht.1) (mul_pos hr0 (Real.sqrt_pos.mpr hr0)))
    have hquot_eq : (r ^ 2 / ρ) / Real.sqrt (t * (r - r ^ 2) / ρ) =
        r ^ 2 / Real.sqrt (t * (r - r ^ 2) * ρ) := by
      rw [Real.sqrt_div (mul_nonneg ht.1.le hrr_pos.le),
        Real.sqrt_mul (mul_nonneg ht.1.le hrr_pos.le)]
      have hsρ : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ_pos
      have hsn : 0 < Real.sqrt (t * (r - r ^ 2)) := Real.sqrt_pos.mpr (mul_pos ht.1 hrr_pos)
      field_simp [hρ_pos.ne', hsρ.ne', hsn.ne']; rw [Real.sq_sqrt hρ_pos.le]
    calc ‖f₁ - 1‖ ≤ 4 * (r ^ 2 / ρ) / Real.sqrt (t * (r - r ^ 2) / ρ) := by
          have h1 := norm_one_sub_cpow_neg_half_sub_one_le_mul hw₁_lt
          rw [h1mw₁, hw₁] at h1; exact h1
      _ = 4 * (r ^ 2 / Real.sqrt (t * (r - r ^ 2) * ρ)) := by rw [mul_div_assoc, hquot_eq]
      _ ≤ 4 * (r ^ 2 / ((Real.sqrt 2)⁻¹ * (Real.sqrt t * (r * Real.sqrt r)))) :=
          mul_le_mul_of_nonneg_left (hden_eq ▸ div_le_div_of_nonneg_left (sq_nonneg r)
            (hden_eq ▸ hpos_lhs) hden_ge) (by norm_num)
      _ = 4 * Real.sqrt 2 * Real.sqrt r * t ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
          have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
          have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
          have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
          field_simp [hs2.ne', hst.ne', hsr.ne', hr0.ne']; rw [Real.sq_sqrt hr0.le]
  have hf1_f2 : ‖(1 - w) ^ (-(1 / 2 : ℂ))‖ * ‖f₁ - 1‖ ≤
      16 * Real.sqrt r * (t ^ (-(1 / 2 : ℝ)) + (1 - t) ^ (-(1 / 2 : ℝ))) := by
    rcases le_or_gt t (1 / 2) with hth | hth
    · have hf2_le : ‖(1 - w) ^ (-(1 / 2 : ℂ))‖ ≤ 2 :=
        (cuspII_norm_one_sub_cpow_neg_half_le hw_lt).trans
          (inv_sqrt_one_sub_le_two_of_le_half hr18 hth h1mw)
      have hsq2 : Real.sqrt 2 ≤ 2 := by
        nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      have h1 := mul_le_mul_of_nonneg_right hsq2 (mul_nonneg (Real.sqrt_nonneg r) ht_nn)
      have h2 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (Real.sqrt_nonneg r)) h1mt_nn
      have hm := mul_le_mul hf2_le hf1_le (norm_nonneg _) zero_le_two
      linarith only [hm, h1, h2]
    · have ht_inv : t ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 := by
        rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
        exact (inv_anti₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt hth.le)).trans_eq
          (by rw [one_div, Real.sqrt_inv, inv_inv])
      have hf1_c : ‖f₁ - 1‖ ≤ 8 * Real.sqrt r :=
        (hf1_le.trans (mul_le_mul_of_nonneg_left ht_inv
          (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)) (Real.sqrt_nonneg r)))
          ).trans_eq (by
            rw [show 4 * Real.sqrt 2 * Real.sqrt r * Real.sqrt 2 =
              4 * (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt r by ring,
              Real.mul_self_sqrt (by norm_num)]; ring)
      have h2 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (Real.sqrt_nonneg r)) ht_nn
      have hm := mul_le_mul hsq1mt hf1_c (norm_nonneg _) (mul_nonneg zero_le_two h1mt_nn)
      linarith only [hm, h2]
  have hP_sub : ‖P - 1‖ ≤ C₂ * Real.sqrt r := by
    have hr_le_sq : r ≤ Real.sqrt r := by
      nlinarith only [Real.sq_sqrt hr0.le, Real.sqrt_nonneg r, hr18]
    exact hP2.trans (mul_le_mul_of_nonneg_left (hρ_lt.le.trans hr_le_sq) hC₂.le)
  have hH_mul : ‖(1 - w) ^ (-(1 / 2 : ℂ))‖ * ‖f₁ * P - 1‖ ≤
      Real.sqrt r * (C₁ * 16 * (t ^ (-(1 / 2 : ℝ)) + (1 - t) ^ (-(1 / 2 : ℝ))) +
        C₂ * 2 * (1 - t) ^ (-(1 / 2 : ℝ))) := by
    calc ‖(1 - w) ^ (-(1 / 2 : ℂ))‖ * ‖f₁ * P - 1‖
        ≤ ‖(1 - w) ^ (-(1 / 2 : ℂ))‖ * (‖f₁ - 1‖ * ‖P‖ + ‖P - 1‖) := by
          rw [show f₁ * P - 1 = (f₁ - 1) * P + (P - 1) by ring]
          exact mul_le_mul_of_nonneg_left
            ((norm_add_le _ _).trans_eq (by rw [norm_mul])) (norm_nonneg _)
      _ = (‖(1 - w) ^ (-(1 / 2 : ℂ))‖ * ‖f₁ - 1‖) * ‖P‖ +
            ‖(1 - w) ^ (-(1 / 2 : ℂ))‖ * ‖P - 1‖ := by ring
      _ ≤ (16 * Real.sqrt r * (t ^ (-(1 / 2 : ℝ)) + (1 - t) ^ (-(1 / 2 : ℝ)))) * C₁ +
            (2 * (1 - t) ^ (-(1 / 2 : ℝ))) * (C₂ * Real.sqrt r) :=
          add_le_add (mul_le_mul hf1_f2 hP1 (norm_nonneg _)
              (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg r))
                (add_nonneg ht_nn h1mt_nn)))
            (mul_le_mul hsq1mt hP_sub (norm_nonneg _) (mul_nonneg zero_le_two h1mt_nn))
      _ = _ := by ring
  calc ‖w ^ n * (1 - w) ^ (-(1 / 2 : ℂ)) * w' * (f₁ * P - 1)‖
      = ‖w‖ ^ n * ‖w'‖ * (‖(1 - w) ^ (-(1 / 2 : ℂ))‖ * ‖f₁ * P - 1‖) := by
        simp only [norm_mul, norm_pow]; ring
    _ ≤ (1 * (1 + 2 * Real.pi)) *
          (Real.sqrt r * (C₁ * 16 * (t ^ (-(1 / 2 : ℝ)) + (1 - t) ^ (-(1 / 2 : ℝ))) +
            C₂ * 2 * (1 - t) ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul (mul_le_mul (pow_le_one₀ (norm_nonneg _) hw_lt.le) hw' (norm_nonneg _)
          zero_le_one) hH_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (by linarith only [Real.pi_pos])
    _ = _ := by ring

/-- Repaired exact leading asymptotic of `B_{i.succ, 0}(λ) * C₀(λ)` as `λ → 0` (Lemmas 8.2 & 7.3):
`B_{i.succ, 0}(λ) * C₀(λ) + 2 * cuspIIBeta i.val * λ^(i.val + 1) = O(‖λ‖^(i.val + 3/2))`. -/
theorem cuspII_periodB_succ_zero_mul_const_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (i : Fin (g - 1)) :
    (fun lam : ℂ ↦
        Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ *
          cuspIILeadingConst hg a lam +
        2 * (cuspIIBeta i.val : ℂ) * lam ^ (i.val + 1))
      =O[𝓝[≠] 0] (fun lam : ℂ ↦ ‖lam‖ ^ ((i.val : ℝ) + 3 / 2)) := by
  obtain ⟨δ, hδ, C₁, C₂, _, hC₂, hP⟩ :=
    cuspII_norm_prod_one_sub_cpow_neg_half_bounds a ha.1
  have hball_mem : Metric.ball (0 : ℂ) (min (1 / 8) (min δ ‖a ⟨0, by omega⟩‖)) ∈ 𝓝 (0 : ℂ) :=
    Metric.ball_mem_nhds 0 (lt_min (by norm_num) (lt_min hδ (ha.1 ⟨0, by omega⟩)))
  refine Asymptotics.IsBigO.of_bound
    (2 * (Real.sqrt 2 + (1 + 2 * Real.pi) * (C₁ * 64 + C₂ * 4))) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds hball_mem, eventually_cuspII_ordered hg ha]
    with lam hlam_ne hball ⟨hlam0, _, _, hord⟩
  rw [mem_ball_zero_iff] at hball
  have hlam18 : ‖lam‖ < 1 / 8 := lt_of_lt_of_le hball (min_le_left _ _)
  have hlam1 : ‖lam‖ < 1 := by linarith
  have hlamδ : ‖lam‖ < δ := lt_of_lt_of_le hball ((min_le_right _ _).trans (min_le_left _ _))
  have hlama : ‖lam‖ < ‖a ⟨0, by omega⟩‖ :=
    lt_of_lt_of_le hball ((min_le_right _ _).trans (min_le_right _ _))
  have ha_lt : ∀ k : Fin (2 * g - 2), ‖lam‖ < ‖a k‖ := fun k ↦
    hlama.trans_le (ha.2.monotone (show (⟨0, by omega⟩ : Fin (2 * g - 2)) ≤ k from Nat.zero_le _))
  have hC₀_ne : cuspIILeadingConst hg a lam ≠ 0 :=
    cuspIILeadingConst_ne_zero hg ha hlam0 hlam1 hlama
  set r := ‖lam‖
  let γ : ℝ → ℂ := Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨1, by omega⟩
  let γ' : ℝ → ℂ := Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨1, by omega⟩
  let w : ℝ → ℂ := fun t ↦ γ t / lam
  let w' : ℝ → ℂ := fun t ↦ γ' t / lam
  let H : ℝ → ℂ := fun t ↦
    (1 - lam ^ 2 / γ t) ^ (-(1 / 2 : ℂ)) *
      ∏ k : Fin (2 * g - 2), (1 - γ t / a k) ^ (-(1 / 2 : ℂ))
  have hcongr_ae : ∀ᵐ t ∂volume.restrict (Ι (0 : ℝ) 1),
      (γ t) ^ (i.val + 1) / Hyperelliptic.spiralSqrt 1 (cuspIIRoots a lam) (γ t) * γ' t *
        cuspIILeadingConst hg a lam =
        lam ^ (i.val + 1) * (w t ^ i.val * (1 - w t) ^ (-(1 / 2 : ℂ)) * w' t * H t) := by
    filter_upwards [ae_Ioo_uIoc] with t ht
    have hnb := innerSeg_norm_bounds hg a hlam0 hlam1 ht
    have hγ_ne : γ t ≠ 0 := norm_pos_iff.mp ((sq_pos_of_pos hlam0).trans hnb.1)
    have hfac := innerSeg_inv_spiralSqrt_eq hg hord hlam0 hlam1 hC₀_ne ha_lt ht
    dsimp only [w, w', H]
    calc (γ t) ^ (i.val + 1) / Hyperelliptic.spiralSqrt 1 (cuspIIRoots a lam) (γ t) * γ' t *
          cuspIILeadingConst hg a lam
        = (γ t) ^ (i.val + 1) *
            (cuspIILeadingConst hg a lam / Hyperelliptic.spiralSqrt 1 (cuspIIRoots a lam) (γ t)) *
            γ' t := by ring
      _ = _ := by
          have hlam0_ne : lam ≠ 0 := hlam_ne
          rw [hfac, div_pow, pow_succ (γ t) i.val, pow_succ lam i.val]
          dsimp only [γ] at hγ_ne ⊢; field_simp [hγ_ne, hlam0_ne]
  have hB_eq : Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ *
      cuspIILeadingConst hg a lam =
      (-2 : ℂ) * lam ^ (i.val + 1) *
        ∫ t in (0 : ℝ)..1, w t ^ i.val * (1 - w t) ^ (-(1 / 2 : ℂ)) * w' t * H t := by
    rw [Hyperelliptic.periodB_apply, mul_assoc, ← intervalIntegral.integral_mul_const,
      mul_assoc (-2 : ℂ), ← intervalIntegral.integral_const_mul (lam ^ (i.val + 1))]
    exact congrArg ((-2 : ℂ) * ·)
      (intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hcongr_ae))
  have hint_full : IntervalIntegrable
      (fun t : ℝ ↦ w t ^ i.val * (1 - w t) ^ (-(1 / 2 : ℂ)) * w' t * H t) volume 0 1 := by
    refine (((Hyperelliptic.intervalIntegrable_periodB (c := 1) one_ne_zero hord
      ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩).mul_const (cuspIILeadingConst hg a lam)).const_mul
      (lam ^ (i.val + 1))⁻¹).congr_ae ?_
    filter_upwards [hcongr_ae] with t ht
    change (lam ^ (i.val + 1))⁻¹ * _ = _; rw [ht, inv_mul_cancel_left₀ (pow_ne_zero _ hlam_ne)]
  obtain ⟨ht_int, h1mt_int, ht_val, h1mt_val⟩ := intervalIntegrable_rpow_neg_half
  have hw_lt_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1, ‖w t‖ < 1 := fun t ht ↦ by
    dsimp only [w]; rw [norm_div, div_lt_one hlam0]
    exact (innerSeg_norm_bounds hg a hlam0 hlam1 ht).2
  have hint_main : IntervalIntegrable
      (fun t : ℝ ↦ w t ^ i.val * (1 - w t) ^ (-(1 / 2 : ℂ)) * w' t) volume 0 1 := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ w t ^ i.val * (1 - w t) ^ (-(1 / 2 : ℂ)) * w' t)
        (volume.restrict (Ι (0 : ℝ) 1)) := by
      have hcont : ContinuousOn
          (fun t : ℝ ↦ w t ^ i.val * (1 - w t) ^ (-(1 / 2 : ℂ)) * w' t) (Ioo 0 1) := by
        intro t ht
        have hw_cont : Continuous w := (Hyperelliptic.continuous_spiralSeg _ _).div_const lam
        have hw'_cont : Continuous w' := (Hyperelliptic.continuous_spiralSegDeriv _ _).div_const lam
        have hcpow : ContinuousAt (fun s : ℝ ↦ (1 - w s) ^ (-(1 / 2 : ℂ))) t :=
          (((hasDerivAt_const (w t) (1 : ℂ)).fun_sub (hasDerivAt_id (w t))).cpow_const
            (one_sub_mem_slitPlane_of_norm_lt_one (hw_lt_Ioo t ht))).continuousAt.comp
            hw_cont.continuousAt
        exact (((hw_cont.pow i.val).continuousAt.mul hcpow).mul
          hw'_cont.continuousAt).continuousWithinAt
      rw [show volume.restrict (Ι (0 : ℝ) 1) = volume.restrict (Ioo 0 1) by
        rw [Set.uIoc_of_le zero_le_one]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    refine (h1mt_int.const_mul (2 * (1 + 2 * Real.pi))).mono_fun' hmeas ?_
    filter_upwards [ae_Ioo_uIoc] with t ht
    have hw_lt := hw_lt_Ioo t ht
    have hlam_norm_ne : ‖lam‖ ≠ 0 := hlam0.ne'
    have hsq := (cuspII_norm_one_sub_cpow_neg_half_le hw_lt).trans
      (inv_sqrt_one_sub_le_two_rpow (by linarith : ‖lam‖ < 1 / 2) ht (by
        dsimp only [w]; rw [norm_div, innerSeg_norm hg a lam (Ioo_subset_Icc_self ht)]
        field_simp [hlam_norm_ne]; ring))
    rw [norm_mul, norm_mul, norm_pow]
    exact (mul_le_mul (mul_le_mul (pow_le_one₀ (norm_nonneg _) hw_lt.le) hsq (norm_nonneg _)
      zero_le_one) (norm_innerSegDeriv_div_lam_le hg a hlam0 hlam1 (Ioo_subset_Icc_self ht))
      (norm_nonneg _) (mul_nonneg zero_le_one (mul_nonneg zero_le_two
        (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)))).trans_eq (by ring)
  have hmain_val : (∫ t in (0 : ℝ)..1, w t ^ i.val * (1 - w t) ^ (-(1 / 2 : ℂ)) * w' t) =
      -cuspIIBetaPrim i.val lam := by
    have hw1 : w 1 = 1 := by
      dsimp only [w, γ]; rw [Hyperelliptic.spiralSeg_one]
      change cuspIIRoots a lam ⟨2, by omega⟩ / lam = 1
      rw [cuspIIRoots_two (by omega : 1 ≤ g), div_self hlam_ne]
    have hw0 : w 0 = lam := by
      dsimp only [w, γ]; rw [Hyperelliptic.spiralSeg_zero]
      change cuspIIRoots a lam ⟨1, by omega⟩ / lam = lam
      rw [cuspIIRoots_one (by omega : 1 ≤ g), sq, mul_div_cancel_right₀ _ hlam_ne]
    have hcont : ContinuousOn (fun t : ℝ ↦ cuspIIBetaPrim i.val (w t)) (Icc 0 1) := by
      intro t ht
      have hw_cont : Continuous w := (Hyperelliptic.continuous_spiralSeg _ _).div_const lam
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact ((hw1 ▸ continuousAt_cuspIIBetaPrim_one i.val).comp
          hw_cont.continuousAt).continuousWithinAt
      · have hw_lt : ‖w t‖ < 1 := by
          dsimp only [w]; rw [norm_div, innerSeg_norm hg a lam ht, div_lt_one hlam0]
          have : ‖lam‖ ^ 2 < ‖lam‖ := by nlinarith
          nlinarith [ht.1]
        exact ((hasDerivAt_cuspIIBetaPrim hw_lt).continuousAt.comp
          hw_cont.continuousAt).continuousWithinAt
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ cuspIIBetaPrim i.val (w s))
          (w t ^ i.val * (1 - w t) ^ (-(1 / 2 : ℂ)) * w' t) t := fun t ht ↦
      (hasDerivAt_cuspIIBetaPrim (hw_lt_Ioo t ht)).comp t
        ((Hyperelliptic.hasDerivAt_spiralSeg (cuspIIRoots a lam) ⟨1, by omega⟩ t).div_const lam)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint_main,
      hw1, hw0, cuspIIBetaPrim_one, zero_sub]
  have herr_le : ‖∫ t in (0 : ℝ)..1,
      w t ^ i.val * (1 - w t) ^ (-(1 / 2 : ℂ)) * w' t * (H t - 1)‖ ≤
      (1 + 2 * Real.pi) * (C₁ * 64 + C₂ * 4) * Real.sqrt r := by
    have hint_err : IntervalIntegrable
        (fun t : ℝ ↦ w t ^ i.val * (1 - w t) ^ (-(1 / 2 : ℂ)) * w' t * (H t - 1)) volume 0 1 :=
      (hint_full.sub hint_main).congr fun _ _ ↦ by ring
    let Efun : ℝ → ℝ := fun t ↦
      (1 + 2 * Real.pi) * Real.sqrt r *
        (C₁ * 16 * (t ^ (-(1 / 2 : ℝ)) + (1 - t) ^ (-(1 / 2 : ℝ))) +
          C₂ * 2 * (1 - t) ^ (-(1 / 2 : ℝ)))
    have hEfun_int : IntervalIntegrable Efun volume 0 1 :=
      (((ht_int.add h1mt_int).const_mul (C₁ * 16)).add
        (h1mt_int.const_mul (C₂ * 2))).const_mul ((1 + 2 * Real.pi) * Real.sqrt r)
    have hEfun_val : (∫ t in (0 : ℝ)..1, Efun t) =
        (1 + 2 * Real.pi) * (C₁ * 64 + C₂ * 4) * Real.sqrt r := by
      dsimp only [Efun]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((ht_int.add h1mt_int).const_mul (C₁ * 16))
          (h1mt_int.const_mul (C₂ * 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ht_int h1mt_int, ht_val, h1mt_val]; ring
    calc ‖∫ t in (0 : ℝ)..1, w t ^ i.val * (1 - w t) ^ (-(1 / 2 : ℂ)) * w' t * (H t - 1)‖
        ≤ ∫ t in (0 : ℝ)..1, ‖w t ^ i.val * (1 - w t) ^ (-(1 / 2 : ℂ)) * w' t * (H t - 1)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, Efun t := by
          refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_err.norm hEfun_int ?_
          filter_upwards [ae_Ioo_Icc] with t ht
          have hnb := innerSeg_norm_bounds hg a hlam0 hlam1 ht
          have hγ_norm := innerSeg_norm hg a lam (Ioo_subset_Icc_self ht)
          have hP_b := hP (γ t) (hnb.2.le.trans hlamδ.le)
          exact cuspII_Bsucc_alg_bound hlam0 hlam18 hC₂ ht i.val
            (by dsimp only [w]; rw [norm_div, hγ_norm])
            (norm_innerSegDeriv_div_lam_le hg a hlam0 hlam1 (Ioo_subset_Icc_self ht))
            (by rw [norm_div, norm_pow, hγ_norm])
            hP_b.2.1 (by rw [← hγ_norm]; exact hP_b.2.2)
      _ = _ := hEfun_val
  have hsplit : Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ *
      cuspIILeadingConst hg a lam + 2 * (cuspIIBeta i.val : ℂ) * lam ^ (i.val + 1) =
      (-2 : ℂ) * lam ^ (i.val + 1) *
        (-(cuspIIBetaPrim i.val lam + (cuspIIBeta i.val : ℂ)) +
          ∫ t in (0 : ℝ)..1, w t ^ i.val * (1 - w t) ^ (-(1 / 2 : ℂ)) * w' t * (H t - 1)) := by
    rw [hB_eq, show (∫ t in (0 : ℝ)..1, w t ^ i.val * (1 - w t) ^ (-(1 / 2 : ℂ)) * w' t * H t) =
        (∫ t in (0 : ℝ)..1, w t ^ i.val * (1 - w t) ^ (-(1 / 2 : ℂ)) * w' t) +
        (∫ t in (0 : ℝ)..1, w t ^ i.val * (1 - w t) ^ (-(1 / 2 : ℂ)) * w' t * (H t - 1)) from by
      rw [← intervalIntegral.integral_add hint_main
        ((hint_full.sub hint_main).congr fun _ _ ↦ by ring)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring, hmain_val]; ring
  rw [hsplit, norm_mul, norm_mul, norm_neg, norm_ofNat, norm_pow,
    Real.norm_of_nonneg (Real.rpow_nonneg hlam0.le _)]
  have hprim_le : ‖-(cuspIIBetaPrim i.val lam + (cuspIIBeta i.val : ℂ))‖ ≤
      Real.sqrt 2 * Real.sqrt r := by
    rw [norm_neg]
    have hr_le_sq : r ≤ Real.sqrt r := by nlinarith [Real.sq_sqrt hlam0.le, Real.sqrt_nonneg r]
    exact (norm_cuspIIBetaPrim_add_beta_le i.val (by linarith)).trans
      (mul_le_mul_of_nonneg_left hr_le_sq (Real.sqrt_nonneg 2))
  have hrpow : r ^ (i.val + 1) * Real.sqrt r = r ^ ((i.val : ℝ) + 3 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hlam0]; congr 1; push_cast; ring
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hprim_le herr_le))
    (by positivity)).trans_eq (by rw [← hrpow]; ring)

/-- Exact leading complex ratio for `B_{i.succ, 0}(λ)`:
`B_{i.succ, 0}(λ) * C₀(λ) / λ^(i.val + 1) → -2 * cuspIIBeta i.val` as `λ → 0`. -/
theorem cuspII_periodB_succ_zero_ratio_tendsto {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (i : Fin (g - 1)) :
    Tendsto (fun lam : ℂ ↦
        Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ *
          cuspIILeadingConst hg a lam / lam ^ (i.val + 1))
      (𝓝[≠] 0) (𝓝 (-2 * (cuspIIBeta i.val : ℂ))) := by
  have hdiv : (fun lam : ℂ ↦
      Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ *
        cuspIILeadingConst hg a lam / lam ^ (i.val + 1) + 2 * (cuspIIBeta i.val : ℂ))
      =O[𝓝[≠] 0] (fun lam : ℂ ↦ ‖lam‖ ^ ((1 : ℝ) / 2)) := by
    obtain ⟨C, hC⟩ := (cuspII_periodB_succ_zero_mul_const_isBigO hg ha i).bound
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [self_mem_nhdsWithin, hC] with lam hlam_ne hlam
    have hlam0 : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
    have hpow_ne : lam ^ (i.val + 1) ≠ 0 := pow_ne_zero _ hlam_ne
    have hrew : Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ *
          cuspIILeadingConst hg a lam / lam ^ (i.val + 1) + 2 * (cuspIIBeta i.val : ℂ) =
        (Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ *
          cuspIILeadingConst hg a lam + 2 * (cuspIIBeta i.val : ℂ) * lam ^ (i.val + 1)) /
          lam ^ (i.val + 1) := by field_simp [hpow_ne]
    rw [hrew, norm_div, norm_pow,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg lam) _)]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg lam) _)] at hlam
    have hsplit : ‖lam‖ ^ ((i.val : ℝ) + 3 / 2) = ‖lam‖ ^ ((1 : ℝ) / 2) * ‖lam‖ ^ (i.val + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hlam0]; congr 1; push_cast; ring
    rw [hsplit] at hlam
    rwa [div_le_iff₀ (pow_pos hlam0 _), mul_assoc C]
  have hsqrt0 : Tendsto (fun lam : ℂ ↦ ‖lam‖ ^ ((1 : ℝ) / 2)) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by norm_num : ((1 : ℝ) / 2) ≠ 0)] using
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0
    exact h1.comp (by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds)
  have hdiff0 := (hdiv.trans_tendsto hsqrt0).sub_const (2 * (cuspIIBeta i.val : ℂ))
  rw [show (0 : ℂ) - 2 * (cuspIIBeta i.val : ℂ) = -2 * (cuspIIBeta i.val : ℂ) by ring] at hdiff0
  exact hdiff0.congr fun _ ↦ add_sub_cancel_right _ _

/-- Repaired exact magnitude asymptotic of `B_{i.succ, 0}(λ)` (Lemmas 8.2 & 7.3):
`‖B_{i.succ, 0}(λ)‖ / ‖λ‖^(i.val + 1/2) → 2 * cuspIIBeta i.val / √‖outerPoly a 0‖`. -/
theorem cuspII_periodB_succ_zero_norm_tendsto {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (i : Fin (g - 1)) :
    Tendsto (fun lam : ℂ ↦
        ‖Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩‖ /
          ‖lam‖ ^ ((i.val : ℝ) + 1 / 2))
      (𝓝[≠] 0) (𝓝 (2 * cuspIIBeta i.val / Real.sqrt ‖outerPoly a 0‖)) := by
  have hrat := (cuspII_periodB_succ_zero_ratio_tendsto hg ha i).norm
  have hnorm_lim : ‖-2 * (cuspIIBeta i.val : ℂ)‖ = 2 * cuspIIBeta i.val := by
    rw [norm_mul, norm_neg, norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (cuspIIBeta_pos i.val)]
  rw [hnorm_lim] at hrat
  have hball_mem : Metric.ball (0 : ℂ) (min 1 ‖a ⟨0, by omega⟩‖) ∈ 𝓝 (0 : ℂ) :=
    Metric.ball_mem_nhds 0 (lt_min one_pos (ha.1 ⟨0, by omega⟩))
  refine (hrat.div_const (Real.sqrt ‖outerPoly a 0‖)).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hball_mem] with lam hlam_ne hball
  rw [mem_ball_zero_iff] at hball
  have hlam0 : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  have hC₀ := norm_cuspIILeadingConst hg ha hlam0 (lt_of_lt_of_le hball (min_le_left _ _))
    (lt_of_lt_of_le hball (min_le_right _ _))
  have hP0 : 0 < Real.sqrt ‖outerPoly a 0‖ :=
    Real.sqrt_pos.mpr (norm_pos_iff.mpr (outerPoly_zero_ne_zero ha))
  rw [norm_div, norm_mul, norm_pow, hC₀, Real.sqrt_mul hlam0.le,
    show ‖lam‖ ^ ((i.val : ℝ) + 1 / 2) = ‖lam‖ ^ (i.val + 1) / Real.sqrt ‖lam‖ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_sub hlam0]; congr 1; push_cast; ring]
  field_simp [hP0.ne', (Real.sqrt_pos.mpr hlam0).ne', (pow_pos hlam0 (i.val + 1)).ne']

/-- Precise `O(‖λ‖^(i.val + 1/2))` bound on `B_{i.succ, 0}(λ)`. -/
theorem cuspII_periodB_succ_zero_isBigO {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (i : Fin (g - 1)) :
    (fun lam : ℂ ↦
        Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] 0] (fun lam : ℂ ↦ ‖lam‖ ^ ((i.val : ℝ) + 1 / 2)) := by
  set L := 2 * cuspIIBeta i.val / Real.sqrt ‖outerPoly a 0‖
  refine Asymptotics.IsBigO.of_bound (L + 1) ?_
  filter_upwards [self_mem_nhdsWithin, (cuspII_periodB_succ_zero_norm_tendsto hg ha i).eventually
    (ge_mem_nhds (by linarith : L < L + 1))] with lam hlam_ne hle
  have hpow_pos : 0 < ‖lam‖ ^ ((i.val : ℝ) + 1 / 2) :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hlam_ne) _
  rw [Real.norm_of_nonneg hpow_pos.le]; exact (div_le_iff₀ hpow_pos).mp hle

/-- Uniform `O(‖λ‖^(1/2))` bound on `B_{i.succ, 0}(λ)` for every `i : Fin (g - 1)`. -/
theorem cuspII_periodB_succ_zero_isBigO_half {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (i : Fin (g - 1)) :
    (fun lam : ℂ ↦
        Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      =O[𝓝[≠] 0] (fun lam : ℂ ↦ ‖lam‖ ^ ((1 : ℝ) / 2)) := by
  refine (cuspII_periodB_succ_zero_isBigO hg ha i).trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with lam hlam_ne hball
  rw [mem_ball_zero_iff] at hball
  have hlam0 : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hlam0.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hlam0.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hlam0 hball.le
    (by linarith [Nat.cast_nonneg (α := ℝ) i.val])

end PeriodBSuccZero

/-! ### 4. Outer $B$-period columns `B_{0, m.succ}(λ)` and `B_{i.succ, m.succ}(λ)` -/

section PeriodBOuterCols

private lemma norm_cuspNormRoots_outer_seg_gt {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (m : Fin (g - 1)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖a ⟨0, by omega⟩‖ <
      ‖Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t‖ := by
  have hmem := Hyperelliptic.norm_spiralSeg_mem_Ioo (isOrderedModuli_cuspNormRoots ha)
    ⟨2 * m.val + 1, by omega⟩ ht
  have hleft : ‖a ⟨0, by omega⟩‖ ≤
      ‖cuspNormRoots a (⟨2 * m.val + 1, by omega⟩ : Fin (2 * (g - 1))).castSucc‖ := by
    change ‖a ⟨0, by omega⟩‖ ≤ ‖cuspNormRoots a ⟨(⟨2 * m.val, by omega⟩ : Fin (2 * g - 2)).val + 1,
      by omega⟩‖
    rw [cuspNormRoots_succ]
    exact ha.2.monotone (show (⟨0, by omega⟩ : Fin (2 * g - 2)) ≤ ⟨2 * m.val, by omega⟩ from
      Nat.zero_le _)
  exact lt_of_le_of_lt hleft hmem.1

private lemma outerSeg_periodB_sub_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (row : Fin g) (m : Fin (g - 1)) (f₀ : ℝ → ℂ)
    (hf₀_int : IntervalIntegrable f₀ volume 0 1)
    (hf₀_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      let γ₀ := Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t
      let γ₀' := Hyperelliptic.spiralSegDeriv (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t
      γ₀ ^ row.val / (γ₀ * Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) γ₀) * γ₀' = f₀ t) :
    (fun lam : ℂ ↦
        Hyperelliptic.periodB 1 (cuspIIRoots a lam) row ⟨m.val + 1, by omega⟩ -
          (-2 : ℂ) * ∫ t in (0 : ℝ)..1, f₀ t)
      =O[𝓝[≠] 0] (fun lam : ℂ ↦ ‖lam‖) := by
  have hord0 := isOrderedModuli_cuspNormRoots ha
  set k₀ : Fin (2 * (g - 1)) := ⟨2 * m.val + 1, by omega⟩
  let γ₀ : ℝ → ℂ := Hyperelliptic.spiralSeg (cuspNormRoots a) k₀
  let γ₀' : ℝ → ℂ := Hyperelliptic.spiralSegDeriv (cuspNormRoots a) k₀
  set I₀ : ℝ := ∫ t in (0 : ℝ)..1, ‖f₀ t‖
  have hball_mem : Metric.ball (0 : ℂ) (min (1 / 2) (‖a ⟨0, by omega⟩‖ / 2)) ∈ 𝓝 (0 : ℂ) :=
    Metric.ball_mem_nhds 0 (lt_min (by norm_num) (half_pos (ha.1 ⟨0, by omega⟩)))
  refine Asymptotics.IsBigO.of_bound (2 * ((2 * Real.sqrt 2 + 2) / ‖a ⟨0, by omega⟩‖) * I₀) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds hball_mem, eventually_cuspII_ordered hg ha]
    with lam hlam_ne hball ⟨hlam0, _, _, hord⟩
  rw [mem_ball_zero_iff] at hball
  have hlam12 : ‖lam‖ < 1 / 2 := lt_of_lt_of_le hball (min_le_left _ _)
  have hlama2 : ‖lam‖ < ‖a ⟨0, by omega⟩‖ / 2 := lt_of_lt_of_le hball (min_le_right _ _)
  have hlama : ‖lam‖ < ‖a ⟨0, by omega⟩‖ := by linarith [ha.1 ⟨0, by omega⟩]
  have hseg := spiralSeg_cuspIIRoots_outer_eq hg a lam k₀ (by simp [k₀])
  have hidx : (⟨2 * (m.val + 1) + 1, by omega⟩ : Fin (2 * g)) = ⟨k₀.val + 2, by omega⟩ :=
    Fin.ext (by simp [k₀]; omega)
  let γlam : ℝ → ℂ := Hyperelliptic.spiralSeg (cuspIIRoots a lam) ⟨2 * (m.val + 1) + 1, by omega⟩
  let γlam' : ℝ → ℂ :=
    Hyperelliptic.spiralSegDeriv (cuspIIRoots a lam) ⟨2 * (m.val + 1) + 1, by omega⟩
  have hflam_int :=
    Hyperelliptic.intervalIntegrable_periodB (c := 1) one_ne_zero hord row ⟨m.val + 1, by omega⟩
  rw [Hyperelliptic.periodB_apply, ← mul_sub, ← intervalIntegral.integral_sub hflam_int hf₀_int,
    norm_mul, norm_neg, norm_ofNat, Real.norm_of_nonneg hlam0.le]
  have hdiff_bound : ‖∫ t in (0 : ℝ)..1,
      ((γlam t) ^ row.val / Hyperelliptic.spiralSqrt 1 (cuspIIRoots a lam) (γlam t) * γlam' t -
        f₀ t)‖ ≤ ((2 * Real.sqrt 2 + 2) / ‖a ⟨0, by omega⟩‖) * ‖lam‖ * I₀ := by
    calc _ ≤ ∫ t in (0 : ℝ)..1,
            ‖(γlam t) ^ row.val / Hyperelliptic.spiralSqrt 1 (cuspIIRoots a lam) (γlam t) *
              γlam' t - f₀ t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1,
            (((2 * Real.sqrt 2 + 2) / ‖a ⟨0, by omega⟩‖) * ‖lam‖) * ‖f₀ t‖ := by
          refine intervalIntegral.integral_mono_ae_restrict zero_le_one
            (hflam_int.sub hf₀_int).norm (hf₀_int.norm.const_mul _) ?_
          filter_upwards [ae_Ioo_Icc] with t ht
          have hgt := norm_cuspNormRoots_outer_seg_gt hg ha m ht
          have hγ₀_ne : γ₀ t ≠ 0 := norm_pos_iff.mp ((ha.1 ⟨0, by omega⟩).trans hgt)
          have hfac := spiralSqrt_cuspIIRoots_outer_eq hg ha hlam0 (by linarith) hlama hgt
          have hsq0_ne : Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) (γ₀ t) ≠ 0 :=
            Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hord0
              (Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hord0 m
                (Hyperelliptic.norm_spiralSeg_mem_Ioo hord0 k₀ ht))
          have hsq1_ne : (1 - lam ^ 2 / γ₀ t) ^ ((1 : ℂ) / 2) ≠ 0 :=
            cpow_half_one_sub_ne_zero (by
              rw [norm_div, norm_pow, div_lt_one ((ha.1 ⟨0, by omega⟩).trans hgt)]
              nlinarith [ha.1 ⟨0, by omega⟩])
          have hsq2_ne : (1 - lam / γ₀ t) ^ ((1 : ℂ) / 2) ≠ 0 :=
            cpow_half_one_sub_ne_zero (by
              rw [norm_div, div_lt_one ((ha.1 ⟨0, by omega⟩).trans hgt)]; linarith)
          have heq : (γlam t) ^ row.val /
              Hyperelliptic.spiralSqrt 1 (cuspIIRoots a lam) (γlam t) * γlam' t - f₀ t =
              ((1 - lam ^ 2 / γ₀ t) ^ (-(1 / 2 : ℂ)) * (1 - lam / γ₀ t) ^ (-(1 / 2 : ℂ)) - 1) *
                f₀ t := by
            dsimp only [γlam, γlam']; rw [hidx, hseg.1, hseg.2, hfac, ← hf₀_eq t ht]
            dsimp only [γ₀, γ₀', k₀]; simp only [cuspII_cpow_neg_half_eq_inv]
            field_simp [hγ₀_ne, hsq0_ne, hsq1_ne, hsq2_ne]
          rw [heq, norm_mul]
          exact mul_le_mul_of_nonneg_right
            (cuspII_norm_outer_two_factors_sub_one_le (ha.1 ⟨0, by omega⟩) (by linarith : ‖lam‖ ≤ 1)
              hlama2.le hgt.le) (norm_nonneg _)
      _ = ((2 * Real.sqrt 2 + 2) / ‖a ⟨0, by omega⟩‖) * ‖lam‖ * I₀ := by
          rw [intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hdiff_bound zero_le_two).trans_eq (by ring)

/-- `O(‖λ‖)` convergence of the outer first-row $B$-period `B_{0, m.succ}(λ)` to
`cuspIIB0Col a m` as `λ → 0`. -/
theorem cuspII_periodB_zero_succ_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (m : Fin (g - 1)) :
    (fun lam : ℂ ↦
        Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩ -
          cuspIIB0Col a m)
      =O[𝓝[≠] 0] (fun lam : ℂ ↦ ‖lam‖) := by
  have hord0 := isOrderedModuli_cuspNormRoots ha
  set k₀ : Fin (2 * (g - 1)) := ⟨2 * m.val + 1, by omega⟩
  let γ₀ : ℝ → ℂ := Hyperelliptic.spiralSeg (cuspNormRoots a) k₀
  let γ₀' : ℝ → ℂ := Hyperelliptic.spiralSegDeriv (cuspNormRoots a) k₀
  let f₀ : ℝ → ℂ := fun t ↦ (γ₀ t)⁻¹ / Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) (γ₀ t) * γ₀' t
  have hγ₀_ge : ∀ t ∈ Icc (0 : ℝ) 1, ‖a ⟨0, by omega⟩‖ ≤ ‖γ₀ t‖ := fun t ht ↦ by
    rw [Hyperelliptic.norm_spiralSeg_eq _ _ ht]
    have h1 : ‖a ⟨0, by omega⟩‖ ≤ ‖cuspNormRoots a k₀.castSucc‖ := by
      change ‖a ⟨0, by omega⟩‖ ≤
        ‖cuspNormRoots a ⟨(⟨2 * m.val, by omega⟩ : Fin (2 * g - 2)).val + 1, by omega⟩‖
      rw [cuspNormRoots_succ]
      exact ha.2.monotone (show (⟨0, by omega⟩ : Fin (2 * g - 2)) ≤ ⟨2 * m.val, by omega⟩ from
        Nat.zero_le _)
    have h2 : ‖a ⟨0, by omega⟩‖ ≤ ‖cuspNormRoots a k₀.succ‖ :=
      h1.trans (hord0 Fin.castSucc_lt_succ).le
    nlinarith [ht.1, ht.2]
  have hf₀_int : IntervalIntegrable f₀ volume 0 1 := by
    have hinv_cont : ContinuousOn (fun t : ℝ ↦ (γ₀ t)⁻¹) (uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact (Hyperelliptic.continuous_spiralSeg _ _).continuousOn.inv₀ fun t ht ↦
        norm_pos_iff.mp ((ha.1 ⟨0, by omega⟩).trans_le (hγ₀_ge t ht))
    exact ((Hyperelliptic.intervalIntegrable_periodB (c := 1) one_ne_zero hord0
      ⟨0, by omega⟩ m).continuousOn_mul hinv_cont).congr fun t _ ↦ by
      simp only [f₀, pow_zero, one_div]; ring
  simpa only [cuspIIB0Col_def] using
    outerSeg_periodB_sub_isBigO hg ha ⟨0, by omega⟩ m f₀ hf₀_int fun t _ ↦ by
      dsimp only [f₀]; rw [pow_zero, div_mul_eq_div_div, one_div]

/-- `O(‖λ‖)` convergence of the outer block $B$-period `B_{i.succ, m.succ}(λ)` to the
normalization period `B_0 i m` as `λ → 0`. -/
theorem cuspII_periodB_succ_succ_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (i m : Fin (g - 1)) :
    (fun lam : ℂ ↦
        Hyperelliptic.periodB 1 (cuspIIRoots a lam) ⟨i.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
          Hyperelliptic.periodB 1 (cuspNormRoots a) i m)
      =O[𝓝[≠] 0] (fun lam : ℂ ↦ ‖lam‖) := by
  have hord0 := isOrderedModuli_cuspNormRoots ha
  set k₀ : Fin (2 * (g - 1)) := ⟨2 * m.val + 1, by omega⟩
  let γ₀ : ℝ → ℂ := Hyperelliptic.spiralSeg (cuspNormRoots a) k₀
  let γ₀' : ℝ → ℂ := Hyperelliptic.spiralSegDeriv (cuspNormRoots a) k₀
  let f₀ : ℝ → ℂ := fun t ↦
    (γ₀ t) ^ i.val / Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) (γ₀ t) * γ₀' t
  simpa only [Hyperelliptic.periodB_apply] using
    outerSeg_periodB_sub_isBigO hg ha ⟨i.val + 1, by omega⟩ m f₀
      (Hyperelliptic.intervalIntegrable_periodB (c := 1) one_ne_zero hord0 i m)
      fun t ht ↦ by
        have hγ₀_ne : γ₀ t ≠ 0 :=
          norm_pos_iff.mp ((ha.1 ⟨0, by omega⟩).trans (norm_cuspNormRoots_outer_seg_gt hg ha m ht))
        dsimp only [f₀]; rw [pow_succ', mul_div_mul_left _ _ hγ₀_ne]

end PeriodBOuterCols

end Papers.arxiv_2005_11826
