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

public import Papers.arxiv_2005_11826.NodalPeriods

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nodal Hyperelliptic $B$-Period Asymptotics

This module proves the $B$-period matrix asymptotics for the non-separating nodal hyperelliptic
family $X_\lambda : y^2 = x(x - \lambda)(x - 1) P(x)$ degenerating to its normalization
$Y : y^2 = (x - 1) P(x)$ as $\lambda \to 0$ ($\lambda \neq 0$), corresponding to Lemmas 3.3 and 4.2
of Robert Xin Dong, *Boundary asymptotics of the relative Bergman kernel metric for curves*
(`arXiv:2005.11826v3`).

## Main declarations

- **Entry `(0, 0)` logarithmic blowup**: `isBigO_nodal_periodB_00`.
- **Repaired column-`0` convergence**: `tendsto_nodal_periodB_succ_zero`.
- **Outer columns (`m + 1`)**: `isBigO_nodal_periodB_zero_succ`, `isBigO_nodal_periodB_succ_succ`.

## Source correspondence

Corresponds to Lemmas 3.3 and 4.2 in `main.tex` (`arXiv:2005.11826v3`).

## Formalization notes

- Lemmas 3.3 and 4.2 claim `B_{i, 1} → -2i / √(P(0))` for `2 ≤ i ≤ g`; the
  true limit is the exact integral `nodalBColLimit a i`, proved in
  `tendsto_nodal_periodB_succ_zero`.
-/

@[expose] public section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped Asymptotics BigOperators ComplexConjugate Interval Real

noncomputable section

namespace Papers.arxiv_2005_11826

/-! ### 1. Shared complex-power, spiral-segment, and radial-primitive helpers -/

section NodalPeriodBHelpers

private lemma norm_cpow_ofReal_b {ζ : ℂ} (hζ : ζ ≠ 0) (r : ℝ) :
    ‖ζ ^ (r : ℂ)‖ = ‖ζ‖ ^ r := by
  rw [Complex.cpow_def_of_ne_zero hζ, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hζ), mul_comm]

private lemma re_cpow_half_pos_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    0 < (z ^ ((1 : ℂ) / 2)).re := by
  have hzne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have harg : |Complex.arg z| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [Complex.cpow_def_of_ne_zero hzne, Complex.exp_re]
  have hmul_im : (Complex.log z * ((1 : ℂ) / 2)).im = Complex.arg z / 2 := by
    rw [Complex.mul_im, show ((1 : ℂ) / 2).re = 1 / 2 by norm_num,
      show ((1 : ℂ) / 2).im = 0 by norm_num, Complex.log_im]; ring
  rw [hmul_im]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_lt.mp harg).1, Real.pi_pos], by linarith [(abs_lt.mp harg).2, Real.pi_pos]⟩)

private lemma one_add_cpow_half_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) :
    1 + (1 - w) ^ ((1 : ℂ) / 2) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have hre : 0 < (1 - w).re := by
    simp only [Complex.sub_re, Complex.one_re]; linarith [Complex.re_le_norm w]
  have hpos := re_cpow_half_pos_of_re_pos hre
  simp only [Complex.add_re, Complex.one_re]; linarith

private lemma ae_Ioo_zero_one : ∀ᵐ t ∂volume.restrict (Ι (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le zero_le_one]
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht hIoc
  exact ⟨hIoc.1, lt_of_le_of_ne hIoc.2 ht⟩

private lemma intervalIntegrable_inv_sqrt_one_sub :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  exact (by simpa using h1.comp_sub_left 1 :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) volume 1 0).symm

private lemma integral_rpow_neg_half_zero (δ : ℝ) (hδ : 0 ≤ δ) :
    (∫ t in (0 : ℝ)..δ, t ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt δ := by
  have hcont : ContinuousOn (fun t : ℝ ↦ 2 * t ^ (1 / 2 : ℝ)) (Icc 0 δ) :=
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num))).continuousOn
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) δ,
      HasDerivAt (fun s : ℝ ↦ 2 * s ^ (1 / 2 : ℝ)) (t ^ (-(1 / 2 : ℝ))) t := fun t ht ↦ by
    refine (((hasDerivAt_id t).rpow_const (Or.inl ht.1.ne')).const_mul 2).congr_deriv ?_
    have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [id_eq, hexp]; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 δ :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ hcont hderiv hint
  rw [hftc, Real.zero_rpow (by norm_num), mul_zero, sub_zero, Real.sqrt_eq_rpow]

private lemma integral_one_sub_rpow_neg_half :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ (-(1 / 2 : ℝ))) = 2 := by
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hcomp
  rw [hcomp, integral_rpow_neg_half_zero 1 zero_le_one, Real.sqrt_one, mul_one]

private lemma spiralSeg_nodal_one_eq {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) (lam : ℂ)
    (t : ℝ) :
    Hyperelliptic.spiralSeg (nodalRoots a lam) ⟨1, by omega⟩ t =
      (((1 - t) * ‖lam‖ + t : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((1 - t) * Complex.arg lam : ℝ) : ℂ)) := by
  have h0 : nodalRoots a lam (⟨1, by omega⟩ : Fin (2 * g)).castSucc = lam := rfl
  have h1 : nodalRoots a lam (⟨1, by omega⟩ : Fin (2 * g)).succ = 1 := rfl
  have ha0 : Hyperelliptic.spiralArg (nodalRoots a lam) (⟨1, by omega⟩ : Fin (2 * g)).castSucc =
      Complex.arg lam := by
    rw [Hyperelliptic.spiralArg_def]
    have hne : ¬(((⟨1, by omega⟩ : Fin (2 * g)).castSucc : Fin (2 * g + 1)).val = 0 ∧
        nodalRoots a lam 0 = 0) := by
      intro h; simp at h
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), h0]
  have ha1 : Hyperelliptic.spiralArg (nodalRoots a lam) (⟨1, by omega⟩ : Fin (2 * g)).succ = 0 := by
    rw [Hyperelliptic.spiralArg_def]
    have hne : ¬(((⟨1, by omega⟩ : Fin (2 * g)).succ : Fin (2 * g + 1)).val = 0 ∧
        nodalRoots a lam 0 = 0) := by
      intro h; simp at h
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), h1, Complex.arg_one]
  rw [Hyperelliptic.spiralSeg_def, h0, h1, ha0, ha1]
  simp

private lemma spiralSegDeriv_nodal_one_eq {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ) (lam : ℂ)
    (t : ℝ) :
    Hyperelliptic.spiralSegDeriv (nodalRoots a lam) ⟨1, by omega⟩ t =
      ((1 - ‖lam‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (((1 - t) * Complex.arg lam : ℝ) : ℂ)) +
        (((1 - t) * ‖lam‖ + t : ℝ) : ℂ) *
          (Complex.I * ((-Complex.arg lam : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((1 - t) * Complex.arg lam : ℝ) : ℂ))) := by
  have h0 : nodalRoots a lam (⟨1, by omega⟩ : Fin (2 * g)).castSucc = lam := rfl
  have h1 : nodalRoots a lam (⟨1, by omega⟩ : Fin (2 * g)).succ = 1 := rfl
  have ha0 : Hyperelliptic.spiralArg (nodalRoots a lam) (⟨1, by omega⟩ : Fin (2 * g)).castSucc =
      Complex.arg lam := by
    rw [Hyperelliptic.spiralArg_def]
    have hne : ¬(((⟨1, by omega⟩ : Fin (2 * g)).castSucc : Fin (2 * g + 1)).val = 0 ∧
        nodalRoots a lam 0 = 0) := by
      intro h; simp at h
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), h0]
  have ha1 : Hyperelliptic.spiralArg (nodalRoots a lam) (⟨1, by omega⟩ : Fin (2 * g)).succ = 0 := by
    rw [Hyperelliptic.spiralArg_def]
    have hne : ¬(((⟨1, by omega⟩ : Fin (2 * g)).succ : Fin (2 * g + 1)).val = 0 ∧
        nodalRoots a lam 0 = 0) := by
      intro h; simp at h
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), h1, Complex.arg_one]
  rw [Hyperelliptic.spiralSegDeriv_def, h0, h1, ha0, ha1]
  simp

private lemma norm_spiralSegDeriv_nodal_one_le {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    {lam : ℂ} (hlam1 : ‖lam‖ < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖Hyperelliptic.spiralSegDeriv (nodalRoots a lam) ⟨1, by omega⟩ t‖ ≤ 1 + Real.pi := by
  rw [spiralSegDeriv_nodal_one_eq hg]
  have hρ_nn : 0 ≤ (1 - t) * ‖lam‖ + t :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (norm_nonneg lam)) ht.1
  have hρ_le : (1 - t) * ‖lam‖ + t ≤ 1 := by nlinarith [ht.1, ht.2, norm_nonneg lam]
  have hexp : ‖Complex.exp (Complex.I * (((1 - t) * Complex.arg lam : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  calc ‖((1 - ‖lam‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (((1 - t) * Complex.arg lam : ℝ) : ℂ)) +
          (((1 - t) * ‖lam‖ + t : ℝ) : ℂ) *
            (Complex.I * ((-Complex.arg lam : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((1 - t) * Complex.arg lam : ℝ) : ℂ)))‖
      ≤ ‖((1 - ‖lam‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (((1 - t) * Complex.arg lam : ℝ) : ℂ))‖ +
          ‖(((1 - t) * ‖lam‖ + t : ℝ) : ℂ) *
            (Complex.I * ((-Complex.arg lam : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((1 - t) * Complex.arg lam : ℝ) : ℂ)))‖ :=
        norm_add_le _ _
    _ = (1 - ‖lam‖) + ((1 - t) * ‖lam‖ + t) * |Complex.arg lam| := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp, Complex.norm_I, one_mul,
          mul_one, abs_neg, abs_of_nonneg hρ_nn, abs_of_pos (sub_pos.mpr hlam1)]
    _ ≤ 1 + 1 * Real.pi := by
        have harg : |Complex.arg lam| ≤ Real.pi := Complex.abs_arg_le_pi lam
        have hmul : ((1 - t) * ‖lam‖ + t) * |Complex.arg lam| ≤ 1 * Real.pi :=
          mul_le_mul hρ_le harg (abs_nonneg _) zero_le_one
        linarith [norm_nonneg lam]
    _ = 1 + Real.pi := by ring

private lemma norm_one_sub_lam_div_spiralSeg_ge {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    {lam : ℂ} (hlam1 : ‖lam‖ < 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t * (1 - ‖lam‖) ≤
      ‖1 - lam / Hyperelliptic.spiralSeg (nodalRoots a lam) ⟨1, by omega⟩ t‖ := by
  have hnorm : ‖Hyperelliptic.spiralSeg (nodalRoots a lam) ⟨1, by omega⟩ t‖ =
      (1 - t) * ‖lam‖ + t := by
    rw [Hyperelliptic.norm_spiralSeg_eq _ _ (Ioo_subset_Icc_self ht)]
    have h0 : nodalRoots a lam (⟨1, by omega⟩ : Fin (2 * g)).castSucc = lam := rfl
    have h1 : nodalRoots a lam (⟨1, by omega⟩ : Fin (2 * g)).succ = 1 := rfl
    rw [h0, h1, norm_one, mul_one]
  have hρ_pos : 0 < (1 - t) * ‖lam‖ + t := by nlinarith [ht.1, ht.2, norm_nonneg lam]
  have hρ_le : (1 - t) * ‖lam‖ + t ≤ 1 := by nlinarith [ht.1, ht.2, norm_nonneg lam]
  have h1 : 1 - ‖lam‖ / ((1 - t) * ‖lam‖ + t) ≤
      ‖1 - lam / Hyperelliptic.spiralSeg (nodalRoots a lam) ⟨1, by omega⟩ t‖ := by
    have := norm_sub_norm_le (1 : ℂ)
      (lam / Hyperelliptic.spiralSeg (nodalRoots a lam) ⟨1, by omega⟩ t)
    rwa [norm_one, norm_div, hnorm] at this
  have h2 : 1 - ‖lam‖ / ((1 - t) * ‖lam‖ + t) = t * (1 - ‖lam‖) / ((1 - t) * ‖lam‖ + t) := by
    rw [eq_div_iff hρ_pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hρ_pos.ne']; ring
  have h3 : t * (1 - ‖lam‖) ≤ t * (1 - ‖lam‖) / ((1 - t) * ‖lam‖ + t) :=
    le_div_iff₀ hρ_pos |>.mpr (mul_le_of_le_one_right (mul_nonneg ht.1.le (by linarith)) hρ_le)
  linarith

private lemma norm_one_sub_spiralSeg_ge {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    {lam : ℂ} (_hlam1 : ‖lam‖ < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * (1 - ‖lam‖) ≤
      ‖1 - Hyperelliptic.spiralSeg (nodalRoots a lam) ⟨1, by omega⟩ t‖ := by
  have hnorm : ‖Hyperelliptic.spiralSeg (nodalRoots a lam) ⟨1, by omega⟩ t‖ =
      (1 - t) * ‖lam‖ + t := by
    rw [Hyperelliptic.norm_spiralSeg_eq _ _ ht]
    have h0 : nodalRoots a lam (⟨1, by omega⟩ : Fin (2 * g)).castSucc = lam := rfl
    have h1 : nodalRoots a lam (⟨1, by omega⟩ : Fin (2 * g)).succ = 1 := rfl
    rw [h0, h1, norm_one, mul_one]
  have := norm_sub_norm_le (1 : ℂ) (Hyperelliptic.spiralSeg (nodalRoots a lam) ⟨1, by omega⟩ t)
  rw [norm_one, hnorm] at this
  linarith

private lemma outerSqrtProd_differentiableOn {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) :
    let R_a : ℝ := ‖a ⟨0, by omega⟩‖
    let g_outer : ℂ → ℂ := fun x ↦ ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ ((1 : ℂ) / 2)
    1 < R_a ∧
    (∀ x ∈ Metric.ball (0 : ℂ) R_a, g_outer x ≠ 0) ∧
    DifferentiableOn ℂ (fun x ↦ (g_outer x)⁻¹) (Metric.ball (0 : ℂ) R_a) := by
  intro R_a g_outer
  have hR_gt : 1 < R_a := ha.1 ⟨0, by omega⟩
  have hlt_ak : ∀ x ∈ Metric.ball (0 : ℂ) R_a, ∀ k : Fin (2 * g - 2), ‖x / a k‖ < 1 := by
    intro x hx k
    have hx_lt : ‖x‖ < R_a := mem_ball_zero_iff.mp hx
    have hle : R_a ≤ ‖a k‖ :=
      ha.2.monotone (show (⟨0, by omega⟩ : Fin (2 * g - 2)) ≤ k from Nat.zero_le k.val)
    rw [norm_div, div_lt_one (zero_lt_one.trans (ha.1 k))]
    exact hx_lt.trans_le hle
  have hne : ∀ x ∈ Metric.ball (0 : ℂ) R_a, g_outer x ≠ 0 := fun x hx ↦
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
      have hslit := one_sub_mem_slitPlane_of_norm_lt_one (hlt_ak x hx k)
      exact (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hslit)))
  have hdiff : DifferentiableOn ℂ g_outer (Metric.ball (0 : ℂ) R_a) := fun x hx ↦
    (DifferentiableAt.fun_finsetProd fun k _ ↦
      ((hasDerivAt_const x (1 : ℂ)).fun_sub ((hasDerivAt_id x).div_const (a k))
        |>.cpow_const (one_sub_mem_slitPlane_of_norm_lt_one (hlt_ak x hx k))).differentiableAt
    ).differentiableWithinAt
  exact ⟨hR_gt, hne, fun x hx ↦ (hdiff.differentiableAt (isOpen_ball.mem_nhds hx)
    |>.inv (hne x hx)).differentiableWithinAt⟩

private lemma continuousOn_one_sub_cpow_half_closedBall :
    ContinuousOn (fun x : ℂ ↦ (1 - x) ^ ((1 : ℂ) / 2)) (closedBall (0 : ℂ) 1) := by
  intro x hx
  by_cases hx1 : x = 1
  · subst hx1
    rw [ContinuousWithinAt, sub_self, Complex.zero_cpow (by norm_num : ((1 : ℂ) / 2) ≠ 0)]
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℂ) (sq_pos_of_pos hε))] with y hy
    rw [dist_zero_right]
    by_cases hy1 : y = 1
    · simpa [hy1, Complex.zero_cpow (by norm_num : ((1 : ℂ) / 2) ≠ 0)] using hε
    · have hne : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
      have hcast : ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_cpow_ofReal_b hne, ← Real.sqrt_eq_rpow]
      have hdist : ‖1 - y‖ < ε ^ 2 := by
        simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
      exact (Real.sqrt_lt' hε).mpr hdist
  · have hre : 0 < (1 - x).re := by
      have hle : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
      have hre_le : x.re ≤ 1 := (Complex.re_le_norm x).trans hle
      have hre_lt : x.re < 1 := lt_of_le_of_ne hre_le fun heq ↦ hx1 <| by
        have him0 : x.im = 0 := by
          have hns : x.re ^ 2 + x.im ^ 2 ≤ 1 := by
            have := sq_le_sq' (by linarith [norm_nonneg x]) hle
            rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, one_pow] at this
          rw [heq] at hns; nlinarith [sq_nonneg x.im]
        exact Complex.ext heq him0
      simp only [Complex.sub_re, Complex.one_re]; linarith
    have hslit : 1 - x ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
    exact (((hasDerivAt_const x (1 : ℂ)).fun_sub (hasDerivAt_id x)).cpow_const
      hslit).continuousAt.continuousWithinAt

/-- Radial primitive `G x = ∫ s in 0..1, x * g (s * x)` of a function `g` continuous on
`closedBall 0 1` and holomorphic on `ball 0 1`. -/
private lemma radial_primitive_properties {g : ℂ → ℂ}
    (hg_cont : ContinuousOn g (closedBall (0 : ℂ) 1))
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    let G : ℂ → ℂ := fun x ↦ ∫ s in (0 : ℝ)..1, x * g ((s : ℂ) * x)
    ContinuousOn G (closedBall (0 : ℂ) 1) ∧
    (∀ x ∈ ball (0 : ℂ) 1, HasDerivAt G (g x) x) := by
  intro G
  have hmul_mem : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      (s : ℂ) * x ∈ closedBall (0 : ℂ) 1 := fun x hx s hs ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) hs.2).trans (mem_closedBall_zero_iff.mp hx)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hg_cont
    |>.isBounded.subset_closedBall 0
  set M : ℝ := max M₀ 0
  have hg_le : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g z‖ ≤ M := fun z hz ↦
    (by simpa [mem_closedBall_zero_iff] using hM₀ ⟨z, hz, rfl⟩ : ‖g z‖ ≤ M₀).trans (le_max_left _ _)
  have hG_cont : ContinuousOn G (closedBall (0 : ℂ) 1) := by
    have hcont_int : ContinuousOn (fun x : ℂ ↦ ∫ s in Ioc (0 : ℝ) 1, x * g ((s : ℂ) * x))
        (closedBall (0 : ℂ) 1) := by
      refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M) ?_ ?_
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · intro x hx
        have hcx : ContinuousOn (fun s : ℝ ↦ x * g ((s : ℂ) * x)) (Icc 0 1) :=
          continuousOn_const.mul (hg_cont.comp (Complex.continuous_ofReal.continuousOn.mul
            continuousOn_const) fun s hs ↦ hmul_mem x hx s hs)
        exact (hcx.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · intro x hx
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [norm_mul]
        exact (mul_le_mul (mem_closedBall_zero_iff.mp hx)
          (hg_le _ (hmul_mem x hx s (Ioc_subset_Icc_self hs))) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul M)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        intro x hx
        have hcomp : ContinuousOn (fun y : ℂ ↦ y * g ((s : ℂ) * y)) (closedBall (0 : ℂ) 1) :=
          continuousOn_id.mul (hg_cont.comp (continuousOn_const.mul continuousOn_id)
            fun y hy ↦ hmul_mem y hy s (Ioc_subset_Icc_self hs))
        exact hcomp x hx
    exact hcont_int.congr fun x _ ↦ intervalIntegral.integral_of_le zero_le_one
  refine ⟨hG_cont, fun x hx ↦ ?_⟩
  have hxnorm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  set r : ℝ := (1 + ‖x‖) / 2
  set ε : ℝ := (1 - ‖x‖) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hr_lt : r < 1 := by dsimp only [r]; linarith
  have hball_sub : Metric.ball x ε ⊆ closedBall (0 : ℂ) r := fun y hy ↦ by
    have hdist : ‖y - x‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      calc ‖y‖ = ‖(y - x) + x‖ := by ring_nf
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
    rw [mem_closedBall_zero_iff]; dsimp only [r, ε] at hdist ⊢; linarith
  have hclosed_sub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := fun y hy ↦ by
    rw [mem_ball_zero_iff]; exact (mem_closedBall_zero_iff.mp hy).trans_lt hr_lt
  have hdg_cont : ContinuousOn (deriv g) (closedBall (0 : ℂ) r) :=
    (hg_diff.deriv isOpen_ball).continuousOn.mono hclosed_sub
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn hdg_cont
    |>.isBounded.subset_closedBall 0
  set D : ℝ := max M₁ 0
  have hdg_le : ∀ z ∈ closedBall (0 : ℂ) r, ‖deriv g z‖ ≤ D := fun z hz ↦
    (by simpa [mem_closedBall_zero_iff] using hM₁ ⟨z, hz, rfl⟩ : ‖deriv g z‖ ≤ M₁).trans
      (le_max_left _ _)
  have hparam : HasDerivAt G
      (∫ s in (0 : ℝ)..1, (g ((s : ℂ) * x) + x * (deriv g ((s : ℂ) * x) * (s : ℂ)))) x := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y s ↦ y * g ((s : ℂ) * y))
      (F' := fun y s ↦ g ((s : ℂ) * y) + y * (deriv g ((s : ℂ) * y) * (s : ℂ)))
      (s := Metric.ball x ε) (bound := fun _ ↦ M + D)
      (Metric.ball_mem_nhds x hε_pos) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · filter_upwards [Metric.ball_mem_nhds x hε_pos] with y hy
      rw [Set.uIoc_of_le zero_le_one]
      have hy_cb : y ∈ closedBall (0 : ℂ) 1 :=
        ball_subset_closedBall (hclosed_sub (hball_sub hy))
      have hcy : ContinuousOn (fun s : ℝ ↦ y * g ((s : ℂ) * y)) (Icc 0 1) :=
        continuousOn_const.mul (hg_cont.comp (Complex.continuous_ofReal.continuousOn.mul
          continuousOn_const) fun s hs ↦ hmul_mem y hy_cb s hs)
      exact (hcy.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · have hcx : ContinuousOn (fun s : ℝ ↦ x * g ((s : ℂ) * x)) (Icc 0 1) :=
        continuousOn_const.mul (hg_cont.comp (Complex.continuous_ofReal.continuousOn.mul
          continuousOn_const) fun s hs ↦ hmul_mem x (ball_subset_closedBall hx) s hs)
      exact hcx.intervalIntegrable_of_Icc zero_le_one
    · rw [Set.uIoc_of_le zero_le_one]
      have hcb_x : x ∈ closedBall (0 : ℂ) r := hball_sub (Metric.mem_ball_self hε_pos)
      have hcs : ContinuousOn
          (fun s : ℝ ↦ g ((s : ℂ) * x) + x * (deriv g ((s : ℂ) * x) * (s : ℂ))) (Icc 0 1) := by
        refine (hg_cont.comp (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
          fun s hs ↦ hmul_mem x (ball_subset_closedBall hx) s hs).add
          (continuousOn_const.mul ((hdg_cont.comp (Complex.continuous_ofReal.continuousOn.mul
            continuousOn_const) fun s hs ↦ by
              rw [mem_closedBall_zero_iff]
              change ‖(s : ℂ) * x‖ ≤ r
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
              exact (mul_le_of_le_one_left (norm_nonneg x) hs.2).trans
                (mem_closedBall_zero_iff.mp hcb_x)).mul Complex.continuous_ofReal.continuousOn))
      exact (hcs.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine Eventually.of_forall fun s hs y hy ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hy_r : ‖y‖ ≤ r := mem_closedBall_zero_iff.mp (hball_sub hy)
      have hsy_r : (s : ℂ) * y ∈ closedBall (0 : ℂ) r := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg y) hs.2).trans hy_r
      have hsy_1 : (s : ℂ) * y ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall (hclosed_sub hsy_r)
      have hbd1 : ‖g ((s : ℂ) * y)‖ ≤ M := hg_le _ hsy_1
      have hbd2 : ‖y * (deriv g ((s : ℂ) * y) * (s : ℂ))‖ ≤ D := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
        have h1 : ‖y‖ ≤ 1 := hy_r.trans hr_lt.le
        have h2 : ‖deriv g ((s : ℂ) * y)‖ * s ≤ D :=
          (mul_le_of_le_one_right (norm_nonneg _) hs.2).trans (hdg_le _ hsy_r)
        exact (mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) hs.1.le) zero_le_one).trans_eq
          (one_mul D)
      exact (norm_add_le _ _).trans (add_le_add hbd1 hbd2)
    · refine Eventually.of_forall fun s hs y hy ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hs
      have hy_r : ‖y‖ ≤ r := mem_closedBall_zero_iff.mp (hball_sub hy)
      have hsy_ball : (s : ℂ) * y ∈ ball (0 : ℂ) 1 := hclosed_sub <| by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg y) hs.2).trans hy_r
      have hdg := (hg_diff.differentiableAt (isOpen_ball.mem_nhds hsy_ball)).hasDerivAt
      have hcomp := hdg.comp y ((hasDerivAt_id y).const_mul (s : ℂ))
      simpa [mul_comm (s : ℂ) (deriv g _)] using (hasDerivAt_id y).fun_mul hcomp
  have hftc : (∫ s in (0 : ℝ)..1,
      (g ((s : ℂ) * x) + x * (deriv g ((s : ℂ) * x) * (s : ℂ)))) = g x := by
    have hderiv_s : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (t : ℂ) * g ((t : ℂ) * x))
          (g ((s : ℂ) * x) + x * (deriv g ((s : ℂ) * x) * (s : ℂ))) s := fun s hs ↦ by
      rw [uIcc_of_le zero_le_one] at hs
      have hsx_ball : (s : ℂ) * x ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        exact (mul_le_of_le_one_left (norm_nonneg x) hs.2).trans_lt hxnorm
      have hdg := (hg_diff.differentiableAt (isOpen_ball.mem_nhds hsx_ball)).hasDerivAt
      have hcomp : HasDerivAt (fun t : ℝ ↦ g ((t : ℂ) * x)) (deriv g ((s : ℂ) * x) * x) s := by
        have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * x) x s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const x
        exact hdg.comp s hlin
      refine ((Complex.ofRealCLM.hasDerivAt (x := s)).fun_mul hcomp).congr_deriv ?_
      simp only [Complex.ofRealCLM_apply]; push_cast; ring
    have hint_s : IntervalIntegrable
        (fun s : ℝ ↦ g ((s : ℂ) * x) + x * (deriv g ((s : ℂ) * x) * (s : ℂ))) volume 0 1 := by
      have hcb_x : x ∈ closedBall (0 : ℂ) r := hball_sub (Metric.mem_ball_self hε_pos)
      have hcs : ContinuousOn
          (fun s : ℝ ↦ g ((s : ℂ) * x) + x * (deriv g ((s : ℂ) * x) * (s : ℂ))) (Icc 0 1) := by
        refine (hg_cont.comp (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
          fun s hs ↦ hmul_mem x (ball_subset_closedBall hx) s hs).add
          (continuousOn_const.mul ((hdg_cont.comp (Complex.continuous_ofReal.continuousOn.mul
            continuousOn_const) fun s hs ↦ by
              rw [mem_closedBall_zero_iff]
              change ‖(s : ℂ) * x‖ ≤ r
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
              exact (mul_le_of_le_one_left (norm_nonneg x) hs.2).trans
                (mem_closedBall_zero_iff.mp hcb_x)).mul Complex.continuous_ofReal.continuousOn))
      exact hcs.intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s hint_s]
    simp
  rwa [hftc] at hparam

end NodalPeriodBHelpers

/-! ### 2. Nodal $B$-period asymptotics (Lemmas 3.3 and 4.2) -/

section NodalPeriodB

/-- Exact main logarithmic integral along the first odd spiral segment `γ_λ` from `lam` to `1`:
`∫ t in 0..1, (γ_λ t)⁻¹ * (1 - lam / γ_λ t)^(-1/2) * γ'_λ t` equals
`2 * log (1 + (1 - lam)^(1/2)) - log ‖lam‖ - i * arg lam`. -/
private lemma integral_nodal_main_log_eq {g : ℕ} (hg : 2 ≤ g) (a : Fin (2 * g - 2) → ℂ)
    {lam : ℂ} (hlam0 : 0 < ‖lam‖) (hlam1 : ‖lam‖ < 1) :
    let γ := Hyperelliptic.spiralSeg (nodalRoots a lam) ⟨1, by omega⟩
    let γ' := Hyperelliptic.spiralSegDeriv (nodalRoots a lam) ⟨1, by omega⟩
    IntervalIntegrable (fun t : ℝ ↦ (γ t)⁻¹ * (1 - lam / γ t) ^ (-(1 / 2 : ℂ)) * γ' t)
        volume 0 1 ∧
    (∫ t in (0 : ℝ)..1, (γ t)⁻¹ * (1 - lam / γ t) ^ (-(1 / 2 : ℂ)) * γ' t) =
      2 * Complex.log (1 + (1 - lam) ^ ((1 : ℂ) / 2)) - (Real.log ‖lam‖ : ℂ) -
        Complex.I * (Complex.arg lam : ℂ) := by
  intro γ γ'
  let ρ : ℝ → ℝ := fun t ↦ (1 - t) * ‖lam‖ + t
  let θ : ℝ → ℝ := fun t ↦ (1 - t) * Complex.arg lam
  have hρ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ρ t := fun t ht ↦ by
    dsimp only [ρ]; nlinarith [ht.1, ht.2]
  have hγ_ne : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0 := fun t ht ↦ by
    dsimp only [γ]; rw [spiralSeg_nodal_one_eq hg]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hρ_pos t ht).ne') (Complex.exp_ne_zero _)
  have hnorm_γ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = ρ t := fun t ht ↦ by
    dsimp only [γ]
    rw [spiralSeg_nodal_one_eq hg, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg (hρ_pos t ht).le]
  have hlt1 : ∀ t ∈ Ioc (0 : ℝ) 1, ‖lam / γ t‖ < 1 := fun t ht ↦ by
    have hcc := Ioc_subset_Icc_self ht
    rw [norm_div, hnorm_γ t hcc, div_lt_one (hρ_pos t hcc)]; dsimp only [ρ]; nlinarith [ht.1, ht.2]
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (γ t)⁻¹ * (1 - lam / γ t) ^ (-(1 / 2 : ℂ)) * γ' t) volume 0 1 := by
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ (γ t)⁻¹ * (1 - lam / γ t) ^ (-(1 / 2 : ℂ)) * γ' t)
        (volume.restrict (Ι (0 : ℝ) 1)) := by
      have hcont : ContinuousOn
          (fun t : ℝ ↦ (γ t)⁻¹ * (1 - lam / γ t) ^ (-(1 / 2 : ℂ)) * γ' t) (Ioo 0 1) := by
        refine (((Hyperelliptic.continuous_spiralSeg _ _).continuousOn.inv₀
            fun t ht ↦ hγ_ne t (Ioo_subset_Icc_self ht)).mul ?_).mul
          (Hyperelliptic.continuous_spiralSegDeriv _ _).continuousOn
        refine ContinuousOn.cpow_const ?_ fun t ht ↦
          one_sub_mem_slitPlane_of_norm_lt_one (hlt1 t ⟨ht.1, ht.2.le⟩)
        exact continuousOn_const.sub (continuousOn_const.div
          (Hyperelliptic.continuous_spiralSeg _ _).continuousOn
          fun t ht ↦ hγ_ne t (Ioo_subset_Icc_self ht))
      rw [show volume.restrict (Ι (0 : ℝ) 1) = volume.restrict (Ioo 0 1) by
        rw [Set.uIoc_of_le zero_le_one]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    have hdom : IntervalIntegrable
        (fun t : ℝ ↦ (‖lam‖⁻¹ * (1 + Real.pi) / Real.sqrt (1 - ‖lam‖)) * t ^ (-(1 / 2 : ℝ)))
        volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    refine hdom.mono_fun' hmeas ?_
    filter_upwards [ae_Ioo_zero_one] with t ht
    have h1m := norm_one_sub_lam_div_spiralSeg_ge hg a hlam1 ht
    have h1m_pos : 0 < t * (1 - ‖lam‖) := mul_pos ht.1 (sub_pos.mpr hlam1)
    have h1m_ne : 1 - lam / γ t ≠ 0 := norm_pos_iff.mp (h1m_pos.trans_le h1m)
    have hcpow_le : ‖(1 - lam / γ t) ^ (-(1 / 2 : ℂ))‖ ≤
        (Real.sqrt (1 - ‖lam‖))⁻¹ * t ^ (-(1 / 2 : ℝ)) := by
      have hcast : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_cpow_ofReal_b h1m_ne]
      calc ‖1 - lam / γ t‖ ^ (-(1 / 2 : ℝ)) ≤ (t * (1 - ‖lam‖)) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos h1m_pos h1m (by norm_num)
        _ = (Real.sqrt (1 - ‖lam‖))⁻¹ * t ^ (-(1 / 2 : ℝ)) := by
            rw [Real.mul_rpow ht.1.le (by linarith), mul_comm,
              Real.rpow_neg (by linarith : (0 : ℝ) ≤ 1 - ‖lam‖), ← Real.sqrt_eq_rpow]
    have hinv_le : ‖(γ t)⁻¹‖ ≤ ‖lam‖⁻¹ := by
      rw [norm_inv, hnorm_γ t (Ioo_subset_Icc_self ht)]
      exact inv_anti₀ hlam0 (by dsimp only [ρ]; nlinarith [ht.1, ht.2])
    have hd_le := norm_spiralSegDeriv_nodal_one_le hg a hlam1 (Ioo_subset_Icc_self ht)
    have hrp_nn : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.1.le _
    rw [norm_mul, norm_mul]
    calc ‖(γ t)⁻¹‖ * ‖(1 - lam / γ t) ^ (-(1 / 2 : ℂ))‖ * ‖γ' t‖
        ≤ ‖lam‖⁻¹ * ((Real.sqrt (1 - ‖lam‖))⁻¹ * t ^ (-(1 / 2 : ℝ))) * (1 + Real.pi) := by
          gcongr
      _ = (‖lam‖⁻¹ * (1 + Real.pi) / Real.sqrt (1 - ‖lam‖)) * t ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_inv]; ring
  let Φ : ℝ → ℂ := fun t ↦
    2 * Complex.log (1 + (1 - lam / γ t) ^ ((1 : ℂ) / 2)) +
      (Real.log (ρ t) : ℂ) + Complex.I * (θ t : ℂ)
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) := by
    have hlog_ρ : ContinuousOn (fun t : ℝ ↦ (Real.log (ρ t) : ℂ) + Complex.I * (θ t : ℂ))
        (Icc 0 1) := by
      have hρ_c : Continuous ρ := by unfold ρ; fun_prop
      have hθ_c : Continuous θ := by unfold θ; fun_prop
      exact (Complex.continuous_ofReal.comp_continuousOn
        (hρ_c.continuousOn.log fun t ht ↦ (hρ_pos t ht).ne')).add
        (continuousOn_const.mul (Complex.continuous_ofReal.comp hθ_c).continuousOn)
    have hw_cont : ContinuousOn (fun t : ℝ ↦ 1 + (1 - lam / γ t) ^ ((1 : ℂ) / 2)) (Icc 0 1) := by
      refine continuousOn_const.add fun t ht ↦ ?_
      by_cases ht0 : t = 0
      · subst ht0
        have hγ0 : γ 0 = lam := by simp [γ, nodalRoots_one (by omega : 1 ≤ g)]
        rw [ContinuousWithinAt, hγ0, div_self (norm_pos_iff.mp hlam0), sub_self,
          Complex.zero_cpow (by norm_num : ((1 : ℂ) / 2) ≠ 0)]
        have hlim : Tendsto (fun s : ℝ ↦ 1 - lam / γ s) (𝓝[Icc 0 1] 0) (𝓝 0) := by
          have hc : ContinuousAt (fun s : ℝ ↦ 1 - lam / γ s) 0 :=
            continuousAt_const.sub (continuousAt_const.div
              (Hyperelliptic.continuous_spiralSeg _ _).continuousAt
              (hγ_ne 0 ⟨le_rfl, zero_le_one⟩))
          have hval : 1 - lam / γ 0 = 0 := by rw [hγ0, div_self (norm_pos_iff.mp hlam0), sub_self]
          rw [← hval]
          exact hc.tendsto.mono_left nhdsWithin_le_nhds
        refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
        filter_upwards [hlim.eventually (Metric.ball_mem_nhds (0 : ℂ) (sq_pos_of_pos hε))] with
          s hs
        rw [dist_zero_right]
        by_cases hs0 : 1 - lam / γ s = 0
        · simpa [hs0, Complex.zero_cpow (by norm_num : ((1 : ℂ) / 2) ≠ 0)] using hε
        · have hcast : ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
          rw [hcast, norm_cpow_ofReal_b hs0, ← Real.sqrt_eq_rpow]
          exact (Real.sqrt_lt' hε).mpr (by simpa [Metric.mem_ball, dist_zero_right] using hs)
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hslit := one_sub_mem_slitPlane_of_norm_lt_one (hlt1 t ⟨htpos, ht.2⟩)
        have hc_sub : ContinuousAt (fun s : ℝ ↦ 1 - lam / γ s) t :=
          continuousAt_const.sub (continuousAt_const.div
            (Hyperelliptic.continuous_spiralSeg _ _).continuousAt (hγ_ne t ht))
        have hc_pow : ContinuousAt (fun z : ℂ ↦ z ^ ((1 : ℂ) / 2)) (1 - lam / γ t) :=
          ((hasDerivAt_id (1 - lam / γ t)).cpow_const (c := ((1 : ℂ) / 2)) hslit).continuousAt
        have hc : ContinuousAt (fun s : ℝ ↦ (1 - lam / γ s) ^ ((1 : ℂ) / 2)) t :=
          ContinuousAt.comp (f := fun s : ℝ ↦ 1 - lam / γ s) hc_pow hc_sub
        exact hc.continuousWithinAt
    have hlog_w : ContinuousOn
        (fun t : ℝ ↦ 2 * Complex.log (1 + (1 - lam / γ t) ^ ((1 : ℂ) / 2))) (Icc 0 1) := by
      refine continuousOn_const.mul (ContinuousOn.clog hw_cont fun t ht ↦ ?_)
      by_cases ht0 : t = 0
      · subst ht0
        have hγ0 : γ 0 = lam := by simp [γ, nodalRoots_one (by omega : 1 ≤ g)]
        rw [hγ0, div_self (norm_pos_iff.mp hlam0), sub_self,
          Complex.zero_cpow (by norm_num : ((1 : ℂ) / 2) ≠ 0), add_zero]
        exact Complex.one_mem_slitPlane
      · exact one_add_cpow_half_mem_slitPlane (hlt1 t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩)
    exact (hlog_w.add (hlog_ρ.mono subset_rfl)).congr fun _ _ ↦ by
      dsimp only [Φ, Pi.add_apply]; ring
  have hΦ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt Φ ((γ t)⁻¹ * (1 - lam / γ t) ^ (-(1 / 2 : ℂ)) * γ' t) t := fun t ht ↦ by
    have hρt := hρ_pos t (Ioo_subset_Icc_self ht)
    have hγt := hγ_ne t (Ioo_subset_Icc_self ht)
    have hlt := hlt1 t ⟨ht.1, ht.2.le⟩
    have hslit1 := one_sub_mem_slitPlane_of_norm_lt_one hlt
    have hslit2 := one_add_cpow_half_mem_slitPlane hlt
    have h1m_ne : 1 - lam / γ t ≠ 0 := Complex.slitPlane_ne_zero hslit1
    have hd_γ : HasDerivAt γ (γ' t) t := Hyperelliptic.hasDerivAt_spiralSeg _ _ t
    have hd_ρ : HasDerivAt ρ (1 - ‖lam‖) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const ‖lam‖
      simpa [ρ, sub_eq_add_neg, add_comm] using (h1.fun_add (hasDerivAt_id t)).congr_deriv (by ring)
    have hd_θ : HasDerivAt θ (-Complex.arg lam) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).mul_const (lam.arg)
      simpa [θ] using h1.congr_deriv (by ring)
    have hd_logρ : HasDerivAt (fun s : ℝ ↦ (Real.log (ρ s) : ℂ) + Complex.I * (θ s : ℂ))
        (γ' t / γ t) t := by
      have h1 := (hd_ρ.log hρt.ne').ofReal_comp
      have h2 := hd_θ.ofReal_comp.const_mul Complex.I
      refine (h1.fun_add h2).congr_deriv ?_
      dsimp only [γ, γ']
      rw [spiralSegDeriv_nodal_one_eq hg, spiralSeg_nodal_one_eq hg]
      have hexp_ne : Complex.exp (Complex.I * (((1 - t) * Complex.arg lam : ℝ) : ℂ)) ≠ 0 :=
        Complex.exp_ne_zero _
      have hρc : (ρ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρt.ne'
      change (((1 - ‖lam‖) / ρ t : ℝ) : ℂ) + Complex.I * ((-Complex.arg lam : ℝ) : ℂ) =
        (((1 - ‖lam‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (((1 - t) * Complex.arg lam : ℝ) : ℂ)) +
          (ρ t : ℂ) * (Complex.I * ((-Complex.arg lam : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((1 - t) * Complex.arg lam : ℝ) : ℂ)))) /
        ((ρ t : ℂ) * Complex.exp (Complex.I * (((1 - t) * Complex.arg lam : ℝ) : ℂ)))
      rw [Complex.ofReal_div]
      field_simp [hexp_ne, hρc]
    have hd_u : HasDerivAt (fun s : ℝ ↦ 1 - lam / γ s) (lam * γ' t / (γ t) ^ 2) t := by
      have hdiv := (hasDerivAt_const t lam).fun_div hd_γ hγt
      refine ((hasDerivAt_const t (1 : ℂ)).fun_sub hdiv).congr_deriv ?_
      field_simp [hγt]; ring
    have hd_w : HasDerivAt (fun s : ℝ ↦ (1 - lam / γ s) ^ ((1 : ℂ) / 2))
        (((1 : ℂ) / 2) * (1 - lam / γ t) ^ (-(1 / 2 : ℂ)) * (lam * γ' t / (γ t) ^ 2)) t := by
      have hcp := ((hasDerivAt_id (1 - lam / γ t)).cpow_const (c := ((1 : ℂ) / 2)) hslit1).scomp
        t hd_u
      refine hcp.congr_deriv ?_
      have hexp : ((1 : ℂ) / 2) - 1 = -(1 / 2 : ℂ) := by ring
      rw [smul_eq_mul, id_eq, hexp]; ring
    have hd_logw := ((hasDerivAt_const t (1 : ℂ)).fun_add hd_w |>.clog_real hslit2).const_mul 2
    refine ((hd_logw.fun_add hd_logρ).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp only [Φ]; ring)).congr_deriv ?_
    set w := (1 - lam / γ t) ^ ((1 : ℂ) / 2)
    have hw_sq : w ^ 2 = 1 - lam / γ t := by
      dsimp only [w]; rw [show ((1 : ℂ) / 2) = (2⁻¹ : ℂ) by norm_num]
      exact Complex.cpow_ofNat_inv_pow _ 2
    have hw_ne : w ≠ 0 := fun h0 ↦ h1m_ne (by simpa [h0] using hw_sq.symm)
    have h1w_ne : 1 + w ≠ 0 := Complex.slitPlane_ne_zero hslit2
    have hinv_w : (1 - lam / γ t) ^ (-(1 / 2 : ℂ)) = w⁻¹ := by
      dsimp only [w]; rw [Complex.cpow_neg]
    have hlam_eq : lam / γ t = (1 - w) * (1 + w) := by
      rw [show (1 - w) * (1 + w) = 1 - w ^ 2 by ring, hw_sq]; ring
    rw [hinv_w]
    calc 2 * ((0 + (1 : ℂ) / 2 * w⁻¹ * (lam * γ' t / (γ t) ^ 2)) / (1 + w)) + γ' t / γ t
        = (lam / γ t) * w⁻¹ / (1 + w) * (γ' t / γ t) + γ' t / γ t := by
          field_simp [hγt, hw_ne, h1w_ne]; ring
      _ = ((1 - w) * (1 + w)) * w⁻¹ / (1 + w) * (γ' t / γ t) + γ' t / γ t := by rw [hlam_eq]
      _ = (γ t)⁻¹ * w⁻¹ * γ' t := by field_simp [hγt, hw_ne, h1w_ne]; ring
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΦ_cont hΦ_deriv hint]
  have hγ0 : γ 0 = lam := by simp [γ, nodalRoots_one (by omega : 1 ≤ g)]
  have hγ1 : γ 1 = 1 := by simp [γ, nodalRoots_two (by omega : 1 ≤ g)]
  simp only [Φ, hγ0, hγ1, div_one, div_self (norm_pos_iff.mp hlam0), sub_self,
    Complex.zero_cpow (by norm_num : ((1 : ℂ) / 2) ≠ 0), add_zero, Complex.log_one, mul_zero, ρ, θ,
    sub_self, zero_mul, zero_add, Real.log_one, Complex.ofReal_zero, sub_zero, one_mul, add_zero]
  ring

/-- **Entry `(0, 0)` of `periodB` (Lemmas 3.3 and 4.2)**:
`B_{0, 0}(λ) = (2 / nodalLeadingConst a) * Real.log ‖λ‖ + O(1)` uniformly as `λ → 0` (`λ ≠ 0`).
-/
theorem isBigO_nodal_periodB_00 {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) :
    (fun lam : ℂ ↦ Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩ -
        (2 / nodalLeadingConst a) * (Real.log ‖lam‖ : ℂ)) =O[𝓝[≠] (0 : ℂ)] fun _ : ℂ ↦ (1 : ℝ) := by
  obtain ⟨hR_gt, hg_ne, hg_diff⟩ := outerSqrtProd_differentiableOn hg ha
  let g_outer : ℂ → ℂ := fun x ↦ ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ ((1 : ℂ) / 2)
  let h : ℂ → ℂ := fun x ↦ (1 - x) ^ (-(1 / 2 : ℂ)) * (g_outer x)⁻¹ - 1
  have hcb_sub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) ‖a ⟨0, by omega⟩‖ := fun x hx ↦
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt hR_gt)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    (hg_diff.continuousOn.mono hcb_sub) |>.isBounded.subset_closedBall 0
  set M_out : ℝ := max M₀ 0
  have hMout_nn : 0 ≤ M_out := le_max_right M₀ 0
  have hout_le : ∀ x ∈ closedBall (0 : ℂ) 1, ‖(g_outer x)⁻¹‖ ≤ M_out := fun x hx ↦ by
    have hx_le := hM₀ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx_le
    exact hx_le.trans (le_max_left _ _)
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := fun x hx ↦ by
    have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have h1 := ((hasDerivAt_const x (1 : ℂ)).fun_sub (hasDerivAt_id x)
      |>.cpow_const (c := -(1 / 2 : ℂ))
        (one_sub_mem_slitPlane_of_norm_lt_one hx_lt)).differentiableAt
    have h2 := hg_diff.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hx_lt.trans hR_gt)))
    exact ((h1.mul h2).sub (differentiableAt_const 1)).differentiableWithinAt
  have hdh_cont : ContinuousOn (deriv h) (closedBall (0 : ℂ) (1 / 2 : ℝ)) :=
    (hh_diff.deriv isOpen_ball).continuousOn.mono
      (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2 : ℝ)).image_of_continuousOn hdh_cont
    |>.isBounded.subset_closedBall 0
  set L : ℝ := max L₀ 0
  have hL_nn : 0 ≤ L := le_max_right L₀ 0
  have hh_lip : ∀ x ∈ closedBall (0 : ℂ) (1 / 2 : ℝ), ‖h x‖ ≤ L * ‖x‖ := fun x hx ↦ by
    have hhd : ∀ z ∈ closedBall (0 : ℂ) (1 / 2 : ℝ),
        HasDerivWithinAt h (deriv h z) (closedBall 0 (1 / 2)) z := fun z hz ↦
      (hh_diff.differentiableAt (isOpen_ball.mem_nhds
        (closedBall_subset_ball (by norm_num) hz))).hasDerivAt.hasDerivWithinAt
    have hhb : ∀ z ∈ closedBall (0 : ℂ) (1 / 2 : ℝ), ‖deriv h z‖ ≤ L := fun z hz ↦ by
      have hz_le := hL₀ ⟨z, hz, rfl⟩
      rw [mem_closedBall_zero_iff] at hz_le
      exact hz_le.trans (le_max_left _ _)
    have hmvt := (convex_closedBall (0 : ℂ) (1 / 2 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hhd hhb (mem_closedBall_self (by norm_num)) hx
    have hh0 : h 0 = 0 := by simp [h, g_outer]
    simpa [hh0] using hmvt
  have hlog_bd : ∃ B_log : ℝ, 0 ≤ B_log ∧ ∀ lam : ℂ, ‖lam‖ ≤ 1 / 4 →
      ‖2 * Complex.log (1 + (1 - lam) ^ ((1 : ℂ) / 2)) - Complex.I * (Complex.arg lam : ℂ)‖ ≤
        B_log := by
    have hcont : ContinuousOn (fun z : ℂ ↦ 2 * Complex.log (1 + (1 - z) ^ ((1 : ℂ) / 2)))
        (closedBall (0 : ℂ) (1 / 4 : ℝ)) := by
      refine continuousOn_const.mul (ContinuousOn.clog ?_ fun z hz ↦
        one_add_cpow_half_mem_slitPlane (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz)
          (by norm_num)))
      exact continuousOn_const.add (ContinuousOn.cpow_const
        (continuousOn_const.sub continuousOn_id) fun z hz ↦
          one_sub_mem_slitPlane_of_norm_lt_one (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz)
            (by norm_num)))
    obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : ℂ) (1 / 4 : ℝ)).image_of_continuousOn hcont
      |>.isBounded.subset_closedBall 0
    refine ⟨max B₀ 0 + Real.pi, by positivity, fun lam hlam ↦ ?_⟩
    have h1 : ‖2 * Complex.log (1 + (1 - lam) ^ ((1 : ℂ) / 2))‖ ≤ max B₀ 0 := by
      have hlam_le := hB₀ ⟨lam, mem_closedBall_zero_iff.mpr hlam, rfl⟩
      rw [mem_closedBall_zero_iff] at hlam_le
      exact hlam_le.trans (le_max_left _ _)
    have h2 : ‖Complex.I * (Complex.arg lam : ℂ)‖ ≤ Real.pi := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact Complex.abs_arg_le_pi lam
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  obtain ⟨B_log, hBlog_nn, hBlog⟩ := hlog_bd
  set K_rem : ℝ := max (L * Real.sqrt 2 * (1 + Real.pi))
    (4 * Real.sqrt 8 * (2 * M_out + 1) * (1 + Real.pi))
  have hKrem_nn : 0 ≤ K_rem := le_trans (by positivity) (le_max_left _ _)
  set C_tot : ℝ := 2 / ‖nodalLeadingConst a‖ * (B_log + 4 * K_rem)
  refine Asymptotics.IsBigO.of_bound C_tot ?_
  have hev : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ), 0 < ‖lam‖ ∧ ‖lam‖ ≤ 1 / 4 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4))] with
      lam hne hball
    exact ⟨norm_pos_iff.mpr hne, by simpa [mem_closedBall_zero_iff] using hball⟩
  filter_upwards [hev] with lam ⟨hlam0, hlam4⟩
  have hlam1 : ‖lam‖ < 1 := by linarith
  have hord := isOrderedModuli_nodalRoots ha hlam0 hlam1
  let γ := Hyperelliptic.spiralSeg (nodalRoots a lam) ⟨1, by omega⟩
  let γ' := Hyperelliptic.spiralSegDeriv (nodalRoots a lam) ⟨1, by omega⟩
  obtain ⟨hint_main, hmain_eq⟩ := integral_nodal_main_log_eq hg a hlam0 hlam1
  have hint_full : IntervalIntegrable
      (fun t : ℝ ↦ (γ t) ^ (0 : ℕ) / Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) (γ t) * γ' t)
      volume 0 1 := by
    simpa [γ, γ'] using Hyperelliptic.intervalIntegrable_periodB one_ne_zero hord
      ⟨0, by omega⟩ ⟨0, by omega⟩
  have hsplit_ae : ∀ t ∈ Ioo (0 : ℝ) 1,
      (γ t) ^ (0 : ℕ) / Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) (γ t) * γ' t =
        (nodalLeadingConst a)⁻¹ * ((γ t)⁻¹ * (1 - lam / γ t) ^ (-(1 / 2 : ℂ)) * γ' t) +
        (nodalLeadingConst a)⁻¹ *
          ((γ t)⁻¹ * (1 - lam / γ t) ^ (-(1 / 2 : ℂ)) * h (γ t) * γ' t) := fun t ht ↦ by
    have hnorm : ‖γ t‖ = (1 - t) * ‖lam‖ + t := by
      rw [Hyperelliptic.norm_spiralSeg_eq _ _ (Ioo_subset_Icc_self ht)]
      have h0 : nodalRoots a lam (⟨1, by omega⟩ : Fin (2 * g)).castSucc = lam := rfl
      have h1 : nodalRoots a lam (⟨1, by omega⟩ : Fin (2 * g)).succ = 1 := rfl
      rw [h0, h1, norm_one, mul_one]
    have hgt : ‖lam‖ < ‖γ t‖ := by rw [hnorm]; nlinarith [ht.1, ht.2]
    have hlt : ‖γ t‖ < 1 := by rw [hnorm]; nlinarith [ht.1, ht.2]
    rw [pow_zero, one_div, spiralSqrt_nodalRoots_eq_outer_mul_norm hg ha hlam0 hlam1 hgt,
      spiralSqrt_nodalNormRoots_eq_inner ha hlt]
    dsimp only [h, g_outer]
    rw [mul_inv, mul_inv, mul_inv, mul_inv, Complex.cpow_neg, Complex.cpow_neg]; ring
  let rem_int : ℝ → ℂ := fun t ↦ (γ t)⁻¹ * (1 - lam / γ t) ^ (-(1 / 2 : ℂ)) * h (γ t) * γ' t
  have hint_rem : IntervalIntegrable rem_int volume 0 1 := by
    have hdiff := (hint_full.sub (hint_main.const_mul (nodalLeadingConst a)⁻¹)).const_mul
      (nodalLeadingConst a)
    refine hdiff.congr_ae ?_
    filter_upwards [ae_Ioo_zero_one] with t ht
    have hCne := nodalLeadingConst_ne_zero ha
    rw [hsplit_ae t ht]; dsimp only [rem_int]; field_simp [hCne]; ring
  have hB_eq : Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨0, by omega⟩ ⟨0, by omega⟩ -
      (2 / nodalLeadingConst a) * (Real.log ‖lam‖ : ℂ) =
      (-2 / nodalLeadingConst a) *
        ((2 * Complex.log (1 + (1 - lam) ^ ((1 : ℂ) / 2)) - Complex.I * (Complex.arg lam : ℂ)) +
          ∫ t in (0 : ℝ)..1, rem_int t) := by
    rw [Hyperelliptic.periodB_apply]
    have hcongr :
        (∫ t in (0 : ℝ)..1, (γ t) ^ (0 : ℕ) / Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) (γ t) *
          γ' t) =
        (nodalLeadingConst a)⁻¹ * (∫ t in (0 : ℝ)..1,
            (γ t)⁻¹ * (1 - lam / γ t) ^ (-(1 / 2 : ℂ)) * γ' t) +
          (nodalLeadingConst a)⁻¹ * (∫ t in (0 : ℝ)..1, rem_int t) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hint_main.const_mul _) (hint_rem.const_mul _)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      exact hsplit_ae t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
    change -2 * (∫ t in (0 : ℝ)..1,
        (γ t) ^ (0 : ℕ) / Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) (γ t) * γ' t) - _ = _
    rw [hcongr, hmain_eq]; ring
  have hrem_norm : ‖∫ t in (0 : ℝ)..1, rem_int t‖ ≤ 4 * K_rem := by
    have hdom_int : IntervalIntegrable
        (fun t : ℝ ↦ K_rem * (t ^ (-(1 / 2 : ℝ)) + (1 - t) ^ (-(1 / 2 : ℝ)))) volume 0 1 :=
      ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).add
        intervalIntegrable_inv_sqrt_one_sub).const_mul K_rem
    have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one (f := rem_int)
      (g := fun t : ℝ ↦ K_rem * (t ^ (-(1 / 2 : ℝ)) + (1 - t) ^ (-(1 / 2 : ℝ)))) ?_ hdom_int
    · have heval : (∫ t in (0 : ℝ)..1,
          K_rem * (t ^ (-(1 / 2 : ℝ)) + (1 - t) ^ (-(1 / 2 : ℝ)))) = 4 * K_rem := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
            intervalIntegrable_inv_sqrt_one_sub,
          integral_rpow_neg_half_zero 1 zero_le_one, Real.sqrt_one, mul_one,
          integral_one_sub_rpow_neg_half]; ring
      exact hle.trans_eq heval
    · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 hIoc
      have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨hIoc.1, lt_of_le_of_ne hIoc.2 ht1⟩
      have hnorm : ‖γ t‖ = (1 - t) * ‖lam‖ + t := by
        rw [Hyperelliptic.norm_spiralSeg_eq _ _ (Ioo_subset_Icc_self ht)]
        have h0 : nodalRoots a lam (⟨1, by omega⟩ : Fin (2 * g)).castSucc = lam := rfl
        have h1 : nodalRoots a lam (⟨1, by omega⟩ : Fin (2 * g)).succ = 1 := rfl
        rw [h0, h1, norm_one, mul_one]
      have h1m := norm_one_sub_lam_div_spiralSeg_ge hg a hlam1 ht
      have h1m_ge : t / 2 ≤ ‖1 - lam / γ t‖ := by nlinarith [ht.1]
      have h1m_ne : 1 - lam / γ t ≠ 0 := norm_pos_iff.mp (by linarith [ht.1])
      have hcpow_le : ‖(1 - lam / γ t) ^ (-(1 / 2 : ℂ))‖ ≤ Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) := by
        have hcast : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, norm_cpow_ofReal_b h1m_ne]
        calc ‖1 - lam / γ t‖ ^ (-(1 / 2 : ℝ)) ≤ (t / 2) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (div_pos ht.1 two_pos) h1m_ge (by norm_num)
          _ = Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) := by
              rw [div_eq_mul_inv, Real.mul_rpow ht.1.le (by norm_num),
                Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv,
                Real.sqrt_eq_rpow, one_div, mul_comm]
      have hd_le := norm_spiralSegDeriv_nodal_one_le hg a hlam1 (Ioo_subset_Icc_self ht)
      have htnn : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht.1.le _
      have h1tnn : 0 ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
      by_cases ht4 : t ≤ 1 / 4
      · have hγ_half : ‖γ t‖ ≤ 1 / 2 := by rw [hnorm]; nlinarith [ht.1, ht4, norm_nonneg lam]
        have hγ_pos : 0 < ‖γ t‖ := by rw [hnorm]; nlinarith [ht.1, ht.2]
        have hh_le : ‖(γ t)⁻¹ * h (γ t)‖ ≤ L := by
          rw [norm_mul, norm_inv]
          have := hh_lip (γ t) (mem_closedBall_zero_iff.mpr hγ_half)
          exact (mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hγ_pos.le)).trans_eq
            (by field_simp [hγ_pos.ne'])
        have hrem_eq : rem_int t =
            ((γ t)⁻¹ * h (γ t)) * (1 - lam / γ t) ^ (-(1 / 2 : ℂ)) * γ' t := by
          dsimp only [rem_int]; ring
        rw [hrem_eq, norm_mul, norm_mul]
        calc ‖(γ t)⁻¹ * h (γ t)‖ * ‖(1 - lam / γ t) ^ (-(1 / 2 : ℂ))‖ * ‖γ' t‖
            ≤ L * (Real.sqrt 2 * t ^ (-(1 / 2 : ℝ))) * (1 + Real.pi) := by gcongr
          _ = (L * Real.sqrt 2 * (1 + Real.pi)) * t ^ (-(1 / 2 : ℝ)) := by ring
          _ ≤ K_rem * t ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) htnn
          _ ≤ K_rem * (t ^ (-(1 / 2 : ℝ)) + (1 - t) ^ (-(1 / 2 : ℝ))) := by
              nlinarith [hKrem_nn, h1tnn]
      · push Not at ht4
        have hγ_ge : 1 / 4 ≤ ‖γ t‖ := by rw [hnorm]; nlinarith [ht.2, norm_nonneg lam]
        have hinv_le : ‖(γ t)⁻¹‖ ≤ 4 := by
          rw [norm_inv]
          exact (inv_anti₀ (by norm_num) hγ_ge).trans_eq (by norm_num)
        have hcpow_8 : ‖(1 - lam / γ t) ^ (-(1 / 2 : ℂ))‖ ≤ Real.sqrt 8 := by
          have h18 : (1 / 8 : ℝ) ≤ ‖1 - lam / γ t‖ := by linarith
          have hcast : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
          rw [hcast, norm_cpow_ofReal_b h1m_ne]
          calc ‖1 - lam / γ t‖ ^ (-(1 / 2 : ℝ)) ≤ (1 / 8 : ℝ) ^ (-(1 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) h18 (by norm_num)
            _ = Real.sqrt 8 := by
                rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
                  Real.sqrt_eq_rpow, one_div]
        have h1γ_ge : (1 - t) / 2 ≤ ‖1 - γ t‖ := by
          have := norm_one_sub_spiralSeg_ge hg a hlam1 (Ioo_subset_Icc_self ht)
          nlinarith [ht.2]
        have h1γ_ne : 1 - γ t ≠ 0 := norm_pos_iff.mp (by linarith [ht.2])
        have h1γ_cpow : ‖(1 - γ t) ^ (-(1 / 2 : ℂ))‖ ≤ 2 * (1 - t) ^ (-(1 / 2 : ℝ)) := by
          have hcast : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
          rw [hcast, norm_cpow_ofReal_b h1γ_ne]
          calc ‖1 - γ t‖ ^ (-(1 / 2 : ℝ)) ≤ ((1 - t) / 2) ^ (-(1 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by linarith [ht.2]) h1γ_ge (by norm_num)
            _ = Real.sqrt 2 * (1 - t) ^ (-(1 / 2 : ℝ)) := by
                rw [div_eq_mul_inv, Real.mul_rpow (by linarith [ht.2]) (by norm_num),
                  Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv,
                  Real.sqrt_eq_rpow, one_div, mul_comm]
            _ ≤ 2 * (1 - t) ^ (-(1 / 2 : ℝ)) := by
                have hs2 : Real.sqrt 2 ≤ 2 := by
                  nlinarith [Real.sqrt_nonneg 2, Real.mul_self_sqrt two_pos.le]
                exact mul_le_mul_of_nonneg_right hs2 h1tnn
        have h1t_ge1 : (1 : ℝ) ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by linarith [ht.2])]
          exact one_le_inv₀ (Real.rpow_pos_of_pos (by linarith [ht.2]) _) |>.mpr
            (Real.rpow_le_one (by linarith [ht.2]) (by linarith [ht.1]) (by norm_num))
        have hh_le : ‖h (γ t)‖ ≤ (2 * M_out + 1) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
          have hγ_cb : γ t ∈ closedBall (0 : ℂ) 1 := by
            rw [mem_closedBall_zero_iff, hnorm]; nlinarith [ht.1, ht.2, norm_nonneg lam]
          have hgo_le := hout_le (γ t) hγ_cb
          dsimp only [h]
          calc ‖(1 - γ t) ^ (-(1 / 2 : ℂ)) * (g_outer (γ t))⁻¹ - 1‖
              ≤ ‖(1 - γ t) ^ (-(1 / 2 : ℂ))‖ * ‖(g_outer (γ t))⁻¹‖ + 1 := by
                simpa [norm_mul] using
                  norm_sub_le ((1 - γ t) ^ (-(1 / 2 : ℂ)) * (g_outer (γ t))⁻¹) 1
            _ ≤ (2 * (1 - t) ^ (-(1 / 2 : ℝ))) * M_out + 1 * (1 - t) ^ (-(1 / 2 : ℝ)) := by
                gcongr; linarith
            _ = (2 * M_out + 1) * (1 - t) ^ (-(1 / 2 : ℝ)) := by ring
        dsimp only [rem_int]
        rw [norm_mul, norm_mul, norm_mul]
        calc ‖(γ t)⁻¹‖ * ‖(1 - lam / γ t) ^ (-(1 / 2 : ℂ))‖ * ‖h (γ t)‖ * ‖γ' t‖
            ≤ 4 * Real.sqrt 8 * ((2 * M_out + 1) * (1 - t) ^ (-(1 / 2 : ℝ))) * (1 + Real.pi) := by
              gcongr
          _ = (4 * Real.sqrt 8 * (2 * M_out + 1) * (1 + Real.pi)) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
              ring
          _ ≤ K_rem * (1 - t) ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) h1tnn
          _ ≤ K_rem * (t ^ (-(1 / 2 : ℝ)) + (1 - t) ^ (-(1 / 2 : ℝ))) := by
              nlinarith [hKrem_nn, htnn]
  rw [hB_eq, norm_mul, norm_div, norm_neg, Complex.norm_ofNat, norm_one, mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (norm_add_le _ _).trans (add_le_add (hBlog lam hlam4) hrem_norm)

/-- **Repaired column-`0` convergence of `periodB` (Lemmas 3.3 and 4.2)**:
for every `i : Fin (g - 1)`, `periodB 1 (nodalRoots a lam) (i + 1) 0 → nodalBColLimit a i`
as `λ → 0` (`λ ≠ 0`). -/
theorem tendsto_nodal_periodB_succ_zero {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) (i : Fin (g - 1)) :
    Tendsto (fun lam : ℂ ↦
        Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩)
      (𝓝[≠] (0 : ℂ)) (𝓝 (nodalBColLimit a i)) := by
  obtain ⟨hR_gt, hg_ne, hg_diff⟩ := outerSqrtProd_differentiableOn hg ha
  let g_outer : ℂ → ℂ := fun x ↦ ∏ k : Fin (2 * g - 2), (1 - x / a k) ^ ((1 : ℂ) / 2)
  let h_i : ℂ → ℂ := fun x ↦ (nodalLeadingConst a)⁻¹ * x ^ i.val * (g_outer x)⁻¹
  let f_i : ℂ → ℂ := fun x ↦ x ^ i.val / Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) x
  have hhi_diff : DifferentiableOn ℂ h_i (ball (0 : ℂ) ‖a ⟨0, by omega⟩‖) := fun x hx ↦
    (((differentiableAt_const _).mul (differentiableAt_id.pow i.val)).mul
      (hg_diff.differentiableAt (isOpen_ball.mem_nhds hx))).differentiableWithinAt
  have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) ‖a ⟨0, by omega⟩‖ := by
    simpa [mem_ball_zero_iff] using hR_gt
  have hq_diff : DifferentiableOn ℂ (dslope h_i 1) (ball (0 : ℂ) ‖a ⟨0, by omega⟩‖) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h1_mem)).mpr hhi_diff
  let rem_fn : ℂ → ℂ := fun x ↦ -(dslope h_i 1 x) * (1 - x) ^ ((1 : ℂ) / 2)
  have hcb_sub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) ‖a ⟨0, by omega⟩‖ := fun x hx ↦
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt hR_gt)
  have hrem_cont : ContinuousOn rem_fn (closedBall (0 : ℂ) 1) :=
    (hq_diff.continuousOn.mono hcb_sub).neg.mul continuousOn_one_sub_cpow_half_closedBall
  have hrem_diff : DifferentiableOn ℂ rem_fn (ball (0 : ℂ) 1) := fun x hx ↦ by
    have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have h1 := (hq_diff.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hx_lt.trans hR_gt)))).neg
    have h2 := ((hasDerivAt_const x (1 : ℂ)).fun_sub (hasDerivAt_id x)
      |>.cpow_const (c := ((1 : ℂ) / 2))
        (one_sub_mem_slitPlane_of_norm_lt_one hx_lt)).differentiableAt
    exact (h1.mul h2).differentiableWithinAt
  obtain ⟨hG_cont, hG_deriv⟩ := radial_primitive_properties hrem_cont hrem_diff
  let Φ : ℂ → ℂ := fun x ↦
    -2 * h_i 1 * (1 - x) ^ ((1 : ℂ) / 2) + ∫ s in (0 : ℝ)..1, x * rem_fn ((s : ℂ) * x)
  have hΦ_cont : ContinuousOn Φ (closedBall (0 : ℂ) 1) :=
    (continuousOn_const.mul continuousOn_one_sub_cpow_half_closedBall).add hG_cont
  have hfi_eq : ∀ x ∈ ball (0 : ℂ) 1, f_i x = h_i x * (1 - x) ^ (-(1 / 2 : ℂ)) := fun x hx ↦ by
    dsimp only [f_i, h_i, g_outer]
    rw [spiralSqrt_nodalNormRoots_eq_inner ha (mem_ball_zero_iff.mp hx),
      div_eq_mul_inv, mul_inv, mul_inv, Complex.cpow_neg]; ring
  have hΦ_deriv : ∀ x ∈ ball (0 : ℂ) 1, HasDerivAt Φ (f_i x) x := fun x hx ↦ by
    have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hslit := one_sub_mem_slitPlane_of_norm_lt_one hx_lt
    have hne : 1 - x ≠ 0 := Complex.slitPlane_ne_zero hslit
    have hd1 : HasDerivAt (fun z : ℂ ↦ -2 * h_i 1 * (1 - z) ^ ((1 : ℂ) / 2))
        (h_i 1 * (1 - x) ^ (-(1 / 2 : ℂ))) x := by
      have hbase := ((hasDerivAt_const x (1 : ℂ)).fun_sub (hasDerivAt_id x)).cpow_const
        (c := ((1 : ℂ) / 2)) hslit
      refine (hbase.const_mul (-2 * h_i 1)).congr_deriv ?_
      have hexp : ((1 : ℂ) / 2) - 1 = -(1 / 2 : ℂ) := by ring
      rw [id_eq, hexp]; ring
    refine (hd1.fun_add (hG_deriv x hx)).congr_deriv ?_
    rw [hfi_eq x hx]
    have hds : (x - 1) * dslope h_i 1 x = h_i x - h_i 1 := by
      simpa [smul_eq_mul] using sub_smul_dslope h_i 1 x
    have hpow : (1 - x) ^ ((1 : ℂ) / 2) = (1 - x) * (1 - x) ^ (-(1 / 2 : ℂ)) := by
      calc (1 - x) ^ ((1 : ℂ) / 2) = (1 - x) ^ (1 + (-(1 / 2 : ℂ))) := by congr 1; ring
        _ = (1 - x) ^ (1 : ℂ) * (1 - x) ^ (-(1 / 2 : ℂ)) := Complex.cpow_add _ _ hne
        _ = (1 - x) * (1 - x) ^ (-(1 / 2 : ℂ)) := by rw [Complex.cpow_one]
    dsimp only [rem_fn]
    calc h_i 1 * (1 - x) ^ (-(1 / 2 : ℂ)) + -(dslope h_i 1 x) * (1 - x) ^ ((1 : ℂ) / 2)
        = (h_i 1 + (x - 1) * dslope h_i 1 x) * (1 - x) ^ (-(1 / 2 : ℂ)) := by rw [hpow]; ring
      _ = h_i x * (1 - x) ^ (-(1 / 2 : ℂ)) := by rw [hds]; ring
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
    (hhi_diff.continuousOn.mono hcb_sub) |>.isBounded.subset_closedBall 0
  set M_h : ℝ := max M₀ 0
  have hMh_nn : 0 ≤ M_h := le_max_right M₀ 0
  have hhi_le : ∀ x ∈ closedBall (0 : ℂ) 1, ‖h_i x‖ ≤ M_h := fun x hx ↦ by
    have hx_le := hM₀ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff] at hx_le
    exact hx_le.trans (le_max_left _ _)
  have hint_lim : IntervalIntegrable (fun t : ℝ ↦ f_i (t : ℂ)) volume 0 1 := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ f_i (t : ℂ))
        (volume.restrict (Ι (0 : ℝ) 1)) := by
      have hcont : ContinuousOn (fun t : ℝ ↦ f_i (t : ℂ)) (Ioo 0 1) := fun t ht ↦ by
        have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
        have hnot := notMem_spiralBranchCuts_nodalNormRoots ha (mem_ball_zero_iff.mp ht_ball)
        have hd : ContinuousAt f_i (t : ℂ) :=
          ((continuousAt_id.pow i.val).div
            (Hyperelliptic.differentiableAt_spiralSqrt 1 (nodalNormRoots a) hnot).continuousAt
            (Hyperelliptic.spiralSqrt_ne_zero one_ne_zero (isOrderedModuli_nodalNormRoots ha) hnot))
        exact (hd.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
      rw [show volume.restrict (Ι (0 : ℝ) 1) = volume.restrict (Ioo 0 1) by
        rw [Set.uIoc_of_le zero_le_one]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact hcont.aestronglyMeasurable measurableSet_Ioo
    refine (intervalIntegrable_inv_sqrt_one_sub.const_mul M_h).mono_fun' hmeas ?_
    filter_upwards [ae_Ioo_zero_one] with t ht
    have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
    rw [hfi_eq (t : ℂ) ht_ball, norm_mul]
    have h1t_ne : (1 : ℂ) - (t : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr ht.2).ne'
    have hcast : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, norm_cpow_ofReal_b h1t_ne, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr ht.2).le]
    exact mul_le_mul_of_nonneg_right (hhi_le (t : ℂ) (ball_subset_closedBall ht_ball))
      (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
  have hlim_ftc : (∫ t in (0 : ℝ)..1, f_i (t : ℂ)) = Φ 1 - Φ 0 := by
    have hc : ContinuousOn (fun t : ℝ ↦ Φ (t : ℂ)) (Icc 0 1) :=
      hΦ_cont.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
    have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ Φ (s : ℂ)) (f_i (t : ℂ)) t :=
      fun t ht ↦ by
        have ht_ball : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
        simpa using (hΦ_deriv (t : ℂ) ht_ball).comp_ofReal
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hint_lim
  have hΦ_tendsto : Tendsto (fun lam : ℂ ↦ -2 * (Φ 1 - Φ lam)) (𝓝[≠] (0 : ℂ))
      (𝓝 (nodalBColLimit a i)) := by
    have hΦ0 : ContinuousAt Φ 0 :=
      (hΦ_cont.continuousAt (closedBall_mem_nhds (0 : ℂ) one_pos))
    have h1 : Tendsto (fun lam : ℂ ↦ -2 * (Φ 1 - Φ lam)) (𝓝[≠] (0 : ℂ)) (𝓝 (-2 * (Φ 1 - Φ 0))) :=
      (tendsto_const_nhds.sub (hΦ0.tendsto.mono_left nhdsWithin_le_nhds)).const_mul (-2)
    rwa [← hlim_ftc, ← nodalBColLimit_def] at h1
  have herr_zero : Tendsto (fun lam : ℂ ↦
      Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ -
        (-2 * (Φ 1 - Φ lam))) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    set C₁ : ℝ := 2 * M_h * Real.sqrt 2 * (1 + Real.pi)
    set C₂ : ℝ := 2 * M_h * Real.sqrt 2 * (1 + Real.pi)
    let bound : ℂ → ℝ := fun lam ↦
      2 * (C₁ * (2 * Real.sqrt 2 * Real.sqrt (Real.sqrt ‖lam‖) + Real.sqrt ‖lam‖) +
        4 * C₂ * Real.sqrt ‖lam‖)
    have hbound_zero : Tendsto bound (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
      have hnorm0 : Tendsto (fun lam : ℂ ↦ ‖lam‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
      have hsq : Tendsto (fun lam : ℂ ↦ Real.sqrt ‖lam‖) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hnorm0
      have h4 : Tendsto (fun lam : ℂ ↦ Real.sqrt (Real.sqrt ‖lam‖)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq
      have hsum := (((h4.const_mul (2 * Real.sqrt 2)).add hsq).const_mul C₁).add
        (hsq.const_mul (4 * C₂))
      simpa [bound] using hsum.const_mul 2
    refine squeeze_zero_norm' ?_ hbound_zero
    have hev : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ), 0 < ‖lam‖ ∧ ‖lam‖ ≤ 1 / 16 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 16))]
        with lam hne hball
      exact ⟨norm_pos_iff.mpr hne, by simpa [mem_closedBall_zero_iff] using hball⟩
    filter_upwards [hev] with lam ⟨hlam0, hlam16⟩
    have hlam1 : ‖lam‖ < 1 := by linarith
    have hord := isOrderedModuli_nodalRoots ha hlam0 hlam1
    let γ := Hyperelliptic.spiralSeg (nodalRoots a lam) ⟨1, by omega⟩
    let γ' := Hyperelliptic.spiralSegDeriv (nodalRoots a lam) ⟨1, by omega⟩
    have hnorm_γ : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = (1 - t) * ‖lam‖ + t := fun t ht ↦ by
      rw [Hyperelliptic.norm_spiralSeg_eq _ _ ht]
      have h0 : nodalRoots a lam (⟨1, by omega⟩ : Fin (2 * g)).castSucc = lam := rfl
      have h1 : nodalRoots a lam (⟨1, by omega⟩ : Fin (2 * g)).succ = 1 := rfl
      rw [h0, h1, norm_one, mul_one]
    have hint_base : IntervalIntegrable (fun t : ℝ ↦ f_i (γ t) * γ' t) volume 0 1 := by
      have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ f_i (γ t) * γ' t)
          (volume.restrict (Ι (0 : ℝ) 1)) := by
        have hcont : ContinuousOn (fun t : ℝ ↦ f_i (γ t) * γ' t) (Ioo 0 1) := by
          refine ContinuousOn.mul (fun t ht ↦ ?_)
            (Hyperelliptic.continuous_spiralSegDeriv _ _).continuousOn
          have hlt : ‖γ t‖ < 1 := by rw [hnorm_γ t (Ioo_subset_Icc_self ht)]; nlinarith [ht.1, ht.2]
          have hnot := notMem_spiralBranchCuts_nodalNormRoots ha hlt
          have hord0 := isOrderedModuli_nodalNormRoots ha
          have hd : ContinuousAt f_i (γ t) :=
            (continuousAt_id.pow i.val).div
              (Hyperelliptic.differentiableAt_spiralSqrt 1 (nodalNormRoots a) hnot).continuousAt
              (Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hord0 hnot)
          exact (hd.comp (Hyperelliptic.continuous_spiralSeg _ _).continuousAt).continuousWithinAt
        rw [show volume.restrict (Ι (0 : ℝ) 1) = volume.restrict (Ioo 0 1) by
          rw [Set.uIoc_of_le zero_le_one]; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        exact hcont.aestronglyMeasurable measurableSet_Ioo
      refine (intervalIntegrable_inv_sqrt_one_sub.const_mul C₂).mono_fun' hmeas ?_
      filter_upwards [ae_Ioo_zero_one] with t ht
      have hlt : ‖γ t‖ < 1 := by rw [hnorm_γ t (Ioo_subset_Icc_self ht)]; nlinarith [ht.1, ht.2]
      have h1γ_ge : (1 - t) / 2 ≤ ‖1 - γ t‖ := by
        have := norm_one_sub_spiralSeg_ge hg a hlam1 (Ioo_subset_Icc_self ht); nlinarith [ht.2]
      have h1γ_ne : 1 - γ t ≠ 0 := norm_pos_iff.mp (by linarith [ht.2])
      have hcpow : ‖(1 - γ t) ^ (-(1 / 2 : ℂ))‖ ≤ Real.sqrt 2 * (1 - t) ^ (-(1 / 2 : ℝ)) := by
        have hcast : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, norm_cpow_ofReal_b h1γ_ne]
        calc ‖1 - γ t‖ ^ (-(1 / 2 : ℝ)) ≤ ((1 - t) / 2) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by linarith [ht.2]) h1γ_ge (by norm_num)
          _ = Real.sqrt 2 * (1 - t) ^ (-(1 / 2 : ℝ)) := by
              rw [div_eq_mul_inv, Real.mul_rpow (by linarith [ht.2]) (by norm_num),
                Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv,
                Real.sqrt_eq_rpow, one_div, mul_comm]
      have hhi := hhi_le (γ t) (mem_closedBall_zero_iff.mpr hlt.le)
      have hd := norm_spiralSegDeriv_nodal_one_le hg a hlam1 (Ioo_subset_Icc_self ht)
      have hrp_nn : 0 ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
      rw [hfi_eq (γ t) (mem_ball_zero_iff.mpr hlt), norm_mul, norm_mul]
      calc ‖h_i (γ t)‖ * ‖(1 - γ t) ^ (-(1 / 2 : ℂ))‖ * ‖γ' t‖
          ≤ M_h * (Real.sqrt 2 * (1 - t) ^ (-(1 / 2 : ℝ))) * (1 + Real.pi) := by gcongr
        _ ≤ C₂ * (1 - t) ^ (-(1 / 2 : ℝ)) := by
            have hprod_nn : 0 ≤ M_h * Real.sqrt 2 * (1 + Real.pi) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
              positivity
            dsimp only [C₂]; linarith
    have hbase_ftc : (∫ t in (0 : ℝ)..1, f_i (γ t) * γ' t) = Φ 1 - Φ lam := by
      have hc : ContinuousOn (fun t : ℝ ↦ Φ (γ t)) (Icc 0 1) :=
        hΦ_cont.comp (Hyperelliptic.continuous_spiralSeg _ _).continuousOn fun t ht ↦ by
          rw [mem_closedBall_zero_iff, hnorm_γ t ht]; nlinarith [ht.1, ht.2, norm_nonneg lam]
      have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ Φ (γ s)) (f_i (γ t) * γ' t) t :=
        fun t ht ↦ by
          have hlt : ‖γ t‖ < 1 := by rw [hnorm_γ t (Ioo_subset_Icc_self ht)]; nlinarith [ht.1, ht.2]
          exact (hΦ_deriv (γ t) (mem_ball_zero_iff.mpr hlt)).comp t
            (Hyperelliptic.hasDerivAt_spiralSeg _ _ t)
      have hγ0 : γ 0 = lam := by simp [γ, nodalRoots_one (by omega : 1 ≤ g)]
      have hγ1 : γ 1 = 1 := by simp [γ, nodalRoots_two (by omega : 1 ≤ g)]
      simpa [hγ0, hγ1] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hint_base
    have hint_full : IntervalIntegrable
        (fun t : ℝ ↦
          (γ t) ^ (i.val + 1) / Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) (γ t) * γ' t)
        volume 0 1 := by
      simpa [γ, γ'] using Hyperelliptic.intervalIntegrable_periodB one_ne_zero hord
        ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩
    let diff_fn : ℝ → ℂ := fun t ↦
      f_i (γ t) * ((1 - lam / γ t) ^ (-(1 / 2 : ℂ)) - 1) * γ' t
    have hdiff_ae : ∀ t ∈ Ioo (0 : ℝ) 1,
        (γ t) ^ (i.val + 1) / Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) (γ t) * γ' t -
          f_i (γ t) * γ' t = diff_fn t := fun t ht ↦ by
      have hgt : ‖lam‖ < ‖γ t‖ := by rw [hnorm_γ t (Ioo_subset_Icc_self ht)]; nlinarith [ht.1, ht.2]
      have hγne : γ t ≠ 0 := norm_pos_iff.mp (hlam0.trans hgt)
      rw [spiralSqrt_nodalRoots_eq_outer_mul_norm hg ha hlam0 hlam1 hgt]
      dsimp only [f_i, diff_fn]
      rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, Complex.cpow_neg]
      field_simp [hγne]
    have hint_diff : IntervalIntegrable diff_fn volume 0 1 := by
      refine (hint_full.sub hint_base).congr_ae ?_
      filter_upwards [ae_Ioo_zero_one] with t ht; exact hdiff_ae t ht
    have hB_diff :
        Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ -
          (-2 * (Φ 1 - Φ lam)) = -2 * ∫ t in (0 : ℝ)..1, diff_fn t := by
      rw [Hyperelliptic.periodB_apply, ← hbase_ftc, ← mul_sub]
      change -2 * ((∫ t in (0 : ℝ)..1,
          (γ t) ^ (i.val + 1) / Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) (γ t) * γ' t) -
        ∫ t in (0 : ℝ)..1, f_i (γ t) * γ' t) = _
      rw [← intervalIntegral.integral_sub hint_full hint_base]
      congr 1; refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 hmem
      rw [Set.uIoc_of_le zero_le_one] at hmem
      exact hdiff_ae t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
    set δ : ℝ := Real.sqrt ‖lam‖
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hlam0
    have hδ_le : δ ≤ 1 / 4 := by
      dsimp only [δ]
      calc Real.sqrt ‖lam‖ ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt hlam16
        _ = 1 / 4 := by rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hδ_lt1 : δ < 1 := by linarith
    have hint_lo := hint_diff.mono_set (uIcc_subset_uIcc_left (show δ ∈ uIcc (0 : ℝ) 1 by
      rw [uIcc_of_le zero_le_one]; exact ⟨hδ_pos.le, hδ_lt1.le⟩))
    have hint_hi := hint_diff.mono_set (uIcc_subset_uIcc_right (show δ ∈ uIcc (0 : ℝ) 1 by
      rw [uIcc_of_le zero_le_one]; exact ⟨hδ_pos.le, hδ_lt1.le⟩))
    have hsplit_int : (∫ t in (0 : ℝ)..1, diff_fn t) =
        (∫ t in (0 : ℝ)..δ, diff_fn t) + ∫ t in δ..1, diff_fn t :=
      (intervalIntegral.integral_add_adjacent_intervals hint_lo hint_hi).symm
    have hnorm_lo : ‖∫ t in (0 : ℝ)..δ, diff_fn t‖ ≤
        C₁ * (2 * Real.sqrt 2 * Real.sqrt δ + δ) := by
      have hdom : IntervalIntegrable
          (fun t : ℝ ↦ C₁ * (Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) + 1)) volume 0 δ :=
        (((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _).add
          intervalIntegrable_const).const_mul C₁
      have hle := intervalIntegral.norm_integral_le_of_norm_le (f := diff_fn) hδ_pos.le ?_ hdom
      · have heval : (∫ t in (0 : ℝ)..δ, C₁ * (Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) + 1)) =
            C₁ * (2 * Real.sqrt 2 * Real.sqrt δ + δ) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add
              ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _)
              intervalIntegrable_const,
            intervalIntegral.integral_const_mul, integral_rpow_neg_half_zero δ hδ_pos.le,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]; ring
        exact hle.trans_eq heval
      · refine Eventually.of_forall fun t ht ↦ ?_
        have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hδ_lt1⟩
        have hlt : ‖γ t‖ < 1 := by
          rw [hnorm_γ t (Ioo_subset_Icc_self ht_oo)]; nlinarith [ht_oo.1, ht_oo.2]
        have h1γ_ge : (1 / 2 : ℝ) ≤ ‖1 - γ t‖ := by
          have := norm_one_sub_spiralSeg_ge hg a hlam1 (Ioo_subset_Icc_self ht_oo)
          have ht4 : t ≤ 1 / 4 := ht.2.trans hδ_le
          nlinarith
        have h1γ_ne : 1 - γ t ≠ 0 := norm_pos_iff.mp (by linarith)
        have h1γ_cpow : ‖(1 - γ t) ^ (-(1 / 2 : ℂ))‖ ≤ Real.sqrt 2 := by
          have hcast : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
          rw [hcast, norm_cpow_ofReal_b h1γ_ne]
          calc ‖1 - γ t‖ ^ (-(1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) h1γ_ge (by norm_num)
            _ = Real.sqrt 2 := by
                rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv,
                  Real.sqrt_eq_rpow, one_div]
        have h1m_ge : t / 2 ≤ ‖1 - lam / γ t‖ := by
          have := norm_one_sub_lam_div_spiralSeg_ge hg a hlam1 ht_oo; nlinarith [ht_oo.1]
        have h1m_ne : 1 - lam / γ t ≠ 0 := norm_pos_iff.mp (by linarith [ht_oo.1])
        have hcpow_lam : ‖(1 - lam / γ t) ^ (-(1 / 2 : ℂ)) - 1‖ ≤
            Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) + 1 := by
          have h1 : ‖(1 - lam / γ t) ^ (-(1 / 2 : ℂ))‖ ≤ Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) := by
            have hcast : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
            rw [hcast, norm_cpow_ofReal_b h1m_ne]
            calc ‖1 - lam / γ t‖ ^ (-(1 / 2 : ℝ)) ≤ (t / 2) ^ (-(1 / 2 : ℝ)) :=
                  Real.rpow_le_rpow_of_nonpos (div_pos ht_oo.1 two_pos) h1m_ge (by norm_num)
              _ = Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) := by
                  rw [div_eq_mul_inv, Real.mul_rpow ht_oo.1.le (by norm_num),
                    Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv,
                    Real.sqrt_eq_rpow, one_div, mul_comm]
          exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
        have hhi := hhi_le (γ t) (mem_closedBall_zero_iff.mpr hlt.le)
        have hd := norm_spiralSegDeriv_nodal_one_le hg a hlam1 (Ioo_subset_Icc_self ht_oo)
        have hpos_fac : 0 ≤ Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) + 1 :=
          add_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (Real.rpow_nonneg ht_oo.1.le _)) zero_le_one
        dsimp only [diff_fn]
        rw [hfi_eq (γ t) (mem_ball_zero_iff.mpr hlt), norm_mul, norm_mul, norm_mul]
        calc ‖h_i (γ t)‖ * ‖(1 - γ t) ^ (-(1 / 2 : ℂ))‖ *
                ‖(1 - lam / γ t) ^ (-(1 / 2 : ℂ)) - 1‖ * ‖γ' t‖
            ≤ M_h * Real.sqrt 2 * (Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) + 1) * (1 + Real.pi) := by
              gcongr
          _ ≤ C₁ * (Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) + 1) := by
              have hprod_nn : 0 ≤ M_h * Real.sqrt 2 * (1 + Real.pi) *
                  (Real.sqrt 2 * t ^ (-(1 / 2 : ℝ)) + 1) := by positivity
              dsimp only [C₁]; linarith
    have hnorm_hi : ‖∫ t in δ..1, diff_fn t‖ ≤ 4 * C₂ * δ := by
      have hδ_mem : δ ∈ uIcc (0 : ℝ) 1 := by
        rw [uIcc_of_le zero_le_one]; exact ⟨hδ_pos.le, hδ_lt1.le⟩
      have hdom : IntervalIntegrable
          (fun t : ℝ ↦ (2 * C₂ * δ) * (1 - t) ^ (-(1 / 2 : ℝ))) volume δ 1 :=
        (intervalIntegrable_inv_sqrt_one_sub.mono_set (uIcc_subset_uIcc_right hδ_mem)).const_mul _
      have hle := intervalIntegral.norm_integral_le_of_norm_le (f := diff_fn) hδ_lt1.le ?_ hdom
      · have hmono : (∫ t in δ..1, (1 - t) ^ (-(1 / 2 : ℝ))) ≤
            ∫ t in (0 : ℝ)..1, (1 - t) ^ (-(1 / 2 : ℝ)) := by
          have h0δ := intervalIntegrable_inv_sqrt_one_sub.mono_set
            (uIcc_subset_uIcc_left (show δ ∈ uIcc (0 : ℝ) 1 by
              rw [uIcc_of_le zero_le_one]; exact ⟨hδ_pos.le, hδ_lt1.le⟩))
          have hδ1 := intervalIntegrable_inv_sqrt_one_sub.mono_set
            (uIcc_subset_uIcc_right (show δ ∈ uIcc (0 : ℝ) 1 by
              rw [uIcc_of_le zero_le_one]; exact ⟨hδ_pos.le, hδ_lt1.le⟩))
          rw [← intervalIntegral.integral_add_adjacent_intervals h0δ hδ1]
          have hnn : 0 ≤ ∫ t in (0 : ℝ)..δ, (1 - t) ^ (-(1 / 2 : ℝ)) :=
            intervalIntegral.integral_nonneg hδ_pos.le fun t ht ↦
              Real.rpow_nonneg (by linarith [ht.2, hδ_lt1]) _
          linarith
        rw [intervalIntegral.integral_const_mul] at hle
        rw [integral_one_sub_rpow_neg_half] at hmono
        have hC2_nn : 0 ≤ 2 * C₂ * δ := by positivity
        calc ‖∫ t in δ..1, diff_fn t‖
            ≤ (2 * C₂ * δ) * ∫ t in δ..1, (1 - t) ^ (-(1 / 2 : ℝ)) := hle
          _ ≤ (2 * C₂ * δ) * 2 := mul_le_mul_of_nonneg_left hmono hC2_nn
          _ = 4 * C₂ * δ := by ring
      · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 hIoc
        have ht : t ∈ Ioo δ 1 := ⟨hIoc.1, lt_of_le_of_ne hIoc.2 ht1⟩
        have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨hδ_pos.trans ht.1, ht.2⟩
        have hlt : ‖γ t‖ < 1 := by
          rw [hnorm_γ t (Ioo_subset_Icc_self ht_oo)]; nlinarith [ht_oo.1, ht_oo.2]
        have hγ_ge : δ ≤ ‖γ t‖ := by
          rw [hnorm_γ t (Ioo_subset_Icc_self ht_oo)]
          have : 0 ≤ (1 - t) * ‖lam‖ := mul_nonneg (sub_nonneg.mpr ht.2.le) (norm_nonneg lam)
          linarith [ht.1]
        have hw_le : ‖lam / γ t‖ ≤ δ := by
          rw [norm_div, div_le_iff₀ (hδ_pos.trans_le hγ_ge)]
          calc ‖lam‖ = δ * δ := (Real.mul_self_sqrt (norm_nonneg lam)).symm
            _ ≤ δ * ‖γ t‖ := mul_le_mul_of_nonneg_left hγ_ge hδ_pos.le
        have htay := (norm_cpow_neg_half_sub_one_le (hw_le.trans (by linarith))).trans
          (mul_le_mul_of_nonneg_left hw_le zero_le_two)
        have h1γ_ge : (1 - t) / 2 ≤ ‖1 - γ t‖ := by
          have := norm_one_sub_spiralSeg_ge hg a hlam1 (Ioo_subset_Icc_self ht_oo)
          nlinarith [ht_oo.2]
        have h1γ_ne : 1 - γ t ≠ 0 := norm_pos_iff.mp (by linarith [ht_oo.2])
        have h1γ_cpow : ‖(1 - γ t) ^ (-(1 / 2 : ℂ))‖ ≤ Real.sqrt 2 * (1 - t) ^ (-(1 / 2 : ℝ)) := by
          have hcast : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
          rw [hcast, norm_cpow_ofReal_b h1γ_ne]
          calc ‖1 - γ t‖ ^ (-(1 / 2 : ℝ)) ≤ ((1 - t) / 2) ^ (-(1 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by linarith [ht_oo.2]) h1γ_ge (by norm_num)
            _ = Real.sqrt 2 * (1 - t) ^ (-(1 / 2 : ℝ)) := by
                rw [div_eq_mul_inv, Real.mul_rpow (by linarith [ht_oo.2]) (by norm_num),
                  Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv,
                  Real.sqrt_eq_rpow, one_div, mul_comm]
        have hhi := hhi_le (γ t) (mem_closedBall_zero_iff.mpr hlt.le)
        have hd := norm_spiralSegDeriv_nodal_one_le hg a hlam1 (Ioo_subset_Icc_self ht_oo)
        have hnn : 0 ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (sub_nonneg.mpr ht_oo.2.le) _
        dsimp only [diff_fn]
        rw [hfi_eq (γ t) (mem_ball_zero_iff.mpr hlt), norm_mul, norm_mul, norm_mul]
        calc ‖h_i (γ t)‖ * ‖(1 - γ t) ^ (-(1 / 2 : ℂ))‖ *
                ‖(1 - lam / γ t) ^ (-(1 / 2 : ℂ)) - 1‖ * ‖γ' t‖
            ≤ M_h * (Real.sqrt 2 * (1 - t) ^ (-(1 / 2 : ℝ))) * (2 * δ) * (1 + Real.pi) := by
              gcongr
          _ ≤ (2 * C₂ * δ) * (1 - t) ^ (-(1 / 2 : ℝ)) := by
              have hprod_nn : 0 ≤ M_h * Real.sqrt 2 * (2 * δ) * (1 + Real.pi) *
                  (1 - t) ^ (-(1 / 2 : ℝ)) := by positivity
              dsimp only [C₂]; linarith
    rw [hB_diff, hsplit_int, norm_mul, norm_neg, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hnorm_lo hnorm_hi))
      zero_le_two
  have hfinal := herr_zero.add hΦ_tendsto
  simpa using hfinal

private lemma nodal_periodB_outer_col_bound {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) (m : Fin (g - 1)) (i : Fin g) :
    let γ₀ := Hyperelliptic.spiralSeg (nodalNormRoots a) ⟨2 * m.val + 1, by omega⟩
    let γ₀' := Hyperelliptic.spiralSegDeriv (nodalNormRoots a) ⟨2 * m.val + 1, by omega⟩
    (fun lam : ℂ ↦
        Hyperelliptic.periodB 1 (nodalRoots a lam) i ⟨m.val + 1, by omega⟩ -
          (-2 * ∫ t in (0 : ℝ)..1,
            (γ₀ t) ^ i.val / (γ₀ t * Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) (γ₀ t)) *
              γ₀' t)) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
  intro γ₀ γ₀'
  have hord0 := isOrderedModuli_nodalNormRoots ha
  have hγ₀_gt1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 < ‖γ₀ t‖ := fun t ht ↦ by
    rw [Hyperelliptic.norm_spiralSeg_eq _ _ ht]
    have h0 : 1 < ‖nodalNormRoots a (⟨2 * m.val + 1, by omega⟩ : Fin (2 * (g - 1))).castSucc‖ := by
      have := hord0 (show (0 : Fin (2 * (g - 1) + 1)) <
        (⟨2 * m.val + 1, by omega⟩ : Fin (2 * (g - 1))).castSucc from Nat.succ_pos _)
      simpa [nodalNormRoots_zero] using this
    have h1 : 1 < ‖nodalNormRoots a (⟨2 * m.val + 1, by omega⟩ : Fin (2 * (g - 1))).succ‖ := by
      have := hord0 (show (0 : Fin (2 * (g - 1) + 1)) <
        (⟨2 * m.val + 1, by omega⟩ : Fin (2 * (g - 1))).succ from Nat.succ_pos _)
      simpa [nodalNormRoots_zero] using this
    by_cases ht0 : t = 0
    · subst ht0; simpa using h0
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      nlinarith [ht.2, h0, h1]
  let base : ℝ → ℂ := fun t ↦
    (γ₀ t) ^ i.val / (γ₀ t * Hyperelliptic.spiralSqrt 1 (nodalNormRoots a) (γ₀ t)) * γ₀' t
  have hbase_int : IntervalIntegrable base volume 0 1 := by
    have hbase0 := Hyperelliptic.intervalIntegrable_periodB one_ne_zero hord0 ⟨0, by omega⟩ m
    have hcont : ContinuousOn (fun t : ℝ ↦ (γ₀ t) ^ i.val / γ₀ t) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact ((Hyperelliptic.continuous_spiralSeg _ _).continuousOn.pow i.val).div
        (Hyperelliptic.continuous_spiralSeg _ _).continuousOn
        fun t ht ↦ norm_pos_iff.mp (zero_lt_one.trans (hγ₀_gt1 t ht))
    refine (hbase0.continuousOn_mul hcont).congr fun t _ ↦ ?_
    dsimp only [base, γ₀, γ₀']
    rw [pow_zero]; ring
  set C : ℝ := 4 * ∫ t in (0 : ℝ)..1, ‖base t‖
  refine Asymptotics.IsBigO.of_bound C ?_
  have hev : ∀ᶠ lam : ℂ in 𝓝[≠] (0 : ℂ), 0 < ‖lam‖ ∧ ‖lam‖ ≤ 1 / 2 := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with
      lam hne hball
    exact ⟨norm_pos_iff.mpr hne, by simpa [mem_closedBall_zero_iff] using hball⟩
  filter_upwards [hev] with lam ⟨hlam0, hlam2⟩
  have hlam1 : ‖lam‖ < 1 := by linarith
  have hord := isOrderedModuli_nodalRoots ha hlam0 hlam1
  have hseg_eq : Hyperelliptic.spiralSeg (nodalRoots a lam) ⟨2 * (m.val + 1) + 1, by omega⟩ = γ₀ :=
    funext fun t ↦ by
      have := spiralSeg_nodalRoots_add_two hg a lam ⟨2 * m.val + 1, by omega⟩ t
      convert this using 2
  have hsegD_eq :
      Hyperelliptic.spiralSegDeriv (nodalRoots a lam) ⟨2 * (m.val + 1) + 1, by omega⟩ = γ₀' :=
    funext fun t ↦ by
      have := spiralSegDeriv_nodalRoots_add_two hg a lam ⟨2 * m.val + 1, by omega⟩ t
      convert this using 2
  have hint_lam : IntervalIntegrable
      (fun t : ℝ ↦ (γ₀ t) ^ i.val / Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) (γ₀ t) * γ₀' t)
      volume 0 1 := by
    simpa [hseg_eq, hsegD_eq] using
      Hyperelliptic.intervalIntegrable_periodB one_ne_zero hord i ⟨m.val + 1, by omega⟩
  rw [Hyperelliptic.periodB_apply, hseg_eq, hsegD_eq, ← mul_sub,
    ← intervalIntegral.integral_sub hint_lam hbase_int, norm_mul, norm_neg, Complex.norm_ofNat,
    Real.norm_of_nonneg (norm_nonneg lam)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (f := fun t ↦ (γ₀ t) ^ i.val / Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) (γ₀ t) * γ₀' t -
      base t)
    (g := fun t ↦ (2 * ‖lam‖) * ‖base t‖) ?_ (hbase_int.norm.const_mul _)
  · rw [intervalIntegral.integral_const_mul] at hle
    calc 2 * ‖∫ t in (0 : ℝ)..1,
          ((γ₀ t) ^ i.val / Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) (γ₀ t) * γ₀' t -
            base t)‖
        ≤ 2 * ((2 * ‖lam‖) * ∫ t in (0 : ℝ)..1, ‖base t‖) :=
          mul_le_mul_of_nonneg_left hle zero_le_two
      _ = C * ‖lam‖ := by dsimp only [C]; ring
  · filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 hIoc
    have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨hIoc.1, lt_of_le_of_ne hIoc.2 ht1⟩
    have hgt1 := hγ₀_gt1 t (Ioo_subset_Icc_self ht)
    have hgt : ‖lam‖ < ‖γ₀ t‖ := hlam1.trans hgt1
    have hw_le : ‖lam / γ₀ t‖ ≤ 1 / 2 := by
      rw [norm_div]; exact (div_le_self (norm_nonneg lam) hgt1.le).trans hlam2
    have hfac : (γ₀ t) ^ i.val / Hyperelliptic.spiralSqrt 1 (nodalRoots a lam) (γ₀ t) * γ₀' t -
        base t = base t * ((1 - lam / γ₀ t) ^ (-(1 / 2 : ℂ)) - 1) := by
      rw [spiralSqrt_nodalRoots_eq_outer_mul_norm hg ha hlam0 hlam1 hgt]
      dsimp only [base]
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, Complex.cpow_neg]; ring
    rw [hfac, norm_mul, mul_comm (2 * ‖lam‖)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (norm_cpow_neg_half_sub_one_le hw_le).trans
      (mul_le_mul_of_nonneg_left (by rw [norm_div]; exact div_le_self (norm_nonneg lam) hgt1.le)
        zero_le_two)

/-- Row `0`, outer columns of `periodB` (Lemmas 3.3 and 4.2):
`B_{0, m+1}(λ) = nodalB0Row a m + O(‖λ‖)`. -/
theorem isBigO_nodal_periodB_zero_succ {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) (m : Fin (g - 1)) :
    (fun lam : ℂ ↦ Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩ -
        nodalB0Row a m) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
  simpa [nodalB0Row_def, one_div] using nodal_periodB_outer_col_bound hg ha m ⟨0, by omega⟩

/-- Lower-right block of `periodB` (Lemmas 3.3 and 4.2):
`B_{i+1, m+1}(λ) = periodB 1 (nodalNormRoots a) i m + O(‖λ‖)`. -/
theorem isBigO_nodal_periodB_succ_succ {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsOuterRoots a) (i m : Fin (g - 1)) :
    (fun lam : ℂ ↦
        Hyperelliptic.periodB 1 (nodalRoots a lam) ⟨i.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
          Hyperelliptic.periodB 1 (nodalNormRoots a) i m) =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ := by
  have h := nodal_periodB_outer_col_bound hg ha m ⟨i.val + 1, by omega⟩
  have hord0 := isOrderedModuli_nodalNormRoots ha
  have hcongr :
      (-2 * ∫ t in (0 : ℝ)..1,
        (Hyperelliptic.spiralSeg (nodalNormRoots a) ⟨2 * m.val + 1, by omega⟩ t) ^ (i.val + 1) /
          (Hyperelliptic.spiralSeg (nodalNormRoots a) ⟨2 * m.val + 1, by omega⟩ t *
            Hyperelliptic.spiralSqrt 1 (nodalNormRoots a)
              (Hyperelliptic.spiralSeg (nodalNormRoots a) ⟨2 * m.val + 1, by omega⟩ t)) *
          Hyperelliptic.spiralSegDeriv (nodalNormRoots a) ⟨2 * m.val + 1, by omega⟩ t) =
      Hyperelliptic.periodB 1 (nodalNormRoots a) i m := by
    rw [Hyperelliptic.periodB_apply]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hgt0 : 0 < ‖Hyperelliptic.spiralSeg (nodalNormRoots a) ⟨2 * m.val + 1, by omega⟩ t‖ := by
      rw [Hyperelliptic.norm_spiralSeg_eq _ _ ht]
      have h0 : 0 < ‖nodalNormRoots a (⟨2 * m.val + 1, by omega⟩ : Fin (2 * (g - 1))).castSucc‖ :=
        hord0.norm_pos_of_ne_zero (by intro h; have := congrArg Fin.val h; simp at this)
      have h1 : 0 < ‖nodalNormRoots a (⟨2 * m.val + 1, by omega⟩ : Fin (2 * (g - 1))).succ‖ :=
        hord0.norm_pos_of_ne_zero (by intro h; have := congrArg Fin.val h; simp at this)
      by_cases ht0 : t = 0
      · subst ht0; simpa using h0
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        nlinarith [ht.2, h0, h1]
    have hne : Hyperelliptic.spiralSeg (nodalNormRoots a) ⟨2 * m.val + 1, by omega⟩ t ≠ 0 :=
      norm_pos_iff.mp hgt0
    rw [pow_succ]; field_simp [hne]
  simpa [hcongr] using h

end NodalPeriodB

end Papers.arxiv_2005_11826

end
