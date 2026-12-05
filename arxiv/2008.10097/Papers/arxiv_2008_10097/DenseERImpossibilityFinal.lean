module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihong Wu, Jiaming Xu, Sophie H. Yu,
   "Testing correlation of unlabeled random graphs", arXiv:2008.10097 (v4),
   https://arxiv.org/abs/2008.10097v4, DOI: https://doi.org/10.1214/22-aap1786. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_10097.Concentration

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2008_10097.DenseERImpossibility
import Papers.arxiv_2008_10097.UnconditionalSecondMoment

/-!
# Dense Erdős–Rényi Impossibility Completion (`thm:er`, `eq:2lowerbound`, `sec:er_dense`)

This module completes the dense Erdős–Rényi impossibility theorem from Appendix A.3 of
*Testing Correlation of Unlabeled Random Graphs* (Wu, Xu, Yu, `arXiv:2008.10097v4`):

1. **Case 2(c) (`⌊α n⌋₊ + 1 ≤ n₁ < ⌈β' n⌉₊`)**: `er_dense_case2c_tendsto_zero`, proved via
   `erDenseFixedPointIntegral_drop_neg_le`, `exp_one_add_lambertW_div_exp_le_four_mul_div_log`,
   and the monotone-envelope analysis of `φ(x)` (`main.tex:9511-9677`).
2. **Conditioned second-moment synthesis at threshold `s₀`**: combines `er_dense_case1_bound`
   and Cases 2(a)–2(c) with `erDenseCondSecondMoment_le` and
   `conditional_secondMoment_weak_impossibility`.
3. **Main converse theorems**: `er_dense_probTvDist_tendsto_zero`,
   `er_dense_unlabeled_probTvDist_tendsto_zero`, `er_dense_weak_impossibility`, and
   `er_dense_unlabeled_weak_impossibility`.

## Source correspondence

Source file: `main.tex`:
-  (, `main.tex:1009-1018`) and
  (`main.tex:9511-9678`): `er_dense_probTvDist_tendsto_zero`,
  `er_dense_unlabeled_probTvDist_tendsto_zero`, `er_dense_weak_impossibility`,
  `er_dense_unlabeled_weak_impossibility`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Finset BigOperators

namespace Papers.arxiv_2008_10097

/-- Discrete measurable space on `Equiv.Perm (Fin n)`. -/
local instance instMeasurableSpacePermFinDenseFinal (n : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Measurable singletons on `Equiv.Perm (Fin n)`. -/
local instance instMeasurableSingletonClassPermFinDenseFinal (n : ℕ) :
    MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩

/-! ### 1. Analytic Helpers for Case 2(c) -/

section Case2cHelpers

private lemma mul_log_exp_four_div_mono {A x y : ℝ} (hA : 0 < A) (hx : 0 < x)
    (hxy : x ≤ y) (hy : y ≤ A) :
    x * Real.log (Real.exp 4 * A / x) ≤ y * Real.log (Real.exp 4 * A / y) := by
  let f : ℝ → ℝ := fun t ↦ t * Real.log (Real.exp 4 * A / t)
  have hmono : MonotoneOn f (Set.Ioc 0 A) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 A) ?_ ?_ ?_
    · refine continuousOn_id.mul (ContinuousOn.log ?_ fun t ht ↦ ?_)
      · exact ContinuousOn.div continuousOn_const continuousOn_id fun t ht ↦ ht.1.ne'
      · exact (div_pos (mul_pos (Real.exp_pos 4) hA) ht.1).ne'
    · intro t ht
      rw [interior_Ioc] at ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have hdiv_pos : 0 < Real.exp 4 * A / t := div_pos (mul_pos (Real.exp_pos 4) hA) ht.1
      have hd1 : HasDerivAt (fun u ↦ Real.exp 4 * A / u) (-(Real.exp 4 * A) / t ^ 2) t := by
        simpa only [div_eq_mul_inv, mul_neg, neg_mul] using
          (hasDerivAt_inv ht0).const_mul (Real.exp 4 * A)
      have hd2 : HasDerivAt (fun u ↦ Real.log (Real.exp 4 * A / u))
          ((-(Real.exp 4 * A) / t ^ 2) / (Real.exp 4 * A / t)) t :=
        hd1.log hdiv_pos.ne'
      exact ((hasDerivAt_id t).mul hd2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have hdiv_pos : 0 < Real.exp 4 * A / t := div_pos (mul_pos (Real.exp_pos 4) hA) ht.1
      have hd1 : HasDerivAt (fun u ↦ Real.exp 4 * A / u) (-(Real.exp 4 * A) / t ^ 2) t := by
        simpa only [div_eq_mul_inv, mul_neg, neg_mul] using
          (hasDerivAt_inv ht0).const_mul (Real.exp 4 * A)
      have hd2 : HasDerivAt (fun u ↦ Real.log (Real.exp 4 * A / u))
          ((-(Real.exp 4 * A) / t ^ 2) / (Real.exp 4 * A / t)) t :=
        hd1.log hdiv_pos.ne'
      have hd_f : HasDerivAt f
          (1 * Real.log (Real.exp 4 * A / t) +
            t * ((-(Real.exp 4 * A) / t ^ 2) / (Real.exp 4 * A / t))) t :=
        (hasDerivAt_id t).mul hd2
      have hsimp : 1 * Real.log (Real.exp 4 * A / t) +
          t * ((-(Real.exp 4 * A) / t ^ 2) / (Real.exp 4 * A / t)) =
          Real.log (Real.exp 4 * A / t) - 1 := by
        field_simp [ht0, hA.ne', (Real.exp_pos 4).ne']; ring
      rw [hd_f.deriv, hsimp]
      have hge : Real.exp 1 ≤ Real.exp 4 * A / t := by
        rw [le_div_iff₀ ht.1]
        have h1 : Real.exp 1 * t ≤ Real.exp 1 * A :=
          mul_le_mul_of_nonneg_left ht.2.le (Real.exp_pos 1).le
        have h2 : Real.exp 1 * A ≤ Real.exp 4 * A :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by norm_num)) hA.le
        linarith
      linarith [Real.log_le_log (Real.exp_pos 1) hge, Real.log_exp 1]
  exact hmono ⟨hx, hxy.trans hy⟩ ⟨lt_of_lt_of_le hx hxy, hy⟩ hxy

private lemma log_self_le_two_sqrt {M : ℝ} (hM : 0 < M) : Real.log M ≤ 2 * √M := by
  have hs_pos : 0 < √M := Real.sqrt_pos.mpr hM
  have h1 : Real.log (√M) ≤ √M := by linarith [Real.log_le_sub_one_of_pos hs_pos]
  have h2 : Real.log M = 2 * Real.log (√M) := by
    rw [Real.log_sqrt hM.le]; ring
  linarith

private lemma erAlpha_ge_half_mul_log_of_le_exp_neg_twenty {p : ℝ}
    (hp0 : 0 < p) (hp_small : p ≤ Real.exp (-20)) :
    (1 / 2 : ℝ) * p * Real.log (1 / p) ≤ erAlpha p := by
  have hlog_ge : 20 ≤ Real.log (1 / p) := by
    have h1 : Real.exp 20 ≤ 1 / p :=
      (le_div_iff₀ hp0).mpr ((mul_le_mul_of_nonneg_left hp_small (Real.exp_pos 20).le).trans_eq
        (by rw [← Real.exp_add]; simp))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) h1
  rw [erAlpha_def]
  have h1 : (1 / 2 : ℝ) * Real.log (1 / p) ≤ Real.log (1 / p) - 1 + p := by linarith
  calc (1 / 2 : ℝ) * p * Real.log (1 / p) = p * ((1 / 2 : ℝ) * Real.log (1 / p)) := by ring
    _ ≤ p * (Real.log (1 / p) - 1 + p) := mul_le_mul_of_nonneg_left h1 hp0.le

private lemma log_inv_erAlpha_bounds {p : ℝ} (hp0 : 0 < p) (hp_small : p ≤ Real.exp (-20)) :
    (1 / 2 : ℝ) * Real.log (1 / p) ≤ Real.log (2 * Real.exp 1 / erAlpha p) ∧
    Real.log (2 * Real.exp 1 / erAlpha p) ≤ 2 * Real.log (1 / p) := by
  have hlog_ge : 20 ≤ Real.log (1 / p) := by
    have h1 : Real.exp 20 ≤ 1 / p :=
      (le_div_iff₀ hp0).mpr ((mul_le_mul_of_nonneg_left hp_small (Real.exp_pos 20).le).trans_eq
        (by rw [← Real.exp_add]; simp))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) h1
  have hp1 : p < 1 := hp_small.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hα_pos : 0 < erAlpha p := erAlpha_pos hp0 hp1
  have hα_lb : (1 / 2 : ℝ) * p * Real.log (1 / p) ≤ erAlpha p :=
    erAlpha_ge_half_mul_log_of_le_exp_neg_twenty hp0 hp_small
  have hα_ub : erAlpha p ≤ p * Real.log (1 / p) := erAlpha_le_mul_log hp0.le hp1.le
  constructor
  · have hlog_le_sqrt : Real.log (1 / p) ≤ 2 * √(1 / p) :=
    log_self_le_two_sqrt (one_div_pos.mpr hp0)
    have hsqrt_le : Real.log (1 / p) ≤ Real.exp 1 * √(1 / p) :=
      hlog_le_sqrt.trans (mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_gt_d9])
        (Real.sqrt_nonneg _))
    have hratio : √(1 / p) ≤ 2 * Real.exp 1 / erAlpha p := by
      refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hα_pos hα_ub)
      rw [le_div_iff₀ (mul_pos hp0 (by linarith))]
      calc √(1 / p) * (p * Real.log (1 / p))
          ≤ √(1 / p) * (p * (Real.exp 1 * √(1 / p))) := by gcongr
        _ = Real.exp 1 * (p * (√(1 / p)) ^ 2) := by ring
        _ = Real.exp 1 * (p * (1 / p)) := by rw [Real.sq_sqrt (one_div_pos.mpr hp0).le]
        _ = Real.exp 1 := by field_simp [hp0.ne']
        _ ≤ 2 * Real.exp 1 := by linarith [Real.exp_pos 1]
    have hlog := Real.log_le_log (Real.sqrt_pos.mpr (one_div_pos.mpr hp0)) hratio
    rw [Real.log_sqrt (one_div_pos.mpr hp0).le] at hlog
    linarith
  · have hratio : 2 * Real.exp 1 / erAlpha p ≤ 1 / p ^ 2 := by
      have h1p_ge : 4 * Real.exp 1 ≤ (1 / p) * Real.log (1 / p) := by
        have h1 : Real.exp 20 ≤ 1 / p := by
          rw [le_div_iff₀ hp0]
          exact (mul_le_mul_of_nonneg_left hp_small (Real.exp_pos 20).le).trans_eq
            (by rw [← Real.exp_add]; simp)
        have h2 : (4 : ℝ) ≤ 1 / p := by linarith [Real.add_one_le_exp 20]
        nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
      calc 2 * Real.exp 1 / erAlpha p
          ≤ 2 * Real.exp 1 / ((1 / 2 : ℝ) * p * Real.log (1 / p)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hα_lb
        _ = (4 * Real.exp 1) / (p * Real.log (1 / p)) := by ring
        _ ≤ ((1 / p) * Real.log (1 / p)) / (p * Real.log (1 / p)) :=
            div_le_div_of_nonneg_right h1p_ge (by positivity)
        _ = 1 / p ^ 2 := by field_simp [hp0.ne', (by linarith : Real.log (1 / p) ≠ 0)]
    have hlog := Real.log_le_log (div_pos (by positivity) hα_pos) hratio
    have hp2_eq : 1 / p ^ 2 = (1 / p) ^ 2 := by ring
    rwa [hp2_eq, Real.log_pow, Nat.cast_ofNat] at hlog

private lemma tendsto_log_sq_div_id_filter :
    Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 2 : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      ).tendsto_div_nhds_zero).pow 2
  refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  dsimp only; rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx.le]; norm_num

private lemma tendsto_rpow_neg_quarter_zero :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    tendsto_natCast_atTop_atTop)).congr' ((eventually_ge_atTop 1).mono fun n _ ↦
      (Real.rpow_neg (by positivity : (0 : ℝ) ≤ n) (1 / 4 : ℝ)).symm)

private lemma phi_bound_case2c {C₁ n_val s0sq M_val x D : ℝ}
    (hC1 : 0 < C₁) (hn_pos : 0 < n_val) (hs0sq : 0 < s0sq)
    (hM : Real.exp 2 ≤ M_val) (hD : 0 < D)
    (hx0_le : 200 * Real.exp 1 * M_val / Real.log M_val ≤ x)
    (hderiv_cond : Real.log (C₁ * n_val * s0sq) ≤ D)
    (hphi0 : Real.log (200 * Real.exp 1 * M_val / Real.log M_val) *
      Real.log (C₁ * n_val * s0sq / (100 * Real.exp 1 * M_val)) ≤ Real.log 100 * D) :
    Real.log x * Real.log (C₁ * n_val * s0sq / (x * Real.log x)) ≤
      Real.log (x * Real.log x / (Real.exp 1 * M_val)) * D := by
  let x₀ : ℝ := 200 * Real.exp 1 * M_val / Real.log M_val
  have hM_pos : 0 < M_val := lt_of_lt_of_le (Real.exp_pos 2) hM
  have hlogM_ge2 : 2 ≤ Real.log M_val := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hM
  have hlogM_pos : 0 < Real.log M_val := by linarith
  have hx0_ge_sqrt : √M_val ≤ x₀ := by
    dsimp [x₀]
    rw [le_div_iff₀ hlogM_pos]
    calc √M_val * Real.log M_val
        ≤ √M_val * (2 * √M_val) := mul_le_mul_of_nonneg_left (log_self_le_two_sqrt hM_pos)
          (Real.sqrt_nonneg _)
      _ = 2 * (√M_val) ^ 2 := by ring
      _ = 2 * M_val := by rw [Real.sq_sqrt hM_pos.le]
      _ ≤ 200 * Real.exp 1 * M_val := by nlinarith [Real.exp_one_gt_d9]
  have hx0_ge_exp1 : Real.exp 1 ≤ x₀ :=
    calc Real.exp 1 = √(Real.exp 2) := by
          rw [show (2 : ℝ) =
            1 + 1 by norm_num, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos 1).le]
      _ ≤ √M_val := Real.sqrt_le_sqrt hM
      _ ≤ x₀ := hx0_ge_sqrt
  have hx0_pos : 0 < x₀ := lt_of_lt_of_le (Real.exp_pos 1) hx0_ge_exp1
  have hlog_x0_ge_half : (1 / 2 : ℝ) * Real.log M_val ≤ Real.log x₀ := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hM_pos) hx0_ge_sqrt
    rwa [Real.sqrt_eq_rpow, Real.log_rpow hM_pos] at h1
  have hlog_x0_ge1 : 1 ≤ Real.log x₀ := by linarith
  have hx0_prod_ge : 100 * Real.exp 1 * M_val ≤ x₀ * Real.log x₀ := by
    calc 100 * Real.exp 1 * M_val
        = (200 * Real.exp 1 * M_val / Real.log M_val) * ((1 / 2 : ℝ) * Real.log M_val) := by
          field_simp [hlogM_pos.ne']; ring
      _ ≤ x₀ * Real.log x₀ := mul_le_mul_of_nonneg_left hlog_x0_ge_half hx0_pos.le
  let φ : ℝ → ℝ := fun t ↦
    Real.log t * Real.log (C₁ * n_val * s0sq / (t * Real.log t)) -
      Real.log (t * Real.log t / (Real.exp 1 * M_val)) * D
  have hanti : AntitoneOn φ (Set.Icc x₀ x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x₀ x) ?_ ?_ ?_
    · have hlog_ne : ∀ t ∈ Set.Icc x₀ x, t ≠ 0 ∧ Real.log t ≠ 0 := fun t ht ↦
        ⟨(lt_of_lt_of_le hx0_pos ht.1).ne',
          (lt_of_lt_of_le (by linarith : 0 < Real.log x₀)
            (Real.log_le_log hx0_pos ht.1)).ne'⟩
      refine (ContinuousOn.mul (ContinuousOn.log continuousOn_id fun t ht ↦ (hlog_ne t ht).1)
        (ContinuousOn.log ?_ fun t ht ↦ ?_)).sub
        ((ContinuousOn.log ?_ fun t ht ↦ ?_).mul continuousOn_const)
      · exact ContinuousOn.div continuousOn_const
          (continuousOn_id.mul (ContinuousOn.log continuousOn_id fun t ht ↦ (hlog_ne t ht).1))
          fun t ht ↦ mul_ne_zero (hlog_ne t ht).1 (hlog_ne t ht).2
      · have ht0 : 0 < t := lt_of_lt_of_le hx0_pos ht.1
        have hlt0 : 0 < Real.log t :=
          lt_of_lt_of_le (by linarith : 0 < Real.log x₀) (Real.log_le_log hx0_pos ht.1)
        exact (div_pos (mul_pos (mul_pos hC1 hn_pos) hs0sq) (mul_pos ht0 hlt0)).ne'
      · exact ContinuousOn.div
          (continuousOn_id.mul (ContinuousOn.log continuousOn_id fun t ht ↦ (hlog_ne t ht).1))
          continuousOn_const fun _ _ ↦ (mul_pos (Real.exp_pos 1) hM_pos).ne'
      · have ht0 : 0 < t := lt_of_lt_of_le hx0_pos ht.1
        have hlt0 : 0 < Real.log t :=
          lt_of_lt_of_le (by linarith : 0 < Real.log x₀) (Real.log_le_log hx0_pos ht.1)
        exact (div_pos (mul_pos ht0 hlt0) (mul_pos (Real.exp_pos 1) hM_pos)).ne'
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hx0_pos ht.1.le
      have hlt0 : 0 < Real.log t :=
        lt_of_lt_of_le (by linarith : 0 < Real.log x₀) (Real.log_le_log hx0_pos ht.1.le)
      have hg_pos : 0 < t * Real.log t := mul_pos ht0 hlt0
      have hd_g : HasDerivAt (fun u ↦ u * Real.log u) (Real.log t + 1) t := by
        refine ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')).congr_deriv ?_
        simp [mul_inv_cancel₀ ht0.ne', add_comm]
      have hd_num : HasDerivAt (fun u ↦ C₁ * n_val * s0sq / (u * Real.log u))
          (-(C₁ * n_val * s0sq) * (Real.log t + 1) / (t * Real.log t) ^ 2) t := by
        convert (hasDerivAt_const t (C₁ * n_val * s0sq)).div hd_g hg_pos.ne' using 1; ring
      have hd_log1 : HasDerivAt (fun u ↦ Real.log (C₁ * n_val * s0sq / (u * Real.log u)))
          ((-(C₁ * n_val * s0sq) * (Real.log t + 1) / (t * Real.log t) ^ 2) /
            (C₁ * n_val * s0sq / (t * Real.log t))) t :=
        hd_num.log (div_pos (mul_pos (mul_pos hC1 hn_pos) hs0sq) hg_pos).ne'
      have hd_log2 : HasDerivAt (fun u ↦ Real.log (u * Real.log u / (Real.exp 1 * M_val)))
          (((Real.log t + 1) / (Real.exp 1 * M_val)) /
            (t * Real.log t / (Real.exp 1 * M_val))) t :=
        (hd_g.div_const (Real.exp 1 * M_val)).log
          (div_pos hg_pos (mul_pos (Real.exp_pos 1) hM_pos)).ne'
      exact (((Real.hasDerivAt_log ht0.ne').mul hd_log1).sub
        (hd_log2.mul_const D)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hx0_pos ht.1.le
      have hlt_ge1 : 1 ≤ Real.log t := hlog_x0_ge1.trans (Real.log_le_log hx0_pos ht.1.le)
      have hlt0 : 0 < Real.log t := by linarith
      have hg_pos : 0 < t * Real.log t := mul_pos ht0 hlt0
      have hd_g : HasDerivAt (fun u ↦ u * Real.log u) (Real.log t + 1) t := by
        refine ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')).congr_deriv ?_
        simp [mul_inv_cancel₀ ht0.ne', add_comm]
      have hd_num : HasDerivAt (fun u ↦ C₁ * n_val * s0sq / (u * Real.log u))
          (-(C₁ * n_val * s0sq) * (Real.log t + 1) / (t * Real.log t) ^ 2) t := by
        convert (hasDerivAt_const t (C₁ * n_val * s0sq)).div hd_g hg_pos.ne' using 1; ring
      have hd_log1 : HasDerivAt (fun u ↦ Real.log (C₁ * n_val * s0sq / (u * Real.log u)))
          ((-(C₁ * n_val * s0sq) * (Real.log t + 1) / (t * Real.log t) ^ 2) /
            (C₁ * n_val * s0sq / (t * Real.log t))) t :=
        hd_num.log (div_pos (mul_pos (mul_pos hC1 hn_pos) hs0sq) hg_pos).ne'
      have hd_log2 : HasDerivAt (fun u ↦ Real.log (u * Real.log u / (Real.exp 1 * M_val)))
          (((Real.log t + 1) / (Real.exp 1 * M_val)) /
            (t * Real.log t / (Real.exp 1 * M_val))) t :=
        (hd_g.div_const (Real.exp 1 * M_val)).log
          (div_pos hg_pos (mul_pos (Real.exp_pos 1) hM_pos)).ne'
      have hd_phi : HasDerivAt φ
          (t⁻¹ * Real.log (C₁ * n_val * s0sq / (t * Real.log t)) +
            Real.log t * ((-(C₁ * n_val * s0sq) * (Real.log t + 1) / (t * Real.log t) ^ 2) /
              (C₁ * n_val * s0sq / (t * Real.log t))) -
            (((Real.log t + 1) / (Real.exp 1 * M_val)) /
              (t * Real.log t / (Real.exp 1 * M_val))) * D) t :=
        ((Real.hasDerivAt_log ht0.ne').mul hd_log1).sub (hd_log2.mul_const D)
      rw [hd_phi.deriv]
      have hA_pos : 0 < C₁ * n_val * s0sq := by positivity
      have heq_deriv :
          t⁻¹ * Real.log (C₁ * n_val * s0sq / (t * Real.log t)) +
            Real.log t * ((-(C₁ * n_val * s0sq) * (Real.log t + 1) / (t * Real.log t) ^ 2) /
              (C₁ * n_val * s0sq / (t * Real.log t))) -
            (((Real.log t + 1) / (Real.exp 1 * M_val)) /
              (t * Real.log t / (Real.exp 1 * M_val))) * D =
          (Real.log (C₁ * n_val * s0sq) - 2 * Real.log t - Real.log (Real.log t) - 1 -
            D * (1 + (Real.log t)⁻¹)) / t := by
        rw [Real.log_div hA_pos.ne' hg_pos.ne', Real.log_mul ht0.ne' hlt0.ne']
        field_simp [ht0.ne', hlt0.ne', hA_pos.ne', (Real.exp_pos 1).ne', hM_pos.ne']
        ring
      rw [heq_deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ ht0.le
      have hloglog : 0 ≤ Real.log (Real.log t) := Real.log_nonneg hlt_ge1
      have hD_le : D ≤ D * (1 + (Real.log t)⁻¹) :=
        le_mul_of_one_le_right hD.le (by linarith [inv_nonneg.mpr hlt0.le])
      linarith
  have hphi_le : φ x ≤ φ x₀ := hanti ⟨le_rfl, hx0_le⟩ ⟨hx0_le, le_rfl⟩ hx0_le
  have hphi0_le : φ x₀ ≤ 0 := by
    dsimp [φ]
    have h1 : Real.log (C₁ * n_val * s0sq / (x₀ * Real.log x₀)) ≤
        Real.log (C₁ * n_val * s0sq / (100 * Real.exp 1 * M_val)) :=
      Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hx0_prod_ge)
    have h2 : Real.log 100 ≤ Real.log (x₀ * Real.log x₀ / (Real.exp 1 * M_val)) := by
      refine Real.log_le_log (by norm_num) ?_
      rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) hM_pos)]
      linarith
    have hmul1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ Real.log x₀)
    have hmul2 := mul_le_mul_of_nonneg_right h2 hD.le
    dsimp [x₀] at hmul1 hphi0
    linarith
  have hres : φ x ≤ 0 := hphi_le.trans hphi0_le
  dsimp [φ] at hres; linarith

end Case2cHelpers

/-! ### 2. Case 2(c) (`⌊α n⌋₊ + 1 ≤ n₁ < ⌈β' n⌉₊`) -/

section Case2c

private lemma erDenseCase2c_term2_le {n k : ℕ} {p s₀ : ℝ}
    {M_n W_n L_α_n δ_c_n x γ ζ_ub : ℝ}
    (hp0n : 0 < p) (hs0n : 0 < s₀) (hn_pos : 0 < (n : ℝ)) (hk_pos : 0 < (k : ℝ))
    (hMe2 : Real.exp 2 ≤ M_n) (hM_eq : M_n = (n : ℝ) * p * s₀ ^ 2)
    (hM_pos : 0 < M_n) (hlogM_ge2 : 2 ≤ Real.log M_n) (hM_le_W : M_n ≤ 8 * W_n)
    (hLα_lb : (1 / 2 : ℝ) * Real.log (1 / p) ≤ L_α_n)
    (hx0_le : 200 * Real.exp 1 * M_n / Real.log M_n ≤ x)
    (hγ_ge_ratio : x * Real.log x / (Real.exp 1 * M_n) ≤ γ)
    (hlogγ_pos : 0 < Real.log γ) (hδ_pos : 0 < δ_c_n * Real.log (n : ℝ))
    (hζ_ub_eq : ζ_ub = 4 * (k : ℝ) * Real.log x / Real.log γ) (hζ_ub_pos : 0 < ζ_ub)
    (hderiv : Real.log ((Real.exp 5 / 4) * (n : ℝ) * s₀ ^ 2) ≤ δ_c_n * Real.log (n : ℝ))
    (hphi0 : Real.log (1600 * Real.exp 1 * W_n) * (2 * L_α_n) ≤
      Real.log 100 * (δ_c_n * Real.log (n : ℝ))) :
    ζ_ub * Real.log ((Real.exp 5 / 4) * (n : ℝ) * s₀ ^ 2 / (x * Real.log x)) ≤
      4 * (δ_c_n * Real.log (n : ℝ)) * (k : ℝ) := by
  let C₁ : ℝ := Real.exp 5 / 4
  have hC1_pos : 0 < C₁ := by positivity
  by_cases hneg : Real.log (C₁ * (n : ℝ) * s₀ ^ 2 / (x * Real.log x)) ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hζ_ub_pos.le hneg).trans (by positivity)
  · have hphi0_n : Real.log (200 * Real.exp 1 * M_n / Real.log M_n) *
        Real.log (C₁ * (n : ℝ) * s₀ ^ 2 / (100 * Real.exp 1 * M_n)) ≤
        Real.log 100 * (δ_c_n * Real.log (n : ℝ)) := by
      have hC1_le_100e : C₁ / (100 * Real.exp 1) ≤ 1 := by
        dsimp [C₁]
        have hexp4_le : Real.exp 4 ≤ 400 := by
          have h1 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
          have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
          have hpow : (Real.exp 1) ^ 4 ≤ (3 : ℝ) ^ 4 :=
            pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
          linarith only [hpow, h4]
        have hexp5 : Real.exp 5 = Real.exp 4 * Real.exp 1 := by
          rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.exp_add]
        rw [div_div, div_le_one (by positivity), hexp5]
        exact (mul_le_mul_of_nonneg_right hexp4_le (Real.exp_pos 1).le).trans_eq (by ring)
      have hnum_le : C₁ * (n : ℝ) * s₀ ^ 2 / (100 * Real.exp 1 * M_n) ≤ 1 / p := by
        have heq_p : C₁ * (n : ℝ) * s₀ ^ 2 / (100 * Real.exp 1 * M_n) =
            (C₁ / (100 * Real.exp 1)) * (1 / p) := by
          rw [hM_eq]; field_simp [hp0n.ne', hs0n.ne', (Real.exp_pos 1).ne']
        rw [heq_p]; exact mul_le_of_le_one_left (by positivity) hC1_le_100e
      have hlog_num_le : Real.log (C₁ * (n : ℝ) * s₀ ^ 2 / (100 * Real.exp 1 * M_n)) ≤
          2 * L_α_n := by
        have h1 := Real.log_le_log (by positivity) hnum_le
        have h2 : Real.log (1 / p) ≤ 2 * L_α_n := by linarith only [hLα_lb]
        exact h1.trans h2
      have hx0_ub : 200 * Real.exp 1 * M_n / Real.log M_n ≤ 1600 * Real.exp 1 * W_n := by
        calc 200 * Real.exp 1 * M_n / Real.log M_n
            ≤ 200 * Real.exp 1 * M_n / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one
              (by linarith only [hlogM_ge2])
          _ = 200 * Real.exp 1 * M_n := div_one _
          _ ≤ 200 * Real.exp 1 * (8 * W_n) := by gcongr
          _ = 1600 * Real.exp 1 * W_n := by ring
      have hx0_pos : 0 < 200 * Real.exp 1 * M_n / Real.log M_n :=
        div_pos (by positivity) (by linarith only [hlogM_ge2])
      have hx0_ge_one : 1 ≤ 200 * Real.exp 1 * M_n / Real.log M_n := by
        have h2_le_200e : (2 : ℝ) ≤ 200 * Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h1 : √M_n ≤ 200 * Real.exp 1 * M_n / Real.log M_n := by
          rw [le_div_iff₀ (by linarith only [hlogM_ge2])]
          calc √M_n * Real.log M_n ≤ √M_n * (2 * √M_n) :=
                mul_le_mul_of_nonneg_left (log_self_le_two_sqrt hM_pos) (Real.sqrt_nonneg _)
            _ = 2 * (√M_n) ^ 2 := by ring
            _ = 2 * M_n := by rw [Real.sq_sqrt hM_pos.le]
            _ ≤ (200 * Real.exp 1) * M_n := mul_le_mul_of_nonneg_right h2_le_200e hM_pos.le
        have h2 : 1 ≤ √M_n :=
          Real.one_le_sqrt.mpr (le_trans (by linarith only [Real.add_one_le_exp (2 : ℝ)]) hMe2)
        exact h2.trans h1
      have hlog_x0_le : Real.log (200 * Real.exp 1 * M_n / Real.log M_n) ≤
          Real.log (1600 * Real.exp 1 * W_n) := Real.log_le_log hx0_pos hx0_ub
      have hlog_x0_nn : 0 ≤ Real.log (200 * Real.exp 1 * M_n / Real.log M_n) :=
        Real.log_nonneg hx0_ge_one
      by_cases hnum_neg : Real.log (C₁ * (n : ℝ) * s₀ ^ 2 / (100 * Real.exp 1 * M_n)) ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos hlog_x0_nn hnum_neg).trans (by positivity)
      · have hnum_pos := not_le.mp hnum_neg
        exact (mul_le_mul hlog_x0_le hlog_num_le hnum_pos.le
          (hlog_x0_nn.trans hlog_x0_le)).trans hphi0
    have hphi := phi_bound_case2c hC1_pos hn_pos (sq_pos_of_pos hs0n) hMe2 hδ_pos hx0_le
      hderiv hphi0_n
    have hlog_ratio_le_γ : Real.log (x * Real.log x / (Real.exp 1 * M_n)) ≤ Real.log γ :=
      Real.log_le_log (by
        have h1 : 0 < x := lt_of_lt_of_le (div_pos (by positivity) (by linarith only [hlogM_ge2]))
          hx0_le
        have h2 : 0 < Real.log x := by
          have hx1 : 1 ≤ x := by
            have h2_le : (2 : ℝ) ≤ 200 * Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
            have hsq : √M_n ≤ 200 * Real.exp 1 * M_n / Real.log M_n := by
              rw [le_div_iff₀ (by linarith only [hlogM_ge2])]
              calc √M_n * Real.log M_n ≤ √M_n * (2 * √M_n) :=
                    mul_le_mul_of_nonneg_left (log_self_le_two_sqrt hM_pos) (Real.sqrt_nonneg _)
                _ = 2 * (√M_n) ^ 2 := by ring
                _ = 2 * M_n := by rw [Real.sq_sqrt hM_pos.le]
                _ ≤ (200 * Real.exp 1) * M_n := mul_le_mul_of_nonneg_right h2_le hM_pos.le
            have h1M : 1 ≤ √M_n :=
              Real.one_le_sqrt.mpr (le_trans (by linarith only [Real.add_one_le_exp (2 : ℝ)]) hMe2)
            exact (h1M.trans hsq).trans hx0_le
          have : 0 < Real.exp 1 := Real.exp_pos 1
          have hsq2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          have h1x : Real.exp 1 ≤ x := by
            have h2_le : (2 : ℝ) ≤ 200 * Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
            have hsq : √M_n ≤ 200 * Real.exp 1 * M_n / Real.log M_n := by
              rw [le_div_iff₀ (by linarith only [hlogM_ge2])]
              calc √M_n * Real.log M_n ≤ √M_n * (2 * √M_n) :=
                    mul_le_mul_of_nonneg_left (log_self_le_two_sqrt hM_pos) (Real.sqrt_nonneg _)
                _ = 2 * (√M_n) ^ 2 := by ring
                _ = 2 * M_n := by rw [Real.sq_sqrt hM_pos.le]
                _ ≤ (200 * Real.exp 1) * M_n := mul_le_mul_of_nonneg_right h2_le hM_pos.le
            have heM : Real.exp 1 ≤ √M_n := by
              rw [← Real.sqrt_sq (Real.exp_pos 1).le, ← hsq2]; exact Real.sqrt_le_sqrt hMe2
            exact heM.trans (hsq.trans hx0_le)
          linarith only [Real.log_le_log (Real.exp_pos 1) h1x, Real.log_exp 1]
        positivity) hγ_ge_ratio
    have h1 : Real.log x * Real.log (C₁ * (n : ℝ) * s₀ ^ 2 / (x * Real.log x)) ≤
        Real.log γ * (δ_c_n * Real.log (n : ℝ)) :=
      hphi.trans (mul_le_mul_of_nonneg_right hlog_ratio_le_γ hδ_pos.le)
    have h2 : (Real.log x / Real.log γ) *
        Real.log (C₁ * (n : ℝ) * s₀ ^ 2 / (x * Real.log x)) ≤
        δ_c_n * Real.log (n : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hlogγ_pos]; linarith only [h1]
    calc ζ_ub * Real.log (C₁ * (n : ℝ) * s₀ ^ 2 / (x * Real.log x))
        = 4 * (k : ℝ) * ((Real.log x / Real.log γ) *
            Real.log (C₁ * (n : ℝ) * s₀ ^ 2 / (x * Real.log x))) := by
          rw [hζ_ub_eq]; ring
      _ ≤ 4 * (k : ℝ) * (δ_c_n * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * (δ_c_n * Real.log (n : ℝ)) * (k : ℝ) := by ring

private lemma erDenseCase2cIntegrand_le {n : ℕ} {p s₀ : unitInterval}
    {c δ L_α_n W_n δ_c_n ν_c_n : ℝ}
    (hc : 0 < c) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hp0n : 0 < (p : ℝ)) (hpcn : (p : ℝ) ≤ 1 - c)
    (hs0n : 0 < (s₀ : ℝ)) (hpsn : (p : ℝ) * (s₀ : ℝ) < 1)
    (heq : (n : ℝ) * erAlpha (p : ℝ) * (s₀ : ℝ) ^ 2 = (2 - δ) * Real.log (n : ℝ))
    (hs0_rp : (s₀ : ℝ) ^ 2 ≤ (n : ℝ) ^ (-(3 / 4 : ℝ)))
    (hn3 : 3 ≤ n)
    (hMe2 : Real.exp 2 ≤ (n : ℝ) * (p : ℝ) * (s₀ : ℝ) ^ 2)
    (hp_th : (2 / c ^ 2) * (Real.log ((n : ℝ) * (p : ℝ) * (s₀ : ℝ) ^ 2) /
      (100 * ((n : ℝ) * (p : ℝ) * (s₀ : ℝ) ^ 2))) ≤ Real.exp (-20))
    (hn_invp : 1 / (p : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ))
    (hnrp_small : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 256)
    (hW_inv : 16 / (Real.log 100 * W_n) ≤ min (1 - c / 2) 1)
    (hLα_eq : L_α_n = Real.log (2 * Real.exp 1 / erAlpha (p : ℝ)))
    (hLα2 : 2 ≤ L_α_n)
    (hW_eq : W_n = Real.log (n : ℝ) / L_α_n)
    (hWe : Real.exp 1 ≤ W_n)
    (hδ_pos : 0 < δ_c_n * Real.log (n : ℝ))
    (hν_eq : ν_c_n = 4 * (L_α_n + δ_c_n * Real.log (n : ℝ)))
    (hs0_sq_c : (s₀ : ℝ) ≤ √(c / 2)) (hs0_small : (s₀ : ℝ) ≤ 1 / 100)
    (hderiv : Real.log ((Real.exp 5 / 4) * (n : ℝ) * (s₀ : ℝ) ^ 2) ≤ δ_c_n * Real.log (n : ℝ))
    (hphi0 : Real.log (1600 * Real.exp 1 * W_n) * (2 * L_α_n) ≤
      Real.log 100 * (δ_c_n * Real.log (n : ℝ)))
    (hαn21 : 21 ≤ erAlpha (p : ℝ) * (n : ℝ))
    (σ : Equiv.Perm (Fin n))
    (hcond : ⌊erAlpha (p : ℝ) * (n : ℝ)⌋₊ + 1 ≤ nodeOrbitCount σ 1 ∧
      (nodeOrbitCount σ 1 : ℝ) <
        (Real.log ((n : ℝ) * (p : ℝ) * (s₀ : ℝ) ^ 2) /
          (100 * ((n : ℝ) * (p : ℝ) * (s₀ : ℝ) ^ 2))) * (n : ℝ)) :
    erDenseCase2Integrand p s₀ n σ ≤
      Real.exp ((n : ℝ) ^ 2 * (s₀ : ℝ) ^ 6 / 2) *
        Real.exp (ν_c_n * (nodeOrbitCount σ 1 : ℝ) +
          (s₀ : ℝ) ^ 2 * (nodeOrbitCount σ 2 : ℝ) +
          ((s₀ : ℝ) ^ 2) ^ 2 * (edgeOrbitCount σ 2 : ℝ)) := by
  let M_n : ℝ := (n : ℝ) * (p : ℝ) * (s₀ : ℝ) ^ 2
  let C₁ : ℝ := Real.exp 5 / 4
  have hC1_pos : 0 < C₁ := by positivity
  set k := nodeOrbitCount σ 1
  have hkn : k ≤ n := by simpa [Fintype.card_fin] using nodeOrbitCount_one_le_card σ
  have hα_lt_k : erAlpha (p : ℝ) * (n : ℝ) < (k : ℝ) :=
    Nat.lt_of_floor_lt (by omega : ⌊erAlpha (p : ℝ) * (n : ℝ)⌋₊ < k)
  have hk_lt_β'n : (k : ℝ) < (Real.log M_n / (100 * M_n)) * (n : ℝ) := hcond.2
  have hα_lt_β' : erAlpha (p : ℝ) < Real.log M_n / (100 * M_n) :=
    lt_of_mul_lt_mul_right (hα_lt_k.trans hk_lt_β'n) (by positivity)
  have hKL := erKL_bounds hc hp0n hpcn
  have hp_le_exp20 : (p : ℝ) ≤ Real.exp (-20) :=
    (lt_of_le_of_lt (by
      calc (p : ℝ) = (2 / c ^ 2) * ((p : ℝ) * c ^ 2 / 2) := by
            field_simp [(sq_pos_of_pos hc).ne']
        _ ≤ (2 / c ^ 2) * erAlpha (p : ℝ) :=
            mul_le_mul_of_nonneg_left hKL.2.2.1 (by positivity))
      (mul_lt_mul_of_pos_left hα_lt_β' (by positivity))).le.trans hp_th
  have hLα_bounds := log_inv_erAlpha_bounds hp0n hp_le_exp20
  have hα_half_log := erAlpha_ge_half_mul_log_of_le_exp_neg_twenty hp0n hp_le_exp20
  have hM_pos : 0 < M_n := lt_of_lt_of_le (Real.exp_pos 2) hMe2
  have hlogM_ge2 : 2 ≤ Real.log M_n := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hMe2
  have hlogp_pos : 0 < Real.log (1 / (p : ℝ)) := hKL.2.2.2.1
  have hM_le_W : M_n ≤ 8 * W_n := by
    have h1 : M_n * ((1 / 2 : ℝ) * (p : ℝ) * Real.log (1 / (p : ℝ))) ≤ M_n * erAlpha (p : ℝ) :=
      mul_le_mul_of_nonneg_left hα_half_log hM_pos.le
    have h2 : M_n * erAlpha (p : ℝ) = (2 - δ) * Real.log (n : ℝ) * (p : ℝ) := by
      dsimp [M_n]; rw [show (n : ℝ) * (p : ℝ) * (s₀ : ℝ) ^ 2 * erAlpha (p : ℝ) =
        (n : ℝ) * erAlpha (p : ℝ) * (s₀ : ℝ) ^ 2 * (p : ℝ) by ring, heq]
    have h3 : M_n ≤ 4 * Real.log (n : ℝ) / Real.log (1 / (p : ℝ)) := by
      rw [le_div_iff₀ hlogp_pos]
      have h4 : M_n * Real.log (1 / (p : ℝ)) * (p : ℝ) ≤
          2 * (2 - δ) * Real.log (n : ℝ) * (p : ℝ) := by linarith only [h1, h2]
      have h5 : M_n * Real.log (1 / (p : ℝ)) ≤ 2 * (2 - δ) * Real.log (n : ℝ) :=
        le_of_mul_le_mul_right h4 hp0n
      have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have h6 : 2 * (2 - δ) * Real.log (n : ℝ) ≤ 4 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hδ0]) hlog0
      exact h5.trans h6
    calc M_n ≤ 4 * Real.log (n : ℝ) / Real.log (1 / (p : ℝ)) := h3
      _ ≤ 4 * Real.log (n : ℝ) / ((1 / 2 : ℝ) * L_α_n) := by
          gcongr; rw [hLα_eq]; linarith only [hLα_bounds.2]
      _ = 8 * W_n := by rw [hW_eq]; ring
  have hk_ge21 : 21 ≤ k := by have : 21 ≤ ⌊erAlpha (p : ℝ) * (n : ℝ)⌋₊ := Nat.le_floor hαn21; omega
  have hk2 : 2 ≤ k := by omega
  have hk_eq : #(erFixedPoints σ) = k := card_erFixedPoints_eq_nodeOrbitCount_one σ
  have hk1_ge_half : (k : ℝ) / 2 ≤ (k : ℝ) - 1 := by
    have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith only [hk2r]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let x : ℝ := 2 * Real.exp 1 * (n : ℝ) / (k : ℝ)
  have hx_eq_log : Real.log x ≤ L_α_n := by
    have hα_pos : 0 < erAlpha (p : ℝ) := erAlpha_pos hp0n (by linarith only [hpcn, hc])
    have h1 : x ≤ 2 * Real.exp 1 / erAlpha (p : ℝ) := by
      dsimp [x]; rw [div_le_div_iff₀ hk_pos hα_pos]
      calc 2 * Real.exp 1 * (n : ℝ) * erAlpha (p : ℝ)
          = 2 * Real.exp 1 * (erAlpha (p : ℝ) * (n : ℝ)) := by ring
        _ ≤ 2 * Real.exp 1 * (k : ℝ) := mul_le_mul_of_nonneg_left hα_lt_k.le (by positivity)
    rw [hLα_eq]; exact Real.log_le_log (by positivity) h1
  have hx0_le : 200 * Real.exp 1 * M_n / Real.log M_n ≤ x := by
    dsimp [x]
    rw [div_le_div_iff₀ (by linarith only [hlogM_ge2]) hk_pos]
    have h1 : (k : ℝ) * M_n < (Real.log M_n / 100) * (n : ℝ) := by
      have := mul_lt_mul_of_pos_right hk_lt_β'n hM_pos
      calc (k : ℝ) * M_n < (Real.log M_n / (100 * M_n) * (n : ℝ)) * M_n := this
        _ = (Real.log M_n / 100) * (n : ℝ) := by field_simp [hM_pos.ne']
    calc 200 * Real.exp 1 * M_n * (k : ℝ)
        = 2 * Real.exp 1 * (100 * ((k : ℝ) * M_n)) := by ring
      _ ≤ 2 * Real.exp 1 * (100 * ((Real.log M_n / 100) * (n : ℝ))) := by gcongr
      _ = 2 * Real.exp 1 * (n : ℝ) * Real.log M_n := by ring
  have hx_ge_sqrt : √M_n ≤ x := by
    refine le_trans ?_ hx0_le
    rw [le_div_iff₀ (by linarith only [hlogM_ge2])]
    have h2_le_200e : (2 : ℝ) ≤ 200 * Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    calc √M_n * Real.log M_n ≤ √M_n * (2 * √M_n) :=
          mul_le_mul_of_nonneg_left (log_self_le_two_sqrt hM_pos) (Real.sqrt_nonneg _)
      _ = 2 * (√M_n) ^ 2 := by ring
      _ = 2 * M_n := by rw [Real.sq_sqrt hM_pos.le]
      _ ≤ (200 * Real.exp 1) * M_n := mul_le_mul_of_nonneg_right h2_le_200e hM_pos.le
  have hx_ge_exp1 : Real.exp 1 ≤ x := by
    have hsq2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h1 : Real.exp 1 ≤ √M_n := by
      rw [← Real.sqrt_sq (Real.exp_pos 1).le, ← hsq2]
      exact Real.sqrt_le_sqrt hMe2
    exact h1.trans hx_ge_sqrt
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_ge_exp1
  have hlogx_ge1 : 1 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx_ge_exp1
  have hlogx_ge_half_logM : (1 / 2 : ℝ) * Real.log M_n ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hM_pos) hx_ge_sqrt
    rwa [Real.sqrt_eq_rpow, Real.log_rpow hM_pos] at h1
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge1]
  have hx_prod_ge : x * Real.log x ≥ 100 * Real.exp 1 * M_n := by
    have hx0_prod : 100 * Real.exp 1 * M_n ≤
        (200 * Real.exp 1 * M_n / Real.log M_n) * Real.log x := by
      calc 100 * Real.exp 1 * M_n
          = (200 * Real.exp 1 * M_n / Real.log M_n) * ((1 / 2 : ℝ) * Real.log M_n) := by
            field_simp [(by linarith only [hlogM_ge2] : Real.log M_n ≠ 0)]; ring
        _ ≤ (200 * Real.exp 1 * M_n / Real.log M_n) * Real.log x :=
            mul_le_mul_of_nonneg_left hlogx_ge_half_logM (by positivity)
    exact hx0_prod.trans (mul_le_mul_of_nonneg_right hx0_le hlogx_pos.le)
  let γ := erDenseGamma (p : ℝ) (s₀ : ℝ) n k
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith only [hk1_ge_half, hk_pos]
  have hγ_ge_ratio : x * Real.log x / (Real.exp 1 * M_n) ≤ γ := by
    have hden_le : ((k : ℝ) - 1) * (p : ℝ) * (s₀ : ℝ) ^ 2 ≤
        (k : ℝ) * (p : ℝ) * (s₀ : ℝ) ^ 2 := by gcongr; linarith only
    have hden_pos : 0 < ((k : ℝ) - 1) * (p : ℝ) * (s₀ : ℝ) ^ 2 := by positivity
    have heq_ratio : x * Real.log x / (Real.exp 1 * M_n) =
        2 * Real.log x / ((k : ℝ) * (p : ℝ) * (s₀ : ℝ) ^ 2) := by
      dsimp [x, M_n]; field_simp [hk_pos.ne', (Real.exp_pos 1).ne', hp0n.ne', hs0n.ne']
    rw [heq_ratio]; dsimp [γ]; rw [erDenseGamma_def]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hratio_ge100 : 100 ≤ x * Real.log x / (Real.exp 1 * M_n) := by
    rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) hM_pos)]; linarith only [hx_prod_ge]
  have hγ_ge100 : 100 ≤ γ := hratio_ge100.trans hγ_ge_ratio
  have hlogγ_ge_log100 : Real.log 100 ≤ Real.log γ := Real.log_le_log (by norm_num) hγ_ge100
  have hlogγ_pos : 0 < Real.log γ := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlogγ_ge_log100
  have hpγ_le : (p : ℝ) * γ ≤ 4 / W_n := by
    have hden_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ ((k : ℝ) - 1) * (s₀ : ℝ) ^ 2 := by
      have h1 : (2 - δ) * Real.log (n : ℝ) ≤ (k : ℝ) * (s₀ : ℝ) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hα_lt_k.le (sq_nonneg (s₀ : ℝ))
        have h2 : erAlpha (p : ℝ) * (n : ℝ) * (s₀ : ℝ) ^ 2 = (2 - δ) * Real.log (n : ℝ) := by
          linarith only [heq]
        linarith only [hmul, h2]
      have h2 : Real.log (n : ℝ) ≤ (2 - δ) * Real.log (n : ℝ) :=
        le_mul_of_one_le_left hlogn_pos.le (by linarith only [hδ1])
      have h3 := mul_le_mul_of_nonneg_right hk1_ge_half (sq_nonneg (s₀ : ℝ))
      linarith only [h1, h2, h3]
    have hpγ_eq : (p : ℝ) * γ = 2 * Real.log x / (((k : ℝ) - 1) * (s₀ : ℝ) ^ 2) := by
      dsimp [γ, x]; rw [erDenseGamma_def]; field_simp [hp0n.ne']
    rw [hpγ_eq]
    calc 2 * Real.log x / (((k : ℝ) - 1) * (s₀ : ℝ) ^ 2)
        ≤ 2 * L_α_n / ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by gcongr
      _ = 4 / W_n := by
          rw [hW_eq]; field_simp [(by linarith only [hLα2] : L_α_n ≠ 0), hlogn_pos.ne']; norm_num
  have hs0γ_le : (s₀ : ℝ) * γ ≤ 1 / 64 := by
    have hs0_le : (s₀ : ℝ) ≤ (n : ℝ) ^ (-(3 / 8 : ℝ)) := by
      have h1 : (s₀ : ℝ) ≤ √((n : ℝ) ^ (-(3 / 4 : ℝ))) :=
        (Real.sqrt_sq hs0n.le).symm ▸ Real.sqrt_le_sqrt hs0_rp
      refine h1.trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
    have hdiv_le : (s₀ : ℝ) / (p : ℝ) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [div_eq_mul_one_div]
      refine (mul_le_mul hs0_le hn_invp (by positivity) (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hn_pos]; norm_num
    have hW_ge_one : 1 ≤ W_n := le_trans (by linarith only [Real.exp_one_gt_d9]) hWe
    have hpγ_le4 : (p : ℝ) * γ ≤ 4 := hpγ_le.trans (div_le_self (by norm_num) hW_ge_one)
    calc (s₀ : ℝ) * γ = ((s₀ : ℝ) / (p : ℝ)) * ((p : ℝ) * γ) := by field_simp [hp0n.ne']
      _ ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) * 4 :=
          mul_le_mul hdiv_le hpγ_le4 (by positivity) (by positivity)
      _ ≤ (1 / 256 : ℝ) * 4 := by gcongr
      _ = 1 / 64 := by norm_num
  set m : ℝ := (k.choose 2 : ℝ); set ζ : ℝ := erDenseZeta (p : ℝ) (s₀ : ℝ) n k
  have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.choose_pos hk2)
  have hζ_lb : m * (p : ℝ) * (s₀ : ℝ) ^ 2 ≤ ζ :=
    choose_two_mul_p_sq_le_erDenseZeta hp0n.le n k hk2 hkn
  have hζ_pos : 0 < ζ := lt_of_lt_of_le (by positivity) hζ_lb
  let ζ_ub : ℝ := 4 * (k : ℝ) * Real.log x / Real.log γ
  have hζ_ub_pos : 0 < ζ_ub := by positivity
  have hm_eq : m = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    dsimp [m]
    have h := two_mul_choose_two k
    have h' : (2 * k.choose 2 : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h'
    linarith only [h']
  have hζ_le_ub : ζ ≤ ζ_ub := by
    have hexpW := exp_one_add_lambertW_div_exp_le_four_mul_div_log hγ_ge100
    have hprod_eq : m * (p : ℝ) * (s₀ : ℝ) ^ 2 * (4 * γ / Real.log γ) = ζ_ub := by
      dsimp [ζ_ub, γ, x]; rw [erDenseGamma_def, hm_eq]
      field_simp [hp0n.ne', hs0n.ne', hk1_pos.ne', hlogγ_pos.ne']
    rw [← hprod_eq]; dsimp [ζ]; rw [erDenseZeta_def]
    exact mul_le_mul_of_nonneg_left hexpW (by positivity)
  have hζ_ub_le_ms : ζ_ub ≤ min (1 - c / 2) 1 * m * (s₀ : ℝ) ^ 2 := by
    have hprod_eq : ζ_ub = (4 * ((p : ℝ) * γ) / Real.log γ) * m * (s₀ : ℝ) ^ 2 := by
      dsimp [ζ_ub, γ, x]; rw [erDenseGamma_def, hm_eq]
      field_simp [hp0n.ne', hs0n.ne', hk1_pos.ne', hlogγ_pos.ne']
    have hcoef_le : 4 * ((p : ℝ) * γ) / Real.log γ ≤ min (1 - c / 2) 1 := by
      have hW_pos : 0 < W_n := lt_of_lt_of_le (Real.exp_pos 1) hWe
      have hnum_le : 4 * ((p : ℝ) * γ) ≤ 4 * (4 / W_n) :=
        mul_le_mul_of_nonneg_left hpγ_le (by norm_num)
      have hdiv_le : 4 * ((p : ℝ) * γ) / Real.log γ ≤ (4 * (4 / W_n)) / Real.log 100 :=
        div_le_div₀ (by positivity) hnum_le (Real.log_pos (by norm_num)) hlogγ_ge_log100
      exact hdiv_le.trans ((by ring : 4 * (4 / W_n) / Real.log 100 =
        16 / (Real.log 100 * W_n)).symm ▸ hW_inv)
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le hm_pos.le) (sq_nonneg _)
  have hζ_ub_le_c : ζ ≤ (1 - c / 2) * m * (s₀ : ℝ) ^ 2 :=
    hζ_le_ub.trans (hζ_ub_le_ms.trans (by gcongr; exact min_le_left _ _))
  have hζ_ub_le_A : ζ_ub ≤ m * (s₀ : ℝ) ^ 2 :=
    hζ_ub_le_ms.trans (by
      calc min (1 - c / 2) 1 * m * (s₀ : ℝ) ^ 2 ≤ 1 * m * (s₀ : ℝ) ^ 2 := by
            gcongr; exact min_le_right _ _
        _ = m * (s₀ : ℝ) ^ 2 := by ring)
  have hs2_c : (s₀ : ℝ) ^ 2 ≤ c / 2 :=
    (pow_le_pow_left₀ s₀.2.1 hs0_sq_c 2).trans_eq (Real.sq_sqrt (by positivity))
  have hfp := erDenseFixedPointIntegral_drop_neg_le hc hp0n hpcn hs0n hs0_small hs2_c
    (by linarith only [hγ_ge100] : 0 ≤ γ) hs0γ_le (by omega : 2 ≤ #(erFixedPoints σ))
    (hk_eq.symm ▸ le_rfl) (hk_eq.symm ▸ hζ_ub_le_c)
  rw [hk_eq] at hfp
  rw [erDenseCase2Integrand_def]
  refine (mul_le_mul (er_prod_nonFixed_le hpsn σ) hfp (integral_nonneg fun _ ↦ mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)) (by positivity)).trans ?_
  have hexp_lhs : Real.exp ((n : ℝ) ^ 2 * (s₀ : ℝ) ^ 6 / 2) *
      Real.exp ((s₀ : ℝ) ^ 2 * (nodeOrbitCount σ 2 : ℝ) +
        (s₀ : ℝ) ^ 4 * (edgeOrbitCount σ 2 : ℝ)) *
      Real.exp (ζ * Real.log (Real.exp 1 * m * (s₀ : ℝ) ^ 2 / ζ) + 3 * ζ) =
      Real.exp ((n : ℝ) ^ 2 * (s₀ : ℝ) ^ 6 / 2 +
        (s₀ : ℝ) ^ 2 * (nodeOrbitCount σ 2 : ℝ) + (s₀ : ℝ) ^ 4 * (edgeOrbitCount σ 2 : ℝ) +
        (ζ * Real.log (Real.exp 1 * m * (s₀ : ℝ) ^ 2 / ζ) + 3 * ζ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hexp_rhs : Real.exp ((n : ℝ) ^ 2 * (s₀ : ℝ) ^ 6 / 2) *
      Real.exp (ν_c_n * (k : ℝ) + (s₀ : ℝ) ^ 2 * (nodeOrbitCount σ 2 : ℝ) +
        ((s₀ : ℝ) ^ 2) ^ 2 * (edgeOrbitCount σ 2 : ℝ)) =
      Real.exp ((n : ℝ) ^ 2 * (s₀ : ℝ) ^ 6 / 2 +
        (ν_c_n * (k : ℝ) + (s₀ : ℝ) ^ 2 * (nodeOrbitCount σ 2 : ℝ) +
          ((s₀ : ℝ) ^ 2) ^ 2 * (edgeOrbitCount σ 2 : ℝ))) := by
    rw [← Real.exp_add]
  change Real.exp ((n : ℝ) ^ 2 * (s₀ : ℝ) ^ 6 / 2) *
      Real.exp ((s₀ : ℝ) ^ 2 * (nodeOrbitCount σ 2 : ℝ) +
        (s₀ : ℝ) ^ 4 * (edgeOrbitCount σ 2 : ℝ)) *
      Real.exp (ζ * Real.log (Real.exp 1 * m * (s₀ : ℝ) ^ 2 / ζ) + 3 * ζ) ≤
    Real.exp ((n : ℝ) ^ 2 * (s₀ : ℝ) ^ 6 / 2) *
      Real.exp (ν_c_n * (k : ℝ) + (s₀ : ℝ) ^ 2 * (nodeOrbitCount σ 2 : ℝ) +
        ((s₀ : ℝ) ^ 2) ^ 2 * (edgeOrbitCount σ 2 : ℝ))
  rw [hexp_lhs, hexp_rhs, Real.exp_le_exp]
  have hmono_log : ζ * Real.log (Real.exp 1 * m * (s₀ : ℝ) ^ 2 / ζ) + 3 * ζ ≤
      ζ_ub * Real.log (Real.exp 4 * (m * (s₀ : ℝ) ^ 2) / ζ_ub) := by
    have h1 : ζ * Real.log (Real.exp 1 * m * (s₀ : ℝ) ^ 2 / ζ) + 3 * ζ =
        ζ * Real.log (Real.exp 4 * (m * (s₀ : ℝ) ^ 2) / ζ) := by
      have heq1 : Real.exp 4 * (m * (s₀ : ℝ) ^ 2) / ζ =
          Real.exp 3 * (Real.exp 1 * m * (s₀ : ℝ) ^ 2 / ζ) := by
        rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.exp_add]; ring
      rw [heq1, Real.log_mul (Real.exp_pos 3).ne' (by positivity), Real.log_exp]; ring
    rw [h1]
    exact mul_log_exp_four_div_mono (by positivity) hζ_pos hζ_le_ub hζ_ub_le_A
  have hlog_ub : Real.log (Real.exp 4 * (m * (s₀ : ℝ) ^ 2) / ζ_ub) ≤
      Real.log (Real.log γ) + Real.log (C₁ * (n : ℝ) * (s₀ : ℝ) ^ 2 / (x * Real.log x)) := by
    have hdiv_le : Real.exp 4 * (m * (s₀ : ℝ) ^ 2) / ζ_ub ≤
        Real.log γ * (C₁ * (n : ℝ) * (s₀ : ℝ) ^ 2 / (x * Real.log x)) := by
      have hm_le := choose_two_le_sq_div_two k
      have hC1_eq : Real.exp 4 / 8 * (k : ℝ) = C₁ * (n : ℝ) / x := by
        dsimp [C₁, x]; field_simp [hk_pos.ne', (Real.exp_pos 1).ne']
        rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.exp_add]; ring
      calc Real.exp 4 * (m * (s₀ : ℝ) ^ 2) / ζ_ub
          ≤ Real.exp 4 * ((k : ℝ) ^ 2 / 2 * (s₀ : ℝ) ^ 2) /
              (4 * (k : ℝ) * Real.log x / Real.log γ) := by gcongr
        _ = (Real.exp 4 / 8 * (k : ℝ)) * (s₀ : ℝ) ^ 2 * Real.log γ / Real.log x := by
            field_simp [hk_pos.ne', hlogx_pos.ne', hlogγ_pos.ne']; ring
        _ = (C₁ * (n : ℝ) / x) * (s₀ : ℝ) ^ 2 * Real.log γ / Real.log x := by rw [hC1_eq]
        _ = Real.log γ * (C₁ * (n : ℝ) * (s₀ : ℝ) ^ 2 / (x * Real.log x)) := by ring
    have h1 := Real.log_le_log (by positivity) hdiv_le
    rwa [Real.log_mul hlogγ_pos.ne' (by positivity)] at h1
  have hterm1 : ζ_ub * Real.log (Real.log γ) ≤ 4 * L_α_n * (k : ℝ) := by
    have hloglogγ : Real.log (Real.log γ) ≤ Real.log γ := by
      linarith only [Real.log_le_sub_one_of_pos hlogγ_pos]
    have h1 : ζ_ub * Real.log (Real.log γ) ≤ ζ_ub * Real.log γ :=
      mul_le_mul_of_nonneg_left hloglogγ hζ_ub_pos.le
    have h2 : ζ_ub * Real.log γ = 4 * Real.log x * (k : ℝ) := by
      dsimp [ζ_ub]; field_simp [hlogγ_pos.ne']
    rw [h2] at h1
    exact h1.trans (by gcongr)
  have hterm2 := erDenseCase2c_term2_le hp0n hs0n hn_pos hk_pos hMe2 rfl hM_pos hlogM_ge2 hM_le_W
    (by rw [hLα_eq]; exact hLα_bounds.1) hx0_le hγ_ge_ratio hlogγ_pos hδ_pos rfl
    hζ_ub_pos hderiv hphi0
  have hcomb : ζ * Real.log (Real.exp 1 * m * (s₀ : ℝ) ^ 2 / ζ) + 3 * ζ ≤ ν_c_n * (k : ℝ) := by
    calc ζ * Real.log (Real.exp 1 * m * (s₀ : ℝ) ^ 2 / ζ) + 3 * ζ
        ≤ ζ_ub * Real.log (Real.exp 4 * (m * (s₀ : ℝ) ^ 2) / ζ_ub) := hmono_log
      _ ≤ ζ_ub * (Real.log (Real.log γ) +
            Real.log (C₁ * (n : ℝ) * (s₀ : ℝ) ^ 2 / (x * Real.log x))) :=
          mul_le_mul_of_nonneg_left hlog_ub hζ_ub_pos.le
      _ = ζ_ub * Real.log (Real.log γ) +
            ζ_ub * Real.log (C₁ * (n : ℝ) * (s₀ : ℝ) ^ 2 / (x * Real.log x)) := by ring
      _ ≤ 4 * L_α_n * (k : ℝ) + 4 * (δ_c_n * Real.log (n : ℝ)) * (k : ℝ) :=
          add_le_add hterm1 hterm2
      _ = ν_c_n * (k : ℝ) := by rw [hν_eq]; ring
  have hk_cast : (nodeOrbitCount σ 1 : ℝ) = (k : ℝ) := rfl
  have hcomb' : ζ * Real.log (Real.exp 1 * m * (s₀ : ℝ) ^ 2 / ζ) + 3 * ζ ≤
      ν_c_n * (nodeOrbitCount σ 1 : ℝ) := hk_cast ▸ hcomb
  have hpow4 : ((s₀ : ℝ) ^ 2) ^ 2 = (s₀ : ℝ) ^ 4 := by ring
  rw [hpow4]
  linarith only [hcomb']

private lemma er_dense_case2c_aux {δ c : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hc : 0 < c)
    {p s₀ : ℕ → unitInterval} (hp0 : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ))
    (hpc : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c)
    (hp_dense : Tendsto (fun n : ℕ ↦ Real.log (1 / (p n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0))
    (hs0_bounds : ∀ᶠ n : ℕ in atTop,
      0 < (s₀ n : ℝ) ∧ (s₀ n : ℝ) < 1 / 8 ∧ (p n : ℝ) * (s₀ n : ℝ) < 1)
    (hs0_eq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * erAlpha (p n : ℝ) * (s₀ n : ℝ) ^ 2 = (2 - δ) * Real.log (n : ℝ))
    (hs0_rpow : ∀ᶠ n : ℕ in atTop, (s₀ n : ℝ) ^ 2 ≤ (n : ℝ) ^ (-(3 / 4 : ℝ)))
    (hs0_lim : Tendsto (fun n : ℕ ↦ (s₀ n : ℝ)) atTop (𝓝 0))
    (hns4 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (s₀ n : ℝ) ^ 4) atTop (𝓝 0))
    (hn2s6 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (s₀ n : ℝ) ^ 6) atTop (𝓝 0))
    (hαn_top : Tendsto (fun n : ℕ ↦ erAlpha (p n : ℝ) * (n : ℝ)) atTop atTop)
    (hlog_αn : Tendsto (fun n : ℕ ↦ Real.log (erAlpha (p n : ℝ) * (n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 1))
    (hM_top : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2) atTop atTop)
    (hM_ub : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2 ≤ (4 / c ^ 2) * Real.log (n : ℝ)) :
    let M := fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2
    Tendsto (fun n : ℕ ↦ ∫ σ : Equiv.Perm (Fin n),
      (if ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ + 1 ≤ nodeOrbitCount σ 1 ∧
          nodeOrbitCount σ 1 < ⌈erBetaPrime M n * (n : ℝ)⌉₊ then
        erDenseCase2Integrand (p n) (s₀ n) n σ else 0)
      ∂Equiv.Perm.uniformMeasure (Fin n)) atTop (𝓝 0) := by
  intro M
  have hc1 : c < 1 := by obtain ⟨n₀, hn0, hnc⟩ := (hp0.and hpc).exists; linarith
  obtain ⟨_, hβ'_lim, hβ_rel, hβ'n_top, _, hlog_β'n⟩ := erBeta_asymptotics hc hM_top hM_ub
  let L_α : ℕ → ℝ := fun n ↦ Real.log (2 * Real.exp 1 / erAlpha (p n : ℝ))
  have hLα_ge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ L_α n := by
    filter_upwards [hp0, hpc] with n hp0n hpcn
    have hα_pos : 0 < erAlpha (p n : ℝ) := erAlpha_pos hp0n (by linarith)
    have hα_le : erAlpha (p n : ℝ) ≤ 1 / 2 := erAlpha_le_half hp0n.le (p n).2.2
    have h1 : Real.exp 2 ≤ 2 * Real.exp 1 / erAlpha (p n : ℝ) := by
      have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      rw [hexp2]
      exact (mul_le_mul_of_nonneg_left he (Real.exp_pos 1).le).trans
        ((le_div_iff₀ hα_pos).mpr (by nlinarith [Real.exp_pos 1]))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) h1
  have hLα_div_log_zero : Tendsto (fun n ↦ L_α n / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have hlog_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hup : Tendsto (fun n : ℕ ↦ Real.log (4 * Real.exp 1 / c ^ 2) / Real.log (n : ℝ) +
        Real.log (1 / (p n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hlog_top).add hp_dense
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [eventually_ge_atTop 2, hLα_ge2] with n hn2 hL
      exact div_nonneg (by linarith) (Real.log_pos (by exact_mod_cast hn2)).le
    · filter_upwards [eventually_ge_atTop 2, hp0, hpc] with n hn2 hp0n hpcn
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have hα_pos : 0 < erAlpha (p n : ℝ) := erAlpha_pos hp0n (by linarith)
      have hKL := erKL_bounds hc hp0n hpcn
      have hle : 2 * Real.exp 1 / erAlpha (p n : ℝ) ≤
          4 * Real.exp 1 / c ^ 2 * (1 / (p n : ℝ)) := by
        rw [show 4 * Real.exp 1 / c ^ 2 * (1 / (p n : ℝ)) =
            2 * Real.exp 1 / ((p n : ℝ) * c ^ 2 / 2) by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hKL.2.2.1
      have hlog_le := Real.log_le_log (div_pos (by positivity) hα_pos) hle
      rw [Real.log_mul (by positivity) (one_div_pos.mpr hp0n).ne'] at hlog_le
      calc L_α n / Real.log (n : ℝ)
          ≤ (Real.log (4 * Real.exp 1 / c ^ 2) + Real.log (1 / (p n : ℝ))) /
              Real.log (n : ℝ) := div_le_div_of_nonneg_right hlog_le hlogn_pos.le
        _ = _ := by ring
  let W : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) / L_α n
  have hW_top : Tendsto W atTop atTop := by
    refine tendsto_atTop.mpr fun B ↦ ?_
    set R : ℝ := max B 1
    filter_upwards [eventually_ge_atTop 2, hLα_ge2,
      hLα_div_log_zero.eventually (ge_mem_nhds (inv_pos.mpr (by positivity : 0 < R)))] with
      n hn2 hL hdiv
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have h1 : R * L_α n ≤ Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left ((div_le_iff₀ hlogn_pos).mp hdiv) (by positivity : 0 ≤ R)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity : R ≠ 0), one_mul] at this
    exact (le_max_left B 1).trans ((le_div_iff₀ (by linarith)).mpr h1)
  let δ_c : ℕ → ℝ := fun n ↦ (Real.log (W n))⁻¹
  have hδc_lim : Tendsto δ_c atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hW_top)
  let ν_c : ℕ → ℝ := fun n ↦ 4 * (L_α n + δ_c n * Real.log (n : ℝ))
  have hν_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ ν_c n := by
    filter_upwards [eventually_ge_atTop 2, hLα_ge2,
      hW_top.eventually_ge_atTop 1] with n hn2 hL hW1
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hlogW : 0 ≤ Real.log (W n) := Real.log_nonneg hW1
    dsimp [ν_c, δ_c]; positivity
  have hν_div_log : Tendsto (fun n ↦ ν_c n / Real.log (n : ℝ)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n ↦ 4 * (L_α n / Real.log (n : ℝ) + δ_c n)) atTop (𝓝 0) := by
      simpa using (hLα_div_log_zero.add hδc_lim).const_mul 4
    refine hlim.congr' ((eventually_ge_atTop 2).mono fun n hn2 ↦ ?_)
    have hlogn_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn2)).ne'
    dsimp [ν_c]; field_simp [hlogn_ne]
  let a_c : ℕ → ℕ := fun n ↦ ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ + 1
  let b_c : ℕ → ℕ := fun n ↦ min n (⌈erBetaPrime M n * (n : ℝ)⌉₊ - 1)
  have ha_top : Tendsto a_c atTop atTop := tendsto_atTop.mpr fun B ↦
    (hαn_top.eventually_ge_atTop (B : ℝ)).mono fun n hn ↦
      Nat.le_trans (Nat.le_floor hn) (Nat.le_succ _)
  have hb_top : Tendsto b_c atTop atTop := tendsto_atTop.mpr fun B ↦
    ((eventually_ge_atTop B).and (hβ'n_top.eventually_ge_atTop ((B : ℝ) + 1))).mono fun n
      ⟨hn1, hn2⟩ ↦ by
      refine le_min hn1 ?_
      have hceil : B < ⌈erBetaPrime M n * (n : ℝ)⌉₊ := Nat.lt_ceil.mpr (by linarith)
      omega
  have hb_le : ∀ᶠ n : ℕ in atTop, 1 ≤ b_c n ∧ b_c n ≤ n :=
    (hb_top.eventually_ge_atTop 1).mono fun n hn ↦ ⟨hn, min_le_left _ _⟩
  have ha_cond : ∀ᶠ n : ℕ in atTop, ν_c n ≤ Real.log (a_c n : ℝ) - 3 := by
    have hlog_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 2,
      hlog_αn.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hν_div_log.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hlog_top.eventually_ge_atTop 12, hαn_top.eventually_ge_atTop 1] with
      n hn2 hα_gt hν_lt hlogn12 hαn1
    dsimp only [Function.comp_apply] at hlogn12
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have h1 : erAlpha (p n : ℝ) * (n : ℝ) ≤ (a_c n : ℝ) := by
      have := Nat.lt_floor_add_one (erAlpha (p n : ℝ) * (n : ℝ))
      dsimp [a_c]; push_cast; linarith
    have hlog_a : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (a_c n : ℝ) :=
      ((lt_div_iff₀ hlogn_pos).mp hα_gt).le.trans (Real.log_le_log (by linarith) h1)
    have hν_le : ν_c n ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) := ((div_lt_iff₀ hlogn_pos).mp hν_lt).le
    linarith
  have hb_cond : ∀ᶠ n : ℕ in atTop, 0 * (b_c n : ℝ) + ν_c n + 2 - Real.log (b_c n : ℝ) ≤ 0 := by
    have hlog_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 2, hβ_rel, hβ'n_top.eventually_ge_atTop 2, hlog_β'n,
      hν_div_log.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
      hlog_top.eventually_ge_atTop (4 * (2 - Real.log (1 / 2 : ℝ)))] with
      n hn2 ⟨hβ'pos, hβ'le, hβ1⟩ hβ'n2 hlog_lb hν_lt hlogn_big
    dsimp only [Function.comp_apply] at hlogn_big
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hceil_le_n : ⌈erBetaPrime M n * (n : ℝ)⌉₊ ≤ n :=
      Nat.ceil_le.mpr (by nlinarith [hβ'le.trans hβ1])
    have hceil_ge2 : 2 ≤ ⌈erBetaPrime M n * (n : ℝ)⌉₊ := by
      have : 1 < ⌈erBetaPrime M n * (n : ℝ)⌉₊ := Nat.lt_ceil.mpr (by norm_num; linarith)
      omega
    have hbc_eq : (b_c n : ℝ) = ((⌈erBetaPrime M n * (n : ℝ)⌉₊ - 1 : ℕ) : ℝ) := by
      dsimp [b_c]; rw [min_eq_right (by omega)]
    have hbc_ge : (1 / 2 : ℝ) * (erBetaPrime M n * (n : ℝ)) ≤ (b_c n : ℝ) := by
      rw [hbc_eq, Nat.cast_sub (by omega), Nat.cast_one]
      have h1 : erBetaPrime M n * (n : ℝ) ≤ (⌈erBetaPrime M n * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      linarith
    have hlog_b : (1 / 2 : ℝ) * Real.log (n : ℝ) + Real.log (1 / 2 : ℝ) ≤ Real.log (b_c n : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hbc_ge
      rw [Real.log_mul (by norm_num) (by positivity)] at h1
      linarith
    have hν_le : ν_c n ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) := ((div_lt_iff₀ hlogn_pos).mp hν_lt).le
    linarith
  have hmain_zero := tendsto_integral_exp_n1n2_indicator_zero (μ := fun _ ↦ 0) (ν := ν_c)
    (τ := fun n ↦ (s₀ n : ℝ) ^ 2) (a := a_c) (b := b_c)
    (Eventually.of_forall fun _ ↦ le_rfl) hν_nn (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hns4.congr fun n ↦ by ring) hb_le hb_top hb_cond ha_top ha_cond
  have hE_lim := tendsto_er_exp_ge_three_one hn2s6
  refine squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun σ ↦ by
    split_ifs
    · exact erDenseCase2Integrand_nonneg (p n) (s₀ n) n σ
    · exact le_rfl) ?_ (by simpa using hE_lim.mul hmain_zero)
  let C₁ : ℝ := Real.exp 5 / 4
  have hinv_p_ub : ∀ᶠ n : ℕ in atTop, 1 / (p n : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hp0,
      hp_dense.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with n hn2 hp0n hden
    have hn_pos : (0 : ℝ) < n := by positivity
    have hmul := (div_le_iff₀ (Real.log_pos (by exact_mod_cast hn2))).mp hden
    calc 1 / (p n : ℝ) = Real.exp (Real.log (1 / (p n : ℝ))) :=
          (Real.exp_log (one_div_pos.mpr hp0n)).symm
      _ ≤ Real.exp ((1 / 8 : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (n : ℝ) ^ (1 / 8 : ℝ) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  have hW_log_ratio : Tendsto (fun n ↦ Real.log (W n) / W n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hW_top
  have hW_log_sq_ratio : Tendsto (fun n ↦ Real.log (W n) ^ 2 / W n) atTop (𝓝 0) :=
    tendsto_log_sq_div_id_filter.comp hW_top
  have hlog_log_ratio : Tendsto
      (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / (δ_c n * Real.log (n : ℝ))) atTop (𝓝 0) := by
    have hlog_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) ^ 2 / Real.log (n : ℝ))
        atTop (𝓝 0) := tendsto_log_sq_div_id_filter.comp hlog_top
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop 3, hW_top.eventually_ge_atTop 1] with n hn3 hW1
      have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
        have h3 : Real.exp 1 ≤ (n : ℝ) := by
          have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          exact this.trans (by exact_mod_cast hn3)
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
      have hlogW : 0 ≤ Real.log (W n) := Real.log_nonneg hW1
      have hloglog : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlogn_ge1
      dsimp [δ_c]; positivity
    · filter_upwards [eventually_ge_atTop 3, hLα_ge2, hW_top.eventually_ge_atTop 1] with
        n hn3 hL2 hW1
      have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
        have h3 : Real.exp 1 ≤ (n : ℝ) := by
          have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          exact this.trans (by exact_mod_cast hn3)
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
      have hW_le_logn : W n ≤ Real.log (n : ℝ) := by
        dsimp [W]; exact div_le_self (by linarith) (by linarith)
      have hlogW_le : Real.log (W n) ≤ Real.log (Real.log (n : ℝ)) :=
        Real.log_le_log (by linarith) hW_le_logn
      have hloglog : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hlogn_ge1
      dsimp only [δ_c]
      rw [← div_div, div_inv_eq_mul,
        div_le_div_iff_of_pos_right (by linarith : 0 < Real.log (n : ℝ))]
      rw [sq]; exact mul_le_mul_of_nonneg_left hlogW_le hloglog
  have hp_thr : ∀ᶠ n : ℕ in atTop, (2 / c ^ 2) * erBetaPrime M n ≤ Real.exp (-20) :=
    (hβ'_lim.const_mul (2 / c ^ 2)).eventually (Iic_mem_nhds (by simpa using Real.exp_pos (-20)))
  have hlogW_inv_small : ∀ᶠ n : ℕ in atTop, 16 / (Real.log 100 * W n) ≤ min (1 - c / 2) 1 := by
    have hlim : Tendsto (fun n ↦ 16 / (Real.log 100 * W n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hW_top.const_mul_atTop (Real.log_pos (by norm_num)))
    exact hlim.eventually (Iic_mem_nhds (lt_min (by linarith) zero_lt_one))
  have hderiv_ev : ∀ᶠ n : ℕ in atTop,
      Real.log (C₁ * (n : ℝ) * (s₀ n : ℝ) ^ 2) ≤ δ_c n * Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 3, hp0, hpc, hs0_eq, hLα_ge2,
      hW_top.eventually_ge_atTop (Real.exp 1),
      hW_log_ratio.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6)),
      hlog_log_ratio.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      n hn3 hp0n hpcn heq hLα2 hWe hWL hloglog
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hα_pos : 0 < erAlpha (p n : ℝ) := erAlpha_pos hp0n (by linarith)
    have hlogW_pos : 0 < Real.log (W n) := by
      have h1 : 1 ≤ Real.log (W n) := Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) hWe
      linarith
    have hW_pos : 0 < W n := lt_of_lt_of_le (Real.exp_pos 1) hWe
    have h2δ_pos : 0 < 2 - δ := by linarith
    have hns0_le : C₁ * (n : ℝ) * (s₀ n : ℝ) ^ 2 ≤
        (C₁ / Real.exp 1) * (2 * Real.exp 1 / erAlpha (p n : ℝ)) * Real.log (n : ℝ) := by
      have hns0 : (n : ℝ) * (s₀ n : ℝ) ^ 2 = (2 - δ) * Real.log (n : ℝ) / erAlpha (p n : ℝ) := by
        rw [eq_div_iff hα_pos.ne']; linarith [heq]
      rw [mul_assoc, hns0]
      have h1 : 2 - δ ≤ 2 := by linarith
      calc C₁ * ((2 - δ) * Real.log (n : ℝ) / erAlpha (p n : ℝ))
          ≤ C₁ * (2 * Real.log (n : ℝ) / erAlpha (p n : ℝ)) := by gcongr
        _ = (C₁ / Real.exp 1) * (2 * Real.exp 1 / erAlpha (p n : ℝ)) * Real.log (n : ℝ) := by
          field_simp [(Real.exp_pos 1).ne']
    have hlog_ns0 : Real.log (C₁ * (n : ℝ) * (s₀ n : ℝ) ^ 2) ≤
        Real.log (C₁ / Real.exp 1) + L_α n + Real.log (Real.log (n : ℝ)) := by
      have hns0_pos : 0 < C₁ * (n : ℝ) * (s₀ n : ℝ) ^ 2 := by
        have hns0 : (n : ℝ) * (s₀ n : ℝ) ^ 2 = (2 - δ) * Real.log (n : ℝ) / erAlpha (p n : ℝ) := by
          rw [eq_div_iff hα_pos.ne']; linarith [heq]
        rw [mul_assoc, hns0]; positivity
      have h1 := Real.log_le_log hns0_pos hns0_le
      rw [Real.log_mul (by positivity) hlogn_pos.ne',
        Real.log_mul (by positivity) (div_pos (by positivity) hα_pos).ne'] at h1
      exact h1
    have hC1e_le : Real.log (C₁ / Real.exp 1) ≤ 4 := by
      have hdiv : C₁ / Real.exp 1 ≤ Real.exp 4 := by
        dsimp [C₁]; rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.exp_add]
        have : Real.exp 4 * Real.exp 1 / 4 / Real.exp 1 = Real.exp 4 / 4 := by
          field_simp [(Real.exp_pos 1).ne']
        rw [this]; linarith [Real.exp_pos 4]
      simpa [Real.log_exp] using Real.log_le_log (by positivity) hdiv
    have h3L_le : 3 * L_α n ≤ (1 / 2 : ℝ) * (δ_c n * Real.log (n : ℝ)) := by
      have hδ_eq : δ_c n * Real.log (n : ℝ) = L_α n * (W n / Real.log (W n)) := by
        dsimp [δ_c, W]; field_simp [(by linarith : L_α n ≠ 0), hlogW_pos.ne']
      rw [hδ_eq]
      have h6 : 6 ≤ W n / Real.log (W n) :=
        (le_div_iff₀ hlogW_pos).mpr (by linarith [(div_le_iff₀ hW_pos).mp hWL])
      nlinarith
    have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ (1 / 2 : ℝ) * (δ_c n * Real.log (n : ℝ)) := by
      have hδ_pos : 0 < δ_c n * Real.log (n : ℝ) := by dsimp [δ_c]; positivity
      exact (div_le_iff₀ hδ_pos).mp hloglog
    linarith
  have hphi0_ev : ∀ᶠ n : ℕ in atTop,
      Real.log (1600 * Real.exp 1 * W n) * (2 * L_α n) ≤
        Real.log 100 * (δ_c n * Real.log (n : ℝ)) := by
    have hlog100_pos : 0 < Real.log 100 := Real.log_pos (by norm_num)
    filter_upwards [eventually_ge_atTop 2, hLα_ge2, hW_top.eventually_ge_atTop (Real.exp 1),
      hW_log_ratio.eventually (Iic_mem_nhds (div_pos (div_pos hlog100_pos zero_lt_two)
        (mul_pos zero_lt_two (Real.log_pos (by linarith [Real.exp_one_gt_d9] :
          (1 : ℝ) < 1600 * Real.exp 1))))),
      hW_log_sq_ratio.eventually (Iic_mem_nhds (div_pos hlog100_pos (by norm_num : (0 : ℝ) < 4)))]
      with n hn2 hLα2 hWe hWL1 hWL2
    have hW_pos : 0 < W n := lt_of_lt_of_le (Real.exp_pos 1) hWe
    have hlogW_pos : 0 < Real.log (W n) := by
      have h1 : 1 ≤ Real.log (W n) := Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) hWe
      linarith
    have hδ_eq : δ_c n * Real.log (n : ℝ) = L_α n * (W n / Real.log (W n)) := by
      dsimp [δ_c, W]; field_simp [(by linarith : L_α n ≠ 0), hlogW_pos.ne']
    have hK_pos : 0 < Real.log (1600 * Real.exp 1) :=
      Real.log_pos (by linarith [Real.exp_one_gt_d9])
    have ht1 : 2 * Real.log (1600 * Real.exp 1) * Real.log (W n) ≤
        (Real.log 100 / 2) * W n := by
      have h1 : Real.log (W n) ≤
          (Real.log 100 / 2) / (2 * Real.log (1600 * Real.exp 1)) * W n :=
            (div_le_iff₀ hW_pos).mp hWL1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.log (1600 * Real.exp 1))
      have hne : 2 * Real.log (1600 * Real.exp 1) ≠ 0 := by positivity
      calc 2 * Real.log (1600 * Real.exp 1) * Real.log (W n)
          ≤ 2 * Real.log (1600 * Real.exp 1) *
              ((Real.log 100 / 2) / (2 * Real.log (1600 * Real.exp 1)) * W n) := h2
        _ = (Real.log 100 / 2) * W n := by field_simp [hne]
    have ht2 : 2 * Real.log (W n) ^ 2 ≤ (Real.log 100 / 2) * W n := by
      have h1 := (div_le_iff₀ hW_pos).mp hWL2
      linarith
    have hcomb : 2 * Real.log (1600 * Real.exp 1 * W n) ≤
        Real.log 100 * (W n / Real.log (W n)) := by
      rw [Real.log_mul (by positivity) hW_pos.ne', mul_div_assoc', le_div_iff₀ hlogW_pos]
      nlinarith
    rw [hδ_eq]
    calc Real.log (1600 * Real.exp 1 * W n) * (2 * L_α n)
        = (2 * Real.log (1600 * Real.exp 1 * W n)) * L_α n := by ring
      _ ≤ (Real.log 100 * (W n / Real.log (W n))) * L_α n :=
          mul_le_mul_of_nonneg_right hcomb (by linarith)
      _ = Real.log 100 * (L_α n * (W n / Real.log (W n))) := by ring
  filter_upwards [eventually_ge_atTop 3, hp0, hpc, hs0_bounds, hs0_eq, hs0_rpow,
    hM_top.eventually_ge_atTop (Real.exp 2), hβ_rel, hβ'n_top.eventually_ge_atTop 2,
    hαn_top.eventually_ge_atTop 21, hp_thr, hinv_p_ub,
    tendsto_rpow_neg_quarter_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 256)),
    hlogW_inv_small, hLα_ge2, hW_top.eventually_ge_atTop (Real.exp 1),
    hs0_lim.eventually (Iic_mem_nhds (Real.sqrt_pos.mpr (half_pos hc))),
    hs0_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)),
    hderiv_ev, hphi0_ev] with
    n hn3 hp0n hpcn ⟨hs0n, _, hpsn⟩ heq hs0_rp hMe2 ⟨_, hβ'le, hβ1⟩ hβ'n2
    hαn21 hp_th hn_invp hnrp_small hW_inv hLα2 hWe hs0_sq_c hs0_small hderiv hphi0
  rw [← integral_const_mul]
  refine integral_mono (Equiv.Perm.integrable_uniformMeasure _)
    (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦ ?_
  have hkn : nodeOrbitCount σ 1 ≤ n := by
    simpa [Fintype.card_fin] using nodeOrbitCount_one_le_card σ
  by_cases hcond : ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ + 1 ≤ nodeOrbitCount σ 1 ∧
      nodeOrbitCount σ 1 < ⌈erBetaPrime M n * (n : ℝ)⌉₊
  · have ha_le : a_c n ≤ nodeOrbitCount σ 1 := hcond.1
    have hk_le_b : nodeOrbitCount σ 1 ≤ b_c n := by
      dsimp [b_c]; exact le_min hkn (Nat.le_sub_one_of_lt hcond.2)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha_le, hk_le_b⟩ h)]
    have hlogW_pos : 0 < Real.log (W n) := by
      have : 1 ≤ Real.log (W n) := Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) hWe
      linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hδ_pos : 0 < δ_c n * Real.log (n : ℝ) := by dsimp [δ_c]; positivity
    have hlt_real : (nodeOrbitCount σ 1 : ℝ) < erBetaPrime M n * (n : ℝ) := Nat.lt_ceil.mp hcond.2
    have hres := erDenseCase2cIntegrand_le hc hδ0.le hδ1 hp0n hpcn hs0n hpsn heq hs0_rp hn3 hMe2
      (by simpa only [erBetaPrime_def, M] using hp_th) hn_invp hnrp_small hW_inv rfl hLα2 rfl hWe
      hδ_pos rfl hs0_sq_c hs0_small hderiv hphi0 hαn21 σ
      ⟨hcond.1, by simpa only [erBetaPrime_def, M] using hlt_real⟩
    simpa [ν_c] using hres
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]; split_ifs <;> positivity

private lemma er_dense_case2c_tendsto_zero {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {p : ℕ → unitInterval} (hp0 : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ))
    (hpc : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c)
    (hp_dense : Tendsto (fun n : ℕ ↦ Real.log (1 / (p n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0)) :
    let δ := min ε 1
    let s₀ := erDenseThresholdS δ p
    let M := fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2
    Tendsto (fun n : ℕ ↦ ∫ σ : Equiv.Perm (Fin n),
      (if ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ + 1 ≤ nodeOrbitCount σ 1 ∧
          nodeOrbitCount σ 1 < ⌈erBetaPrime M n * (n : ℝ)⌉₊ then
        erDenseCase2Integrand (p n) (s₀ n) n σ else 0)
      ∂Equiv.Perm.uniformMeasure (Fin n)) atTop (𝓝 0) := by
  obtain ⟨hs0_b, hs0_e, hs0_rp, hs0_l, hns4, hn2s6, hαn_t, hlog_αn, hM_t, hM_u, _, _⟩ :=
    erDenseThresholdS_asymptotics hε hc hp0 hpc hp_dense
  exact er_dense_case2c_aux (lt_min hε zero_lt_one) (min_le_right _ _) hc hp0 hpc hp_dense
    hs0_b hs0_e hs0_rp hs0_l hns4 hn2s6 hαn_t hlog_αn hM_t hM_u

end Case2c

/-! ### 3. Conditioned Second-Moment Synthesis and Main Dense ER Converse Theorems -/

section MainConverse

private lemma er_dense_s0_probTvDist_tendsto_zero {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {p : ℕ → unitInterval} (hp0 : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ))
    (hpc : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c)
    (hp_dense : Tendsto (fun n : ℕ ↦ Real.log (1 / (p n : ℝ)) / Real.log (n : ℝ))
      atTop (𝓝 0)) :
    let s₀ := erDenseThresholdS (min ε 1) p
    Tendsto (fun n ↦ probTvDist (erPlantedMeasure (Fin n) (p n) (s₀ n))
      (erNullMeasure (Fin n) (p n) (s₀ n))) atTop (𝓝 0) := by
  intro s₀
  obtain ⟨hs0_b, _, _, _, _, _, hαn_top, _, _, _, _, _⟩ :=
    erDenseThresholdS_asymptotics hε hc hp0 hpc hp_dense
  let M : ℕ → ℝ := fun n ↦ (n : ℝ) * (p n : ℝ) * (s₀ n : ℝ) ^ 2
  let P_joint : ∀ n, Measure (((OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool)) ×
      Equiv.Perm (Fin n)) := fun n ↦ erPlantedJointMeasure (Fin n) (p n) (s₀ n)
  let Q : ∀ n, Measure ((OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool)) :=
    fun n ↦ erNullMeasure (Fin n) (p n) (s₀ n)
  let E : ∀ n, Set (((OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool)) ×
      Equiv.Perm (Fin n)) := fun n ↦ erDenseGoodEvent (Fin n) (p n) (s₀ n)
  have hE_meas : ∀ n, MeasurableSet (E n) :=
    fun n ↦ measurableSet_erDenseGoodEvent (Fin n) (p n) (s₀ n)
  have hE_lim : Tendsto (fun n ↦ (P_joint n).real (E n)) atTop (𝓝 1) :=
    tendsto_erPlantedJointMeasure_real_erDenseGoodEvent_one hαn_top
  let a_a := fun n : ℕ ↦ max (⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ + 1) ⌈erBeta M n * (n : ℝ)⌉₊
  let a_b := fun n : ℕ ↦ max (⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ + 1) ⌈erBetaPrime M n * (n : ℝ)⌉₊
  let I_a : ℕ → ℝ := fun n ↦ ∫ σ : Equiv.Perm (Fin n),
    (if a_a n ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 ≤ n then
      erDenseCase2Integrand (p n) (s₀ n) n σ else 0) ∂Equiv.Perm.uniformMeasure (Fin n)
  let I_b : ℕ → ℝ := fun n ↦ ∫ σ : Equiv.Perm (Fin n),
    (if a_b n ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 < ⌈erBeta M n * (n : ℝ)⌉₊ then
      erDenseCase2Integrand (p n) (s₀ n) n σ else 0) ∂Equiv.Perm.uniformMeasure (Fin n)
  let I_c : ℕ → ℝ := fun n ↦ ∫ σ : Equiv.Perm (Fin n),
    (if ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ + 1 ≤ nodeOrbitCount σ 1 ∧
        nodeOrbitCount σ 1 < ⌈erBetaPrime M n * (n : ℝ)⌉₊ then
      erDenseCase2Integrand (p n) (s₀ n) n σ else 0) ∂Equiv.Perm.uniformMeasure (Fin n)
  have hIa_lim := er_dense_case2a_tendsto_zero hε hc hp0 hpc hp_dense
  have hIb_lim := er_dense_case2b_tendsto_zero hε hc hp0 hpc hp_dense
  have hIc_lim := er_dense_case2c_tendsto_zero hε hc hp0 hpc hp_dense
  have hI2_lim : Tendsto (fun n ↦ I_a n + I_b n + I_c n) atTop (𝓝 0) := by
    simpa only [add_zero] using (hIa_lim.add hIb_lim).add hIc_lim
  obtain ⟨o₁, ho₁, hbd₁⟩ := er_dense_case1_bound hε hc hp0 hpc hp_dense
  have hcond_data : ∀ᶠ n in atTop,
      ((P_joint n)[|E n]).map Prod.fst ≪ Q n ∧
      Integrable (fun q ↦ ((((P_joint n)[|E n]).map Prod.fst).rnDeriv (Q n) q).toReal ^ 2)
        (Q n) ∧
      ∫ q, ((((P_joint n)[|E n]).map Prod.fst).rnDeriv (Q n) q).toReal ^ 2 ∂(Q n) ≤
        ((P_joint n).real (E n))⁻¹ ^ 2 * ((1 + o₁ n) + (I_a n + I_b n + I_c n)) := by
    filter_upwards [hp0, hs0_b, hE_lim.eventually (Ioi_mem_nhds zero_lt_one), hbd₁] with
      n hp0n ⟨_, _, hpsn⟩ hpos h1
    have hE0 : P_joint n (E n) ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hpos
    obtain ⟨hac, hint, hsm⟩ := erDenseCondSecondMoment_le (Fin n) hp0n hpsn hE0
    refine ⟨hac, hint, hsm.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))⟩
    have hsplit_le :
        (∫ σ : Equiv.Perm (Fin n),
          (if nodeOrbitCount σ 1 ≤ ⌊erAlpha (p n : ℝ) * (Fintype.card (Fin n) : ℝ)⌋₊ then
            ∏ O ∈ allEdgeOrbits σ, (1 + erCorr (p n) (s₀ n) ^ (2 * #O))
           else erDenseCase2Integrand (p n) (s₀ n) n σ) ∂Equiv.Perm.uniformMeasure (Fin n)) ≤
        (∫ σ : Equiv.Perm (Fin n),
          (if nodeOrbitCount σ 1 ≤ ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ then
            ∏ O ∈ allEdgeOrbits σ, (1 + erCorr (p n) (s₀ n) ^ (2 * #O))
           else 0) ∂Equiv.Perm.uniformMeasure (Fin n)) +
          (I_a n + I_b n + I_c n) := by
      dsimp only [I_a, I_b, I_c]
      rw [← integral_add (Equiv.Perm.integrable_uniformMeasure _)
        (Equiv.Perm.integrable_uniformMeasure _),
        ← integral_add (Equiv.Perm.integrable_uniformMeasure _)
          (Equiv.Perm.integrable_uniformMeasure _),
        ← integral_add (Equiv.Perm.integrable_uniformMeasure _)
          (Equiv.Perm.integrable_uniformMeasure _)]
      refine integral_mono (Equiv.Perm.integrable_uniformMeasure _)
        (Equiv.Perm.integrable_uniformMeasure _) fun σ ↦ ?_
      rw [Fintype.card_fin]
      have hkn : nodeOrbitCount σ 1 ≤ n := by
        simpa [Fintype.card_fin] using nodeOrbitCount_one_le_card σ
      have hnn := erDenseCase2Integrand_nonneg (p n) (s₀ n) n σ
      by_cases hcase : nodeOrbitCount σ 1 ≤ ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊
      · have h1 : (if nodeOrbitCount σ 1 ≤ ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ then
            ∏ O ∈ allEdgeOrbits σ, (1 + erCorr (p n) (s₀ n) ^ (2 * #O))
          else erDenseCase2Integrand (p n) (s₀ n) n σ) =
            ∏ O ∈ allEdgeOrbits σ, (1 + erCorr (p n) (s₀ n) ^ (2 * #O)) := by
          split_ifs; rfl
        have h2 : (if nodeOrbitCount σ 1 ≤ ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ then
            ∏ O ∈ allEdgeOrbits σ, (1 + erCorr (p n) (s₀ n) ^ (2 * #O)) else 0) =
            ∏ O ∈ allEdgeOrbits σ, (1 + erCorr (p n) (s₀ n) ^ (2 * #O)) := by
          split_ifs; rfl
        have hnot1 : ¬ (a_a n ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 ≤ n) := by
          intro h; have := le_trans (le_max_left _ _) h.1; omega
        have hnot2 : ¬ (a_b n ≤ nodeOrbitCount σ 1 ∧
          nodeOrbitCount σ 1 < ⌈erBeta M n * (n : ℝ)⌉₊) := by
          intro h; have := le_trans (le_max_left _ _) h.1; omega
        have hnot3 : ¬ (⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ + 1 ≤ nodeOrbitCount σ 1 ∧
            nodeOrbitCount σ 1 < ⌈erBetaPrime M n * (n : ℝ)⌉₊) := by omega
        have ha0 : (if a_a n ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 ≤ n then
            erDenseCase2Integrand (p n) (s₀ n) n σ else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot1
        have hb0 : (if a_b n ≤ nodeOrbitCount σ 1 ∧
          nodeOrbitCount σ 1 < ⌈erBeta M n * (n : ℝ)⌉₊ then
            erDenseCase2Integrand (p n) (s₀ n) n σ else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot2
        have hc0 : (if ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ + 1 ≤ nodeOrbitCount σ 1 ∧
            nodeOrbitCount σ 1 < ⌈erBetaPrime M n * (n : ℝ)⌉₊ then
            erDenseCase2Integrand (p n) (s₀ n) n σ else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot3
        rw [h1, h2, ha0, hb0, hc0, add_zero, add_zero, add_zero]
      · have hgt : ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ + 1 ≤ nodeOrbitCount σ 1 := by omega
        have h1 : (if nodeOrbitCount σ 1 ≤ ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ then
            ∏ O ∈ allEdgeOrbits σ, (1 + erCorr (p n) (s₀ n) ^ (2 * #O))
          else erDenseCase2Integrand (p n) (s₀ n) n σ) =
            erDenseCase2Integrand (p n) (s₀ n) n σ :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hcase
        have h2 : (if nodeOrbitCount σ 1 ≤ ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ then
            ∏ O ∈ allEdgeOrbits σ, (1 + erCorr (p n) (s₀ n) ^ (2 * #O)) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hcase
        rw [h1, h2, zero_add]
        have h3nn : 0 ≤ if ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ + 1 ≤ nodeOrbitCount σ 1 ∧
            nodeOrbitCount σ 1 < ⌈erBetaPrime M n * (n : ℝ)⌉₊ then
              erDenseCase2Integrand (p n) (s₀ n) n σ else 0 := by
                split_ifs <;> [exact hnn; exact le_rfl]
        have h2nn : 0 ≤ if a_b n ≤ nodeOrbitCount σ 1 ∧
            nodeOrbitCount σ 1 < ⌈erBeta M n * (n : ℝ)⌉₊ then
              erDenseCase2Integrand (p n) (s₀ n) n σ else 0 := by
                split_ifs <;> [exact hnn; exact le_rfl]
        have h1nn : 0 ≤ if a_a n ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 ≤ n then
              erDenseCase2Integrand (p n) (s₀ n) n σ else 0 := by
                split_ifs <;> [exact hnn; exact le_rfl]
        by_cases hc1 : nodeOrbitCount σ 1 < ⌈erBetaPrime M n * (n : ℝ)⌉₊
        · have h1c : ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ + 1 ≤ nodeOrbitCount σ 1 ∧
              nodeOrbitCount σ 1 < ⌈erBetaPrime M n * (n : ℝ)⌉₊ := ⟨hgt, hc1⟩
          have hc_eq : (if ⌊erAlpha (p n : ℝ) * (n : ℝ)⌋₊ + 1 ≤ nodeOrbitCount σ 1 ∧
              nodeOrbitCount σ 1 < ⌈erBetaPrime M n * (n : ℝ)⌉₊ then
              erDenseCase2Integrand (p n) (s₀ n) n σ else 0) =
              erDenseCase2Integrand (p n) (s₀ n) n σ := by split_ifs; rfl
          rw [hc_eq]; linarith
        · have hge_b : a_b n ≤ nodeOrbitCount σ 1 := max_le hgt (not_lt.mp hc1)
          by_cases hc2 : nodeOrbitCount σ 1 < ⌈erBeta M n * (n : ℝ)⌉₊
          · have h1b : a_b n ≤ nodeOrbitCount σ 1 ∧
                nodeOrbitCount σ 1 < ⌈erBeta M n * (n : ℝ)⌉₊ := ⟨hge_b, hc2⟩
            have hb_eq : (if a_b n ≤ nodeOrbitCount σ 1 ∧
                nodeOrbitCount σ 1 < ⌈erBeta M n * (n : ℝ)⌉₊ then
                erDenseCase2Integrand (p n) (s₀ n) n σ else 0) =
                erDenseCase2Integrand (p n) (s₀ n) n σ := by split_ifs; rfl
            rw [hb_eq]; linarith
          · have h1a : a_a n ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 ≤ n :=
              ⟨max_le hgt (not_lt.mp hc2), hkn⟩
            have ha_eq : (if a_a n ≤ nodeOrbitCount σ 1 ∧ nodeOrbitCount σ 1 ≤ n then
                erDenseCase2Integrand (p n) (s₀ n) n σ else 0) =
                erDenseCase2Integrand (p n) (s₀ n) n σ := by split_ifs; rfl
            rw [ha_eq]; linarith
    have heq_int : (fun σ : Equiv.Perm (Fin n) ↦
        if nodeOrbitCount σ 1 ≤ ⌊erAlpha (p n : ℝ) * (Fintype.card (Fin n) : ℝ)⌋₊ then
          ∏ O ∈ allEdgeOrbits σ, (1 + erCorr (p n) (s₀ n) ^ (2 * #O))
        else
          (∏ O ∈ allEdgeOrbits σ \ erFixedEdgeOrbits σ, (1 + erCorr (p n) (s₀ n) ^ (2 * #O))) *
            ∫ q, (∏ e ∈ erSubEdges (erFixedPoints σ),
                erEdgeLR (p n) (s₀ n) (q.1 e) (q.2 e) ^ 2) *
              ({q | (q, (1 : Equiv.Perm (Fin n))) ∈
                erDenseGoodSubsetEvent (Fin n) (p n) (s₀ n) (erFixedPoints σ)}.indicator
                (fun _ ↦ (1 : ℝ)) q) ∂Q n) =
        (fun σ : Equiv.Perm (Fin n) ↦
          if nodeOrbitCount σ 1 ≤ ⌊erAlpha (p n : ℝ) * (Fintype.card (Fin n) : ℝ)⌋₊ then
            ∏ O ∈ allEdgeOrbits σ, (1 + erCorr (p n) (s₀ n) ^ (2 * #O))
          else erDenseCase2Integrand (p n) (s₀ n) n σ) := by
      ext σ; split_ifs with h
      · rfl
      · exact (erDenseCase2Integrand_def (p n) (s₀ n) n σ).symm
    rw [heq_int]
    exact hsplit_le.trans (add_le_add h1 le_rfl)
  have hP'_ac : ∀ᶠ n in atTop, ((P_joint n)[|E n]).map Prod.fst ≪ Q n :=
    hcond_data.mono fun _ h ↦ h.1
  have hP'_L2 : ∀ᶠ n in atTop,
      Integrable (fun q ↦ ((((P_joint n)[|E n]).map Prod.fst).rnDeriv (Q n) q).toReal ^ 2)
        (Q n) :=
    hcond_data.mono fun _ h ↦ h.2.1
  have hP'_lb : ∀ᶠ n in atTop, 1 ≤
      ∫ q, ((((P_joint n)[|E n]).map Prod.fst).rnDeriv (Q n) q).toReal ^ 2 ∂(Q n) := by
    filter_upwards [hE_lim.eventually (Ioi_mem_nhds zero_lt_one), hP'_ac, hP'_L2] with
      n hpos hac hL2
    have hE0 : P_joint n (E n) ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hpos
    have _ : IsProbabilityMeasure ((P_joint n)[|E n]) := cond_isProbabilityMeasure hE0
    have _ : IsProbabilityMeasure (((P_joint n)[|E n]).map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
    exact one_le_integral_rnDeriv_sq _ _ hac hL2
  have hinv_lim : Tendsto (fun n ↦ ((P_joint n).real (E n))⁻¹ ^ 2) atTop (𝓝 1) := by
    simpa using (hE_lim.inv₀ one_ne_zero).pow 2
  have hrhs_lim : Tendsto
      (fun n ↦ ((P_joint n).real (E n))⁻¹ ^ 2 * ((1 + o₁ n) + (I_a n + I_b n + I_c n)))
      atTop (𝓝 1) := by
    simpa only [add_zero, mul_one] using
      hinv_lim.mul (((tendsto_const_nhds (x := (1 : ℝ))).add ho₁).add hI2_lim)
  have hP'_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
    hP'_lb (hcond_data.mono fun _ h ↦ h.2.2)
  have htv := conditional_secondMoment_weak_impossibility P_joint Q E hE_meas hE_lim
    hP'_ac hP'_L2 hP'_lim
  simpa only [P_joint, Q, ← erPlantedMeasure_eq_map_fst] using htv

/-- **Theorem 2 dense converse (, , labeled)**:
for any constants `ε, c > 0`, if `0 < p n ≤ 1 - c`, `log (1 / p n) / log n → 0`, and
`(s n) ^ 2 ≤ (2 - ε) * log n / (n * p n * (log (1 / p n) - 1 + p n))` eventually, then
`probTvDist (erPlantedMeasure (Fin n) (p n) (s n)) (erNullMeasure (Fin n) (p n) (s n)) → 0`. -/
theorem er_dense_probTvDist_tendsto_zero {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {p s : ℕ → unitInterval} (hp0 : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ))
    (hpc : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c)
    (hp_dense : Tendsto (fun n : ℕ ↦ Real.log (1 / (p n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0))
    (hs : ∀ᶠ n : ℕ in atTop, (s n : ℝ) ^ 2 ≤ (2 - ε) * Real.log (n : ℝ) /
      ((n : ℝ) * (p n : ℝ) * (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ)))) :
    Tendsto (fun n ↦ probTvDist (erPlantedMeasure (Fin n) (p n) (s n))
      (erNullMeasure (Fin n) (p n) (s n))) atTop (𝓝 0) := by
  let δ : ℝ := min ε 1
  let s₀ := erDenseThresholdS δ p
  obtain ⟨hs0_b, hs0_e, _, _, _, _, _, _, _, _, _, _⟩ :=
    erDenseThresholdS_asymptotics hε hc hp0 hpc hp_dense
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ probTvDist_nonneg _ _) ?_
    (er_dense_s0_probTvDist_tendsto_zero hε hc hp0 hpc hp_dense)
  filter_upwards [eventually_ge_atTop 2, hp0, hpc, hs, hs0_b, hs0_e] with
    n hn2 hp0n hpcn hsn ⟨hs0n, _, _⟩ heq
  have hα_pos : 0 < erAlpha (p n : ℝ) := erAlpha_pos hp0n (by linarith)
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hden_pos : 0 < (n : ℝ) * erAlpha (p n : ℝ) := by positivity
  have hsq_le : (s n : ℝ) ^ 2 ≤ (s₀ n : ℝ) ^ 2 := by
    have hδ_le : δ ≤ ε := min_le_left _ _
    have h1 : (s n : ℝ) ^ 2 ≤ (2 - δ) * Real.log (n : ℝ) / ((n : ℝ) * erAlpha (p n : ℝ)) := by
      have hden_eq : (n : ℝ) * (p n : ℝ) * (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ)) =
          (n : ℝ) * erAlpha (p n : ℝ) := by rw [erAlpha_def]; ring
      rw [hden_eq] at hsn
      exact hsn.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hlog0) hden_pos.le)
    have h2 : (2 - δ) * Real.log (n : ℝ) / ((n : ℝ) * erAlpha (p n : ℝ)) = (s₀ n : ℝ) ^ 2 := by
      rw [div_eq_iff hden_pos.ne']; linarith [heq]
    linarith
  have hs_le : (s n : ℝ) ≤ (s₀ n : ℝ) := by
    have := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (s n).2.1, Real.sqrt_sq hs0n.le] at this
  exact probTvDist_erPlanted_mono (Fin n) (p n) hs_le

/-- **Unlabeled Theorem 2 dense converse**:
`probTvDist (erUnlabeledPlantedMeasure (Fin n) (p n) (s n))`
`(erUnlabeledNullMeasure (Fin n) (p n) (s n)) → 0`. -/
theorem er_dense_unlabeled_probTvDist_tendsto_zero {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {p s : ℕ → unitInterval} (hp0 : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ))
    (hpc : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c)
    (hp_dense : Tendsto (fun n : ℕ ↦ Real.log (1 / (p n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0))
    (hs : ∀ᶠ n : ℕ in atTop, (s n : ℝ) ^ 2 ≤ (2 - ε) * Real.log (n : ℝ) /
      ((n : ℝ) * (p n : ℝ) * (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ)))) :
    Tendsto (fun n ↦ probTvDist (erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
      (erUnlabeledNullMeasure (Fin n) (p n) (s n))) atTop (𝓝 0) := by
  simpa only [probTvDist_erUnlabeled_eq] using
    er_dense_probTvDist_tendsto_zero hε hc hp0 hpc hp_dense hs

/-- **Impossibility of weak detection for dense Erdős–Rényi graphs (,
, labeled)**. -/
theorem er_dense_weak_impossibility {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {p s : ℕ → unitInterval} (hp0 : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ))
    (hpc : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c)
    (hp_dense : Tendsto (fun n : ℕ ↦ Real.log (1 / (p n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0))
    (hs : ∀ᶠ n : ℕ in atTop, (s n : ℝ) ^ 2 ≤ (2 - ε) * Real.log (n : ℝ) /
      ((n : ℝ) * (p n : ℝ) * (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ)))) :
    ¬ ∃ (T : ∀ n, (OffDiagSym2 (Fin n) → Bool) × (OffDiagSym2 (Fin n) → Bool) → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesWeakDetection (fun n ↦ erPlantedMeasure (Fin n) (p n) (s n))
        (fun n ↦ erNullMeasure (Fin n) (p n) (s n)) T τ :=
  not_achievesWeakDetection_of_probTvDist_tendsto_zero _ _
    (er_dense_probTvDist_tendsto_zero hε hc hp0 hpc hp_dense hs)

/-- **Unlabeled weak-detection impossibility for dense Erdős–Rényi graphs**. -/
theorem er_dense_unlabeled_weak_impossibility {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {p s : ℕ → unitInterval} (hp0 : ∀ᶠ n : ℕ in atTop, 0 < (p n : ℝ))
    (hpc : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 - c)
    (hp_dense : Tendsto (fun n : ℕ ↦ Real.log (1 / (p n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0))
    (hs : ∀ᶠ n : ℕ in atTop, (s n : ℝ) ^ 2 ≤ (2 - ε) * Real.log (n : ℝ) /
      ((n : ℝ) * (p n : ℝ) * (Real.log (1 / (p n : ℝ)) - 1 + (p n : ℝ)))) :
    ¬ ∃ (T : ∀ n, UnlabeledGraph (Fin n) Bool × UnlabeledGraph (Fin n) Bool → ℝ) (τ : ℕ → ℝ),
      (∀ n, Measurable (T n)) ∧
      AchievesWeakDetection (fun n ↦ erUnlabeledPlantedMeasure (Fin n) (p n) (s n))
        (fun n ↦ erUnlabeledNullMeasure (Fin n) (p n) (s n)) T τ :=
  not_achievesWeakDetection_of_probTvDist_tendsto_zero _ _
    (er_dense_unlabeled_probTvDist_tendsto_zero hε hc hp0 hpc hp_dense hs)

end MainConverse

end Papers.arxiv_2008_10097
