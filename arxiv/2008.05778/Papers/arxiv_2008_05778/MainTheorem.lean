module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Elboim, Ofir Gorodetsky, "Uniform
   estimates for almost primes over finite fields", arXiv:2008.05778,
   https://arxiv.org/abs/2008.05778, DOI: https://doi.org/10.1090/proc/15870. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_05778.Defs

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2008_05778.Combinatorics
import Papers.arxiv_2008_05778.GammaAndIntegrals
import Papers.arxiv_2008_05778.GeneratingFunctions
import Papers.arxiv_2008_05778.KeyholeContour

/-!
# Main Pointwise Asymptotic Theorem and Corollary 1.1

This module formalizes Section 3 (`thm:pointwise`), Section 4 (`cor:pointwise`), and the
asymptotic bridge for cycle counts of random permutations (equation (1.5)) from Elboim and
Gorodetsky (`arXiv:2008.05778`):

* `probPermCycleCount_eq_circleIntegral_genBinom`: Cauchy integral representation of
  $\mathbb{P}(K(\pi_n) = k)$ via $\binom{n + z - 1}{n}$.
* `hwang_probPermCycleCount`: Hwang's uniform asymptotic formula (eq. (1.5)) for
  $\mathbb{P}(K(\pi_n) = k)$.
* `probPermCycleCount_equiv_poissonProb`: two-sided comparability
  $\mathbb{P}(K(\pi_n) = k) \asymp \mathbb{P}(X = k - 1)$ for $r = (k - 1)/\log n \le 3/2$.
* `theorem_pointwise`: **Theorem 1.3** (`thm:pointwise`), uniform pointwise comparison between
  $\mathbb{P}(\Omega(f_n) = k)$ and $\mathbb{P}(K(\pi_n) = k)\, h_q(r)$.
* `corollary_pointwise`: **Corollary 1.1** (`cor:pointwise`), ratio estimate
  $\left|\frac{\mathbb{P}(\Omega(f_n) = k)}{\mathbb{P}(K(\pi_n) = k)} - h_q(r)\right| \le
  \frac{C k}{q (\log n)^2}$ for $r \le 3/2$.
-/

public section

namespace Papers.arxiv_2008_05778

open scoped BigOperators Topology
open Complex MeasureTheory Metric Set

/-! ### Elementary helper lemmas -/

private lemma two_pi_I_ne_zero : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

private lemma norm_inv_two_pi_I : ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)‖ =
    1 / (2 * Real.pi) := by
  rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]

private lemma inv_Gamma_eq_mul_invZGamma (z : ℂ) : (Complex.Gamma z)⁻¹ = z * invZGamma z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [invZGamma_eq_of_ne_zero hz, mul_inv, mul_inv_cancel_left₀ hz]

private lemma norm_r_exp_I {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma continuous_comp_circle {α : Type*} [TopologicalSpace α] {r : ℝ} (hr : 0 ≤ r)
    {f : ℂ → α} (hf : ContinuousOn f (sphere (0 : ℂ) r)) :
    Continuous (fun θ : ℝ ↦ f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
  hf.comp_continuous (by fun_prop) fun θ ↦ by
    rw [mem_sphere_zero_iff_norm, norm_r_exp_I hr]

private lemma norm_circleIntegral_le_circleArcIntegral {r : ℝ} (hr : 0 < r) (f : ℂ → ℂ) :
    ‖∮ z in C((0 : ℂ), r), f z‖ ≤ circleArcIntegral r (fun z ↦ ‖f z‖) := by
  rw [circleIntegral, circleArcIntegral_def]
  have hderiv : ∀ θ : ℝ, ‖deriv (circleMap (0 : ℂ) r) θ • f (circleMap (0 : ℂ) r θ)‖ =
      r * ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := fun θ ↦ by
    rw [deriv_circleMap, smul_eq_mul, norm_mul, norm_mul, circleMap, zero_add,
      mul_comm (θ : ℂ) Complex.I, norm_r_exp_I hr.le, Complex.norm_I, mul_one]
  have hnorm_le : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap (0 : ℂ) r) θ • f (circleMap (0 : ℂ) r θ)‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        r * ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by
    simpa only [hderiv] using intervalIntegral.norm_integral_le_integral_norm
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun θ ↦ deriv (circleMap (0 : ℂ) r) θ • f (circleMap (0 : ℂ) r θ))
      (by linarith [Real.pi_pos])
  have hper : Function.Periodic
      (fun θ : ℝ ↦ r * ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) (2 * Real.pi) := by
    intro θ
    have hadd : Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I := by push_cast; ring
    simp only [hadd, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hshift := hper.intervalIntegral_add_eq (t := 0) (s := -Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hshift
  linarith

private lemma circleArcIntegral_const_mul (r c : ℝ) (g : ℂ → ℝ) :
    circleArcIntegral r (fun z ↦ c * g z) = c * circleArcIntegral r g := by
  simp only [circleArcIntegral_def]
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma circleArcIntegral_mono {r : ℝ} (hr : 0 < r) {g₁ g₂ : ℂ → ℝ}
    (hg₁ : Continuous (fun θ : ℝ ↦ g₁ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
    (hg₂ : Continuous (fun θ : ℝ ↦ g₂ ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))
    (hle : ∀ z ∈ sphere (0 : ℂ) r, g₁ z ≤ g₂ z) :
    circleArcIntegral r g₁ ≤ circleArcIntegral r g₂ := by
  simp only [circleArcIntegral_def]
  refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    (Continuous.intervalIntegrable (continuous_const.mul hg₁) _ _)
    (Continuous.intervalIntegrable (continuous_const.mul hg₂) _ _) fun θ _ ↦
      mul_le_mul_of_nonneg_left (hle _ ?_) hr.le
  rw [mem_sphere_zero_iff_norm, norm_r_exp_I hr.le]

private lemma keyholeArcIntegral_const_mul (n : ℕ) (c : ℝ) (g : ℂ → ℝ) :
    keyholeArcIntegral n (fun u ↦ c * g u) = c * keyholeArcIntegral n g := by
  simp only [keyholeArcIntegral_def, gamma1ArcIntegral_def, gamma2ArcIntegral_def]
  simp_rw [mul_left_comm _ c, intervalIntegral.integral_const_mul]; ring

private lemma circleIntegral_sum_mul_pow_div_pow {n k : ℕ} {r : ℝ} (hr : 0 < r) (c : ℕ → ℂ) :
    (1 / (2 * Real.pi * Complex.I)) *
      (∮ z in C((0 : ℂ), r), (∑ m ∈ Finset.range (n + 1), c m * z ^ m) / z ^ (k + 1)) =
      if k ≤ n then c k else 0 := by
  have hsphere_ne : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 := fun z hz h0 ↦ by
    simp only [mem_sphere, dist_zero_right, h0, norm_zero] at hz; linarith
  have hterm_int : ∀ m : ℕ, CircleIntegrable (fun z : ℂ ↦ c m * z ^ m / z ^ (k + 1)) 0 r :=
    fun m ↦ ContinuousOn.circleIntegrable hr.le <|
      (continuousOn_const.mul (continuous_id.pow m).continuousOn).div
        (continuous_id.pow (k + 1)).continuousOn fun z hz ↦ pow_ne_zero _ (hsphere_ne z hz)
  have hsum : (∮ z in C((0 : ℂ), r),
      (∑ m ∈ Finset.range (n + 1), c m * z ^ m) / z ^ (k + 1)) =
      ∑ m ∈ Finset.range (n + 1), (∮ z in C((0 : ℂ), r), c m * z ^ m / z ^ (k + 1)) := by
    have hcongr : (∮ z in C((0 : ℂ), r),
        (∑ m ∈ Finset.range (n + 1), c m * z ^ m) / z ^ (k + 1)) =
        ∮ z in C((0 : ℂ), r), ∑ m ∈ Finset.range (n + 1), c m * z ^ m / z ^ (k + 1) :=
      circleIntegral.integral_congr hr.le fun z _ ↦ Finset.sum_div _ _ _
    rw [hcongr]
    have hfin : ∀ s : Finset ℕ,
        CircleIntegrable (fun z ↦ ∑ m ∈ s, c m * z ^ m / z ^ (k + 1)) 0 r ∧
        (∮ z in C((0 : ℂ), r), ∑ m ∈ s, c m * z ^ m / z ^ (k + 1)) =
          ∑ m ∈ s, ∮ z in C((0 : ℂ), r), c m * z ^ m / z ^ (k + 1) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => exact ⟨by simp [circleIntegrable_const], by simp [circleIntegral]⟩
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ⟨(hterm_int a).add ih.1,
          by rw [circleIntegral.integral_add (hterm_int a) ih.1, ih.2]⟩
    exact (hfin (Finset.range (n + 1))).2
  have heval : ∀ m : ℕ, (∮ z in C((0 : ℂ), r), c m * z ^ m / z ^ (k + 1)) =
      if m = k then c m * (2 * Real.pi * Complex.I) else 0 := fun m ↦ by
    have hpull : (∮ z in C((0 : ℂ), r), c m * z ^ m / z ^ (k + 1)) =
        c m * (∮ z in C((0 : ℂ), r), z ^ m / z ^ (k + 1)) := by
      rw [circleIntegral.integral_congr hr.le (fun _ _ ↦ mul_div_assoc _ _ _),
        circleIntegral.integral_const_mul]
    rw [hpull]
    split_ifs with hmk
    · subst hmk
      have hinv : (∮ z in C((0 : ℂ), r), z ^ m / z ^ (m + 1)) =
          ∮ z in C((0 : ℂ), r), (z - 0)⁻¹ :=
        circleIntegral.integral_congr hr.le fun z hz ↦ by
          rw [sub_zero, pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero m (hsphere_ne z hz)),
            one_div]
      rw [hinv, circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hr)]
    · have hzpow : (∮ z in C((0 : ℂ), r), z ^ m / z ^ (k + 1)) =
          ∮ z in C((0 : ℂ), r), (z - 0) ^ ((m : ℤ) - ((k + 1 : ℕ) : ℤ)) :=
        circleIntegral.integral_congr hr.le fun z hz ↦ by
          rw [sub_zero, zpow_sub₀ (hsphere_ne z hz), zpow_natCast, zpow_natCast]
      have hne : (m : ℤ) - ((k + 1 : ℕ) : ℤ) ≠ -1 := by omega
      rw [hzpow, circleIntegral.integral_sub_zpow_of_ne hne 0 0 r, mul_zero]
  rw [hsum]
  simp_rw [heval]
  rw [Finset.sum_ite_eq']
  by_cases hkn : k ≤ n
  · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)
    simp only [hmem, hkn, ↓reduceIte]
    have h2pi := two_pi_I_ne_zero; field_simp
  · have hmem : k ∉ Finset.range (n + 1) := by simp [Finset.mem_range]; omega
    simp [hmem, hkn]

private lemma exp_mul_le_rpow {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) :
    Real.exp (B * r) ≤ Real.exp B * (r + 1) ^ ((B / Real.log 2) * r) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hr1 : r ≤ 1
  · have hexp_le : Real.exp (B * r) ≤ Real.exp B := Real.exp_le_exp.mpr (by nlinarith)
    have hrpow_ge : 1 ≤ (r + 1) ^ ((B / Real.log 2) * r) :=
      Real.one_le_rpow (by linarith) (by positivity)
    nlinarith [Real.exp_pos B]
  · have h2_le : (2 : ℝ) ≤ r + 1 := by linarith [not_le.mp hr1]
    have hpow_ge : Real.exp (B * r) ≤ (r + 1) ^ ((B / Real.log 2) * r) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < r + 1)]
      refine Real.exp_le_exp.mpr ?_
      have hlog_ge : Real.log 2 ≤ Real.log (r + 1) := Real.log_le_log (by norm_num) h2_le
      calc
        B * r = Real.log 2 * ((B / Real.log 2) * r) := by field_simp
        _ ≤ Real.log (r + 1) * ((B / Real.log 2) * r) :=
          mul_le_mul_of_nonneg_right hlog_ge (by positivity)
    have hexpB_ge : 1 ≤ Real.exp B := Real.one_le_exp hB
    nlinarith [Real.exp_pos (B * r)]

private lemma log_sq_le_two_mul {n : ℕ} (hn : 1 ≤ n) : (Real.log n) ^ 2 ≤ 2 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
  have hsum := Real.sum_le_exp_of_nonneg hlog_nn 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, Real.exp_log hn_pos] at hsum
  norm_num at hsum; nlinarith

private lemma log_cube_le_six_mul {n : ℕ} (hn : 1 ≤ n) : (Real.log n) ^ 3 ≤ 6 * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
  have hsum := Real.sum_le_exp_of_nonneg hlog_nn 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, Real.exp_log hn_pos] at hsum
  norm_num at hsum; nlinarith [sq_nonneg (Real.log n)]

private lemma quad_le_twentyfive_mul_two_pow (m : ℕ) :
    (2 * (m : ℝ) + 3) ^ 2 ≤ 25 * (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have hstep : (2 * ((k : ℝ) + 1) + 3) ^ 2 ≤ 2 * (2 * (k : ℝ) + 3) ^ 2 := by nlinarith
      rw [pow_succ (2 : ℝ) k]; push_cast; linarith

private lemma taylor_rem_closedBall {f : ℂ → ℂ} {R r M : ℝ} (hr0 : 0 ≤ r) (hrR : r < R)
    (hM : 0 ≤ M) (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R))
    (hbound : ∀ w ∈ closedBall (0 : ℂ) r, ‖iteratedDeriv 2 f w‖ ≤ M)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖f z - f (r : ℂ) - deriv f (r : ℂ) * (z - (r : ℂ))‖ ≤ M * ‖z - (r : ℂ)‖ ^ 2 := by
  set d : ℂ := z - (r : ℂ)
  set w : ℝ → ℂ := fun t ↦ (r : ℂ) + (t : ℂ) * d
  have hcb_sub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) R := closedBall_subset_ball hrR
  have hw_mem : ∀ t ∈ Icc (0 : ℝ) 1, w t ∈ closedBall (0 : ℂ) r := fun t ht ↦ by
    rw [mem_closedBall, dist_zero_right,
      show w t = ((1 - t : ℝ) : ℂ) * (r : ℂ) + (t : ℂ) * z by simp only [w, d]; push_cast; ring]
    have hr_norm : ‖(r : ℂ)‖ ≤ r := by simp [Complex.norm_real, Real.norm_of_nonneg hr0]
    calc
      ‖((1 - t : ℝ) : ℂ) * (r : ℂ) + (t : ℂ) * z‖
          ≤ ‖((1 - t : ℝ) : ℂ) * (r : ℂ)‖ + ‖(t : ℂ) * z‖ := norm_add_le _ _
      _ = (1 - t) * ‖(r : ℂ)‖ + t * ‖z‖ := by
        simp only [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t), Real.norm_of_nonneg ht.1]
      _ ≤ (1 - t) * r + t * r :=
        add_le_add (mul_le_mul_of_nonneg_left hr_norm (by linarith [ht.2]))
          (mul_le_mul_of_nonneg_left hz ht.1)
      _ = r := by ring
  have hfd_ana : AnalyticOnNhd ℂ (deriv f) (ball (0 : ℂ) R) := hf.deriv
  have hcont_d : ContinuousOn (fun t : ℝ ↦ deriv f (w t) * d) (uIcc 0 1) := by
    refine (hfd_ana.continuousOn.comp (by fun_prop : Continuous w).continuousOn fun t ht ↦ ?_).mul
      continuousOn_const
    rw [uIcc_of_le zero_le_one] at ht; exact hcb_sub (hw_mem t ht)
  have hftc : f z - f (r : ℂ) = ∫ t in (0 : ℝ)..1, deriv f (w t) * d := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f (w s)) (deriv f (w t) * d) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hw' : HasDerivAt w d t := by
        simpa [w] using (Complex.ofRealCLM.hasDerivAt.mul_const d).const_add (r : ℂ)
      have hc := (hf (w t) (hcb_sub (hw_mem t ht))).differentiableAt.hasDerivAt.scomp t hw'
      rw [smul_eq_mul, mul_comm] at hc; exact hc
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_d.intervalIntegrable
    rw [show w 1 = z by simp [w, d], show w 0 = (r : ℂ) by simp [w]] at h
    exact h.symm
  have hdiff_eq : f z - f (r : ℂ) - deriv f (r : ℂ) * d =
      ∫ t in (0 : ℝ)..1, (deriv f (w t) - deriv f (r : ℂ)) * d := by
    rw [hftc]
    conv_lhs => rw [show deriv f (r : ℂ) * d = ∫ _ in (0 : ℝ)..1, deriv f (r : ℂ) * d by simp]
    rw [← intervalIntegral.integral_sub hcont_d.intervalIntegrable intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hdiff_eq]
  have hlip : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(deriv f (w t) - deriv f (r : ℂ)) * d‖ ≤ M * ‖d‖ ^ 2 := fun t ht ↦ by
    have hmvt := (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
      (f := deriv f) (fun x hx ↦ (hfd_ana x (hcb_sub hx)).differentiableAt)
      (fun x hx ↦ by
        rw [show deriv (deriv f) x = iteratedDeriv 2 f x by
          rw [iteratedDeriv_succ, iteratedDeriv_one]]
        exact hbound x hx)
      (hw_mem 0 ⟨le_refl 0, zero_le_one⟩) (hw_mem t ht)
    simp only [show w 0 = (r : ℂ) by simp [w], show w t - (r : ℂ) = (t : ℂ) * d by simp [w],
      norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at hmvt
    rw [norm_mul]
    calc ‖deriv f (w t) - deriv f (r : ℂ)‖ * ‖d‖
          ≤ (M * (t * ‖d‖)) * ‖d‖ := mul_le_mul_of_nonneg_right hmvt (norm_nonneg _)
      _ = t * (M * ‖d‖ ^ 2) := by ring
      _ ≤ 1 * (M * ‖d‖ ^ 2) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
      _ = M * ‖d‖ ^ 2 := one_mul _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := M * ‖d‖ ^ 2) (f := fun t : ℝ ↦ (deriv f (w t) - deriv f (r : ℂ)) * d)
    fun t ht ↦ hlip t ⟨le_of_lt (by simpa [uIoc_of_le zero_le_one] using ht.1),
      by simpa [uIoc_of_le zero_le_one] using ht.2⟩

private lemma iteratedDeriv_one_sub_cpow_zero (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun u : ℂ ↦ Complex.exp (-z * Complex.log (1 - u))) 0 /
        (n.factorial : ℂ) = genBinom n z := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun m ↦ genBinom m z)
  have hsum_half : Summable (fun m : ℕ ↦ genBinom m z * (1 / 2 : ℂ) ^ m) :=
    (hasSum_genBinom_mul_pow (by norm_num : ‖(1 / 2 : ℂ)‖ < 1) z).summable
  have hrad : ((1 / 2 : NNReal) : ENNReal) ≤ p.radius := by
    refine FormalMultilinearSeries.le_radius_of_tendsto p (r := (1 / 2 : NNReal)) (l := 0) ?_
    have h0 := hsum_half.tendsto_cofinite_zero.norm
    rw [Nat.cofinite_eq_atTop, norm_zero] at h0
    refine h0.congr fun m ↦ ?_
    simp [p, norm_pow]
  have hfps : HasFPowerSeriesOnBall (fun u : ℂ ↦ Complex.exp (-z * Complex.log (1 - u)))
      p 0 (1 / 2 : NNReal) :=
    { r_le := hrad
      r_pos := by norm_num
      hasSum := fun {y} hy ↦ by
        have hy_half : ‖y‖ < (1 / 2 : ℝ) := by
          rw [← ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)]
          simpa [Metric.mem_eball, edist_zero_right, ofReal_norm] using hy
        have hy1 : ‖y‖ < 1 := by linarith
        simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using
          hasSum_genBinom_mul_pow hy1 z }
  have heq := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q n (fun _ ↦ 1))
    (hfps.hasFPowerSeriesAt.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries
      hfps.hasFPowerSeriesAt)
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq] using heq

/-! ### Section 1: Bridge for Hwang's asymptotic formula on `probPermCycleCount` -/

/-- Cauchy integral formula for $\mathbb{P}(K(\pi_n) = k)$ via the generating polynomial
$\binom{n + z - 1}{n} = \sum_{m=0}^n \mathbb{P}(K(\pi_n) = m) z^m$. -/
theorem probPermCycleCount_eq_circleIntegral_genBinom {n k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    (probPermCycleCount n k : ℂ) =
      (1 / (2 * Real.pi * Complex.I)) * (∮ z in C((0 : ℂ), r), genBinom n z / z ^ (k + 1)) := by
  have hcongr : (∮ z in C((0 : ℂ), r), genBinom n z / z ^ (k + 1)) =
      ∮ z in C((0 : ℂ), r),
        (∑ m ∈ Finset.range (n + 1), (probPermCycleCount n m : ℂ) * z ^ m) / z ^ (k + 1) :=
    circleIntegral.integral_congr hr.le fun z _ ↦ by rw [sum_probPermCycleCount_mul_pow_eq_genBinom]
  rw [hcongr, circleIntegral_sum_mul_pow_div_pow hr]
  split_ifs with hkn
  · rfl
  · by_cases hn : n = 0
    · subst hn; rw [probPermCycleCount_zero_of_ne (by omega : k ≠ 0), Complex.ofReal_zero]
    · have h0 := probPermCycleCount_eq_zero_of_not_mem_Icc (n := n) (k := k)
        (Nat.one_le_iff_ne_zero.mpr hn) (by simp only [Finset.mem_Icc]; omega)
      rw [h0, Complex.ofReal_zero]

/-- Hwang's uniform asymptotic formula (eq. (1.5)) for the cycle-count probabilities
$\mathbb{P}(K(\pi_n) = k)$. -/
theorem hwang_probPermCycleCount {A : ℝ} (hA : 0 < A) :
    ∃ C > 0, ∀ (n k : ℕ), 2 ≤ n → 1 ≤ k → k ≤ n →
      let r : ℝ := ((k : ℝ) - 1) / Real.log n
      r ≤ A →
        |probPermCycleCount n k - poissonProb (Real.log n) (k - 1) / Real.Gamma (r + 1)| ≤
          C * poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) := by
  obtain ⟨C, hC_pos, hC⟩ := hwang_genBinom_asymptotic hA
  refine ⟨C, hC_pos, fun n k hn hk hkn ↦ ?_⟩
  intro r hrA
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpo_nn : 0 ≤ poissonProb (Real.log n) (k - 1) := by
    rw [poissonProb_log_eq (by omega : 1 ≤ n)]; positivity
  by_cases hk1 : k = 1
  · subst hk1
    have hr0 : r = 0 := by simp [r]
    rw [hr0, zero_add, Real.Gamma_one, div_one, probPermCycleCount_one (by omega : 1 ≤ n),
      Nat.sub_self, poissonProb_log_eq (by omega : 1 ≤ n)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, sub_self, abs_zero]
    positivity
  · have hk_gt : 1 < k := by omega
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_gt
    have hr_pos : 0 < r := div_pos (by linarith) hlog_pos
    have hbound := hC n k hn hk_gt hkn hrA
    rw [← probPermCycleCount_eq_circleIntegral_genBinom hk hr_pos] at hbound
    have hinv : invZGamma (r : ℂ) = (((Real.Gamma (r + 1))⁻¹ : ℝ) : ℂ) := by
      rw [invZGamma_def, Complex.ofReal_inv,
        show (r : ℂ) + 1 = ((r + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
    rw [hinv, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      ← div_eq_mul_inv] at hbound
    exact hbound

/-- Two-sided comparability $\mathbb{P}(K(\pi_n) = k) \asymp \mathbb{P}(X = k - 1)$ uniformly for
$2 \le n$, $1 \le k \le n$, and $r = (k - 1) / \log n \le 3 / 2$. -/
theorem probPermCycleCount_equiv_poissonProb :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ (n k : ℕ), 2 ≤ n → 1 ≤ k → k ≤ n →
      ((k : ℝ) - 1) / Real.log n ≤ 3 / 2 →
        c₁ * poissonProb (Real.log n) (k - 1) ≤ probPermCycleCount n k ∧
          probPermCycleCount n k ≤ c₂ * poissonProb (Real.log n) (k - 1) := by
  have hΓ_cont : ContinuousOn Real.Gamma (Icc (1 : ℝ) (5 / 2)) := fun x hx ↦
    (Real.differentiableAt_Gamma fun m hm ↦ by linarith [hx.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      |>.continuousAt.continuousWithinAt
  obtain ⟨xm, hxm_mem, hxm_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨1, by norm_num, by norm_num⟩ hΓ_cont
  obtain ⟨xM, hxM_mem, hxM_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨1, by norm_num, by norm_num⟩ hΓ_cont
  set mΓ : ℝ := Real.Gamma xm
  set MΓ : ℝ := Real.Gamma xM
  have hmΓ_pos : 0 < mΓ := Real.Gamma_pos_of_pos (by linarith [hxm_mem.1])
  have hMΓ_pos : 0 < MΓ := Real.Gamma_pos_of_pos (by linarith [hxM_mem.1])
  obtain ⟨C, hC_pos, hC⟩ := hwang_probPermCycleCount (A := 3 / 2) (by norm_num)
  set L₀ : ℝ := max 1 (5 * MΓ * C)
  set N₀ : ℕ := max 2 (Nat.ceil (Real.exp L₀))
  set S : Finset (ℕ × ℕ) :=
    ((Finset.Ico 2 N₀) ×ˢ (Finset.Icc 1 N₀)).filter fun p ↦ p.2 ≤ p.1
  let ratio : ℕ × ℕ → ℝ := fun p ↦
    probPermCycleCount p.1 p.2 / poissonProb (Real.log p.1) (p.2 - 1)
  have hratio_pos : ∀ p ∈ S, 0 < ratio p := fun p hp ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hp
    have hlog : 0 < Real.log p.1 := Real.log_pos (by exact_mod_cast (by omega : 1 < p.1))
    refine div_pos (probPermCycleCount_pos hp.1.2.1 hp.2) ?_
    rw [poissonProb_log_eq (by omega : 1 ≤ p.1)]
    exact div_pos (pow_pos hlog _)
      (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (Nat.factorial_pos _)))
  set c₁_fin : ℝ := if h : S.Nonempty then S.inf' h ratio else 1
  set c₂_fin : ℝ := if h : S.Nonempty then S.sup' h ratio else 1
  have hc₁_fin_pos : 0 < c₁_fin := by
    dsimp only [c₁_fin]; split_ifs with h
    · rw [Finset.lt_inf'_iff]; exact hratio_pos
    · exact one_pos
  have hc₂_fin_pos : 0 < c₂_fin := by
    dsimp only [c₂_fin]; split_ifs with h
    · obtain ⟨p, hp⟩ := h; exact (hratio_pos p hp).trans_le (Finset.le_sup' ratio hp)
    · exact one_pos
  refine ⟨min (1 / (2 * MΓ)) c₁_fin, lt_min (div_pos one_pos (mul_pos two_pos hMΓ_pos)) hc₁_fin_pos,
    max (3 / (2 * mΓ)) c₂_fin,
    lt_of_lt_of_le (div_pos (by norm_num) (mul_pos two_pos hmΓ_pos)) (le_max_left _ _),
    fun n k hn hk hkn hr ↦ ?_⟩
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hpo_pos : 0 < poissonProb (Real.log n) (k - 1) := by
    rw [poissonProb_log_eq (by omega : 1 ≤ n)]
    exact div_pos (pow_pos hlog_pos _) (by positivity)
  by_cases hn_ge : N₀ ≤ n
  · set r : ℝ := ((k : ℝ) - 1) / Real.log n
    have hk1_le : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hr_nn : 0 ≤ r := div_nonneg (by linarith) hlog_pos.le
    have hr1_mem : r + 1 ∈ Icc (1 : ℝ) (5 / 2) := ⟨by linarith, by linarith⟩
    have hmΓ_le : mΓ ≤ Real.Gamma (r + 1) := hxm_min hr1_mem
    have hMΓ_ge : Real.Gamma (r + 1) ≤ MΓ := hxM_max hr1_mem
    have hΓ_pos : 0 < Real.Gamma (r + 1) := lt_of_lt_of_le hmΓ_pos hmΓ_le
    have hlog_ge : L₀ ≤ Real.log n := by
      have hceil : Real.exp L₀ ≤ (n : ℝ) :=
        (Nat.le_ceil (Real.exp L₀)).trans (by exact_mod_cast (le_max_right 2 _).trans hn_ge)
      calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp L₀).symm
        _ ≤ Real.log n := Real.log_le_log (Real.exp_pos _) hceil
    have hlog_ge1 : 1 ≤ Real.log n := (le_max_left _ _).trans hlog_ge
    have hlog_ge5 : 5 * MΓ * C ≤ Real.log n := (le_max_right _ _).trans hlog_ge
    have hk_le : (k : ℝ) ≤ (5 / 2) * Real.log n := by
      have hk_eq : (k : ℝ) = r * Real.log n + 1 := by dsimp only [r]; field_simp; ring
      nlinarith
    have herr_frac : C * ((k : ℝ) / (Real.log n) ^ 2) ≤ 1 / (2 * MΓ) := by
      rw [le_div_iff₀ (mul_pos two_pos hMΓ_pos)]
      have h1 : C * ((k : ℝ) / (Real.log n) ^ 2) * (2 * MΓ) ≤
          C * ((5 / 2) * Real.log n / (Real.log n) ^ 2) * (2 * MΓ) := by gcongr
      have h2 : C * ((5 / 2) * Real.log n / (Real.log n) ^ 2) * (2 * MΓ) =
          (5 * MΓ * C) / Real.log n := by field_simp
      rw [h2] at h1
      exact h1.trans ((div_le_one hlog_pos).mpr hlog_ge5)
    have hM_inv : 1 / (2 * MΓ) ≤ 1 / (2 * Real.Gamma (r + 1)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hhalf : C * poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) ≤
        (1 / (2 * Real.Gamma (r + 1))) * poissonProb (Real.log n) (k - 1) := by
      calc C * poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2)
            = poissonProb (Real.log n) (k - 1) * (C * ((k : ℝ) / (Real.log n) ^ 2)) := by ring
        _ ≤ poissonProb (Real.log n) (k - 1) * (1 / (2 * MΓ)) :=
            mul_le_mul_of_nonneg_left herr_frac hpo_pos.le
        _ ≤ poissonProb (Real.log n) (k - 1) * (1 / (2 * Real.Gamma (r + 1))) :=
            mul_le_mul_of_nonneg_left hM_inv hpo_pos.le
        _ = (1 / (2 * Real.Gamma (r + 1))) * poissonProb (Real.log n) (k - 1) := by ring
    have habs := abs_sub_le_iff.mp ((hC n k hn hk hkn hr).trans hhalf)
    have hlow : (1 / (2 * MΓ)) * poissonProb (Real.log n) (k - 1) ≤ probPermCycleCount n k := by
      have hstep : poissonProb (Real.log n) (k - 1) / Real.Gamma (r + 1) -
          (1 / (2 * Real.Gamma (r + 1))) * poissonProb (Real.log n) (k - 1) =
          (1 / (2 * Real.Gamma (r + 1))) * poissonProb (Real.log n) (k - 1) := by ring
      nlinarith
    have hhigh : probPermCycleCount n k ≤ (3 / (2 * mΓ)) * poissonProb (Real.log n) (k - 1) := by
      have hinv : 3 / (2 * Real.Gamma (r + 1)) ≤ 3 / (2 * mΓ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have hstep : poissonProb (Real.log n) (k - 1) / Real.Gamma (r + 1) +
          (1 / (2 * Real.Gamma (r + 1))) * poissonProb (Real.log n) (k - 1) =
          (3 / (2 * Real.Gamma (r + 1))) * poissonProb (Real.log n) (k - 1) := by ring
      nlinarith
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hpo_pos.le).trans hlow,
      hhigh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpo_pos.le)⟩
  · have hmem : (n, k) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc]; omega
    have hS_ne : S.Nonempty := ⟨(n, k), hmem⟩
    have hc1_le : c₁_fin ≤ ratio (n, k) := by
      simp only [c₁_fin, hS_ne, ↓reduceDIte]; exact Finset.inf'_le ratio hmem
    have hc2_ge : ratio (n, k) ≤ c₂_fin := by
      simp only [c₂_fin, hS_ne, ↓reduceDIte]; exact Finset.le_sup' ratio hmem
    rw [le_div_iff₀ hpo_pos] at hc1_le; rw [div_le_iff₀ hpo_pos] at hc2_ge
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) hpo_pos.le).trans hc1_le,
      hc2_ge.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpo_pos.le)⟩

/-! ### Section 2: Proof of Theorem 1.3 (`thm:pointwise`, Section 3) -/

private lemma continuous_parametric_keyhole_prop {n k : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr : 0 < r) :
    Continuous (fun θ : ℝ ↦
      keyholeArcIntegral n (fun u ↦
        ‖Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * Complex.log (1 - u))‖ /
          (‖u‖ ^ (n + 1) * ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (k + 1)) *
          ‖u - 1‖)) := by
  have ha := one_lt_contourR_mul_cos_contourTheta1 hn
  have hθpi := contourTheta1_lt_pi_div_two hn
  have hpiece : ∀ {a b : ℝ} {γ : ℝ → ℂ} (hab : a ≤ b) (hγ_cont : Continuous γ)
      (hγ_mem : ∀ t ∈ Icc a b, γ t ∈ keyholeSet n) (w : ℝ),
      Continuous (fun θ : ℝ ↦ ∫ t in a..b,
        w * (‖Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            Complex.log (1 - γ t))‖ /
          (‖γ t‖ ^ (n + 1) * ‖(r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ^ (k + 1)) *
          ‖γ t - 1‖)) := fun {a b γ} hab hγ_cont hγ_mem w ↦ by
    let γp : ℝ → ℂ := fun t ↦ γ (Set.projIcc a b hab t)
    have hγp_cont : Continuous γp := hγ_cont.comp (continuous_subtype_val.comp continuous_projIcc)
    have hγp_mem : ∀ t : ℝ, γp t ∈ keyholeSet n := fun t ↦ hγ_mem _ (Set.projIcc a b hab t).2
    let Gp : ℝ → ℝ → ℝ := fun θ t ↦
      w * (‖Complex.exp (-((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          Complex.log (1 - γp t))‖ /
        (‖γp t‖ ^ (n + 1) * r ^ (k + 1)) * ‖γp t - 1‖)
    have hGp_cont : Continuous (Function.uncurry Gp) := by
      have hlog : Continuous (fun p : ℝ × ℝ ↦ Complex.log (1 - γp p.2)) :=
        continuous_iff_continuousAt.mpr fun p ↦
          (Complex.hasDerivAt_log (keyholeSet_bounds hn (hγp_mem p.2)).2.2).continuousAt.comp
            (f := fun q : ℝ × ℝ ↦ 1 - γp q.2)
            (continuous_const.sub (hγp_cont.comp continuous_snd)).continuousAt
      have hz : Continuous (fun p : ℝ × ℝ ↦
          -((r : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ)))) := by fun_prop
      exact continuous_const.mul ((((hz.mul hlog).cexp.norm).div
        (((hγp_cont.comp continuous_snd).norm.pow (n + 1)).mul continuous_const) fun p ↦
          mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr
            (keyholeSet_bounds hn (hγp_mem p.2)).2.1)) (pow_ne_zero _ hr.ne')).mul
        ((hγp_cont.comp continuous_snd).sub continuous_const).norm)
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hGp_cont a b).congr fun θ ↦ intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    simp only [Gp, γp, Set.projIcc_of_mem hab ht, norm_r_exp_I hr.le]
  have hc1 : Continuous (gamma1Seg1 n) := by
    rw [show gamma1Seg1 n = fun t : ℝ ↦ -(Complex.I / (n : ℂ)) - (t : ℂ) from
      funext (gamma1Seg1_def n)]; fun_prop
  have hc2 : Continuous (gamma1Arc n) := by
    rw [show gamma1Arc n = fun θ : ℝ ↦
      1 + Complex.exp (Complex.I * ((2 * Real.pi - θ : ℝ) : ℂ)) / (n : ℂ) from
        funext (gamma1Arc_def n)]; fun_prop
  have hc3 : Continuous (gamma1Seg2 n) := by
    rw [show gamma1Seg2 n = fun t : ℝ ↦ Complex.I / (n : ℂ) + (t : ℂ) from
      funext (gamma1Seg2_def n)]; fun_prop
  have hc4 : Continuous (gamma2Arc n) := by
    rw [show gamma2Arc n = fun θ : ℝ ↦ (contourR n : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) from
      funext (gamma2Arc_def n)]; fun_prop
  have hmem1 : ∀ t ∈ Icc (-(contourR n * Real.cos (contourTheta1 n))) (-1),
      gamma1Seg1 n t ∈ keyholeSet n := fun t ht ↦ by
    rw [keyholeSet_def]
    exact Or.inl <| Or.inl <| Or.inl ⟨t, by rwa [uIcc_of_le (by linarith)], rfl⟩
  have hmem2 : ∀ θ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2),
      gamma1Arc n θ ∈ keyholeSet n := fun θ hθ ↦ by
    rw [keyholeSet_def]
    exact Or.inl <| Or.inl <| Or.inr ⟨θ, by rwa [uIcc_of_le (by linarith [Real.pi_pos])], rfl⟩
  have hmem3 : ∀ t ∈ Icc 1 (contourR n * Real.cos (contourTheta1 n)),
      gamma1Seg2 n t ∈ keyholeSet n := fun t ht ↦ by
    rw [keyholeSet_def]; exact Or.inl <| Or.inr ⟨t, by rwa [uIcc_of_le ha.le], rfl⟩
  have hmem4 : ∀ θ ∈ Icc (contourTheta1 n) (2 * Real.pi - contourTheta1 n),
      gamma2Arc n θ ∈ keyholeSet n := fun θ hθ ↦ by
    rw [keyholeSet_def]
    exact Or.inr ⟨θ, by rwa [uIcc_of_le (by linarith [Real.pi_pos])], rfl⟩
  simp only [keyholeArcIntegral_def, gamma1ArcIntegral_def, gamma2ArcIntegral_def]
  exact ((Continuous.add (Continuous.add
    (by simpa only [one_mul] using hpiece (by linarith) hc1 hmem1 1)
    (hpiece (by linarith [Real.pi_pos]) hc2 hmem2 _))
    (by simpa only [one_mul] using hpiece ha.le hc3 hmem3 1)).add
    (hpiece (by linarith [Real.pi_pos]) hc4 hmem4 _))

private lemma theorem_pointwise_k_eq_one (Fq : Type*) [Field Fq] [Fintype Fq] {n : ℕ}
    (hn : 2 ≤ n) :
    |probPolyPrimeFactors Fq n 1 - probPermCycleCount n 1 * hFunc Fq 0| ≤
      50 * poissonProb (Real.log n) 0 *
        (1 / ((Fintype.card Fq : ℝ) * (Real.log n) ^ 2)) := by
  have hq : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := Fq))
  have hq_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [hFunc_zero, mul_one, probPolyPrimeFactors_one Fq (by omega : 1 ≤ n),
    probPermCycleCount_one (by omega : 1 ≤ n), poissonProb_log_eq (by omega : 1 ≤ n)]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
  set q : ℝ := (Fintype.card Fq : ℝ)
  have hpi := nat_mul_monicIrreducibleCount_sub_pow_bound Fq (by omega : 1 ≤ n)
  have hdiv : |(monicIrreducibleCount Fq n : ℝ) / q ^ n - 1 / (n : ℝ)| =
      |(n : ℝ) * (monicIrreducibleCount Fq n : ℝ) - q ^ n| / ((n : ℝ) * q ^ n) := by
    rw [← abs_of_pos (mul_pos hn_pos (pow_pos hq_pos n)), ← abs_div]; congr 1; field_simp
  rw [hdiv]
  set m : ℕ := n - n / 2 - 1
  have hq_split : q ^ n = q ^ (n / 2) * q * q ^ m := by
    rw [← pow_succ, ← pow_add, show n / 2 + 1 + m = n by omega]
  have hstep1 : |(n : ℝ) * (monicIrreducibleCount Fq n : ℝ) - q ^ n| /
      ((n : ℝ) * q ^ n) ≤ 2 / ((n : ℝ) * q * q ^ m) := by
    calc |(n : ℝ) * (monicIrreducibleCount Fq n : ℝ) - q ^ n| / ((n : ℝ) * q ^ n)
          ≤ (2 * q ^ (n / 2)) / ((n : ℝ) * q ^ n) :=
          div_le_div_of_nonneg_right hpi (by positivity)
      _ = 2 / ((n : ℝ) * q * q ^ m) := by rw [hq_split]; field_simp
  have hlog_le_n : Real.log n ≤ (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hn_le_2m3 : (n : ℝ) ≤ 2 * (m : ℝ) + 3 := by exact_mod_cast (by omega : n ≤ 2 * m + 3)
  have hlog_sq_le : (Real.log n) ^ 2 ≤ 25 * q ^ m := by
    calc (Real.log n) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith [hlog_pos]
      _ ≤ (2 * (m : ℝ) + 3) ^ 2 := by nlinarith
      _ ≤ 25 * (2 : ℝ) ^ m := quad_le_twentyfive_mul_two_pow m
      _ ≤ 25 * q ^ m := by gcongr
  calc |(n : ℝ) * (monicIrreducibleCount Fq n : ℝ) - q ^ n| / ((n : ℝ) * q ^ n)
        ≤ 2 / ((n : ℝ) * q * q ^ m) := hstep1
    _ ≤ 50 * (1 / (n : ℝ)) * (1 / (q * (Real.log n) ^ 2)) := by
        rw [show 50 * (1 / (n : ℝ)) * (1 / (q * (Real.log n) ^ 2)) =
            50 / ((n : ℝ) * q * (Real.log n) ^ 2) by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hn_pos hq_pos]

private lemma M_mul_rpow_absorb {Cd q r β : ℝ} (hCd : 0 < Cd) (hq : 0 < q) (hr : 0 < r) :
    (Cd * ((r ^ 2 + 1) / q) * Real.exp (Cd * r)) * (r + 1) ^ (β * r) ≤
      (Cd * Real.exp (Cd + 2) / q) * (r + 1) ^ (((Cd + 2) / Real.log 2 + β) * r) := by
  have hr2_le : r ^ 2 + 1 ≤ Real.exp (2 * r) := by
    have h1 : r + 1 ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    calc r ^ 2 + 1 ≤ (r + 1) ^ 2 := by nlinarith
      _ ≤ (Real.exp r) ^ 2 := by nlinarith [Real.exp_pos r]
      _ = Real.exp (2 * r) := by rw [sq, ← Real.exp_add]; ring_nf
  have hexp_all : (r ^ 2 + 1) * Real.exp (Cd * r) ≤
      Real.exp (Cd + 2) * (r + 1) ^ (((Cd + 2) / Real.log 2) * r) := by
    calc (r ^ 2 + 1) * Real.exp (Cd * r)
          ≤ Real.exp (2 * r) * Real.exp (Cd * r) :=
          mul_le_mul_of_nonneg_right hr2_le (Real.exp_pos _).le
      _ = Real.exp ((Cd + 2) * r) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (Cd + 2) * (r + 1) ^ (((Cd + 2) / Real.log 2) * r) :=
          exp_mul_le_rpow (by positivity) hr.le
  calc (Cd * ((r ^ 2 + 1) / q) * Real.exp (Cd * r)) * (r + 1) ^ (β * r)
        = (Cd / q) * ((r ^ 2 + 1) * Real.exp (Cd * r)) * (r + 1) ^ (β * r) := by ring
    _ ≤ (Cd / q) * (Real.exp (Cd + 2) * (r + 1) ^ (((Cd + 2) / Real.log 2) * r)) *
          (r + 1) ^ (β * r) := by gcongr
    _ = (Cd * Real.exp (Cd + 2) / q) *
          ((r + 1) ^ (((Cd + 2) / Real.log 2) * r) * (r + 1) ^ (β * r)) := by ring
    _ = (Cd * Real.exp (Cd + 2) / q) * (r + 1) ^ (((Cd + 2) / Real.log 2 + β) * r) := by
        rw [← Real.rpow_add (by linarith : 0 < r + 1)]; ring_nf

private lemma differentiableOn_exp_neg_mul_log (R₀ : ℝ) (z : ℂ) :
    DifferentiableOn ℂ (fun u ↦ Complex.exp (-z * Complex.log (1 - u))) (slitBall R₀) :=
  fun u hu ↦
    (((Complex.hasDerivAt_log (one_sub_mem_slitPlane_iff.mpr (mem_slitBall_iff.mp hu).2)).comp u
      ((hasDerivAt_const u (1 : ℂ)).sub (hasDerivAt_id u))).const_mul (-z)).cexp
      |>.differentiableAt.differentiableWithinAt

private lemma continuous_genBinom (n : ℕ) : Continuous (fun z : ℂ ↦ genBinom n z) := by
  rw [show (fun z : ℂ ↦ genBinom n z) =
    fun z : ℂ ↦ (ascPochhammer ℂ n).eval z / (n.factorial : ℂ) from funext (genBinom_def n)]
  fun_prop

private lemma bound_T1_piece {Fq : Type*} [Field Fq] [Fintype Fq]
    {n k : ℕ} {R₀ M CI : ℝ} (hn : 2 ≤ n) (hk : 1 < k)
    (hR_lt_R₀ : contourR n < R₀) (hM : 0 ≤ M) (hCI : 0 ≤ CI)
    (hHu_diff : ∀ z ∈ sphere (0 : ℂ) (((k : ℝ) - 1) / Real.log n),
      DifferentiableOn ℂ (fun u ↦ HFunc Fq u z) (ball (0 : ℂ) R₀))
    (hlip_u : ∀ z ∈ sphere (0 : ℂ) (((k : ℝ) - 1) / Real.log n),
      ∀ u ∈ keyholeSet n, ‖HFunc Fq u z - HFunc Fq 1 z‖ ≤ M * ‖u - 1‖)
    (hT₁_cont : ContinuousOn (fun z ↦
      ((1 / (2 * Real.pi * Complex.I)) * keyholeIntegral n (fun u ↦
        Complex.exp (-z * Complex.log (1 - u)) * (HFunc Fq u z - HFunc Fq 1 z) / u ^ (n + 1))) /
        z ^ (k + 1)) (sphere (0 : ℂ) (((k : ℝ) - 1) / Real.log n)))
    (hprop : circleArcIntegral (((k : ℝ) - 1) / Real.log n)
      (fun z ↦ keyholeArcIntegral n
        (fun u ↦ ‖Complex.exp (-z * Complex.log (1 - u))‖ /
          (‖u‖ ^ (n + 1) * ‖z‖ ^ (k + 1)) * ‖u - 1‖)) ≤
      CI * poissonProb (Real.log n) (k - 1) *
        ((((k : ℝ) - 1) / Real.log n) + 1) ^ (CI * (((k : ℝ) - 1) / Real.log n)) *
        (Real.log n / ((n : ℝ) * (k : ℝ)))) :
    let r : ℝ := ((k : ℝ) - 1) / Real.log n
    ‖(1 / (2 * Real.pi * Complex.I)) * (∮ z in C((0 : ℂ), r),
      ((1 / (2 * Real.pi * Complex.I)) * keyholeIntegral n (fun u ↦
        Complex.exp (-z * Complex.log (1 - u)) * (HFunc Fq u z - HFunc Fq 1 z) / u ^ (n + 1))) /
        z ^ (k + 1))‖ ≤
      (6 * CI / (2 * Real.pi) ^ 2) * (M * (r + 1) ^ (CI * r)) *
        poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) := by
  intro r
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr_pos : 0 < r := div_pos (by linarith) hlog_pos
  have hpo_nn : 0 ≤ poissonProb (Real.log n) (k - 1) := by
    rw [poissonProb_log_eq (by omega : 1 ≤ n)]; positivity
  have hT₁_pt : ∀ z ∈ sphere (0 : ℂ) r,
      ‖((1 / (2 * Real.pi * Complex.I)) * keyholeIntegral n (fun u ↦
        Complex.exp (-z * Complex.log (1 - u)) * (HFunc Fq u z - HFunc Fq 1 z) / u ^ (n + 1))) /
        z ^ (k + 1)‖ ≤
      (M / (2 * Real.pi)) * keyholeArcIntegral n (fun u ↦
        ‖Complex.exp (-z * Complex.log (1 - u))‖ /
          (‖u‖ ^ (n + 1) * ‖z‖ ^ (k + 1)) * ‖u - 1‖) := fun z hz ↦ by
    have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz; linarith
    have hksub := keyholeSet_subset_slitBall hn hR_lt_R₀
    have hexp_c : ContinuousOn (fun u ↦ Complex.exp (-z * Complex.log (1 - u))) (keyholeSet n) :=
      (differentiableOn_exp_neg_mul_log R₀ z).continuousOn.mono hksub
    have hH_c : ContinuousOn (fun u ↦ HFunc Fq u z) (keyholeSet n) :=
      (hHu_diff z hz).continuousOn.mono
        (hksub.trans fun _ hu ↦ mem_ball_zero_iff.mpr (mem_slitBall_iff.mp hu).1)
    have hden_ne : ∀ u ∈ keyholeSet n, ‖u‖ ^ (n + 1) ≠ 0 := fun u hu ↦
      pow_ne_zero _ (norm_ne_zero_iff.mpr (keyholeSet_bounds hn hu).2.1)
    have hg1_c : ContinuousOn (fun u ↦
        (‖z‖ ^ (k + 1))⁻¹ * ‖Complex.exp (-z * Complex.log (1 - u)) *
          (HFunc Fq u z - HFunc Fq 1 z) / u ^ (n + 1)‖) (keyholeSet n) :=
      continuousOn_const.mul (((hexp_c.mul (hH_c.sub continuousOn_const)).div
        (continuous_id.pow (n + 1)).continuousOn fun u hu ↦
          pow_ne_zero _ (keyholeSet_bounds hn hu).2.1).norm)
    have hg2_c : ContinuousOn (fun u ↦
        M * (‖Complex.exp (-z * Complex.log (1 - u))‖ /
          (‖u‖ ^ (n + 1) * ‖z‖ ^ (k + 1)) * ‖u - 1‖)) (keyholeSet n) :=
      continuousOn_const.mul ((hexp_c.norm.div
        (((continuous_id.norm.pow (n + 1)).continuousOn).mul continuousOn_const)
        fun u hu ↦ mul_ne_zero (hden_ne u hu) (pow_ne_zero _ (norm_ne_zero_iff.mpr hz0))).mul
        (continuous_id.sub continuous_const).norm.continuousOn)
    rw [norm_div, norm_mul, norm_inv_two_pi_I, norm_pow, mul_div_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (norm_keyholeIntegral_le_keyholeArcIntegral hn _) (by positivity)) (by positivity)) ?_
    rw [div_eq_mul_inv (keyholeArcIntegral _ _), mul_comm _ ((‖z‖ ^ (k + 1))⁻¹),
      ← keyholeArcIntegral_const_mul]
    have hmono := keyholeArcIntegral_mono hn hg1_c hg2_c fun u hu ↦ by
      rw [mul_comm, ← div_eq_mul_inv, norm_div, norm_mul, norm_pow, div_div]
      calc ‖Complex.exp (-z * Complex.log (1 - u))‖ * ‖HFunc Fq u z - HFunc Fq 1 z‖ /
              (‖u‖ ^ (n + 1) * ‖z‖ ^ (k + 1))
            ≤ ‖Complex.exp (-z * Complex.log (1 - u))‖ * (M * ‖u - 1‖) /
                (‖u‖ ^ (n + 1) * ‖z‖ ^ (k + 1)) := by gcongr; exact hlip_u z hz u hu
        _ = M * (‖Complex.exp (-z * Complex.log (1 - u))‖ /
              (‖u‖ ^ (n + 1) * ‖z‖ ^ (k + 1)) * ‖u - 1‖) := by ring
    rw [keyholeArcIntegral_const_mul n M] at hmono
    calc 1 / (2 * Real.pi) * keyholeArcIntegral n _
          ≤ 1 / (2 * Real.pi) * (M * keyholeArcIntegral n _) := by gcongr
      _ = M / (2 * Real.pi) * keyholeArcIntegral n _ := by ring
  have harc := circleArcIntegral_mono hr_pos (continuous_comp_circle hr_pos.le hT₁_cont.norm)
    (continuous_const.mul (continuous_parametric_keyhole_prop hn hr_pos)) hT₁_pt
  rw [circleArcIntegral_const_mul] at harc
  have hlog3 : Real.log n / ((n : ℝ) * (k : ℝ)) ≤ 6 * ((k : ℝ) / (Real.log n) ^ 2) := by
    rw [div_le_iff₀ (by positivity), show 6 * ((k : ℝ) / (Real.log n) ^ 2) * ((n : ℝ) * (k : ℝ)) =
        6 * (n : ℝ) * (k : ℝ) ^ 2 / (Real.log n) ^ 2 by ring, le_div_iff₀ (by positivity)]
    have hk_sq : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith [log_cube_le_six_mul (by omega : 1 ≤ n), hlog_pos]
  rw [norm_mul, norm_inv_two_pi_I]
  calc 1 / (2 * Real.pi) * ‖∮ z in C((0 : ℂ), r), _‖
        ≤ 1 / (2 * Real.pi) * circleArcIntegral r _ := by
          gcongr; exact norm_circleIntegral_le_circleArcIntegral hr_pos _
    _ ≤ 1 / (2 * Real.pi) * ((M / (2 * Real.pi)) *
          (CI * poissonProb (Real.log n) (k - 1) * (r + 1) ^ (CI * r) *
            (Real.log n / ((n : ℝ) * (k : ℝ))))) :=
        mul_le_mul_of_nonneg_left (harc.trans (mul_le_mul_of_nonneg_left hprop (by positivity)))
          (by positivity)
    _ = (CI / (2 * Real.pi) ^ 2) * (M * (r + 1) ^ (CI * r)) *
          poissonProb (Real.log n) (k - 1) * (Real.log n / ((n : ℝ) * (k : ℝ))) := by ring
    _ ≤ (CI / (2 * Real.pi) ^ 2) * (M * (r + 1) ^ (CI * r)) *
          poissonProb (Real.log n) (k - 1) * (6 * ((k : ℝ) / (Real.log n) ^ 2)) := by gcongr
    _ = (6 * CI / (2 * Real.pi) ^ 2) * (M * (r + 1) ^ (CI * r)) *
          poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) := by ring

private lemma bound_T2_piece {Fq : Type*} [Field Fq] [Fintype Fq]
    {n k : ℕ} {r M Cb Cγ C1_1 C1_2 Cg1 Cg2 : ℝ}
    (hn : 2 ≤ n) (hk : 1 < k) (hkn : k ≤ n) (hr_eq : r = ((k : ℝ) - 1) / Real.log n)
    (hr_lt_q : r < Fintype.card Fq) (hM : 0 ≤ M) (hCb_pos : 0 < Cb) (hCγ_pos : 0 < Cγ)
    (hC1_1_pos : 0 < C1_1)
    (hH1_ana : AnalyticOnNhd ℂ (fun z ↦ HFunc Fq 1 z) (ball (0 : ℂ) (Fintype.card Fq : ℝ)))
    (hH1_d1 : ∀ w ∈ closedBall (0 : ℂ) r, ‖deriv (fun z ↦ HFunc Fq 1 z) w‖ ≤ M)
    (hH1_d2 : ∀ w ∈ closedBall (0 : ℂ) r, ‖iteratedDeriv 2 (fun z ↦ HFunc Fq 1 z) w‖ ≤ M)
    (hCb : ∀ z : ℂ, ‖z‖ ≤ r →
      ‖genBinom n z - (n : ℂ) ^ (z - 1) / Complex.Gamma z‖ ≤
        Cb * (r + 1) ^ (Cb * r) * (n : ℝ) ^ (z.re - 2))
    (hCγ : ∀ w : ℂ, ‖w‖ ≤ r → ‖deriv invZGamma w‖ ≤ Cγ * (r + 1) ^ (Cγ * r))
    (hI1 : circleArcIntegral r
      (fun z ↦ ‖(z - (r : ℂ)) ^ 1 * (n : ℂ) ^ (z - 1) / z ^ k‖) ≤
      C1_1 * poissonProb (Real.log n) (k - 1) * (Real.sqrt k / Real.log n) ^ 1)
    (hI2 : circleArcIntegral r
      (fun z ↦ ‖(z - (r : ℂ)) ^ 2 * (n : ℂ) ^ (z - 1) / z ^ k‖) ≤
      C1_2 * poissonProb (Real.log n) (k - 1) * (Real.sqrt k / Real.log n) ^ 2)
    (hIg : circleArcIntegral r
      (fun z ↦ ‖(z - (r : ℂ)) ^ 2 * (n : ℂ) ^ (z - 1) / (z ^ (k + 1) * Complex.Gamma z)‖) ≤
      Cg1 * poissonProb (Real.log n) (k - 1) * (Real.sqrt k / Real.log n) ^ 2 *
        (r + 1) ^ (Cg2 * r)) :
    ‖(1 / (2 * Real.pi * Complex.I)) * (∮ z in C((0 : ℂ), r),
      genBinom n z * (HFunc Fq 1 z - HFunc Fq 1 (r : ℂ)) / z ^ (k + 1))‖ ≤
      ((2 * Cb * C1_1 / (2 * Real.pi)) * (M * (r + 1) ^ (Cb * r)) +
        (Cg1 / (2 * Real.pi)) * (M * (r + 1) ^ (Cg2 * r)) +
        (Cγ * C1_2 / (2 * Real.pi)) * (M * (r + 1) ^ (Cγ * r))) *
        poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) := by
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hr_pos : 0 < r := hr_eq ▸ div_pos hk1_pos hlog_pos
  have hpo_nn : 0 ≤ poissonProb (Real.log n) (k - 1) := by
    rw [poissonProb_log_eq (by omega : 1 ≤ n)]; positivity
  have hsphere_ne : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 := fun z hz h0 ↦ by
    simp only [mem_sphere, dist_zero_right, h0, norm_zero] at hz; linarith
  have hsphere_norm : ∀ z ∈ sphere (0 : ℂ) r, ‖z‖ = r := fun z hz ↦ by
    simpa [mem_sphere, dist_zero_right] using hz
  set H₁ : ℂ → ℂ := fun z ↦ HFunc Fq 1 z
  set R_H : ℂ → ℂ := fun z ↦ H₁ z - H₁ (r : ℂ) - deriv H₁ (r : ℂ) * (z - (r : ℂ))
  set E₁ : ℂ → ℂ := fun z ↦
    (genBinom n z - (n : ℂ) ^ (z - 1) / Complex.Gamma z) * (H₁ z - H₁ (r : ℂ)) / z ^ (k + 1)
  set E₂ : ℂ → ℂ := fun z ↦ (n : ℂ) ^ (z - 1) / (z ^ (k + 1) * Complex.Gamma z) * R_H z
  set E₃ : ℂ → ℂ := fun z ↦
    deriv H₁ (r : ℂ) * (invZGamma z - invZGamma (r : ℂ)) *
      ((z - (r : ℂ)) * (n : ℂ) ^ (z - 1) / z ^ k)
  set Main : ℂ → ℂ := fun z ↦
    deriv H₁ (r : ℂ) * invZGamma (r : ℂ) * ((z - (r : ℂ)) * (n : ℂ) ^ (z - 1) / z ^ k)
  have hH₁_c : ContinuousOn H₁ (sphere (0 : ℂ) r) :=
    hH1_ana.continuousOn.mono fun z hz ↦
      mem_ball_zero_iff.mpr ((hsphere_norm z hz).le.trans_lt hr_lt_q)
  have hcpow_c : Continuous (fun z : ℂ ↦ (n : ℂ) ^ (z - 1)) := by
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (fun z : ℂ ↦ (n : ℂ) ^ (z - 1)) =
      fun z : ℂ ↦ Complex.exp (Complex.log (n : ℂ) * (z - 1)) from
        funext fun z ↦ Complex.cpow_def_of_ne_zero hn_ne (z - 1)]
    fun_prop
  have hdiv_c : ContinuousOn (fun z : ℂ ↦ (n : ℂ) ^ (z - 1) / z ^ k) (sphere (0 : ℂ) r) :=
    hcpow_c.continuousOn.div (continuous_id.pow k).continuousOn
      fun z hz ↦ pow_ne_zero _ (hsphere_ne z hz)
  have hE₁_eq : EqOn E₁ (fun z ↦
      (genBinom n z / z ^ (k + 1) - invZGamma z * ((n : ℂ) ^ (z - 1) / z ^ k)) *
        (H₁ z - H₁ (r : ℂ))) (sphere (0 : ℂ) r) := fun z hz ↦ by
    have hz0 := hsphere_ne z hz; dsimp only [E₁]
    rw [div_eq_mul_inv ((n : ℂ) ^ (z - 1)), inv_Gamma_eq_mul_invZGamma, pow_succ]; field_simp
  have hE₁_cont : ContinuousOn E₁ (sphere (0 : ℂ) r) :=
    ContinuousOn.congr ((((continuous_genBinom n).continuousOn.div
      (continuous_id.pow (k + 1)).continuousOn fun z hz ↦ pow_ne_zero _ (hsphere_ne z hz)).sub
      (differentiable_invZGamma.continuous.continuousOn.mul hdiv_c)).mul
      (hH₁_c.sub continuousOn_const)) hE₁_eq
  have hR_H_cont : ContinuousOn R_H (sphere (0 : ℂ) r) :=
    (hH₁_c.sub continuousOn_const).sub
      (continuousOn_const.mul (continuous_id.sub continuous_const).continuousOn)
  have hE₂_eq : EqOn E₂ (fun z ↦ invZGamma z * ((n : ℂ) ^ (z - 1) / z ^ k) * R_H z)
      (sphere (0 : ℂ) r) := fun z hz ↦ by
    have hz0 := hsphere_ne z hz; dsimp only [E₂]
    rw [div_mul_eq_div_div, div_eq_mul_inv _ (Complex.Gamma z),
      inv_Gamma_eq_mul_invZGamma, pow_succ]
    field_simp
  have hE₂_cont : ContinuousOn E₂ (sphere (0 : ℂ) r) :=
    ContinuousOn.congr ((differentiable_invZGamma.continuous.continuousOn.mul hdiv_c).mul hR_H_cont)
      hE₂_eq
  have hE₃_cont : ContinuousOn E₃ (sphere (0 : ℂ) r) :=
    (continuousOn_const.mul (differentiable_invZGamma.continuous.continuousOn.sub
      continuousOn_const)).mul (((continuous_id.sub continuous_const).continuousOn.mul
        hcpow_c.continuousOn).div (continuous_id.pow k).continuousOn
          fun z hz ↦ pow_ne_zero _ (hsphere_ne z hz))
  have hMain_cont : ContinuousOn Main (sphere (0 : ℂ) r) :=
    continuousOn_const.mul (((continuous_id.sub continuous_const).continuousOn.mul
      hcpow_c.continuousOn).div (continuous_id.pow k).continuousOn
        fun z hz ↦ pow_ne_zero _ (hsphere_ne z hz))
  have hdecomp : (∮ z in C((0 : ℂ), r), genBinom n z * (H₁ z - H₁ (r : ℂ)) / z ^ (k + 1)) =
      (∮ z in C((0 : ℂ), r), E₁ z) + (∮ z in C((0 : ℂ), r), E₂ z) +
      (∮ z in C((0 : ℂ), r), E₃ z) := by
    have hMain_zero : (∮ z in C((0 : ℂ), r), Main z) = 0 := by
      dsimp only [Main]
      rw [circleIntegral.integral_const_mul, hr_eq, lemma_3integrals_vanish hk hkn, mul_zero]
    have hsum_eq : (∮ z in C((0 : ℂ), r), genBinom n z * (H₁ z - H₁ (r : ℂ)) / z ^ (k + 1)) =
        ∮ z in C((0 : ℂ), r), (((E₁ z + E₂ z) + E₃ z) + Main z) :=
      circleIntegral.integral_congr hr_pos.le fun z hz ↦ by
        have hz0 := hsphere_ne z hz; rw [hE₁_eq hz, hE₂_eq hz]
        dsimp only [E₃, Main, R_H]; rw [pow_succ]; field_simp; ring
    have hE12_c : ContinuousOn (fun z ↦ E₁ z + E₂ z) (sphere (0 : ℂ) r) := hE₁_cont.add hE₂_cont
    have hE123_c : ContinuousOn (fun z ↦ (E₁ z + E₂ z) + E₃ z) (sphere (0 : ℂ) r) :=
      hE12_c.add hE₃_cont
    rw [hsum_eq,
      circleIntegral.integral_add (hE123_c.circleIntegrable hr_pos.le)
        (hMain_cont.circleIntegrable hr_pos.le),
      circleIntegral.integral_add (hE12_c.circleIntegrable hr_pos.le)
        (hE₃_cont.circleIntegrable hr_pos.le),
      circleIntegral.integral_add (hE₁_cont.circleIntegrable hr_pos.le)
        (hE₂_cont.circleIntegrable hr_pos.le),
      hMain_zero, add_zero]
  have hsq : (Real.sqrt k / Real.log n) ^ 2 = (k : ℝ) / (Real.log n) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hk_pos.le]
  rw [pow_one] at hI1; rw [hsq] at hI2 hIg
  have hnorm_cpow : ∀ z : ℂ, ‖(n : ℂ) ^ (z - 1)‖ = (n : ℝ) ^ (z.re - 1) := fun z ↦ by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, sub_re, one_re]
  have hcb_r : (r : ℂ) ∈ closedBall (0 : ℂ) r :=
    mem_closedBall_zero_iff.mpr (by simp [Complex.norm_real, Real.norm_of_nonneg hr_pos.le])
  -- Bound E₁
  have hE₁_bd : ‖(1 / (2 * Real.pi * Complex.I)) * (∮ z in C((0 : ℂ), r), E₁ z)‖ ≤
      (2 * Cb * C1_1 / (2 * Real.pi)) * (M * (r + 1) ^ (Cb * r)) *
        poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) := by
    have hpt : ∀ z ∈ sphere (0 : ℂ) r, ‖E₁ z‖ ≤
        (Cb * (r + 1) ^ (Cb * r) * M / ((n : ℝ) * r)) *
          ‖(z - (r : ℂ)) ^ 1 * (n : ℂ) ^ (z - 1) / z ^ k‖ := fun z hz ↦ by
      have hz_n := hsphere_norm z hz
      have hH_lip : ‖H₁ z - H₁ (r : ℂ)‖ ≤ M * ‖z - (r : ℂ)‖ :=
        (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le (f := H₁)
          (fun w hw ↦ (hH1_ana w (mem_ball_zero_iff.mpr
            ((mem_closedBall_zero_iff.mp hw).trans_lt hr_lt_q))).differentiableAt)
          hH1_d1 hcb_r (mem_closedBall_zero_iff.mpr hz_n.le)
      have hpow_sub : (n : ℝ) ^ (z.re - 2) = (n : ℝ) ^ (z.re - 1) / (n : ℝ) := by
        rw [show z.re - 2 = (z.re - 1) - 1 by ring, Real.rpow_sub hn_pos, Real.rpow_one]
      dsimp only [E₁]
      rw [norm_div, norm_mul, norm_pow, pow_succ, hz_n, pow_one, norm_div, norm_mul, norm_pow,
        hz_n, hnorm_cpow]
      calc ‖genBinom n z - (n : ℂ) ^ (z - 1) / Complex.Gamma z‖ * ‖H₁ z - H₁ (r : ℂ)‖ / (r ^ k * r)
            ≤ (Cb * (r + 1) ^ (Cb * r) * (n : ℝ) ^ (z.re - 2)) * (M * ‖z - (r : ℂ)‖) /
                (r ^ k * r) := by gcongr; exact hCb z hz_n.le
        _ = (Cb * (r + 1) ^ (Cb * r) * M / ((n : ℝ) * r)) *
              (‖z - (r : ℂ)‖ * (n : ℝ) ^ (z.re - 1) / r ^ k) := by rw [hpow_sub]; ring
    have hcR : ContinuousOn (fun z : ℂ ↦ (Cb * (r + 1) ^ (Cb * r) * M / ((n : ℝ) * r)) *
        ‖(z - (r : ℂ)) ^ 1 * (n : ℂ) ^ (z - 1) / z ^ k‖) (sphere (0 : ℂ) r) :=
      continuousOn_const.mul ((((continuous_id.sub continuous_const).pow 1).continuousOn.mul
        hcpow_c.continuousOn).div (continuous_id.pow k).continuousOn
          fun z hz ↦ pow_ne_zero _ (hsphere_ne z hz)).norm
    have harc := circleArcIntegral_mono hr_pos (continuous_comp_circle hr_pos.le hE₁_cont.norm)
      (continuous_comp_circle hr_pos.le hcR) hpt
    rw [circleArcIntegral_const_mul] at harc
    have hfac : 1 / ((n : ℝ) * r) * (Real.sqrt k / Real.log n) ≤
        2 * ((k : ℝ) / (Real.log n) ^ 2) := by
      have hnr : (n : ℝ) * r * Real.log n = (n : ℝ) * ((k : ℝ) - 1) := by rw [hr_eq]; field_simp
      rw [show 1 / ((n : ℝ) * r) * (Real.sqrt k / Real.log n) =
          Real.sqrt k / ((n : ℝ) * ((k : ℝ) - 1)) by rw [← hnr]; ring,
        div_le_iff₀ (mul_pos hn_pos hk1_pos)]
      have hsqrt_le : Real.sqrt k ≤ (k : ℝ) :=
        (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hk_pos.le)
      have hlog2 := log_sq_le_two_mul (by omega : 1 ≤ n)
      calc Real.sqrt k ≤ (k : ℝ) := hsqrt_le
        _ ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
        _ = ((k : ℝ) / (Real.log n) ^ 2) * ((Real.log n) ^ 2 * ((k : ℝ) - 1)) := by field_simp
        _ ≤ ((k : ℝ) / (Real.log n) ^ 2) * ((2 * (n : ℝ)) * ((k : ℝ) - 1)) := by gcongr
        _ = 2 * ((k : ℝ) / (Real.log n) ^ 2) * ((n : ℝ) * ((k : ℝ) - 1)) := by ring
    rw [norm_mul, norm_inv_two_pi_I]
    calc 1 / (2 * Real.pi) * ‖∮ z in C((0 : ℂ), r), E₁ z‖
          ≤ 1 / (2 * Real.pi) * circleArcIntegral r (fun z ↦ ‖E₁ z‖) := by
            gcongr; exact norm_circleIntegral_le_circleArcIntegral hr_pos _
      _ ≤ 1 / (2 * Real.pi) * ((Cb * (r + 1) ^ (Cb * r) * M / ((n : ℝ) * r)) *
            (C1_1 * poissonProb (Real.log n) (k - 1) * (Real.sqrt k / Real.log n))) :=
          mul_le_mul_of_nonneg_left (harc.trans (mul_le_mul_of_nonneg_left hI1 (by positivity)))
            (by positivity)
      _ = (Cb * C1_1 / (2 * Real.pi)) * (M * (r + 1) ^ (Cb * r)) *
            poissonProb (Real.log n) (k - 1) *
            (1 / ((n : ℝ) * r) * (Real.sqrt k / Real.log n)) := by ring
      _ ≤ (Cb * C1_1 / (2 * Real.pi)) * (M * (r + 1) ^ (Cb * r)) *
            poissonProb (Real.log n) (k - 1) * (2 * ((k : ℝ) / (Real.log n) ^ 2)) := by gcongr
      _ = (2 * Cb * C1_1 / (2 * Real.pi)) * (M * (r + 1) ^ (Cb * r)) *
            poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) := by ring
  -- Bound E₂
  have hE₂_bd : ‖(1 / (2 * Real.pi * Complex.I)) * (∮ z in C((0 : ℂ), r), E₂ z)‖ ≤
      (Cg1 / (2 * Real.pi)) * (M * (r + 1) ^ (Cg2 * r)) *
        poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) := by
    have hpt : ∀ z ∈ sphere (0 : ℂ) r, ‖E₂ z‖ ≤
        M * ‖(z - (r : ℂ)) ^ 2 * (n : ℂ) ^ (z - 1) / (z ^ (k + 1) * Complex.Gamma z)‖ :=
      fun z hz ↦ by
        have htay :=
          taylor_rem_closedBall hr_pos.le hr_lt_q hM hH1_ana hH1_d2 (hsphere_norm z hz).le
        dsimp only [E₂]; rw [norm_mul]
        calc ‖(n : ℂ) ^ (z - 1) / (z ^ (k + 1) * Complex.Gamma z)‖ * ‖R_H z‖
              ≤ ‖(n : ℂ) ^ (z - 1) / (z ^ (k + 1) * Complex.Gamma z)‖ *
                  (M * ‖z - (r : ℂ)‖ ^ 2) := by gcongr
          _ = M * ‖(z - (r : ℂ)) ^ 2 * (n : ℂ) ^ (z - 1) /
                (z ^ (k + 1) * Complex.Gamma z)‖ := by
              simp only [norm_div, norm_mul, norm_pow]; ring
    have hcR : ContinuousOn (fun z : ℂ ↦
        M * ‖(z - (r : ℂ)) ^ 2 * (n : ℂ) ^ (z - 1) / (z ^ (k + 1) * Complex.Gamma z)‖)
        (sphere (0 : ℂ) r) := by
      have hc' : ContinuousOn (fun z : ℂ ↦
          M * ‖invZGamma z * ((z - (r : ℂ)) ^ 2 * (n : ℂ) ^ (z - 1) / z ^ k)‖)
          (sphere (0 : ℂ) r) :=
        continuousOn_const.mul (differentiable_invZGamma.continuous.continuousOn.mul
          ((((continuous_id.sub continuous_const).pow 2).continuousOn.mul hcpow_c.continuousOn).div
            (continuous_id.pow k).continuousOn fun z hz ↦ pow_ne_zero _ (hsphere_ne z hz))).norm
      refine hc'.congr fun z hz ↦ ?_
      have hz0 := hsphere_ne z hz; congr 2
      rw [div_mul_eq_div_div, div_eq_mul_inv _ (Complex.Gamma z),
        inv_Gamma_eq_mul_invZGamma, pow_succ z k]
      field_simp
    have harc := circleArcIntegral_mono hr_pos (continuous_comp_circle hr_pos.le hE₂_cont.norm)
      (continuous_comp_circle hr_pos.le hcR) hpt
    rw [circleArcIntegral_const_mul] at harc
    rw [norm_mul, norm_inv_two_pi_I]
    calc 1 / (2 * Real.pi) * ‖∮ z in C((0 : ℂ), r), E₂ z‖
          ≤ 1 / (2 * Real.pi) * circleArcIntegral r (fun z ↦ ‖E₂ z‖) := by
            gcongr; exact norm_circleIntegral_le_circleArcIntegral hr_pos _
      _ ≤ 1 / (2 * Real.pi) * (M * (Cg1 * poissonProb (Real.log n) (k - 1) *
            ((k : ℝ) / (Real.log n) ^ 2) * (r + 1) ^ (Cg2 * r))) :=
          mul_le_mul_of_nonneg_left (harc.trans (mul_le_mul_of_nonneg_left hIg hM)) (by positivity)
      _ = (Cg1 / (2 * Real.pi)) * (M * (r + 1) ^ (Cg2 * r)) *
            poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) := by ring
  -- Bound E₃
  have hE₃_bd : ‖(1 / (2 * Real.pi * Complex.I)) * (∮ z in C((0 : ℂ), r), E₃ z)‖ ≤
      (Cγ * C1_2 / (2 * Real.pi)) * (M * (r + 1) ^ (Cγ * r)) *
        poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) := by
    have hdH₁_le : ‖deriv H₁ (r : ℂ)‖ ≤ M := hH1_d1 (r : ℂ) hcb_r
    have hpt : ∀ z ∈ sphere (0 : ℂ) r, ‖E₃ z‖ ≤
        (M * Cγ * (r + 1) ^ (Cγ * r)) * ‖(z - (r : ℂ)) ^ 2 * (n : ℂ) ^ (z - 1) / z ^ k‖ :=
      fun z hz ↦ by
        have hG_lip : ‖invZGamma z - invZGamma (r : ℂ)‖ ≤
            Cγ * (r + 1) ^ (Cγ * r) * ‖z - (r : ℂ)‖ :=
          (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le (f := invZGamma)
            (fun w _ ↦ differentiable_invZGamma w)
            (fun w hw ↦ hCγ w (mem_closedBall_zero_iff.mp hw)) hcb_r
            (mem_closedBall_zero_iff.mpr (hsphere_norm z hz).le)
        dsimp only [E₃]; rw [norm_mul, norm_mul, norm_div, norm_mul]
        calc ‖deriv H₁ (r : ℂ)‖ * ‖invZGamma z - invZGamma (r : ℂ)‖ *
                (‖z - (r : ℂ)‖ * ‖(n : ℂ) ^ (z - 1)‖ / ‖z ^ k‖)
              ≤ M * (Cγ * (r + 1) ^ (Cγ * r) * ‖z - (r : ℂ)‖) *
                  (‖z - (r : ℂ)‖ * ‖(n : ℂ) ^ (z - 1)‖ / ‖z ^ k‖) := by gcongr
          _ = (M * Cγ * (r + 1) ^ (Cγ * r)) *
                ‖(z - (r : ℂ)) ^ 2 * (n : ℂ) ^ (z - 1) / z ^ k‖ := by
              simp only [norm_div, norm_mul, norm_pow]; ring
    have hcR : ContinuousOn (fun z : ℂ ↦ (M * Cγ * (r + 1) ^ (Cγ * r)) *
        ‖(z - (r : ℂ)) ^ 2 * (n : ℂ) ^ (z - 1) / z ^ k‖) (sphere (0 : ℂ) r) :=
      continuousOn_const.mul ((((continuous_id.sub continuous_const).pow 2).continuousOn.mul
        hcpow_c.continuousOn).div (continuous_id.pow k).continuousOn
          fun z hz ↦ pow_ne_zero _ (hsphere_ne z hz)).norm
    have harc := circleArcIntegral_mono hr_pos (continuous_comp_circle hr_pos.le hE₃_cont.norm)
      (continuous_comp_circle hr_pos.le hcR) hpt
    rw [circleArcIntegral_const_mul] at harc
    rw [norm_mul, norm_inv_two_pi_I]
    calc 1 / (2 * Real.pi) * ‖∮ z in C((0 : ℂ), r), E₃ z‖
          ≤ 1 / (2 * Real.pi) * circleArcIntegral r (fun z ↦ ‖E₃ z‖) := by
            gcongr; exact norm_circleIntegral_le_circleArcIntegral hr_pos _
      _ ≤ 1 / (2 * Real.pi) * ((M * Cγ * (r + 1) ^ (Cγ * r)) *
            (C1_2 * poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2))) :=
          mul_le_mul_of_nonneg_left (harc.trans (mul_le_mul_of_nonneg_left hI2 (by positivity)))
            (by positivity)
      _ = (Cγ * C1_2 / (2 * Real.pi)) * (M * (r + 1) ^ (Cγ * r)) *
            poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) := by ring
  -- Combine E₁, E₂, E₃
  rw [hdecomp, mul_add, mul_add]
  refine (norm_add_le (_ : ℂ) (_ : ℂ)).trans ?_
  refine (add_le_add (norm_add_le (_ : ℂ) (_ : ℂ)) le_rfl).trans ?_
  exact (add_le_add (add_le_add hE₁_bd hE₂_bd) hE₃_bd).trans_eq (by ring)

/-- **Theorem 1.3** (`thm:pointwise`, Elboim–Gorodetsky `arXiv:2008.05778`):
for any fixed $\delta \in (0, 1)$, there exists $C_\delta > 0$ such that for all finite fields
$\mathbb{F}_q$ with $q \ge (1 - \delta)^{-2}$, all integers $n \ge \max(2, 4(1-\delta)/\delta^2)$,
and all $1 \le k \le n$ with $r = (k - 1)/\log n \le q(1 - \delta)$,
$$\left|\mathbb{P}(\Omega(f_n) = k) - \mathbb{P}(K(\pi_n) = k)\, h_q(r)\right|
  \le C_\delta (r + 1)^{C_\delta r} \mathbb{P}(X = k - 1) \frac{k}{q (\log n)^2}.$$ -/
theorem theorem_pointwise {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C > 0, ∀ (Fq : Type*) [Field Fq] [Fintype Fq] (n k : ℕ),
      2 ≤ n → 1 ≤ k → k ≤ n →
      4 * (1 - δ) / δ ^ 2 ≤ (n : ℝ) →
      (1 - δ) ^ (-2 : ℝ) ≤ (Fintype.card Fq : ℝ) →
      let r : ℝ := ((k : ℝ) - 1) / Real.log n
      r ≤ (Fintype.card Fq : ℝ) * (1 - δ) →
        |probPolyPrimeFactors Fq n k - probPermCycleCount n k * hFunc Fq r| ≤
          C * (r + 1) ^ (C * r) * poissonProb (Real.log n) (k - 1) *
            ((k : ℝ) / ((Fintype.card Fq : ℝ) * (Real.log n) ^ 2)) := by
  obtain ⟨Cd, hCd_pos, hCd⟩ := lemma_deriv2 hδ0 hδ1
  obtain ⟨CI, hCI_pos, hCI⟩ := prop_I_integral
  obtain ⟨Cb, hCb_pos, hCb⟩ := lemma_binom_and_gamma
  obtain ⟨Cγ, hCγ_pos, hCγ⟩ := lemma_gamma
  obtain ⟨C1_1, hC1_1_pos, hC1_1⟩ := lemma_3integrals_one 1
  obtain ⟨C1_2, hC1_2_pos, hC1_2⟩ := lemma_3integrals_one 2
  obtain ⟨Cg2, hCg2_pos, hCg_all⟩ := lemma_3integrals_gamma
  obtain ⟨Cg1, hCg1_pos, hCg⟩ := hCg_all 2
  set E₀ : ℝ := Real.exp (Cd + 2)
  set α₀ : ℝ := (Cd + 2) / Real.log 2
  set K1 : ℝ := 6 * Cd * E₀ * CI / (2 * Real.pi) ^ 2
  set K2 : ℝ := 2 * Cb * Cd * E₀ * C1_1 / (2 * Real.pi)
  set K3 : ℝ := Cd * E₀ * Cg1 / (2 * Real.pi)
  set K4 : ℝ := Cd * E₀ * Cγ * C1_2 / (2 * Real.pi)
  set C_exp : ℝ := α₀ + max (max CI Cb) (max Cg2 Cγ)
  set C_final : ℝ := max (50 + K1 + K2 + K3 + K4) C_exp
  have hK_pos : 0 < K1 ∧ 0 < K2 ∧ 0 < K3 ∧ 0 < K4 :=
    ⟨by positivity, by positivity, by positivity, by positivity⟩
  refine ⟨C_final, lt_of_lt_of_le (by linarith : (0 : ℝ) < 50 + K1 + K2 + K3 + K4)
    (le_max_left _ _), fun Fq _ _ n k hn hk hkn hnδ hqδ ↦ ?_⟩
  intro r hrq
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set q : ℝ := (Fintype.card Fq : ℝ)
  have hq_ge2 : (2 : ℝ) ≤ q := by
    dsimp only [q]; exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := Fq))
  have hq_pos : 0 < q := by linarith
  have hpo_nn : 0 ≤ poissonProb (Real.log n) (k - 1) := by
    rw [poissonProb_log_eq (by omega : 1 ≤ n)]; positivity
  -- Case k = 1
  by_cases hk1 : k = 1
  · subst hk1
    have hr0 : r = 0 := by simp [r]
    rw [hr0]; simp only [zero_add, mul_zero, Real.rpow_zero, mul_one, Nat.sub_self, Nat.cast_one]
    have h50 : (50 : ℝ) ≤ C_final := (by linarith : (50 : ℝ) ≤ 50 + K1 + K2 + K3 + K4).trans
      (le_max_left _ _)
    exact (theorem_pointwise_k_eq_one Fq hn).trans (by gcongr)
  -- Case 1 < k
  have hk_gt : 1 < k := by omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_gt
  have hr_pos : 0 < r := div_pos (by linarith) hlog_pos
  set a : ℝ := 1 - δ
  have ha0 : 0 < a := sub_pos.mpr hδ1
  have ha1 : a < 1 := by linarith
  have hR_le : contourR n ≤ a ^ (-(1 / 2 : ℝ)) := contourR_le_of_delta hδ0 hδ1 hnδ
  set R₀ : ℝ := a ^ (-(3 / 4 : ℝ))
  have ha_half_lt : a ^ (-(1 / 2 : ℝ)) < R₀ :=
    Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 (by norm_num)
  have hR_lt_R₀ : contourR n < R₀ := hR_le.trans_lt ha_half_lt
  have hR₀_pos : 0 < R₀ := Real.rpow_pos_of_pos ha0 _
  have hR₀_lt_sqrtq : R₀ < Real.sqrt q := by
    have h1 : a ^ (-1 : ℝ) ≤ Real.sqrt q := by
      rw [← Real.sqrt_sq (Real.rpow_pos_of_pos ha0 (-1 : ℝ)).le]
      refine Real.sqrt_le_sqrt ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le,
        show (-1 : ℝ) * (2 : ℕ) = -2 by norm_num]
      exact hqδ
    exact (Real.rpow_lt_rpow_of_exponent_gt ha0 ha1 (by norm_num)).trans_le h1
  have ha_inv_half_ge1 : (1 : ℝ) ≤ a ^ (-(1 / 2 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha0 ha1.le (by norm_num)
  have hr_lt_q : r < q := hrq.trans_lt (by nlinarith)
  have hdomB : ∀ {u z : ℂ}, ‖u‖ < R₀ → ‖z‖ ≤ r → (u, z) ∈ domainB Fq := fun {u z} hu hz ↦ by
    rw [mem_domainB_iff]
    refine ⟨hu.trans hR₀_lt_sqrtq, ?_⟩
    rw [norm_mul]
    have ha14 : a ^ (1 / 4 : ℝ) < 1 := Real.rpow_lt_one ha0.le ha1 (by norm_num)
    have hmul : R₀ * (q * a) < q := by
      have heq : R₀ * (q * a) = q * a ^ (1 / 4 : ℝ) := by
        dsimp only [R₀]
        rw [show q * a = q * a ^ (1 : ℝ) by rw [Real.rpow_one],
          mul_comm (a ^ (-(3 / 4 : ℝ))), mul_assoc, ← Real.rpow_add ha0]; norm_num
      rw [heq]; nlinarith
    exact (mul_le_mul_of_nonneg_right hu.le (norm_nonneg z)).trans_lt
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hz.trans hrq) hR₀_pos.le) hmul)
  have hHu_diff : ∀ {z : ℂ}, ‖z‖ ≤ r →
      DifferentiableOn ℂ (fun u ↦ HFunc Fq u z) (ball (0 : ℂ) R₀) := fun {z} hz u hu ↦
    (analyticOnNhd_HFunc_left Fq u (hdomB (mem_ball_zero_iff.mp hu) hz))
      |>.differentiableAt.differentiableWithinAt
  have h1_lt_sqrtq : (1 : ℝ) < Real.sqrt q := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hH1_ana : AnalyticOnNhd ℂ (fun z ↦ HFunc Fq 1 z) (ball (0 : ℂ) q) := fun z hz ↦
    analyticOnNhd_HFunc_right Fq z (mem_domainB_iff.mpr ⟨by simpa using h1_lt_sqrtq, by
      simpa using mem_ball_zero_iff.mp hz⟩)
  -- Uniform derivative bound M from lemma_deriv2
  set M : ℝ := Cd * ((r ^ 2 + 1) / q) * Real.exp (Cd * r)
  have hM_pos : 0 < M := by positivity
  have hderiv_bound : ∀ {u₀ z₀ : ℂ}, ‖u₀‖ ≤ a ^ (-(1 / 2 : ℝ)) → ‖z₀‖ ≤ r →
      ‖deriv (fun u ↦ HFunc Fq u z₀) u₀‖ ≤ M ∧
      ‖deriv (fun z ↦ HFunc Fq u₀ z) z₀‖ ≤ M ∧
      ‖iteratedDeriv 2 (fun z ↦ HFunc Fq u₀ z) z₀‖ ≤ M := fun {u₀ z₀} hu₀ hz₀ ↦ by
    have hz₀_q : ‖z₀‖ ≤ (1 - δ) * q := hz₀.trans (by rw [mul_comm]; exact hrq)
    have hbd := hCd Fq u₀ z₀ hqδ hu₀ hz₀_q
    have hsq : ‖z₀‖ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg z₀, hr_pos]) hz₀
    have hexp_arg : Cd * ‖z₀‖ ^ 2 / q ≤ Cd * r := by
      rw [div_le_iff₀ hq_pos]
      have hr2q : r ^ 2 ≤ r * q := by nlinarith
      calc Cd * ‖z₀‖ ^ 2 ≤ Cd * r ^ 2 := mul_le_mul_of_nonneg_left hsq hCd_pos.le
        _ ≤ Cd * (r * q) := mul_le_mul_of_nonneg_left hr2q hCd_pos.le
        _ = Cd * r * q := by ring
    have hmono : Cd * ((‖z₀‖ ^ 2 + 1) / q) * Real.exp (Cd * ‖z₀‖ ^ 2 / q) ≤ M :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hq_pos.le) hCd_pos.le)
        (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
    exact ⟨hbd.1.trans hmono, hbd.2.1.trans hmono, hbd.2.2.trans hmono⟩
  -- Split difference into T₁ + T₂ via keyhole Cauchy formula
  have hsphere_ne : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 := fun z hz h0 ↦ by
    simp only [mem_sphere, dist_zero_right, h0, norm_zero] at hz; linarith
  have hsphere_norm : ∀ z ∈ sphere (0 : ℂ) r, ‖z‖ = r := fun z hz ↦ by
    simpa [mem_sphere, dist_zero_right] using hz
  set H₁ : ℂ → ℂ := fun z ↦ HFunc Fq 1 z
  set T₁ : ℂ → ℂ := fun z ↦
    ((1 / (2 * Real.pi * Complex.I)) * keyholeIntegral n (fun u ↦
      Complex.exp (-z * Complex.log (1 - u)) * (HFunc Fq u z - H₁ z) / u ^ (n + 1))) / z ^ (k + 1)
  set T₂ : ℂ → ℂ := fun z ↦ genBinom n z * (H₁ z - H₁ (r : ℂ)) / z ^ (k + 1)
  have hT₁_eq : ∀ z ∈ sphere (0 : ℂ) r,
      T₁ z = ((∑ m ∈ Finset.range (n + 1), (probPolyPrimeFactors Fq n m : ℂ) * z ^ m) -
        genBinom n z * H₁ z) / z ^ (k + 1) := fun z hz ↦ by
    have hksub := keyholeSet_subset_slitBall hn hR_lt_R₀
    have hexp_c : ContinuousOn (fun u ↦ Complex.exp (-z * Complex.log (1 - u)) / u ^ (n + 1))
        (keyholeSet n) :=
      ((differentiableOn_exp_neg_mul_log R₀ z).continuousOn.mono hksub).div
        (continuous_id.pow (n + 1)).continuousOn fun u hu ↦
          pow_ne_zero _ (keyholeSet_bounds hn hu).2.1
    have hH_c : ContinuousOn (fun u ↦ HFunc Fq u z) (keyholeSet n) :=
      (hHu_diff (hsphere_norm z hz).le).continuousOn.mono
        (hksub.trans fun _ hu ↦ mem_ball_zero_iff.mpr (mem_slitBall_iff.mp hu).1)
    have h1_c : ContinuousOn (fun u ↦
        Complex.exp (-z * Complex.log (1 - u)) * HFunc Fq u z / u ^ (n + 1)) (keyholeSet n) :=
      (hexp_c.mul hH_c).congr fun _ _ ↦ by dsimp only [Pi.mul_apply]; ring
    have h2_c : ContinuousOn (fun u ↦
        H₁ z * (Complex.exp (-z * Complex.log (1 - u)) / u ^ (n + 1))) (keyholeSet n) :=
      continuousOn_const.mul hexp_c
    have hkey_poly : (1 / (2 * Real.pi * Complex.I)) * keyholeIntegral n (fun u ↦
        Complex.exp (-z * Complex.log (1 - u)) * HFunc Fq u z / u ^ (n + 1)) =
        ∑ m ∈ Finset.range (n + 1), (probPolyPrimeFactors Fq n m : ℂ) * z ^ m := by
      have hdiff : DifferentiableOn ℂ
          (fun u ↦ Complex.exp (-z * Complex.log (1 - u)) * HFunc Fq u z) (slitBall R₀) :=
        (differentiableOn_exp_neg_mul_log R₀ z).mul ((hHu_diff (hsphere_norm z hz).le).mono
          fun _ hu ↦ mem_ball_zero_iff.mpr (mem_slitBall_iff.mp hu).1)
      rw [keyholeIntegral_div_pow_eq_iteratedDeriv hn hR_lt_R₀ hdiff, iteratedDeriv_polyGenFun_zero]
    have hkey_perm : (1 / (2 * Real.pi * Complex.I)) * keyholeIntegral n (fun u ↦
        Complex.exp (-z * Complex.log (1 - u)) / u ^ (n + 1)) = genBinom n z := by
      rw [keyholeIntegral_div_pow_eq_iteratedDeriv hn hR_lt_R₀
          (differentiableOn_exp_neg_mul_log R₀ z),
        iteratedDeriv_one_sub_cpow_zero]
    dsimp only [T₁]
    rw [show (fun u ↦ Complex.exp (-z * Complex.log (1 - u)) * (HFunc Fq u z - H₁ z) /
          u ^ (n + 1)) =
        fun u ↦ (Complex.exp (-z * Complex.log (1 - u)) * HFunc Fq u z / u ^ (n + 1)) -
          H₁ z * (Complex.exp (-z * Complex.log (1 - u)) / u ^ (n + 1)) by ext u; ring,
      keyholeIntegral_sub h1_c h2_c, keyholeIntegral_const_mul, mul_sub,
      mul_left_comm (1 / (2 * (Real.pi : ℂ) * Complex.I)) (H₁ z), hkey_poly, hkey_perm,
      mul_comm (H₁ z)]
  have hH₁_c : ContinuousOn H₁ (sphere (0 : ℂ) r) :=
    hH1_ana.continuousOn.mono fun z hz ↦
      mem_ball_zero_iff.mpr ((hsphere_norm z hz).le.trans_lt hr_lt_q)
  have hpoly_c : Continuous (fun z : ℂ ↦
      ∑ m ∈ Finset.range (n + 1), (probPolyPrimeFactors Fq n m : ℂ) * z ^ m) := by fun_prop
  have hT₁_cont : ContinuousOn T₁ (sphere (0 : ℂ) r) :=
    ContinuousOn.congr ((hpoly_c.continuousOn.sub
      ((continuous_genBinom n).continuousOn.mul hH₁_c)).div
      (continuous_id.pow (k + 1)).continuousOn fun z hz ↦ pow_ne_zero _ (hsphere_ne z hz)) hT₁_eq
  have hT₂_cont : ContinuousOn T₂ (sphere (0 : ℂ) r) :=
    ((continuous_genBinom n).continuousOn.mul (hH₁_c.sub continuousOn_const)).div
      (continuous_id.pow (k + 1)).continuousOn fun z hz ↦ pow_ne_zero _ (hsphere_ne z hz)
  have hdiff_split : (probPolyPrimeFactors Fq n k : ℂ) -
      (probPermCycleCount n k : ℂ) * (hFunc Fq r : ℂ) =
      (1 / (2 * Real.pi * Complex.I)) * (∮ z in C((0 : ℂ), r), T₁ z) +
      (1 / (2 * Real.pi * Complex.I)) * (∮ z in C((0 : ℂ), r), T₂ z) := by
    have hpoly_int : (probPolyPrimeFactors Fq n k : ℂ) =
        (1 / (2 * Real.pi * Complex.I)) * (∮ z in C((0 : ℂ), r),
          (∑ m ∈ Finset.range (n + 1),
            (probPolyPrimeFactors Fq n m : ℂ) * z ^ m) / z ^ (k + 1)) := by
      rw [circleIntegral_sum_mul_pow_div_pow hr_pos]; simp [hkn]
    have hperm_int : (probPermCycleCount n k : ℂ) * (hFunc Fq r : ℂ) =
        (1 / (2 * Real.pi * Complex.I)) * (∮ z in C((0 : ℂ), r),
          genBinom n z * H₁ (r : ℂ) / z ^ (k + 1)) := by
      rw [probPermCycleCount_eq_circleIntegral_genBinom hk hr_pos,
        ← HFunc_one_ofReal Fq (by rwa [abs_of_pos hr_pos])]
      change (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (∮ z in C((0 : ℂ), r), genBinom n z / z ^ (k + 1)) * H₁ (r : ℂ) = _
      rw [mul_assoc, mul_comm _ (H₁ (r : ℂ)), ← circleIntegral.integral_const_mul]
      congr 1; exact circleIntegral.integral_congr hr_pos.le fun _ _ ↦ by ring
    have hp_c : ContinuousOn (fun z : ℂ ↦
        (∑ m ∈ Finset.range (n + 1), (probPolyPrimeFactors Fq n m : ℂ) * z ^ m) / z ^ (k + 1))
        (sphere (0 : ℂ) r) :=
      hpoly_c.continuousOn.div (continuous_id.pow (k + 1)).continuousOn
        fun z hz ↦ pow_ne_zero _ (hsphere_ne z hz)
    have hq_c : ContinuousOn (fun z : ℂ ↦ genBinom n z * H₁ (r : ℂ) / z ^ (k + 1))
        (sphere (0 : ℂ) r) :=
      ((continuous_genBinom n).continuousOn.mul continuousOn_const).div
        (continuous_id.pow (k + 1)).continuousOn fun z hz ↦ pow_ne_zero _ (hsphere_ne z hz)
    rw [hpoly_int, hperm_int, ← mul_sub, ← mul_add,
      ← circleIntegral.integral_sub (hp_c.circleIntegrable hr_pos.le)
        (hq_c.circleIntegrable hr_pos.le),
      ← circleIntegral.integral_add (hT₁_cont.circleIntegrable hr_pos.le)
        (hT₂_cont.circleIntegrable hr_pos.le)]
    congr 1; refine circleIntegral.integral_congr hr_pos.le fun z hz ↦ ?_
    rw [hT₁_eq z hz]; dsimp only [T₂]; ring
  -- Apply the two main pieces
  have hlip_u : ∀ z ∈ sphere (0 : ℂ) r, ∀ u ∈ keyholeSet n,
      ‖HFunc Fq u z - H₁ z‖ ≤ M * ‖u - 1‖ := fun z hz u hu ↦
    (convex_closedBall (0 : ℂ) (a ^ (-(1 / 2 : ℝ)))).norm_image_sub_le_of_norm_deriv_le
      (f := fun w ↦ HFunc Fq w z)
      (fun w hw ↦ (hHu_diff (hsphere_norm z hz).le w (mem_ball_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp hw).trans_lt ha_half_lt))).differentiableAt
          (isOpen_ball.mem_nhds
            (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt ha_half_lt))))
      (fun w hw ↦ (hderiv_bound (mem_closedBall_zero_iff.mp hw) (hsphere_norm z hz).le).1)
      (mem_closedBall_zero_iff.mpr (by simpa using ha_inv_half_ge1))
      (mem_closedBall_zero_iff.mpr ((keyholeSet_bounds hn hu).1.trans hR_le))
  have hT₁_bd := bound_T1_piece hn hk_gt hR_lt_R₀ hM_pos.le hCI_pos.le
    (fun z hz ↦ hHu_diff (hsphere_norm z hz).le) hlip_u hT₁_cont (hCI n k hk_gt hkn)
  have hT₂_bd := bound_T2_piece hn hk_gt hkn (r := r) rfl hr_lt_q hM_pos.le hCb_pos hCγ_pos
    hC1_1_pos hH1_ana
    (fun w hw ↦ (hderiv_bound (by simpa using ha_inv_half_ge1) (mem_closedBall_zero_iff.mp hw)).2.1)
    (fun w hw ↦ (hderiv_bound (by simpa using ha_inv_half_ge1) (mem_closedBall_zero_iff.mp hw)).2.2)
    (fun z hz ↦ hCb r hr_pos z hz n (by omega))
    (fun w hw ↦ (hCγ r hr_pos.le w hw).2)
    (hC1_1 n k hk_gt hkn) (hC1_2 n k hk_gt hkn) (hCg n k hk_gt hkn)
  -- Absorb M * (r + 1)^(β * r) into (Cd * E₀ / q) * (r + 1)^(C_exp * r)
  have hM_cap : ∀ {β : ℝ}, β ≤ max (max CI Cb) (max Cg2 Cγ) →
      M * (r + 1) ^ (β * r) ≤ (Cd * E₀ / q) * (r + 1) ^ (C_exp * r) := fun {β} hβ ↦
    (M_mul_rpow_absorb hCd_pos hq_pos hr_pos).trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (mul_le_mul_of_nonneg_right (by dsimp only [C_exp, α₀]; linarith) hr_pos.le))
        (by positivity)
  have hM_CI := hM_cap ((le_max_left CI Cb).trans (le_max_left _ _))
  have hM_Cb := hM_cap ((le_max_right CI Cb).trans (le_max_left _ _))
  have hM_Cg := hM_cap ((le_max_left Cg2 Cγ).trans (le_max_right _ _))
  have hM_Cγ := hM_cap ((le_max_right Cg2 Cγ).trans (le_max_right _ _))
  have hnorm_eq : |probPolyPrimeFactors Fq n k - probPermCycleCount n k * hFunc Fq r| =
      ‖(probPolyPrimeFactors Fq n k : ℂ) - (probPermCycleCount n k : ℂ) * (hFunc Fq r : ℂ)‖ := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hdiff_split]
  have hcoeff_sum : (6 * CI / (2 * Real.pi) ^ 2) * (M * (r + 1) ^ (CI * r)) +
      ((2 * Cb * C1_1 / (2 * Real.pi)) * (M * (r + 1) ^ (Cb * r)) +
        (Cg1 / (2 * Real.pi)) * (M * (r + 1) ^ (Cg2 * r)) +
        (Cγ * C1_2 / (2 * Real.pi)) * (M * (r + 1) ^ (Cγ * r))) ≤
      C_final * (r + 1) ^ (C_final * r) / q := by
    have hK_le : K1 + K2 + K3 + K4 ≤ C_final :=
      (by linarith : K1 + K2 + K3 + K4 ≤ 50 + K1 + K2 + K3 + K4).trans (le_max_left _ _)
    have hrpow_final : (r + 1) ^ (C_exp * r) ≤ (r + 1) ^ (C_final * r) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hr_pos.le)
    calc (6 * CI / (2 * Real.pi) ^ 2) * (M * (r + 1) ^ (CI * r)) +
          ((2 * Cb * C1_1 / (2 * Real.pi)) * (M * (r + 1) ^ (Cb * r)) +
            (Cg1 / (2 * Real.pi)) * (M * (r + 1) ^ (Cg2 * r)) +
            (Cγ * C1_2 / (2 * Real.pi)) * (M * (r + 1) ^ (Cγ * r)))
          ≤ (6 * CI / (2 * Real.pi) ^ 2) * ((Cd * E₀ / q) * (r + 1) ^ (C_exp * r)) +
            ((2 * Cb * C1_1 / (2 * Real.pi)) * ((Cd * E₀ / q) * (r + 1) ^ (C_exp * r)) +
              (Cg1 / (2 * Real.pi)) * ((Cd * E₀ / q) * (r + 1) ^ (C_exp * r)) +
              (Cγ * C1_2 / (2 * Real.pi)) * ((Cd * E₀ / q) * (r + 1) ^ (C_exp * r))) := by gcongr
      _ = (K1 + K2 + K3 + K4) * (r + 1) ^ (C_exp * r) / q := by
          dsimp only [K1, K2, K3, K4]; ring
      _ ≤ C_final * (r + 1) ^ (C_final * r) / q := by gcongr
  calc ‖(1 / (2 * Real.pi * Complex.I)) * (∮ z in C((0 : ℂ), r), T₁ z) +
          (1 / (2 * Real.pi * Complex.I)) * (∮ z in C((0 : ℂ), r), T₂ z)‖
        ≤ ‖(1 / (2 * Real.pi * Complex.I)) * (∮ z in C((0 : ℂ), r), T₁ z)‖ +
          ‖(1 / (2 * Real.pi * Complex.I)) * (∮ z in C((0 : ℂ), r), T₂ z)‖ := norm_add_le _ _
    _ ≤ ((6 * CI / (2 * Real.pi) ^ 2) * (M * (r + 1) ^ (CI * r)) +
          ((2 * Cb * C1_1 / (2 * Real.pi)) * (M * (r + 1) ^ (Cb * r)) +
            (Cg1 / (2 * Real.pi)) * (M * (r + 1) ^ (Cg2 * r)) +
            (Cγ * C1_2 / (2 * Real.pi)) * (M * (r + 1) ^ (Cγ * r)))) *
          poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) := by
        linarith [hT₁_bd, hT₂_bd]
    _ ≤ (C_final * (r + 1) ^ (C_final * r) / q) *
          poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) := by gcongr
    _ = C_final * (r + 1) ^ (C_final * r) * poissonProb (Real.log n) (k - 1) *
          ((k : ℝ) / (q * (Real.log n) ^ 2)) := by ring

/-! ### Section 3: Proof of Corollary 1.1 (`cor:pointwise`, Section 4) -/

private lemma exists_uniform_small_n.{u} (N : ℕ) :
    ∃ C > 0, ∀ (Fq : Type u) [Field Fq] [Fintype Fq] (n k : ℕ),
      2 ≤ n → n < N → 1 ≤ k → k ≤ n →
        |probPolyPrimeFactors Fq n k - probPermCycleCount n k| / probPermCycleCount n k ≤
          C / (Fintype.card Fq : ℝ) := by
  induction N with
  | zero => exact ⟨1, one_pos, fun _ _ _ _ _ _ hlt ↦ by omega⟩
  | succ m ih =>
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := ih
    by_cases hm2 : m < 2
    · exact ⟨C₁, hC₁_pos, fun Fq _ _ n k hn hlt hk hkn ↦ hC₁ Fq n k hn (by omega) hk hkn⟩
    · obtain ⟨Cm, hCm_pos, hCm⟩ := probPolyPrimeFactors_sub_probPermCycleCount_le_div_q.{u} m
      have hne : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      set pm : ℝ := (Finset.Icc 1 m).inf' hne (fun k ↦ probPermCycleCount m k)
      have hpm_pos : 0 < pm := by
        rw [Finset.lt_inf'_iff]; intro k hk
        exact probPermCycleCount_pos (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      refine ⟨max C₁ (Cm / pm), lt_of_lt_of_le hC₁_pos (le_max_left _ _),
        fun Fq _ _ n k hn hlt hk hkn ↦ ?_⟩
      have hq_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by
        have h := Fintype.one_lt_card (α := Fq); positivity
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
      · exact (hC₁ Fq n k hn hlt' hk hkn).trans
          (div_le_div_of_nonneg_right (le_max_left _ _) hq_pos.le)
      · have hden : pm ≤ probPermCycleCount n k :=
          Finset.inf'_le (fun j ↦ probPermCycleCount n j) (Finset.mem_Icc.mpr ⟨hk, hkn⟩)
        calc |probPolyPrimeFactors Fq n k - probPermCycleCount n k| / probPermCycleCount n k
              ≤ (Cm / (Fintype.card Fq : ℝ)) / pm :=
              div_le_div₀ (by positivity) (hCm Fq k) hpm_pos hden
          _ = (Cm / pm) / (Fintype.card Fq : ℝ) := by ring
          _ ≤ max C₁ (Cm / pm) / (Fintype.card Fq : ℝ) :=
              div_le_div_of_nonneg_right (le_max_right _ _) hq_pos.le

/-- **Corollary 1.1** (`cor:pointwise`, Elboim–Gorodetsky `arXiv:2008.05778`):
there exists an absolute constant $C > 0$ such that for all finite fields $\mathbb{F}_q$ and
all integers $n \ge 2$, $1 \le k \le n$ with $r = (k - 1)/\log n \le 3/2$,
$$\left|\frac{\mathbb{P}(\Omega(f_n) = k)}{\mathbb{P}(K(\pi_n) = k)} - h_q(r)\right|
  \le \frac{C k}{q (\log n)^2}.$$ -/
theorem corollary_pointwise.{u} :
    ∃ C > 0, ∀ (Fq : Type u) [Field Fq] [Fintype Fq] (n k : ℕ),
      2 ≤ n → 1 ≤ k → k ≤ n →
      let r : ℝ := ((k : ℝ) - 1) / Real.log n
      r ≤ 3 / 2 →
        |probPolyPrimeFactors Fq n k / probPermCycleCount n k - hFunc Fq r| ≤
          C * (k : ℝ) / ((Fintype.card Fq : ℝ) * (Real.log n) ^ 2) := by
  have hδ0 : (0 : ℝ) < 1 / 5 := by norm_num
  have hδ1 : (1 / 5 : ℝ) < 1 := by norm_num
  obtain ⟨Ct, hCt_pos, hCt⟩ := theorem_pointwise.{u} hδ0 hδ1
  obtain ⟨c₁, hc₁_pos, _, _, hequiv⟩ := probPermCycleCount_equiv_poissonProb
  obtain ⟨Cd, hCd_pos, hCd⟩ := lemma_deriv2.{u} hδ0 hδ1
  obtain ⟨C_fin, hC_fin_pos, hC_fin⟩ := exists_uniform_small_n.{u} 100
  set C_large : ℝ := Ct * (5 / 2 : ℝ) ^ (Ct * (3 / 2)) * c₁⁻¹
  have hC_large_pos : 0 < C_large := by positivity
  set C_h : ℝ := Cd * (13 / 4) * Real.exp (Cd * (9 / 8)) * (3 / 2)
  set C_small : ℝ := (C_fin + C_h) * (Real.log 100) ^ 2
  refine ⟨max C_large C_small, lt_of_lt_of_le hC_large_pos (le_max_left _ _),
    fun Fq _ _ n k hn hk hkn ↦ ?_⟩
  intro r hr
  set q : ℝ := (Fintype.card Fq : ℝ)
  have hq_ge2 : (2 : ℝ) ≤ q := by
    have h := Fintype.one_lt_card (α := Fq)
    dsimp only [q]; exact_mod_cast (by omega : 2 ≤ Fintype.card Fq)
  have hq_pos : 0 < q := by linarith
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hk1_le : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr_nn : 0 ≤ r := div_nonneg (by linarith) hlog_pos.le
  have hp_pos : 0 < probPermCycleCount n k := probPermCycleCount_pos hk hkn
  have hqδ : (1 - (1 / 5 : ℝ)) ^ (-2 : ℝ) ≤ q := by
    have hval : (1 - (1 / 5 : ℝ)) ^ (-2 : ℝ) = 25 / 16 := by
      rw [show (1 - (1 / 5 : ℝ)) = (4 / 5 : ℝ) by norm_num,
        show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
    linarith
  by_cases hn100 : 100 ≤ n
  · have hnδ : 4 * (1 - (1 / 5 : ℝ)) / (1 / 5 : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
      linarith
    have hthm := hCt Fq n k hn hk hkn hnδ hqδ (by linarith)
    have hpo_le : poissonProb (Real.log n) (k - 1) ≤ c₁⁻¹ * probPermCycleCount n k := by
      rw [← div_eq_inv_mul, le_div_iff₀' hc₁_pos]; exact (hequiv n k hn hk hkn hr).1
    have hrpow_le : (r + 1) ^ (Ct * r) ≤ (5 / 2 : ℝ) ^ (Ct * (3 / 2)) :=
      (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    have hdiv_eq : |probPolyPrimeFactors Fq n k / probPermCycleCount n k - hFunc Fq r| =
        |probPolyPrimeFactors Fq n k - probPermCycleCount n k * hFunc Fq r| /
          probPermCycleCount n k := by
      rw [div_sub' hp_pos.ne', abs_div, abs_of_pos hp_pos]
    rw [hdiv_eq, div_le_iff₀ hp_pos]
    calc |probPolyPrimeFactors Fq n k - probPermCycleCount n k * hFunc Fq r|
          ≤ Ct * (r + 1) ^ (Ct * r) * poissonProb (Real.log n) (k - 1) *
              ((k : ℝ) / (q * (Real.log n) ^ 2)) := hthm
      _ ≤ Ct * (5 / 2 : ℝ) ^ (Ct * (3 / 2)) * (c₁⁻¹ * probPermCycleCount n k) *
            ((k : ℝ) / (q * (Real.log n) ^ 2)) := by
          gcongr; rw [poissonProb_log_eq (by omega : 1 ≤ n)]; positivity
      _ = C_large * (k : ℝ) / (q * (Real.log n) ^ 2) * probPermCycleCount n k := by
          dsimp only [C_large]; ring
      _ ≤ max C_large C_small * (k : ℝ) / (q * (Real.log n) ^ 2) * probPermCycleCount n k := by
          gcongr; exact le_max_left _ _
  · have hterm1 : |probPolyPrimeFactors Fq n k - probPermCycleCount n k| /
        probPermCycleCount n k ≤ C_fin / q := hC_fin Fq n k hn (by omega) hk hkn
    have hterm2 : |hFunc Fq r - 1| ≤ C_h / q := by
      have h1_lt_sqrtq : (1 : ℝ) < Real.sqrt q := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
      have hH1_ana : AnalyticOnNhd ℂ (fun z ↦ HFunc Fq 1 z) (ball (0 : ℂ) q) := fun z hz ↦
        analyticOnNhd_HFunc_right Fq z (mem_domainB_iff.mpr ⟨by simpa using h1_lt_sqrtq, by
          simpa using mem_ball_zero_iff.mp hz⟩)
      have h1_le : (1 : ℝ) ≤ (1 - (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (by norm_num)
      have h1_mem : (1 : ℂ) ∈ closedBall (0 : ℂ) (3 / 2 : ℝ) := by
        rw [mem_closedBall_zero_iff, norm_one]; norm_num
      have hr_mem : (r : ℂ) ∈ closedBall (0 : ℂ) (3 / 2 : ℝ) := by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr_nn]; exact hr
      have hmvt := (convex_closedBall (0 : ℂ) (3 / 2 : ℝ)).norm_image_sub_le_of_norm_deriv_le
        (f := fun z ↦ HFunc Fq 1 z)
        (fun w hw ↦ (hH1_ana w (mem_ball_zero_iff.mpr
          ((mem_closedBall_zero_iff.mp hw).trans_lt (by linarith)))).differentiableAt)
        (fun w hw ↦ by
          have hw_le : ‖w‖ ≤ 3 / 2 := mem_closedBall_zero_iff.mp hw
          have hbd := (hCd Fq 1 w hqδ (by simpa using h1_le) (by linarith)).2.1
          have hsq : ‖w‖ ^ 2 ≤ 9 / 4 := by nlinarith [norm_nonneg w]
          have harg : Cd * ‖w‖ ^ 2 / q ≤ Cd * (9 / 8) := by
            rw [div_le_iff₀ hq_pos]; nlinarith
          calc ‖deriv (fun z ↦ HFunc Fq 1 z) w‖
                ≤ Cd * ((‖w‖ ^ 2 + 1) / q) * Real.exp (Cd * ‖w‖ ^ 2 / q) := hbd
            _ ≤ Cd * ((9 / 4 + 1) / q) * Real.exp (Cd * (9 / 8)) := by gcongr
            _ = (Cd * (13 / 4) * Real.exp (Cd * (9 / 8))) / q := by ring)
        h1_mem hr_mem
      have hH_r : HFunc Fq 1 (r : ℂ) = (hFunc Fq r : ℂ) :=
        HFunc_one_ofReal Fq (by rw [abs_of_nonneg hr_nn]; linarith)
      have hH_1 : HFunc Fq 1 (1 : ℂ) = (1 : ℂ) := by
        simpa [hFunc_one] using HFunc_one_ofReal Fq (x := 1) (by rw [abs_one]; linarith)
      rw [hH_r, hH_1, show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_sub,
        ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have hr1_le : |r - 1| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |hFunc Fq r - 1| ≤ Cd * (13 / 4) * Real.exp (Cd * (9 / 8)) / q * |r - 1| := hmvt
        _ ≤ Cd * (13 / 4) * Real.exp (Cd * (9 / 8)) / q * (3 / 2) := by gcongr
        _ = C_h / q := by dsimp only [C_h]; ring
    have hsplit : |probPolyPrimeFactors Fq n k / probPermCycleCount n k - hFunc Fq r| ≤
        |probPolyPrimeFactors Fq n k - probPermCycleCount n k| / probPermCycleCount n k +
          |hFunc Fq r - 1| := by
      rw [show probPolyPrimeFactors Fq n k / probPermCycleCount n k - hFunc Fq r =
          (probPolyPrimeFactors Fq n k - probPermCycleCount n k) / probPermCycleCount n k -
            (hFunc Fq r - 1) by field_simp; ring]
      exact (abs_sub _ _).trans_eq (by rw [abs_div, abs_of_pos hp_pos])
    have hlog_le : Real.log n ≤ Real.log 100 :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ 100))
    have hscale : 1 / q ≤ (Real.log 100) ^ 2 * (k : ℝ) / (q * (Real.log n) ^ 2) := by
      rw [div_le_div_iff₀ hq_pos (by positivity)]
      calc 1 * (q * (Real.log n) ^ 2) = q * (Real.log n) ^ 2 := one_mul _
        _ ≤ q * (Real.log 100) ^ 2 := by gcongr
        _ = (Real.log 100) ^ 2 * 1 * q := by ring
        _ ≤ (Real.log 100) ^ 2 * (k : ℝ) * q := by gcongr
    have hC_h_nn : 0 ≤ C_h := by positivity
    calc |probPolyPrimeFactors Fq n k / probPermCycleCount n k - hFunc Fq r|
          ≤ C_fin / q + C_h / q := hsplit.trans (add_le_add hterm1 hterm2)
      _ = (C_fin + C_h) * (1 / q) := by ring
      _ ≤ (C_fin + C_h) * ((Real.log 100) ^ 2 * (k : ℝ) / (q * (Real.log n) ^ 2)) :=
          mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = C_small * (k : ℝ) / (q * (Real.log n) ^ 2) := by dsimp only [C_small]; ring
      _ ≤ max C_large C_small * (k : ℝ) / (q * (Real.log n) ^ 2) := by
          gcongr; exact le_max_right _ _

end Papers.arxiv_2008_05778

end
