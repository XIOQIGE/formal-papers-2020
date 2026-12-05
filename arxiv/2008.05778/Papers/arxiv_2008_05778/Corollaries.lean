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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2008_05778.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2008_05778.Combinatorics
import Papers.arxiv_2008_05778.GeneratingFunctions
import Papers.arxiv_2008_05778.MainTheorem
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Total Variation Distance Corollary (Section 5)

This module formalizes Section 5 (`cor:tv`) of Elboim and Gorodetsky (`arXiv:2008.05778`):

* `corollary_tv`: **Corollary 1.2** (`cor:tv`), matching two-sided bounds
  $d_{\mathrm{TV}}(\mu_{K,n}, \mu_{\Omega,n}) \asymp \frac{1}{q \sqrt{\log n}}$ uniformly for all
  finite fields $\mathbb{F}_q$ and all $n \ge 2$.
* `corollary_tv_measure`: equivalent form stated directly via Mathlib's `MeasureTheory.tvDist`.
* `exists_main_theorem_witness`: explicit joint non-vacuity witness on
  $\mathbb{F}_2 = \mathrm{ZMod}\,2$ with $n = 100$, $k = 5$, and $\delta = 1/5$.
-/

public section

namespace Papers.arxiv_2008_05778

open scoped BigOperators
open Metric Set

/-! ### Elementary auxiliary estimates -/

private lemma card_fq_ge_two (Fq : Type*) [Field Fq] [Fintype Fq] :
    (2 : ℝ) ≤ (Fintype.card Fq : ℝ) := by
  exact_mod_cast Fintype.one_lt_card (α := Fq)

private lemma delta_one_fifth_q_bound (Fq : Type*) [Field Fq] [Fintype Fq] :
    (1 - (1 / 5 : ℝ)) ^ (-2 : ℝ) ≤ (Fintype.card Fq : ℝ) := by
  have hval : (1 - (1 / 5 : ℝ)) ^ (-2 : ℝ) = 25 / 16 := by
    rw [show (1 - (1 / 5 : ℝ)) = (4 / 5 : ℝ) by norm_num,
      show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  linarith [card_fq_ge_two Fq]

private lemma delta_one_fifth_n_bound {n : ℕ} (hn : 100 ≤ n) :
    4 * (1 - (1 / 5 : ℝ)) / (1 / 5 : ℝ) ^ 2 ≤ (n : ℝ) := by
  have h100 : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma sqrt_q_le_four_fifths_q (Fq : Type*) [Field Fq] [Fintype Fq] :
    Real.sqrt (Fintype.card Fq) ≤ (Fintype.card Fq : ℝ) * (1 - (1 / 5 : ℝ)) := by
  have hq : (2 : ℝ) ≤ (Fintype.card Fq : ℝ) := card_fq_ge_two Fq
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

private lemma rpow_neg_le_div_sqrt_log {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (-c) ≤ (1 / c + 1) / Real.sqrt (Real.log n) := by
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hsqrt_le : Real.sqrt (Real.log n) ≤ Real.log n + 1 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hexp_ge : c * Real.log n ≤ (n : ℝ) ^ c := by
    rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n) c]
    linarith [Real.add_one_le_exp (c * Real.log n)]
  have hlog_le : Real.log n ≤ (1 / c) * (n : ℝ) ^ c := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀' hc]
    exact hexp_ge
  have hone_le : (1 : ℝ) ≤ (n : ℝ) ^ c := Real.one_le_rpow (by linarith) hc.le
  have hcomb : Real.sqrt (Real.log n) ≤ (1 / c + 1) * (n : ℝ) ^ c := by linarith
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hlog_pos)]
  calc
    (n : ℝ) ^ (-c) * Real.sqrt (Real.log n)
        ≤ (n : ℝ) ^ (-c) * ((1 / c + 1) * (n : ℝ) ^ c) :=
          mul_le_mul_of_nonneg_left hcomb (Real.rpow_nonneg hn_pos.le _)
    _ = (1 / c + 1) * ((n : ℝ) ^ (-c) * (n : ℝ) ^ c) := by ring
    _ = 1 / c + 1 := by
          rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]

private lemma log_one_sub_le_neg_sub_half_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log (1 - t) + t + t ^ 2 / 2 ≤ 0 := by
  let f : ℝ → ℝ := fun s ↦ Real.log (1 - s) + s + s ^ 2 / 2
  have hderiv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt f (-(s ^ 2) / (1 - s)) s := fun s hs ↦ by
    have h1s : 1 - s ≠ 0 := by linarith [hs.2, ht1]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - s)) s := h1.log h1s
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s := by
      have h := (hasDerivAt_pow 2 s).div_const (2 : ℝ)
      simpa [pow_one] using h
    have hsum := (hlog.fun_add (hasDerivAt_id' s)).fun_add hsq
    refine hsum.congr_deriv ?_
    field_simp [h1s]
    ring
  have hanti : AntitoneOn f (Icc (0 : ℝ) t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hsm := interior_subset hs
        rw [(hderiv s hsm).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg s))
          (by linarith [hsm.2, ht1]))
  have hle := hanti ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simpa [f] using hle

private lemma poisson_rate_antitone :
    AntitoneOn (fun u : ℝ ↦ u * (1 - Real.log u) - 1) (Ici (1 : ℝ)) := by
  let g : ℝ → ℝ := fun u ↦ u * (1 - Real.log u) - 1
  have hderiv : ∀ u ∈ Ici (1 : ℝ), HasDerivAt g (-Real.log u) u := fun u hu ↦ by
    have hu_pos : 0 < u := lt_of_lt_of_le one_pos hu
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - Real.log x) (-u⁻¹) u := by
      simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (Real.hasDerivAt_log hu_pos.ne')
    have hmul := (hasDerivAt_id' u).fun_mul h1
    have hsub := hmul.sub_const (1 : ℝ)
    refine hsub.congr_deriv ?_
    field_simp [hu_pos.ne']
    ring
  exact antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      have hum := interior_subset hu
      rw [(hderiv u hum).deriv]
      exact neg_nonpos.mpr (Real.log_nonneg hum))

private lemma poisson_rate_bound {j : ℕ} {lam : ℝ} (hj : 3 ≤ j) (hlam : 10 ≤ lam) :
    let u : ℝ := (j : ℝ) / 2 - 1 / lam
    u * (1 - Real.log u) - 1 ≤
      -(1 / 20000 : ℝ) * ((j : ℝ) * Real.log ((j : ℝ) + 1)) - (1 / 20000 : ℝ) := by
  intro u
  have hj_real : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hlam_pos : 0 < lam := by linarith
  have hinv_le : 1 / lam ≤ 1 / 10 := by
    rw [one_div_le_one_div hlam_pos (by norm_num : (0 : ℝ) < 10)]
    exact hlam
  have hu_ge_j : (7 / 15 : ℝ) * (j : ℝ) ≤ u := by dsimp only [u]; linarith
  have hu_ge_75 : (7 / 5 : ℝ) ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  by_cases hu10 : u < 10
  · have hlog75 : (16 / 49 : ℝ) ≤ Real.log (7 / 5 : ℝ) := by
      have h := log_one_sub_le_neg_sub_half_sq (t := 2 / 7) (by norm_num) (by norm_num)
      rw [show (1 - (2 / 7 : ℝ)) = (5 / 7 : ℝ) by norm_num] at h
      have hinv : Real.log (7 / 5 : ℝ) = -Real.log (5 / 7 : ℝ) := by
        rw [← Real.log_inv]; norm_num
      linarith
    have hg75 : (7 / 5 : ℝ) * (1 - Real.log (7 / 5 : ℝ)) - 1 ≤ -(2 / 35 : ℝ) := by linarith
    have hgu : u * (1 - Real.log u) - 1 ≤ -(2 / 35 : ℝ) :=
      (poisson_rate_antitone (by norm_num : (1 : ℝ) ≤ 7 / 5) (by linarith : (1 : ℝ) ≤ u)
        hu_ge_75).trans hg75
    have hj_lt : (j : ℝ) < 22 := by linarith
    have hlog_le : Real.log ((j : ℝ) + 1) ≤ (j : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < (j : ℝ) + 1)]
    have hprod_le : (j : ℝ) * Real.log ((j : ℝ) + 1) ≤ 484 := by nlinarith
    linarith
  · have hu_ge10 : 10 ≤ u := not_lt.mp hu10
    have hexp2_lt : Real.exp 2 < 10 := by
      have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have hlog_u_ge2 : 2 ≤ Real.log u := by
      rw [show (2 : ℝ) = Real.log (Real.exp 2) from (Real.log_exp 2).symm]
      exact Real.log_le_log (Real.exp_pos 2) (by linarith)
    have hj1_le_3u : (j : ℝ) + 1 ≤ 3 * u := by linarith
    have hlog_j1 : Real.log ((j : ℝ) + 1) ≤ 2 * Real.log u := by
      have h1 : Real.log ((j : ℝ) + 1) ≤ Real.log (3 * u) :=
        Real.log_le_log (by linarith) hj1_le_3u
      have h3_le : Real.log 3 ≤ Real.log u := Real.log_le_log (by norm_num) (by linarith)
      rw [Real.log_mul (by norm_num) hu_pos.ne'] at h1
      linarith
    have hjlog_le : (j : ℝ) * Real.log ((j : ℝ) + 1) ≤ 5 * (u * Real.log u) := by
      have hlog_nn : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg (by linarith)
      have h1 : (j : ℝ) * Real.log ((j : ℝ) + 1) ≤ (15 / 7 : ℝ) * u * (2 * Real.log u) :=
        mul_le_mul (by linarith) hlog_j1 hlog_nn (by positivity)
      nlinarith [mul_nonneg hu_pos.le (by linarith : 0 ≤ Real.log u)]
    have hgu : u * (1 - Real.log u) - 1 ≤ -(1 / 2 : ℝ) * (u * Real.log u) - 1 := by
      nlinarith
    have hlog_nn : 0 ≤ (j : ℝ) * Real.log ((j : ℝ) + 1) :=
      mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
    nlinarith

/-! ### Small-$n$ upper and lower bounds -/

private lemma exists_tv_upper_small_n.{u} (N : ℕ) :
    ∃ C > 0, ∀ (Fq : Type u) [Field Fq] [Fintype Fq] (n : ℕ), 2 ≤ n → n < N →
      tvDistCyclePrime Fq n ≤ C / ((Fintype.card Fq : ℝ) * Real.sqrt (Real.log n)) := by
  induction N with
  | zero => exact ⟨1, one_pos, fun _ _ _ _ _ hlt ↦ by omega⟩
  | succ m ih =>
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := ih
    by_cases hm2 : m < 2
    · exact ⟨C₁, hC₁_pos, fun Fq _ _ n hn hlt ↦ hC₁ Fq n hn (by omega)⟩
    · obtain ⟨Cm, hCm_pos, hCm⟩ := tvDistCyclePrime_le_div_q.{u} m
      have hlogm : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      set Bm : ℝ := Cm * Real.sqrt (Real.log m)
      refine ⟨max C₁ Bm, lt_of_lt_of_le hC₁_pos (le_max_left _ _), fun Fq _ _ n hn hlt ↦ ?_⟩
      have hq_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by linarith [card_fq_ge_two Fq]
      have hsqrt_pos : 0 < Real.sqrt (Real.log n) :=
        Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
      · exact (hC₁ Fq n hn hlt').trans
          (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      · calc
          tvDistCyclePrime Fq n ≤ Cm / (Fintype.card Fq : ℝ) := hCm Fq
          _ = Bm / ((Fintype.card Fq : ℝ) * Real.sqrt (Real.log n)) := by
                dsimp only [Bm]; field_simp [hq_pos.ne', hsqrt_pos.ne']
          _ ≤ max C₁ Bm / ((Fintype.card Fq : ℝ) * Real.sqrt (Real.log n)) :=
                div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma exists_tv_lower_small_n.{u} (N : ℕ) :
    ∃ c > 0, ∀ (Fq : Type u) [Field Fq] [Fintype Fq] (n : ℕ), 2 ≤ n → n < N →
      c / ((Fintype.card Fq : ℝ) * Real.sqrt (Real.log n)) ≤ tvDistCyclePrime Fq n := by
  induction N with
  | zero => exact ⟨1, one_pos, fun _ _ _ _ _ hlt ↦ by omega⟩
  | succ m ih =>
    obtain ⟨c₁, hc₁_pos, hc₁⟩ := ih
    by_cases hm2 : m < 2
    · exact ⟨c₁, hc₁_pos, fun Fq _ _ n hn hlt ↦ hc₁ Fq n hn (by omega)⟩
    · have hlogm : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      have hch_pos : (0 : ℝ) < (m.choose 2 : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega : 2 ≤ m))
      set bm : ℝ := (m.choose 2 : ℝ) * Real.sqrt (Real.log m) / (2 * (m.factorial : ℝ))
      have hbm_pos : 0 < bm := by
        have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
        dsimp only [bm]; positivity
      refine ⟨min c₁ bm, lt_min hc₁_pos hbm_pos, fun Fq _ _ n hn hlt ↦ ?_⟩
      have hq_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by linarith [card_fq_ge_two Fq]
      have hsqrt_pos : 0 < Real.sqrt (Real.log n) :=
        Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
      · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
          (hc₁ Fq n hn hlt')
      · have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
        have hmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        have hsingle := Finset.single_le_sum
          (f := fun k ↦ |probPermCycleCount n k - probPolyPrimeFactors Fq n k|)
          (fun _ _ ↦ abs_nonneg _) hmem
        have hdiff := probPolyPrimeFactors_self_sub_probPermCycleCount_self_ge Fq hn
        have habs_ge : (n.choose 2 : ℝ) / ((Fintype.card Fq : ℝ) * (n.factorial : ℝ)) ≤
            |probPermCycleCount n n - probPolyPrimeFactors Fq n n| := by
          rw [abs_sub_comm]
          exact hdiff.trans (le_abs_self _)
        calc
          min c₁ bm / ((Fintype.card Fq : ℝ) * Real.sqrt (Real.log n))
              ≤ bm / ((Fintype.card Fq : ℝ) * Real.sqrt (Real.log n)) :=
                div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = (1 / 2 : ℝ) * ((n.choose 2 : ℝ) / ((Fintype.card Fq : ℝ) * (n.factorial : ℝ))) := by
                dsimp only [bm]; field_simp [hq_pos.ne', hsqrt_pos.ne', hfac_pos.ne']
          _ ≤ (1 / 2 : ℝ) * |probPermCycleCount n n - probPolyPrimeFactors Fq n n| :=
                mul_le_mul_of_nonneg_left habs_ge (by norm_num)
          _ ≤ tvDistCyclePrime Fq n := by
                rw [tvDistCyclePrime_def]
                exact mul_le_mul_of_nonneg_left hsingle (by norm_num)

/-! ### Mean-value bounds on $|h_q(r) - 1|$ -/

private lemma abs_hFunc_sub_one_le_I1.{u} :
    ∃ C > 0, ∀ (Fq : Type u) [Field Fq] [Fintype Fq] (r : ℝ),
      0 ≤ r → r ≤ 3 / 2 →
        |hFunc Fq r - 1| ≤ C * |r - 1| / (Fintype.card Fq : ℝ) := by
  obtain ⟨Cd, hCd_pos, hCd⟩ := lemma_deriv2.{u} (δ := 1 / 5) (by norm_num) (by norm_num)
  set C : ℝ := Cd * (13 / 4) * Real.exp (Cd * (9 / 8))
  refine ⟨C, by positivity, fun Fq _ _ r hr0 hr32 ↦ ?_⟩
  set q : ℝ := (Fintype.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := card_fq_ge_two Fq
  have hq_pos : 0 < q := by linarith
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
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr32
  have hmvt := (convex_closedBall (0 : ℂ) (3 / 2 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := fun z ↦ HFunc Fq 1 z)
    (fun w hw ↦ (hH1_ana w (mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hw).trans_lt (by linarith)))).differentiableAt)
    (fun w hw ↦ by
      have hw_le : ‖w‖ ≤ 3 / 2 := mem_closedBall_zero_iff.mp hw
      have hbd := (hCd Fq 1 w (delta_one_fifth_q_bound Fq) (by simpa using h1_le)
        (by linarith)).2.1
      have hsq : ‖w‖ ^ 2 ≤ 9 / 4 := by nlinarith [norm_nonneg w]
      have harg : Cd * ‖w‖ ^ 2 / q ≤ Cd * (9 / 8) := by
        rw [div_le_iff₀ hq_pos]; nlinarith
      calc
        ‖deriv (fun z ↦ HFunc Fq 1 z) w‖
            ≤ Cd * ((‖w‖ ^ 2 + 1) / q) * Real.exp (Cd * ‖w‖ ^ 2 / q) := hbd
        _ ≤ Cd * ((9 / 4 + 1) / q) * Real.exp (Cd * (9 / 8)) := by gcongr
        _ = C / q := by dsimp only [C]; ring)
    h1_mem hr_mem
  have hH_r : HFunc Fq 1 (r : ℂ) = (hFunc Fq r : ℂ) :=
    HFunc_one_ofReal Fq (by rw [abs_of_nonneg hr0]; linarith)
  have hH_1 : HFunc Fq 1 (1 : ℂ) = (1 : ℂ) := by
    simpa [hFunc_one] using HFunc_one_ofReal Fq (x := 1) (by rw [abs_one]; linarith)
  rw [hH_r, hH_1, show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_sub,
    ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  exact hmvt.trans_eq (by ring)

private lemma abs_hFunc_sub_one_le_I2.{u} :
    ∃ C > 0, ∀ (Fq : Type u) [Field Fq] [Fintype Fq] (r : ℝ),
      1 ≤ r → r ≤ Real.sqrt (Fintype.card Fq) →
        |hFunc Fq r - 1| ≤ C * r ^ 3 / (Fintype.card Fq : ℝ) := by
  obtain ⟨Cd, hCd_pos, hCd⟩ := lemma_deriv2.{u} (δ := 1 / 5) (by norm_num) (by norm_num)
  set C : ℝ := 2 * Cd * Real.exp Cd
  refine ⟨C, by positivity, fun Fq _ _ r hr1 hr_sqrt ↦ ?_⟩
  set q : ℝ := (Fintype.card Fq : ℝ)
  have hq2 : (2 : ℝ) ≤ q := card_fq_ge_two Fq
  have hq_pos : 0 < q := by linarith
  have hsqrt_lt_q : Real.sqrt q < q := by
    nlinarith [Real.mul_self_sqrt hq_pos.le, Real.sqrt_pos.mpr hq_pos]
  have h1_lt_sqrtq : (1 : ℝ) < Real.sqrt q := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hH1_ana : AnalyticOnNhd ℂ (fun z ↦ HFunc Fq 1 z) (ball (0 : ℂ) q) := fun z hz ↦
    analyticOnNhd_HFunc_right Fq z (mem_domainB_iff.mpr ⟨by simpa using h1_lt_sqrtq, by
      simpa using mem_ball_zero_iff.mp hz⟩)
  have h1_le : (1 : ℝ) ≤ (1 - (1 / 5 : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (by norm_num)
  have h1_mem : (1 : ℂ) ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, norm_one]; exact hr1
  have hr_mem : (r : ℂ) ∈ closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hr_le_45q : r ≤ (1 - (1 / 5 : ℝ)) * q := by
    linarith [sqrt_q_le_four_fifths_q Fq]
  have hmvt := (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (f := fun z ↦ HFunc Fq 1 z)
    (fun w hw ↦ (hH1_ana w (mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hw).trans_lt (hr_sqrt.trans_lt hsqrt_lt_q)))).differentiableAt)
    (fun w hw ↦ by
      have hw_le : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp hw
      have hbd := (hCd Fq 1 w (delta_one_fifth_q_bound Fq) (by simpa using h1_le)
        (hw_le.trans hr_le_45q)).2.1
      have hsq : ‖w‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg w]
      have hr2_le_q : r ^ 2 ≤ q := by
        calc r ^ 2 ≤ (Real.sqrt q) ^ 2 := by nlinarith [Real.sqrt_nonneg q]
          _ = q := Real.sq_sqrt hq_pos.le
      have harg : Cd * ‖w‖ ^ 2 / q ≤ Cd := by
        rw [div_le_iff₀ hq_pos]; nlinarith
      have hnum : ‖w‖ ^ 2 + 1 ≤ 2 * r ^ 2 := by nlinarith
      calc
        ‖deriv (fun z ↦ HFunc Fq 1 z) w‖
            ≤ Cd * ((‖w‖ ^ 2 + 1) / q) * Real.exp (Cd * ‖w‖ ^ 2 / q) := hbd
        _ ≤ Cd * ((2 * r ^ 2) / q) * Real.exp Cd := by gcongr
        _ = C * r ^ 2 / q := by dsimp only [C]; ring)
    h1_mem hr_mem
  have hH_r : HFunc Fq 1 (r : ℂ) = (hFunc Fq r : ℂ) :=
    HFunc_one_ofReal Fq (by rw [abs_of_nonneg (by linarith)]; exact hr_sqrt.trans_lt hsqrt_lt_q)
  have hH_1 : HFunc Fq 1 (1 : ℂ) = (1 : ℂ) := by
    simpa [hFunc_one] using HFunc_one_ofReal Fq (x := 1) (by rw [abs_one]; linarith)
  rw [hH_r, hH_1, show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, ← Complex.ofReal_sub,
    ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have habs_r1 : |r - 1| ≤ r := by
    rw [abs_of_nonneg (by linarith)]; linarith
  calc
    |hFunc Fq r - 1| ≤ C * r ^ 2 / q * |r - 1| := hmvt
    _ ≤ C * r ^ 2 / q * r := by gcongr
    _ = C * r ^ 3 / q := by ring

/-! ### Large-$n$ upper bounds on $S_1$, $S_2$, $S_3$ -/

private lemma bound_S1.{u} :
    ∃ C > 0, ∀ (Fq : Type u) [Field Fq] [Fintype Fq] (n : ℕ), 100 ≤ n →
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ (k : ℝ) ≤ (3 / 2 : ℝ) * Real.log n),
        |probPermCycleCount n k - probPolyPrimeFactors Fq n k| ≤
          C / ((Fintype.card Fq : ℝ) * Real.sqrt (Real.log n)) := by
  obtain ⟨Ct, hCt_pos, hCt⟩ := theorem_pointwise.{u} (δ := 1 / 5) (by norm_num) (by norm_num)
  obtain ⟨_, _, c₂, hc₂_pos, hequiv⟩ := probPermCycleCount_equiv_poissonProb
  obtain ⟨Ch, hCh_pos, hCh⟩ := abs_hFunc_sub_one_le_I1.{u}
  set K_err : ℝ := Ct * (5 / 2 : ℝ) ^ (Ct * (3 / 2))
  set C_tot : ℝ := c₂ * Ch + 2 * K_err
  refine ⟨C_tot, by positivity, fun Fq _ _ n hn ↦ ?_⟩
  set q : ℝ := (Fintype.card Fq : ℝ)
  set lam : ℝ := Real.log n
  set I₁ := (Finset.Icc 1 n).filter (fun k : ℕ ↦ (k : ℝ) ≤ (3 / 2 : ℝ) * lam)
  have hq2 : (2 : ℝ) ≤ q := card_fq_ge_two Fq
  have hq_pos : 0 < q := by linarith
  have hlam_ge1 : 1 ≤ lam := by
    have he1 : Real.exp 1 ≤ (n : ℝ) := by
      have : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.exp_one_lt_d9]
    simpa [lam, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he1
  have hlam_pos : 0 < lam := by linarith
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hsqrt_le : Real.sqrt lam ≤ lam := by
    rw [Real.sqrt_le_left hlam_pos.le]; nlinarith
  have hterm : ∀ k ∈ I₁,
      |probPermCycleCount n k - probPolyPrimeFactors Fq n k| ≤
        (c₂ * Ch / (q * lam)) * (poissonProb lam (k - 1) * |((k - 1 : ℕ) : ℝ) - lam|) +
        (K_err / (q * lam ^ 2)) * (poissonProb lam (k - 1) * ((k - 1 : ℕ) : ℝ)) +
        (K_err / (q * lam ^ 2)) * poissonProb lam (k - 1) := fun k hk ↦ by
    rcases Finset.mem_filter.mp hk with ⟨hkIcc, hkle⟩
    rcases Finset.mem_Icc.mp hkIcc with ⟨hk1, hkn⟩
    set r : ℝ := ((k : ℝ) - 1) / lam
    have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hr_nn : 0 ≤ r := div_nonneg (by linarith) hlam_pos.le
    have hr32 : r ≤ 3 / 2 := by
      rw [div_le_iff₀ hlam_pos]; linarith
    have hrq : r ≤ q * (1 - (1 / 5 : ℝ)) := by linarith
    have hpt := hCt Fq n k (by omega) hk1 hkn (delta_one_fifth_n_bound hn)
      (delta_one_fifth_q_bound Fq) hrq
    have hrpow : (r + 1) ^ (Ct * r) ≤ (5 / 2 : ℝ) ^ (Ct * (3 / 2)) :=
      (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    have hpo_nn : 0 ≤ poissonProb lam (k - 1) := by
      rw [poissonProb_eq hlam_pos.le]; positivity
    have hpt' : |probPolyPrimeFactors Fq n k - probPermCycleCount n k * hFunc Fq r| ≤
        K_err * poissonProb lam (k - 1) * ((k : ℝ) / (q * lam ^ 2)) :=
      hpt.trans (by dsimp only [K_err]; gcongr)
    have hperm_le : probPermCycleCount n k ≤ c₂ * poissonProb lam (k - 1) :=
      (hequiv n k (by omega) hk1 hkn hr32).2
    have hh_le : |hFunc Fq r - 1| ≤ Ch * |r - 1| / q := hCh Fq r hr_nn hr32
    have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    have hr1_eq : |r - 1| = |((k - 1 : ℕ) : ℝ) - lam| / lam := by
      dsimp only [r]
      rw [← hkm1_cast, div_sub_one hlam_pos.ne', abs_div, abs_of_pos hlam_pos]
    have htri : |probPermCycleCount n k - probPolyPrimeFactors Fq n k| ≤
        probPermCycleCount n k * |hFunc Fq r - 1| +
          |probPolyPrimeFactors Fq n k - probPermCycleCount n k * hFunc Fq r| := by
      rw [abs_sub_comm]
      have hdecomp : probPolyPrimeFactors Fq n k - probPermCycleCount n k =
          probPermCycleCount n k * (hFunc Fq r - 1) +
            (probPolyPrimeFactors Fq n k - probPermCycleCount n k * hFunc Fq r) := by ring
      rw [hdecomp]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (probPermCycleCount_nonneg n k)]
    have hpart1 : probPermCycleCount n k * |hFunc Fq r - 1| ≤
        (c₂ * Ch / (q * lam)) * (poissonProb lam (k - 1) * |((k - 1 : ℕ) : ℝ) - lam|) := by
      calc
        probPermCycleCount n k * |hFunc Fq r - 1|
            ≤ (c₂ * poissonProb lam (k - 1)) * (Ch * |r - 1| / q) :=
              mul_le_mul hperm_le hh_le (abs_nonneg _) (by positivity)
        _ = (c₂ * Ch / (q * lam)) * (poissonProb lam (k - 1) * |((k - 1 : ℕ) : ℝ) - lam|) := by
              rw [hr1_eq]; ring
    have hpart2 : K_err * poissonProb lam (k - 1) * ((k : ℝ) / (q * lam ^ 2)) =
        (K_err / (q * lam ^ 2)) * (poissonProb lam (k - 1) * ((k - 1 : ℕ) : ℝ)) +
        (K_err / (q * lam ^ 2)) * poissonProb lam (k - 1) := by
      rw [hkm1_cast]; ring
    linarith
  have hsum_step : ∑ k ∈ I₁, |probPermCycleCount n k - probPolyPrimeFactors Fq n k| ≤
      (c₂ * Ch / (q * lam)) * (∑ k ∈ I₁, poissonProb lam (k - 1) * |((k - 1 : ℕ) : ℝ) - lam|) +
      (K_err / (q * lam ^ 2)) * (∑ k ∈ I₁, poissonProb lam (k - 1) * ((k - 1 : ℕ) : ℝ)) +
      (K_err / (q * lam ^ 2)) * (∑ k ∈ I₁, poissonProb lam (k - 1)) := by
    calc
      ∑ k ∈ I₁, |probPermCycleCount n k - probPolyPrimeFactors Fq n k|
          ≤ ∑ k ∈ I₁,
              ((c₂ * Ch / (q * lam)) * (poissonProb lam (k - 1) * |((k - 1 : ℕ) : ℝ) - lam|) +
              (K_err / (q * lam ^ 2)) * (poissonProb lam (k - 1) * ((k - 1 : ℕ) : ℝ)) +
              (K_err / (q * lam ^ 2)) * poissonProb lam (k - 1)) := Finset.sum_le_sum hterm
      _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Shift k ↦ k - 1 to bound each finite sum by the corresponding Poisson tsum
  have hinj : Set.InjOn (fun k : ℕ ↦ k - 1) (I₁ : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    omega
  have hsum_le_tsum : ∀ {f : ℕ → ℝ}, (∀ m, 0 ≤ f m) → Summable f →
      ∑ k ∈ I₁, f (k - 1) ≤ ∑' m : ℕ, f m := fun {f} hf_nn hf_sum ↦ by
    rw [← Finset.sum_image (s := I₁) (f := f) (g := fun k ↦ k - 1) hinj]
    exact hf_sum.sum_le_tsum _ fun m _ ↦ hf_nn m
  have h0 : HasSum (fun m : ℕ ↦ poissonProb lam m) 1 := by
    simpa [poissonProb_eq hlam_pos.le, Real.coe_toNNReal lam hlam_pos.le] using
      TauCeti.Probability.hasSum_pow_poissonMeasure lam.toNNReal 1
  have h1 : HasSum (fun m : ℕ ↦ poissonProb lam m * (m : ℝ)) lam := by
    simpa [poissonProb_eq hlam_pos.le, Real.coe_toNNReal lam hlam_pos.le,
      Nat.descFactorial_one] using
      TauCeti.Probability.hasSum_descFactorial_poissonMeasure lam.toNNReal 1
  have habs_sum : Summable (fun m : ℕ ↦ poissonProb lam m * |(m : ℝ) - lam|) :=
    Summable.of_nonneg_of_le (fun m ↦ by rw [poissonProb_eq hlam_pos.le]; positivity)
      (fun m ↦ by
        have hp : 0 ≤ poissonProb lam m := by rw [poissonProb_eq hlam_pos.le]; positivity
        have habs : |(m : ℝ) - lam| ≤ (m : ℝ) + lam :=
          (abs_sub _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg m), abs_of_pos hlam_pos])
        calc poissonProb lam m * |(m : ℝ) - lam|
            ≤ poissonProb lam m * ((m : ℝ) + lam) := mul_le_mul_of_nonneg_left habs hp
          _ = poissonProb lam m * (m : ℝ) + lam * poissonProb lam m := by ring)
      (h1.summable.add (h0.summable.mul_left lam))
  have hs_abs : ∑ k ∈ I₁, poissonProb lam (k - 1) * |((k - 1 : ℕ) : ℝ) - lam| ≤ Real.sqrt lam :=
    (hsum_le_tsum (fun m ↦ by rw [poissonProb_eq hlam_pos.le]; positivity) habs_sum).trans
      (tsum_poissonProb_mul_abs_sub_le hlam_pos)
  have hs_nat : ∑ k ∈ I₁, poissonProb lam (k - 1) * ((k - 1 : ℕ) : ℝ) ≤ lam :=
    (hsum_le_tsum (fun m ↦ by rw [poissonProb_eq hlam_pos.le]; positivity) h1.summable).trans_eq
      (tsum_poissonProb_mul_nat_eq hlam_pos.le)
  have hs_one : ∑ k ∈ I₁, poissonProb lam (k - 1) ≤ 1 :=
    (hsum_le_tsum (fun m ↦ by rw [poissonProb_eq hlam_pos.le]; positivity) h0.summable).trans_eq
      h0.tsum_eq
  have hA : (c₂ * Ch / (q * lam)) * Real.sqrt lam = c₂ * Ch / (q * Real.sqrt lam) := by
    have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam_pos.le
    calc
      (c₂ * Ch / (q * lam)) * Real.sqrt lam
          = (c₂ * Ch / (q * (Real.sqrt lam * Real.sqrt lam))) * Real.sqrt lam := by rw [hsq]
      _ = c₂ * Ch / (q * Real.sqrt lam) := by field_simp [hq_pos.ne', hsqrt_pos.ne']
  have hB : (K_err / (q * lam ^ 2)) * lam ≤ K_err / (q * Real.sqrt lam) := by
    have heq : (K_err / (q * lam ^ 2)) * lam = K_err / (q * lam) := by
      field_simp [hq_pos.ne', hlam_pos.ne']
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hsqrt_le hq_pos.le)
  have hC : (K_err / (q * lam ^ 2)) * 1 ≤ K_err / (q * Real.sqrt lam) := by
    rw [mul_one]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (by nlinarith) hq_pos.le)
  calc
    ∑ k ∈ I₁, |probPermCycleCount n k - probPolyPrimeFactors Fq n k|
        ≤ (c₂ * Ch / (q * lam)) * Real.sqrt lam +
          (K_err / (q * lam ^ 2)) * lam + (K_err / (q * lam ^ 2)) * 1 := by
            refine hsum_step.trans (add_le_add (add_le_add ?_ ?_) ?_)
            · exact mul_le_mul_of_nonneg_left hs_abs (by positivity)
            · exact mul_le_mul_of_nonneg_left hs_nat (by positivity)
            · exact mul_le_mul_of_nonneg_left hs_one (by positivity)
    _ ≤ c₂ * Ch / (q * Real.sqrt lam) + K_err / (q * Real.sqrt lam) +
          K_err / (q * Real.sqrt lam) := by linarith
    _ = C_tot / (q * Real.sqrt lam) := by dsimp only [C_tot]; ring

private lemma bound_S2_partA {n : ℕ} {q : ℝ} (hn : 2 ≤ n)
    {C6 Ctail ctail : ℝ} (hC6 : 0 < C6) (hCtail : 0 < Ctail)
    (hmom : ∑ k ∈ Finset.Icc 1 n, probPermCycleCount n k * (k : ℝ) ^ 6 ≤
      C6 * (Real.log n) ^ 6)
    (htail : ∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ (3 / 2 : ℝ) * Real.log n < (k : ℝ)),
      probPermCycleCount n k ≤ Ctail * (n : ℝ) ^ (-ctail)) :
    ∑ k ∈ (Finset.Icc 1 n).filter
        (fun k : ℕ ↦ (3 / 2 : ℝ) * Real.log n < (k : ℝ) ∧ (k : ℝ) ≤ Real.sqrt q * Real.log n),
      probPermCycleCount n k * (((k : ℝ) - 1) / Real.log n) ^ 3 ≤
      Real.sqrt (C6 * Ctail) * (n : ℝ) ^ (-(ctail / 2)) := by
  set lam : ℝ := Real.log n
  set I₂ := (Finset.Icc 1 n).filter
    (fun k : ℕ ↦ (3 / 2 : ℝ) * lam < (k : ℝ) ∧ (k : ℝ) ≤ Real.sqrt q * lam)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlam_pos : 0 < lam := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hstep1 : ∑ k ∈ I₂, probPermCycleCount n k * (((k : ℝ) - 1) / lam) ^ 3 ≤
      (∑ k ∈ I₂, probPermCycleCount n k * (k : ℝ) ^ 3) / lam ^ 3 := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    rw [div_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by positivity))
      (probPermCycleCount_nonneg n k)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq I₂
    (fun k ↦ Real.sqrt (probPermCycleCount n k) * (k : ℝ) ^ 3)
    (fun k ↦ Real.sqrt (probPermCycleCount n k))
  have hcs_lhs : ∑ k ∈ I₂, (Real.sqrt (probPermCycleCount n k) * (k : ℝ) ^ 3) *
      Real.sqrt (probPermCycleCount n k) = ∑ k ∈ I₂, probPermCycleCount n k * (k : ℝ) ^ 3 :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_right_comm, Real.mul_self_sqrt (probPermCycleCount_nonneg n k)]
  have hcs_r1 : ∑ k ∈ I₂, (Real.sqrt (probPermCycleCount n k) * (k : ℝ) ^ 3) ^ 2 ≤
      C6 * lam ^ 6 := by
    have heq : ∑ k ∈ I₂, (Real.sqrt (probPermCycleCount n k) * (k : ℝ) ^ 3) ^ 2 =
        ∑ k ∈ I₂, probPermCycleCount n k * (k : ℝ) ^ 6 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_pow, Real.sq_sqrt (probPermCycleCount_nonneg n k)]; ring
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun k _ _ ↦ mul_nonneg (probPermCycleCount_nonneg n k) (by positivity)).trans hmom
  have hcs_r2 : ∑ k ∈ I₂, (Real.sqrt (probPermCycleCount n k)) ^ 2 ≤
      Ctail * (n : ℝ) ^ (-ctail) := by
    have heq : ∑ k ∈ I₂, (Real.sqrt (probPermCycleCount n k)) ^ 2 =
        ∑ k ∈ I₂, probPermCycleCount n k :=
      Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (probPermCycleCount_nonneg n k)
    rw [heq]
    have hsub : I₂ ⊆ (Finset.Icc 1 n).filter (fun k : ℕ ↦ (3 / 2 : ℝ) * lam < (k : ℝ)) :=
      fun k hk ↦ Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hk).1, (Finset.mem_filter.mp hk).2.1⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun k _ _ ↦ probPermCycleCount_nonneg n k).trans htail
  rw [hcs_lhs] at hcs
  have hprod_le : (∑ k ∈ I₂, probPermCycleCount n k * (k : ℝ) ^ 3) ^ 2 ≤
      (C6 * Ctail) * lam ^ 6 * (n : ℝ) ^ (-ctail) := by
    calc
      (∑ k ∈ I₂, probPermCycleCount n k * (k : ℝ) ^ 3) ^ 2
          ≤ (∑ k ∈ I₂, (Real.sqrt (probPermCycleCount n k) * (k : ℝ) ^ 3) ^ 2) *
            (∑ k ∈ I₂, (Real.sqrt (probPermCycleCount n k)) ^ 2) := hcs
      _ ≤ (C6 * lam ^ 6) * (Ctail * (n : ℝ) ^ (-ctail)) :=
            mul_le_mul hcs_r1 hcs_r2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (C6 * Ctail) * lam ^ 6 * (n : ℝ) ^ (-ctail) := by ring
  have hsqrt_le : ∑ k ∈ I₂, probPermCycleCount n k * (k : ℝ) ^ 3 ≤
      Real.sqrt (C6 * Ctail) * lam ^ 3 * (n : ℝ) ^ (-(ctail / 2)) := by
    have hnn : 0 ≤ ∑ k ∈ I₂, probPermCycleCount n k * (k : ℝ) ^ 3 :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (probPermCycleCount_nonneg n k) (by positivity)
    rw [← Real.sqrt_sq hnn]
    refine (Real.sqrt_le_sqrt hprod_le).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      show lam ^ 6 = (lam ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity),
      Real.sqrt_eq_rpow ((n : ℝ) ^ (-ctail)), ← Real.rpow_mul hn_pos.le,
      show (-ctail) * (1 / 2 : ℝ) = -(ctail / 2) by ring]
  calc
    ∑ k ∈ I₂, probPermCycleCount n k * (((k : ℝ) - 1) / lam) ^ 3
        ≤ (∑ k ∈ I₂, probPermCycleCount n k * (k : ℝ) ^ 3) / lam ^ 3 := hstep1
    _ ≤ (Real.sqrt (C6 * Ctail) * lam ^ 3 * (n : ℝ) ^ (-(ctail / 2))) / lam ^ 3 :=
          div_le_div_of_nonneg_right hsqrt_le (by positivity)
    _ = Real.sqrt (C6 * Ctail) * (n : ℝ) ^ (-(ctail / 2)) := by
          field_simp [hlam_pos.ne']

private lemma bound_S2_partB {Ct : ℝ} (hCt : 0 < Ct) {n : ℕ} {q : ℝ}
    (hlam_ge : max 10 (20000 * (Ct + 2)) ≤ Real.log n) :
    ∑ k ∈ (Finset.Icc 1 n).filter
        (fun k : ℕ ↦ (3 / 2 : ℝ) * Real.log n < (k : ℝ) ∧ (k : ℝ) ≤ Real.sqrt q * Real.log n),
      poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) *
        ((((k : ℝ) - 1) / Real.log n) + 1) ^ (Ct * (((k : ℝ) - 1) / Real.log n)) ≤
      2 * (n : ℝ) ^ (-(1 / 20000 : ℝ)) := by
  set lam : ℝ := Real.log n
  set I₂ := (Finset.Icc 1 n).filter
    (fun k : ℕ ↦ (3 / 2 : ℝ) * lam < (k : ℝ) ∧ (k : ℝ) ≤ Real.sqrt q * lam)
  have hlam10 : 10 ≤ lam := (le_max_left _ _).trans hlam_ge
  have hlam_Ct : 20000 * (Ct + 2) ≤ lam := (le_max_right _ _).trans hlam_ge
  have hlam_pos : 0 < lam := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra h
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast (by linarith : (n : ℝ) ≤ 0))
    simp [lam, hn0] at hlam_pos
  set M : ℕ := Nat.floor (2 * Real.sqrt q)
  let block : ℕ → Finset ℕ := fun j ↦
    I₂.filter (fun k ↦ (j : ℝ) * (lam / 2) < (k : ℝ) ∧ (k : ℝ) ≤ ((j : ℝ) + 1) * (lam / 2))
  let term : ℕ → ℝ := fun k ↦
    poissonProb lam (k - 1) * ((k : ℝ) / lam ^ 2) *
      ((((k : ℝ) - 1) / lam) + 1) ^ (Ct * (((k : ℝ) - 1) / lam))
  have hterm_nn : ∀ k : ℕ, 0 ≤ term k := fun k ↦ by
    dsimp only [term]
    have hpo : 0 ≤ poissonProb lam (k - 1) := by rw [poissonProb_eq hlam_pos.le]; positivity
    have hbase : 0 ≤ (((k : ℝ) - 1) / lam) + 1 := by
      cases k with
      | zero =>
        simp only [Nat.cast_zero, zero_sub]
        have : -1 / lam + 1 = (lam - 1) / lam := by field_simp [hlam_pos.ne']; ring
        rw [this]; exact div_nonneg (by linarith) hlam_pos.le
      | succ m =>
        have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
        exact add_nonneg (div_nonneg this hlam_pos.le) zero_le_one
    exact mul_nonneg (mul_nonneg hpo (by positivity)) (Real.rpow_nonneg hbase _)
  have hsub_biU : I₂ ⊆ (Finset.Icc 3 M).biUnion block := fun k hk ↦ by
    rcases Finset.mem_filter.mp hk with ⟨_, hlow, hhigh⟩
    set x : ℝ := 2 * (k : ℝ) / lam
    have hx3 : 3 < x := by
      dsimp only [x]; rw [lt_div_iff₀ hlam_pos]; linarith
    have hx_le : x ≤ 2 * Real.sqrt q := by
      dsimp only [x]; rw [div_le_iff₀ hlam_pos]; linarith
    set c : ℕ := Nat.ceil x
    have hc_ge4 : 4 ≤ c := by
      have : (3 : ℝ) < (c : ℝ) := hx3.trans_le (Nat.le_ceil x)
      exact_mod_cast (show 3 < c by exact_mod_cast this)
    set j : ℕ := c - 1
    have hj3 : 3 ≤ j := by omega
    have hj_lt_x : (j : ℝ) < x := by
      by_contra hle
      have hceil_le : c ≤ j := Nat.ceil_le.mpr (not_lt.mp hle)
      omega
    have hj_le_M : j ≤ M := Nat.le_floor (hj_lt_x.le.trans hx_le)
    have hx_le_j1 : x ≤ (j : ℝ) + 1 := by
      have hcj : (c : ℝ) = (j : ℝ) + 1 := by
        dsimp only [j]; rw [Nat.cast_sub (by omega : 1 ≤ c), Nat.cast_one]; ring
      rw [← hcj]; exact Nat.le_ceil x
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj3, hj_le_M⟩,
      Finset.mem_filter.mpr ⟨hk, ?_, ?_⟩⟩
    · have hmul := (lt_div_iff₀ hlam_pos).mp hj_lt_x; linarith
    · have hmul := (div_le_iff₀ hlam_pos).mp hx_le_j1; linarith
  have hblock_bound : ∀ j ∈ Finset.Icc 3 M,
      ∑ k ∈ block j, term k ≤ (1 / 2 : ℝ) ^ j * (n : ℝ) ^ (-(1 / 20000 : ℝ)) := fun j hj ↦ by
    have hj3 : 3 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_real : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
    set xj : ℝ := (j : ℝ) * (lam / 2) - 1
    have hlam_lt_xj : lam < xj := by dsimp only [xj]; nlinarith
    have hterm_le : ∀ k ∈ block j,
        term k ≤ ((j : ℝ) + 1) ^ ((Ct + 1) * (j : ℝ)) * poissonProb lam (k - 1) := fun k hk ↦ by
      rcases Finset.mem_filter.mp hk with ⟨hkI₂, _, hk_up⟩
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkI₂).1).1
      have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      set r : ℝ := ((k : ℝ) - 1) / lam
      have hr_nn : 0 ≤ r := div_nonneg (by linarith) hlam_pos.le
      have hr_le_j : r ≤ (j : ℝ) := by
        dsimp only [r]; rw [div_le_iff₀ hlam_pos]; nlinarith
      have hk_div_le : (k : ℝ) / lam ^ 2 ≤ (j : ℝ) + 1 := by
        rw [div_le_iff₀ (sq_pos_of_pos hlam_pos)]; nlinarith
      have hrpow_le : (r + 1) ^ (Ct * r) ≤ ((j : ℝ) + 1) ^ (Ct * (j : ℝ)) :=
        (Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith))
      have hpo_nn : 0 ≤ poissonProb lam (k - 1) := by
        rw [poissonProb_eq hlam_pos.le]; positivity
      have hj1_le : (j : ℝ) + 1 ≤ ((j : ℝ) + 1) ^ (j : ℝ) := by
        conv_lhs => rw [← Real.rpow_one ((j : ℝ) + 1)]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hcomb : ((k : ℝ) / lam ^ 2) * (r + 1) ^ (Ct * r) ≤
          ((j : ℝ) + 1) ^ ((Ct + 1) * (j : ℝ)) := by
        calc
          ((k : ℝ) / lam ^ 2) * (r + 1) ^ (Ct * r)
              ≤ ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (Ct * (j : ℝ)) :=
                mul_le_mul hk_div_le hrpow_le (Real.rpow_nonneg (by linarith) _) (by positivity)
          _ ≤ ((j : ℝ) + 1) ^ (j : ℝ) * ((j : ℝ) + 1) ^ (Ct * (j : ℝ)) :=
                mul_le_mul_of_nonneg_right hj1_le (Real.rpow_nonneg (by linarith) _)
          _ = ((j : ℝ) + 1) ^ ((Ct + 1) * (j : ℝ)) := by
                rw [← Real.rpow_add (by linarith)]; congr 1; ring
      dsimp only [term]
      calc
        poissonProb lam (k - 1) * ((k : ℝ) / lam ^ 2) * (r + 1) ^ (Ct * r)
            = poissonProb lam (k - 1) * (((k : ℝ) / lam ^ 2) * (r + 1) ^ (Ct * r)) := by ring
        _ ≤ poissonProb lam (k - 1) * ((j : ℝ) + 1) ^ ((Ct + 1) * (j : ℝ)) :=
              mul_le_mul_of_nonneg_left hcomb hpo_nn
        _ = ((j : ℝ) + 1) ^ ((Ct + 1) * (j : ℝ)) * poissonProb lam (k - 1) := by ring
    -- Bound the Poisson sum over block j by tsum_poissonProb_ge_le
    have hinj : Set.InjOn (fun k : ℕ ↦ k - 1) (block j : Set ℕ) := fun a ha b hb hab ↦ by
      dsimp only at hab
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).1
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).1
      omega
    have hpo_summ : Summable (fun m : ℕ ↦ if xj ≤ (m : ℝ) then poissonProb lam m else 0) :=
      Summable.of_nonneg_of_le
        (fun m ↦ by split_ifs <;> [rw [poissonProb_eq hlam_pos.le]; skip] <;> positivity)
        (fun m ↦ by split_ifs <;> [exact le_rfl; (rw [poissonProb_eq hlam_pos.le]; positivity)])
        (show Summable (fun m : ℕ ↦ poissonProb lam m) by
          simpa [poissonProb_eq hlam_pos.le, Real.coe_toNNReal lam hlam_pos.le] using
            (TauCeti.Probability.hasSum_pow_poissonMeasure lam.toNNReal 1).summable)
    have hpo_block : ∑ k ∈ block j, poissonProb lam (k - 1) ≤
        (Real.exp 1 * lam / xj) ^ xj * Real.exp (-lam) := by
      have hif : ∑ k ∈ block j, poissonProb lam (k - 1) =
          ∑ k ∈ block j, (if xj ≤ ((k - 1 : ℕ) : ℝ) then poissonProb lam (k - 1) else 0) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk1 : 1 ≤ k :=
            (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1).1
          have hlow : (j : ℝ) * (lam / 2) < (k : ℝ) := (Finset.mem_filter.mp hk).2.1
          have hge : xj ≤ ((k - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hk1, Nat.cast_one]; dsimp only [xj]; linarith
          simp [hge]
      rw [hif, ← Finset.sum_image (s := block j)
        (f := fun m : ℕ ↦ if xj ≤ (m : ℝ) then poissonProb lam m else 0)
        (g := fun k ↦ k - 1) hinj]
      exact (hpo_summ.sum_le_tsum _ fun m _ ↦ by
        split_ifs <;> [rw [poissonProb_eq hlam_pos.le]; skip] <;> positivity).trans
        (tsum_poissonProb_ge_le hlam_pos hlam_lt_xj)
    -- Rewrite the Chernoff bound using u = xj / lam = j / 2 - 1 / lam
    set u : ℝ := (j : ℝ) / 2 - 1 / lam
    have hu_eq : u = xj / lam := by dsimp only [u, xj]; field_simp [hlam_pos.ne']
    have hu_pos : 0 < u := by rw [hu_eq]; exact div_pos (by linarith) hlam_pos
    have hchernoff_eq : (Real.exp 1 * lam / xj) ^ xj * Real.exp (-lam) =
        Real.exp (lam * (u * (1 - Real.log u) - 1)) := by
      have hxj_pos : 0 < xj := by linarith
      rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
      congr 1
      have hlog_eq : Real.log (Real.exp 1 * lam / xj) = 1 - Real.log u := by
        rw [show Real.exp 1 * lam / xj = Real.exp 1 * u⁻¹ by
              rw [hu_eq, inv_div]; field_simp [hxj_pos.ne', hlam_pos.ne'],
          Real.log_mul (Real.exp_pos 1).ne' (inv_ne_zero hu_pos.ne'), Real.log_exp, Real.log_inv]
        ring
      rw [hlog_eq, show xj = lam * u by rw [hu_eq]; field_simp [hlam_pos.ne']]
      ring
    have hrate := poisson_rate_bound hj3 hlam10
    have hexp_comb : ((j : ℝ) + 1) ^ ((Ct + 1) * (j : ℝ)) *
        Real.exp (lam * (u * (1 - Real.log u) - 1)) ≤
        (1 / 2 : ℝ) ^ j * (n : ℝ) ^ (-(1 / 20000 : ℝ)) := by
      have hlogj1_nn : 0 ≤ (j : ℝ) * Real.log ((j : ℝ) + 1) :=
        mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
      rw [Real.rpow_def_of_pos (by linarith : 0 < (j : ℝ) + 1), ← Real.exp_add]
      have harg_le : Real.log ((j : ℝ) + 1) * ((Ct + 1) * (j : ℝ)) +
          lam * (u * (1 - Real.log u) - 1) ≤
          -((j : ℝ) * Real.log ((j : ℝ) + 1)) + (-(1 / 20000 : ℝ) * lam) := by
        have h1 : lam * (u * (1 - Real.log u) - 1) ≤
            lam * (-(1 / 20000 : ℝ) * ((j : ℝ) * Real.log ((j : ℝ) + 1)) - (1 / 20000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrate hlam_pos.le
        have hcoeff : (Ct + 2) ≤ (1 / 20000 : ℝ) * lam := by linarith
        nlinarith
      refine (Real.exp_le_exp.mpr harg_le).trans ?_
      rw [Real.exp_add, show Real.exp (-(1 / 20000 : ℝ) * lam) = (n : ℝ) ^ (-(1 / 20000 : ℝ)) by
        rw [Real.rpow_def_of_pos hn_pos, mul_comm]]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
      have hlog2_le : Real.log 2 ≤ Real.log ((j : ℝ) + 1) :=
        Real.log_le_log (by norm_num) (by linarith)
      have hhalf : (1 / 2 : ℝ) ^ j = Real.exp (-((j : ℝ) * Real.log 2)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          one_div, Real.log_inv]; congr 1; ring
      rw [hhalf]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc
      ∑ k ∈ block j, term k
          ≤ ∑ k ∈ block j, ((j : ℝ) + 1) ^ ((Ct + 1) * (j : ℝ)) * poissonProb lam (k - 1) :=
            Finset.sum_le_sum hterm_le
      _ = ((j : ℝ) + 1) ^ ((Ct + 1) * (j : ℝ)) * ∑ k ∈ block j, poissonProb lam (k - 1) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ((j : ℝ) + 1) ^ ((Ct + 1) * (j : ℝ)) *
            Real.exp (lam * (u * (1 - Real.log u) - 1)) := by
            rw [← hchernoff_eq]
            exact mul_le_mul_of_nonneg_left hpo_block (Real.rpow_nonneg (by linarith) _)
      _ ≤ (1 / 2 : ℝ) ^ j * (n : ℝ) ^ (-(1 / 20000 : ℝ)) := hexp_comb
  have hgeom : ∑ j ∈ Finset.Icc 3 M, (1 / 2 : ℝ) ^ j ≤ 2 := by
    have hgs := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    exact (hgs.summable.sum_le_tsum (Finset.Icc 3 M) fun _ _ ↦ by positivity).trans_eq
      (by rw [hgs.tsum_eq]; norm_num)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 3 M : Set ℕ) block := fun j₁ _ j₂ _ hne ↦ by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    have h1 := (Finset.mem_filter.mp hk₁).2
    have h2 := (Finset.mem_filter.mp hk₂).2
    have hlt1 : (j₁ : ℝ) < (j₂ : ℝ) + 1 := by nlinarith
    have hlt2 : (j₂ : ℝ) < (j₁ : ℝ) + 1 := by nlinarith
    have h1n : j₁ < j₂ + 1 := by exact_mod_cast hlt1
    have h2n : j₂ < j₁ + 1 := by exact_mod_cast hlt2
    omega
  calc
    ∑ k ∈ I₂, term k
        ≤ ∑ k ∈ (Finset.Icc 3 M).biUnion block, term k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_biU fun k _ _ ↦ hterm_nn k
    _ = ∑ j ∈ Finset.Icc 3 M, ∑ k ∈ block j, term k := Finset.sum_biUnion hdisj
    _ ≤ ∑ j ∈ Finset.Icc 3 M, (1 / 2 : ℝ) ^ j * (n : ℝ) ^ (-(1 / 20000 : ℝ)) :=
          Finset.sum_le_sum hblock_bound
    _ = (∑ j ∈ Finset.Icc 3 M, (1 / 2 : ℝ) ^ j) * (n : ℝ) ^ (-(1 / 20000 : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * (n : ℝ) ^ (-(1 / 20000 : ℝ)) :=
          mul_le_mul_of_nonneg_right hgeom (Real.rpow_nonneg hn_pos.le _)

private lemma bound_S2.{u} :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ (Fq : Type u) [Field Fq] [Fintype Fq] (n : ℕ), N₀ ≤ n →
      ∑ k ∈ (Finset.Icc 1 n).filter
          (fun k : ℕ ↦ (3 / 2 : ℝ) * Real.log n < (k : ℝ) ∧
            (k : ℝ) ≤ Real.sqrt (Fintype.card Fq) * Real.log n),
        |probPermCycleCount n k - probPolyPrimeFactors Fq n k| ≤
          C / ((Fintype.card Fq : ℝ) * Real.sqrt (Real.log n)) := by
  obtain ⟨Ct, hCt_pos, hCt⟩ := theorem_pointwise.{u} (δ := 1 / 5) (by norm_num) (by norm_num)
  obtain ⟨Ch2, hCh2_pos, hCh2⟩ := abs_hFunc_sub_one_le_I2.{u}
  obtain ⟨C6, hC6_pos, hC6⟩ := permCycleCount_sixth_moment_le
  obtain ⟨ctail, hctail_pos, Ctail, hCtail_pos, htail⟩ := permCycleCount_tail_three_halves_log
  set L₀ : ℝ := max 10 (20000 * (Ct + 2))
  set N₀ : ℕ := max 100 (Nat.ceil (Real.exp L₀))
  set KA : ℝ := Ch2 * Real.sqrt (C6 * Ctail) * (1 / (ctail / 2) + 1)
  set KB : ℝ := Ct * 2 * (1 / (1 / 20000 : ℝ) + 1)
  refine ⟨KA + KB, by positivity, N₀, fun Fq _ _ n hn ↦ ?_⟩
  set q : ℝ := (Fintype.card Fq : ℝ)
  set lam : ℝ := Real.log n
  set I₂ := (Finset.Icc 1 n).filter
    (fun k : ℕ ↦ (3 / 2 : ℝ) * lam < (k : ℝ) ∧ (k : ℝ) ≤ Real.sqrt q * lam)
  have hn100 : 100 ≤ n := (le_max_left _ _).trans hn
  have hq2 : (2 : ℝ) ≤ q := card_fq_ge_two Fq
  have hq_pos : 0 < q := by linarith
  have hlam_ge : L₀ ≤ lam := by
    have hceil : Real.exp L₀ ≤ (n : ℝ) :=
      (Nat.le_ceil (Real.exp L₀)).trans (by exact_mod_cast (le_max_right 100 _).trans hn)
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp L₀).symm
      _ ≤ lam := Real.log_le_log (Real.exp_pos L₀) hceil
  have hlam10 : 10 ≤ lam := (le_max_left _ _).trans hlam_ge
  have hlam_pos : 0 < lam := by linarith
  have hterm : ∀ k ∈ I₂,
      |probPermCycleCount n k - probPolyPrimeFactors Fq n k| ≤
        (Ch2 / q) * (probPermCycleCount n k * (((k : ℝ) - 1) / lam) ^ 3) +
        (Ct / q) * (poissonProb lam (k - 1) * ((k : ℝ) / lam ^ 2) *
          ((((k : ℝ) - 1) / lam) + 1) ^ (Ct * (((k : ℝ) - 1) / lam))) := fun k hk ↦ by
    rcases Finset.mem_filter.mp hk with ⟨hkIcc, hlow, hhigh⟩
    rcases Finset.mem_Icc.mp hkIcc with ⟨hk1, hkn⟩
    set r : ℝ := ((k : ℝ) - 1) / lam
    have hr1 : 1 ≤ r := by
      dsimp only [r]; rw [le_div_iff₀ hlam_pos]; linarith
    have hr_sqrt : r ≤ Real.sqrt q := by
      dsimp only [r]; rw [div_le_iff₀ hlam_pos]; linarith
    have hrq : r ≤ q * (1 - (1 / 5 : ℝ)) := hr_sqrt.trans (sqrt_q_le_four_fifths_q Fq)
    have hpt := hCt Fq n k (by omega) hk1 hkn (delta_one_fifth_n_bound hn100)
      (delta_one_fifth_q_bound Fq) hrq
    have hh := hCh2 Fq r hr1 hr_sqrt
    have htri : |probPermCycleCount n k - probPolyPrimeFactors Fq n k| ≤
        probPermCycleCount n k * |hFunc Fq r - 1| +
          |probPolyPrimeFactors Fq n k - probPermCycleCount n k * hFunc Fq r| := by
      rw [abs_sub_comm]
      have hdecomp : probPolyPrimeFactors Fq n k - probPermCycleCount n k =
          probPermCycleCount n k * (hFunc Fq r - 1) +
            (probPolyPrimeFactors Fq n k - probPermCycleCount n k * hFunc Fq r) := by ring
      rw [hdecomp]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (probPermCycleCount_nonneg n k)]
    have h1 : probPermCycleCount n k * |hFunc Fq r - 1| ≤
        (Ch2 / q) * (probPermCycleCount n k * r ^ 3) := by
      calc probPermCycleCount n k * |hFunc Fq r - 1|
          ≤ probPermCycleCount n k * (Ch2 * r ^ 3 / q) :=
            mul_le_mul_of_nonneg_left hh (probPermCycleCount_nonneg n k)
        _ = (Ch2 / q) * (probPermCycleCount n k * r ^ 3) := by ring
    have h2 : Ct * (r + 1) ^ (Ct * r) * poissonProb lam (k - 1) * ((k : ℝ) / (q * lam ^ 2)) =
        (Ct / q) * (poissonProb lam (k - 1) * ((k : ℝ) / lam ^ 2) * (r + 1) ^ (Ct * r)) := by ring
    linarith
  have hpartA := bound_S2_partA (q := q) (by omega : 2 ≤ n) hC6_pos hCtail_pos
    (hC6 n (by omega)) (htail n (by omega))
  have hpartB := bound_S2_partB (q := q) hCt_pos hlam_ge
  have hrA := rpow_neg_le_div_sqrt_log (half_pos hctail_pos) (by omega : 2 ≤ n)
  have hrB := rpow_neg_le_div_sqrt_log (by norm_num : (0 : ℝ) < 1 / 20000) (by omega : 2 ≤ n)
  have hS_A : (Ch2 / q) * (Real.sqrt (C6 * Ctail) * (n : ℝ) ^ (-(ctail / 2))) ≤
      KA / (q * Real.sqrt lam) := by
    calc
      (Ch2 / q) * (Real.sqrt (C6 * Ctail) * (n : ℝ) ^ (-(ctail / 2)))
          ≤ (Ch2 / q) * (Real.sqrt (C6 * Ctail) *
              ((1 / (ctail / 2) + 1) / Real.sqrt lam)) := by gcongr
      _ = KA / (q * Real.sqrt lam) := by dsimp only [KA]; ring
  have hS_B : (Ct / q) * (2 * (n : ℝ) ^ (-(1 / 20000 : ℝ))) ≤
      KB / (q * Real.sqrt lam) := by
    calc
      (Ct / q) * (2 * (n : ℝ) ^ (-(1 / 20000 : ℝ)))
          ≤ (Ct / q) * (2 * ((1 / (1 / 20000 : ℝ) + 1) / Real.sqrt lam)) := by gcongr
      _ = KB / (q * Real.sqrt lam) := by dsimp only [KB]; ring
  calc
    ∑ k ∈ I₂, |probPermCycleCount n k - probPolyPrimeFactors Fq n k|
        ≤ (Ch2 / q) * (∑ k ∈ I₂, probPermCycleCount n k * (((k : ℝ) - 1) / lam) ^ 3) +
          (Ct / q) * (∑ k ∈ I₂, poissonProb lam (k - 1) * ((k : ℝ) / lam ^ 2) *
            ((((k : ℝ) - 1) / lam) + 1) ^ (Ct * (((k : ℝ) - 1) / lam))) := by
          refine (Finset.sum_le_sum hterm).trans_eq ?_
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (Ch2 / q) * (Real.sqrt (C6 * Ctail) * (n : ℝ) ^ (-(ctail / 2))) +
          (Ct / q) * (2 * (n : ℝ) ^ (-(1 / 20000 : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left hpartA (by positivity))
            (mul_le_mul_of_nonneg_left hpartB (by positivity))
    _ ≤ KA / (q * Real.sqrt lam) + KB / (q * Real.sqrt lam) := add_le_add hS_A hS_B
    _ = (KA + KB) / (q * Real.sqrt lam) := by ring

private lemma bound_S3.{u} :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ (Fq : Type u) [Field Fq] [Fintype Fq] (n : ℕ), N₀ ≤ n →
      ∑ k ∈ (Finset.Icc 1 n).filter
          (fun k : ℕ ↦ Real.sqrt (Fintype.card Fq) * Real.log n < (k : ℝ)),
        |probPermCycleCount n k - probPolyPrimeFactors Fq n k| ≤
          C / ((Fintype.card Fq : ℝ) * Real.sqrt (Real.log n)) := by
  obtain ⟨Cp1, hCp1_pos, N1, hN1⟩ := permCycleCount_variance_tail
  obtain ⟨Cp2, hCp2_pos, N2, hN2⟩ := polyPrimeFactors_variance_tail.{u}
  refine ⟨Cp1 + Cp2, by positivity, max 3 (max N1 N2), fun Fq _ _ n hn ↦ ?_⟩
  set q : ℝ := (Fintype.card Fq : ℝ)
  set lam : ℝ := Real.log n
  set I₃ := (Finset.Icc 1 n).filter (fun k : ℕ ↦ Real.sqrt q * lam < (k : ℝ))
  have hq_pos : 0 < q := by linarith [card_fq_ge_two Fq]
  have hlam_ge1 : 1 ≤ lam := by
    have he1 : Real.exp 1 ≤ (n : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left 3 _).trans hn
      linarith [Real.exp_one_lt_d9]
    simpa [lam, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he1
  have hsqrt_le : Real.sqrt lam ≤ lam := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have htri : ∑ k ∈ I₃, |probPermCycleCount n k - probPolyPrimeFactors Fq n k| ≤
      (∑ k ∈ I₃, probPermCycleCount n k) + (∑ k ∈ I₃, probPolyPrimeFactors Fq n k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (probPermCycleCount_nonneg n k),
        abs_of_nonneg (probPolyPrimeFactors_nonneg Fq n k)])
  have h1 := hN1 n ((le_max_left N1 N2).trans ((le_max_right 3 _).trans hn))
    (Fintype.card Fq) Fintype.one_lt_card
  have h2 := hN2 Fq n ((le_max_right N1 N2).trans ((le_max_right 3 _).trans hn))
  calc
    ∑ k ∈ I₃, |probPermCycleCount n k - probPolyPrimeFactors Fq n k|
        ≤ Cp1 / (q * lam) + Cp2 / (q * lam) := htri.trans (add_le_add h1 h2)
    _ = (Cp1 + Cp2) / (q * lam) := by ring
    _ ≤ (Cp1 + Cp2) / (q * Real.sqrt lam) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hsqrt_le hq_pos.le)

/-! ### Large-$n$ lower bound -/

private lemma sum_Icc_two_eq (m : ℕ) (hm : 2 ≤ m) :
    ∑ i ∈ Finset.Icc 2 m, (i : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 - 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; norm_num
    · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), ih (by omega)]
      push_cast; ring

private lemma bound_tv_lower_large.{u} :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ (Fq : Type u) [Field Fq] [Fintype Fq] (n : ℕ), N₀ ≤ n →
      c / ((Fintype.card Fq : ℝ) * Real.sqrt (Real.log n)) ≤ tvDistCyclePrime Fq n := by
  obtain ⟨Ccor, hCcor_pos, hCcor⟩ := corollary_pointwise.{u}
  obtain ⟨c₁, hc₁_pos, _, _, hequiv⟩ := probPermCycleCount_equiv_poissonProb
  obtain ⟨cp, hcp_pos, Np, hpo_low⟩ := poissonProb_lower_near_mean
  set L₀ : ℝ := max 100 ((64 * Ccor / (c₁ * cp)) ^ 2)
  set N₀ : ℕ := max Np (Nat.ceil (Real.exp L₀))
  refine ⟨c₁ * cp / 64, by positivity, N₀, fun Fq _ _ n hn ↦ ?_⟩
  set q : ℝ := (Fintype.card Fq : ℝ)
  set lam : ℝ := Real.log n
  have hq2 : (2 : ℝ) ≤ q := card_fq_ge_two Fq
  have hq_pos : 0 < q := by linarith
  have hlam_ge : L₀ ≤ lam := by
    have hceil : Real.exp L₀ ≤ (n : ℝ) :=
      (Nat.le_ceil (Real.exp L₀)).trans (by exact_mod_cast (le_max_right Np _).trans hn)
    calc L₀ = Real.log (Real.exp L₀) := (Real.log_exp L₀).symm
      _ ≤ lam := Real.log_le_log (Real.exp_pos L₀) hceil
  have hlam100 : 100 ≤ lam := (le_max_left _ _).trans hlam_ge
  have hlam_pos : 0 < lam := by linarith
  have hsqrt_ge10 : 10 ≤ Real.sqrt lam := by
    rw [Real.le_sqrt (by norm_num) hlam_pos.le]; linarith
  have hsqrt_pos : 0 < Real.sqrt lam := by linarith
  have h2lam_le_n : 2 * lam ≤ (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      by_contra h
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast (by linarith : (n : ℝ) ≤ 0))
      simp [lam, hn0] at hlam_pos
    have hsum := Real.sum_le_exp_of_nonneg hlam_pos.le 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, Real.exp_log hn_pos] at hsum
    norm_num at hsum; nlinarith
  have hn2 : 2 ≤ n := by
    have : (2 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  set M : ℕ := Nat.floor (Real.sqrt lam)
  have hM10 : 10 ≤ M := Nat.le_floor hsqrt_ge10
  let kOf : ℕ → ℕ := fun i ↦ Nat.floor lam + 1 + i
  have hkOf_inj : Function.Injective kOf := fun a b h ↦ by dsimp only [kOf] at h; omega
  set S_idx : Finset ℕ := Finset.Icc 2 (M - 2)
  set J : Finset ℕ := S_idx.image kOf
  have hJ_sub : J ⊆ Finset.Icc 1 n := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
    have hi_le : i ≤ M - 2 := (Finset.mem_Icc.mp hi).2
    have hfl_lam : (Nat.floor lam : ℝ) ≤ lam := Nat.floor_le hlam_pos.le
    have hM_le : (M : ℝ) ≤ Real.sqrt lam := Nat.floor_le hsqrt_pos.le
    have hki_le : (kOf i : ℝ) ≤ 2 * lam := by
      dsimp only [kOf]
      have hi_r : (i : ℝ) ≤ (M : ℝ) - 2 := by
        have : (i : ℝ) ≤ ((M - 2 : ℕ) : ℝ) := by exact_mod_cast hi_le
        rwa [Nat.cast_sub (by omega : 2 ≤ M), Nat.cast_ofNat] at this
      have hsq : Real.sqrt lam ≤ lam := by rw [Real.sqrt_le_left hlam_pos.le]; nlinarith
      push_cast; linarith
    have hk_le_n : kOf i ≤ n := by exact_mod_cast (hki_le.trans h2lam_le_n)
    exact Finset.mem_Icc.mpr ⟨by dsimp only [kOf]; omega, hk_le_n⟩
  have hpointwise_i : ∀ i ∈ S_idx,
      (c₁ * cp / (4 * q * lam * Real.sqrt lam)) * (i : ℝ) -
        probPermCycleCount n (kOf i) * (2 * Ccor / (q * lam)) ≤
        |probPermCycleCount n (kOf i) - probPolyPrimeFactors Fq n (kOf i)| := fun i hi ↦ by
    have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
    have hiM : i ≤ M - 2 := (Finset.mem_Icc.mp hi).2
    have hk_mem : kOf i ∈ Finset.Icc 1 n := hJ_sub (Finset.mem_image_of_mem kOf hi)
    have hk1 : 1 ≤ kOf i := (Finset.mem_Icc.mp hk_mem).1
    have hkn : kOf i ≤ n := (Finset.mem_Icc.mp hk_mem).2
    set k : ℕ := kOf i
    set r : ℝ := ((k : ℝ) - 1) / lam
    have hfl_lt : lam - 1 < (Nat.floor lam : ℝ) := by linarith [Nat.lt_floor_add_one lam]
    have hfl_le : (Nat.floor lam : ℝ) ≤ lam := Nat.floor_le hlam_pos.le
    have hi_le_sqrt : (i : ℝ) ≤ Real.sqrt lam :=
      (show (i : ℝ) ≤ (M : ℝ) by exact_mod_cast (by omega : i ≤ M)).trans
        (Nat.floor_le hsqrt_pos.le)
    have hkm1_eq : (k : ℝ) - 1 = (Nat.floor lam : ℝ) + (i : ℝ) := by
      dsimp only [k, kOf]; push_cast; ring
    have hr_ge : 1 + (i : ℝ) / (2 * lam) ≤ r := by
      have hi2_r : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
      dsimp only [r]
      rw [hkm1_eq, le_div_iff₀ hlam_pos]
      have : (1 + (i : ℝ) / (2 * lam)) * lam = lam + (i : ℝ) / 2 := by field_simp [hlam_pos.ne']
      linarith
    have hr1 : 1 ≤ r := by linarith [show (0 : ℝ) ≤ (i : ℝ) / (2 * lam) by positivity]
    have hr32 : r ≤ 3 / 2 := by
      dsimp only [r]
      rw [hkm1_eq, div_le_iff₀ hlam_pos]
      have hsq : Real.sqrt lam ≤ lam / 2 := by
        nlinarith [Real.sq_sqrt hlam_pos.le]
      linarith
    have hk_le_2lam : (k : ℝ) ≤ 2 * lam := by
      have hsq : Real.sqrt lam ≤ lam / 2 := by nlinarith [Real.sq_sqrt hlam_pos.le]
      linarith
    have hp_pos : 0 < probPermCycleCount n k := probPermCycleCount_pos hk1 hkn
    have hcor := hCcor Fq n k hn2 hk1 hkn hr32
    have hcor_mul : |probPolyPrimeFactors Fq n k - probPermCycleCount n k * hFunc Fq r| ≤
        probPermCycleCount n k * (Ccor * (k : ℝ) / (q * lam ^ 2)) := by
      have hdiv_eq : |probPolyPrimeFactors Fq n k / probPermCycleCount n k - hFunc Fq r| =
          |probPolyPrimeFactors Fq n k - probPermCycleCount n k * hFunc Fq r| /
            probPermCycleCount n k := by
        rw [div_sub' hp_pos.ne', abs_div, abs_of_pos hp_pos]
      rw [hdiv_eq, div_le_iff₀ hp_pos] at hcor
      linarith
    have hh_ge : (i : ℝ) / (4 * q * lam) ≤ hFunc Fq r - 1 := by
      have hh := lemma_h_size_ge_one Fq hr1 (by linarith)
      have h1 : (i : ℝ) / (4 * q * lam) ≤ (r - 1) / (2 * q) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul : (i : ℝ) ≤ (r - 1) * (2 * lam) := by
          have hr_sub : (i : ℝ) / (2 * lam) ≤ r - 1 := by linarith
          rwa [div_le_iff₀ (by positivity)] at hr_sub
        nlinarith
      linarith
    have hkm1_nat : k - 1 = Nat.floor lam + i := by dsimp only [k, kOf]; omega
    have hp_ge : c₁ * cp / Real.sqrt lam ≤ probPermCycleCount n k := by
      have heq := (hequiv n k hn2 hk1 hkn hr32).1
      rw [hkm1_nat] at heq
      have hpo := hpo_low n ((le_max_left Np _).trans hn) i hi_le_sqrt
      calc c₁ * cp / Real.sqrt lam = c₁ * (cp / Real.sqrt lam) := by ring
        _ ≤ c₁ * poissonProb lam (Nat.floor lam + i) := mul_le_mul_of_nonneg_left hpo hc₁_pos.le
        _ ≤ probPermCycleCount n k := heq
    have hmain_i : (c₁ * cp / (4 * q * lam * Real.sqrt lam)) * (i : ℝ) ≤
        probPermCycleCount n k * (hFunc Fq r - 1) := by
      calc
        (c₁ * cp / (4 * q * lam * Real.sqrt lam)) * (i : ℝ)
            = (c₁ * cp / Real.sqrt lam) * ((i : ℝ) / (4 * q * lam)) := by ring
        _ ≤ probPermCycleCount n k * (hFunc Fq r - 1) :=
              mul_le_mul hp_ge hh_ge (by positivity) hp_pos.le
    have herr_i : probPermCycleCount n k * (Ccor * (k : ℝ) / (q * lam ^ 2)) ≤
        probPermCycleCount n k * (2 * Ccor / (q * lam)) := by
      refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        Ccor * (k : ℝ) * (q * lam) ≤ Ccor * (2 * lam) * (q * lam) := by gcongr
        _ = 2 * Ccor * (q * lam ^ 2) := by ring
    have hh_nn : 0 ≤ hFunc Fq r - 1 := le_trans (by positivity) hh_ge
    have hrev : probPermCycleCount n k * (hFunc Fq r - 1) -
        |probPolyPrimeFactors Fq n k - probPermCycleCount n k * hFunc Fq r| ≤
        |probPermCycleCount n k - probPolyPrimeFactors Fq n k| := by
      have htri := abs_add_le
        (probPolyPrimeFactors Fq n k - probPermCycleCount n k)
        (probPermCycleCount n k * hFunc Fq r - probPolyPrimeFactors Fq n k)
      have hsum_eq : (probPolyPrimeFactors Fq n k - probPermCycleCount n k) +
          (probPermCycleCount n k * hFunc Fq r - probPolyPrimeFactors Fq n k) =
          probPermCycleCount n k * (hFunc Fq r - 1) := by ring
      rw [hsum_eq, abs_of_nonneg (mul_nonneg hp_pos.le hh_nn),
        abs_sub_comm (probPolyPrimeFactors Fq n k) (probPermCycleCount n k),
        abs_sub_comm (probPermCycleCount n k * hFunc Fq r)] at htri
      linarith
    linarith
  have hsum_J : ∑ i ∈ S_idx,
      ((c₁ * cp / (4 * q * lam * Real.sqrt lam)) * (i : ℝ) -
        probPermCycleCount n (kOf i) * (2 * Ccor / (q * lam))) ≤
      ∑ k ∈ J, |probPermCycleCount n k - probPolyPrimeFactors Fq n k| := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hkOf_inj h)]
    exact Finset.sum_le_sum hpointwise_i
  have hsum_i_ge : (1 / 4 : ℝ) * lam ≤ ∑ i ∈ S_idx, (i : ℝ) := by
    rw [sum_Icc_two_eq (M - 2) (by omega)]
    have hM_gt : Real.sqrt lam - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one (Real.sqrt lam)]
    have hcast : ((M - 2 : ℕ) : ℝ) = (M : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ M), Nat.cast_ofNat]
    rw [hcast]
    have hsq : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt hlam_pos.le
    nlinarith
  have hmain_sum : (c₁ * cp / 16) / (q * Real.sqrt lam) ≤
      (c₁ * cp / (4 * q * lam * Real.sqrt lam)) * ∑ i ∈ S_idx, (i : ℝ) := by
    calc
      (c₁ * cp / 16) / (q * Real.sqrt lam)
          = (c₁ * cp / (4 * q * lam * Real.sqrt lam)) * ((1 / 4 : ℝ) * lam) := by
            field_simp [hq_pos.ne', hlam_pos.ne', hsqrt_pos.ne']; ring
      _ ≤ (c₁ * cp / (4 * q * lam * Real.sqrt lam)) * ∑ i ∈ S_idx, (i : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_i_ge (by positivity)
  have herr_sum : ∑ i ∈ S_idx, probPermCycleCount n (kOf i) * (2 * Ccor / (q * lam)) ≤
      2 * Ccor / (q * lam) := by
    rw [← Finset.sum_mul, ← Finset.sum_image (s := S_idx) (f := probPermCycleCount n)
      (g := kOf) (fun a _ b _ h ↦ hkOf_inj h)]
    have hJ_range : J ⊆ Finset.range (n + 1) := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (hJ_sub hk)).2)
    have hle1 : ∑ k ∈ J, probPermCycleCount n k ≤ 1 := by
      rw [← sum_probPermCycleCount_eq_one n]
      exact Finset.sum_le_sum_of_subset_of_nonneg hJ_range fun k _ _ ↦ probPermCycleCount_nonneg n k
    simpa using mul_le_mul_of_nonneg_right hle1 (by positivity : 0 ≤ 2 * Ccor / (q * lam))
  have herr_small : 2 * Ccor / (q * lam) ≤ (c₁ * cp / 32) / (q * Real.sqrt lam) := by
    have hsqrt_big : 64 * Ccor / (c₁ * cp) ≤ Real.sqrt lam := by
      rw [Real.le_sqrt (by positivity) hlam_pos.le]
      exact (le_max_right _ _).trans hlam_ge
    have hmul : 64 * Ccor ≤ Real.sqrt lam * (c₁ * cp) := (div_le_iff₀ (by positivity)).mp hsqrt_big
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam_pos.le
    calc
      2 * Ccor * (q * Real.sqrt lam)
          = (64 * Ccor) * (q * Real.sqrt lam / 32) := by ring
      _ ≤ (Real.sqrt lam * (c₁ * cp)) * (q * Real.sqrt lam / 32) := by gcongr
      _ = (c₁ * cp / 32) * (q * (Real.sqrt lam * Real.sqrt lam)) := by ring
      _ = (c₁ * cp / 32) * (q * lam) := by rw [hsq]
  have hJ_le_all : ∑ k ∈ J, |probPermCycleCount n k - probPolyPrimeFactors Fq n k| ≤
      ∑ k ∈ Finset.Icc 1 n, |probPermCycleCount n k - probPolyPrimeFactors Fq n k| :=
    Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun _ _ _ ↦ abs_nonneg _
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_J
  have hfrac : (1 / 2 : ℝ) * ((c₁ * cp / 16) / (q * Real.sqrt lam) -
      (c₁ * cp / 32) / (q * Real.sqrt lam)) = (c₁ * cp / 64) / (q * Real.sqrt lam) := by ring
  rw [tvDistCyclePrime_def]
  linarith

/-! ### Public Corollaries and Non-Vacuity Witness -/

/-- **Corollary 1.2** (`cor:tv`, Elboim–Gorodetsky `arXiv:2008.05778`):
there exist absolute constants $c, C > 0$ such that for every finite field $\mathbb{F}_q$ and
every integer $n \ge 2$,
$$\frac{c}{q \sqrt{\log n}} \le d_{\mathrm{TV}}(\mu_{K,n}, \mu_{\Omega,n})
  \le \frac{C}{q \sqrt{\log n}}.$$ -/
theorem corollary_tv.{u} :
    ∃ c > 0, ∃ C > 0, ∀ (Fq : Type u) [Field Fq] [Fintype Fq] (n : ℕ), 2 ≤ n →
      c / ((Fintype.card Fq : ℝ) * Real.sqrt (Real.log n)) ≤ tvDistCyclePrime Fq n ∧
      tvDistCyclePrime Fq n ≤ C / ((Fintype.card Fq : ℝ) * Real.sqrt (Real.log n)) := by
  obtain ⟨C1, hC1_pos, hS1⟩ := bound_S1.{u}
  obtain ⟨C2, hC2_pos, N2, hS2⟩ := bound_S2.{u}
  obtain ⟨C3, hC3_pos, N3, hS3⟩ := bound_S3.{u}
  obtain ⟨cL, hcL_pos, NL, hLow⟩ := bound_tv_lower_large.{u}
  set N₀ : ℕ := max (max 100 N2) (max N3 NL)
  obtain ⟨C_small, hC_small_pos, hSmall_up⟩ := exists_tv_upper_small_n.{u} N₀
  obtain ⟨c_small, hc_small_pos, hSmall_low⟩ := exists_tv_lower_small_n.{u} N₀
  refine ⟨min cL c_small, lt_min hcL_pos hc_small_pos,
    max ((C1 + C2 + C3) / 2) C_small,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), fun Fq _ _ n hn ↦ ?_⟩
  have hq_pos : (0 : ℝ) < (Fintype.card Fq : ℝ) := by linarith [card_fq_ge_two Fq]
  have hsqrt_pos : 0 < Real.sqrt (Real.log n) :=
    Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
  by_cases hn_ge : N₀ ≤ n
  · refine ⟨?_, ?_⟩
    · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (hLow Fq n ((le_max_right N3 NL).trans ((le_max_right _ _).trans hn_ge)))
    · set q : ℝ := (Fintype.card Fq : ℝ)
      set lam : ℝ := Real.log n
      let f : ℕ → ℝ := fun k ↦ |probPermCycleCount n k - probPolyPrimeFactors Fq n k|
      have hpart : ∑ k ∈ Finset.Icc 1 n, f k ≤
          (∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ (k : ℝ) ≤ (3 / 2 : ℝ) * lam), f k) +
          (∑ k ∈ (Finset.Icc 1 n).filter
              (fun k : ℕ ↦ (3 / 2 : ℝ) * lam < (k : ℝ) ∧ (k : ℝ) ≤ Real.sqrt q * lam), f k) +
          (∑ k ∈ (Finset.Icc 1 n).filter (fun k : ℕ ↦ Real.sqrt q * lam < (k : ℝ)), f k) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n)
          (fun k : ℕ ↦ (k : ℝ) ≤ (3 / 2 : ℝ) * lam)]
        rw [add_assoc]
        refine add_le_add le_rfl ?_
        rw [← Finset.sum_filter_add_sum_filter_not
          ((Finset.Icc 1 n).filter fun k : ℕ ↦ ¬((k : ℝ) ≤ (3 / 2 : ℝ) * lam))
          (fun k : ℕ ↦ (k : ℝ) ≤ Real.sqrt q * lam)]
        refine add_le_add ?_ ?_
        · refine le_of_eq (Finset.sum_congr ?_ fun _ _ ↦ rfl)
          ext k; simp only [Finset.mem_filter, not_le, and_assoc]
        · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
          intro k hk
          simp only [Finset.mem_filter, not_le] at hk ⊢
          exact ⟨hk.1.1, hk.2⟩
      have h1 := hS1 Fq n ((le_max_left 100 N2).trans ((le_max_left _ _).trans hn_ge))
      have h2 := hS2 Fq n ((le_max_right 100 N2).trans ((le_max_left _ _).trans hn_ge))
      have h3 := hS3 Fq n ((le_max_left N3 NL).trans ((le_max_right _ _).trans hn_ge))
      rw [tvDistCyclePrime_def]
      calc
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, f k
            ≤ (1 / 2 : ℝ) * (C1 / (q * Real.sqrt lam) + C2 / (q * Real.sqrt lam) +
                C3 / (q * Real.sqrt lam)) := by
              refine mul_le_mul_of_nonneg_left (hpart.trans ?_) (by norm_num)
              exact add_le_add (add_le_add h1 h2) h3
        _ = ((C1 + C2 + C3) / 2) / (q * Real.sqrt lam) := by ring
        _ ≤ max ((C1 + C2 + C3) / 2) C_small / (q * Real.sqrt lam) :=
              div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · refine ⟨(div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        (hSmall_low Fq n hn (not_le.mp hn_ge)),
      (hSmall_up Fq n hn (not_le.mp hn_ge)).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-- **Corollary 1.2** (`cor:tv`, measure-theoretic form): matching two-sided bounds on
$\frac{1}{2} d_{\mathrm{TV}}^{\mathrm{Mathlib}}(\mu_{K,n}, \mu_{\Omega,n}) =
\Theta\bigl(\frac{1}{q \sqrt{\log n}}\bigr)$ via `MeasureTheory.tvDist`. -/
theorem corollary_tv_measure.{u} :
    ∃ c > 0, ∃ C > 0, ∀ (Fq : Type u) [Field Fq] [Fintype Fq] (n : ℕ), 2 ≤ n →
      c / ((Fintype.card Fq : ℝ) * Real.sqrt (Real.log n)) ≤
        (1 / 2 : ℝ) * MeasureTheory.tvDist (distPermCycleCount n) (distPolyPrimeFactors Fq n) ∧
      (1 / 2 : ℝ) * MeasureTheory.tvDist (distPermCycleCount n) (distPolyPrimeFactors Fq n) ≤
        C / ((Fintype.card Fq : ℝ) * Real.sqrt (Real.log n)) := by
  obtain ⟨c, hc, C, hC, h⟩ := corollary_tv.{u}
  refine ⟨c, hc, C, hC, fun Fq _ _ n hn ↦ ?_⟩
  rw [← tvDistCyclePrime_eq_half_tvDist Fq (by omega : 1 ≤ n)]
  exact h Fq n hn

/-- Joint non-vacuity sanity check: the concrete finite field $\mathbb{F}_2 = \mathrm{ZMod}\, 2$
with $n = 100$, $k = 5$, and $\delta = 1/5$ simultaneously satisfies all hypotheses of
`theorem_pointwise`, `corollary_pointwise`, and `corollary_tv`. -/
theorem exists_main_theorem_witness :
    let Fq := ZMod 2
    let δ : ℝ := 1 / 5
    let n : ℕ := 100
    let k : ℕ := 5
    let r : ℝ := ((k : ℝ) - 1) / Real.log n
    Fintype.card Fq = 2 ∧
    Nonempty (Field Fq) ∧
    0 < δ ∧ δ < 1 ∧
    2 ≤ n ∧ 1 ≤ k ∧ k ≤ n ∧
    4 * (1 - δ) / δ ^ 2 ≤ (n : ℝ) ∧
    (1 - δ) ^ (-2 : ℝ) ≤ (Fintype.card Fq : ℝ) ∧
    r ≤ 3 / 2 ∧
    r ≤ (Fintype.card Fq : ℝ) * (1 - δ) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hexp3 : Real.exp 3 < 100 := by
    have he1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlog100 : (3 : ℝ) < Real.log 100 := by
    rw [show (3 : ℝ) = Real.log (Real.exp 3) from (Real.log_exp 3).symm]
    exact Real.log_lt_log (Real.exp_pos 3) hexp3
  have hr_le32 : (((5 : ℕ) : ℝ) - 1) / Real.log (100 : ℕ) ≤ 3 / 2 := by
    norm_num
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨hcard, ⟨inferInstance⟩, by norm_num, by norm_num, by omega, by omega, by omega,
    delta_one_fifth_n_bound (by omega), ?_, hr_le32, ?_⟩
  · simpa using delta_one_fifth_q_bound (ZMod 2)
  · rw [hcard]; norm_num; linarith

end Papers.arxiv_2008_05778

end
