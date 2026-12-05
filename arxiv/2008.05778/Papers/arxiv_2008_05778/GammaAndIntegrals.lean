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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2008_05778.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Gamma Bounds, Contour Integral Estimates, and Hwang's Asymptotic Formula

This module formalizes Section 2.4 (Lemmas 2.6–2.8) and Hwang's saddle-point asymptotic formula
(equation (1.5)) from Elboim and Gorodetsky (`arXiv:2008.05778`):

* `differentiable_invZGamma`, `lemma_gamma`, `lemma_gamma_deriv2`: entirety and uniform growth
  bounds $|G(z)|, |G'(z)|, |G''(z)| \le C (A + 1)^{C A}$ for $G(z) = 1 / \Gamma(z + 1)$ on
  $|z| \le A$ (Lemma 2.6).
* `lemma_binom_and_gamma`: uniform Stirling comparison between the generalized binomial
  coefficient $\binom{n + z - 1}{n}$ and $n^{z - 1} / \Gamma(z)$ (Lemma 2.7).
* `lemma_3integrals_one`, `lemma_3integrals_gamma`, `circleIntegral_cpow_div_pow`,
  `lemma_3integrals_vanish`: circle integral estimates and exact evaluations on $|z| = r$ with
  $r = (k - 1) / \log n$ (Lemma 2.8).
* `hwang_genBinom_asymptotic`: Hwang's saddle-point asymptotic formula for the Cauchy integral
  of $\binom{n + z - 1}{n} / z^{k + 1}$.
-/

public section

namespace Papers.arxiv_2008_05778

open scoped BigOperators Real
open Complex MeasureTheory Metric Set

/-! ### Helper inequalities and elementary bounds -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)

private lemma two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    (2 : ℝ) ^ k ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num) h2 k
    _ = Real.exp k := by rw [← Real.exp_nat_mul]; simp

private lemma cube_add_one_le_exp {A : ℝ} (hA : 0 ≤ A) : (A + 1) ^ 3 ≤ Real.exp (3 * A) := by
  have hlog : Real.log (A + 1) ≤ A := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < A + 1)]
  calc
    (A + 1) ^ 3 = Real.exp (3 * Real.log (A + 1)) := by
      rw [← Real.exp_log (by linarith : 0 < A + 1), ← Real.exp_nat_mul]; norm_num
    _ ≤ Real.exp (3 * A) := Real.exp_le_exp.mpr (by linarith)

private lemma exp_lin_log_le_const_mul_rpow {K M B A : ℝ} (hM : 0 ≤ M)
    (hA : 0 ≤ A) :
    Real.exp (K * A * Real.log (A + 1) + M * A + B) ≤
      Real.exp (M + B) * (A + 1) ^ ((K + 2 * M) * A) := by
  have hA1 : 0 < A + 1 := by linarith
  have hlog : 0 ≤ Real.log (A + 1) := Real.log_nonneg (by linarith)
  rw [Real.rpow_def_of_pos hA1, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hexpand : Real.log (A + 1) * ((K + 2 * M) * A) =
      K * A * Real.log (A + 1) + 2 * M * A * Real.log (A + 1) := by ring
  rw [hexpand]
  by_cases hle : A ≤ 1
  · nlinarith [mul_nonneg hA hlog]
  · have hgt : 1 < A := not_le.mp hle
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (A + 1) :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) (by linarith))
    have hMA : M * A ≤ 2 * M * A * Real.log (A + 1) := by
      have : 1 ≤ 2 * Real.log (A + 1) := by linarith
      nlinarith [mul_nonneg hM hA]
    linarith

private lemma abs_arg_lt_pi_div_two_of_re_pos {s : ℂ} (hs : 0 < s.re) : |s.arg| < Real.pi / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs)

private lemma norm_sin_le_exp_abs_im (u : ℂ) : ‖Complex.sin u‖ ≤ Real.exp |u.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (u * I)‖ = Real.exp (-u.im) := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have h2 : ‖Complex.exp (-u * I)‖ = Real.exp u.im := by
    rw [Complex.norm_exp]; simp [Complex.mul_re]
  have htri : ‖Complex.exp (-u * I) - Complex.exp (u * I)‖ ≤
      Real.exp |u.im| + Real.exp |u.im| :=
    (norm_sub_le _ _).trans (by
      rw [h1, h2]
      exact add_le_add (Real.exp_le_exp.mpr (le_abs_self _))
        (Real.exp_le_exp.mpr (neg_le_abs _)))
  linarith

private lemma harmonic_sum_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1)) ≤ 1 + Real.log n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      rw [Finset.sum_range_succ]
      have hpos1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
      rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
      have hsub : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 =
          -((1 : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) := by push_cast; field_simp; ring
      linarith [ih (Nat.succ_le_succ (Nat.zero_le k))]

private lemma inv_Gamma_eq_mul_invZGamma (z : ℂ) : (Complex.Gamma z)⁻¹ = z * invZGamma z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [invZGamma_eq_of_ne_zero hz, mul_inv, mul_inv_cancel_left₀ hz]

private lemma factorial_le_stirling_upper {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  have hanti : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.stirlingSeq_one] at hanti
  have hden_pos : 0 < Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) *
      (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by positivity
  change ((k + 1).factorial : ℝ) / (Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) *
    (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) ≤ _ at hanti
  rw [div_le_iff₀ hden_pos] at hanti
  have hcalc : Real.exp 1 / Real.sqrt 2 *
      (Real.sqrt (2 * ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1)) =
      Real.exp 1 * Real.sqrt ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) := by
    rw [Real.sqrt_mul (by norm_num)]
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  exact hanti.trans_eq hcalc

private lemma continuous_cpow_nat_sub_one {n : ℕ} (hn : 1 ≤ n) :
    Continuous (fun z : ℂ ↦ (n : ℂ) ^ (z - 1)) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (fun z : ℂ ↦ (n : ℂ) ^ (z - 1)) =
      fun z : ℂ ↦ Complex.exp ((z - 1) * Complex.log (n : ℂ)) := by
    ext z; rw [Complex.cpow_def_of_ne_zero hn_ne, mul_comm]
  rw [heq]; fun_prop

private lemma norm_cpow_nat_sub_one {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ‖(n : ℂ) ^ (z - 1)‖ = (n : ℝ) ^ (z.re - 2) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
  have hre : (z - 1).re = (z.re - 2) + 1 := by simp; ring
  rw [hre, Real.rpow_add hn_pos, Real.rpow_one]

/-! ### Section 1: Lemma 2.6 (`lem:gamma`) — Entirety and growth of $G(z) = 1 / \Gamma(z + 1)$ -/

/-- The reciprocal Gamma function `invZGamma z = 1 / Γ(z + 1)` is entire on $\mathbb{C}$. -/
theorem differentiable_invZGamma : Differentiable ℂ invZGamma := by
  have heq : invZGamma = fun w : ℂ ↦ (Complex.Gamma (w + 1))⁻¹ := funext invZGamma_def
  rw [heq]
  intro z
  have hinv : DifferentiableAt ℂ (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) (z + 1) := by
    by_cases h : ∃ m : ℕ, z + 1 = -(m : ℂ)
    · rcases h with ⟨m, hm⟩
      rw [hm]
      exact (Complex.hasDerivAt_inv_Gamma_neg_nat m).differentiableAt
    · push Not at h
      exact (Complex.differentiableAt_Gamma (z + 1) h).inv (Complex.Gamma_ne_zero h)
  exact DifferentiableAt.comp (g := fun s : ℂ ↦ (Complex.Gamma s)⁻¹) (f := fun w : ℂ ↦ w + 1) z
    hinv (differentiableAt_id.add (differentiableAt_const 1))

private lemma norm_invZGamma_le_exp {A : ℝ} (hA : 0 ≤ A) {z : ℂ} (hz : ‖z‖ ≤ A) :
    ‖invZGamma z‖ ≤ Real.exp (A * Real.log (A + 1) + 6 * A + 8) := by
  have hlogA1 : 0 ≤ Real.log (A + 1) := Real.log_nonneg (by linarith)
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  by_cases hre : (1 / 2 : ℝ) ≤ (z + 1).re
  · set s : ℂ := z + 1
    have hs_re : 0 < s.re := by linarith
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_re
    have hs_norm_ge : (1 / 2 : ℝ) ≤ ‖s‖ := hre.trans (Complex.re_le_norm s)
    have hs_norm_le : ‖s‖ ≤ A + 1 := (norm_add_le z 1).trans (by simpa using hz)
    have harg : |s.arg| ≤ Real.pi - Real.pi / 2 := by
      linarith [abs_arg_lt_pi_div_two_of_re_pos hs_re]
    have hstir := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := s) (δ := Real.pi / 2)
      (by positivity) (by linarith [Real.pi_pos]) harg hs0
    rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hstir
    have herr : 2 / ‖s‖ ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hGs_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ by
      have : s.re = -(m : ℝ) := by simpa using congrArg Complex.re hm
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hterm1 : -((s.re - 1 / 2) * Real.log ‖s‖) ≤ 1 := by
      by_cases h1 : 1 ≤ ‖s‖
      · linarith [mul_nonneg (by linarith : 0 ≤ s.re - 1 / 2) (Real.log_nonneg h1)]
      · have hlt : ‖s‖ < 1 := not_le.mp h1
        have hlog2 : -Real.log 2 ≤ Real.log ‖s‖ := by
          rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by linarith)
        have hlog2_le : Real.log 2 ≤ 1 :=
          (Real.log_le_log (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])).trans_eq
            (Real.log_exp 1)
        nlinarith [Complex.re_le_norm s]
    have hterm2 : s.im * s.arg ≤ 2 * (A + 1) := by
      have him : |s.im| ≤ A + 1 := (Complex.abs_im_le_norm s).trans hs_norm_le
      calc
        s.im * s.arg ≤ |s.im| * |s.arg| := by rw [← abs_mul]; exact le_abs_self _
        _ ≤ (A + 1) * (Real.pi / 2) :=
          mul_le_mul him (by linarith) (abs_nonneg _) (by linarith)
        _ ≤ 2 * (A + 1) := by nlinarith
    have hlog2pi : 0 ≤ Real.log (2 * Real.pi) :=
      Real.log_nonneg (by linarith [Real.pi_gt_three])
    rw [invZGamma_def, norm_inv]
    calc
      ‖Complex.Gamma s‖⁻¹ = Real.exp (-Real.log ‖Complex.Gamma s‖) := by
        rw [Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hGs_ne)]
      _ ≤ Real.exp (A * Real.log (A + 1) + 6 * A + 8) := by
        apply Real.exp_le_exp.mpr
        have hre_le : s.re ≤ A + 1 := (Complex.re_le_norm s).trans hs_norm_le
        linarith [(abs_le.mp hstir).1, mul_nonneg hA hlogA1]
  · have hre_lt : (z + 1).re < 1 / 2 := not_le.mp hre
    set w : ℂ := -z
    have hw_re : (1 / 2 : ℝ) < w.re := by simp [w] at *; linarith
    have hw_re_pos : 0 < w.re := by linarith
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_re_pos
    have hw_norm_ge : (1 / 2 : ℝ) < ‖w‖ := hw_re.trans_le (Complex.re_le_norm w)
    have hw_norm_le : ‖w‖ ≤ A := by simpa [w] using hz
    by_cases hsin : Complex.sin (Real.pi * (z + 1)) = 0
    · rw [Complex.sin_eq_zero_iff] at hsin
      rcases hsin with ⟨k, hk⟩
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hz1 : z + 1 = (k : ℂ) := mul_left_cancel₀ hpi_ne (by linear_combination hk)
      have hk_nonpos : k ≤ 0 := by
        have hkre : (k : ℝ) < 1 / 2 := by
          have h := congrArg Complex.re hz1
          rw [Complex.intCast_re] at h; linarith
        by_contra hgt
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (not_le.mp hgt)
        linarith
      have hz_neg : z + 1 = -((-k).toNat : ℂ) := by
        rw [hz1]
        have hk_eq : k = -((-k).toNat : ℤ) := by omega
        conv_lhs => rw [hk_eq]
        push_cast; ring
      rw [invZGamma_def, hz_neg, Complex.Gamma_neg_nat_eq_zero, inv_zero, norm_zero]
      exact (Real.exp_pos _).le
    · have hrefl := Complex.Gamma_mul_Gamma_one_sub (z + 1)
      have h1sub : (1 : ℂ) - (z + 1) = w := by simp [w]
      rw [h1sub] at hrefl
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hinv_eq : invZGamma z = Complex.sin (Real.pi * (z + 1)) / Real.pi * Complex.Gamma w := by
        rw [invZGamma_def]
        apply inv_eq_of_mul_eq_one_right
        calc
          Complex.Gamma (z + 1) * (Complex.sin (Real.pi * (z + 1)) / Real.pi * Complex.Gamma w)
              = (Complex.Gamma (z + 1) * Complex.Gamma w) *
                  (Complex.sin (Real.pi * (z + 1)) / Real.pi) := by ring
          _ = ((Real.pi : ℂ) / Complex.sin (Real.pi * (z + 1))) *
                (Complex.sin (Real.pi * (z + 1)) / Real.pi) := by rw [hrefl]
          _ = 1 := by field_simp
      have harg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
        linarith [abs_arg_lt_pi_div_two_of_re_pos hw_re_pos]
      have hstir := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := w) (δ := Real.pi / 2)
        (by positivity) (by linarith [Real.pi_pos]) harg hw0
      rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hstir
      have herr : 2 / ‖w‖ ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      have hterm1 : (w.re - 1 / 2) * Real.log ‖w‖ ≤ A * Real.log (A + 1) := by
        by_cases h1 : 1 ≤ ‖w‖
        · exact mul_le_mul (by linarith [Complex.re_le_norm w])
            (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg h1) hA
        · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith)
            (Real.log_nonpos (by linarith) (not_le.mp h1).le)).trans (mul_nonneg hA hlogA1)
      have hterm2 : -w.im * w.arg ≤ (Real.pi / 2) * A := by
        have him : |w.im| ≤ A := (Complex.abs_im_le_norm w).trans hw_norm_le
        calc
          -w.im * w.arg ≤ |w.im| * |w.arg| := by
            rw [← abs_mul, ← abs_neg]; simpa [neg_mul] using le_abs_self (-(w.im * w.arg))
          _ ≤ A * (Real.pi / 2) := mul_le_mul him (by linarith) (abs_nonneg _) hA
          _ = (Real.pi / 2) * A := mul_comm _ _
      have hlog2pi : Real.log (2 * Real.pi) / 2 ≤ 4 := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hGw_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ by
        have : w.re = -(m : ℝ) := by simpa using congrArg Complex.re hm
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hGw_le : ‖Complex.Gamma w‖ ≤
          Real.exp (A * Real.log (A + 1) + (Real.pi / 2) * A + 8) := by
        rw [← Real.exp_log (norm_pos_iff.mpr hGw_ne)]
        apply Real.exp_le_exp.mpr
        linarith [(abs_le.mp hstir).2]
      have hsin_le :
          ‖Complex.sin (Real.pi * (z + 1)) / (Real.pi : ℂ)‖ ≤ Real.exp (Real.pi * A) := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        have him : |(Real.pi * (z + 1)).im| ≤ Real.pi * A := by
          have : (Real.pi * (z + 1)).im = Real.pi * z.im := by simp
          rw [this, abs_mul, abs_of_pos Real.pi_pos]
          exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm z).trans hz) Real.pi_pos.le
        calc
          ‖Complex.sin (Real.pi * (z + 1))‖ / Real.pi
              ≤ ‖Complex.sin (Real.pi * (z + 1))‖ :=
            div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])
          _ ≤ Real.exp (Real.pi * A) := (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr him)
      rw [hinv_eq, norm_mul]
      calc
        ‖Complex.sin (Real.pi * (z + 1)) / (Real.pi : ℂ)‖ * ‖Complex.Gamma w‖
            ≤ Real.exp (Real.pi * A) *
                Real.exp (A * Real.log (A + 1) + (Real.pi / 2) * A + 8) :=
          mul_le_mul hsin_le hGw_le (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (A * Real.log (A + 1) + (3 * Real.pi / 2) * A + 8) := by
          rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (A * Real.log (A + 1) + 6 * A + 8) := Real.exp_le_exp.mpr (by nlinarith)

private lemma norm_invZGamma_sphere_bound {A : ℝ} (hA : 0 ≤ A) {z w : ℂ}
    (hz : ‖z‖ ≤ A) (hw : w ∈ Metric.sphere z 1) :
    ‖invZGamma w‖ ≤ Real.exp 25 * (A + 1) ^ (28 * A) := by
  have hw_le : ‖w‖ ≤ A + 1 := by
    have hdist : ‖w - z‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    calc
      ‖w‖ = ‖(w - z) + z‖ := by ring_nf
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ A + 1 := by linarith
  have hbound := norm_invZGamma_le_exp (A := A + 1) (by linarith) hw_le
  have hlogA1 : 0 ≤ Real.log (A + 1) := Real.log_nonneg (by linarith)
  rw [Real.rpow_def_of_pos (by linarith : 0 < A + 1), ← Real.exp_add]
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  by_cases hle : A ≤ 1
  · have hlog3 : Real.log (A + 1 + 1) ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < A + 1 + 1)]
    nlinarith [mul_nonneg hA hlogA1]
  · have hgt : 1 < A := not_le.mp hle
    have hlog_sq : Real.log (A + 1 + 1) ≤ 2 * Real.log (A + 1) := by
      calc
        Real.log (A + 1 + 1) ≤ Real.log ((A + 1) ^ 2) :=
          Real.log_le_log (by linarith) (by nlinarith)
        _ = 2 * Real.log (A + 1) := by rw [Real.log_pow]; norm_num
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log (A + 1) :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) (by linarith))
    have hmul1 : (A + 1) * Real.log (A + 1 + 1) ≤ 4 * A * Real.log (A + 1) := by nlinarith
    have hmul2 : 6 * (A + 1) ≤ 24 * A * Real.log (A + 1) := by nlinarith
    linarith

/-- Lemma 2.6 (`lem:gamma`): uniform upper bounds for $|G(z)|$ and $|G'(z)|$ on $|z| \le A$,
where $G(z) = 1 / \Gamma(z + 1)$. -/
theorem lemma_gamma :
    ∃ C > 0, ∀ (A : ℝ), 0 ≤ A → ∀ (z : ℂ), ‖z‖ ≤ A →
      ‖invZGamma z‖ ≤ C * (A + 1) ^ (C * A) ∧ ‖deriv invZGamma z‖ ≤ C * (A + 1) ^ (C * A) := by
  refine ⟨max (2 * Real.exp 25) 28, by positivity, fun A hA z hz ↦ ?_⟩
  set C : ℝ := max (2 * Real.exp 25) 28
  have hC1 : Real.exp 25 ≤ C :=
    (by linarith [Real.exp_pos (25 : ℝ)] : Real.exp 25 ≤ 2 * Real.exp 25).trans (le_max_left _ _)
  have hmono : Real.exp 25 * (A + 1) ^ (28 * A) ≤ C * (A + 1) ^ (C * A) :=
    mul_le_mul hC1 (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hA))
      (Real.rpow_nonneg (by linarith) _) (by positivity)
  have hdiff : DiffContOnCl ℂ invZGamma (Metric.ball z 1) :=
    differentiable_invZGamma.differentiableOn.diffContOnCl
  have h0 : ‖invZGamma z‖ ≤ Real.exp 25 * (A + 1) ^ (28 * A) := by
    simpa using Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0 one_pos hdiff
      (fun w hw ↦ norm_invZGamma_sphere_bound hA hz hw)
  have h1 : ‖deriv invZGamma z‖ ≤ Real.exp 25 * (A + 1) ^ (28 * A) := by
    simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hdiff
      (fun w hw ↦ norm_invZGamma_sphere_bound hA hz hw)
  exact ⟨h0.trans hmono, h1.trans hmono⟩

/-- Second-derivative companion to Lemma 2.6: uniform upper bound for $|G''(z)|$ on
$|z| \le A$. -/
theorem lemma_gamma_deriv2 :
    ∃ C > 0, ∀ (A : ℝ), 0 ≤ A → ∀ (z : ℂ), ‖z‖ ≤ A →
      ‖iteratedDeriv 2 invZGamma z‖ ≤ C * (A + 1) ^ (C * A) := by
  refine ⟨max (2 * Real.exp 25) 28, by positivity, fun A hA z hz ↦ ?_⟩
  set C : ℝ := max (2 * Real.exp 25) 28
  have hdiff : DiffContOnCl ℂ invZGamma (Metric.ball z 1) :=
    differentiable_invZGamma.differentiableOn.diffContOnCl
  have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 one_pos hdiff
    (fun w hw ↦ norm_invZGamma_sphere_bound hA hz hw)
  have h2' : ‖iteratedDeriv 2 invZGamma z‖ ≤ 2 * Real.exp 25 * (A + 1) ^ (28 * A) := by
    have hfac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hfac, one_pow, div_one] at h2
    linarith
  exact h2'.trans (mul_le_mul (le_max_left _ _)
    (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hA))
    (Real.rpow_nonneg (by linarith) _) (by positivity))

/-! ### Section 2: Lemma 2.7 (`lem:binom and gamma`) — Stirling comparison for `genBinom` -/

private lemma genBinom_eq_Gamma_div {n : ℕ} {z : ℂ} (hz : ∀ m : ℕ, z ≠ -(m : ℂ)) :
    genBinom n z =
      Complex.Gamma ((n : ℂ) + z) / (Complex.Gamma ((n : ℂ) + 1) * Complex.Gamma z) := by
  rw [genBinom_eq_prod, Complex.Gamma_nat_eq_factorial]
  have hprod : Complex.Gamma ((n : ℂ) + z) =
      (∏ j ∈ Finset.range n, (z + (j : ℂ))) * Complex.Gamma z := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, Nat.cast_succ]
      have hne : z + (k : ℂ) ≠ 0 := fun h ↦ hz k (eq_neg_of_add_eq_zero_left h)
      have heq : ((k : ℂ) + 1 + z) = (z + (k : ℂ)) + 1 := by ring
      rw [heq, Complex.Gamma_add_one _ hne, add_comm z (k : ℂ), ih]; ring
  rw [hprod]
  have hGz : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma norm_genBinom_le {A : ℝ} (hA : 0 ≤ A) {z : ℂ} (hz : ‖z‖ ≤ A) {n : ℕ} (hn : 1 ≤ n) :
    ‖genBinom n z‖ ≤ Real.exp A * (n : ℝ) ^ A := by
  rw [genBinom_eq_prod, norm_div]
  have hnorm_prod : ‖∏ j ∈ Finset.range n, (z + (j : ℂ))‖ =
      ∏ j ∈ Finset.range n, ‖z + (j : ℂ)‖ := by
    clear hn hz hA
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, norm_mul, ih]
  have hfac : ‖(n.factorial : ℂ)‖ = ∏ j ∈ Finset.range n, ((j : ℝ) + 1) := by
    rw [Complex.norm_natCast]
    clear hn hz hA z A hnorm_prod
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ, ← ih, Nat.cast_succ]; ring
  rw [hnorm_prod, hfac, ← Finset.prod_div_distrib]
  have hterm : ∀ j ∈ Finset.range n,
      ‖z + (j : ℂ)‖ / ((j : ℝ) + 1) ≤ Real.exp (A / ((j : ℝ) + 1)) := fun j _ ↦ by
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h1 : ‖z + (j : ℂ)‖ ≤ A + ((j : ℝ) + 1) :=
      (norm_add_le _ _).trans (by simp; linarith)
    calc
      ‖z + (j : ℂ)‖ / ((j : ℝ) + 1) ≤ (A + ((j : ℝ) + 1)) / ((j : ℝ) + 1) :=
        div_le_div_of_nonneg_right h1 hj_pos.le
      _ = A / ((j : ℝ) + 1) + 1 := by field_simp
      _ ≤ Real.exp (A / ((j : ℝ) + 1)) := Real.add_one_le_exp _
  calc
    ∏ j ∈ Finset.range n, ‖z + (j : ℂ)‖ / ((j : ℝ) + 1)
        ≤ ∏ j ∈ Finset.range n, Real.exp (A / ((j : ℝ) + 1)) := by
      gcongr with j hj
      exact hterm j hj
    _ = Real.exp (A * ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1)) := by
      rw [← Real.exp_sum, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ Real.exp (A * (1 + Real.log n)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hn) hA)
    _ = Real.exp A * (n : ℝ) ^ A := by
      rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn), ← Real.exp_add]; congr 1; ring

private lemma complex_log_nat_add {n : ℕ} (hn : 1 ≤ n) {w : ℂ} (hw : ‖w / (n : ℂ)‖ ≤ 1 / 2) :
    Complex.log ((n : ℂ) + w) = Complex.log (n : ℂ) + Complex.log (1 + w / (n : ℂ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1w_re : 0 < (1 + w / (n : ℂ)).re := by
    have habs : |(w / (n : ℂ)).re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans hw
    have : (1 + w / (n : ℂ)).re = 1 + (w / (n : ℂ)).re := by simp
    linarith [(abs_le.mp habs).1]
  have h1w_ne : 1 + w / (n : ℂ) ≠ 0 := fun h ↦ by simp [h] at h1w_re
  have harg_n : (n : ℂ).arg = 0 := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg hn_pos.le]
  have harg_1w := abs_lt.mp (abs_arg_lt_pi_div_two_of_re_pos h1w_re)
  rw [show (n : ℂ) + w = (n : ℂ) * (1 + w / (n : ℂ)) by field_simp,
    Complex.log_mul hn_ne h1w_ne]
  rw [harg_n, zero_add]
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma binom_and_gamma_small {A : ℝ} (hA : 0 < A) {z : ℂ} (hz : ‖z‖ ≤ A) {n : ℕ}
    (hn : 1 ≤ n) (hsmall : (n : ℝ) < 10 * (A + 1) ^ 2) :
    ‖genBinom n z - (n : ℂ) ^ (z - 1) / Complex.Gamma z‖ ≤
      (2 * Real.exp 42) * (A + 1) ^ (60 * A) * (n : ℝ) ^ (z.re - 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow_pos : 0 < (n : ℝ) ^ (z.re - 2) := Real.rpow_pos_of_pos hn_pos _
  have h10 : (10 : ℝ) ≤ Real.exp 4 := by
    have := two_pow_le_exp 4; norm_num at this; linarith
  have hlog10 : Real.log 10 ≤ 4 :=
    (Real.log_le_log (by norm_num) h10).trans_eq (Real.log_exp 4)
  have hlogA1_le : Real.log (A + 1) ≤ A := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < A + 1)]
  have hcap : ∀ {K M B : ℝ}, 0 ≤ M → K + 2 * M ≤ 60 → M + B ≤ 42 →
      Real.exp (K * A * Real.log (A + 1) + M * A + B) ≤ Real.exp 42 * (A + 1) ^ (60 * A) := by
    intro K M B hM hKM hMB
    exact (exp_lin_log_le_const_mul_rpow hM hA.le (B := B)).trans
      (mul_le_mul (Real.exp_le_exp.mpr hMB)
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith))
        (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)
  have hterm1 : ‖genBinom n z‖ ≤ Real.exp 42 * (A + 1) ^ (60 * A) * (n : ℝ) ^ (z.re - 2) := by
    have hre_bound : 2 - z.re ≤ A + 2 := by
      linarith [(abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1]
    have hpow_mul : (n : ℝ) ^ A * (n : ℝ) ^ (2 - z.re) ≤ (10 * (A + 1) ^ 2) ^ (2 * A + 2) := by
      rw [← Real.rpow_add hn_pos]
      exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)).trans
        (Real.rpow_le_rpow hn_pos.le hsmall.le (by linarith))
    have hexp_bound : Real.exp A * (10 * (A + 1) ^ 2) ^ (2 * A + 2) ≤
        Real.exp (4 * A * Real.log (A + 1) + 13 * A + 8) := by
      rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10)]
    have hsplit : ‖genBinom n z‖ =
        (‖genBinom n z‖ * (n : ℝ) ^ (2 - z.re)) * (n : ℝ) ^ (z.re - 2) := by
      rw [mul_assoc, ← Real.rpow_add hn_pos]
      have : (2 - z.re) + (z.re - 2) = 0 := by ring
      rw [this, Real.rpow_zero, mul_one]
    rw [hsplit]
    refine mul_le_mul_of_nonneg_right ?_ hpow_pos.le
    calc
      ‖genBinom n z‖ * (n : ℝ) ^ (2 - z.re)
          ≤ Real.exp A * ((n : ℝ) ^ A * (n : ℝ) ^ (2 - z.re)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (norm_genBinom_le hA.le hz hn)
          (Real.rpow_nonneg hn_pos.le _)
      _ ≤ Real.exp A * (10 * (A + 1) ^ 2) ^ (2 * A + 2) :=
        mul_le_mul_of_nonneg_left hpow_mul (Real.exp_pos _).le
      _ ≤ Real.exp (4 * A * Real.log (A + 1) + 13 * A + 8) := hexp_bound
      _ ≤ Real.exp 42 * (A + 1) ^ (60 * A) := hcap (by norm_num) (by norm_num) (by norm_num)
  have hterm2 : ‖(n : ℂ) ^ (z - 1) / Complex.Gamma z‖ ≤
      Real.exp 42 * (A + 1) ^ (60 * A) * (n : ℝ) ^ (z.re - 2) := by
    rw [div_eq_mul_inv, norm_mul, norm_cpow_nat_sub_one hn]
    have hrew : (n : ℝ) ^ (z.re - 2) * (n : ℝ) * ‖(Complex.Gamma z)⁻¹‖ =
        ((n : ℝ) * ‖(Complex.Gamma z)⁻¹‖) * (n : ℝ) ^ (z.re - 2) := by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_right ?_ hpow_pos.le
    have hinvG : ‖(Complex.Gamma z)⁻¹‖ ≤ A * Real.exp (A * Real.log (A + 1) + 6 * A + 8) := by
      rw [inv_Gamma_eq_mul_invZGamma, norm_mul]
      exact mul_le_mul hz (norm_invZGamma_le_exp hA.le hz) (norm_nonneg _) hA.le
    calc
      (n : ℝ) * ‖(Complex.Gamma z)⁻¹‖
          ≤ (10 * (A + 1) ^ 2) * (A * Real.exp (A * Real.log (A + 1) + 6 * A + 8)) :=
        mul_le_mul hsmall.le hinvG (norm_nonneg _) (by positivity)
      _ ≤ 10 * (A + 1) ^ 3 * Real.exp (A * Real.log (A + 1) + 6 * A + 8) := by
        have : 10 * (A + 1) ^ 2 * A ≤ 10 * (A + 1) ^ 3 := by nlinarith
        nlinarith [Real.exp_pos (A * Real.log (A + 1) + 6 * A + 8)]
      _ ≤ (Real.exp 4 * Real.exp (3 * A)) * Real.exp (A * Real.log (A + 1) + 6 * A + 8) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h10 (cube_add_one_le_exp hA.le) (by positivity) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      _ = Real.exp (1 * A * Real.log (A + 1) + 9 * A + 12) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 42 * (A + 1) ^ (60 * A) := hcap (by norm_num) (by norm_num) (by norm_num)
  calc
    ‖genBinom n z - (n : ℂ) ^ (z - 1) / Complex.Gamma z‖
        ≤ ‖genBinom n z‖ + ‖(n : ℂ) ^ (z - 1) / Complex.Gamma z‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

private lemma binom_and_gamma_large {A : ℝ} (hA : 0 < A) {z : ℂ} (hz : ‖z‖ ≤ A) {n : ℕ}
    (hn : 1 ≤ n) (hlarge : 10 * (A + 1) ^ 2 ≤ (n : ℝ)) :
    ‖genBinom n z - (n : ℂ) ^ (z - 1) / Complex.Gamma z‖ ≤
      (2 * Real.exp 42) * (A + 1) ^ (60 * A) * (n : ℝ) ^ (z.re - 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow_pos : 0 < (n : ℝ) ^ (z.re - 2) := Real.rpow_pos_of_pos hn_pos _
  by_cases hneg : ∃ m : ℕ, z = -(m : ℂ)
  · rcases hneg with ⟨m, rfl⟩
    have hm_lt : m < n := by
      have hm_le : (m : ℝ) ≤ A := by simpa using hz
      exact_mod_cast (by nlinarith : (m : ℝ) < n)
    have hgb0 : genBinom n (-(m : ℂ)) = 0 := by
      rw [genBinom_eq_prod]
      have h0 : ∏ j ∈ Finset.range n, (-(m : ℂ) + (j : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hm_lt) (by ring)
      simp [h0]
    rw [hgb0, Complex.Gamma_neg_nat_eq_zero, div_zero, sub_self, norm_zero]
    positivity
  · push Not at hneg
    have hzn_norm : ‖z / (n : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn_pos]; nlinarith
    have h1n_norm : ‖(1 : ℂ) / (n : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_div, norm_one, Complex.norm_natCast, div_le_iff₀ hn_pos]; nlinarith
    have hnz_re : (3 / 4 : ℝ) * n ≤ ((n : ℂ) + z).re := by
      have : ((n : ℂ) + z).re = (n : ℝ) + z.re := by simp
      have := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1
      nlinarith
    have hnz_pos : 0 < ((n : ℂ) + z).re := by linarith
    have hn1_pos : 0 < ((n : ℂ) + 1).re := by simp; linarith
    have hnz_ne : (n : ℂ) + z ≠ 0 := fun h ↦ by simp [h] at hnz_pos
    have hn1_ne : (n : ℂ) + 1 ≠ 0 := fun h ↦ by simp [h] at hn1_pos
    set Δ : ℂ := TauCeti.logGamma ((n : ℂ) + z) - TauCeti.logGamma ((n : ℂ) + 1) -
        (z - 1) * Complex.log (n : ℂ)
    have hexp_eq : genBinom n z - (n : ℂ) ^ (z - 1) / Complex.Gamma z =
        ((n : ℂ) ^ (z - 1) / Complex.Gamma z) * (Complex.exp Δ - 1) := by
      rw [genBinom_eq_Gamma_div hneg]
      have h1 : Complex.Gamma ((n : ℂ) + z) = Complex.exp (TauCeti.logGamma ((n : ℂ) + z)) :=
        (TauCeti.exp_logGamma (Or.inl hnz_pos)).symm
      have h2 : Complex.Gamma ((n : ℂ) + 1) = Complex.exp (TauCeti.logGamma ((n : ℂ) + 1)) :=
        (TauCeti.exp_logGamma (Or.inl hn1_pos)).symm
      have h3 : (n : ℂ) ^ (z - 1) = Complex.exp ((z - 1) * Complex.log (n : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)), mul_comm]
      have hexp_Δ : Complex.exp Δ =
          Complex.Gamma ((n : ℂ) + z) / (Complex.Gamma ((n : ℂ) + 1) * (n : ℂ) ^ (z - 1)) := by
        rw [h1, h2, h3, ← Complex.exp_add, ← Complex.exp_sub]; congr 1; simp only [Δ]; ring
      rw [hexp_Δ]
      have hGz : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hneg
      have hGn1 : Complex.Gamma ((n : ℂ) + 1) ≠ 0 := by
        rw [Complex.Gamma_nat_eq_factorial]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hpow_ne : (n : ℂ) ^ (z - 1) ≠ 0 := by rw [h3]; exact Complex.exp_ne_zero _
      field_simp
    set S : ℂ → ℂ := fun s ↦ (s - 1 / 2) * Complex.log s - s + (Real.log (2 * Real.pi) / 2 : ℝ)
    have hstir_nz : ‖TauCeti.logGamma ((n : ℂ) + z) - S ((n : ℂ) + z)‖ ≤ 3 / (n : ℝ) := by
      have h := TauCeti.norm_logGamma_sub_stirling_le (s := (n : ℂ) + z) (δ := Real.pi / 2)
        (by positivity) (by linarith [Real.pi_pos])
        (by linarith [abs_arg_lt_pi_div_two_of_re_pos hnz_pos]) hnz_ne
      rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at h
      have hnorm_ge : (3 / 4 : ℝ) * n ≤ ‖(n : ℂ) + z‖ := hnz_re.trans (Complex.re_le_norm _)
      exact h.trans ((div_le_div_iff₀ (by linarith) hn_pos).mpr (by linarith))
    have hstir_n1 : ‖TauCeti.logGamma ((n : ℂ) + 1) - S ((n : ℂ) + 1)‖ ≤ 2 / (n : ℝ) := by
      have h := TauCeti.norm_logGamma_sub_stirling_le (s := (n : ℂ) + 1) (δ := Real.pi / 2)
        (by positivity) (by linarith [Real.pi_pos])
        (by linarith [abs_arg_lt_pi_div_two_of_re_pos hn1_pos]) hn1_ne
      rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at h
      have hnorm_ge : (n : ℝ) ≤ ‖(n : ℂ) + 1‖ := by
        have : ((n : ℂ) + 1).re = (n : ℝ) + 1 := by simp
        linarith [Complex.re_le_norm ((n : ℂ) + 1)]
      exact h.trans (div_le_div_of_nonneg_left (by norm_num) hn_pos hnorm_ge)
    have hlog_sub_le : ∀ u : ℂ, ‖u‖ ≤ 1 / 2 → ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 := fun u hu ↦ by
      have h1 := Complex.norm_log_one_add_sub_self_le (z := u) (by linarith)
      have hinv : (1 - ‖u‖)⁻¹ / 2 ≤ 1 := by
        rw [div_le_one (by norm_num), inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      calc
        ‖Complex.log (1 + u) - u‖ ≤ ‖u‖ ^ 2 * ((1 - ‖u‖)⁻¹ / 2) := by
          simpa [mul_div_assoc] using h1
        _ ≤ ‖u‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
        _ = ‖u‖ ^ 2 := mul_one _
    have hS_norm : ‖S ((n : ℂ) + z) - S ((n : ℂ) + 1) - (z - 1) * Complex.log (n : ℂ)‖ ≤
        (A ^ 2 + 2 * (A + 1) ^ 2 + 2) / (n : ℝ) := by
      have hS_diff : S ((n : ℂ) + z) - S ((n : ℂ) + 1) - (z - 1) * Complex.log (n : ℂ) =
          (n : ℂ) * (Complex.log (1 + z / (n : ℂ)) - z / (n : ℂ)) +
          (z - 1 / 2) * Complex.log (1 + z / (n : ℂ)) -
          (n : ℂ) * (Complex.log (1 + (1 : ℂ) / (n : ℂ)) - (1 : ℂ) / (n : ℂ)) -
          (1 / 2 : ℂ) * Complex.log (1 + (1 : ℂ) / (n : ℂ)) := by
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [S, complex_log_nat_add hn hzn_norm, complex_log_nat_add hn h1n_norm]
        field_simp; ring
      have hb1 : ‖(n : ℂ) * (Complex.log (1 + z / (n : ℂ)) - z / (n : ℂ))‖ ≤ A ^ 2 / (n : ℝ) := by
        rw [norm_mul, Complex.norm_natCast]
        calc
          (n : ℝ) * ‖Complex.log (1 + z / (n : ℂ)) - z / (n : ℂ)‖
              ≤ (n : ℝ) * ‖z / (n : ℂ)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hlog_sub_le _ hzn_norm) hn_pos.le
          _ = ‖z‖ ^ 2 / (n : ℝ) := by rw [norm_div, Complex.norm_natCast]; field_simp
          _ ≤ A ^ 2 / (n : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz 2) hn_pos.le
      have hb2 : ‖(z - 1 / 2) * Complex.log (1 + z / (n : ℂ))‖ ≤ 2 * (A + 1) ^ 2 / (n : ℝ) := by
        rw [norm_mul]
        have h1 : ‖z - 1 / 2‖ ≤ A + 1 / 2 := (norm_sub_le _ _).trans (by norm_num; linarith)
        have h2 : ‖Complex.log (1 + z / (n : ℂ))‖ ≤ (3 / 2) * (A / (n : ℝ)) := by
          refine (Complex.norm_log_one_add_half_le_self hzn_norm).trans ?_
          rw [norm_div, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hz hn_pos.le) (by norm_num)
        calc
          ‖z - 1 / 2‖ * ‖Complex.log (1 + z / (n : ℂ))‖
              ≤ (A + 1 / 2) * ((3 / 2) * (A / (n : ℝ))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by linarith)
          _ = ((A + 1 / 2) * (3 / 2 * A)) / (n : ℝ) := by ring
          _ ≤ 2 * (A + 1) ^ 2 / (n : ℝ) :=
            (div_le_div_iff_of_pos_right hn_pos).mpr (by nlinarith)
      have hb3 : ‖(n : ℂ) * (Complex.log (1 + (1 : ℂ) / (n : ℂ)) - (1 : ℂ) / (n : ℂ))‖ ≤
          1 / (n : ℝ) := by
        rw [norm_mul, Complex.norm_natCast]
        calc
          (n : ℝ) * ‖Complex.log (1 + (1 : ℂ) / (n : ℂ)) - (1 : ℂ) / (n : ℂ)‖
              ≤ (n : ℝ) * ‖(1 : ℂ) / (n : ℂ)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hlog_sub_le _ h1n_norm) hn_pos.le
          _ = 1 / (n : ℝ) := by rw [norm_div, norm_one, Complex.norm_natCast]; field_simp
      have hb4 : ‖(1 / 2 : ℂ) * Complex.log (1 + (1 : ℂ) / (n : ℂ))‖ ≤ 1 / (n : ℝ) := by
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        have h2 := Complex.norm_log_one_add_half_le_self h1n_norm
        rw [norm_div, norm_one, Complex.norm_natCast] at h2
        have hpos_inv : (0 : ℝ) < 1 / (n : ℝ) := by positivity
        linarith
      rw [hS_diff]
      refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
      refine (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl).trans ?_
      have hsum : A ^ 2 / (n : ℝ) + 2 * (A + 1) ^ 2 / (n : ℝ) + 1 / (n : ℝ) + 1 / (n : ℝ) =
          (A ^ 2 + 2 * (A + 1) ^ 2 + 2) / (n : ℝ) := by ring
      linarith
    have hΔ_norm : ‖Δ‖ ≤ 10 * (A + 1) ^ 2 / (n : ℝ) := by
      have hΔ_decomp : Δ = (TauCeti.logGamma ((n : ℂ) + z) - S ((n : ℂ) + z)) -
          (TauCeti.logGamma ((n : ℂ) + 1) - S ((n : ℂ) + 1)) +
          (S ((n : ℂ) + z) - S ((n : ℂ) + 1) - (z - 1) * Complex.log (n : ℂ)) := by
        simp only [Δ]; ring
      have htri : ‖Δ‖ ≤ ‖TauCeti.logGamma ((n : ℂ) + z) - S ((n : ℂ) + z)‖ +
          ‖TauCeti.logGamma ((n : ℂ) + 1) - S ((n : ℂ) + 1)‖ +
          ‖S ((n : ℂ) + z) - S ((n : ℂ) + 1) - (z - 1) * Complex.log (n : ℂ)‖ := by
        rw [hΔ_decomp]
        exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      have hnum : 3 / (n : ℝ) + 2 / (n : ℝ) + (A ^ 2 + 2 * (A + 1) ^ 2 + 2) / (n : ℝ) ≤
          10 * (A + 1) ^ 2 / (n : ℝ) := by
        rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hn_pos]; nlinarith
      linarith
    have hexp_sub : ‖Complex.exp Δ - 1‖ ≤ 20 * (A + 1) ^ 2 / (n : ℝ) := by
      have hle1 : ‖Δ‖ ≤ 1 := hΔ_norm.trans ((div_le_one hn_pos).mpr hlarge)
      calc
        ‖Complex.exp Δ - 1‖ ≤ 2 * ‖Δ‖ := Complex.norm_exp_sub_one_le hle1
        _ ≤ 2 * (10 * (A + 1) ^ 2 / (n : ℝ)) := by linarith
        _ = 20 * (A + 1) ^ 2 / (n : ℝ) := by ring
    rw [hexp_eq, norm_mul, div_eq_mul_inv, norm_mul, norm_cpow_nat_sub_one hn]
    have hsimp : (n : ℝ) ^ (z.re - 2) * (n : ℝ) * ‖(Complex.Gamma z)⁻¹‖ *
        ‖Complex.exp Δ - 1‖ ≤
        (20 * (A + 1) ^ 2 * ‖(Complex.Gamma z)⁻¹‖) * (n : ℝ) ^ (z.re - 2) := by
      have h1 := mul_le_mul_of_nonneg_left hexp_sub
        (mul_nonneg (mul_nonneg hpow_pos.le hn_pos.le) (norm_nonneg (Complex.Gamma z)⁻¹))
      have h2 : (n : ℝ) ^ (z.re - 2) * (n : ℝ) * ‖(Complex.Gamma z)⁻¹‖ *
          (20 * (A + 1) ^ 2 / (n : ℝ)) =
          (20 * (A + 1) ^ 2 * ‖(Complex.Gamma z)⁻¹‖) * (n : ℝ) ^ (z.re - 2) := by field_simp
      exact h1.trans_eq h2
    refine hsimp.trans (mul_le_mul_of_nonneg_right ?_ hpow_pos.le)
    have h20 : (20 : ℝ) ≤ Real.exp 5 := by
      have := two_pow_le_exp 5; norm_num at this; linarith
    have hinvG : ‖(Complex.Gamma z)⁻¹‖ ≤ A * Real.exp (A * Real.log (A + 1) + 6 * A + 8) := by
      rw [inv_Gamma_eq_mul_invZGamma, norm_mul]
      exact mul_le_mul hz (norm_invZGamma_le_exp hA.le hz) (norm_nonneg _) hA.le
    have hcap := exp_lin_log_le_const_mul_rpow (K := 1) (M := 9) (B := 13) (by norm_num) hA.le
    have hexp22 : Real.exp (9 + 13) ≤ 2 * Real.exp 42 := by
      have h1 : Real.exp (9 + 13) ≤ Real.exp 42 := Real.exp_le_exp.mpr (by norm_num)
      linarith [Real.exp_pos (42 : ℝ)]
    have hcap2 : Real.exp (9 + 13) * (A + 1) ^ ((1 + 2 * 9) * A) ≤
        (2 * Real.exp 42) * (A + 1) ^ (60 * A) :=
      mul_le_mul hexp22 (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        (Real.rpow_nonneg (by linarith) _) (by positivity)
    calc
      20 * (A + 1) ^ 2 * ‖(Complex.Gamma z)⁻¹‖
          ≤ 20 * (A + 1) ^ 2 * (A * Real.exp (A * Real.log (A + 1) + 6 * A + 8)) :=
        mul_le_mul_of_nonneg_left hinvG (by positivity)
      _ ≤ 20 * (A + 1) ^ 3 * Real.exp (A * Real.log (A + 1) + 6 * A + 8) := by
        have hA_le : 20 * (A + 1) ^ 2 * A ≤ 20 * (A + 1) ^ 3 := by
          have : A ≤ A + 1 := by linarith
          calc
            20 * (A + 1) ^ 2 * A ≤ 20 * (A + 1) ^ 2 * (A + 1) :=
              mul_le_mul_of_nonneg_left this (by positivity)
            _ = 20 * (A + 1) ^ 3 := by ring
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hA_le (Real.exp_pos _).le
      _ ≤ (Real.exp 5 * Real.exp (3 * A)) * Real.exp (A * Real.log (A + 1) + 6 * A + 8) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h20 (cube_add_one_le_exp hA.le) (by positivity) (Real.exp_pos _).le)
          (Real.exp_pos _).le
      _ = Real.exp (1 * A * Real.log (A + 1) + 9 * A + 13) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ (2 * Real.exp 42) * (A + 1) ^ (60 * A) := hcap.trans hcap2

/-- Lemma 2.7 (`lem:binom and gamma`): uniform error bound between $\binom{n + z - 1}{n}$ and
$n^{z - 1} / \Gamma(z)$ for $|z| \le A$ and $n \ge 1$. -/
theorem lemma_binom_and_gamma :
    ∃ C > 0, ∀ (A : ℝ), 0 < A → ∀ (z : ℂ), ‖z‖ ≤ A → ∀ (n : ℕ), 1 ≤ n →
      ‖genBinom n z - (n : ℂ) ^ (z - 1) / Complex.Gamma z‖ ≤
        C * (A + 1) ^ (C * A) * (n : ℝ) ^ (z.re - 2) := by
  refine ⟨max (2 * Real.exp 42) 60, by positivity, fun A hA z hz n hn ↦ ?_⟩
  set C : ℝ := max (2 * Real.exp 42) 60
  have hbase : ‖genBinom n z - (n : ℂ) ^ (z - 1) / Complex.Gamma z‖ ≤
      (2 * Real.exp 42) * (A + 1) ^ (60 * A) * (n : ℝ) ^ (z.re - 2) := by
    by_cases hsmall : (n : ℝ) < 10 * (A + 1) ^ 2
    · exact binom_and_gamma_small hA hz hn hsmall
    · exact binom_and_gamma_large hA hz hn (not_lt.mp hsmall)
  have hmono : (2 * Real.exp 42) * (A + 1) ^ (60 * A) ≤ C * (A + 1) ^ (C * A) :=
    mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le (by linarith)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hA.le))
      (Real.rpow_nonneg (by linarith) _) (by positivity)
  exact hbase.trans (mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg (Nat.cast_nonneg n) _))

/-! ### Section 3: Lemma 2.8 (`lem:3integrals`) — Circle integral bounds and exact formulas -/

private lemma norm_exp_I_mul_sub_one_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  have hsq : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, sq_abs]
    have hre : (Complex.exp (Complex.I * (t : ℂ)) - 1).re = Real.cos t - 1 := by
      rw [Complex.sub_re, mul_comm, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    have him : (Complex.exp (Complex.I * (t : ℂ)) - 1).im = Real.sin t := by
      rw [Complex.sub_im, mul_comm, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    rw [hre, him]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have := Real.cos_two_mul' (t / 2)
      rw [show 2 * (t / 2) = t by ring] at this
      nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have heq : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ = 2 * |Real.sin (t / 2)| :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [heq]
  calc
    2 * |Real.sin (t / 2)| ≤ 2 * |t / 2| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |t| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

private lemma cos_sub_one_le {t : ℝ} (ht : |t| ≤ Real.pi) :
    Real.cos t - 1 ≤ -(2 / Real.pi ^ 2) * t ^ 2 := by
  have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul' (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  have hsin : |t| / Real.pi ≤ |Real.sin (t / 2)| := by
    have hjord := Real.mul_le_sin (x := |t| / 2) (div_nonneg (abs_nonneg t) (by norm_num))
      (by linarith)
    have hsin_abs : Real.sin (|t| / 2) = |Real.sin (t / 2)| := by
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [abs_of_nonneg ht0]))]
      · rw [abs_of_neg ht0, neg_div, Real.sin_neg, abs_of_nonpos]
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -t / 2) (by linarith)
          (by linarith [(abs_le.mp ht).1])
        rw [neg_div, Real.sin_neg] at this; linarith
    rw [hsin_abs] at hjord
    exact (show |t| / Real.pi = 2 / Real.pi * (|t| / 2) by ring).trans_le hjord
  have hsq : t ^ 2 / Real.pi ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
    have := pow_le_pow_left₀ (div_nonneg (abs_nonneg t) Real.pi_pos.le) hsin 2
    simpa [div_pow, sq_abs] using this
  have hrew : -(2 / Real.pi ^ 2) * t ^ 2 = -(2 * (t ^ 2 / Real.pi ^ 2)) := by ring
  linarith

private lemma abs_pow_mul_exp_le_const_mul_exp (j : ℕ) (s : ℝ) :
    |s| ^ j * Real.exp (-(2 / Real.pi ^ 2) * s ^ 2) ≤
      (1 + (Real.pi ^ 2) ^ j * (j.factorial : ℝ)) * Real.exp (-(1 / Real.pi ^ 2) * s ^ 2) := by
  have hpi_pos : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hpow : |s| ^ j ≤ 1 + (s ^ 2) ^ j := by
    by_cases h1 : |s| ≤ 1
    · linarith [pow_le_one₀ (n := j) (abs_nonneg s) h1, pow_nonneg (sq_nonneg s) j]
    · have hgt : 1 < |s| := not_le.mp h1
      have hsq : |s| ≤ s ^ 2 := by nlinarith [sq_abs s]
      linarith [pow_le_pow_left₀ (abs_nonneg s) hsq j]
  have hexp_fac : (s ^ 2) ^ j ≤ (Real.pi ^ 2) ^ j * (j.factorial : ℝ) *
      Real.exp ((1 / Real.pi ^ 2) * s ^ 2) := by
    have h := Real.pow_div_factorial_le_exp (x := (1 / Real.pi ^ 2) * s ^ 2) (by positivity) j
    rw [div_le_iff₀ (by positivity), mul_pow, one_div, inv_pow] at h
    have hmul := mul_le_mul_of_nonneg_left h (pow_nonneg hpi_pos.le j)
    have hlhs : (Real.pi ^ 2) ^ j * (((Real.pi ^ 2) ^ j)⁻¹ * (s ^ 2) ^ j) = (s ^ 2) ^ j := by
      field_simp
    have hrhs : (Real.pi ^ 2) ^ j * (Real.exp ((Real.pi ^ 2)⁻¹ * s ^ 2) * (j.factorial : ℝ)) =
        (Real.pi ^ 2) ^ j * (j.factorial : ℝ) * Real.exp ((1 / Real.pi ^ 2) * s ^ 2) := by
      rw [one_div]; ring
    linarith
  have hprod : |s| ^ j ≤ (1 + (Real.pi ^ 2) ^ j * (j.factorial : ℝ)) *
      Real.exp ((1 / Real.pi ^ 2) * s ^ 2) := by
    linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ (1 / Real.pi ^ 2) * s ^ 2)]
  calc
    |s| ^ j * Real.exp (-(2 / Real.pi ^ 2) * s ^ 2)
        ≤ ((1 + (Real.pi ^ 2) ^ j * (j.factorial : ℝ)) *
            Real.exp ((1 / Real.pi ^ 2) * s ^ 2)) * Real.exp (-(2 / Real.pi ^ 2) * s ^ 2) :=
      mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ = (1 + (Real.pi ^ 2) ^ j * (j.factorial : ℝ)) * Real.exp (-(1 / Real.pi ^ 2) * s ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Lemma 2.8, inequality (2.6) (`eq:int 1`): Gaussian saddle-point bound for the circle
arc-length integral $\int_{|z| = r} |(z - r)^j n^{z - 1} / z^k|\, |dz|$. -/
theorem lemma_3integrals_one (j : ℕ) :
    ∃ C > 0, ∀ (n k : ℕ), 1 < k → k ≤ n →
      let r : ℝ := ((k : ℝ) - 1) / Real.log n
      circleArcIntegral r (fun z ↦ ‖(z - (r : ℂ)) ^ j * (n : ℂ) ^ (z - 1) / z ^ k‖) ≤
        C * poissonProb (Real.log n) (k - 1) * (Real.sqrt k / Real.log n) ^ j := by
  set Kj : ℝ := 1 + (Real.pi ^ 2) ^ j * (j.factorial : ℝ)
  set C : ℝ := Real.exp 1 * Kj * Real.sqrt (Real.pi ^ 3)
  refine ⟨C, by positivity, fun n k hk hkn ↦ ?_⟩
  intro r
  set m : ℕ := k - 1
  have hm1 : 1 ≤ m := by omega
  have hm_cast : (m : ℝ) = (k : ℝ) - 1 := by simp [m, Nat.cast_sub (by omega : 1 ≤ k)]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hr_eq : r = (m : ℝ) / Real.log n := by simp [r, hm_cast]
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr_log : r * Real.log n = (m : ℝ) := by rw [hr_eq]; field_simp
  rw [circleArcIntegral_def]
  have hpt : ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      r * ‖((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) - (r : ℂ)) ^ j *
          (n : ℂ) ^ ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) - 1) /
          ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ k‖ ≤
        ((n : ℝ)⁻¹ * Real.exp m * r ^ j / r ^ m) *
          (|t| ^ j * Real.exp (-(2 / Real.pi ^ 2) * (m : ℝ) * t ^ 2)) := by
    intro t ht
    set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))
    have hz_norm : ‖z‖ = r := by simp [z, abs_of_pos hr_pos, mul_comm Complex.I (t : ℂ)]
    have hz_re : z.re = r * Real.cos t := by simp [z, mul_comm Complex.I (t : ℂ)]
    have hzr : ‖z - (r : ℂ)‖ ≤ r * |t| := by
      have : z - (r : ℂ) = (r : ℂ) * (Complex.exp (Complex.I * (t : ℂ)) - 1) := by simp [z]; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact mul_le_mul_of_nonneg_left (norm_exp_I_mul_sub_one_le t) hr_pos.le
    have hcpow : ‖(n : ℂ) ^ (z - 1)‖ =
        (n : ℝ)⁻¹ * Real.exp m * Real.exp ((m : ℝ) * (Real.cos t - 1)) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Real.rpow_def_of_pos hn_pos, Complex.sub_re, hz_re, Complex.one_re,
        show (n : ℝ)⁻¹ = Real.exp (-Real.log n) by rw [Real.exp_neg, Real.exp_log hn_pos],
        ← Real.exp_add, ← Real.exp_add]
      congr 1
      have : Real.log n * (r * Real.cos t - 1) =
          -Real.log n + (r * Real.log n) + (r * Real.log n) * (Real.cos t - 1) := by ring
      rw [this, hr_log]
    have hexp_le : Real.exp ((m : ℝ) * (Real.cos t - 1)) ≤
        Real.exp (-(2 / Real.pi ^ 2) * (m : ℝ) * t ^ 2) :=
      Real.exp_le_exp.mpr (by
        have := mul_le_mul_of_nonneg_left (cos_sub_one_le (abs_le.mpr ht)) hm_pos.le
        linarith)
    rw [norm_div, norm_mul, norm_pow, norm_pow, hz_norm, hcpow]
    have hpow_r : r * ((r * |t|) ^ j *
        ((n : ℝ)⁻¹ * Real.exp m * Real.exp (-(2 / Real.pi ^ 2) * (m : ℝ) * t ^ 2)) / r ^ k) =
        ((n : ℝ)⁻¹ * Real.exp m * r ^ j / r ^ m) *
          (|t| ^ j * Real.exp (-(2 / Real.pi ^ 2) * (m : ℝ) * t ^ 2)) := by
      rw [show k = m + 1 by omega, pow_succ, mul_pow]; field_simp; ring
    calc
      r * (‖z - (r : ℂ)‖ ^ j *
          ((n : ℝ)⁻¹ * Real.exp m * Real.exp ((m : ℝ) * (Real.cos t - 1))) / r ^ k)
          ≤ r * ((r * |t|) ^ j *
              ((n : ℝ)⁻¹ * Real.exp m *
                Real.exp (-(2 / Real.pi ^ 2) * (m : ℝ) * t ^ 2)) / r ^ k) := by
        gcongr
      _ = _ := hpow_r
  have hcont_lhs : Continuous (fun t : ℝ ↦
      r * ‖((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) - (r : ℂ)) ^ j *
          (n : ℂ) ^ ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) - 1) /
          ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ k‖) := by
    have hz_c : Continuous (fun t : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by fun_prop
    have hz_ne : ∀ t : ℝ, ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ k ≠ 0 := fun t ↦
      pow_ne_zero k (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne') (Complex.exp_ne_zero _))
    exact continuous_const.mul
      ((((hz_c.sub continuous_const).pow j).mul
        ((continuous_cpow_nat_sub_one (by omega)).comp hz_c)).div (hz_c.pow k) hz_ne).norm
  have hint_le : (∫ t in (-Real.pi)..Real.pi,
      r * ‖((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) - (r : ℂ)) ^ j *
          (n : ℂ) ^ ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) - 1) /
          ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) ^ k‖) ≤
      ((n : ℝ)⁻¹ * Real.exp m * r ^ j / r ^ m) *
        ∫ t in (-Real.pi)..Real.pi,
          |t| ^ j * Real.exp (-(2 / Real.pi ^ 2) * (m : ℝ) * t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hcont_lhs.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _) hpt
  set sm : ℝ := Real.sqrt m
  have hsm_pos : 0 < sm := Real.sqrt_pos.mpr hm_pos
  have hsm_sq : sm ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have hgauss_int : (∫ t in (-Real.pi)..Real.pi,
      |t| ^ j * Real.exp (-(2 / Real.pi ^ 2) * (m : ℝ) * t ^ 2)) ≤
      Kj * Real.sqrt (Real.pi ^ 3) / sm ^ (j + 1) := by
    have hrew : (fun t : ℝ ↦ |t| ^ j * Real.exp (-(2 / Real.pi ^ 2) * (m : ℝ) * t ^ 2)) =
        fun t : ℝ ↦ (1 / sm ^ j) *
          (|sm * t| ^ j * Real.exp (-(2 / Real.pi ^ 2) * (sm * t) ^ 2)) := by
      ext t; rw [abs_mul, abs_of_pos hsm_pos, mul_pow, mul_pow, hsm_sq]; field_simp
    rw [hrew, intervalIntegral.integral_const_mul]
    have hsub : (∫ t in (-Real.pi)..Real.pi,
        |sm * t| ^ j * Real.exp (-(2 / Real.pi ^ 2) * (sm * t) ^ 2)) =
        sm⁻¹ * ∫ s in (sm * -Real.pi)..(sm * Real.pi),
          |s| ^ j * Real.exp (-(2 / Real.pi ^ 2) * s ^ 2) := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (f := fun s : ℝ ↦ |s| ^ j * Real.exp (-(2 / Real.pi ^ 2) * s ^ 2))
        (a := -Real.pi) (b := Real.pi) (c := sm) hsm_pos.ne'
      rwa [smul_eq_mul] at hcomp
    rw [hsub]
    have hdom_int : (∫ s in (sm * -Real.pi)..(sm * Real.pi),
        |s| ^ j * Real.exp (-(2 / Real.pi ^ 2) * s ^ 2)) ≤ Kj * Real.sqrt (Real.pi ^ 3) := by
      have hle_exp : (∫ s in (sm * -Real.pi)..(sm * Real.pi),
          |s| ^ j * Real.exp (-(2 / Real.pi ^ 2) * s ^ 2)) ≤
          Kj * ∫ s in (sm * -Real.pi)..(sm * Real.pi), Real.exp (-(1 / Real.pi ^ 2) * s ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on (by nlinarith [Real.pi_pos])
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          fun s _ ↦ abs_pow_mul_exp_le_const_mul_exp j s
      have hfull : (∫ s in (sm * -Real.pi)..(sm * Real.pi),
          Real.exp (-(1 / Real.pi ^ 2) * s ^ 2)) ≤ Real.sqrt (Real.pi ^ 3) := by
        rw [intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos])]
        refine (MeasureTheory.setIntegral_le_integral (integrable_exp_neg_mul_sq (by positivity))
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).trans_eq ?_
        rw [integral_gaussian]; congr 1; field_simp
      exact hle_exp.trans (mul_le_mul_of_nonneg_left hfull (by positivity))
    calc
      1 / sm ^ j * (sm⁻¹ * ∫ s in (sm * -Real.pi)..(sm * Real.pi),
          |s| ^ j * Real.exp (-(2 / Real.pi ^ 2) * s ^ 2))
          ≤ 1 / sm ^ j * (sm⁻¹ * (Kj * Real.sqrt (Real.pi ^ 3))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdom_int (inv_nonneg.mpr hsm_pos.le))
          (by positivity)
      _ = Kj * Real.sqrt (Real.pi ^ 3) / sm ^ (j + 1) := by rw [pow_succ]; field_simp; ring
  have hpois := poissonProb_log_eq (by omega : 1 ≤ n) m
  have hpre : ((n : ℝ)⁻¹ * Real.exp m * r ^ j / r ^ m) *
      (Kj * Real.sqrt (Real.pi ^ 3) / sm ^ (j + 1)) ≤
      C * poissonProb (Real.log n) m * (Real.sqrt k / Real.log n) ^ j := by
    have hfac_bound : (n : ℝ)⁻¹ * Real.exp m / r ^ m ≤
        Real.exp 1 * sm * poissonProb (Real.log n) m := by
      rw [hpois, hr_eq, div_pow]
      have hstir := factorial_le_stirling_upper hm1
      have h1 : (m.factorial : ℝ) * Real.exp m ≤ Real.exp 1 * sm * (m : ℝ) ^ m := by
        rw [div_pow, show (Real.exp 1) ^ m = Real.exp m by rw [← Real.exp_nat_mul]; simp] at hstir
        have := mul_le_mul_of_nonneg_right hstir (Real.exp_pos m).le
        have hcancel : Real.exp 1 * sm * ((m : ℝ) ^ m / Real.exp m) * Real.exp m =
            Real.exp 1 * sm * (m : ℝ) ^ m := by field_simp
        linarith
      rw [show (n : ℝ)⁻¹ * Real.exp m / ((m : ℝ) ^ m / Real.log n ^ m) =
          (Real.log n ^ m / ((n : ℝ) * (m.factorial : ℝ))) *
            ((m.factorial : ℝ) * Real.exp m / (m : ℝ) ^ m) by field_simp]
      have h3 : (m.factorial : ℝ) * Real.exp m / (m : ℝ) ^ m ≤ Real.exp 1 * sm :=
        (div_le_iff₀ (pow_pos hm_pos m)).mpr h1
      nlinarith [show (0 : ℝ) ≤ Real.log n ^ m / ((n : ℝ) * (m.factorial : ℝ)) by positivity]
    have hratio : r / sm ≤ Real.sqrt k / Real.log n := by
      have h1 : r / sm = sm / Real.log n := by
        rw [hr_eq, div_div, mul_comm (Real.log n) sm, ← div_div,
          show (m : ℝ) / sm = sm by rw [div_eq_iff hsm_pos.ne', ← sq, hsm_sq]]
      rw [h1]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m ≤ k)))
        hlogn_pos.le
    rw [show ((n : ℝ)⁻¹ * Real.exp m * r ^ j / r ^ m) *
        (Kj * Real.sqrt (Real.pi ^ 3) / sm ^ (j + 1)) =
        ((n : ℝ)⁻¹ * Real.exp m / r ^ m) * (Kj * Real.sqrt (Real.pi ^ 3) / sm) *
          (r ^ j / sm ^ j) by rw [pow_succ]; field_simp; ring]
    have hstep1 : ((n : ℝ)⁻¹ * Real.exp m / r ^ m) * (Kj * Real.sqrt (Real.pi ^ 3) / sm) ≤
        C * poissonProb (Real.log n) m := by
      have hmul := mul_le_mul_of_nonneg_right hfac_bound
        (by positivity : 0 ≤ Kj * Real.sqrt (Real.pi ^ 3) / sm)
      have hcancel : Real.exp 1 * sm * poissonProb (Real.log n) m *
          (Kj * Real.sqrt (Real.pi ^ 3) / sm) = C * poissonProb (Real.log n) m := by
        simp only [C]; field_simp
      exact hmul.trans_eq hcancel
    exact mul_le_mul hstep1 (by rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hratio j)
      (by positivity) (by rw [hpois]; positivity)
  exact hint_le.trans ((mul_le_mul_of_nonneg_left hgauss_int (by positivity)).trans hpre)

private lemma circleArcIntegral_mono_const_mul {r C : ℝ} (hr : 0 < r) {g₁ g₂ : ℂ → ℝ}
    (hg₁ : ContinuousOn g₁ (Metric.sphere (0 : ℂ) r))
    (hg₂ : ContinuousOn g₂ (Metric.sphere (0 : ℂ) r))
    (hle : ∀ z ∈ Metric.sphere (0 : ℂ) r, g₁ z ≤ C * g₂ z) :
    circleArcIntegral r g₁ ≤ C * circleArcIntegral r g₂ := by
  rw [circleArcIntegral_def, circleArcIntegral_def, ← intervalIntegral.integral_const_mul]
  have hz_c : Continuous (fun t : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by fun_prop
  have hz_mem : ∀ t : ℝ, (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)) ∈ Metric.sphere (0 : ℂ) r :=
    fun t ↦ by simp [abs_of_pos hr, mul_comm Complex.I (t : ℂ)]
  refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    ((continuous_const.mul (hg₁.comp_continuous hz_c hz_mem)).intervalIntegrable _ _)
    ((continuous_const.mul (continuous_const.mul
      (hg₂.comp_continuous hz_c hz_mem))).intervalIntegrable _ _) fun t _ ↦ ?_
  linarith [mul_le_mul_of_nonneg_left (hle _ (hz_mem t)) hr.le]

/-- Lemma 2.8, inequality (2.7) (`eq:int gamma`): circle arc-length integral bound with the
extra factor $1 / (z \Gamma(z))$, where $C_2$ is an absolute constant independent of $j$. -/
theorem lemma_3integrals_gamma :
    ∃ C₂ > 0, ∀ (j : ℕ), ∃ C₁ > 0, ∀ (n k : ℕ), 1 < k → k ≤ n →
      let r : ℝ := ((k : ℝ) - 1) / Real.log n
      circleArcIntegral r
          (fun z ↦ ‖(z - (r : ℂ)) ^ j * (n : ℂ) ^ (z - 1) / (z ^ (k + 1) * Complex.Gamma z)‖) ≤
        C₁ * poissonProb (Real.log n) (k - 1) * (Real.sqrt k / Real.log n) ^ j *
          (r + 1) ^ (C₂ * r) := by
  obtain ⟨Cg, hCg_pos, hCg⟩ := lemma_gamma
  refine ⟨Cg, hCg_pos, fun j ↦ ?_⟩
  obtain ⟨C0, hC0_pos, hC0⟩ := lemma_3integrals_one j
  refine ⟨Cg * C0, mul_pos hCg_pos hC0_pos, fun n k hk hkn ↦ ?_⟩
  intro r
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hr_pos : 0 < r :=
    div_pos (by have : (2 : ℝ) ≤ k := (by exact_mod_cast hk); linarith) hlogn_pos
  have hsphere_ne : ∀ z ∈ Metric.sphere (0 : ℂ) r, z ≠ 0 := fun z hz h0 ↦ by
    simp only [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hz; linarith
  have hbase_c : ContinuousOn (fun z : ℂ ↦ (z - (r : ℂ)) ^ j * (n : ℂ) ^ (z - 1) / z ^ k)
      (Metric.sphere (0 : ℂ) r) :=
    (((continuous_id.sub continuous_const).pow j).mul
      (continuous_cpow_nat_sub_one (by omega))).continuousOn.div (continuous_id.pow k).continuousOn
      fun z hz ↦ pow_ne_zero k (hsphere_ne z hz)
  have heq : Set.EqOn
      (fun z ↦ ‖(z - (r : ℂ)) ^ j * (n : ℂ) ^ (z - 1) / (z ^ (k + 1) * Complex.Gamma z)‖)
      (fun z ↦ ‖((z - (r : ℂ)) ^ j * (n : ℂ) ^ (z - 1) / z ^ k) * invZGamma z‖)
      (Metric.sphere (0 : ℂ) r) := fun z hz ↦ by
    dsimp only; congr 1; rw [invZGamma_eq_of_ne_zero (hsphere_ne z hz), pow_succ]; ring
  have hbound_int := circleArcIntegral_mono_const_mul hr_pos (C := Cg * (r + 1) ^ (Cg * r))
    ((hbase_c.mul differentiable_invZGamma.continuous.continuousOn).norm.congr heq) hbase_c.norm
    fun z hz ↦ by
      have hz_norm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hrew : ‖(z - (r : ℂ)) ^ j * (n : ℂ) ^ (z - 1) / (z ^ (k + 1) * Complex.Gamma z)‖ =
          ‖((z - (r : ℂ)) ^ j * (n : ℂ) ^ (z - 1) / z ^ k) * invZGamma z‖ := heq hz
      rw [hrew, norm_mul]
      exact (mul_le_mul_of_nonneg_left (hCg r hr_pos.le z hz_norm.le).1 (norm_nonneg _)).trans_eq
        (mul_comm _ _)
  calc
    circleArcIntegral r
        (fun z ↦ ‖(z - (r : ℂ)) ^ j * (n : ℂ) ^ (z - 1) / (z ^ (k + 1) * Complex.Gamma z)‖)
        ≤ (Cg * (r + 1) ^ (Cg * r)) *
            (C0 * poissonProb (Real.log n) (k - 1) * (Real.sqrt k / Real.log n) ^ j) :=
      hbound_int.trans (mul_le_mul_of_nonneg_left (hC0 n k hk hkn) (by positivity))
    _ = _ := by ring

private lemma iteratedDeriv_const_mul_exp_mul (m : ℕ) (a c : ℂ) :
    iteratedDeriv m (fun z : ℂ ↦ a * Complex.exp (c * z)) =
      fun z : ℂ ↦ a * c ^ m * Complex.exp (c * z) := by
  induction m with
  | zero => ext z; simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext z
    have h1 : HasDerivAt (fun w : ℂ ↦ c * w) c z := by simpa using (hasDerivAt_id z).const_mul c
    have h2 := h1.cexp.const_mul (a * c ^ k)
    exact (show HasDerivAt (fun w : ℂ ↦ a * c ^ k * Complex.exp (c * w))
      (a * c ^ (k + 1) * Complex.exp (c * z)) z by convert h2 using 1; ring).deriv

/-- Exact Cauchy evaluation of $\oint_{|z| = r} n^{z - 1} z^{-k}\, dz =
2 \pi i \cdot \mathbb{P}(\mathrm{Po}(\log n) = k - 1)$ for $n \ge 2$, $k \ge 1$, and $r > 0$. -/
theorem circleIntegral_cpow_div_pow {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    (∮ z in C((0 : ℂ), r), (n : ℂ) ^ (z - 1) / z ^ k) =
      2 * Real.pi * Complex.I * (poissonProb (Real.log n) (k - 1) : ℂ) := by
  set m : ℕ := k - 1
  have hk_eq : k = m + 1 := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set c : ℂ := Complex.log (n : ℂ)
  set f : ℂ → ℂ := fun z ↦ (n : ℂ)⁻¹ * Complex.exp (c * z)
  have hf_eq : ∀ z : ℂ, (n : ℂ) ^ (z - 1) = f z := fun z ↦ by
    rw [Complex.cpow_def_of_ne_zero hn_ne]
    have hexp_neg : Complex.exp (-c) = (n : ℂ)⁻¹ := by rw [Complex.exp_neg, Complex.exp_log hn_ne]
    simp only [f, ← hexp_neg, ← Complex.exp_add]; congr 1; ring
  have hdiff : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) r) :=
    (by fun_prop : Differentiable ℂ f).differentiableOn
  have hcongr : (∮ z in C((0 : ℂ), r), (n : ℂ) ^ (z - 1) / z ^ k) =
      ∮ z in C((0 : ℂ), r), (1 / (z - 0) ^ (m + 1)) • f z :=
    circleIntegral.integral_congr hr.le fun z _ ↦ by
      rw [hf_eq z, hk_eq, sub_zero, smul_eq_mul, one_div, inv_mul_eq_div]
  rw [hcongr, hdiff.circleIntegral_one_div_sub_center_pow_smul hr m,
    iteratedDeriv_const_mul_exp_mul]
  simp only [mul_zero, Complex.exp_zero, mul_one, smul_eq_mul]
  have hc_real : c = (Real.log n : ℂ) := by
    simp only [c, ← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
  rw [hc_real, poissonProb_log_eq (by omega : 1 ≤ n) m]
  push_cast; ring

/-- Lemma 2.8, identity (2.8) (`eq:int 2`): the first-order saddle-point integral vanishes
identically when $r = (k - 1) / \log n$. -/
theorem lemma_3integrals_vanish {n k : ℕ} (hk : 1 < k) (hkn : k ≤ n) :
    let r : ℝ := ((k : ℝ) - 1) / Real.log n
    (∮ z in C((0 : ℂ), r), (z - (r : ℂ)) * (n : ℂ) ^ (z - 1) / z ^ k) = 0 := by
  intro r
  have hn2 : 2 ≤ n := by omega
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hr_pos : 0 < r :=
    div_pos (by have : (2 : ℝ) ≤ k := (by exact_mod_cast hk); linarith) hlogn_pos
  have hsphere_ne : ∀ z ∈ Metric.sphere (0 : ℂ) r, z ≠ 0 := fun z hz h0 ↦ by
    simp only [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hz; linarith
  have hcont_div : ∀ j : ℕ, ContinuousOn (fun z : ℂ ↦ (n : ℂ) ^ (z - 1) / z ^ j)
      (Metric.sphere (0 : ℂ) r) := fun j ↦
    (continuous_cpow_nat_sub_one (by omega)).continuousOn.div (continuous_id.pow j).continuousOn
      fun z hz ↦ pow_ne_zero j (hsphere_ne z hz)
  have hcongr : (∮ z in C((0 : ℂ), r), (z - (r : ℂ)) * (n : ℂ) ^ (z - 1) / z ^ k) =
      ∮ z in C((0 : ℂ), r),
        ((n : ℂ) ^ (z - 1) / z ^ (k - 1) - (r : ℂ) * ((n : ℂ) ^ (z - 1) / z ^ k)) := by
    refine circleIntegral.integral_congr hr_pos.le fun z hz ↦ ?_
    have hz_ne := hsphere_ne z hz
    set m : ℕ := k - 1
    have hk_eq : k = m + 1 := by omega
    rw [hk_eq, pow_succ]; field_simp
  have hci_mul : CircleIntegrable (fun z : ℂ ↦ (r : ℂ) * ((n : ℂ) ^ (z - 1) / z ^ k)) 0 r :=
    (continuousOn_const.mul (hcont_div k)).circleIntegrable hr_pos.le
  rw [hcongr, circleIntegral.integral_sub ((hcont_div (k - 1)).circleIntegrable hr_pos.le) hci_mul,
    circleIntegral.integral_const_mul,
    circleIntegral_cpow_div_pow hn2 (by omega : 1 ≤ k - 1) hr_pos,
    circleIntegral_cpow_div_pow hn2 (by omega : 1 ≤ k) hr_pos]
  have hcancel : poissonProb (Real.log n) (k - 1 - 1) -
      r * poissonProb (Real.log n) (k - 1) = 0 := by
    rw [poissonProb_log_eq (by omega : 1 ≤ n), poissonProb_log_eq (by omega : 1 ≤ n)]
    have hm_eq : k - 1 = (k - 1 - 1) + 1 := by omega
    have hfac : ((k - 1).factorial : ℝ) = ((k : ℝ) - 1) * ((k - 1 - 1).factorial : ℝ) := by
      conv_lhs => rw [hm_eq, Nat.factorial_succ]
      push_cast
      have hsub : ((k - 1 - 1 : ℕ) : ℝ) + 1 = (k : ℝ) - 1 := by
        have h1 : ((k - 1 - 1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k - 1 - 1 + 1 = k - 1)
        simp only [Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ k)] at h1; exact h1
      rw [hsub]
    have hpow : (Real.log n) ^ (k - 1) = Real.log n * (Real.log n) ^ (k - 1 - 1) := by
      conv_lhs => rw [hm_eq, pow_succ']
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hfac_ne : ((k - 1 - 1).factorial : ℝ) ≠ 0 := by positivity
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ k := (by exact_mod_cast hk); linarith
    simp only [r, hfac, hpow]; field_simp; ring
  have hcast : (poissonProb (Real.log n) (k - 1 - 1) : ℂ) -
      (r : ℂ) * (poissonProb (Real.log n) (k - 1) : ℂ) = 0 := by exact_mod_cast hcancel
  linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hcast

/-! ### Section 4: Hwang's Asymptotic Formula (eq. (1.5)) for `genBinom` -/

private lemma norm_circleIntegral_le_circleArcIntegral {r : ℝ} (hr : 0 < r) (f : ℂ → ℂ) :
    ‖∮ z in C((0 : ℂ), r), f z‖ ≤ circleArcIntegral r (fun z ↦ ‖f z‖) := by
  rw [circleIntegral, circleArcIntegral_def]
  have hderiv : ∀ θ : ℝ, ‖deriv (circleMap (0 : ℂ) r) θ • f (circleMap (0 : ℂ) r θ)‖ =
      r * ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := fun θ ↦ by
    rw [deriv_circleMap, smul_eq_mul, norm_mul, norm_mul, circleMap, zero_add, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_I, mul_one, mul_comm (θ : ℂ) Complex.I]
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

private lemma taylor_rem_invZGamma {A M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) A, ‖iteratedDeriv 2 invZGamma w‖ ≤ M)
    {r : ℝ} (hrA : |r| ≤ A) {z : ℂ} (hzA : ‖z‖ ≤ A) :
    ‖invZGamma z - invZGamma (r : ℂ) - deriv invZGamma (r : ℂ) * (z - (r : ℂ))‖ ≤
      M * ‖z - (r : ℂ)‖ ^ 2 := by
  set d : ℂ := z - (r : ℂ)
  set w : ℝ → ℂ := fun t ↦ (r : ℂ) + (t : ℂ) * d
  have hw_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t ∈ Metric.closedBall (0 : ℂ) A := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right,
      show w t = ((1 - t : ℝ) : ℂ) * (r : ℂ) + (t : ℂ) * z by simp only [w, d]; push_cast; ring]
    have hr_norm : ‖(r : ℂ)‖ ≤ A := by simpa [Complex.norm_real] using hrA
    calc
      ‖((1 - t : ℝ) : ℂ) * (r : ℂ) + (t : ℂ) * z‖
          ≤ ‖((1 - t : ℝ) : ℂ) * (r : ℂ)‖ + ‖(t : ℂ) * z‖ := norm_add_le _ _
      _ = (1 - t) * ‖(r : ℂ)‖ + t * ‖z‖ := by
        simp only [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t), Real.norm_of_nonneg ht.1]
      _ ≤ (1 - t) * A + t * A :=
        add_le_add (mul_le_mul_of_nonneg_left hr_norm (by linarith [ht.2]))
          (mul_le_mul_of_nonneg_left hzA ht.1)
      _ = A := by ring
  have hcont_d : Continuous (fun t : ℝ ↦ deriv invZGamma (w t) * d) :=
    (differentiable_invZGamma.deriv.continuous.comp (by fun_prop)).mul continuous_const
  have hftc : invZGamma z - invZGamma (r : ℂ) =
      ∫ t in (0 : ℝ)..1, deriv invZGamma (w t) * d := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ invZGamma (w s)) (deriv invZGamma (w t) * d) t := fun t _ ↦ by
      have hw' : HasDerivAt w d t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        simpa [w] using (h1.mul_const d).const_add (r : ℂ)
      have hc := (differentiable_invZGamma (w t)).hasDerivAt.scomp t hw'
      rw [smul_eq_mul, mul_comm] at hc
      exact hc
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_d.intervalIntegrable 0 1)
    rw [show w 1 = z by simp [w, d], show w 0 = (r : ℂ) by simp [w]] at h
    exact h.symm
  have hdiff_eq : invZGamma z - invZGamma (r : ℂ) - deriv invZGamma (r : ℂ) * d =
      ∫ t in (0 : ℝ)..1, (deriv invZGamma (w t) - deriv invZGamma (r : ℂ)) * d := by
    rw [hftc]
    conv_lhs => rw [show deriv invZGamma (r : ℂ) * d =
      ∫ _ in (0 : ℝ)..1, deriv invZGamma (r : ℂ) * d by simp]
    rw [← intervalIntegral.integral_sub (hcont_d.intervalIntegrable _ _) intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hdiff_eq]
  have hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(deriv invZGamma (w t) - deriv invZGamma (r : ℂ)) * d‖ ≤ M * ‖d‖ ^ 2 := fun t ht ↦ by
    have hmvt := (convex_closedBall (0 : ℂ) A).norm_image_sub_le_of_norm_deriv_le
      (f := deriv invZGamma)
      (fun x _ ↦ differentiable_invZGamma.deriv x)
      (fun x hx ↦ by
        rw [show deriv (deriv invZGamma) x = iteratedDeriv 2 invZGamma x by
          rw [iteratedDeriv_succ, iteratedDeriv_one]]
        exact hbound x hx)
      (hw_mem 0 ⟨le_refl 0, zero_le_one⟩) (hw_mem t ht)
    have hwr : w t - (r : ℂ) = (t : ℂ) * d := by simp [w]
    simp only [show w 0 = (r : ℂ) by simp [w], hwr, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1] at hmvt
    rw [norm_mul]
    calc
      ‖deriv invZGamma (w t) - deriv invZGamma (r : ℂ)‖ * ‖d‖
          ≤ (M * (t * ‖d‖)) * ‖d‖ := mul_le_mul_of_nonneg_right hmvt (norm_nonneg _)
      _ = t * (M * ‖d‖ ^ 2) := by ring
      _ ≤ 1 * (M * ‖d‖ ^ 2) := mul_le_mul_of_nonneg_right ht.2 (by positivity)
      _ = M * ‖d‖ ^ 2 := one_mul _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := M * ‖d‖ ^ 2)
    (f := fun t : ℝ ↦ (deriv invZGamma (w t) - deriv invZGamma (r : ℂ)) * d)
    fun t ht ↦ hlip t ⟨le_of_lt (by simpa [Set.uIoc_of_le zero_le_one] using ht.1),
      by simpa [Set.uIoc_of_le zero_le_one] using ht.2⟩

/-- Hwang's saddle-point asymptotic formula (eq. (1.5)) for the Cauchy integral of
$\binom{n + z - 1}{n} / z^{k + 1}$ on $|z| = r = (k - 1) / \log n \le A$. -/
theorem hwang_genBinom_asymptotic {A : ℝ} (hA : 0 < A) :
    ∃ C > 0, ∀ (n k : ℕ), 2 ≤ n → 1 < k → k ≤ n →
      let r : ℝ := ((k : ℝ) - 1) / Real.log n
      r ≤ A →
        ‖(1 / (2 * Real.pi * Complex.I)) *
            (∮ z in C((0 : ℂ), r), genBinom n z / z ^ (k + 1)) -
          (poissonProb (Real.log n) (k - 1) : ℂ) * invZGamma (r : ℂ)‖ ≤
          C * poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) := by
  obtain ⟨Cb, hCb_pos, hCb⟩ := lemma_binom_and_gamma
  obtain ⟨Cd, hCd_pos, hCd⟩ := lemma_gamma_deriv2
  obtain ⟨C0, hC0_pos, hC0⟩ := lemma_3integrals_one 0
  obtain ⟨C2, hC2_pos, hC2⟩ := lemma_3integrals_one 2
  set MA : ℝ := Cd * (A + 1) ^ (Cd * A)
  set BA : ℝ := Cb * (A + 1) ^ (Cb * A)
  refine ⟨3 * BA * C0 + MA * C2, by positivity, fun n k hn hk hkn ↦ ?_⟩
  intro r hrA
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < n := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk); linarith
  have hr_pos : 0 < r := div_pos hk1_pos hlogn_pos
  have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hcpow_c := continuous_cpow_nat_sub_one (n := n) (by omega)
  have hgb_c : Continuous (fun z : ℂ ↦ genBinom n z) := by
    rw [show (fun z : ℂ ↦ genBinom n z) =
      fun z : ℂ ↦ (ascPochhammer ℂ n).eval z / (n.factorial : ℂ) from funext (genBinom_def n)]
    fun_prop
  have hsphere_ne : ∀ z ∈ Metric.sphere (0 : ℂ) r, z ≠ 0 := fun z hz h0 ↦ by
    simp only [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hz; linarith
  have hdiv_c : ContinuousOn (fun z : ℂ ↦ (n : ℂ) ^ (z - 1) / z ^ k) (Metric.sphere (0 : ℂ) r) :=
    hcpow_c.continuousOn.div (continuous_id.pow k).continuousOn
      fun z hz ↦ pow_ne_zero k (hsphere_ne z hz)
  set f1 : ℂ → ℂ := fun z ↦ (genBinom n z - (n : ℂ) ^ (z - 1) / Complex.Gamma z) / z ^ (k + 1)
  set R : ℂ → ℂ := fun z ↦ invZGamma z - invZGamma (r : ℂ) - deriv invZGamma (r : ℂ) * (z - (r : ℂ))
  set f2 : ℂ → ℂ := fun z ↦ R z * ((n : ℂ) ^ (z - 1) / z ^ k)
  set g0 : ℂ → ℂ := fun z ↦ invZGamma (r : ℂ) * ((n : ℂ) ^ (z - 1) / z ^ k)
  set g1 : ℂ → ℂ := fun z ↦ deriv invZGamma (r : ℂ) * ((z - (r : ℂ)) * (n : ℂ) ^ (z - 1) / z ^ k)
  have hf1_eq : Set.EqOn f1
      (fun z ↦ genBinom n z / z ^ (k + 1) - invZGamma z * ((n : ℂ) ^ (z - 1) / z ^ k))
      (Metric.sphere (0 : ℂ) r) := fun z hz ↦ by
    have hz0 := hsphere_ne z hz
    simp only [f1]
    rw [sub_div, div_eq_mul_inv ((n : ℂ) ^ (z - 1)), inv_Gamma_eq_mul_invZGamma, pow_succ]
    field_simp
  have hf1_cont : ContinuousOn f1 (Metric.sphere (0 : ℂ) r) :=
    ContinuousOn.congr ((hgb_c.continuousOn.div (continuous_id.pow (k + 1)).continuousOn
      fun z hz ↦ pow_ne_zero _ (hsphere_ne z hz)).sub
      (differentiable_invZGamma.continuous.continuousOn.mul hdiv_c)) hf1_eq
  have hf2_cont : ContinuousOn f2 (Metric.sphere (0 : ℂ) r) :=
    ((differentiable_invZGamma.continuous.sub continuous_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul hdiv_c
  have hg0_cont : ContinuousOn g0 (Metric.sphere (0 : ℂ) r) := continuousOn_const.mul hdiv_c
  have hg1_cont : ContinuousOn g1 (Metric.sphere (0 : ℂ) r) :=
    continuousOn_const.mul (((continuous_id.sub continuous_const).mul hcpow_c).continuousOn.div
      (continuous_id.pow k).continuousOn fun z hz ↦ pow_ne_zero _ (hsphere_ne z hz))
  have hdecomp : (∮ z in C((0 : ℂ), r), genBinom n z / z ^ (k + 1)) =
      (2 * Real.pi * Complex.I) * ((poissonProb (Real.log n) (k - 1) : ℂ) * invZGamma (r : ℂ)) +
      (∮ z in C((0 : ℂ), r), f1 z) + (∮ z in C((0 : ℂ), r), f2 z) := by
    have hpt : Set.EqOn (fun z ↦ genBinom n z / z ^ (k + 1))
        (fun z ↦ (g0 z + g1 z) + (f1 z + f2 z)) (Metric.sphere (0 : ℂ) r) := fun z hz ↦ by
      have h1 : f1 z = genBinom n z / z ^ (k + 1) - invZGamma z * ((n : ℂ) ^ (z - 1) / z ^ k) :=
        hf1_eq hz
      simp only [g0, g1, f2, R]; rw [h1]; ring
    have hci_g01 : CircleIntegrable (fun z ↦ g0 z + g1 z) 0 r :=
      (hg0_cont.add hg1_cont).circleIntegrable hr_pos.le
    have hci_f12 : CircleIntegrable (fun z ↦ f1 z + f2 z) 0 r :=
      (hf1_cont.add hf2_cont).circleIntegrable hr_pos.le
    rw [circleIntegral.integral_congr hr_pos.le hpt,
      circleIntegral.integral_add hci_g01 hci_f12,
      circleIntegral.integral_add (hg0_cont.circleIntegrable hr_pos.le)
        (hg1_cont.circleIntegrable hr_pos.le),
      circleIntegral.integral_add (hf1_cont.circleIntegrable hr_pos.le)
        (hf2_cont.circleIntegrable hr_pos.le)]
    have hg0_val : (∮ z in C((0 : ℂ), r), g0 z) =
        (2 * Real.pi * Complex.I) *
          ((poissonProb (Real.log n) (k - 1) : ℂ) * invZGamma (r : ℂ)) := by
      simp only [g0]
      rw [circleIntegral.integral_const_mul,
        circleIntegral_cpow_div_pow hn (by omega : 1 ≤ k) hr_pos]; ring
    have hg1_val : (∮ z in C((0 : ℂ), r), g1 z) = 0 := by
      simp only [g1]
      rw [circleIntegral.integral_const_mul, lemma_3integrals_vanish hk hkn, mul_zero]
    rw [hg0_val, hg1_val, add_zero, add_assoc]
  have hdiff_eq : (1 / (2 * Real.pi * Complex.I)) *
      (∮ z in C((0 : ℂ), r), genBinom n z / z ^ (k + 1)) -
      (poissonProb (Real.log n) (k - 1) : ℂ) * invZGamma (r : ℂ) =
      (1 / (2 * Real.pi * Complex.I)) *
        ((∮ z in C((0 : ℂ), r), f1 z) + (∮ z in C((0 : ℂ), r), f2 z)) := by
    rw [hdecomp]; field_simp; ring
  have hbase_c : ∀ j : ℕ, ContinuousOn (fun z : ℂ ↦ (z - (r : ℂ)) ^ j * (n : ℂ) ^ (z - 1) / z ^ k)
      (Metric.sphere (0 : ℂ) r) := fun j ↦
    (((continuous_id.sub continuous_const).pow j).mul hcpow_c).continuousOn.div
      (continuous_id.pow k).continuousOn fun z hz ↦ pow_ne_zero k (hsphere_ne z hz)
  have hf1_bound : ‖∮ z in C((0 : ℂ), r), f1 z‖ ≤
      (3 * BA * C0) * poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) := by
    have hlog3 : 1 / ((n : ℝ) * r) ≤ 3 * ((k : ℝ) / (Real.log n) ^ 2) := by
      have hfac3 := Real.pow_div_factorial_le_exp (x := Real.log n)
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) 3
      rw [Real.exp_log hn_pos, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num] at hfac3
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hkk1 : (2 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
      have hcube : (Real.log n) ^ 3 ≤ 3 * (n : ℝ) * (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
      have hr_inv : 1 / ((n : ℝ) * r) = Real.log n / ((n : ℝ) * ((k : ℝ) - 1)) := by
        simp only [r]; field_simp
      rw [hr_inv, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have harc_le := circleArcIntegral_mono_const_mul hr_pos (C := BA * (1 / ((n : ℝ) * r)))
      hf1_cont.norm (hbase_c 0).norm fun z hz ↦ by
        have hz_norm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        have hbg := hCb A hA z (hz_norm.le.trans hrA) n (by omega)
        simp only [f1, pow_zero, one_mul, norm_div, norm_pow, hz_norm,
          norm_cpow_nat_sub_one (by omega : 1 ≤ n)]
        calc
          ‖genBinom n z - (n : ℂ) ^ (z - 1) / Complex.Gamma z‖ / r ^ (k + 1)
              ≤ (BA * (n : ℝ) ^ (z.re - 2)) / r ^ (k + 1) :=
            div_le_div_of_nonneg_right hbg (by positivity)
          _ = BA * (1 / ((n : ℝ) * r)) * ((n : ℝ) ^ (z.re - 2) * (n : ℝ) / r ^ k) := by
            rw [pow_succ]; field_simp
    have h3int := hC0 n k hk hkn
    simp only [pow_zero, mul_one] at h3int
    have hpois_nn : 0 ≤ poissonProb (Real.log n) (k - 1) := by
      rw [poissonProb_log_eq (by omega : 1 ≤ n)]; positivity
    calc
      ‖∮ z in C((0 : ℂ), r), f1 z‖
          ≤ (BA * (1 / ((n : ℝ) * r))) * (C0 * poissonProb (Real.log n) (k - 1)) :=
        ((norm_circleIntegral_le_circleArcIntegral hr_pos f1).trans harc_le).trans
          (mul_le_mul_of_nonneg_left h3int (by positivity))
      _ ≤ (BA * (3 * ((k : ℝ) / (Real.log n) ^ 2))) * (C0 * poissonProb (Real.log n) (k - 1)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog3 (by positivity)) (by positivity)
      _ = (3 * BA * C0) * poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) := by
        ring
  have hf2_bound : ‖∮ z in C((0 : ℂ), r), f2 z‖ ≤
      (MA * C2) * poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2) := by
    have harc_le := circleArcIntegral_mono_const_mul hr_pos (C := MA)
      hf2_cont.norm (hbase_c 2).norm fun z hz ↦ by
        have hz_norm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        have hR_le : ‖R z‖ ≤ MA * ‖z - (r : ℂ)‖ ^ 2 :=
          taylor_rem_invZGamma (by positivity)
            (fun w hw ↦ hCd A hA.le w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw))
            (by rwa [abs_of_pos hr_pos]) (hz_norm.le.trans hrA)
        simp only [f2, norm_mul, norm_div, norm_pow]
        exact (mul_le_mul_of_nonneg_right hR_le
          (div_nonneg (norm_nonneg ((n : ℂ) ^ (z - 1))) (pow_nonneg (norm_nonneg z) k))).trans_eq
          (by ring)
    have h3int := hC2 n k hk hkn
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg k)] at h3int
    calc
      ‖∮ z in C((0 : ℂ), r), f2 z‖
          ≤ MA * (C2 * poissonProb (Real.log n) (k - 1) * ((k : ℝ) / (Real.log n) ^ 2)) :=
        ((norm_circleIntegral_le_circleArcIntegral hr_pos f2).trans harc_le).trans
          (mul_le_mul_of_nonneg_left h3int (by positivity))
      _ = _ := by ring
  rw [hdiff_eq, norm_mul]
  have h2pi_le1 : ‖(1 : ℂ) / (2 * Real.pi * Complex.I)‖ ≤ 1 := by
    rw [one_div, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  calc
    ‖(1 : ℂ) / (2 * Real.pi * Complex.I)‖ *
        ‖(∮ z in C((0 : ℂ), r), f1 z) + (∮ z in C((0 : ℂ), r), f2 z)‖
        ≤ 1 * (‖∮ z in C((0 : ℂ), r), f1 z‖ + ‖∮ z in C((0 : ℂ), r), f2 z‖) :=
      mul_le_mul h2pi_le1 (norm_add_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ _ := by linarith

end Papers.arxiv_2008_05778

end
