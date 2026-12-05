module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kalev, Itay Hen, "Quantum Algorithm
   for Simulating Hamiltonian Dynamics with an Off-diagonal Series Expansion", arXiv:2006.02539,
   https://arxiv.org/abs/2006.02539, DOI: https://doi.org/10.22331/q-2021-04-08-426. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2006_02539.DividedDifference

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Analytic Bounds, Pyramid Recursion, and Time-Doubling for Exponential Divided Differences

This module develops the analytic properties of exponential divided differences used in
Kalev & Hen (`arXiv:2006.02539`, Section 3.2 and Appendices A.2, D, and F): the 1D integral
recurrence, the sharp unit-disk and `|t|^q / q!` bounds for arbitrary (possibly repeated) real
energies, global-phase shift factorization, the normalized binomial time-doubling rule, the
pyramid recursion for effective energy differences, the sharp second-order small-`τ` error bound
`(τ · R_E)^2 / 2`, a counterexample to the unscaled `< δt^2` bound of Appendix D, and exponential
convergence of the `ℓ`-step time-doubling table.

## Main definitions

* `Papers.arxiv_2006_02539.energyMean`, `Papers.arxiv_2006_02539.energySpread`: arithmetic
  mean and range width `R_E = max E - min E` of a finite energy tuple.
* `Papers.arxiv_2006_02539.timeDoublingStep`, `Papers.arxiv_2006_02539.timeDoublingInit`,
  `Papers.arxiv_2006_02539.exactDividedDiffTable`, `Papers.arxiv_2006_02539.timeDoublingIter`:
  exact and approximate upper-triangular tables for the Leibniz time-doubling algorithm
  (Appendix D, Eqs. (60)–(61)).

## Main results

* `normExpDividedDiff_succ_eq_integral`: 1D convolution integral recurrence.
* `norm_normExpDividedDiff_le`, `norm_expDividedDiff_le`: sharp bounds `‖e_{0q}(τ; x)‖ ≤ 1` and
  `‖e^{-i t [E₀, …, E_q]}‖ ≤ |t|^q / q!` for all (possibly repeated) real energies (Section 3.2).
* `expDividedDiff_add_const`, `expDividedDiff_sub_const`: global-phase shift factorization
  `e^{-i t [E₀, …, E_q]} = e^{-i t E₀} e^{-i t [ΔE₀, …, ΔE_q]}` (Eq. (9), Appendix A.2).
* `normExpDividedDiff_two_mul`: normalized binomial time-doubling rule (Appendix D, Eq. (58)).
* `effectiveEnergy_exp_recurrence`, `effectiveEnergy_log_recurrence`: pyramid recursion for
  effective energy differences (Appendix D, Eqs. (55)–(56)).
* `norm_normExpDividedDiff_sub_exp_mean_le`, `norm_factorial_mul_expDividedDiff_scaled_sub_le`:
  sharp second-order small-`τ` error bound `(τ · R_E)^2 / 2` (Appendix F).
* `smallTau_unit_bound_counterexample`: counterexample refuting the unscaled `< δt^2` inequality
  of Appendix D (line 781).
* `timeDoublingIter_error_bound`: `ℓ`-step time-doubling error `≤ (Δt · R_E)^2 / 2^{ℓ + 1}`.
-/

public section

namespace Papers.arxiv_2006_02539

open Finset BigOperators

/-! ### 1D integral recurrence, sharp norm bounds, and shift factorization -/

/-- Beta-function interval integral identity:
`∫ u in 0..1, u^a * (1 - u)^b = a! * b! / (a + b + 1)!`. -/
private lemma integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ a * (1 - u) ^ b =
      ((a.factorial : ℝ) * (b.factorial : ℝ)) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero,
      Nat.factorial_zero, Nat.cast_one, Nat.add_zero]
    rw [Nat.factorial_succ, Nat.cast_mul]
    have ha0 : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    field_simp [ha0]
    push_cast
    ring
  | succ b ih =>
    let U : ℝ → ℝ := fun x ↦ x ^ (a + 1) / ((a + 1 : ℕ) : ℝ)
    let U' : ℝ → ℝ := fun x ↦ x ^ a
    let V : ℝ → ℝ := fun x ↦ (1 - x) ^ (b + 1)
    let V' : ℝ → ℝ := fun x ↦ -((b + 1 : ℕ) : ℝ) * (1 - x) ^ b
    have hU : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt U (U' x) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * x ^ a) x := by
        simpa using hasDerivAt_pow (a + 1) x
      have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
      convert h1.div_const ((a + 1 : ℕ) : ℝ) using 1
      simp only [U']
      field_simp [ha1]
    have hV : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt V (V' x) x := by
      intro x _
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) x :=
        (hasDerivAt_id x).const_sub (1 : ℝ)
      convert hsub.pow (b + 1) using 1
      simp only [V', Nat.add_sub_cancel]
      ring
    have hU'c : IntervalIntegrable U' MeasureTheory.volume 0 1 :=
      (continuous_pow a).intervalIntegrable 0 1
    have hV'c : IntervalIntegrable V' MeasureTheory.volume 0 1 :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow b)).intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV hU'c hV'c
    have hbdry : U 1 * V 1 - U 0 * V 0 = 0 := by
      simp [U, V, zero_pow (Nat.succ_ne_zero _)]
    have hleft : ∫ x in (0 : ℝ)..1, U' x * V x = ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1) :=
      rfl
    have hright :
        ∫ x in (0 : ℝ)..1, U x * V' x =
          -(((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) *
            ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp only [U, V']
      ring
    have heq : ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1) =
        (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) *
          ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
      have hswap : ∫ x in (0 : ℝ)..1, U' x * V x = - ∫ x in (0 : ℝ)..1, U x * V' x := by
        linarith
      rw [hleft, hswap, hright, neg_mul, neg_neg]
    rw [heq, ih (a + 1)]
    have hidx : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hidx, Nat.factorial_succ a, Nat.factorial_succ b]
    push_cast
    have ha1 : ((a : ℝ) + 1) ≠ 0 := by positivity
    field_simp [ha1]

/-- Complex version of the Beta-function interval integral identity. -/
private lemma integral_ofReal_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ u in (0 : ℝ)..1, ((u ^ a * (1 - u) ^ b : ℝ) : ℂ) =
      ((a.factorial : ℂ) * (b.factorial : ℂ)) / ((a + b + 1).factorial : ℂ) := by
  rw [intervalIntegral.integral_ofReal, integral_pow_mul_one_sub_pow]
  push_cast
  rfl

/-- Continuity of `τ ↦ normExpDividedDiff τ x` on `ℝ`. -/
@[fun_prop]
theorem continuous_normExpDividedDiff {q : ℕ} (x : Fin (q + 1) → ℝ) :
    Continuous (fun τ : ℝ ↦ normExpDividedDiff τ x) := by
  have heq : (fun τ : ℝ ↦ normExpDividedDiff τ x) =
      fun τ : ℝ ↦ ∑' m : ℕ,
        ((q.factorial : ℂ) / ((q + m).factorial : ℂ)) *
          ((-Complex.I * (τ : ℂ)) ^ m * completeHomog q m (fun j ↦ (x j : ℂ))) := by
    funext τ; exact normExpDividedDiff_eq_tsum τ x
  rw [heq, continuous_iff_continuousAt]
  intro τ₀
  have hrad : ContinuousOn
      (fun τ : ℝ ↦ ∑' m : ℕ,
        ((q.factorial : ℂ) / ((q + m).factorial : ℂ)) *
          ((-Complex.I * (τ : ℂ)) ^ m * completeHomog q m (fun j ↦ (x j : ℂ))))
      (Set.Icc (τ₀ - 1) (τ₀ + 1)) := by
    let R : ℝ := |τ₀| + 1
    let M : ℝ := ∑ j : Fin (q + 1), |x j|
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hx : ∀ j, ‖(x j : ℂ)‖ ≤ M := fun j ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun i ↦ |x i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    refine continuousOn_tsum
      (u := fun m : ℕ ↦ (R * M) ^ m / (m.factorial : ℝ))
      (fun m ↦ Continuous.continuousOn (by fun_prop))
      (Real.summable_pow_div_factorial (R * M)) (fun m τ hτ ↦ ?_)
    · have hτle : |τ| ≤ R := by
        rw [abs_le]
        have h1 := hτ.1
        have h2 := hτ.2
        have h3 := neg_abs_le τ₀
        have h4 := le_abs_self τ₀
        constructor <;> linarith
      rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, norm_mul, norm_pow,
        norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hch := norm_completeHomog_le q m (fun j ↦ (x j : ℂ)) hM hx
      have hfac : (q.factorial : ℝ) / ((q + m).factorial : ℝ) * ((m + q).choose q : ℝ) =
          1 / (m.factorial : ℝ) := by
        have h1 : (m + q).choose q * q.factorial * m.factorial = (q + m).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left q m)
          simpa [Nat.add_comm, Nat.add_sub_cancel] using this
        have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hqm0 : ((q + m).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q + m))
        have h1r : ((m + q).choose q : ℝ) * (q.factorial : ℝ) * (m.factorial : ℝ) =
            ((q + m).factorial : ℝ) := by exact_mod_cast h1
        field_simp [hm0, hqm0]
        linarith
      calc
        (q.factorial : ℝ) / ((q + m).factorial : ℝ) *
            (|τ| ^ m * ‖completeHomog q m (fun j ↦ (x j : ℂ))‖)
          ≤ (q.factorial : ℝ) / ((q + m).factorial : ℝ) *
              (R ^ m * (((m + q).choose q : ℝ) * M ^ m)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hτle m) hch
              (norm_nonneg _) (pow_nonneg (by positivity) m)
        _ = ((q.factorial : ℝ) / ((q + m).factorial : ℝ) * ((m + q).choose q : ℝ)) *
              ((R * M) ^ m) := by rw [mul_pow]; ring
        _ = (R * M) ^ m / (m.factorial : ℝ) := by rw [hfac]; ring
  exact hrad.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- 1D integral recurrence for `normExpDividedDiff`:
`e_{0, q+1}(τ; x₀, …, x_{q+1}) = (q + 1) ∫ u in 0..1, u^q · e^{-i τ (1 - u) x_{q+1}} ·
e_{0, q}(τ u; x₀, …, x_q)`. -/
theorem normExpDividedDiff_succ_eq_integral (τ : ℝ) {q : ℕ} (x : Fin (q + 2) → ℝ) :
    normExpDividedDiff τ x =
      ((q + 1 : ℕ) : ℂ) *
        ∫ u in (0 : ℝ)..1,
          ((u ^ q : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (τ : ℂ) * ((1 - u : ℝ) : ℂ) * (x (Fin.last (q + 1)) : ℂ)) *
            normExpDividedDiff (τ * u) (x ∘ Fin.castSucc) := by
  let a : ℂ := -Complex.I * (τ : ℂ)
  let c : ℂ := (x (Fin.last (q + 1)) : ℂ)
  let x' : Fin (q + 1) → ℝ := x ∘ Fin.castSucc
  let term : ℕ → ℝ → ℂ := fun m u ↦
    ∑ k ∈ Finset.range (m + 1),
      ((u ^ (q + k) * (1 - u) ^ (m - k) : ℝ) : ℂ) *
        (((q.factorial : ℂ) / ((q + k).factorial : ℂ) / ((m - k).factorial : ℂ)) *
          (a ^ m * (c ^ (m - k) * completeHomog q k (fun j ↦ (x' j : ℂ)))))
  have hintegrand : ∀ u : ℝ,
      ((u ^ q : ℝ) : ℂ) * Complex.exp (a * ((1 - u : ℝ) : ℂ) * c) *
          normExpDividedDiff (τ * u) x' =
        ∑' m : ℕ, term m u := by
    intro u
    let f : ℕ → ℂ := fun j ↦ (a * ((1 - u : ℝ) : ℂ) * c) ^ j / (j.factorial : ℂ)
    let g : ℕ → ℂ := fun k ↦
      ((q.factorial : ℂ) / ((q + k).factorial : ℂ)) *
        ((a * (u : ℂ)) ^ k * completeHomog q k (fun j ↦ (x' j : ℂ)))
    have hf_sum : Summable (fun j ↦ ‖f j‖) := by
      refine (Real.summable_pow_div_factorial ‖a * ((1 - u : ℝ) : ℂ) * c‖).congr fun j ↦ ?_
      simp [f]
    have hg_sum : Summable (fun k ↦ ‖g k‖) := by
      have hs := summable_norm_normExpDividedDiff_term (τ * u) x'
      refine hs.congr fun k ↦ ?_
      simp [g, a, Complex.ofReal_mul, mul_assoc]
    have hexp : Complex.exp (a * ((1 - u : ℝ) : ℂ) * c) = ∑' j : ℕ, f j := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    have hnd : normExpDividedDiff (τ * u) x' = ∑' k : ℕ, g k := by
      rw [normExpDividedDiff_eq_tsum]
      refine tsum_congr fun k ↦ ?_
      simp [g, a, Complex.ofReal_mul, mul_assoc]
    rw [mul_assoc, hexp, hnd,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_sum hg_sum, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
    simp only [term]
    rw [← Finset.sum_range_reflect
      (fun k ↦ ((u ^ (q + k) * (1 - u) ^ (m - k) : ℝ) : ℂ) *
        (((q.factorial : ℂ) / ((q + k).factorial : ℂ) / ((m - k).factorial : ℂ)) *
          (a ^ m * (c ^ (m - k) * completeHomog q k (fun j ↦ (x' j : ℂ)))))) (m + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : m + 1 - 1 - j = m - j := by omega
    have h2 : m - (m - j) = j := by omega
    rw [h1, h2]
    simp only [f, g, Complex.ofReal_mul, Complex.ofReal_pow, pow_add, mul_pow]
    have ha_pow : a ^ m = a ^ j * a ^ (m - j) := by rw [← pow_add, Nat.add_sub_of_le hjm]
    rw [ha_pow]
    ring
  let M : ℝ := |x (Fin.last (q + 1))| + ∑ j : Fin (q + 1), |x' j|
  have hM : 0 ≤ M := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hcM : ‖c‖ ≤ M := by
    simp only [c, Complex.norm_real, Real.norm_eq_abs, M]
    linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun j : Fin (q + 1) ↦ |x' j|)
      (fun _ _ ↦ abs_nonneg _)]
  have hx'M : ∀ j, ‖(x' j : ℂ)‖ ≤ M := fun j ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hle : |x' j| ≤ ∑ i : Fin (q + 1), |x' i| :=
      Finset.single_le_sum (f := fun i ↦ |x' i|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    linarith [abs_nonneg (x (Fin.last (q + 1)))]
  have ha_norm : ‖a‖ = |τ| := by
    simp [a, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  let bound : ℕ → ℝ := fun m ↦ (2 * |τ| * M) ^ m / (m.factorial : ℝ)
  have hbound_sum : Summable bound := Real.summable_pow_div_factorial (2 * |τ| * M)
  have hterm_bound : ∀ m : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖term m u‖ ≤ bound m := by
    intro m u hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have h1u0 : 0 ≤ 1 - u := by linarith
    have hpow_le : ∀ k ≤ m, ‖((u ^ (q + k) * (1 - u) ^ (m - k) : ℝ) : ℂ)‖ ≤ 1 := fun k _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc
        u ^ (q + k) * (1 - u) ^ (m - k)
          ≤ 1 * (1 - u) ^ (m - k) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hu0 hu1) (pow_nonneg h1u0 _)
        _ = (1 - u) ^ (m - k) := one_mul _
        _ ≤ 1 := pow_le_one₀ h1u0 (by linarith)
    calc
      ‖term m u‖
        ≤ ∑ k ∈ Finset.range (m + 1),
            ‖((u ^ (q + k) * (1 - u) ^ (m - k) : ℝ) : ℂ) *
              (((q.factorial : ℂ) / ((q + k).factorial : ℂ) / ((m - k).factorial : ℂ)) *
                (a ^ m * (c ^ (m - k) * completeHomog q k (fun j ↦ (x' j : ℂ)))))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (m + 1),
            ((m.choose k : ℝ) / (m.factorial : ℝ)) * (|τ| * M) ^ m := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [norm_mul, norm_mul, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast,
            Complex.norm_natCast, norm_mul, norm_pow, ha_norm, norm_mul, norm_pow]
          have hch := norm_completeHomog_le q k (fun j ↦ (x' j : ℂ)) hM hx'M
          have hfac1 : (q.factorial : ℝ) / ((q + k).factorial : ℝ) * ((k + q).choose q : ℝ) =
              1 / (k.factorial : ℝ) := by
            have h1 : (k + q).choose q * q.factorial * k.factorial = (q + k).factorial := by
              have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left q k)
              simpa [Nat.add_comm, Nat.add_sub_cancel] using this
            have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            have hqk0 : ((q + k).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q + k))
            have h1r : ((k + q).choose q : ℝ) * (q.factorial : ℝ) * (k.factorial : ℝ) =
                ((q + k).factorial : ℝ) := by exact_mod_cast h1
            field_simp [hk0, hqk0]; linarith
          have hfac2 : 1 / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) =
              (m.choose k : ℝ) / (m.factorial : ℝ) := by
            have h1 : m.choose k * k.factorial * (m - k).factorial = m.factorial :=
              Nat.choose_mul_factorial_mul_factorial hkm
            have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            have hmk0 : ((m - k).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
            have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
            have h1r : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
                (m.factorial : ℝ) := by exact_mod_cast h1
            field_simp [hk0, hmk0, hm0]; linarith
          have hpowM : ‖c‖ ^ (m - k) * ‖completeHomog q k (fun j ↦ (x' j : ℂ))‖ ≤
              ((k + q).choose q : ℝ) * M ^ m := by
            calc
              ‖c‖ ^ (m - k) * ‖completeHomog q k (fun j ↦ (x' j : ℂ))‖
                ≤ M ^ (m - k) * (((k + q).choose q : ℝ) * M ^ k) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hcM _) hch (norm_nonneg _)
                    (pow_nonneg hM _)
              _ = ((k + q).choose q : ℝ) * (M ^ (m - k) * M ^ k) := by ring
              _ = ((k + q).choose q : ℝ) * M ^ m := by rw [← pow_add, Nat.sub_add_cancel hkm]
          calc
            ‖((u ^ (q + k) * (1 - u) ^ (m - k) : ℝ) : ℂ)‖ *
                ((q.factorial : ℝ) / ((q + k).factorial : ℝ) / ((m - k).factorial : ℝ) *
                  (|τ| ^ m * (‖c‖ ^ (m - k) * ‖completeHomog q k (fun j ↦ (x' j : ℂ))‖)))
              ≤ 1 * ((q.factorial : ℝ) / ((q + k).factorial : ℝ) / ((m - k).factorial : ℝ) *
                  (|τ| ^ m * (((k + q).choose q : ℝ) * M ^ m))) := by
                refine mul_le_mul (hpow_le k hkm) ?_ (by positivity) zero_le_one
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hpowM (pow_nonneg (abs_nonneg _) m)) (by positivity)
            _ = (((q.factorial : ℝ) / ((q + k).factorial : ℝ) * ((k + q).choose q : ℝ)) /
                  ((m - k).factorial : ℝ)) * ((|τ| * M) ^ m) := by rw [mul_pow]; ring
            _ = ((m.choose k : ℝ) / (m.factorial : ℝ)) * (|τ| * M) ^ m := by
                rw [hfac1, div_div, hfac2]
      _ = bound m := by
          rw [← Finset.sum_mul, ← Finset.sum_div]
          have h2m : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) = (2 : ℝ) ^ m := by
            exact_mod_cast Nat.sum_range_choose m
          rw [h2m]
          simp only [bound, mul_pow]
          ring
  have hint_eq :
      ∫ u in (0 : ℝ)..1, (∑' m : ℕ, term m u) = ∑' m : ℕ, ∫ u in (0 : ℝ)..1, term m u := by
    have hcont : ∀ m : ℕ, Continuous (term m) := fun m ↦ by
      unfold term
      fun_prop
    have hint_ae : ∀ m : ℕ,
        MeasureTheory.IntegrableOn (term m) (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume :=
      fun m ↦ (hcont m).integrableOn_Ioc
    have hbound_ae : ∀ m : ℕ, ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)),
        ‖term m u‖ ≤ bound m := fun m ↦
      (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun u hu ↦ hterm_bound m u ⟨hu.1.le, hu.2⟩)
    have hbound_int :
        Summable (fun m : ℕ ↦ ∫ _ in Set.Ioc (0 : ℝ) 1, bound m) := by
      simpa [MeasureTheory.setIntegral_const, Real.volume_Ioc] using hbound_sum
    have htsum :=
      MeasureTheory.integral_tsum_of_summable_integral_norm hint_ae
        (hbound_int.of_nonneg_of_le (fun m ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
          (fun m ↦ MeasureTheory.integral_mono_ae (hint_ae m).norm
            (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)) (hbound_ae m)))
    rw [intervalIntegral.integral_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact htsum.symm
  have hterm_int : ∀ m : ℕ,
      ((q + 1 : ℕ) : ℂ) * ∫ u in (0 : ℝ)..1, term m u =
        (((q + 1).factorial : ℂ) / ((q + 1 + m).factorial : ℂ)) *
          (a ^ m * completeHomog (q + 1) m (fun j ↦ (x j : ℂ))) := by
    intro m
    simp only [term]
    rw [intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_finsetSum (Finset.range (m + 1)) (fun k _ ↦
        (Continuous.integrableOn_Ioc (by fun_prop)))]
    simp_rw [← intervalIntegral.integral_of_le zero_le_one]
    rw [Finset.mul_sum, completeHomog_succ_idx, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [intervalIntegral.integral_mul_const, integral_ofReal_pow_mul_one_sub_pow (q + k) (m - k)]
    have hidx : q + k + (m - k) + 1 = q + 1 + m := by omega
    rw [hidx, Nat.factorial_succ q]
    have hqk0 : ((q + k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q + k))
    have hmk0 : ((m - k).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
    have hqm0 : ((q + 1 + m).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q + 1 + m))
    push_cast
    field_simp [hqk0, hmk0, hqm0]
    rfl
  have hcongr :
      ∫ u in (0 : ℝ)..1,
        ((u ^ q : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (τ : ℂ) * ((1 - u : ℝ) : ℂ) * (x (Fin.last (q + 1)) : ℂ)) *
          normExpDividedDiff (τ * u) (x ∘ Fin.castSucc) =
      ∫ u in (0 : ℝ)..1, ∑' m : ℕ, term m u :=
    intervalIntegral.integral_congr fun u _ ↦ hintegrand u
  rw [hcongr, hint_eq, ← tsum_mul_left, normExpDividedDiff_eq_tsum]
  refine tsum_congr fun m ↦ (hterm_int m).symm

/-- Sharp unit-disk norm bound for `normExpDividedDiff`: `‖e_{0q}(τ; x)‖ ≤ 1` for all `τ : ℝ`
and all real (possibly repeated) nodes `x : Fin (q + 1) → ℝ` (Appendix D, line 772). -/
theorem norm_normExpDividedDiff_le (τ : ℝ) :
    ∀ {q : ℕ} (x : Fin (q + 1) → ℝ), ‖normExpDividedDiff τ x‖ ≤ 1 := by
  intro q
  induction q generalizing τ with
  | zero =>
    intro x
    rw [normExpDividedDiff_zero_idx]
    have hre : (-Complex.I * (τ : ℂ) * (x 0 : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  | succ q ih =>
    intro x
    rw [normExpDividedDiff_succ_eq_integral, norm_mul, Complex.norm_natCast]
    have hbound :
        ‖∫ u in (0 : ℝ)..1,
            ((u ^ q : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (τ : ℂ) * ((1 - u : ℝ) : ℂ) *
                (x (Fin.last (q + 1)) : ℂ)) *
              normExpDividedDiff (τ * u) (x ∘ Fin.castSucc)‖ ≤
          ∫ u in (0 : ℝ)..1, u ^ q := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall fun u hu ↦ ?_)
        ((continuous_pow q).intervalIntegrable 0 1)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hu.1.le q)]
      have hexp :
          ‖Complex.exp (-Complex.I * (τ : ℂ) * ((1 - u : ℝ) : ℂ) *
            (x (Fin.last (q + 1)) : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [hexp, mul_one]
      exact mul_le_of_le_one_right (pow_nonneg hu.1.le q) (ih (τ * u) (x ∘ Fin.castSucc))
    have hint : ∫ u in (0 : ℝ)..1, u ^ q = 1 / ((q + 1 : ℕ) : ℝ) := by
      simp [integral_pow]
    calc
      ((q + 1 : ℕ) : ℝ) * ‖∫ u in (0 : ℝ)..1, _‖
        ≤ ((q + 1 : ℕ) : ℝ) * (∫ u in (0 : ℝ)..1, u ^ q) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = 1 := by
          rw [hint]
          have hne : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
          field_simp [hne]

/-- Sharp norm bound for exponential divided differences (Section 3.2, line 166):
`‖e^{-i t [E₀, …, E_q]}‖ ≤ |t|^q / q!` for all `t : ℝ` and arbitrary (possibly repeated) real
energies `E : Fin (q + 1) → ℝ`. -/
theorem norm_expDividedDiff_le (t : ℝ) {q : ℕ} (E : Fin (q + 1) → ℝ) :
    ‖expDividedDiff (-Complex.I * (t : ℂ)) (fun j ↦ (E j : ℂ))‖ ≤
      |t| ^ q / (q.factorial : ℝ) := by
  rw [expDividedDiff_eq_mul_normExpDividedDiff, norm_mul, norm_div, norm_pow, norm_mul, norm_neg,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  exact mul_le_of_le_one_right (by positivity) (norm_normExpDividedDiff_le t E)

/-- Shift / global-phase factorization for `normExpDividedDiff`:
`e_{0q}(τ; x + c) = e^{-i τ c} · e_{0q}(τ; x)` for all (possibly repeated) real nodes. -/
theorem normExpDividedDiff_add_const (τ c : ℝ) :
    ∀ {q : ℕ} (x : Fin (q + 1) → ℝ),
      normExpDividedDiff τ (fun j ↦ x j + c) =
        Complex.exp (-Complex.I * (τ : ℂ) * (c : ℂ)) * normExpDividedDiff τ x := by
  intro q
  induction q generalizing τ with
  | zero =>
    intro x
    simp only [normExpDividedDiff_zero_idx, Complex.ofReal_add]
    rw [← Complex.exp_add]
    congr 1; ring
  | succ q ih =>
    intro x
    rw [normExpDividedDiff_succ_eq_integral, normExpDividedDiff_succ_eq_integral]
    rw [← mul_assoc, mul_comm (Complex.exp (-Complex.I * (τ : ℂ) * (c : ℂ))) ((q + 1 : ℕ) : ℂ),
      mul_assoc, ← intervalIntegral.integral_const_mul
        (r := Complex.exp (-Complex.I * (τ : ℂ) * (c : ℂ)))]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hcomp : ((fun j ↦ x j + c) ∘ Fin.castSucc) = fun j ↦ (x ∘ Fin.castSucc) j + c := rfl
    rw [hcomp, ih (τ * u) (x ∘ Fin.castSucc)]
    have hexp_split :
        Complex.exp (-Complex.I * (τ : ℂ) * ((1 - u : ℝ) : ℂ) *
            ((x (Fin.last (q + 1)) + c : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((τ * u : ℝ) : ℂ) * (c : ℂ)) =
        Complex.exp (-Complex.I * (τ : ℂ) * (c : ℂ)) *
          Complex.exp (-Complex.I * (τ : ℂ) * ((1 - u : ℝ) : ℂ) *
            (x (Fin.last (q + 1)) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast; ring
    calc
      ((u ^ q : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (τ : ℂ) * ((1 - u : ℝ) : ℂ) *
            ((x (Fin.last (q + 1)) + c : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * ((τ * u : ℝ) : ℂ) * (c : ℂ)) *
            normExpDividedDiff (τ * u) (x ∘ Fin.castSucc))
        = ((u ^ q : ℝ) : ℂ) *
            (Complex.exp (-Complex.I * (τ : ℂ) * ((1 - u : ℝ) : ℂ) *
              ((x (Fin.last (q + 1)) + c : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((τ * u : ℝ) : ℂ) * (c : ℂ))) *
            normExpDividedDiff (τ * u) (x ∘ Fin.castSucc) := by ring
      _ = Complex.exp (-Complex.I * (τ : ℂ) * (c : ℂ)) *
            (((u ^ q : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (τ : ℂ) * ((1 - u : ℝ) : ℂ) * (x (Fin.last (q + 1)) : ℂ)) *
              normExpDividedDiff (τ * u) (x ∘ Fin.castSucc)) := by
          rw [hexp_split]; ring

/-- Shift / global-phase factorization for `expDividedDiff` on all real (possibly repeated) nodes
(Eq. (9) and Appendix A.2, Eqs. (37)–(39)):
`e^{-i t [x₀ + c, …, x_q + c]} = e^{-i t c} · e^{-i t [x₀, …, x_q]}`. -/
theorem expDividedDiff_add_const (t c : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    expDividedDiff (-Complex.I * (t : ℂ)) (fun j ↦ ((x j + c : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (t : ℂ) * (c : ℂ)) *
        expDividedDiff (-Complex.I * (t : ℂ)) (fun j ↦ (x j : ℂ)) := by
  rw [expDividedDiff_eq_mul_normExpDividedDiff, normExpDividedDiff_add_const,
    expDividedDiff_eq_mul_normExpDividedDiff]
  ring

/-- Global-phase extraction with energy differences `Δ E_j = E_j - c` (Eq. (9) and Appendix A.2):
`e^{-i t [E₀, …, E_q]} = e^{-i t c} · e^{-i t [E₀ - c, …, E_q - c]}`. -/
theorem expDividedDiff_sub_const (t c : ℝ) {q : ℕ} (E : Fin (q + 1) → ℝ) :
    expDividedDiff (-Complex.I * (t : ℂ)) (fun j ↦ (E j : ℂ)) =
      Complex.exp (-Complex.I * (t : ℂ) * (c : ℂ)) *
        expDividedDiff (-Complex.I * (t : ℂ)) (fun j ↦ ((E j - c : ℝ) : ℂ)) := by
  have h := expDividedDiff_add_const t c (fun j ↦ E j - c)
  simpa only [sub_add_cancel] using h

/-! ### Normalized binomial time-doubling rule & pyramid recursion (Appendix D) -/

/-- Normalized Leibniz time-doubling rule (Appendix D, Eq. (58)):
`e_{0q}(τ; x) = 2^{-q} ∑_{m=0}^q C(q, m) · e_{0m}(τ/2; x₀..x_m) · e_{mq}(τ/2; x_m..x_q)`. -/
theorem normExpDividedDiff_two_mul (τ : ℝ) {q : ℕ} (x : Fin (q + 1) → ℝ) :
    normExpDividedDiff τ x =
      ((2 : ℂ) ^ q)⁻¹ *
        ∑ m : Fin (q + 1),
          ((q.choose m.1 : ℂ)) *
            normExpDividedDiff (τ / 2) (slicePrefix x (Nat.le_of_lt_succ m.2)) *
            normExpDividedDiff (τ / 2) (sliceSuffix x (Nat.le_of_lt_succ m.2)) := by
  by_cases hτ : τ = 0
  · subst hτ
    simp only [zero_div, normExpDividedDiff_zero_time, mul_one]
    have hsum : ∑ m : Fin (q + 1), (q.choose m.1 : ℂ) = (2 : ℂ) ^ q := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (q.choose k : ℂ)) (q + 1)]
      exact_mod_cast Nat.sum_range_choose q
    rw [hsum, inv_mul_cancel₀ (pow_ne_zero q (by norm_num))]
  · have hsplit : -Complex.I * (τ : ℂ) =
        -Complex.I * ((τ / 2 : ℝ) : ℂ) + -Complex.I * ((τ / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hleib := expDividedDiff_add (-Complex.I * ((τ / 2 : ℝ) : ℂ))
      (-Complex.I * ((τ / 2 : ℝ) : ℂ)) (fun j ↦ (x j : ℂ))
    rw [← hsplit] at hleib
    rw [normExpDividedDiff_eq_div_expDividedDiff hτ, hleib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hpref : slicePrefix (fun j ↦ (x j : ℂ)) (Nat.le_of_lt_succ m.2) =
        fun j ↦ ((slicePrefix x (Nat.le_of_lt_succ m.2) j : ℝ) : ℂ) := by
      funext j; simp
    have hsuf : sliceSuffix (fun j ↦ (x j : ℂ)) (Nat.le_of_lt_succ m.2) =
        fun j ↦ ((sliceSuffix x (Nat.le_of_lt_succ m.2) j : ℝ) : ℂ) := by
      funext j; simp
    rw [hpref, hsuf, expDividedDiff_eq_mul_normExpDividedDiff,
      expDividedDiff_eq_mul_normExpDividedDiff]
    have hmq : m.1 ≤ q := Nat.le_of_lt_succ m.2
    have hch : (q.choose m.1 : ℂ) * (m.1.factorial : ℂ) * ((q - m.1).factorial : ℂ) =
        (q.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmq
    have hτq0 : (-Complex.I * (τ : ℂ)) ^ q ≠ 0 :=
      pow_ne_zero q (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hτ))
    have hpow_ratio :
        ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) ^ m.1 *
            (-Complex.I * ((τ / 2 : ℝ) : ℂ)) ^ (q - m.1)) / (-Complex.I * (τ : ℂ)) ^ q =
          ((2 : ℂ) ^ q)⁻¹ := by
      rw [← pow_add, Nat.add_sub_of_le hmq]
      have hdiv2 : -Complex.I * ((τ / 2 : ℝ) : ℂ) = (-Complex.I * (τ : ℂ)) / 2 := by
        push_cast; ring
      rw [hdiv2, div_pow, div_right_comm, div_self hτq0, one_div]
    have hm0 : (m.1.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m.1)
    have hqm0 : ((q - m.1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q - m.1))
    have hfac_ratio :
        (q.factorial : ℂ) / ((m.1.factorial : ℂ) * ((q - m.1).factorial : ℂ)) =
          (q.choose m.1 : ℂ) := by
      rw [div_eq_iff (mul_ne_zero hm0 hqm0)]
      linear_combination hch.symm
    set N1 := normExpDividedDiff (τ / 2) (slicePrefix x (Nat.le_of_lt_succ m.2))
    set N2 := normExpDividedDiff (τ / 2) (sliceSuffix x (Nat.le_of_lt_succ m.2))
    calc
      (q.factorial : ℂ) / (-Complex.I * (τ : ℂ)) ^ q *
          ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) ^ m.1 / (m.1.factorial : ℂ) * N1 *
            ((-Complex.I * ((τ / 2 : ℝ) : ℂ)) ^ (q - m.1) / ((q - m.1).factorial : ℂ) * N2))
        = (q.factorial : ℂ) / ((m.1.factorial : ℂ) * ((q - m.1).factorial : ℂ)) *
            (((-Complex.I * ((τ / 2 : ℝ) : ℂ)) ^ m.1 *
                (-Complex.I * ((τ / 2 : ℝ) : ℂ)) ^ (q - m.1)) / (-Complex.I * (τ : ℂ)) ^ q) *
            (N1 * N2) := by ring
      _ = (q.choose m.1 : ℂ) * ((2 : ℂ) ^ q)⁻¹ * (N1 * N2) := by rw [hfac_ratio, hpow_ratio]
      _ = ((2 : ℂ) ^ q)⁻¹ * ((q.choose m.1 : ℂ) * N1 * N2) := by ring

/-- Pyramid exponential recursion for effective energy differences (Appendix D, Eqs. (55)–(56)):
if `e^{-i Δt a} = e_{0, q}(Δt; x₀..x_q)` and `e^{-i Δt b} = e_{0, q}(Δt; x₁..x_{q+1})` with
`Δt ≠ 0` and `x_{q+1} ≠ x₀`, then
`e_{0, q+1}(Δt; x) = (2 (q+1) sin(Δt (b - a)/2) / (Δt (x_{q+1} - x₀))) e^{-i Δt (b + a)/2}`. -/
theorem effectiveEnergy_exp_recurrence {Δt : ℝ} (hΔt : Δt ≠ 0) {q : ℕ}
    {x : Fin (q + 2) → ℝ} (hneq : x (Fin.last (q + 1)) ≠ x 0)
    {a b : ℂ}
    (ha : Complex.exp (-Complex.I * (Δt : ℂ) * a) = normExpDividedDiff Δt (x ∘ Fin.castSucc))
    (hb : Complex.exp (-Complex.I * (Δt : ℂ) * b) = normExpDividedDiff Δt (x ∘ Fin.succ)) :
    normExpDividedDiff Δt x =
      ((2 * ((q + 1 : ℕ) : ℂ) * Complex.sin ((Δt : ℂ) * ((b - a) / 2))) /
          ((Δt : ℂ) * ((x (Fin.last (q + 1)) : ℂ) - (x 0 : ℂ)))) *
        Complex.exp (-Complex.I * (Δt : ℂ) * ((b + a) / 2)) := by
  have hrec := expDividedDiff_recurrence (-Complex.I * (Δt : ℂ))
    (x := fun j ↦ (x j : ℂ)) (Complex.ofReal_injective.ne hneq)
  rw [normExpDividedDiff_eq_div_expDividedDiff hΔt, hrec]
  have hc1 : (fun j ↦ (x j : ℂ)) ∘ Fin.succ = fun j ↦ ((x ∘ Fin.succ) j : ℂ) := rfl
  have hc2 : (fun j ↦ (x j : ℂ)) ∘ Fin.castSucc = fun j ↦ ((x ∘ Fin.castSucc) j : ℂ) := rfl
  rw [hc1, hc2, expDividedDiff_eq_mul_normExpDividedDiff,
    expDividedDiff_eq_mul_normExpDividedDiff, ← ha, ← hb]
  have hdiff :
      Complex.exp (-Complex.I * (Δt : ℂ) * b) - Complex.exp (-Complex.I * (Δt : ℂ) * a) =
        -(2 * Complex.I * Complex.sin ((Δt : ℂ) * ((b - a) / 2))) *
          Complex.exp (-Complex.I * (Δt : ℂ) * ((b + a) / 2)) := by
    rw [Complex.sin]
    set θ := (Δt : ℂ) * ((b - a) / 2)
    set φ := -Complex.I * (Δt : ℂ) * ((b + a) / 2)
    have h1 : Complex.exp φ * Complex.exp (θ * Complex.I) =
        Complex.exp (-Complex.I * (Δt : ℂ) * a) := by
      rw [← Complex.exp_add]; congr 1; simp only [θ, φ]; ring
    have h2 : Complex.exp φ * Complex.exp ((-θ) * Complex.I) =
        Complex.exp (-Complex.I * (Δt : ℂ) * b) := by
      rw [← Complex.exp_add]; congr 1; simp only [θ, φ]; ring
    rw [← h1, ← h2]
    have hIsq : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      (Complex.exp φ * (Complex.exp ((-θ) * Complex.I) - Complex.exp (θ * Complex.I))) * hIsq
  have hΔtC : (Δt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔt
  have hdx : (x (Fin.last (q + 1)) : ℂ) - (x 0 : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne hneq)
  have hq0 : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hiΔt : (-Complex.I * (Δt : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hΔtC
  have hiΔtq : (-Complex.I * (Δt : ℂ)) ^ q ≠ 0 := pow_ne_zero q hiΔt
  rw [← mul_sub, hdiff, pow_succ, Nat.factorial_succ]
  push_cast
  field_simp [hΔtC, hdx, hq0, hiΔt, hiΔtq]

/-- Logarithmic form of the pyramid recursion for effective energy differences (Appendix D,
Eq. (56)): setting
`E_eff = (b + a)/2 - (1/(i Δt)) log(2 (q+1) sin(Δt (b-a)/2) / (Δt (x_{q+1} - x₀)))`
reproduces `e^{-i Δt E_eff} = e_{0, q+1}(Δt; x)` whenever the sine factor is nonzero. -/
theorem effectiveEnergy_log_recurrence {Δt : ℝ} (hΔt : Δt ≠ 0) {q : ℕ}
    {x : Fin (q + 2) → ℝ} (hneq : x (Fin.last (q + 1)) ≠ x 0)
    {a b : ℂ}
    (ha : Complex.exp (-Complex.I * (Δt : ℂ) * a) = normExpDividedDiff Δt (x ∘ Fin.castSucc))
    (hb : Complex.exp (-Complex.I * (Δt : ℂ) * b) = normExpDividedDiff Δt (x ∘ Fin.succ))
    (hsin : Complex.sin ((Δt : ℂ) * ((b - a) / 2)) ≠ 0) :
    let Ebar := (b + a) / 2
    let dEbar := (b - a) / 2
    let ratio := (2 * ((q + 1 : ℕ) : ℂ) * Complex.sin ((Δt : ℂ) * dEbar)) /
      ((Δt : ℂ) * ((x (Fin.last (q + 1)) : ℂ) - (x 0 : ℂ)))
    let Eeff := Ebar - (1 / (Complex.I * (Δt : ℂ))) * Complex.log ratio
    Complex.exp (-Complex.I * (Δt : ℂ) * Eeff) = normExpDividedDiff Δt x := by
  intro Ebar dEbar ratio Eeff
  have hΔtC : (Δt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔt
  have hdx : (x (Fin.last (q + 1)) : ℂ) - (x 0 : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne hneq)
  have hratio : ratio ≠ 0 := by
    refine div_ne_zero ?_ (mul_ne_zero hΔtC hdx)
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q))) hsin
  have hexp_eq : -Complex.I * (Δt : ℂ) * Eeff =
      -Complex.I * (Δt : ℂ) * Ebar + Complex.log ratio := by
    simp only [Eeff]
    have hIΔt : Complex.I * (Δt : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hΔtC
    field_simp [hIΔt]
    ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_log hratio, mul_comm,
    effectiveEnergy_exp_recurrence hΔt hneq ha hb]

/-! ### Small-`τ` approximation (Appendix F) and time-doubling convergence (Appendix D) -/

/-- Arithmetic mean of a finite tuple of real energies. -/
noncomputable def energyMean {q : ℕ} (E : Fin (q + 1) → ℝ) : ℝ :=
  (∑ j : Fin (q + 1), E j) / ((q + 1 : ℕ) : ℝ)

/-- Energy spread (range width) `R_E = max_j E_j - min_j E_j`. -/
noncomputable def energySpread {q : ℕ} (E : Fin (q + 1) → ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty E) - (Finset.univ.inf' Finset.univ_nonempty E)

/-- Every energy deviates from the arithmetic mean by at most the energy spread `R_E`. -/
theorem abs_sub_energyMean_le_energySpread {q : ℕ} (E : Fin (q + 1) → ℝ) (j : Fin (q + 1)) :
    |E j - energyMean E| ≤ energySpread E := by
  let M := Finset.univ.sup' Finset.univ_nonempty E
  let m := Finset.univ.inf' Finset.univ_nonempty E
  have hle_M : ∀ i : Fin (q + 1), E i ≤ M := fun i ↦ Finset.le_sup' E (Finset.mem_univ i)
  have hm_le : ∀ i : Fin (q + 1), m ≤ E i := fun i ↦ Finset.inf'_le E (Finset.mem_univ i)
  have hqpos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hmean_le : energyMean E ≤ M := by
    rw [energyMean, div_le_iff₀ hqpos]
    calc
      ∑ i : Fin (q + 1), E i ≤ ∑ _i : Fin (q + 1), M := Finset.sum_le_sum fun i _ ↦ hle_M i
      _ = M * ((q + 1 : ℕ) : ℝ) := by simp [mul_comm]
  have hm_le_mean : m ≤ energyMean E := by
    rw [energyMean, le_div_iff₀ hqpos]
    calc
      m * ((q + 1 : ℕ) : ℝ) = ∑ _i : Fin (q + 1), m := by simp [mul_comm]
      _ ≤ ∑ i : Fin (q + 1), E i := Finset.sum_le_sum fun i _ ↦ hm_le i
  have hspread : energySpread E = M - m := rfl
  rw [hspread, abs_le]
  constructor <;> linarith [hle_M j, hm_le j]

/-- Elementary first-order bound `‖e^{-i θ} - 1‖ ≤ |θ|` for real `θ`. -/
private lemma norm_exp_neg_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (t : ℂ))
  let g' : ℝ → ℂ := fun t ↦ -Complex.I * Complex.exp (-Complex.I * (t : ℂ))
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ)) (-Complex.I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I)
    convert h1.cexp using 1
    simp only [g']; ring
  have hftc : g θ - 1 = ∫ t in (0 : ℝ)..θ, g' t := by
    have hint : IntervalIntegrable g' MeasureTheory.volume 0 θ :=
      Continuous.intervalIntegrable (by unfold g'; fun_prop) 0 θ
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint
    have hg0 : g 0 = 1 := by simp [g]
    rw [hg0] at h
    exact h.symm
  rw [show Complex.exp (-Complex.I * (θ : ℂ)) - 1 = g θ - 1 from rfl, hftc]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) θ, ‖g' t‖ ≤ 1 := fun t _ ↦ by
    simp [g', Complex.norm_I, Complex.norm_exp]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- Elementary second-order Taylor remainder bound `‖e^{-i θ} - (1 - i θ)‖ ≤ θ^2 / 2` for
all real `θ`. -/
private lemma norm_exp_neg_I_sub_linear_le (θ : ℝ) :
    ‖Complex.exp (-Complex.I * (θ : ℂ)) - (1 - Complex.I * (θ : ℂ))‖ ≤ θ ^ 2 / 2 := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (t : ℂ)) - (1 - Complex.I * (t : ℂ))
  let f' : ℝ → ℂ := fun t ↦ -Complex.I * (Complex.exp (-Complex.I * (t : ℂ)) - 1)
  have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ)) (-Complex.I) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I)
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)))
        (Complex.exp (-Complex.I * (t : ℂ)) * (-Complex.I)) t :=
      (Complex.hasDerivAt_exp _).comp t h1
    have h3 : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - Complex.I * (s : ℂ)) (-Complex.I) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
      exact hlin.const_sub (1 : ℂ)
    convert h2.sub h3 using 1
    simp only [f']
    ring
  have hf0 : f 0 = 0 := by simp [f]
  have hftc : f θ = ∫ t in (0 : ℝ)..θ, f' t := by
    have hint : IntervalIntegrable f' MeasureTheory.volume 0 θ :=
      Continuous.intervalIntegrable (by unfold f'; fun_prop) 0 θ
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint
    rw [hf0, sub_zero] at h
    exact h.symm
  rw [show Complex.exp (-Complex.I * (θ : ℂ)) - (1 - Complex.I * (θ : ℂ)) = f θ from rfl, hftc]
  by_cases hθ : 0 ≤ θ
  · calc
      ‖∫ t in (0 : ℝ)..θ, f' t‖
        ≤ ∫ t in (0 : ℝ)..θ, t := by
          refine intervalIntegral.norm_integral_le_of_norm_le hθ
            (Filter.Eventually.of_forall fun t ht ↦ ?_)
            (continuous_id.intervalIntegrable 0 θ)
          simp only [f', norm_mul, norm_neg, Complex.norm_I, one_mul]
          exact (norm_exp_neg_I_sub_one_le t).trans (by rw [abs_of_nonneg ht.1.le])
      _ = θ ^ 2 / 2 := by simp [integral_id]
  · push Not at hθ
    rw [intervalIntegral.integral_symm, norm_neg]
    calc
      ‖∫ t in θ..(0 : ℝ), f' t‖
        ≤ ∫ t in θ..(0 : ℝ), (-t) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hθ.le
            (Filter.Eventually.of_forall fun t ht ↦ ?_)
            (continuous_neg.intervalIntegrable θ 0)
          simp only [f', norm_mul, norm_neg, Complex.norm_I, one_mul]
          exact (norm_exp_neg_I_sub_one_le t).trans (by rw [abs_of_nonpos ht.2])
      _ = θ ^ 2 / 2 := by
          rw [intervalIntegral.integral_neg, integral_id]
          ring

/-- Linear-approximation bound for `normExpDividedDiff`: if `|x j| ≤ M` for all `j`, then
`‖e_{0q}(τ; x) - (1 - i τ · mean(x))‖ ≤ (τ · M)^2 / 2` for all `τ : ℝ`. -/
theorem norm_normExpDividedDiff_sub_linear_le (τ : ℝ) :
    ∀ {q : ℕ} (x : Fin (q + 1) → ℝ) {M : ℝ}, 0 ≤ M → (∀ j, |x j| ≤ M) →
      ‖normExpDividedDiff τ x - (1 - Complex.I * (τ : ℂ) * (energyMean x : ℂ))‖ ≤
        (τ * M) ^ 2 / 2 := by
  intro q
  induction q generalizing τ with
  | zero =>
    intro x M hM hx
    rw [normExpDividedDiff_zero_idx]
    have hmean : energyMean x = x 0 := by simp [energyMean]
    rw [hmean]
    have h1 := norm_exp_neg_I_sub_linear_le (τ * x 0)
    have heq : -Complex.I * (τ : ℂ) * (x 0 : ℂ) = -Complex.I * ((τ * x 0 : ℝ) : ℂ) := by
      push_cast; ring
    have heq2 : (1 : ℂ) - Complex.I * (τ : ℂ) * (x 0 : ℂ) =
        1 - Complex.I * ((τ * x 0 : ℝ) : ℂ) := by
      push_cast; ring
    rw [heq, heq2]
    refine h1.trans ?_
    have hsq : (τ * x 0) ^ 2 ≤ (τ * M) ^ 2 := by
      rw [mul_pow, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg τ)
      rw [← sq_abs (x 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx 0) 2
    linarith
  | succ q ih =>
    intro x M hM hx
    let x' : Fin (q + 1) → ℝ := x ∘ Fin.castSucc
    let c : ℝ := x (Fin.last (q + 1))
    have hc : |c| ≤ M := hx (Fin.last (q + 1))
    have hx' : ∀ j, |x' j| ≤ M := fun j ↦ hx j.castSucc
    have hlin_int :
        (1 : ℂ) - Complex.I * (τ : ℂ) * (energyMean x : ℂ) =
          ((q + 1 : ℕ) : ℂ) *
            ∫ u in (0 : ℝ)..1,
              ((u ^ q : ℝ) : ℂ) *
                (1 - Complex.I * (τ : ℂ) * (((1 - u) * c + u * energyMean x' : ℝ) : ℂ)) := by
      have hmean_split :
          energyMean x =
            (((q + 1 : ℕ) : ℝ) / ((q + 2 : ℕ) : ℝ)) * energyMean x' +
              (1 / ((q + 2 : ℕ) : ℝ)) * c := by
        unfold energyMean
        rw [Fin.sum_univ_castSucc]
        have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hq2 : ((q + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hq1, hq2]
        rfl
      have h1 : ∫ u in (0 : ℝ)..1, ((u ^ q : ℝ) : ℂ) = 1 / ((q + 1 : ℕ) : ℂ) := by
        rw [intervalIntegral.integral_ofReal]; simp [integral_pow]
      have h2 : ∫ u in (0 : ℝ)..1, ((u ^ q * u : ℝ) : ℂ) = 1 / ((q + 2 : ℕ) : ℂ) := by
        rw [intervalIntegral.integral_ofReal]
        have : (fun u : ℝ ↦ u ^ q * u) = fun u ↦ u ^ (q + 1) := by ext u; rw [pow_succ]
        rw [this]; simp [integral_pow]; ring
      have h3 : ∫ u in (0 : ℝ)..1, ((u ^ q * (1 - u) : ℝ) : ℂ) =
          1 / ((q + 1 : ℕ) : ℂ) - 1 / ((q + 2 : ℕ) : ℂ) := by
        have hsub : (fun u : ℝ ↦ ((u ^ q * (1 - u) : ℝ) : ℂ)) =
            fun u ↦ ((u ^ q : ℝ) : ℂ) - ((u ^ q * u : ℝ) : ℂ) := by
          ext u; push_cast; ring
        rw [hsub, intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1), h1, h2]
      have hexp :
          (fun u : ℝ ↦ ((u ^ q : ℝ) : ℂ) *
            (1 - Complex.I * (τ : ℂ) * (((1 - u) * c + u * energyMean x' : ℝ) : ℂ))) =
          fun u : ℝ ↦ ((u ^ q : ℝ) : ℂ) -
            (Complex.I * (τ : ℂ) * (c : ℂ)) * ((u ^ q * (1 - u) : ℝ) : ℂ) -
            (Complex.I * (τ : ℂ) * (energyMean x' : ℂ)) * ((u ^ q * u : ℝ) : ℂ) := by
        ext u; push_cast; ring
      rw [hexp,
        intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        h1, h2, h3, hmean_split]
      push_cast
      have hq1 : ((q : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
      have hq2 : ((q : ℂ) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (q + 1)
      field_simp [hq1, hq2]
      ring
    rw [normExpDividedDiff_succ_eq_integral, hlin_int, ← mul_sub,
      ← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
      norm_mul, Complex.norm_natCast]
    have hmean_le : |energyMean x'| ≤ M := by
      have hq1 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
      rw [energyMean, abs_div, abs_of_pos hq1, div_le_iff₀ hq1]
      calc
        |∑ j : Fin (q + 1), x' j| ≤ ∑ j : Fin (q + 1), |x' j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin (q + 1), M := Finset.sum_le_sum fun j _ ↦ hx' j
        _ = M * ((q + 1 : ℕ) : ℝ) := by simp [mul_comm]
    have hpoint : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        ‖((u ^ q : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (τ : ℂ) * ((1 - u : ℝ) : ℂ) * (c : ℂ)) *
            normExpDividedDiff (τ * u) x' -
          ((u ^ q : ℝ) : ℂ) *
            (1 - Complex.I * (τ : ℂ) * (((1 - u) * c + u * energyMean x' : ℝ) : ℂ))‖ ≤
        u ^ q * ((τ * M) ^ 2 / 2) := by
      intro u hu
      have hu0 : 0 ≤ u := hu.1.le
      have hu1 : u ≤ 1 := hu.2
      have h1u0 : 0 ≤ 1 - u := by linarith
      set E := Complex.exp (-Complex.I * (τ : ℂ) * ((1 - u : ℝ) : ℂ) * (c : ℂ))
      set G := normExpDividedDiff (τ * u) x'
      set A := (1 : ℂ) - Complex.I * ((τ * u : ℝ) : ℂ) * (energyMean x' : ℂ)
      set B := (1 : ℂ) - Complex.I * ((τ * (1 - u) * c : ℝ) : ℂ)
      have hdecomp :
          ((u ^ q : ℝ) : ℂ) * E * G -
            ((u ^ q : ℝ) : ℂ) *
              (1 - Complex.I * (τ : ℂ) * (((1 - u) * c + u * energyMean x' : ℝ) : ℂ)) =
          ((u ^ q : ℝ) : ℂ) *
            (E * (G - A) + (E - B) +
              (-Complex.I * ((τ * u * energyMean x' : ℝ) : ℂ)) * (E - 1)) := by
        simp only [A, B]
        push_cast; ring
      rw [hdecomp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hu0 q)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hu0 q)
      have hE_norm : ‖E‖ = 1 := by simp [E, Complex.norm_exp]
      have h1 : ‖E * (G - A)‖ ≤ (τ * u * M) ^ 2 / 2 := by
        rw [norm_mul, hE_norm, one_mul]
        exact ih (τ * u) x' hM hx'
      have h2 : ‖E - B‖ ≤ (τ * (1 - u) * M) ^ 2 / 2 := by
        have hE' : E = Complex.exp (-Complex.I * ((τ * (1 - u) * c : ℝ) : ℂ)) := by
          simp only [E]; congr 1; push_cast; ring
        rw [hE']
        refine (norm_exp_neg_I_sub_linear_le (τ * (1 - u) * c)).trans ?_
        have hsq : (τ * (1 - u) * c) ^ 2 ≤ (τ * (1 - u) * M) ^ 2 := by
          rw [mul_pow (τ * (1 - u)) c, mul_pow (τ * (1 - u)) M]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [← sq_abs c]
          exact pow_le_pow_left₀ (abs_nonneg _) hc 2
        linarith
      have h3 : ‖(-Complex.I * ((τ * u * energyMean x' : ℝ) : ℂ)) * (E - 1)‖ ≤
          (τ * M) ^ 2 * (u * (1 - u)) := by
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        have hE' : E = Complex.exp (-Complex.I * ((τ * (1 - u) * c : ℝ) : ℂ)) := by
          simp only [E]; congr 1; push_cast; ring
        have hE1 : ‖E - 1‖ ≤ |τ * (1 - u) * c| := by
          rw [hE']; exact norm_exp_neg_I_sub_one_le _
        calc
          |τ * u * energyMean x'| * ‖E - 1‖
            ≤ |τ * u * energyMean x'| * |τ * (1 - u) * c| :=
              mul_le_mul_of_nonneg_left hE1 (abs_nonneg _)
          _ = (|τ| * u * |energyMean x'|) * (|τ| * (1 - u) * |c|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg h1u0]
          _ ≤ (|τ| * u * M) * (|τ| * (1 - u) * M) := by
              refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
              · exact mul_le_mul_of_nonneg_left hmean_le (by positivity)
              · exact mul_le_mul_of_nonneg_left hc (by positivity)
          _ = |τ| ^ 2 * M ^ 2 * (u * (1 - u)) := by ring
          _ = (τ * M) ^ 2 * (u * (1 - u)) := by rw [sq_abs, mul_pow]
      have htri :
          ‖E * (G - A) + (E - B) + (-Complex.I * ((τ * u * energyMean x' : ℝ) : ℂ)) * (E - 1)‖ ≤
            ‖E * (G - A)‖ + ‖E - B‖ +
              ‖(-Complex.I * ((τ * u * energyMean x' : ℝ) : ℂ)) * (E - 1)‖ :=
        (norm_add_le _ _).trans (by linarith [norm_add_le (E * (G - A)) (E - B)])
      linarith
    have hint_le :
        ‖∫ u in (0 : ℝ)..1,
          (((u ^ q : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (τ : ℂ) * ((1 - u : ℝ) : ℂ) * (c : ℂ)) *
              normExpDividedDiff (τ * u) x' -
            ((u ^ q : ℝ) : ℂ) *
              (1 - Complex.I * (τ : ℂ) * (((1 - u) * c + u * energyMean x' : ℝ) : ℂ)))‖ ≤
        ∫ u in (0 : ℝ)..1, u ^ q * ((τ * M) ^ 2 / 2) :=
      intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Filter.Eventually.of_forall fun u hu ↦ hpoint u hu)
        (((continuous_pow q).mul continuous_const).intervalIntegrable 0 1)
    have hint_val : ∫ u in (0 : ℝ)..1, u ^ q * ((τ * M) ^ 2 / 2) =
        ((τ * M) ^ 2 / 2) / ((q + 1 : ℕ) : ℝ) := by
      rw [intervalIntegral.integral_mul_const, integral_pow]
      simp [div_eq_mul_inv, mul_comm]
    calc
      ((q + 1 : ℕ) : ℝ) * ‖∫ u in (0 : ℝ)..1, _‖
        ≤ ((q + 1 : ℕ) : ℝ) * (∫ u in (0 : ℝ)..1, u ^ q * ((τ * M) ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (τ * M) ^ 2 / 2 := by
          rw [hint_val]
          have hne : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
          field_simp [hne]

/-- Sharp second-order small-`τ` approximation bound (Appendix F, Eqs. (62)–(67)):
for all `τ : ℝ` and all real energy tuples `E : Fin (q + 1) → ℝ`,
`‖e_{0q}(τ; E) - e^{-i τ · mean(E)}‖ ≤ (τ · R_E)^2 / 2`. -/
theorem norm_normExpDividedDiff_sub_exp_mean_le (τ : ℝ) {q : ℕ} (E : Fin (q + 1) → ℝ) :
    ‖normExpDividedDiff τ E - Complex.exp (-Complex.I * (τ : ℂ) * (energyMean E : ℂ))‖ ≤
      (τ * energySpread E) ^ 2 / 2 := by
  let μ := energyMean E
  let Eshift : Fin (q + 1) → ℝ := fun j ↦ E j - μ
  have hshift : normExpDividedDiff τ E =
      Complex.exp (-Complex.I * (τ : ℂ) * (μ : ℂ)) * normExpDividedDiff τ Eshift := by
    have h := normExpDividedDiff_add_const τ μ Eshift
    simpa only [Eshift, sub_add_cancel] using h
  have hmean0 : energyMean Eshift = 0 := by
    unfold energyMean
    have hsum : ∑ j : Fin (q + 1), (E j - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [μ, energyMean]
      field_simp [hq1]
      ring
    rw [hsum, zero_div]
  have hR_nn : 0 ≤ energySpread E := by
    have h0 := abs_sub_energyMean_le_energySpread E 0
    exact (abs_nonneg _).trans h0
  rw [hshift, ← mul_sub_one, norm_mul]
  have hexp1 : ‖Complex.exp (-Complex.I * (τ : ℂ) * (μ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [hexp1, one_mul]
  have h := norm_normExpDividedDiff_sub_linear_le τ Eshift hR_nn
    (fun j ↦ abs_sub_energyMean_le_energySpread E j)
  simpa [hmean0] using h

/-- Scaled-argument form of the small-`τ` approximation (Appendix F, Eq. (67)):
`‖q! · e^{-i [δt E₀, …, δt E_q]} - (-i)^q e^{-i δt mean(E)}‖ ≤ (δt · R_E)^2 / 2`. -/
theorem norm_factorial_mul_expDividedDiff_scaled_sub_le {δt : ℝ} (hδt : δt ≠ 0) {q : ℕ}
    (E : Fin (q + 1) → ℝ) :
    ‖(q.factorial : ℂ) * expDividedDiff (-Complex.I) (fun j ↦ ((δt * E j : ℝ) : ℂ)) -
        (-Complex.I) ^ q * Complex.exp (-Complex.I * (δt : ℂ) * (energyMean E : ℂ))‖ ≤
      (δt * energySpread E) ^ 2 / 2 := by
  have hscale :
      (q.factorial : ℂ) * expDividedDiff (-Complex.I) (fun j ↦ ((δt * E j : ℝ) : ℂ)) =
        (-Complex.I) ^ q * normExpDividedDiff δt E := by
    have h1 := expDividedDiff_smul (-Complex.I) (Complex.ofReal_ne_zero.mpr hδt)
      (fun j ↦ (E j : ℂ))
    have heq : (fun j ↦ ((δt * E j : ℝ) : ℂ)) = fun j ↦ (δt : ℂ) * (E j : ℂ) := by
      funext j; push_cast; rfl
    rw [heq, h1, expDividedDiff_eq_mul_normExpDividedDiff, mul_pow]
    have hq0 : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    have hδt0 : (δt : ℂ) ^ q ≠ 0 := pow_ne_zero q (Complex.ofReal_ne_zero.mpr hδt)
    field_simp [hq0, hδt0]
  rw [hscale, ← mul_sub, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
  exact norm_normExpDividedDiff_sub_exp_mean_le δt E

/-- Mean-value theorem for real divided differences of `cos` on strictly monotone nodes,
directly recalling `PaperLib`'s `Lagrange.exists_iteratedDeriv_eq_factorial_mul_dividedDiff`
(Appendix F, Eq. (65)). -/
theorem exists_iteratedDeriv_cos_eq_factorial_mul_dividedDiff {q : ℕ} {x : Fin (q + 2) → ℝ}
    (hx : StrictMono x) :
    ∃ ξ ∈ Set.Icc (x 0) (x (Fin.last (q + 1))),
      Lagrange.dividedDiff x Real.cos * ((q + 1).factorial : ℝ) =
        iteratedDeriv (q + 1) Real.cos ξ :=
  Lagrange.exists_iteratedDeriv_eq_factorial_mul_dividedDiff hx
    (Real.contDiff_cos.of_le le_top)

/-- Mean-value theorem for real divided differences of `sin` on strictly monotone nodes,
directly recalling `PaperLib`'s `Lagrange.exists_iteratedDeriv_eq_factorial_mul_dividedDiff`. -/
theorem exists_iteratedDeriv_sin_eq_factorial_mul_dividedDiff {q : ℕ} {x : Fin (q + 2) → ℝ}
    (hx : StrictMono x) :
    ∃ ξ ∈ Set.Icc (x 0) (x (Fin.last (q + 1))),
      Lagrange.dividedDiff x Real.sin * ((q + 1).factorial : ℝ) =
        iteratedDeriv (q + 1) Real.sin ξ :=
  Lagrange.exists_iteratedDeriv_eq_factorial_mul_dividedDiff hx
    (Real.contDiff_sin.of_le le_top)

/-- Counterexample showing that the unscaled strict inequality
`|e_{jk}(δt) - e^{-i δt Δ̄}| < δt^2` stated in Appendix D (line 781 of `arXiv:2006.02539`)
fails without a factor depending on the energy spread `R_E`: for `E = ![0, 10]` (`R_E = 10`),
for every `δt ∈ (0, 1/5]` one has `‖e_{01}(δt; E) - e^{-i δt · 5}‖ > δt^2`. -/
theorem smallTau_unit_bound_counterexample :
    ∃ E : Fin 2 → ℝ, ∀ δt : ℝ, 0 < δt → δt ≤ 1 / 5 →
      δt ^ 2 < ‖normExpDividedDiff δt E -
        Complex.exp (-Complex.I * (δt : ℂ) * (energyMean E : ℂ))‖ := by
  refine ⟨![(0 : ℝ), 10], fun δt hδt0 hδt1 ↦ ?_⟩
  have hmean : energyMean ![(0 : ℝ), 10] = 5 := by
    rw [energyMean, Fin.sum_univ_two]
    norm_num
  rw [hmean]
  have h0val : (![(0 : ℝ), 10] : Fin 2 → ℝ) 0 = 0 := by norm_num
  have h1val : (![(0 : ℝ), 10] : Fin 2 → ℝ) (Fin.last 1) = 10 := by norm_num
  have hneq : (![(0 : ℝ), 10] : Fin 2 → ℝ) (Fin.last 1) ≠ ![(0 : ℝ), 10] 0 := by
    rw [h0val, h1val]; norm_num
  have hrec := effectiveEnergy_exp_recurrence (Δt := δt) (ne_of_gt hδt0) hneq
    (a := (0 : ℂ)) (b := (10 : ℂ)) (by simp) (by simp)
  have hval :
      normExpDividedDiff δt ![(0 : ℝ), 10] =
        ((Real.sin (5 * δt) / (5 * δt) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (δt : ℂ) * (5 : ℂ)) := by
    rw [hrec, h1val, h0val]
    have hsin : Complex.sin ((δt : ℂ) * (((10 : ℂ) - 0) / 2)) = (Real.sin (5 * δt) : ℂ) := by
      rw [Complex.ofReal_sin]; congr 1; push_cast; ring
    have hcoef :
        (2 * ((0 + 1 : ℕ) : ℂ) * (Real.sin (5 * δt) : ℂ)) /
          ((δt : ℂ) * (((10 : ℝ) : ℂ) - ((0 : ℝ) : ℂ))) =
        ((Real.sin (5 * δt) / (5 * δt) : ℝ) : ℂ) := by
      have h5δt : (5 * δt : ℂ) ≠ 0 := by
        exact_mod_cast (show 5 * δt ≠ 0 by linarith)
      have hδtC : (δt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hδt0)
      push_cast
      field_simp [hδtC, h5δt]
      ring
    rw [hsin, hcoef]
    congr 2; ring
  rw [hval, Complex.ofReal_ofNat, ← sub_one_mul, norm_mul]
  have hexp1 : ‖Complex.exp (-Complex.I * (δt : ℂ) * (5 : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [hexp1, mul_one]
  have hreal : ‖((Real.sin (5 * δt) / (5 * δt) : ℝ) : ℂ) - 1‖ =
      |Real.sin (5 * δt) / (5 * δt) - 1| := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hreal]
  set u := 5 * δt
  have hu0 : 0 < u := by linarith
  have hu1 : u ≤ 1 := by linarith
  have hcos_ge : ∀ t ≥ 0, 1 - t ^ 2 / 2 ≤ Real.cos t := by
    intro t ht
    have hftc : Real.cos t - 1 = - ∫ s in (0 : ℝ)..t, Real.sin s := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := -Real.cos) (f' := Real.sin)
        (fun s _ ↦ by simpa using (Real.hasDerivAt_cos s).neg)
        (Real.continuous_sin.intervalIntegrable 0 t)
      simp only [Pi.neg_apply, Real.cos_zero] at h
      linarith
    have hsin_le : ∫ s in (0 : ℝ)..t, Real.sin s ≤ ∫ s in (0 : ℝ)..t, s :=
      intervalIntegral.integral_mono_on ht
        (Real.continuous_sin.intervalIntegrable 0 t) (continuous_id.intervalIntegrable 0 t)
        fun s hs ↦ Real.sin_le hs.1
    rw [integral_id] at hsin_le
    linarith
  have hsin_ge : ∀ t ≥ 0, t - t ^ 3 / 6 ≤ Real.sin t := by
    intro t ht
    have hftc : Real.sin t = ∫ s in (0 : ℝ)..t, Real.cos s := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := Real.sin) (f' := Real.cos) (fun s _ ↦ Real.hasDerivAt_sin s)
        (Real.continuous_cos.intervalIntegrable 0 t)
      simp only [Real.sin_zero, sub_zero] at h
      exact h.symm
    have hmono : ∫ s in (0 : ℝ)..t, (1 - s ^ 2 / 2) ≤ ∫ s in (0 : ℝ)..t, Real.cos s :=
      intervalIntegral.integral_mono_on ht
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (Real.continuous_cos.intervalIntegrable 0 t)
        fun s hs ↦ hcos_ge s hs.1
    have hval1 : ∫ s in (0 : ℝ)..t, (1 - s ^ 2 / 2) = t - t ^ 3 / 6 := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 t)
        (Continuous.intervalIntegrable (by fun_prop) 0 t),
        intervalIntegral.integral_div, integral_pow, intervalIntegral.integral_const]
      simp; ring
    linarith
  have hcos_le : ∀ t ≥ 0, Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
    intro t ht
    have hftc : Real.cos t - 1 = - ∫ s in (0 : ℝ)..t, Real.sin s := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := -Real.cos) (f' := Real.sin)
        (fun s _ ↦ by simpa using (Real.hasDerivAt_cos s).neg)
        (Real.continuous_sin.intervalIntegrable 0 t)
      simp only [Pi.neg_apply, Real.cos_zero] at h
      linarith
    have hmono : ∫ s in (0 : ℝ)..t, (s - s ^ 3 / 6) ≤ ∫ s in (0 : ℝ)..t, Real.sin s :=
      intervalIntegral.integral_mono_on ht
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (Real.continuous_sin.intervalIntegrable 0 t)
        fun s hs ↦ hsin_ge s hs.1
    have hval2 : ∫ s in (0 : ℝ)..t, (s - s ^ 3 / 6) = t ^ 2 / 2 - t ^ 4 / 24 := by
      rw [intervalIntegral.integral_sub (f := fun s : ℝ ↦ s) (g := fun s : ℝ ↦ s ^ 3 / 6)
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (Continuous.intervalIntegrable (by fun_prop) 0 t),
        intervalIntegral.integral_div, integral_id, integral_pow]
      simp; ring
    linarith
  have hsin_le : Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
    have hftc : Real.sin u = ∫ s in (0 : ℝ)..u, Real.cos s := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := Real.sin) (f' := Real.cos) (fun s _ ↦ Real.hasDerivAt_sin s)
        (Real.continuous_cos.intervalIntegrable 0 u)
      simp only [Real.sin_zero, sub_zero] at h
      exact h.symm
    have hmono : ∫ s in (0 : ℝ)..u, Real.cos s ≤
        ∫ s in (0 : ℝ)..u, (1 - s ^ 2 / 2 + s ^ 4 / 24) :=
      intervalIntegral.integral_mono_on hu0.le
        (Real.continuous_cos.intervalIntegrable 0 u)
        (Continuous.intervalIntegrable (by fun_prop) 0 u)
        fun s hs ↦ hcos_le s hs.1
    have hval3 : ∫ s in (0 : ℝ)..u, (1 - s ^ 2 / 2 + s ^ 4 / 24) =
        u - u ^ 3 / 6 + u ^ 5 / 120 := by
      rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 u)
        (Continuous.intervalIntegrable (by fun_prop) 0 u),
        intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 u)
          (Continuous.intervalIntegrable (by fun_prop) 0 u),
        intervalIntegral.integral_div, intervalIntegral.integral_div,
        integral_pow, integral_pow, intervalIntegral.integral_const]
      simp; ring
    linarith
  have hdiv : Real.sin u / u ≤ 1 - u ^ 2 / 6 + u ^ 4 / 120 := by
    rw [div_le_iff₀ hu0]
    linarith
  have hu2_le : u ^ 2 ≤ 1 := by nlinarith
  have hu4_le : u ^ 4 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
  have hgap : 1 - Real.sin u / u > δt ^ 2 := by
    have : u ^ 2 = 25 * δt ^ 2 := by simp only [u]; ring
    nlinarith
  have habs : 1 - Real.sin u / u ≤ |Real.sin u / u - 1| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

/-! ### Time-doubling iterative approximation (Appendix D, Eqs. (60)–(61)) -/

/-- One step of the Leibniz binomial time-doubling recurrence on an upper-triangular table
`A : (j k : Fin (Q + 1)) → ℂ` (Appendix D, Eq. (61)). -/
noncomputable def timeDoublingStep {Q : ℕ} (A : (j k : Fin (Q + 1)) → ℂ) :
    (j k : Fin (Q + 1)) → ℂ :=
  fun j k ↦
    if hjk : j.1 ≤ k.1 then
      ((2 : ℂ) ^ (k.1 - j.1))⁻¹ *
        ∑ m : Fin (k.1 - j.1 + 1),
          (((k.1 - j.1).choose m.1 : ℂ)) *
            A j ⟨j.1 + m.1, by omega⟩ * A ⟨j.1 + m.1, by omega⟩ k
    else 0

/-- Initial small-`δt` approximation table `e_{jk}^{(0)} = e^{-i δt mean(E_j..E_k)}`
(Appendix D, Eq. (60)). -/
noncomputable def timeDoublingInit {Q : ℕ} (δt : ℝ) (E : Fin (Q + 1) → ℝ) :
    (j k : Fin (Q + 1)) → ℂ :=
  fun j k ↦
    if hjk : j.1 ≤ k.1 then
      let seg : Fin (k.1 - j.1 + 1) → ℝ := fun i ↦ E ⟨j.1 + i.1, by omega⟩
      Complex.exp (-Complex.I * (δt : ℂ) * (energyMean seg : ℂ))
    else 0

/-- Exact normalized divided-difference table `e_{jk}(τ)` for all `j ≤ k`. -/
noncomputable def exactDividedDiffTable {Q : ℕ} (τ : ℝ) (E : Fin (Q + 1) → ℝ) :
    (j k : Fin (Q + 1)) → ℂ :=
  fun j k ↦
    if hjk : j.1 ≤ k.1 then
      normExpDividedDiff τ (fun i : Fin (k.1 - j.1 + 1) ↦ E ⟨j.1 + i.1, by omega⟩)
    else 0

/-- `ℓ`-fold iterated time-doubling approximation starting from `δt = Δt / 2^ℓ`. -/
noncomputable def timeDoublingIter {Q : ℕ} (ℓ : ℕ) (Δt : ℝ) (E : Fin (Q + 1) → ℝ) :
    (j k : Fin (Q + 1)) → ℂ :=
  timeDoublingStep^[ℓ] (timeDoublingInit (Δt / (2 : ℝ) ^ ℓ) E)

/-- Congruence of `normExpDividedDiff` across equal index dimensions. -/
private lemma normExpDividedDiff_congr {q₁ q₂ : ℕ} (hq : q₁ = q₂) (τ : ℝ)
    (x : Fin (q₁ + 1) → ℝ) (y : Fin (q₂ + 1) → ℝ)
    (hxy : ∀ i : Fin (q₁ + 1), x i = y ⟨i.1, by omega⟩) :
    normExpDividedDiff τ x = normExpDividedDiff τ y := by
  subst hq
  congr 1
  funext i
  exact hxy i

/-- The exact table satisfies the time-doubling step identically:
`timeDoublingStep (exactDividedDiffTable (τ / 2) E) = exactDividedDiffTable τ E`. -/
theorem timeDoublingStep_exactDividedDiffTable {Q : ℕ} (τ : ℝ) (E : Fin (Q + 1) → ℝ) :
    timeDoublingStep (exactDividedDiffTable (τ / 2) E) = exactDividedDiffTable τ E := by
  funext j k
  unfold timeDoublingStep exactDividedDiffTable
  by_cases hjk : j.1 ≤ k.1
  · simp only [hjk, ↓reduceDIte]
    let seg : Fin (k.1 - j.1 + 1) → ℝ := fun i ↦ E ⟨j.1 + i.1, by omega⟩
    rw [normExpDividedDiff_two_mul τ seg]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm1 : j.1 ≤ j.1 + m.1 := Nat.le_add_right _ _
    have hm2 : j.1 + m.1 ≤ k.1 := by omega
    simp only [hm1, hm2, ↓reduceDIte]
    have hseg1 :
        normExpDividedDiff (τ / 2)
          (fun i : Fin (j.1 + m.1 - j.1 + 1) ↦ E ⟨j.1 + i.1, by omega⟩) =
        normExpDividedDiff (τ / 2) (slicePrefix seg (Nat.le_of_lt_succ m.2)) :=
      normExpDividedDiff_congr (Nat.add_sub_cancel_left j.1 m.1) (τ / 2) _ _ fun i ↦ by
        simp only [slicePrefix_apply, seg]
    have hseg2 :
        normExpDividedDiff (τ / 2)
          (fun i : Fin (k.1 - (j.1 + m.1) + 1) ↦ E ⟨j.1 + m.1 + i.1, by omega⟩) =
        normExpDividedDiff (τ / 2) (sliceSuffix seg (Nat.le_of_lt_succ m.2)) :=
      normExpDividedDiff_congr (by omega) (τ / 2) _ _ fun i ↦ by
        simp only [sliceSuffix_apply, seg, Nat.add_assoc]
    rw [hseg1, hseg2]
  · simp only [hjk, ↓reduceDIte]

/-- `timeDoublingStep` preserves the unit-disk bound `‖A j k‖ ≤ 1`. -/
theorem norm_timeDoublingStep_le_one {Q : ℕ} {A : (j k : Fin (Q + 1)) → ℂ}
    (hA : ∀ j k, ‖A j k‖ ≤ 1) (j k : Fin (Q + 1)) :
    ‖timeDoublingStep A j k‖ ≤ 1 := by
  unfold timeDoublingStep
  split_ifs with hjk
  · rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
    have hsum :
        ‖∑ m : Fin (k.1 - j.1 + 1),
          (((k.1 - j.1).choose m.1 : ℂ)) *
            A j ⟨j.1 + m.1, by omega⟩ * A ⟨j.1 + m.1, by omega⟩ k‖ ≤
          (2 : ℝ) ^ (k.1 - j.1) := by
      calc
        ‖∑ m : Fin (k.1 - j.1 + 1), _‖
          ≤ ∑ m : Fin (k.1 - j.1 + 1),
              ‖(((k.1 - j.1).choose m.1 : ℂ)) *
                A j ⟨j.1 + m.1, by omega⟩ * A ⟨j.1 + m.1, by omega⟩ k‖ := norm_sum_le _ _
        _ ≤ ∑ m : Fin (k.1 - j.1 + 1), ((k.1 - j.1).choose m.1 : ℝ) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [norm_mul, norm_mul, Complex.norm_natCast]
            calc
              ((k.1 - j.1).choose m.1 : ℝ) * ‖A j ⟨j.1 + m.1, by omega⟩‖ *
                  ‖A ⟨j.1 + m.1, by omega⟩ k‖
                ≤ ((k.1 - j.1).choose m.1 : ℝ) * 1 * 1 := by
                  refine mul_le_mul (mul_le_mul_of_nonneg_left (hA _ _) (by positivity))
                    (hA _ _) (norm_nonneg _) (by positivity)
              _ = ((k.1 - j.1).choose m.1 : ℝ) := by ring
        _ = (2 : ℝ) ^ (k.1 - j.1) := by
            rw [Fin.sum_univ_eq_sum_range (fun m ↦ ((k.1 - j.1).choose m : ℝ)) (k.1 - j.1 + 1)]
            exact_mod_cast Nat.sum_range_choose (k.1 - j.1)
    calc
      ((2 : ℝ) ^ (k.1 - j.1))⁻¹ * ‖∑ m : Fin (k.1 - j.1 + 1), _‖
        ≤ ((2 : ℝ) ^ (k.1 - j.1))⁻¹ * (2 : ℝ) ^ (k.1 - j.1) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  · simp

/-- Stability of one `timeDoublingStep`: error doubles by at most a factor of `2` on unit-disk
tables. -/
theorem norm_timeDoublingStep_sub_le {Q : ℕ} {A B : (j k : Fin (Q + 1)) → ℂ} {η : ℝ}
    (hA : ∀ j k, ‖A j k‖ ≤ 1) (hB : ∀ j k, ‖B j k‖ ≤ 1)
    (hη : ∀ j k, ‖A j k - B j k‖ ≤ η) (j k : Fin (Q + 1)) :
    ‖timeDoublingStep A j k - timeDoublingStep B j k‖ ≤ 2 * η := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη j k)
  unfold timeDoublingStep
  split_ifs with hjk
  · rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
    have hsum :
        ‖∑ m : Fin (k.1 - j.1 + 1),
          ((((k.1 - j.1).choose m.1 : ℂ)) *
              A j ⟨j.1 + m.1, by omega⟩ * A ⟨j.1 + m.1, by omega⟩ k -
            (((k.1 - j.1).choose m.1 : ℂ)) *
              B j ⟨j.1 + m.1, by omega⟩ * B ⟨j.1 + m.1, by omega⟩ k)‖ ≤
        (2 : ℝ) ^ (k.1 - j.1) * (2 * η) := by
      calc
        ‖∑ m : Fin (k.1 - j.1 + 1), _‖
          ≤ ∑ m : Fin (k.1 - j.1 + 1),
              ‖((((k.1 - j.1).choose m.1 : ℂ)) *
                  A j ⟨j.1 + m.1, by omega⟩ * A ⟨j.1 + m.1, by omega⟩ k -
                (((k.1 - j.1).choose m.1 : ℂ)) *
                  B j ⟨j.1 + m.1, by omega⟩ * B ⟨j.1 + m.1, by omega⟩ k)‖ := norm_sum_le _ _
        _ ≤ ∑ m : Fin (k.1 - j.1 + 1), ((k.1 - j.1).choose m.1 : ℝ) * (2 * η) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            let u := (⟨j.1 + m.1, by omega⟩ : Fin (Q + 1))
            have hdiff :
                (((k.1 - j.1).choose m.1 : ℂ)) * A j u * A u k -
                  (((k.1 - j.1).choose m.1 : ℂ)) * B j u * B u k =
                (((k.1 - j.1).choose m.1 : ℂ)) *
                  ((A j u - B j u) * A u k + B j u * (A u k - B u k)) := by ring
            rw [hdiff, norm_mul, Complex.norm_natCast]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc
              ‖(A j u - B j u) * A u k + B j u * (A u k - B u k)‖
                ≤ ‖(A j u - B j u) * A u k‖ + ‖B j u * (A u k - B u k)‖ := norm_add_le _ _
              _ = ‖A j u - B j u‖ * ‖A u k‖ + ‖B j u‖ * ‖A u k - B u k‖ := by
                  rw [norm_mul, norm_mul]
              _ ≤ η * 1 + 1 * η := add_le_add
                  (mul_le_mul (hη j u) (hA u k) (norm_nonneg _) hη0)
                  (mul_le_mul (hB j u) (hη u k) (norm_nonneg _) zero_le_one)
              _ = 2 * η := by ring
        _ = (2 : ℝ) ^ (k.1 - j.1) * (2 * η) := by
            rw [← Finset.sum_mul,
              Fin.sum_univ_eq_sum_range (fun m ↦ ((k.1 - j.1).choose m : ℝ)) (k.1 - j.1 + 1)]
            congr 1
            exact_mod_cast Nat.sum_range_choose (k.1 - j.1)
    calc
      ((2 : ℝ) ^ (k.1 - j.1))⁻¹ * ‖∑ m : Fin (k.1 - j.1 + 1), _‖
        ≤ ((2 : ℝ) ^ (k.1 - j.1))⁻¹ * ((2 : ℝ) ^ (k.1 - j.1) * (2 * η)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * η := by
          rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  · simp [hη0]

/-- Exponential convergence of the `ℓ`-step Leibniz time-doubling algorithm (Appendix D,
lines 775–807): starting from `δt = Δt / 2^ℓ`, every entry `(j, k)` with `j ≤ k` approximates
the exact normalized divided difference `e_{jk}(Δt)` within `(Δt · R_E)^2 / 2^{ℓ + 1}`. -/
theorem timeDoublingIter_error_bound {Q : ℕ} (ℓ : ℕ) (Δt : ℝ) (E : Fin (Q + 1) → ℝ)
    (j k : Fin (Q + 1)) :
    ‖timeDoublingIter ℓ Δt E j k - exactDividedDiffTable Δt E j k‖ ≤
      (Δt * energySpread E) ^ 2 / (2 : ℝ) ^ (ℓ + 1) := by
  have hseg_spread : ∀ (a b : Fin (Q + 1)) (hab : a.1 ≤ b.1),
      energySpread (fun i : Fin (b.1 - a.1 + 1) ↦ E ⟨a.1 + i.1, by omega⟩) ≤ energySpread E := by
    intro a b hab
    let seg : Fin (b.1 - a.1 + 1) → ℝ := fun i ↦ E ⟨a.1 + i.1, by omega⟩
    have hsup : Finset.univ.sup' Finset.univ_nonempty seg ≤
        Finset.univ.sup' Finset.univ_nonempty E := by
      rw [Finset.sup'_le_iff]
      intro i _
      exact Finset.le_sup' E (Finset.mem_univ _)
    have hinf : Finset.univ.inf' Finset.univ_nonempty E ≤
        Finset.univ.inf' Finset.univ_nonempty seg := by
      rw [Finset.le_inf'_iff]
      intro i _
      exact Finset.inf'_le E (Finset.mem_univ _)
    simp only [energySpread]
    linarith
  have haux : ∀ (s : ℕ) (δt : ℝ),
      (∀ a b, ‖timeDoublingStep^[s] (timeDoublingInit δt E) a b‖ ≤ 1) ∧
      (∀ a b, ‖timeDoublingStep^[s] (timeDoublingInit δt E) a b -
          exactDividedDiffTable ((2 : ℝ) ^ s * δt) E a b‖ ≤
        (2 : ℝ) ^ s * ((δt * energySpread E) ^ 2 / 2)) := by
    intro s
    induction s with
    | zero =>
      intro δt
      refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
      · simp only [Function.iterate_zero_apply, timeDoublingInit]
        split_ifs
        · rw [Complex.norm_exp]; simp
        · simp
      · simp only [Function.iterate_zero_apply, pow_zero, one_mul, timeDoublingInit,
          exactDividedDiffTable]
        split_ifs with hab
        · rw [norm_sub_rev]
          refine (norm_normExpDividedDiff_sub_exp_mean_le δt _).trans ?_
          have hR := hseg_spread a b hab
          have hR0 : 0 ≤ energySpread (fun i : Fin (b.1 - a.1 + 1) ↦ E ⟨a.1 + i.1, by omega⟩) :=
            (abs_nonneg _).trans (abs_sub_energyMean_le_energySpread _ 0)
          have hsq :
              (δt * energySpread (fun i : Fin (b.1 - a.1 + 1) ↦ E ⟨a.1 + i.1, by omega⟩)) ^ 2 ≤
                (δt * energySpread E) ^ 2 := by
            rw [mul_pow, mul_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 hR 2) (sq_nonneg δt)
          linarith
        · simp only [sub_self, norm_zero]
          positivity
    | succ s ih =>
      intro δt
      obtain ⟨hnorm, herr⟩ := ih δt
      refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
      · rw [Function.iterate_succ_apply']
        exact norm_timeDoublingStep_le_one hnorm a b
      · rw [Function.iterate_succ_apply']
        have hexact : exactDividedDiffTable ((2 : ℝ) ^ (s + 1) * δt) E =
            timeDoublingStep (exactDividedDiffTable ((2 : ℝ) ^ s * δt) E) := by
          have hhalf : ((2 : ℝ) ^ (s + 1) * δt) / 2 = (2 : ℝ) ^ s * δt := by
            rw [pow_succ]; ring
          rw [← hhalf, timeDoublingStep_exactDividedDiffTable]
        have hexact_norm : ∀ u v, ‖exactDividedDiffTable ((2 : ℝ) ^ s * δt) E u v‖ ≤ 1 := by
          intro u v
          unfold exactDividedDiffTable
          split_ifs
          · exact norm_normExpDividedDiff_le _ _
          · simp
        rw [hexact]
        refine (norm_timeDoublingStep_sub_le hnorm hexact_norm herr a b).trans ?_
        rw [pow_succ']
        ring_nf
        rfl
  have hfinal := (haux ℓ (Δt / (2 : ℝ) ^ ℓ)).2 j k
  have h2l : (2 : ℝ) ^ ℓ ≠ 0 := by positivity
  have hmul : (2 : ℝ) ^ ℓ * (Δt / (2 : ℝ) ^ ℓ) = Δt := mul_div_cancel₀ Δt h2l
  rw [hmul] at hfinal
  refine hfinal.trans_eq ?_
  rw [pow_succ]
  field_simp [h2l]
  ring

end Papers.arxiv_2006_02539
