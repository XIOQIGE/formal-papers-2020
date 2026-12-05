module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Mosunov, "On the Area of the
   Fundamental Region of a Binary Form Associated with Algebraic Trigonometric Quantities",
   arXiv:2012.13274, https://arxiv.org/abs/2012.13274, DOI: https://doi.org/10.1112/mtk.12087.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BinaryForm.BeanExtremal
public import Papers.arxiv_2012_13274.ChebyshevSecond

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2012_13274.ChebyshevTBeanBound
import Papers.arxiv_2012_13274.ChebyshevUCore

/-!
# Bean's Invariant Comparison $Q(U_n) \le Q(S_n)$ (`arXiv:2012.13274`, §8)

This module completes the second-kind Chebyshev half of Proposition 8.1 of Mosunov
(`arXiv:2012.13274`):

- **Ratio bounds and Hölder envelope**: Explicit upper bounds on the discriminant ratio `ratioU n`
  between $U_n$ and $S_n$, combined with the Hölder upper bound on the folded core integral.
- **Degree regimes**: Analytic verification of $Q(U_n) \le Q(S_n)$ for $n \ge 12$, $8 \le n \le 11$,
  $n = 7, 6, 5$, and $n = 4$ (via the piecewise secant bound from `ChebyshevUCore`), together with
  exact equality at $n = 3$.

## Main declarations

- `Papers.arxiv_2012_13274.beanInvariant_chebyshevUForm_le_scaledBeanForm`.

## Source correspondence

Corresponds to Section 8 (, Proposition 8.1 ,
`lines 1034–1106`) of `mosunov-chebyshev-area.tex`
(`arXiv:2012.13274`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_13274

open Filter MeasureTheory Polynomial Polynomial.Chebyshev Set Topology
open scoped BigOperators

/-! ### Section 1: Discriminant Ratio Bounds and Reduction Criterion -/

private noncomputable def ratioU (n : ℕ) : ℝ :=
  (2 : ℝ) ^ ((n : ℝ) / ((n : ℝ) - 1) - (1 - (2 : ℝ) / n)) *
    ((n : ℝ) + 1) ^ (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) /
    (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1))

private lemma ratioU_eq_rpow_prod {n : ℕ} (hn : 3 ≤ n) :
    ratioU n =
      (4 : ℝ) ^ ((1 : ℝ) / n) * (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
        (((n : ℝ) + 1) ^ (n - 2) / (n : ℝ) ^ n) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]
  have h2_exp : (2 : ℝ) ^ ((n : ℝ) / ((n : ℝ) - 1) - (1 - (2 : ℝ) / n)) =
      (4 : ℝ) ^ ((1 : ℝ) / n) * (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    congr 1; push_cast; field_simp [hn_pos.ne', hn1_pos.ne']; ring
  have hrat_exp : ((n : ℝ) + 1) ^ (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) /
      (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) =
      (((n : ℝ) + 1) ^ (n - 2) / (n : ℝ) ^ n) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast ((n : ℝ) + 1) (n - 2), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (n : ℝ) n, ← Real.rpow_mul hn_pos.le, Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_ofNat]
    congr 2
    · ring
    · field_simp [hn_pos.ne', hn1_pos.ne']
  dsimp only [ratioU]
  rw [h2_exp, mul_div_assoc, hrat_exp]

private lemma add_one_pow_sub_two_div_pow_le {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) + 1) ^ (n - 2) / (n : ℝ) ^ n ≤ 3 / ((n : ℝ) + 1) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1n : (1 + 1 / (n : ℝ)) ^ n ≤ 3 := by
    have hle : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp ((n : ℝ) * (1 / (n : ℝ))) := by
      calc (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) n
        _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
    rw [mul_one_div_cancel hn_pos.ne'] at hle
    linarith [Real.exp_one_lt_d9]
  have hpow_eq : ((n : ℝ) + 1) ^ n = (n : ℝ) ^ n * (1 + 1 / (n : ℝ)) ^ n := by
    rw [← mul_pow]; congr 1; field_simp [hn_pos.ne']
  have hsub : ((n : ℝ) + 1) ^ n = ((n : ℝ) + 1) ^ (n - 2) * ((n : ℝ) + 1) ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (n - 2),
    pow_nonneg hn_pos.le n]

private lemma ratioU_le_refined {n : ℕ} (hn : 3 ≤ n) :
    ratioU n ≤
      (4 : ℝ) ^ ((1 : ℝ) / n) * (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
        (3 / ((n : ℝ) + 1) ^ 2) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]
  rw [ratioU_eq_rpow_prod hn]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (add_one_pow_sub_two_div_pow_le (by omega)) (by positivity))
    (by positivity)

private lemma ratioU_le_simple {n : ℕ} (hn : 3 ≤ n) :
    ratioU n ≤ (4 : ℝ) ^ ((1 : ℝ) / n) * (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn]
  have h1 : (3 / ((n : ℝ) + 1) ^ 2) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ 1 := by
    have hle1 : 3 / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    calc (3 / ((n : ℝ) + 1) ^ 2) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))
        ≤ (1 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) :=
          Real.rpow_le_rpow (by positivity) hle1 (by positivity)
      _ = 1 := Real.one_rpow _
  calc ratioU n ≤ (4 : ℝ) ^ ((1 : ℝ) / n) * (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
        (3 / ((n : ℝ) + 1) ^ 2) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) := ratioU_le_refined hn
    _ ≤ (4 : ℝ) ^ ((1 : ℝ) / n) * (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := mul_one _

private lemma beanInvariant_chebyshevUForm_le_of_bounds {n : ℕ} (hn : 3 ≤ n)
    {r c1 a b : ℝ}
    (hr : ratioU n ≤ r) (hc1 : tailIntegralU n ≤ c1)
    (ha : ratioU n * ((2 / ((n : ℝ) + 1)) *
      ∫ s in (0 : ℝ)..(Real.pi / 2), (Real.sin s) ^ (-((2 : ℝ) / n)) *
        ∑ k ∈ Finset.range (n + 1),
          (Real.sin (foldedAngleU k s / ((n : ℝ) + 1))) ^ (1 + (2 : ℝ) / n)) ≤
      a * ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2))
    (hb : b ≤ ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2))
    (hb0 : 0 < b)
    (hineq : r * c1 ≤ b * (1 - a)) :
    beanInvariant n (chebyshevUForm n) ≤
      beanInvariant n (MvPolynomial.map Complex.ofRealHom (scaledBeanForm n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdisc : (2 : ℝ) ^ ((n : ℝ) / ((n : ℝ) - 1)) *
      ((n : ℝ) + 1) ^ (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) =
      ((2 : ℝ) ^ (1 - (2 : ℝ) / n) * (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1))) * ratioU n := by
    have hn_ne : (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) ≠ 0 :=
      (Real.rpow_pos_of_pos hn_pos _).ne'
    have h2_add : (2 : ℝ) ^ (1 - (2 : ℝ) / n) *
        (2 : ℝ) ^ ((n : ℝ) / ((n : ℝ) - 1) - (1 - (2 : ℝ) / n)) =
        (2 : ℝ) ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    dsimp only [ratioU]
    symm
    calc ((2 : ℝ) ^ (1 - (2 : ℝ) / n) * (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1))) *
          ((2 : ℝ) ^ ((n : ℝ) / ((n : ℝ) - 1) - (1 - (2 : ℝ) / n)) *
            ((n : ℝ) + 1) ^ (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) /
            (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)))
        = ((2 : ℝ) ^ (1 - (2 : ℝ) / n) *
            (2 : ℝ) ^ ((n : ℝ) / ((n : ℝ) - 1) - (1 - (2 : ℝ) / n))) *
            ((n : ℝ) + 1) ^ (((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) *
            ((n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) / (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1))) := by
          ring
      _ = _ := by rw [h2_add, div_self hn_ne, mul_one]
  rw [beanInvariant_scaledBeanForm hn, beanInvariant_beanExtremalForm hn,
    beanInvariant_def, norm_binaryFormClassicDiscr_rpow_chebyshevUForm (by omega), hdisc]
  have hpref_pos : 0 < (2 : ℝ) ^ (1 - (2 : ℝ) / n) * (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) := by
    positivity
  have hratio_nn : 0 ≤ ratioU n := by dsimp only [ratioU]; positivity
  have hrc1 : ratioU n * tailIntegralU n ≤ r * c1 :=
    mul_le_mul hr hc1 (tailIntegralU_nonneg n) (le_trans hratio_nn hr)
  have harea : ratioU n * fundamentalRegionArea (chebyshevUForm n) ≤
      ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) := by
    rw [fundamentalRegionArea_chebyshevUForm_eq_split hn, mul_add]
    have hrc1_nn : 0 ≤ r * c1 :=
      le_trans (mul_nonneg hratio_nn (tailIntegralU_nonneg n)) hrc1
    have ha_nn : 0 ≤ 1 - a := by
      by_contra hlt
      push Not at hlt
      nlinarith
    have hb_step : b * (1 - a) ≤
        ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) * (1 - a) :=
      mul_le_mul_of_nonneg_right hb ha_nn
    linarith [show ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) * (1 - a) +
        a * ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) =
        ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) by ring]
  calc ((2 : ℝ) ^ (1 - (2 : ℝ) / n) * (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1))) * ratioU n *
        fundamentalRegionArea (chebyshevUForm n)
      = ((2 : ℝ) ^ (1 - (2 : ℝ) / n) * (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1))) *
          (ratioU n * fundamentalRegionArea (chebyshevUForm n)) := by ring
    _ ≤ (2 : ℝ) ^ (1 - (2 : ℝ) / n) * (n : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
          ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) :=
        mul_le_mul_of_nonneg_left harea hpref_pos.le

private lemma continuous_sum_sin_rpow_foldedAngleU (n : ℕ) :
    Continuous (fun s : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
      (Real.sin (foldedAngleU k s / ((n : ℝ) + 1))) ^ (1 + (2 : ℝ) / n)) := by
  have hterm : ∀ k : ℕ, Continuous
      (fun s : ℝ ↦ (Real.sin (foldedAngleU k s / ((n : ℝ) + 1))) ^ (1 + (2 : ℝ) / n)) :=
    fun k ↦ (Real.continuous_sin.comp ((continuous_foldedAngleU k).div_const _)).rpow_const
      fun _ ↦ Or.inr (by positivity)
  induction (n + 1) with
  | zero => simp [continuous_const]
  | succ m ih => simp_rw [Finset.sum_range_succ]; exact ih.add (hterm m)

private lemma core_integral_le_holder {n : ℕ} (hn : 3 ≤ n) :
    (2 / ((n : ℝ) + 1)) * ∫ s in (0 : ℝ)..(Real.pi / 2),
      (Real.sin s) ^ (-((2 : ℝ) / n)) *
        ∑ k ∈ Finset.range (n + 1),
          (Real.sin (foldedAngleU k s / ((n : ℝ) + 1))) ^ (1 + (2 : ℝ) / n) ≤
      ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) *
        (2 : ℝ) ^ (-((2 : ℝ) / n)) *
        (((n : ℝ) + 1) * Real.sin (Real.pi / (2 * ((n : ℝ) + 1)))) ^ (-(1 - (2 : ℝ) / n)) := by
  set N : ℝ := (n : ℝ) + 1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hN : 0 < N := by positivity
  have h2n_lt : (2 : ℝ) / n < 1 := (div_lt_one hn_pos).mpr (by exact_mod_cast (by omega : 2 < n))
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * N)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      ((div_lt_iff₀ (by positivity)).mpr (by
        have hN2 : (2 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (by omega : 2 ≤ n + 1)
        nlinarith [Real.pi_pos]))
  set M : ℝ := ((Real.sin (Real.pi / (2 * N)))⁻¹) ^ (1 - (2 : ℝ) / n) *
    (N / 2) ^ ((2 : ℝ) / n)
  have hint_sin : IntervalIntegrable (fun s : ℝ ↦ (Real.sin s) ^ (-((2 : ℝ) / n)))
      volume 0 (Real.pi / 2) := by
    have h2_lt_n : (2 : ℝ) < n := by exact_mod_cast (by omega : 2 < n)
    simpa only [show 2 * ((1 : ℝ) / 2 - (1 : ℝ) / n) - 1 = -((2 : ℝ) / n) by ring,
      show 2 * ((1 : ℝ) / 2) - 1 = (0 : ℝ) by norm_num, Real.rpow_zero, mul_one] using
      Real.intervalIntegrable_sin_rpow_mul_cos_rpow (x := 1 / 2 - (1 : ℝ) / n) (y := 1 / 2)
        (by rw [sub_pos, div_lt_div_iff₀ hn_pos two_pos]; linarith)
        (by norm_num)
  have hmono : (∫ s in (0 : ℝ)..(Real.pi / 2),
      (Real.sin s) ^ (-((2 : ℝ) / n)) *
        ∑ k ∈ Finset.range (n + 1), (Real.sin (foldedAngleU k s / N)) ^ (1 + (2 : ℝ) / n)) ≤
      ∫ s in (0 : ℝ)..(Real.pi / 2), (Real.sin s) ^ (-((2 : ℝ) / n)) * M := by
    rw [intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity),
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp
        (hint_sin.mul_continuousOn (continuous_sum_sin_rpow_foldedAngleU n).continuousOn))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)).mp
        (hint_sin.mul_const M))
      measurableSet_Ioo fun s hs ↦ mul_le_mul_of_nonneg_left
        (sum_sin_rpow_foldedAngleU_le_holder hn hs)
        (Real.rpow_nonneg (Real.sin_pos_of_pos_of_lt_pi hs.1
          (by linarith [hs.2, Real.pi_pos])).le _)
  have hbeta := Real.two_mul_integral_sin_rpow h2n_lt
  rw [show (1 - (2 : ℝ) / n) / 2 = 1 / 2 - (1 : ℝ) / n by ring] at hbeta
  have hM_eq : (1 / N) * M =
      (2 : ℝ) ^ (-((2 : ℝ) / n)) * (N * Real.sin (Real.pi / (2 * N))) ^ (-(1 - (2 : ℝ) / n)) := by
    dsimp only [M]
    have hN_pow : N ^ (-1 : ℝ) * N ^ ((2 : ℝ) / n) = N ^ (-(1 - (2 : ℝ) / n)) := by
      rw [← Real.rpow_add hN]; congr 1; ring
    have h1N : 1 / N = N ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    rw [h1N, Real.div_rpow hN.le zero_le_two,
      Real.inv_rpow hsin_pos.le,
      ← Real.rpow_neg hsin_pos.le,
      Real.mul_rpow hN.le hsin_pos.le,
      Real.rpow_neg zero_le_two]
    calc N ^ (-1 : ℝ) * ((Real.sin (Real.pi / (2 * N))) ^ (-(1 - (2 : ℝ) / n)) *
          (N ^ ((2 : ℝ) / n) / (2 : ℝ) ^ ((2 : ℝ) / n)))
        = ((2 : ℝ) ^ ((2 : ℝ) / n))⁻¹ *
            ((N ^ (-1 : ℝ) * N ^ ((2 : ℝ) / n)) *
              (Real.sin (Real.pi / (2 * N))) ^ (-(1 - (2 : ℝ) / n))) := by ring
      _ = ((2 : ℝ) ^ ((2 : ℝ) / n))⁻¹ *
            (N ^ (-(1 - (2 : ℝ) / n)) *
              (Real.sin (Real.pi / (2 * N))) ^ (-(1 - (2 : ℝ) / n))) := by rw [hN_pow]
  calc (2 / N) * ∫ s in (0 : ℝ)..(Real.pi / 2),
        (Real.sin s) ^ (-((2 : ℝ) / n)) *
          ∑ k ∈ Finset.range (n + 1), (Real.sin (foldedAngleU k s / N)) ^ (1 + (2 : ℝ) / n)
      ≤ (2 / N) * ∫ s in (0 : ℝ)..(Real.pi / 2), (Real.sin s) ^ (-((2 : ℝ) / n)) * M :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (2 * ∫ s in (0 : ℝ)..(Real.pi / 2), (Real.sin s) ^ (-((2 : ℝ) / n))) * ((1 / N) * M) := by
        rw [intervalIntegral.integral_mul_const]; ring
    _ = ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) *
          (2 : ℝ) ^ (-((2 : ℝ) / n)) *
          (N * Real.sin (Real.pi / (2 * N))) ^ (-(1 - (2 : ℝ) / n)) := by
        rw [hbeta, hM_eq]; ring

private lemma core_alpha_bound_of_refined {n : ℕ} (hn : 3 ≤ n) {α_bound : ℝ}
    (hα : (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
      (3 / ((n : ℝ) + 1) ^ 2) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
      (((n : ℝ) + 1) * Real.sin (Real.pi / (2 * ((n : ℝ) + 1)))) ^ (-(1 - (2 : ℝ) / n)) ≤
      α_bound) :
    ratioU n * ((2 / ((n : ℝ) + 1)) * ∫ s in (0 : ℝ)..(Real.pi / 2),
      (Real.sin s) ^ (-((2 : ℝ) / n)) *
        ∑ k ∈ Finset.range (n + 1),
          (Real.sin (foldedAngleU k s / ((n : ℝ) + 1))) ^ (1 + (2 : ℝ) / n)) ≤
      α_bound * ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hB_pos : 0 < ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) :=
    lt_trans (by positivity) (beta_half_sub_inv_gt_four_rpow_mul_pi hn)
  have h2_cancel : (4 : ℝ) ^ ((1 : ℝ) / n) * (2 : ℝ) ^ (-((2 : ℝ) / n)) = 1 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    push_cast; rw [show 2 * ((1 : ℝ) / n) + -((2 : ℝ) / n) = 0 by ring, Real.rpow_zero]
  have hcore := core_integral_le_holder hn
  have hr := ratioU_le_refined hn
  calc ratioU n * ((2 / ((n : ℝ) + 1)) * ∫ s in (0 : ℝ)..(Real.pi / 2),
        (Real.sin s) ^ (-((2 : ℝ) / n)) *
          ∑ k ∈ Finset.range (n + 1),
            (Real.sin (foldedAngleU k s / ((n : ℝ) + 1))) ^ (1 + (2 : ℝ) / n))
      ≤ ((4 : ℝ) ^ ((1 : ℝ) / n) * (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
          (3 / ((n : ℝ) + 1) ^ 2) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))) *
          (ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) *
            (2 : ℝ) ^ (-((2 : ℝ) / n)) *
            (((n : ℝ) + 1) * Real.sin (Real.pi / (2 * ((n : ℝ) + 1)))) ^ (-(1 - (2 : ℝ) / n))) :=
        mul_le_mul hr hcore (coreIntegralU_nonneg n) (by positivity)
    _ = ((4 : ℝ) ^ ((1 : ℝ) / n) * (2 : ℝ) ^ (-((2 : ℝ) / n))) *
          ((2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
            (3 / ((n : ℝ) + 1) ^ 2) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
            (((n : ℝ) + 1) * Real.sin (Real.pi / (2 * ((n : ℝ) + 1)))) ^ (-(1 - (2 : ℝ) / n))) *
          ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) := by ring
    _ ≤ α_bound * ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) := by
        rw [h2_cancel, one_mul]
        exact mul_le_mul_of_nonneg_right hα hB_pos.le

/-! ### Section 2: Degree Regimes `n ≥ 12`, `10 ≤ n ≤ 11`, `8 ≤ n ≤ 9`, and `n = 7, 6, 5, 4` -/

private lemma rpow_inv_nat_le_of_pow_ge {b r : ℝ} {k : ℕ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hk : 1 ≤ k) (hpow : b ≤ r ^ k) : b ^ ((1 : ℝ) / k) ≤ r := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := Real.rpow_le_rpow hb hpow (by positivity : (0 : ℝ) ≤ 1 / k)
  rw [← Real.rpow_natCast r k, ← Real.rpow_mul hr,
    mul_one_div_cancel hk_pos.ne', Real.rpow_one] at h1
  exact h1

private lemma rpow_neg_div_le_of_pow_ge {b r : ℝ} {p q : ℕ} (hb : 0 < b) (hr : 0 ≤ r)
    (hq : 1 ≤ q) (hpow : (b⁻¹) ^ p ≤ r ^ q) : b ^ (-((p : ℝ) / q)) ≤ r := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / q)
  rw [← Real.rpow_natCast r q, ← Real.rpow_mul hr, mul_one_div_cancel hq_pos.ne', Real.rpow_one,
    ← Real.rpow_natCast b⁻¹ p, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le,
    ← Real.rpow_mul hb.le, neg_mul, mul_one_div] at h1
  exact h1

private lemma beanInvariant_chebyshevUForm_le_scaledBeanForm_of_twelve_le {n : ℕ} (hn : 12 ≤ n) :
    beanInvariant n (chebyshevUForm n) ≤
      beanInvariant n (MvPolynomial.map Complex.ofRealHom (scaledBeanForm n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h12 : (12 : ℝ) ≤ n := by exact_mod_cast hn
  have h11 : (11 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h4n : (4 : ℝ) ^ ((1 : ℝ) / n) ≤ 9 / 8 :=
    le_trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (one_div_le_one_div_of_le (by norm_num) h12))
      (rpow_inv_nat_le_of_pow_ge (k := 12) (by norm_num) (by norm_num) (by omega) (by norm_num))
  have h2n1 : (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) ≤ 1066 / 1000 :=
    le_trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two (one_div_le_one_div_of_le (by norm_num) h11))
      (rpow_inv_nat_le_of_pow_ge (k := 11) zero_le_two (by norm_num) (by omega) (by norm_num))
  have hr : ratioU n ≤ (9 / 8) * (1066 / 1000) :=
    (ratioU_le_simple (by omega)).trans (mul_le_mul h4n h2n1 (by positivity) (by norm_num))
  set N : ℝ := (n : ℝ) + 1
  have hN13 : (13 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast (by omega : 13 ≤ n + 1)
  have h3N : (3 / N ^ 2) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ 1 := by
    have hle1 : 3 / N ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    calc (3 / N ^ 2) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))
        ≤ (1 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) :=
          Real.rpow_le_rpow (by positivity) hle1 (by positivity)
      _ = 1 := Real.one_rpow _
  have hs_ge : (156 : ℝ) / 100 ≤ N * Real.sin (Real.pi / (2 * N)) := by
    have h := nat_mul_sin_pi_div_two_mul_ge (m := n + 1) (by omega)
    rw [Nat.cast_add, Nat.cast_one] at h
    have h4056 : (4056 : ℝ) ≤ 24 * N ^ 2 := by nlinarith
    have hdiv : 10 / (24 * N ^ 2) ≤ 10 / 4056 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4056
    nlinarith [Real.pi_pos, Real.pi_gt_d4]
  have hs_pow : (N * Real.sin (Real.pi / (2 * N))) ^ (-(1 - (2 : ℝ) / n)) ≤ 691 / 1000 := by
    have hexp : -(1 - (2 : ℝ) / n) ≤ -((5 : ℝ) / 6) := by
      have : (2 : ℝ) / n ≤ 1 / 6 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
      linarith
    calc (N * Real.sin (Real.pi / (2 * N))) ^ (-(1 - (2 : ℝ) / n))
        ≤ (156 / 100 : ℝ) ^ (-(1 - (2 : ℝ) / n)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hs_ge
            (by rw [neg_nonpos, sub_nonneg]; exact (div_le_one hn_pos).mpr (by linarith))
      _ ≤ (156 / 100 : ℝ) ^ (-((5 : ℝ) / 6)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ ≤ 691 / 1000 :=
          rpow_neg_div_le_of_pow_ge (p := 5) (q := 6) (by norm_num) (by norm_num) (by omega)
            (by norm_num)
  have hα : (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
      (3 / N ^ 2) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
      (N * Real.sin (Real.pi / (2 * N))) ^ (-(1 - (2 : ℝ) / n)) ≤
      (1066 / 1000) * (691 / 1000) := by
    have h12' : (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
        (3 / N ^ 2) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ 1066 / 1000 := by
      calc _ ≤ (1066 / 1000) * 1 := mul_le_mul h2n1 h3N (by positivity) (by norm_num)
        _ = 1066 / 1000 := mul_one _
    exact mul_le_mul h12' hs_pow (by positivity) (by norm_num)
  have hb : (31415 : ℝ) / 10000 ≤ ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) := by
    have h4_ge : (1 : ℝ) ≤ (4 : ℝ) ^ ((1 : ℝ) / n) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hB := beta_half_sub_inv_gt_four_rpow_mul_pi (by omega : 3 ≤ n)
    nlinarith [Real.pi_gt_d4]
  exact beanInvariant_chebyshevUForm_le_of_bounds (by omega) hr
    (tailIntegralU_lt_two_thirds (by omega)) (core_alpha_bound_of_refined (by omega) hα)
    hb (by norm_num) (by norm_num)

private lemma beanInvariant_chebyshevUForm_le_scaledBeanForm_of_ten_to_eleven {n : ℕ}
    (hn10 : 10 ≤ n) (hn11 : n ≤ 11) :
    beanInvariant n (chebyshevUForm n) ≤
      beanInvariant n (MvPolynomial.map Complex.ofRealHom (scaledBeanForm n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h10 : (10 : ℝ) ≤ n := by exact_mod_cast hn10
  have h11 : (n : ℝ) ≤ 11 := by exact_mod_cast hn11
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set N : ℝ := (n : ℝ) + 1
  have hN11 : (11 : ℝ) ≤ N := by dsimp [N]; linarith
  have h4n : (4 : ℝ) ^ ((1 : ℝ) / n) ≤ 115 / 100 :=
    le_trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (one_div_le_one_div_of_le (by norm_num) h10))
      (rpow_inv_nat_le_of_pow_ge (k := 10) (by norm_num) (by norm_num) (by omega) (by norm_num))
  have h2n1 : (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) ≤ 1081 / 1000 :=
    le_trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (one_div_le_one_div_of_le (by norm_num) (by linarith : (9 : ℝ) ≤ (n : ℝ) - 1)))
      (rpow_inv_nat_le_of_pow_ge (k := 9) zero_le_two (by norm_num) (by omega) (by norm_num))
  have h3N : (3 / N ^ 2) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ 967 / 1000 := by
    have hbase : 3 / N ^ 2 ≤ 3 / 121 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hexp : (1 : ℝ) / 110 ≤ (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    calc (3 / N ^ 2) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))
        ≤ (3 / 121 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) :=
          Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ ≤ (3 / 121 : ℝ) ^ ((1 : ℝ) / 110) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
      _ ≤ 967 / 1000 :=
          rpow_inv_nat_le_of_pow_ge (k := 110) (by norm_num) (by norm_num) (by omega)
            (by norm_num)
  have hr : ratioU n ≤ (115 / 100) * (1081 / 1000) * (967 / 1000) :=
    (ratioU_le_refined (by omega)).trans
      (mul_le_mul (mul_le_mul h4n h2n1 (by positivity) (by norm_num)) h3N
        (by positivity) (by norm_num))
  have hc1 : tailIntegralU n ≤ 11 / 24 + 5 / 24 * (961 / 1000 : ℝ) := by
    have h54 : (5 / 4 : ℝ) ^ (-((2 : ℝ) / n)) ≤ 961 / 1000 := by
      have hexp : -((2 : ℝ) / n) ≤ -((2 : ℝ) / 11) :=
        neg_le_neg (div_le_div_of_nonneg_left zero_le_two hn_pos h11)
      calc (5 / 4 : ℝ) ^ (-((2 : ℝ) / n)) ≤ (5 / 4 : ℝ) ^ (-((2 : ℝ) / 11)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ ≤ 961 / 1000 :=
            rpow_neg_div_le_of_pow_ge (p := 2) (q := 11) (by norm_num) (by norm_num) (by omega)
              (by norm_num)
    linarith [tailIntegralU_le_half_split (by omega : 1 ≤ n)]
  have hs_ge : (156 : ℝ) / 100 ≤ N * Real.sin (Real.pi / (2 * N)) := by
    have h := nat_mul_sin_pi_div_two_mul_ge (m := n + 1) (by omega)
    rw [Nat.cast_add, Nat.cast_one] at h
    have h2904 : (2904 : ℝ) ≤ 24 * N ^ 2 := by nlinarith
    have hdiv : 10 / (24 * N ^ 2) ≤ 10 / 2904 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2904
    nlinarith [Real.pi_pos, Real.pi_gt_d4]
  have hs_pow : (N * Real.sin (Real.pi / (2 * N))) ^ (-(1 - (2 : ℝ) / n)) ≤ 701 / 1000 := by
    have hexp : -(1 - (2 : ℝ) / n) ≤ -((4 : ℝ) / 5) := by
      have : (2 : ℝ) / n ≤ 1 / 5 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
      linarith
    calc (N * Real.sin (Real.pi / (2 * N))) ^ (-(1 - (2 : ℝ) / n))
        ≤ (156 / 100 : ℝ) ^ (-(1 - (2 : ℝ) / n)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hs_ge
            (by rw [neg_nonpos, sub_nonneg]; exact (div_le_one hn_pos).mpr (by linarith))
      _ ≤ (156 / 100 : ℝ) ^ (-((4 : ℝ) / 5)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ ≤ 701 / 1000 :=
          rpow_neg_div_le_of_pow_ge (p := 4) (q := 5) (by norm_num) (by norm_num) (by omega)
            (by norm_num)
  have hα : (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
      (3 / N ^ 2) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
      (N * Real.sin (Real.pi / (2 * N))) ^ (-(1 - (2 : ℝ) / n)) ≤
      (1081 / 1000) * (967 / 1000) * (701 / 1000) :=
    mul_le_mul (mul_le_mul h2n1 h3N (by positivity) (by norm_num)) hs_pow
      (by positivity) (by norm_num)
  have hb : (35859 : ℝ) / 10000 ≤ ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) := by
    have hB := beta_half_sub_inv_ge_pi_add (by omega : 3 ≤ n)
    have h4n2 : (4 : ℝ) / 9 ≤ 4 / ((n : ℝ) - 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    linarith [Real.pi_gt_d4]
  exact beanInvariant_chebyshevUForm_le_of_bounds (by omega) hr hc1
    (core_alpha_bound_of_refined (by omega) hα) hb (by norm_num) (by norm_num)

private lemma beanInvariant_chebyshevUForm_le_scaledBeanForm_of_eight_to_nine {n : ℕ}
    (hn8 : 8 ≤ n) (hn9 : n ≤ 9) :
    beanInvariant n (chebyshevUForm n) ≤
      beanInvariant n (MvPolynomial.map Complex.ofRealHom (scaledBeanForm n)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h8 : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have h9 : (n : ℝ) ≤ 9 := by exact_mod_cast hn9
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set N : ℝ := (n : ℝ) + 1
  have hN9 : (9 : ℝ) ≤ N := by dsimp [N]; linarith
  have h4n : (4 : ℝ) ^ ((1 : ℝ) / n) ≤ 119 / 100 :=
    le_trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (one_div_le_one_div_of_le (by norm_num) h8))
      (rpow_inv_nat_le_of_pow_ge (k := 8) (by norm_num) (by norm_num) (by omega) (by norm_num))
  have h2n1 : (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) ≤ 1105 / 1000 :=
    le_trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (one_div_le_one_div_of_le (by norm_num) (by linarith : (7 : ℝ) ≤ (n : ℝ) - 1)))
      (rpow_inv_nat_le_of_pow_ge (k := 7) zero_le_two (by norm_num) (by omega) (by norm_num))
  have h3N : (3 / N ^ 2) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ 956 / 1000 := by
    have hbase : 3 / N ^ 2 ≤ 1 / 27 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hexp : (1 : ℝ) / 72 ≤ (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    calc (3 / N ^ 2) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)))
        ≤ (1 / 27 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) :=
          Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ ≤ (1 / 27 : ℝ) ^ ((1 : ℝ) / 72) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp
      _ ≤ 956 / 1000 :=
          rpow_inv_nat_le_of_pow_ge (k := 72) (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hr : ratioU n ≤ (119 / 100) * (1105 / 1000) * (956 / 1000) :=
    (ratioU_le_refined (by omega)).trans
      (mul_le_mul (mul_le_mul h4n h2n1 (by positivity) (by norm_num)) h3N
        (by positivity) (by norm_num))
  have hc1 : tailIntegralU n ≤ 11 / 24 + 5 / 24 * (952 / 1000 : ℝ) := by
    have h54 : (5 / 4 : ℝ) ^ (-((2 : ℝ) / n)) ≤ 952 / 1000 := by
      have hexp : -((2 : ℝ) / n) ≤ -((2 : ℝ) / 9) :=
        neg_le_neg (div_le_div_of_nonneg_left zero_le_two hn_pos h9)
      calc (5 / 4 : ℝ) ^ (-((2 : ℝ) / n)) ≤ (5 / 4 : ℝ) ^ (-((2 : ℝ) / 9)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ ≤ 952 / 1000 :=
            rpow_neg_div_le_of_pow_ge (p := 2) (q := 9) (by norm_num) (by norm_num) (by omega)
              (by norm_num)
    linarith [tailIntegralU_le_half_split (by omega : 1 ≤ n)]
  have hs_ge : (156 : ℝ) / 100 ≤ N * Real.sin (Real.pi / (2 * N)) := by
    have h := nat_mul_sin_pi_div_two_mul_ge (m := n + 1) (by omega)
    rw [Nat.cast_add, Nat.cast_one] at h
    have h1944 : (1944 : ℝ) ≤ 24 * N ^ 2 := by nlinarith
    have hdiv : 10 / (24 * N ^ 2) ≤ 10 / 1944 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1944
    nlinarith [Real.pi_pos, Real.pi_gt_d4]
  have hs_pow : (N * Real.sin (Real.pi / (2 * N))) ^ (-(1 - (2 : ℝ) / n)) ≤ 717 / 1000 := by
    have hexp : -(1 - (2 : ℝ) / n) ≤ -((3 : ℝ) / 4) := by
      have : (2 : ℝ) / n ≤ 1 / 4 := by rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
      linarith
    calc (N * Real.sin (Real.pi / (2 * N))) ^ (-(1 - (2 : ℝ) / n))
        ≤ (156 / 100 : ℝ) ^ (-(1 - (2 : ℝ) / n)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hs_ge
            (by rw [neg_nonpos, sub_nonneg]; exact (div_le_one hn_pos).mpr (by linarith))
      _ ≤ (156 / 100 : ℝ) ^ (-((3 : ℝ) / 4)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ ≤ 717 / 1000 :=
          rpow_neg_div_le_of_pow_ge (p := 3) (q := 4) (by norm_num) (by norm_num) (by omega)
            (by norm_num)
  have hα : (2 : ℝ) ^ ((1 : ℝ) / ((n : ℝ) - 1)) *
      (3 / N ^ 2) ^ ((1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
      (N * Real.sin (Real.pi / (2 * N))) ^ (-(1 - (2 : ℝ) / n)) ≤
      (1105 / 1000) * (956 / 1000) * (717 / 1000) :=
    mul_le_mul (mul_le_mul h2n1 h3N (by positivity) (by norm_num)) hs_pow
      (by positivity) (by norm_num)
  have hb : (37129 : ℝ) / 10000 ≤ ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / n) (1 / 2) := by
    have hB := beta_half_sub_inv_ge_pi_add (by omega : 3 ≤ n)
    have h4n2 : (4 : ℝ) / 7 ≤ 4 / ((n : ℝ) - 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    linarith [Real.pi_gt_d4]
  exact beanInvariant_chebyshevUForm_le_of_bounds (by omega) hr hc1
    (core_alpha_bound_of_refined (by omega) hα) hb (by norm_num) (by norm_num)

private lemma beanInvariant_chebyshevUForm_le_scaledBeanForm_seven :
    beanInvariant 7 (chebyshevUForm 7) ≤
      beanInvariant 7 (MvPolynomial.map Complex.ofRealHom (scaledBeanForm 7)) := by
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 7) ≤ 122 / 100 :=
    rpow_inv_nat_le_of_pow_ge (k := 7) (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 6) ≤ 1123 / 1000 :=
    rpow_inv_nat_le_of_pow_ge (k := 6) zero_le_two (by norm_num) (by omega) (by norm_num)
  have h3 : (3 / (64 : ℝ)) ^ ((1 : ℝ) / 42) ≤ 930 / 1000 :=
    rpow_inv_nat_le_of_pow_ge (k := 42) (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hr : ratioU 7 ≤ (122 / 100) * (1123 / 1000) * (930 / 1000) := by
    have h := ratioU_le_refined (n := 7) (by omega)
    norm_num at h
    exact h.trans (mul_le_mul (mul_le_mul h4 h2 (by positivity) (by norm_num)) h3
      (by positivity) (by norm_num))
  have hc1 : tailIntegralU 7 ≤ 11 / 24 + 5 / 24 * (939 / 1000 : ℝ) := by
    have h54 : (5 / 4 : ℝ) ^ (-((2 : ℝ) / (7 : ℕ))) ≤ 939 / 1000 := by
      rw [Nat.cast_ofNat]
      exact rpow_neg_div_le_of_pow_ge (p := 2) (q := 7) (by norm_num) (by norm_num) (by omega)
        (by norm_num)
    linarith [tailIntegralU_le_half_split (n := 7) (by omega)]
  have hs_ge : (156 : ℝ) / 100 ≤ 8 * Real.sin (Real.pi / (2 * 8)) := by
    have h := nat_mul_sin_pi_div_two_mul_ge (m := 8) (by omega)
    push_cast at h
    nlinarith [Real.pi_gt_d4]
  have hs_pow : (8 * Real.sin (Real.pi / (2 * 8))) ^ (-((5 : ℝ) / 7)) ≤ 728 / 1000 := by
    calc (8 * Real.sin (Real.pi / (2 * 8))) ^ (-((5 : ℝ) / 7))
        ≤ (156 / 100 : ℝ) ^ (-((5 : ℝ) / 7)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hs_ge (by norm_num)
      _ ≤ 728 / 1000 :=
          rpow_neg_div_le_of_pow_ge (p := 5) (q := 7) (by norm_num) (by norm_num) (by omega)
            (by norm_num)
  have hα := core_alpha_bound_of_refined (n := 7) (by omega)
    (α_bound := (1123 / 1000) * (930 / 1000) * (728 / 1000)) <| by
      have hprod := mul_le_mul (mul_le_mul h2 h3 (by positivity) (by norm_num)) hs_pow
        (by positivity) (by norm_num)
      have heq : (2 : ℝ) ^ ((1 : ℝ) / ((7 : ℕ) - 1)) *
          (3 / (((7 : ℕ) : ℝ) + 1) ^ 2) ^ ((1 : ℝ) / ((7 : ℕ) * (((7 : ℕ) : ℝ) - 1))) *
          ((((7 : ℕ) : ℝ) + 1) * Real.sin (Real.pi / (2 * (((7 : ℕ) : ℝ) + 1)))) ^
            (-(1 - (2 : ℝ) / (7 : ℕ))) =
          (2 : ℝ) ^ ((1 : ℝ) / 6) * (3 / (64 : ℝ)) ^ ((1 : ℝ) / 42) *
            (8 * Real.sin (Real.pi / (2 * 8))) ^ (-((5 : ℝ) / 7)) := by
        push_cast
        congr 1
        · congr 1
          · congr 1; norm_num
          · congr 1 <;> norm_num
        · congr 1
          · congr 1 <;> norm_num
          · norm_num
      linarith
  have hb : (39415 : ℝ) / 10000 ≤ ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / (7 : ℕ)) (1 / 2) := by
    have hB := beta_half_sub_inv_ge_pi_add (n := 7) (by omega)
    norm_num at hB
    linarith [Real.pi_gt_d4]
  exact beanInvariant_chebyshevUForm_le_of_bounds (by omega) hr hc1 hα hb (by norm_num)
    (by norm_num)

private lemma beanInvariant_chebyshevUForm_le_scaledBeanForm_six :
    beanInvariant 6 (chebyshevUForm 6) ≤
      beanInvariant 6 (MvPolynomial.map Complex.ofRealHom (scaledBeanForm 6)) := by
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 6) ≤ 126 / 100 :=
    rpow_inv_nat_le_of_pow_ge (k := 6) (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 5) ≤ 1149 / 1000 :=
    rpow_inv_nat_le_of_pow_ge (k := 5) zero_le_two (by norm_num) (by omega) (by norm_num)
  have h3 : (3 / (49 : ℝ)) ^ ((1 : ℝ) / 30) ≤ 912 / 1000 :=
    rpow_inv_nat_le_of_pow_ge (k := 30) (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hr : ratioU 6 ≤ (126 / 100) * (1149 / 1000) * (912 / 1000) := by
    have h := ratioU_le_refined (n := 6) (by omega)
    norm_num at h
    exact h.trans (mul_le_mul (mul_le_mul h4 h2 (by positivity) (by norm_num)) h3
      (by positivity) (by norm_num))
  have hc1 : tailIntegralU 6 ≤ 11 / 24 + 5 / 24 * (929 / 1000 : ℝ) := by
    have h54 : (5 / 4 : ℝ) ^ (-((2 : ℝ) / (6 : ℕ))) ≤ 929 / 1000 := by
      rw [Nat.cast_ofNat]
      exact rpow_neg_div_le_of_pow_ge (p := 2) (q := 6) (by norm_num) (by norm_num) (by omega)
        (by norm_num)
    linarith [tailIntegralU_le_half_split (n := 6) (by omega)]
  have hs_ge : (1557 : ℝ) / 1000 ≤ 7 * Real.sin (Real.pi / (2 * 7)) := by
    have h := nat_mul_sin_pi_div_two_mul_ge (m := 7) (by omega)
    push_cast at h
    nlinarith [Real.pi_gt_d4]
  have hs_pow : (7 * Real.sin (Real.pi / (2 * 7))) ^ (-((2 : ℝ) / 3)) ≤ 745 / 1000 := by
    calc (7 * Real.sin (Real.pi / (2 * 7))) ^ (-((2 : ℝ) / 3))
        ≤ (1557 / 1000 : ℝ) ^ (-((2 : ℝ) / 3)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hs_ge (by norm_num)
      _ ≤ 745 / 1000 :=
          rpow_neg_div_le_of_pow_ge (p := 2) (q := 3) (by norm_num) (by norm_num) (by omega)
            (by norm_num)
  have hα := core_alpha_bound_of_refined (n := 6) (by omega)
    (α_bound := (1149 / 1000) * (912 / 1000) * (745 / 1000)) <| by
      have hprod := mul_le_mul (mul_le_mul h2 h3 (by positivity) (by norm_num)) hs_pow
        (by positivity) (by norm_num)
      have heq : (2 : ℝ) ^ ((1 : ℝ) / ((6 : ℕ) - 1)) *
          (3 / (((6 : ℕ) : ℝ) + 1) ^ 2) ^ ((1 : ℝ) / ((6 : ℕ) * (((6 : ℕ) : ℝ) - 1))) *
          ((((6 : ℕ) : ℝ) + 1) * Real.sin (Real.pi / (2 * (((6 : ℕ) : ℝ) + 1)))) ^
            (-(1 - (2 : ℝ) / (6 : ℕ))) =
          (2 : ℝ) ^ ((1 : ℝ) / 5) * (3 / (49 : ℝ)) ^ ((1 : ℝ) / 30) *
            (7 * Real.sin (Real.pi / (2 * 7))) ^ (-((2 : ℝ) / 3)) := by
        push_cast
        congr 1
        · congr 1
          · congr 1; norm_num
          · congr 1 <;> norm_num
        · congr 1
          · congr 1 <;> norm_num
          · norm_num
      linarith
  have hb : (41415 : ℝ) / 10000 ≤ ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / (6 : ℕ)) (1 / 2) := by
    have hB := beta_half_sub_inv_ge_pi_add (n := 6) (by omega)
    norm_num at hB
    linarith [Real.pi_gt_d4]
  exact beanInvariant_chebyshevUForm_le_of_bounds (by omega) hr hc1 hα hb (by norm_num)
    (by norm_num)

private lemma beanInvariant_chebyshevUForm_le_scaledBeanForm_five :
    beanInvariant 5 (chebyshevUForm 5) ≤
      beanInvariant 5 (MvPolynomial.map Complex.ofRealHom (scaledBeanForm 5)) := by
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 5) ≤ 132 / 100 :=
    rpow_inv_nat_le_of_pow_ge (k := 5) (by norm_num) (by norm_num) (by omega) (by norm_num)
  have h2 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ 119 / 100 :=
    rpow_inv_nat_le_of_pow_ge (k := 4) zero_le_two (by norm_num) (by omega) (by norm_num)
  have h3 : ((216 : ℝ) / 3125) ^ ((1 : ℝ) / 20) ≤ 7 / 8 :=
    rpow_inv_nat_le_of_pow_ge (k := 20) (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hratio5 : ratioU 5 =
      (4 : ℝ) ^ ((1 : ℝ) / 5) * (2 : ℝ) ^ ((1 : ℝ) / 4) *
        ((216 : ℝ) / 3125) ^ ((1 : ℝ) / 20) := by
    rw [ratioU_eq_rpow_prod (n := 5) (by omega)]
    push_cast
    congr 1
    · congr 1; congr 1; norm_num
    · congr 1 <;> norm_num
  have hr : ratioU 5 ≤ (132 / 100) * (119 / 100) * (7 / 8) := by
    rw [hratio5]
    exact mul_le_mul (mul_le_mul h4 h2 (by positivity) (by norm_num)) h3
      (by positivity) (by norm_num)
  have hc1 : tailIntegralU 5 ≤ 11 / 24 + 5 / 24 * (915 / 1000 : ℝ) := by
    have h54 : (5 / 4 : ℝ) ^ (-((2 : ℝ) / (5 : ℕ))) ≤ 915 / 1000 := by
      rw [Nat.cast_ofNat]
      exact rpow_neg_div_le_of_pow_ge (p := 2) (q := 5) (by norm_num) (by norm_num) (by omega)
        (by norm_num)
    linarith [tailIntegralU_le_half_split (n := 5) (by omega)]
  have hs_ge : (1552 : ℝ) / 1000 ≤ 6 * Real.sin (Real.pi / (2 * 6)) := by
    have h := nat_mul_sin_pi_div_two_mul_ge (m := 6) (by omega)
    push_cast at h
    nlinarith [Real.pi_gt_d4]
  have hs_pow : (6 * Real.sin (Real.pi / (2 * 6))) ^ (-((3 : ℝ) / 5)) ≤ 7682 / 10000 := by
    calc (6 * Real.sin (Real.pi / (2 * 6))) ^ (-((3 : ℝ) / 5))
        ≤ (1552 / 1000 : ℝ) ^ (-((3 : ℝ) / 5)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hs_ge (by norm_num)
      _ ≤ 7682 / 10000 :=
          rpow_neg_div_le_of_pow_ge (p := 3) (q := 5) (by norm_num) (by norm_num) (by omega)
            (by norm_num)
  have hα : ratioU 5 * ((2 / ((5 : ℝ) + 1)) * ∫ s in (0 : ℝ)..(Real.pi / 2),
      (Real.sin s) ^ (-((2 : ℝ) / (5 : ℕ))) *
        ∑ k ∈ Finset.range 6,
          (Real.sin (foldedAngleU k s / ((5 : ℝ) + 1))) ^ (1 + (2 : ℝ) / (5 : ℕ))) ≤
      ((119 / 100) * (7 / 8) * (7682 / 10000)) *
        ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / (5 : ℕ)) (1 / 2) := by
    have hB_pos : 0 < ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / (5 : ℕ)) (1 / 2) :=
      lt_trans (by positivity) (beta_half_sub_inv_gt_four_rpow_mul_pi (n := 5) (by omega))
    have h2_cancel : (4 : ℝ) ^ ((1 : ℝ) / 5) * (2 : ℝ) ^ (-((2 : ℝ) / 5)) = 1 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
      norm_num
    have hcore := core_integral_le_holder (n := 5) (by omega)
    have hr' : ratioU 5 ≤ (4 : ℝ) ^ ((1 : ℝ) / 5) * (119 / 100) * (7 / 8) := by
      rw [hratio5]
      exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3
        (by positivity) (by positivity)
    calc ratioU 5 * ((2 / ((5 : ℝ) + 1)) * ∫ s in (0 : ℝ)..(Real.pi / 2),
          (Real.sin s) ^ (-((2 : ℝ) / (5 : ℕ))) *
            ∑ k ∈ Finset.range 6,
              (Real.sin (foldedAngleU k s / ((5 : ℝ) + 1))) ^ (1 + (2 : ℝ) / (5 : ℕ)))
        ≤ ((4 : ℝ) ^ ((1 : ℝ) / 5) * (119 / 100) * (7 / 8)) *
            (ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / (5 : ℕ)) (1 / 2) *
              (2 : ℝ) ^ (-((2 : ℝ) / (5 : ℕ))) *
              (((5 : ℝ) + 1) * Real.sin (Real.pi / (2 * ((5 : ℝ) + 1)))) ^
                (-(1 - (2 : ℝ) / (5 : ℕ)))) :=
          mul_le_mul hr' hcore (coreIntegralU_nonneg 5) (by positivity)
      _ = ((4 : ℝ) ^ ((1 : ℝ) / 5) * (2 : ℝ) ^ (-((2 : ℝ) / 5))) *
            ((119 / 100) * (7 / 8) *
              (6 * Real.sin (Real.pi / (2 * 6))) ^ (-((3 : ℝ) / 5))) *
            ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / (5 : ℕ)) (1 / 2) := by
          have h6eq : (((5 : ℝ) + 1) * Real.sin (Real.pi / (2 * ((5 : ℝ) + 1)))) ^
              (-(1 - (2 : ℝ) / (5 : ℕ))) =
              (6 * Real.sin (Real.pi / (2 * 6))) ^ (-((3 : ℝ) / 5)) := by
            push_cast
            congr 1
            · congr 1 <;> norm_num
            · norm_num
          rw [h6eq, Nat.cast_ofNat]
          ring
      _ ≤ ((119 / 100) * (7 / 8) * (7682 / 10000)) *
            ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / (5 : ℕ)) (1 / 2) := by
          rw [h2_cancel, one_mul]
          refine mul_le_mul_of_nonneg_right ?_ hB_pos.le
          exact mul_le_mul_of_nonneg_left hs_pow (by norm_num)
  have hb : (44748 : ℝ) / 10000 ≤ ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / (5 : ℕ)) (1 / 2) := by
    have hB := beta_half_sub_inv_ge_pi_add (n := 5) (by omega)
    norm_num at hB
    linarith [Real.pi_gt_d4]
  exact beanInvariant_chebyshevUForm_le_of_bounds (by omega) hr hc1 hα hb (by norm_num)
    (by norm_num)

private lemma beanInvariant_chebyshevUForm_le_scaledBeanForm_four :
    beanInvariant 4 (chebyshevUForm 4) ≤
      beanInvariant 4 (MvPolynomial.map Complex.ofRealHom (scaledBeanForm 4)) := by
  have hr : ratioU 4 ≤ 1468 / 1000 := by
    have h4_eq : ratioU 4 = (10 : ℝ) ^ ((1 : ℝ) / 6) := by
      dsimp only [ratioU]
      norm_num
      have h2 : (2 : ℝ) ^ ((5 : ℝ) / 6) = ((2 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
      have h4_den : (4 : ℝ) ^ ((1 : ℝ) / 3) = ((2 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 6) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        norm_num
      rw [h2, h4_den, ← Real.mul_rpow (by norm_num) (by norm_num),
        ← Real.div_rpow (by norm_num) (by norm_num)]
      norm_num
    rw [h4_eq]
    exact rpow_inv_nat_le_of_pow_ge (k := 6) (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hcore : (2 / ((4 : ℝ) + 1)) * ∫ s in (0 : ℝ)..(Real.pi / 2),
      (Real.sin s) ^ (-((2 : ℝ) / (4 : ℕ))) *
        ∑ k ∈ Finset.range 5,
          (Real.sin (foldedAngleU k s / ((4 : ℝ) + 1))) ^ (1 + (2 : ℝ) / (4 : ℕ)) ≤
      (281 / 500 : ℝ) * ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / (4 : ℕ)) (1 / 2) := by
    have hint_sin : IntervalIntegrable (fun s : ℝ ↦ (Real.sin s) ^ (-((2 : ℝ) / (4 : ℕ))))
        volume 0 (Real.pi / 2) := by
      simpa only [show 2 * ((1 : ℝ) / 4) - 1 = -((2 : ℝ) / (4 : ℕ)) by norm_num,
        show 2 * ((1 : ℝ) / 2) - 1 = (0 : ℝ) by norm_num, Real.rpow_zero, mul_one] using
        Real.intervalIntegrable_sin_rpow_mul_cos_rpow (x := 1 / 4) (y := 1 / 2)
          (by norm_num) (by norm_num)
    have hmono : (∫ s in (0 : ℝ)..(Real.pi / 2),
        (Real.sin s) ^ (-((2 : ℝ) / (4 : ℕ))) *
          ∑ k ∈ Finset.range 5,
            (Real.sin (foldedAngleU k s / ((4 : ℝ) + 1))) ^ (1 + (2 : ℝ) / (4 : ℕ))) ≤
        ∫ s in (0 : ℝ)..(Real.pi / 2), (Real.sin s) ^ (-((2 : ℝ) / (4 : ℕ))) * (281 / 100) := by
      refine intervalIntegral.integral_mono_on (by positivity)
        (hint_sin.mul_continuousOn (continuous_sum_sin_rpow_foldedAngleU 4).continuousOn)
        (hint_sin.mul_const _) fun s hs ↦
        mul_le_mul_of_nonneg_left (sum_sin_rpow_foldedAngleU_four_le hs)
          (Real.rpow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs.1
            (by linarith [hs.2, Real.pi_pos])) _)
    have hbeta := Real.two_mul_integral_sin_rpow (α := (2 : ℝ) / (4 : ℕ)) (by norm_num)
    rw [show (1 - (2 : ℝ) / (4 : ℕ)) / 2 = 1 / 2 - (1 : ℝ) / (4 : ℕ) by norm_num] at hbeta
    calc (2 / ((4 : ℝ) + 1)) * ∫ s in (0 : ℝ)..(Real.pi / 2),
          (Real.sin s) ^ (-((2 : ℝ) / (4 : ℕ))) *
            ∑ k ∈ Finset.range 5,
              (Real.sin (foldedAngleU k s / ((4 : ℝ) + 1))) ^ (1 + (2 : ℝ) / (4 : ℕ))
        ≤ (2 / ((4 : ℝ) + 1)) * ∫ s in (0 : ℝ)..(Real.pi / 2),
            (Real.sin s) ^ (-((2 : ℝ) / (4 : ℕ))) * (281 / 100) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = (2 * ∫ s in (0 : ℝ)..(Real.pi / 2), (Real.sin s) ^ (-((2 : ℝ) / (4 : ℕ)))) *
            ((1 / 5) * (281 / 100)) := by
          rw [intervalIntegral.integral_mul_const]; ring
      _ = (281 / 500 : ℝ) * ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / (4 : ℕ)) (1 / 2) := by
          rw [hbeta]; ring
  have ha : ratioU 4 * ((2 / ((4 : ℝ) + 1)) * ∫ s in (0 : ℝ)..(Real.pi / 2),
      (Real.sin s) ^ (-((2 : ℝ) / (4 : ℕ))) *
        ∑ k ∈ Finset.range 5,
          (Real.sin (foldedAngleU k s / ((4 : ℝ) + 1))) ^ (1 + (2 : ℝ) / (4 : ℕ))) ≤
      ((1468 / 1000) * (281 / 500)) *
        ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / (4 : ℕ)) (1 / 2) := by
    calc ratioU 4 * _
        ≤ (1468 / 1000) * ((281 / 500 : ℝ) *
            ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / (4 : ℕ)) (1 / 2)) :=
          mul_le_mul hr hcore (coreIntegralU_nonneg 4) (by norm_num)
      _ = _ := by ring
  have hb : (5198 : ℝ) / 1000 ≤ ProbabilityTheory.beta (1 / 2 - (1 : ℝ) / (4 : ℕ)) (1 / 2) := by
    rw [show (1 : ℝ) / 2 - (1 : ℝ) / (4 : ℕ) = 1 / 4 by norm_num]
    linarith [beta_quarter_half_gt]
  exact beanInvariant_chebyshevUForm_le_of_bounds (by omega) hr tailIntegralU_four_le ha hb
    (by norm_num) (by norm_num)

/-! ### Section 3: Headline Comparison `Q(U_n) ≤ Q(S_n)` -/

/-- For every integer $n \ge 3$, Bean's invariant of the Chebyshev form of the second kind
satisfies $Q(U_n) \le Q(S_n)$. -/
theorem beanInvariant_chebyshevUForm_le_scaledBeanForm {n : ℕ} (hn : 3 ≤ n) :
    beanInvariant n (chebyshevUForm n) ≤
      beanInvariant n (MvPolynomial.map Complex.ofRealHom (scaledBeanForm n)) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · rw [chebyshevUForm_def 3, Nat.cast_ofNat, beanInvariant_chebyshev_U_three_eq_scaledBeanForm]
  · by_cases h4 : n = 4
    · subst h4; exact beanInvariant_chebyshevUForm_le_scaledBeanForm_four
    · by_cases h5 : n = 5
      · subst h5; exact beanInvariant_chebyshevUForm_le_scaledBeanForm_five
      · by_cases h6 : n = 6
        · subst h6; exact beanInvariant_chebyshevUForm_le_scaledBeanForm_six
        · by_cases h7 : n = 7
          · subst h7; exact beanInvariant_chebyshevUForm_le_scaledBeanForm_seven
          · by_cases h9 : n ≤ 9
            · exact beanInvariant_chebyshevUForm_le_scaledBeanForm_of_eight_to_nine (by omega) h9
            · by_cases h11 : n ≤ 11
              · exact beanInvariant_chebyshevUForm_le_scaledBeanForm_of_ten_to_eleven
                  (by omega) h11
              · exact beanInvariant_chebyshevUForm_le_scaledBeanForm_of_twelve_le (by omega)

end Papers.arxiv_2012_13274
