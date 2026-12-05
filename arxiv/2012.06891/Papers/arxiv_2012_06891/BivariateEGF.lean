module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Reza Rastegar, "Fixed
   points of a random restricted growth sequence", arXiv:2012.06891v1,
   https://arxiv.org/abs/2012.06891. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06891.BlockOGF
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Inverse

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Bivariate Generating Functions and Integral Formula for Fixed Points

This module formalizes the bivariate ordinary and exponential generating function PDEs and the
integral representation of $R(x, y; q)$ (Theorem 1.1 and its $q = 1, 0$ specializations) from
Section 1.1 and Section 2 of Toufik Mansour and Reza Rastegar, *Fixed points of a random
restricted growth sequence* (`arXiv:2012.06891v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_06891.ogfFixedPointsBivariate_pde`,
  `Papers.arxiv_2012_06891.ogfFixedPointsBivariate_pde_mul`:
  partial differential equation for $Q(X, Y; q)$ in `MvPowerSeries (Fin 2) ℂ`.
- `Papers.arxiv_2012_06891.ogfFixedPointsCoeffX_recurrence`,
  `Papers.arxiv_2012_06891.egfFixedPointsComplex_zero_left`,
  `Papers.arxiv_2012_06891.egfFixedPointsComplex_zero_mid`,
  `Papers.arxiv_2012_06891.egfFixedPoints_zero_left`,
  `Papers.arxiv_2012_06891.egfFixedPoints_zero_mid`:
  differential-difference recurrence for $[X^n] Q(X, y; q)$ and initial conditions
  $R(0, y; q) = 1$, $R(x, 0; q) = 1$.
- `Papers.arxiv_2012_06891.hasDerivAt_egfFixedPointsComplex_left`,
  `Papers.arxiv_2012_06891.hasDerivAt_egfFixedPointsComplex_mid`,
  `Papers.arxiv_2012_06891.egfFixedPointsComplex_pde`,
  `Papers.arxiv_2012_06891.hasDerivAt_egfFixedPoints_left`,
  `Papers.arxiv_2012_06891.hasDerivAt_egfFixedPoints_mid`,
  `Papers.arxiv_2012_06891.egfFixedPoints_pde`:
  termwise differentiability and partial differential equation for $R(x, y; q)$ over $\mathbb{C}$
  and $\mathbb{R}$.
- `Papers.arxiv_2012_06891.egfFixedPointsComplex_ofReal_left`,
  `Papers.arxiv_2012_06891.egfFixedPoints_eq_exp_add_integral`,
  `Papers.arxiv_2012_06891.egfFixedPoints_one_right`,
  `Papers.arxiv_2012_06891.integral_mul_exp_exp_sub_one`,
  `Papers.arxiv_2012_06891.egfFixedPoints_zero_right`,
  `Papers.arxiv_2012_06891.egfFixedPoints_zero_right_eq_exp_sub_integral`:
  Theorem 1.1 integral formula for $R(x, y; q)$ and specializations at $q = 1$ and $q = 0$.

## Source correspondence

Source file: `main.tex` (`arXiv:2012.06891v1`):
- Lines 241–247: integral representation of $R(x, y; q)$ (Theorem 1.1) and
  specializations at $q = 1$ and $q = 0$.
- Lines 332–345 (`\eqref{eqA2}`): bivariate OGF partial differential equation for $Q(X, Y; q)$,
  EGF partial differential equation for $R(x, y; q)$, and initial conditions
  $R(0, y; q) = R(x, 0; q) = 1$.
-/

public section

open scoped Nat

namespace Papers.arxiv_2012_06891

open Combinatorics

/-! ### Bivariate OGF Partial Differential Equation -/

private lemma coeff_X0_mul_X1_mul (F : MvPowerSeries (Fin 2) ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X 0 * MvPowerSeries.X 1 * F) =
      if 1 ≤ d 0 ∧ 1 ≤ d 1 then
        MvPowerSeries.coeff (d - (Finsupp.single 0 1 + Finsupp.single 1 1)) F else 0 := by
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hX : (MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ) =
      MvPowerSeries.monomial e 1 := by
    rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul]
  have hle : e ≤ d ↔ 1 ≤ d 0 ∧ 1 ≤ d 1 := by rw [Finsupp.le_def, Fin.forall_fin_two]; simp [e]
  rw [hX, MvPowerSeries.coeff_monomial_mul, one_mul]
  by_cases h1 : e ≤ d
  · simp [h1, hle.1 h1, e]
  · simp [h1, show ¬ (1 ≤ d 0 ∧ 1 ≤ d 1) from fun hc ↦ h1 (hle.2 hc)]

private lemma coeff_inv_one_sub_C_mul_X0_X1 (q : ℂ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (1 - MvPowerSeries.C q * MvPowerSeries.X 0 * MvPowerSeries.X 1)⁻¹ =
      if d 0 = d 1 then q ^ d 0 else 0 := by
  let G : MvPowerSeries (Fin 2) ℂ := fun m ↦ if m 0 = m 1 then q ^ m 0 else 0
  suffices h : (1 - MvPowerSeries.C q * MvPowerSeries.X 0 * MvPowerSeries.X 1)⁻¹ = G by
    rw [h]; rfl
  rw [MvPowerSeries.inv_eq_iff_mul_eq_one (by simp), mul_comm]
  ext m
  rw [show (1 - MvPowerSeries.C q * MvPowerSeries.X 0 * MvPowerSeries.X 1) * G =
      G - MvPowerSeries.C q * (MvPowerSeries.X 0 * MvPowerSeries.X 1 * G) by ring,
    map_sub, MvPowerSeries.coeff_C_mul, coeff_X0_mul_X1_mul, MvPowerSeries.coeff_one]
  have hm0 : m = 0 ↔ m 0 = 0 ∧ m 1 = 0 := by rw [Finsupp.ext_iff, Fin.forall_fin_two]; simp
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have he0 : (m - e) 0 = m 0 - 1 := by simp [e]
  have he1 : (m - e) 1 = m 1 - 1 := by simp [e]
  change (if m 0 = m 1 then q ^ m 0 else 0) - q * (if 1 ≤ m 0 ∧ 1 ≤ m 1 then
    (if (m - e) 0 = (m - e) 1 then q ^ (m - e) 0 else 0) else 0) = if m = 0 then 1 else 0
  rw [he0, he1, if_congr hm0 rfl rfl]
  by_cases hb : 1 ≤ m 0 ∧ 1 ≤ m 1
  · have hn0 : ¬ (m 0 = 0 ∧ m 1 = 0) := by omega
    by_cases heq : m 0 = m 1
    · have hpow : q ^ m 1 = q * q ^ (m 1 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hb.2, pow_succ']
      simp [hb, heq, show m 1 ≠ 0 by omega, hpow]
    · simp [hb, hn0, heq, show m 0 - 1 ≠ m 1 - 1 by omega]
  · by_cases hz : m 0 = 0 ∧ m 1 = 0
    · simp [hz]
    · simp [hb, hz, show m 0 ≠ m 1 by omega]

/-- Partial differential equation for the bivariate ordinary generating function $Q(X, Y; q)$ in
`MvPowerSeries (Fin 2) ℂ`:
$(1 - X Y) Q(X, Y; q) - X Y \partial_Y Q(X, Y; q) = (1 - X Y)(1 - q X Y)^{-1}$. -/
theorem ogfFixedPointsBivariate_pde (q : ℂ) :
    (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) * ogfFixedPointsBivariate q -
      MvPowerSeries.X 0 * MvPowerSeries.X 1 *
        MvPowerSeries.pderiv 1 (ogfFixedPointsBivariate q) =
      (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) *
        (1 - MvPowerSeries.C q * MvPowerSeries.X 0 * MvPowerSeries.X 1)⁻¹ := by
  ext d
  let e : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  rw [sub_mul, one_mul, map_sub, map_sub, sub_mul, one_mul, map_sub,
    coeff_ogfFixedPointsBivariate, ← coeff_ogfFixedPointsBlock, coeff_X0_mul_X1_mul,
    coeff_X0_mul_X1_mul, coeff_X0_mul_X1_mul, coeff_inv_one_sub_C_mul_X0_X1]
  rcases Nat.eq_zero_or_pos (d 1) with hd1 | hd1
  · by_cases hd0 : d 0 = 0 <;> simp [hd1, hd0, ogfFixedPointsBlock_zero, PowerSeries.coeff_one]
  · rcases Nat.eq_zero_or_pos (d 0) with hd0 | hd0
    · simp [hd0, hd1.ne, coeff_ogfFixedPointsBlock_of_lt hd1]
    · have hboth : 1 ≤ d 0 ∧ 1 ≤ d 1 := ⟨hd0, hd1⟩
      simp only [hboth, MvPowerSeries.coeff_pderiv, coeff_inv_one_sub_C_mul_X0_X1]
      have he0 : (d - e) 0 = d 0 - 1 := by simp [e]
      have he1 : (d - e) 1 = d 1 - 1 := by simp [e]
      let d' : Fin 2 →₀ ℕ := d - e + Finsupp.single (1 : Fin 2) 1
      change PowerSeries.coeff (d 0) (ogfFixedPointsBlock (d 1) q) -
          MvPowerSeries.coeff (d - e) (ogfFixedPointsBivariate q) -
          MvPowerSeries.coeff d' (ogfFixedPointsBivariate q) * (((d - e) 1 : ℂ) + 1) = _
      rw [coeff_ogfFixedPointsBivariate, coeff_ogfFixedPointsBivariate,
        ← coeff_ogfFixedPointsBlock, ← coeff_ogfFixedPointsBlock, he0, he1,
        show d' 0 = d 0 - 1 by simp [d', e],
        show d' 1 = d 1 by simp [d', e]; omega,
        show ((d 1 - 1 : ℕ) : ℂ) + 1 = (d 1 : ℂ) by exact_mod_cast Nat.sub_add_cancel hd1]
      obtain ⟨m, hm⟩ : ∃ m : ℕ, d 0 = m + 1 := ⟨d 0 - 1, by omega⟩
      have hlhs : PowerSeries.coeff (d 0) (ogfFixedPointsBlock (d 1) q) -
          PowerSeries.coeff (d 0 - 1) (ogfFixedPointsBlock (d 1 - 1) q) -
          PowerSeries.coeff (d 0 - 1) (ogfFixedPointsBlock (d 1) q) * (d 1 : ℂ) =
          PowerSeries.coeff (d 0)
            ((1 - PowerSeries.C (d 1 : ℂ) * PowerSeries.X) * ogfFixedPointsBlock (d 1) q -
              PowerSeries.X * ogfFixedPointsBlock (d 1 - 1) q) := by
        rw [hm, Nat.add_sub_cancel, sub_mul, one_mul, mul_assoc, map_sub, map_sub,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
        ring
      rw [hlhs, ogfFixedPointsBlock_recurrence hd1 q, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
      by_cases heq : d 0 = d 1
      · have hpow : q ^ d 1 = q ^ (d 1 - 1) * q := by
          conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ]
        simp only [Fin.isValue, heq, ↓reduceIte, mul_one, and_self]; rw [hpow]; ring
      · simp [heq, show d 0 - 1 ≠ d 1 - 1 by omega]

/-- Cleared-denominator partial differential equation for the bivariate ordinary generating
function $Q(X, Y; q)$ in `MvPowerSeries (Fin 2) ℂ`:
$((1 - X Y) Q(X, Y; q) - X Y \partial_Y Q(X, Y; q))(1 - q X Y) = 1 - X Y$. -/
theorem ogfFixedPointsBivariate_pde_mul (q : ℂ) :
    ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) * ogfFixedPointsBivariate q -
        MvPowerSeries.X 0 * MvPowerSeries.X 1 *
          MvPowerSeries.pderiv 1 (ogfFixedPointsBivariate q)) *
      (1 - MvPowerSeries.C q * MvPowerSeries.X 0 * MvPowerSeries.X 1) =
      1 - MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  rw [ogfFixedPointsBivariate_pde q, mul_assoc, mul_comm _⁻¹ _,
    MvPowerSeries.mul_inv_cancel _ (by simp), mul_one]

/-! ### EGF Partial Differential Equation and Integral Representation -/

private lemma hasDerivAt_ogfFixedPointsCoeffX (n : ℕ) (y q : ℂ) :
    HasDerivAt (fun y' ↦ ogfFixedPointsCoeffX n y' q)
      (∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff n (ogfFixedPointsBlock k q) * ((k : ℂ) * y ^ (k - 1))) y :=
  (HasDerivAt.sum fun k (_ : k ∈ Finset.range (n + 1)) ↦
    (hasDerivAt_pow k y).const_mul _).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp [ogfFixedPointsCoeffX_def])

private lemma hasDerivAt_ogfFixedPointsCoeffX_rgs (n : ℕ) (y q : ℂ) :
    HasDerivAt (fun y' ↦ ogfFixedPointsCoeffX n y' q)
      (∑ π : RestrictedGrowthSeq n,
        (π.numBlocks : ℂ) * y ^ (π.numBlocks - 1) * q ^ numFixedPoints π) y :=
  (HasDerivAt.sum fun (π : RestrictedGrowthSeq n) (_ : π ∈ Finset.univ) ↦
    (hasDerivAt_pow π.numBlocks y).mul_const _).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp [ogfFixedPointsCoeffX_eq_sum_rgs])

/-- Differential-difference identity for the $X$-coefficients $[X^n] Q(X, y; q)$:
$[X^{n+1}] Q - y [X^n] Q - y \partial_y [X^n] Q = y (q - 1) (y q)^n$. -/
theorem ogfFixedPointsCoeffX_recurrence (n : ℕ) (y q : ℂ) :
    ogfFixedPointsCoeffX (n + 1) y q - y * ogfFixedPointsCoeffX n y q -
      y * deriv (fun y' ↦ ogfFixedPointsCoeffX n y' q) y = y * (q - 1) * (y * q) ^ n := by
  rw [(hasDerivAt_ogfFixedPointsCoeffX n y q).deriv, ogfFixedPointsCoeffX_def,
    ogfFixedPointsCoeffX_def, Finset.mul_sum, Finset.mul_sum]
  have hy_mul : ∑ k ∈ Finset.range (n + 1),
      y * (PowerSeries.coeff n (ogfFixedPointsBlock k q) * y ^ k) =
      ∑ k ∈ Finset.range (n + 2),
        (if 1 ≤ k then PowerSeries.coeff n (ogfFixedPointsBlock (k - 1) q) else 0) * y ^ k := by
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.le_add_left 1 k, ↓reduceIte, Nat.add_sub_cancel, pow_succ]; ring
  have hdy_mul : ∑ k ∈ Finset.range (n + 1),
      y * (PowerSeries.coeff n (ogfFixedPointsBlock k q) * ((k : ℂ) * y ^ (k - 1))) =
      ∑ k ∈ Finset.range (n + 2),
        (k : ℂ) * PowerSeries.coeff n (ogfFixedPointsBlock k q) * y ^ k := by
    conv_rhs => rw [Finset.sum_range_succ]
    rw [coeff_ogfFixedPointsBlock_of_lt (Nat.lt_succ_self n), mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hyk : y * y ^ (k - 1) = y ^ k := by
        conv_rhs => rw [← Nat.sub_add_cancel hkpos, pow_succ']
      linear_combination (k : ℂ) * PowerSeries.coeff n (ogfFixedPointsBlock k q) * hyk
  rw [hy_mul, hdy_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (n + 2),
      (PowerSeries.coeff (n + 1) (ogfFixedPointsBlock k q) * y ^ k -
        (if 1 ≤ k then PowerSeries.coeff n (ogfFixedPointsBlock (k - 1) q) else 0) * y ^ k -
        (k : ℂ) * PowerSeries.coeff n (ogfFixedPointsBlock k q) * y ^ k) =
      if k = n + 1 then y * (q - 1) * (y * q) ^ n else 0 := fun k _ ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hk1 : 1 ≤ k := hkpos
      simp only [hk1, ↓reduceIte]
      have hlhs : PowerSeries.coeff (n + 1) (ogfFixedPointsBlock k q) -
          PowerSeries.coeff n (ogfFixedPointsBlock (k - 1) q) -
          (k : ℂ) * PowerSeries.coeff n (ogfFixedPointsBlock k q) =
          PowerSeries.coeff (n + 1)
            ((1 - PowerSeries.C (k : ℂ) * PowerSeries.X) * ogfFixedPointsBlock k q -
              PowerSeries.X * ogfFixedPointsBlock (k - 1) q) := by
        rw [sub_mul, one_mul, mul_assoc, map_sub, map_sub, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]; ring
      rw [show PowerSeries.coeff (n + 1) (ogfFixedPointsBlock k q) * y ^ k -
            PowerSeries.coeff n (ogfFixedPointsBlock (k - 1) q) * y ^ k -
            (k : ℂ) * PowerSeries.coeff n (ogfFixedPointsBlock k q) * y ^ k =
          (PowerSeries.coeff (n + 1) (ogfFixedPointsBlock k q) -
            PowerSeries.coeff n (ogfFixedPointsBlock (k - 1) q) -
            (k : ℂ) * PowerSeries.coeff n (ogfFixedPointsBlock k q)) * y ^ k by ring,
        hlhs, ogfFixedPointsBlock_recurrence hkpos q, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
      by_cases hkn : k = n + 1
      · subst hkn; simp only [↓reduceIte, Nat.add_sub_cancel, mul_pow, pow_succ]; ring
      · simp [hkn, Ne.symm hkn]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (n + 2)) (n + 1)]; simp

/-- Initial condition $R(0, y; q) = 1$ over $\mathbb{C}$. -/
@[simp]
theorem egfFixedPointsComplex_zero_left (y q : ℂ) : egfFixedPointsComplex 0 y q = 1 := by
  rw [egfFixedPointsComplex_def, tsum_eq_single 0]
  · simp [ogfFixedPointsCoeffX_eq_sum_rgs, RestrictedGrowthSeq.numBlocks_zero,
      RestrictedGrowthSeq.card_eq_bell]
  · intro n hn; simp [zero_pow hn]

/-- Initial condition $R(x, 0; q) = 1$ over $\mathbb{C}$. -/
@[simp]
theorem egfFixedPointsComplex_zero_mid (x q : ℂ) : egfFixedPointsComplex x 0 q = 1 := by
  rw [egfFixedPointsComplex_def, tsum_eq_single 0]
  · simp [ogfFixedPointsCoeffX_eq_sum_rgs, RestrictedGrowthSeq.numBlocks_zero,
      RestrictedGrowthSeq.card_eq_bell]
  · intro n hn
    have h0 : ogfFixedPointsCoeffX n 0 q = 0 := by
      rw [ogfFixedPointsCoeffX_eq_sum_rgs]
      exact Finset.sum_eq_zero fun π _ ↦ by
        simp [zero_pow (π.numBlocks_pos_iff.2 (Nat.pos_of_ne_zero hn)).ne']
    simp [h0]

/-- Initial condition $R(0, y; q) = 1$ over $\mathbb{R}$. -/
@[simp]
theorem egfFixedPoints_zero_left (y q : ℝ) : egfFixedPoints 0 y q = 1 := by
  have hc := egfFixedPointsComplex_ofReal 0 y q
  simp only [Complex.ofReal_zero, egfFixedPointsComplex_zero_left] at hc
  exact Complex.ofReal_injective hc.symm

/-- Initial condition $R(x, 0; q) = 1$ over $\mathbb{R}$. -/
@[simp]
theorem egfFixedPoints_zero_mid (x q : ℝ) : egfFixedPoints x 0 q = 1 := by
  have hc := egfFixedPointsComplex_ofReal x 0 q
  simp only [Complex.ofReal_zero, egfFixedPointsComplex_zero_mid] at hc
  exact Complex.ofReal_injective hc.symm

private noncomputable def egfTermDX (n : ℕ) (x y q : ℂ) : ℂ :=
  if n = 0 then 0 else ogfFixedPointsCoeffX n y q * (x ^ (n - 1) / ((n - 1)! : ℂ))

private noncomputable def egfTermDY (n : ℕ) (x y q : ℂ) : ℂ :=
  deriv (fun y' ↦ ogfFixedPointsCoeffX n y' q) y * (x ^ n / (n ! : ℂ))

private lemma norm_egfTermDX_DY_le {x y q : ℂ} {B Mq : ℝ} (hB1 : 1 ≤ B) (hMq1 : 1 ≤ Mq)
    (hxB : ‖x‖ ≤ B) (hyB : ‖y‖ ≤ B) (hqM : ‖q‖ ≤ Mq) (n : ℕ) :
    ‖egfTermDX n x y q‖ ≤ (n.bell : ℝ) * (2 * B ^ 2 * Mq) ^ n / (n ! : ℝ) ∧
      ‖egfTermDY n x y q‖ ≤ (n.bell : ℝ) * (2 * B ^ 2 * Mq) ^ n / (n ! : ℝ) := by
  have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self.le
  refine ⟨?_, ?_⟩
  · rcases n with _ | m
    · simp [egfTermDX]
    · simp only [egfTermDX, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, norm_mul, norm_div,
        norm_pow, Complex.norm_natCast, ogfFixedPointsCoeffX_eq_sum_rgs]
      have hc : ‖∑ π : RestrictedGrowthSeq (m + 1), y ^ π.numBlocks * q ^ numFixedPoints π‖ ≤
          ((m + 1).bell : ℝ) * (B * Mq) ^ (m + 1) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (B * Mq) ^ (m + 1))
          fun π _ ↦ ?_).trans ?_)
        · rw [norm_mul, norm_pow, norm_pow, mul_pow]
          exact mul_le_mul
            ((pow_le_pow_left₀ (norm_nonneg _) hyB _).trans
              (pow_le_pow_right₀ hB1 π.numBlocks_le))
            ((pow_le_pow_left₀ (norm_nonneg _) hqM _).trans
              (pow_le_pow_right₀ hMq1 (numFixedPoints_le π))) (by positivity) (by positivity)
        · rw [Finset.sum_const, Finset.card_univ, RestrictedGrowthSeq.card_eq_bell, nsmul_eq_mul]
      have hx_le : ‖x‖ ^ m / (m ! : ℝ) ≤ (2 * B) ^ (m + 1) / ((m + 1)! : ℝ) := by
        have hfac : ((m + 1)! : ℝ) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := by
          exact_mod_cast Nat.factorial_succ m
        have hxm : ‖x‖ ^ m ≤ B ^ (m + 1) :=
          (pow_le_pow_left₀ (norm_nonneg _) hxB m).trans (pow_le_pow_right₀ hB1 (Nat.le_succ m))
        rw [hfac, mul_pow, ← div_div, div_le_div_iff_of_pos_right (by positivity)]
        calc ‖x‖ ^ m ≤ 1 * B ^ (m + 1) := by linarith
          _ ≤ ((2 : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * B ^ (m + 1) :=
              mul_le_mul_of_nonneg_right ((one_le_div (by positivity)).2 hn2) (by positivity)
          _ = (2 : ℝ) ^ (m + 1) * B ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by ring
      calc ‖∑ π : RestrictedGrowthSeq (m + 1), y ^ π.numBlocks * q ^ numFixedPoints π‖ *
            (‖x‖ ^ m / (m ! : ℝ))
          ≤ (((m + 1).bell : ℝ) * (B * Mq) ^ (m + 1)) *
              ((2 * B) ^ (m + 1) / ((m + 1)! : ℝ)) :=
            mul_le_mul hc hx_le (by positivity) (by positivity)
        _ = ((m + 1).bell : ℝ) * (2 * B ^ 2 * Mq) ^ (m + 1) / ((m + 1)! : ℝ) := by
            rw [mul_pow, mul_pow]; ring
  · dsimp [egfTermDY]
    rw [(hasDerivAt_ogfFixedPointsCoeffX_rgs n y q).deriv, norm_mul, norm_div, norm_pow,
      Complex.norm_natCast]
    have hc : ‖∑ π : RestrictedGrowthSeq n,
        (π.numBlocks : ℂ) * y ^ (π.numBlocks - 1) * q ^ numFixedPoints π‖ ≤
        (n.bell : ℝ) * (2 * B * Mq) ^ n := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (2 * B * Mq) ^ n)
        fun π _ ↦ ?_).trans ?_)
      · rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow, mul_pow, mul_pow]
        exact mul_le_mul (mul_le_mul ((Nat.cast_le.2 π.numBlocks_le).trans hn2)
          ((pow_le_pow_left₀ (norm_nonneg _) hyB _).trans
            (pow_le_pow_right₀ hB1 ((Nat.sub_le _ _).trans π.numBlocks_le)))
          (by positivity) (by positivity))
          ((pow_le_pow_left₀ (norm_nonneg _) hqM _).trans
            (pow_le_pow_right₀ hMq1 (numFixedPoints_le π))) (by positivity) (by positivity)
      · rw [Finset.sum_const, Finset.card_univ, RestrictedGrowthSeq.card_eq_bell, nsmul_eq_mul]
    calc ‖∑ π : RestrictedGrowthSeq n,
          (π.numBlocks : ℂ) * y ^ (π.numBlocks - 1) * q ^ numFixedPoints π‖ *
            (‖x‖ ^ n / (n ! : ℝ))
        ≤ ((n.bell : ℝ) * (2 * B * Mq) ^ n) * (B ^ n / (n ! : ℝ)) :=
          mul_le_mul hc (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hxB n)
            (by positivity)) (by positivity) (by positivity)
      _ = (n.bell : ℝ) * (2 * B ^ 2 * Mq) ^ n / (n ! : ℝ) := by rw [mul_pow, mul_pow]; ring

private lemma summable_egfTermDX_shift (x y q : ℂ) :
    Summable fun n : ℕ ↦ ogfFixedPointsCoeffX (n + 1) y q * (x ^ n / (n ! : ℂ)) :=
  (summable_nat_add_iff (f := fun n ↦ egfTermDX n x y q) 1).2 <|
    Summable.of_norm_bounded (summable_bell_mul_pow_div_factorial
      (2 * max 1 (max ‖x‖ ‖y‖) ^ 2 * max 1 ‖q‖)) fun n ↦
      (norm_egfTermDX_DY_le (le_max_left _ _) (le_max_left _ _)
        ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _) n).1

private lemma summable_egfTermDY (x y q : ℂ) :
    Summable fun n : ℕ ↦ deriv (fun y' ↦ ogfFixedPointsCoeffX n y' q) y * (x ^ n / (n ! : ℂ)) :=
  Summable.of_norm_bounded (summable_bell_mul_pow_div_factorial
    (2 * max 1 (max ‖x‖ ‖y‖) ^ 2 * max 1 ‖q‖)) fun n ↦
    (norm_egfTermDX_DY_le (le_max_left _ _) (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) (le_max_right _ _) n).2

private lemma hasFDerivAt_egfFixedPointsComplex (x₀ y₀ q : ℂ) :
    HasFDerivAt (fun p : ℂ × ℂ ↦ egfFixedPointsComplex p.1 p.2 q)
      ((∑' n : ℕ, ogfFixedPointsCoeffX (n + 1) y₀ q * (x₀ ^ n / (n ! : ℂ))) •
          ContinuousLinearMap.fst ℂ ℂ ℂ +
        (∑' n : ℕ, deriv (fun y' ↦ ogfFixedPointsCoeffX n y' q) y₀ * (x₀ ^ n / (n ! : ℂ))) •
          ContinuousLinearMap.snd ℂ ℂ ℂ) (x₀, y₀) := by
  let R : ℝ := max ‖x₀‖ ‖y₀‖ + 1
  let B : ℝ := max 1 R; let Mq : ℝ := max 1 ‖q‖
  let g : ℕ → ℂ × ℂ → ℂ := fun n p ↦ ogfFixedPointsCoeffX n p.2 q * (p.1 ^ n / (n ! : ℂ))
  let g' : ℕ → ℂ × ℂ → (ℂ × ℂ →L[ℂ] ℂ) := fun n p ↦
    egfTermDX n p.1 p.2 q • ContinuousLinearMap.fst ℂ ℂ ℂ +
      egfTermDY n p.1 p.2 q • ContinuousLinearMap.snd ℂ ℂ ℂ
  let u : ℕ → ℝ := fun n ↦ 2 * ((n.bell : ℝ) * (2 * B ^ 2 * Mq) ^ n / (n ! : ℝ))
  have hu : Summable u := (summable_bell_mul_pow_div_factorial (2 * B ^ 2 * Mq)).mul_left 2
  have hp₀ : (x₀, y₀) ∈ Metric.ball (0 : ℂ × ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]; dsimp [R]; linarith
  have hg_deriv : ∀ n : ℕ, ∀ p ∈ Metric.ball (0 : ℂ × ℂ) R, HasFDerivAt (g n) (g' n p) p := by
    intro n p _
    have h1 : HasFDerivAt (fun r : ℂ × ℂ ↦ ogfFixedPointsCoeffX n r.2 q)
        (deriv (fun y' ↦ ogfFixedPointsCoeffX n y' q) p.2 •
          ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
      rw [(hasDerivAt_ogfFixedPointsCoeffX n p.2 q).deriv]
      exact (hasDerivAt_ogfFixedPointsCoeffX n p.2 q).comp_hasFDerivAt p
        (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
    have h2 : HasFDerivAt (fun r : ℂ × ℂ ↦ r.1 ^ n / (n ! : ℂ))
        ((if n = 0 then (0 : ℂ) else p.1 ^ (n - 1) / ((n - 1)! : ℂ)) •
          ContinuousLinearMap.fst ℂ ℂ ℂ) p := by
      rcases n with _ | m
      · simpa using hasFDerivAt_const (1 : ℂ) p
      · have hd : HasDerivAt (fun z : ℂ ↦ z ^ (m + 1) / ((m + 1)! : ℂ))
            (p.1 ^ m / (m ! : ℂ)) p.1 := by
          convert (hasDerivAt_pow (m + 1) p.1).div_const ((m + 1)! : ℂ) using 1
          rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
            mul_div_mul_left _ _ (by exact_mod_cast Nat.succ_ne_zero m)]
        convert hd.comp_hasFDerivAt p (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt using 1
        · rfl
        · simp
    refine (h1.mul h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [g', egfTermDX, egfTermDY, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    split_ifs with hn0
    · simp [hn0]
    · ring
  have hg_bound : ∀ n : ℕ, ∀ p ∈ Metric.ball (0 : ℂ × ℂ) R, ‖g' n p‖ ≤ u n := fun n p hp ↦ by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hp
    obtain ⟨hdx, hdy⟩ := norm_egfTermDX_DY_le (le_max_left 1 R) (le_max_left 1 ‖q‖)
      ((le_max_left _ _).trans (hp.le.trans (le_max_right 1 R)))
      ((le_max_right _ _).trans (hp.le.trans (le_max_right 1 R))) (le_max_right 1 ‖q‖) n
    refine ContinuousLinearMap.opNorm_le_bound _ (by dsimp [u]; positivity) fun v ↦ ?_
    simp only [g', add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    calc ‖egfTermDX n p.1 p.2 q * v.1 + egfTermDY n p.1 p.2 q * v.2‖
        ≤ ‖egfTermDX n p.1 p.2 q‖ * ‖v.1‖ + ‖egfTermDY n p.1 p.2 q‖ * ‖v.2‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ ‖egfTermDX n p.1 p.2 q‖ * ‖v‖ + ‖egfTermDY n p.1 p.2 q‖ * ‖v‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _))
      _ ≤ u n * ‖v‖ := by dsimp [u]; nlinarith [norm_nonneg v]
  have hfderiv := hasFDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ × ℂ) R).isPreconnected hg_deriv hg_bound hp₀
    (summable_egfFixedPointsComplex x₀ y₀ q) hp₀
  have hsum_fderiv : Summable fun n : ℕ ↦ g' n (x₀, y₀) :=
    Summable.of_norm_bounded hu fun n ↦ hg_bound n (x₀, y₀) hp₀
  have hdx_sum : Summable fun n : ℕ ↦ egfTermDX n x₀ y₀ q :=
    (summable_nat_add_iff 1).1 (summable_egfTermDX_shift x₀ y₀ q)
  have hdy_sum : Summable fun n : ℕ ↦ egfTermDY n x₀ y₀ q := summable_egfTermDY x₀ y₀ q
  refine (hfderiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
    simp [egfFixedPointsComplex_def, g])).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have heval := (ContinuousLinearMap.apply ℂ ℂ v).map_tsum hsum_fderiv
  simp only [ContinuousLinearMap.apply_apply, g', add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at heval ⊢
  rw [heval, (hdx_sum.mul_right v.1).tsum_add (hdy_sum.mul_right v.2), tsum_mul_right,
    tsum_mul_right, ← hdx_sum.sum_add_tsum_nat_add 1]
  simp [egfTermDX, egfTermDY]

/-- Termwise derivative of `egfFixedPointsComplex` with respect to `x`. -/
theorem hasDerivAt_egfFixedPointsComplex_left (x y q : ℂ) :
    HasDerivAt (fun x' ↦ egfFixedPointsComplex x' y q)
      (∑' n : ℕ, ogfFixedPointsCoeffX (n + 1) y q * (x ^ n / (n ! : ℂ))) x := by
  convert (hasFDerivAt_egfFixedPointsComplex x y q).comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)) using 1
  · rfl
  · simp

/-- Termwise derivative of `egfFixedPointsComplex` with respect to `y`. -/
theorem hasDerivAt_egfFixedPointsComplex_mid (x y q : ℂ) :
    HasDerivAt (fun y' ↦ egfFixedPointsComplex x y' q)
      (∑' n : ℕ, deriv (fun y' ↦ ogfFixedPointsCoeffX n y' q) y * (x ^ n / (n ! : ℂ))) y := by
  convert (hasFDerivAt_egfFixedPointsComplex x y q).comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)) using 1
  · rfl
  · simp

/-- Complex exponential generating function partial differential equation:
$\partial_x R(x, y; q) - y R(x, y; q) - y \partial_y R(x, y; q) = y (q - 1) e^{x y q}$. -/
theorem egfFixedPointsComplex_pde (x y q : ℂ) :
    deriv (fun x' ↦ egfFixedPointsComplex x' y q) x - y * egfFixedPointsComplex x y q -
      y * deriv (fun y' ↦ egfFixedPointsComplex x y' q) y =
      y * (q - 1) * Complex.exp (x * y * q) := by
  rw [(hasDerivAt_egfFixedPointsComplex_left x y q).deriv,
    (hasDerivAt_egfFixedPointsComplex_mid x y q).deriv, egfFixedPointsComplex_def]
  have hs1 := summable_egfTermDX_shift x y q
  have hs2 := (summable_egfFixedPointsComplex x y q).mul_left y
  have hs3 := (summable_egfTermDY x y q).mul_left y
  rw [← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_sub hs2, ← (hs1.sub hs2).tsum_sub hs3,
    tsum_congr (g := fun n ↦ y * (q - 1) * ((x * y * q) ^ n / (n ! : ℂ))) fun n ↦ by
      rw [show ogfFixedPointsCoeffX (n + 1) y q * (x ^ n / (n ! : ℂ)) -
            y * (ogfFixedPointsCoeffX n y q * (x ^ n / (n ! : ℂ))) -
            y * (deriv (fun y' ↦ ogfFixedPointsCoeffX n y' q) y * (x ^ n / (n ! : ℂ))) =
          (ogfFixedPointsCoeffX (n + 1) y q - y * ogfFixedPointsCoeffX n y q -
            y * deriv (fun y' ↦ ogfFixedPointsCoeffX n y' q) y) * (x ^ n / (n ! : ℂ)) by ring,
        ogfFixedPointsCoeffX_recurrence n y q, mul_pow, mul_pow]; ring,
    tsum_mul_left, Complex.exp_eq_exp_ℂ,
    (NormedSpace.expSeries_div_hasSum_exp (x * y * q)).tsum_eq]

/-- Termwise differentiability of `egfFixedPoints` with respect to `x` over $\mathbb{R}$. -/
theorem hasDerivAt_egfFixedPoints_left (x y q : ℝ) :
    HasDerivAt (fun x' ↦ egfFixedPoints x' y q)
      (∑' n : ℕ, (∑ π : RestrictedGrowthSeq (n + 1), y ^ π.numBlocks * q ^ numFixedPoints π) *
        (x ^ n / (n ! : ℝ))) x := by
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_egfFixedPointsComplex_left (x : ℂ) (y : ℂ) (q : ℂ)).comp_ofReal
  have hfn : (fun x' : ℝ ↦ (egfFixedPointsComplex (x' : ℂ) (y : ℂ) (q : ℂ)).re) =
      fun x' ↦ egfFixedPoints x' y q := funext fun x' ↦ by
    rw [egfFixedPointsComplex_ofReal, Complex.ofReal_re]
  have hval : (∑' n : ℕ, ogfFixedPointsCoeffX (n + 1) (y : ℂ) (q : ℂ) *
      ((x : ℂ) ^ n / (n ! : ℂ))).re = ∑' n : ℕ,
      (∑ π : RestrictedGrowthSeq (n + 1), y ^ π.numBlocks * q ^ numFixedPoints π) *
        (x ^ n / (n ! : ℝ)) := by
    rw [Complex.re_tsum (summable_egfTermDX_shift (x : ℂ) (y : ℂ) (q : ℂ))]
    exact tsum_congr fun n ↦ by rw [ogfFixedPointsCoeffX_eq_sum_rgs]; norm_cast
  rw [Complex.reCLM_apply] at hc
  change HasDerivAt (fun x' : ℝ ↦ (egfFixedPointsComplex (x' : ℂ) (y : ℂ) (q : ℂ)).re) _ x at hc
  rwa [hfn, hval] at hc

/-- Termwise differentiability of `egfFixedPoints` with respect to `y` over $\mathbb{R}$. -/
theorem hasDerivAt_egfFixedPoints_mid (x y q : ℝ) :
    HasDerivAt (fun y' ↦ egfFixedPoints x y' q)
      (∑' n : ℕ, (∑ π : RestrictedGrowthSeq n,
        (π.numBlocks : ℝ) * y ^ (π.numBlocks - 1) * q ^ numFixedPoints π) *
          (x ^ n / (n ! : ℝ))) y := by
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_egfFixedPointsComplex_mid (x : ℂ) (y : ℂ) (q : ℂ)).comp_ofReal
  have hfn : (fun y' : ℝ ↦ (egfFixedPointsComplex (x : ℂ) (y' : ℂ) (q : ℂ)).re) =
      fun y' ↦ egfFixedPoints x y' q := funext fun y' ↦ by
    rw [egfFixedPointsComplex_ofReal, Complex.ofReal_re]
  have hval : (∑' n : ℕ, deriv (fun y' ↦ ogfFixedPointsCoeffX n y' (q : ℂ)) (y : ℂ) *
      ((x : ℂ) ^ n / (n ! : ℂ))).re = ∑' n : ℕ,
      (∑ π : RestrictedGrowthSeq n,
        (π.numBlocks : ℝ) * y ^ (π.numBlocks - 1) * q ^ numFixedPoints π) *
          (x ^ n / (n ! : ℝ)) := by
    rw [Complex.re_tsum (summable_egfTermDY (x : ℂ) (y : ℂ) (q : ℂ))]
    exact tsum_congr fun n ↦ by rw [(hasDerivAt_ogfFixedPointsCoeffX_rgs n _ _).deriv]; norm_cast
  rw [Complex.reCLM_apply] at hc
  change HasDerivAt (fun y' : ℝ ↦ (egfFixedPointsComplex (x : ℂ) (y' : ℂ) (q : ℂ)).re) _ y at hc
  rwa [hfn, hval] at hc

/-- Real exponential generating function partial differential equation:
$\partial_x R(x, y; q) - y R(x, y; q) - y \partial_y R(x, y; q) = y (q - 1) e^{x y q}$. -/
theorem egfFixedPoints_pde (x y q : ℝ) :
    deriv (fun x' ↦ egfFixedPoints x' y q) x - y * egfFixedPoints x y q -
      y * deriv (fun y' ↦ egfFixedPoints x y' q) y = y * (q - 1) * Real.exp (x * y * q) := by
  have hc := congrArg Complex.re (egfFixedPointsComplex_pde (x : ℂ) (y : ℂ) (q : ℂ))
  have hdx : (deriv (fun x' ↦ egfFixedPointsComplex x' (y : ℂ) (q : ℂ)) (x : ℂ)).re =
      deriv (fun x' ↦ egfFixedPoints x' y q) x := by
    rw [(hasDerivAt_egfFixedPointsComplex_left (x : ℂ) (y : ℂ) (q : ℂ)).deriv,
      (hasDerivAt_egfFixedPoints_left x y q).deriv,
      Complex.re_tsum (summable_egfTermDX_shift (x : ℂ) (y : ℂ) (q : ℂ))]
    exact tsum_congr fun n ↦ by rw [ogfFixedPointsCoeffX_eq_sum_rgs]; norm_cast
  have hdy : (deriv (fun y' ↦ egfFixedPointsComplex (x : ℂ) y' (q : ℂ)) (y : ℂ)).re =
      deriv (fun y' ↦ egfFixedPoints x y' q) y := by
    rw [(hasDerivAt_egfFixedPointsComplex_mid (x : ℂ) (y : ℂ) (q : ℂ)).deriv,
      (hasDerivAt_egfFixedPoints_mid x y q).deriv,
      Complex.re_tsum (summable_egfTermDY (x : ℂ) (y : ℂ) (q : ℂ))]
    exact tsum_congr fun n ↦ by rw [(hasDerivAt_ogfFixedPointsCoeffX_rgs n _ _).deriv]; norm_cast
  have hrhs : ((y : ℂ) * ((q : ℂ) - 1) * Complex.exp ((x : ℂ) * (y : ℂ) * (q : ℂ))).re =
      y * (q - 1) * Real.exp (x * y * q) := by
    rw [show (y : ℂ) * ((q : ℂ) - 1) * Complex.exp ((x : ℂ) * (y : ℂ) * (q : ℂ)) =
      ((y * (q - 1) * Real.exp (x * y * q) : ℝ) : ℂ) by push_cast [Complex.ofReal_exp]; rfl,
      Complex.ofReal_re]
  rw [hrhs] at hc
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, egfFixedPointsComplex_ofReal, hdx, hdy] at hc
  exact hc

/-- Integral formula for the complex bivariate exponential generating function $R(x, y; q)$
evaluated at real $x \in \mathbb{R}$ and complex $y, q \in \mathbb{C}$. -/
theorem egfFixedPointsComplex_ofReal_left (x : ℝ) (y q : ℂ) :
    egfFixedPointsComplex (x : ℂ) y q =
      Complex.exp (y * (Complex.exp x - 1)) +
        ∫ t in (0 : ℝ)..x,
          (q - 1) * y *
            Complex.exp ((x - t : ℝ) + (1 + q * t) * y * Complex.exp (x - t : ℝ) - y) := by
  let Y : ℝ → ℂ := fun t ↦ y * Complex.exp (x - t : ℝ)
  let Φ : ℝ → ℂ := fun t ↦ Complex.exp (Y t - y) * egfFixedPointsComplex (t : ℂ) (Y t) q
  let ψ : ℝ → ℂ := fun t ↦
    (q - 1) * y * Complex.exp ((x - t : ℝ) + (1 + q * t) * y * Complex.exp (x - t : ℝ) - y)
  have hY : ∀ t : ℝ, HasDerivAt Y (-Y t) t := fun t ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ ((x - s : ℝ) : ℂ)) (-1 : ℂ) t := by
      simpa using ((hasDerivAt_const t x).sub (hasDerivAt_id t)).ofReal_comp
    convert hs.cexp.const_mul y using 1; dsimp [Y]; ring
  have hΦ : ∀ t ∈ Set.uIcc 0 x, HasDerivAt Φ (ψ t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Y s - y))
        ((-Y t) * Complex.exp (Y t - y)) t := by
      simpa [mul_comm] using ((hY t).sub_const y).cexp
    have ht_c : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h2 : HasDerivAt (fun s : ℝ ↦ egfFixedPointsComplex (s : ℂ) (Y s) q)
        (deriv (fun x' ↦ egfFixedPointsComplex x' (Y t) q) (t : ℂ) -
          Y t * deriv (fun y' ↦ egfFixedPointsComplex (t : ℂ) y' q) (Y t)) t := by
      convert HasFDerivAt.comp_hasDerivAt t
        ((hasFDerivAt_egfFixedPointsComplex (t : ℂ) (Y t) q).restrictScalars ℝ)
        (ht_c.prodMk (hY t)) using 1
      · rfl
      · simp only [ContinuousLinearMap.coe_restrictScalars', add_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
          (hasDerivAt_egfFixedPointsComplex_left (t : ℂ) (Y t) q).deriv,
          (hasDerivAt_egfFixedPointsComplex_mid (t : ℂ) (Y t) q).deriv]
        ring
    convert h1.mul h2 using 1
    rw [show (-Y t) * Complex.exp (Y t - y) * egfFixedPointsComplex (t : ℂ) (Y t) q +
          Complex.exp (Y t - y) * (deriv (fun x' ↦ egfFixedPointsComplex x' (Y t) q) (t : ℂ) -
            Y t * deriv (fun y' ↦ egfFixedPointsComplex (t : ℂ) y' q) (Y t)) =
        Complex.exp (Y t - y) * (deriv (fun x' ↦ egfFixedPointsComplex x' (Y t) q) (t : ℂ) -
          Y t * egfFixedPointsComplex (t : ℂ) (Y t) q -
          Y t * deriv (fun y' ↦ egfFixedPointsComplex (t : ℂ) y' q) (Y t)) by ring,
      egfFixedPointsComplex_pde (t : ℂ) (Y t) q]
    dsimp [ψ, Y]
    rw [show ((x - t : ℝ) : ℂ) + (1 + q * t) * y * Complex.exp (x - t : ℝ) - y =
      (y * Complex.exp (x - t : ℝ) - y) +
        ((x - t : ℝ) + (t : ℂ) * (y * Complex.exp (x - t : ℝ)) * q)
      by ring, Complex.exp_add, Complex.exp_add]; ring
  have hcont : Continuous ψ := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ (hcont.intervalIntegrable 0 x)
  rw [show Φ x = egfFixedPointsComplex (x : ℂ) y q by dsimp [Φ, Y]; simp,
    show Φ 0 = Complex.exp (y * (Complex.exp x - 1)) by dsimp [Φ, Y]; simp [mul_sub]] at hint
  linear_combination -hint

/-- Integral formula for the real bivariate exponential generating function $R(x, y; q)$:
$R(x, y; q) = e^{y(e^x - 1)} + \int_0^x (q - 1) y e^{x - t + (1 + q t) y e^{x - t} - y} \, dt$. -/
theorem egfFixedPoints_eq_exp_add_integral (x y q : ℝ) :
    egfFixedPoints x y q =
      Real.exp (y * (Real.exp x - 1)) +
        ∫ t in (0 : ℝ)..x,
          (q - 1) * y * Real.exp (x - t + (1 + q * t) * y * Real.exp (x - t) - y) := by
  have hc := congrArg Complex.re (egfFixedPointsComplex_ofReal_left x (y : ℂ) (q : ℂ))
  rw [egfFixedPointsComplex_ofReal, Complex.ofReal_re, Complex.add_re] at hc
  have hcont : Continuous fun t : ℝ ↦ ((q : ℂ) - 1) * (y : ℂ) *
      Complex.exp ((x - t : ℝ) + (1 + (q : ℂ) * t) * (y : ℂ) *
        Complex.exp (x - t : ℝ) - (y : ℂ)) := by fun_prop
  have hint_re : Complex.reCLM (∫ t in (0 : ℝ)..x, ((q : ℂ) - 1) * (y : ℂ) *
      Complex.exp ((x - t : ℝ) + (1 + (q : ℂ) * t) * (y : ℂ) *
        Complex.exp (x - t : ℝ) - (y : ℂ))) =
      ∫ t in (0 : ℝ)..x,
        (q - 1) * y * Real.exp (x - t + (1 + q * t) * y * Real.exp (x - t) - y) := by
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
      (hcont.intervalIntegrable 0 x)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change (((q : ℂ) - 1) * (y : ℂ) * Complex.exp ((x - t : ℝ) +
      (1 + (q : ℂ) * t) * (y : ℂ) * Complex.exp (x - t : ℝ) - (y : ℂ))).re = _
    rw [show ((q : ℂ) - 1) * (y : ℂ) * Complex.exp ((x - t : ℝ) +
        (1 + (q : ℂ) * t) * (y : ℂ) * Complex.exp (x - t : ℝ) - (y : ℂ)) =
      (((q - 1) * y * Real.exp (x - t + (1 + q * t) * y * Real.exp (x - t) - y) : ℝ) : ℂ) by
        push_cast [Complex.ofReal_exp]; rfl, Complex.ofReal_re]
  have hexp_re : (Complex.exp ((y : ℂ) * (Complex.exp (x : ℂ) - 1))).re =
      Real.exp (y * (Real.exp x - 1)) := by
    rw [show Complex.exp ((y : ℂ) * (Complex.exp (x : ℂ) - 1)) =
      ((Real.exp (y * (Real.exp x - 1)) : ℝ) : ℂ) by push_cast [Complex.ofReal_exp]; rfl,
      Complex.ofReal_re]
  rw [hexp_re] at hc; exact hc.trans (congrArg (Real.exp (y * (Real.exp x - 1)) + ·) hint_re)

/-! ### Specializations at $q = 1$ and $q = 0$ -/

/-- At $q = 1$, $R(x, y; 1) = e^{y(e^x - 1)}$, recovering the bivariate exponential generating
function of the Stirling numbers of the second kind. -/
theorem egfFixedPoints_one_right (x y : ℝ) :
    egfFixedPoints x y 1 = Real.exp (y * (Real.exp x - 1)) := by
  rw [egfFixedPoints_eq_exp_add_integral]; simp

/-- Definite integral $\int_0^x y e^{y(e^t - 1) + t} \, dt = e^{y(e^x - 1)} - 1$. -/
theorem integral_mul_exp_exp_sub_one (x y : ℝ) :
    (∫ t in (0 : ℝ)..x, y * Real.exp (y * (Real.exp t - 1) + t)) =
      Real.exp (y * (Real.exp x - 1)) - 1 := by
  have hd : ∀ t ∈ Set.uIcc 0 x, HasDerivAt (fun s : ℝ ↦ Real.exp (y * (Real.exp s - 1)))
      (y * Real.exp (y * (Real.exp t - 1) + t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ y * (Real.exp s - 1)) (y * Real.exp t) t := by
      simpa using ((Real.hasDerivAt_exp t).sub_const 1).const_mul y
    convert h1.exp using 1; rw [Real.exp_add]; ring
  have hcont : Continuous fun t : ℝ ↦ y * Real.exp (y * (Real.exp t - 1) + t) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 x)]; simp

/-- At $q = 0$, $R(x, y; 0) = 1$, matching the combinatorial fact that only the empty restricted
growth sequence has zero fixed points. -/
@[simp]
theorem egfFixedPoints_zero_right (x y : ℝ) : egfFixedPoints x y 0 = 1 := by
  rw [egfFixedPoints_eq_tsum_rgs, tsum_eq_single 0]
  · simp [RestrictedGrowthSeq.numBlocks_zero, RestrictedGrowthSeq.card_eq_bell]
  · intro n hn
    have h0 : (∑ π : RestrictedGrowthSeq n, y ^ π.numBlocks * (0 : ℝ) ^ numFixedPoints π) = 0 :=
      Finset.sum_eq_zero fun π _ ↦ by
        have := one_le_numFixedPoints (Nat.pos_of_ne_zero hn) π
        simp [zero_pow (show numFixedPoints π ≠ 0 by omega)]
    simp [h0]

/-- Analytic derivation of $R(x, y; 0) = 1$ from the integral representation via
$e^{y(e^x - 1)} - \int_0^x y e^{y(e^t - 1) + t} \, dt = 1$. -/
theorem egfFixedPoints_zero_right_eq_exp_sub_integral (x y : ℝ) :
    egfFixedPoints x y 0 =
      Real.exp (y * (Real.exp x - 1)) -
        ∫ t in (0 : ℝ)..x, y * Real.exp (y * (Real.exp t - 1) + t) := by
  rw [egfFixedPoints_zero_right, integral_mul_exp_exp_sub_one]; ring

end Papers.arxiv_2012_06891
