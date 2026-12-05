module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Levent Kargın, Ayhan Dil, Mümün Can,
   "Formulas for sums of powers of integers and their reciprocals", arXiv:2006.01132 (v1),
   https://arxiv.org/abs/2006.01132. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.NumberTheory.BernoulliPolynomial.NegativeOrder
public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Harmonic.Defs

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Generalized Harmonic Numbers, Generating Functions, and Poly-Bernoulli Identities

This module formalizes rational and real generalized harmonic numbers $H_n^{(p)}$, their formal
and analytic generating series in terms of polylogarithms $\mathrm{Li}_p$, the Stirling-number
inversion formula expressing $H_{n+1}^{(p)}$ via poly-Bernoulli numbers $B_j^{(p)}$, the
specialization at $p = 1$, and the Cheon--El-Mikkawy identity for classical harmonic numbers
$H_{n+1}$, following Levent Kargın, Ayhan Dil, and Mümün Can, *Formulas for sums of powers of
integers and their reciprocals* (`arXiv:2006.01132v1`).

## Main declarations

- `Papers.arxiv_2006_01132.genHarmonicRat`,
  `Papers.arxiv_2006_01132.genHarmonicRat_def`,
  `Papers.arxiv_2006_01132.genHarmonicRat_zero_left`,
  `Papers.arxiv_2006_01132.genHarmonicRat_succ`,
  `Papers.arxiv_2006_01132.genHarmonicRat_one_left`,
  `Papers.arxiv_2006_01132.genHarmonicRat_one_right`,
  `Papers.arxiv_2006_01132.genHarmonicRat_neg_nat`,
  `Papers.arxiv_2006_01132.genHarmonicRat_eq_sum_div`,
  `Papers.arxiv_2006_01132.ratCast_genHarmonicRat`: rational generalized harmonic numbers
  $H_n^{(p)} = \sum_{k=1}^n k^{-p}$ and their basic recurrence, specialization, and cast API.
- `Papers.arxiv_2006_01132.genHarmonicSeries`,
  `Papers.arxiv_2006_01132.genHarmonicSeries_def`,
  `Papers.arxiv_2006_01132.coeff_genHarmonicSeries`,
  `Papers.arxiv_2006_01132.constantCoeff_genHarmonicSeries`,
  `Papers.arxiv_2006_01132.one_sub_X_mul_genHarmonicSeries`: formal ordinary generating series
  $(1 - X) \sum_{k=0}^\infty H_k^{(p)} X^k = \mathrm{Li}_p(X)$ in
  $\mathbb{Q}\llbracket X \rrbracket$.
- `Papers.arxiv_2006_01132.polylogReal`,
  `Papers.arxiv_2006_01132.polylogReal_def`,
  `Papers.arxiv_2006_01132.summable_polylogReal`,
  `Papers.arxiv_2006_01132.hasSum_polylogReal`,
  `Papers.arxiv_2006_01132.hasSum_genHarmonic_mul_pow`: real polylogarithm series and the
  convergent generating identity $\sum_{k=0}^\infty H_k^{(p)} t^k = \frac{\mathrm{Li}_p(t)}{1 - t}$
  for $|t| < 1$.
- `Papers.arxiv_2006_01132.exp_sub_one_pow_mul_exp_eq`,
  `Papers.arxiv_2006_01132.intPolyBernoulli_eq_sum_stirlingSecond_genHarmonic`,
  `Papers.arxiv_2006_01132.stirling_transform_iff`: exponential generating identity for
  shifted Stirling numbers of the second kind, expansion of $B_n^{(p)}$ in terms of
  $H_{k+1}^{(p)}$, and shifted Stirling transform equivalence.
- `Papers.arxiv_2006_01132.genHarmonicRat_succ_eq_sum_div`,
  `Papers.arxiv_2006_01132.genHarmonicRat_succ_eq`,
  `Papers.arxiv_2006_01132.genHarmonic_succ_eq_sum_div`,
  `Papers.arxiv_2006_01132.genHarmonic_succ_eq`,
  `Papers.arxiv_2006_01132.genHarmonic_succ_eq_field`: representation of $H_{n+1}^{(p)}$ in
  terms of unsigned Stirling numbers of the first kind and poly-Bernoulli numbers over $\mathbb{Q}$,
  $\mathbb{R}$, and arbitrary characteristic-zero fields.
- `Papers.arxiv_2006_01132.intPolyBernoulli_one_eq_neg_one_pow_mul_bernoulli`,
  `Papers.arxiv_2006_01132.harmonic_succ_eq`: specialization $B_k^{(1)} = (-1)^k B_k$ and the
  Cheon--El-Mikkawy identity for $H_{n+1}$.
- `Papers.arxiv_2006_01132.genHarmonic_succ_witness`,
  `Papers.arxiv_2006_01132.harmonic_succ_witness`: concrete non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2006.01132v1`):
  - Section 1, Equation (3): `genHarmonicRat`, `genHarmonicRat_eq_sum_div`,
    `ratCast_genHarmonicRat`.
  - Section 1, Equation (4): `harmonic_succ_eq`.
  - Section 1, Theorem 1 and Equation (5): `genHarmonicRat_succ_eq_sum_div`,
    `genHarmonicRat_succ_eq`, `genHarmonic_succ_eq_sum_div`, `genHarmonic_succ_eq`,
    `genHarmonic_succ_eq_field`, `intPolyBernoulli_one_eq_neg_one_pow_mul_bernoulli`.
  - Section 2.1 (Proof of Theorem 1), Equation (7): `genHarmonicSeries`,
    `one_sub_X_mul_genHarmonicSeries`, `polylogReal`, `summable_polylogReal`,
    `hasSum_polylogReal`, `hasSum_genHarmonic_mul_pow`, `exp_sub_one_pow_mul_exp_eq`,
    `intPolyBernoulli_eq_sum_stirlingSecond_genHarmonic`, `stirling_transform_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2006_01132

/-! ### Rational generalized harmonic numbers -/

/-- The rational generalized harmonic number $H_n^{(p)} = \sum_{k=1}^n k^{-p} \in \mathbb{Q}$ for
$n \in \mathbb{N}$ and $p \in \mathbb{Z}$. -/
def genHarmonicRat (n : ℕ) (p : ℤ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ (-p)

/-- Definitional unfolding of `genHarmonicRat`. -/
theorem genHarmonicRat_def (n : ℕ) (p : ℤ) :
    genHarmonicRat n p = ∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ (-p) :=
  rfl

/-- At $n = 0$, the rational generalized harmonic number vanishes: $H_0^{(p)} = 0$. -/
@[simp, grind =]
theorem genHarmonicRat_zero_left (p : ℤ) : genHarmonicRat 0 p = 0 := by
  simp [genHarmonicRat_def]

/-- Step recurrence $H_{n+1}^{(p)} = H_n^{(p)} + (n + 1)^{-p}$ for rational generalized harmonic
numbers. -/
theorem genHarmonicRat_succ (n : ℕ) (p : ℤ) :
    genHarmonicRat (n + 1) p = genHarmonicRat n p + ((n + 1 : ℕ) : ℚ) ^ (-p) :=
  Finset.sum_Icc_succ_top (Nat.succ_pos n) fun k ↦ (k : ℚ) ^ (-p)

/-- At $n = 1$, the rational generalized harmonic number equals $1$: $H_1^{(p)} = 1$. -/
@[simp, grind =]
theorem genHarmonicRat_one_left (p : ℤ) : genHarmonicRat 1 p = 1 := by
  rw [genHarmonicRat_succ 0 p, genHarmonicRat_zero_left]
  simp

/-- At $p = 1$, the rational generalized harmonic number coincides with the classical harmonic
number: $H_n^{(1)} = H_n$. -/
@[simp, grind =]
theorem genHarmonicRat_one_right (n : ℕ) : genHarmonicRat n 1 = harmonic n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genHarmonicRat_succ, ih, harmonic_succ, zpow_neg_one, Nat.cast_add, Nat.cast_one]

/-- At nonpositive integer exponent $-p$, `genHarmonicRat n (-p)` equals the sum of $p$-th powers
$\sum_{k=1}^n k^p$. -/
theorem genHarmonicRat_neg_nat (n p : ℕ) :
    genHarmonicRat n (-(p : ℤ)) = ∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ p := by
  rw [genHarmonicRat_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_neg, zpow_natCast]

/-- Reciprocal-sum form $H_n^{(p)} = \sum_{k=1}^n \frac{1}{k^p}$ of `genHarmonicRat`. -/
theorem genHarmonicRat_eq_sum_div (n : ℕ) (p : ℤ) :
    genHarmonicRat n p = ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℚ) ^ p := by
  rw [genHarmonicRat_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zpow_neg, one_div]

/-- Cast compatibility between `genHarmonicRat` and `Harmonic.genHarmonic`. -/
@[simp, grind =]
theorem ratCast_genHarmonicRat (n : ℕ) (p : ℤ) :
    (genHarmonicRat n p : ℝ) = Harmonic.genHarmonic n (p : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genHarmonicRat_succ, Rat.cast_add, ih, Harmonic.genHarmonic_succ, Rat.cast_zpow,
      Rat.cast_natCast, ← Real.rpow_intCast, Int.cast_neg]

/-! ### Formal and analytic generating series -/

/-- Formal ordinary generating power series
$\sum_{k=0}^\infty H_k^{(p)} X^k \in \mathbb{Q}\llbracket X \rrbracket$ of the rational generalized
harmonic numbers. -/
def genHarmonicSeries (p : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ genHarmonicRat k p

/-- Definitional unfolding of `genHarmonicSeries`. -/
theorem genHarmonicSeries_def (p : ℤ) :
    genHarmonicSeries p = PowerSeries.mk fun k ↦ genHarmonicRat k p :=
  rfl

/-- Coefficient of $X^k$ in `genHarmonicSeries p`. -/
@[simp, grind =]
theorem coeff_genHarmonicSeries (p : ℤ) (k : ℕ) :
    PowerSeries.coeff k (genHarmonicSeries p) = genHarmonicRat k p :=
  PowerSeries.coeff_mk k _

/-- Constant coefficient of `genHarmonicSeries p`. -/
@[simp, grind =]
theorem constantCoeff_genHarmonicSeries (p : ℤ) :
    PowerSeries.constantCoeff (genHarmonicSeries p) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genHarmonicSeries,
    genHarmonicRat_zero_left]

/-- Formal generating identity $(1 - X) \sum_{k=0}^\infty H_k^{(p)} X^k = \mathrm{Li}_p(X)$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem one_sub_X_mul_genHarmonicSeries (p : ℤ) :
    (1 - PowerSeries.X) * genHarmonicSeries p = PowerSeries.polylogSeries p := by
  ext k
  cases k with
  | zero =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero,
      coeff_genHarmonicSeries, genHarmonicRat_zero_left, PowerSeries.coeff_polylogSeries_zero]
  | succ k =>
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, coeff_genHarmonicSeries,
      coeff_genHarmonicSeries, genHarmonicRat_succ, add_sub_cancel_left,
      PowerSeries.coeff_polylogSeries_succ, zpow_neg, Nat.cast_add_one]

/-- Real polylogarithm series $\mathrm{Li}_p(t) = \sum_{k=1}^\infty \frac{t^k}{k^p}$ for
$p \in \mathbb{Z}$ and $t \in \mathbb{R}$. -/
noncomputable def polylogReal (p : ℤ) (t : ℝ) : ℝ :=
  ∑' k : ℕ, if k = 0 then 0 else t ^ k / (k : ℝ) ^ p

/-- Definitional unfolding of `polylogReal`. -/
theorem polylogReal_def (p : ℤ) (t : ℝ) :
    polylogReal p t = ∑' k : ℕ, if k = 0 then 0 else t ^ k / (k : ℝ) ^ p :=
  rfl

/-- Absolute summability of the defining series of $\mathrm{Li}_p(t)$ on $|t| < 1$. -/
theorem summable_polylogReal (p : ℤ) {t : ℝ} (ht : |t| < 1) :
    Summable fun k : ℕ ↦ if k = 0 then (0 : ℝ) else t ^ k / (k : ℝ) ^ p := by
  by_cases ht0 : t = 0
  · subst ht0
    have hzero : (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (0 : ℝ) ^ k / (k : ℝ) ^ p) = 0 := by
      ext k
      cases k with
      | zero => simp
      | succ k => simp
    rw [hzero]
    exact summable_zero
  · let f : ℕ → ℝ := fun k ↦ if k = 0 then 0 else t ^ k / (k : ℝ) ^ p
    change Summable f
    have hf_ne : ∀ᶠ k in Filter.atTop, f k ≠ 0 := by
      refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
      have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hpow_ne : t ^ k ≠ 0 := pow_ne_zero k ht0
      have hzpow_ne : (k : ℝ) ^ p ≠ 0 := zpow_ne_zero p hk_pos.ne'
      simp [f, hk0, hpow_ne, hzpow_ne]
    have hratio : Filter.Tendsto (fun k : ℕ ↦ ‖f (k + 1)‖ / ‖f k‖) Filter.atTop (nhds |t|) := by
      have h_eq : ∀ᶠ k in Filter.atTop,
          ‖f (k + 1)‖ / ‖f k‖ = |t| * (1 / (1 + 1 / (k : ℝ))) ^ p := by
        refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
        have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
        simp only [f, ite_eq_right (Nat.succ_ne_zero k), ite_eq_right hk0, Real.norm_eq_abs,
          abs_div, abs_pow, abs_of_pos (zpow_pos hk1_pos p), abs_of_pos (zpow_pos hk_pos p)]
        have hfrac : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / (1 + 1 / (k : ℝ)) := by
          push_cast
          field_simp [hk_pos.ne']
        have hkp : (k : ℝ) ^ p ≠ 0 := zpow_ne_zero p hk_pos.ne'
        have hk1p : ((k + 1 : ℕ) : ℝ) ^ p ≠ 0 := zpow_ne_zero p hk1_pos.ne'
        rw [pow_succ, ← hfrac, div_zpow]
        field_simp [hkp, hk1p]
      have h_base :
          Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (1 + 1 / (k : ℝ))) Filter.atTop (nhds 1) := by
        have h_inv : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h_den : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / (k : ℝ)) Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.add h_inv
        simpa [one_div] using h_den.inv₀ one_ne_zero
      have h_zpow : Filter.Tendsto (fun k : ℕ ↦ ((1 : ℝ) / (1 + 1 / (k : ℝ))) ^ p)
          Filter.atTop (nhds ((1 : ℝ) ^ p)) :=
        (continuousAt_zpow₀ 1 p (Or.inl one_ne_zero)).tendsto.comp h_base
      rw [one_zpow] at h_zpow
      exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm h_eq)
        (by simpa using h_zpow.const_mul |t|)
    exact summable_of_ratio_test_tendsto_lt_one ht hf_ne hratio

/-- `HasSum` characterization of $\mathrm{Li}_p(t)$ on $|t| < 1$. -/
theorem hasSum_polylogReal (p : ℤ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else t ^ k / (k : ℝ) ^ p) (polylogReal p t) := by
  rw [polylogReal_def]
  exact (summable_polylogReal p ht).hasSum

/-- Convergent generating function identity
$\sum_{k=0}^\infty H_k^{(p)} t^k = \frac{\mathrm{Li}_p(t)}{1 - t}$ for $|t| < 1$. -/
theorem hasSum_genHarmonic_mul_pow (p : ℤ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ Harmonic.genHarmonic k (p : ℝ) * t ^ k)
      (polylogReal p t / (1 - t)) := by
  let f : ℕ → ℝ := fun k ↦ if k = 0 then 0 else t ^ k / (k : ℝ) ^ p
  let g : ℕ → ℝ := fun k ↦ t ^ k
  have hf_sum : HasSum f (polylogReal p t) := hasSum_polylogReal p ht
  have hf_norm : Summable fun k ↦ ‖f k‖ := by
    have ht_abs : |(|t|)| < 1 := by simpa using ht
    refine (summable_polylogReal p ht_abs).congr fun k ↦ ?_
    cases k with
    | zero => simp [f]
    | succ k =>
      have hk_nonneg : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ p :=
        zpow_nonneg (Nat.cast_nonneg (k + 1)) p
      simp only [f, Nat.succ_ne_zero, ↓reduceIte, Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_nonneg hk_nonneg]
  have hg_sum : HasSum g (1 - t)⁻¹ := hasSum_geometric_of_abs_lt_one ht
  have hg_norm : Summable fun k ↦ ‖g k‖ := by
    simpa [g, Real.norm_eq_abs, abs_pow] using summable_geometric_of_abs_lt_one ht
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
  rw [hf_sum.tsum_eq, hg_sum.tsum_eq, ← div_eq_mul_inv] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  rw [Finset.sum_range_succ' _ n]
  simp only [f, g, ↓reduceIte, zero_mul, add_zero]
  rw [Harmonic.genHarmonic_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  rw [div_eq_mul_inv, mul_right_comm, ← pow_add, Nat.add_sub_cancel' hkn, Nat.cast_add_one,
    ← Real.rpow_intCast, ← Real.rpow_neg (by positivity), mul_comm]

/-! ### Section 2.1 intermediate identities -/

private lemma derivative_exp_sub_one_rat :
    PowerSeries.derivative (PowerSeries.exp ℚ - 1) = PowerSeries.exp ℚ := by
  rw [map_sub, PowerSeries.derivative_exp, PowerSeries.derivative_one, sub_zero]

private lemma derivative_stirlingSecondPow_succ_rat (n : ℕ) :
    PowerSeries.derivative (PowerSeries.stirlingSecondPow ℚ (n + 1)) =
      PowerSeries.mk fun k ↦ (Nat.stirlingSecond (k + 1) (n + 1) : ℚ) / (k.factorial : ℚ) := by
  ext k
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_stirlingSecondPow,
    Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_mk, Nat.factorial_succ]
  push_cast
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
  field_simp [hk, hk1]

/-- Exponential generating identity
$(e^X - 1)^n e^X = n! \sum_{k=0}^\infty \genfrac{\{}{\}}{0pt}{}{k + 1}{n + 1} \frac{X^k}{k!}$
in $\mathbb{Q}\llbracket X \rrbracket$. -/
theorem exp_sub_one_pow_mul_exp_eq (n : ℕ) :
    (PowerSeries.exp ℚ - 1) ^ n * PowerSeries.exp ℚ =
      (n.factorial : ℚ) •
        PowerSeries.mk fun k ↦ (Nat.stirlingSecond (k + 1) (n + 1) : ℚ) / (k.factorial : ℚ) := by
  have hpow :=
    PowerSeries.exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow (R := ℚ) (n + 1)
  have hderiv := congrArg PowerSeries.derivative hpow
  rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, derivative_exp_sub_one_rat,
    Derivation.map_smul, derivative_stirlingSecondPow_succ_rat,
    ← map_natCast PowerSeries.C (n + 1)] at hderiv
  ext k
  have hk := congrArg (PowerSeries.coeff k) hderiv
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul,
    Nat.factorial_succ, Nat.cast_mul, mul_assoc] at hk
  have hk_eq := mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hk
  simpa [PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul] using hk_eq

private lemma neg_one_pow_mul_eq_sub {R : Type*} [Ring R] {a b : ℕ} (h : b ≤ a) :
    (-1 : R) ^ a * (-1 : R) ^ b = (-1 : R) ^ (a - b) := by
  have hexp : a + b = (a - b) + 2 * b := by omega
  rw [← pow_add, hexp, pow_add, pow_mul]
  norm_num

private lemma coeff_evalNegHom_exp_mul_one_sub_exp_neg_pow (k n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.evalNegHom (PowerSeries.exp ℚ) *
          (1 - PowerSeries.evalNegHom (PowerSeries.exp ℚ)) ^ k) =
      if k ≤ n then
        (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond (n + 1) (k + 1) : ℚ) *
          (k.factorial : ℚ) / (n.factorial : ℚ)
      else 0 := by
  let E : PowerSeries ℚ := PowerSeries.evalNegHom (PowerSeries.exp ℚ)
  have hE_eq : E * (1 - E) ^ k =
      (-1 : ℚ) ^ k • PowerSeries.evalNegHom ((PowerSeries.exp ℚ - 1) ^ k * PowerSeries.exp ℚ) := by
    rw [RingHom.map_mul, RingHom.map_pow, map_sub, map_one, PowerSeries.smul_eq_C_mul]
    have h1E : 1 - E = PowerSeries.C (-1 : ℚ) * (E - 1) := by
      simp only [map_neg, map_one]
      ring
    rw [h1E, mul_pow, ← RingHom.map_pow]
    ring
  have hrescale_C : ∀ c : ℚ, PowerSeries.evalNegHom (PowerSeries.C c) = PowerSeries.C c := by
    intro c
    ext m
    cases m <;> simp [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]
  rw [show PowerSeries.evalNegHom (PowerSeries.exp ℚ) = E from rfl, hE_eq,
    exp_sub_one_pow_mul_exp_eq k, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul,
    RingHom.map_mul, hrescale_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  split_ifs with hkn
  · rw [mul_left_comm (k.factorial : ℚ), ← mul_assoc,
      mul_comm ((-1 : ℚ) ^ k) ((-1 : ℚ) ^ n), neg_one_pow_mul_eq_sub hkn]
    ring
  · have hlt : n + 1 < k + 1 := by omega
    rw [Nat.stirlingSecond_eq_zero_of_lt hlt]
    simp

/-- Expansion of integer-order poly-Bernoulli numbers in terms of Stirling numbers of the second
kind and rational generalized harmonic numbers:
$B_n^{(p)} = \sum_{k=0}^n (-1)^{n-k} \genfrac{\{}{\}}{0pt}{}{n + 1}{k + 1} k!\, H_{k+1}^{(p)}$. -/
theorem intPolyBernoulli_eq_sum_stirlingSecond_genHarmonic (p : ℤ) (n : ℕ) :
    Bernoulli.intPolyBernoulli p n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ (n - k) * (Nat.stirlingSecond (n + 1) (k + 1) : ℚ) *
          (k.factorial : ℚ) * genHarmonicRat (k + 1) p := by
  let E : PowerSeries ℚ := PowerSeries.evalNegHom (PowerSeries.exp ℚ)
  let U : PowerSeries ℚ := 1 - E
  let G1 : PowerSeries ℚ := PowerSeries.mk fun k ↦ genHarmonicRat (k + 1) p
  have hpoly : PowerSeries.polylogSeries p = PowerSeries.X * ((1 - PowerSeries.X) * G1) := by
    ext m
    cases m with
    | zero =>
      rw [PowerSeries.coeff_polylogSeries_zero, PowerSeries.coeff_zero_X_mul]
    | succ m =>
      rw [PowerSeries.coeff_polylogSeries_succ, PowerSeries.coeff_succ_X_mul, sub_mul, one_mul,
        map_sub]
      cases m with
      | zero =>
        rw [PowerSeries.coeff_zero_X_mul, sub_zero, PowerSeries.coeff_mk, genHarmonicRat_one_left,
          Nat.cast_zero, zero_add, one_zpow, inv_one]
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
          genHarmonicRat_succ, add_sub_cancel_left, zpow_neg]
        push_cast
        rfl
  let σ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ :=
    PowerSeries.substAlgHom PowerSeries.hasSubst_one_sub_exp_neg
  have hσ_eq : ∀ f : PowerSeries ℚ, σ f = PowerSeries.subst U f :=
    congrFun
      (PowerSeries.coe_substAlgHom PowerSeries.hasSubst_one_sub_exp_neg :
        (⇑σ) = PowerSeries.subst U)
  have hσ_poly : σ (PowerSeries.polylogSeries p) = U * (E * σ G1) := by
    have h1U : (1 : PowerSeries ℚ) - U = E := by
      dsimp only [U]
      ring
    rw [hpoly, map_mul σ, map_mul σ, map_sub σ, map_one σ, PowerSeries.substAlgHom_X, h1U]
  have hkaneko : σ (PowerSeries.polylogSeries p) = U * PowerSeries.intPolyBernoulliSeries p := by
    rw [hσ_eq]
    exact PowerSeries.subst_one_sub_exp_neg_polylogSeries p
  have hU_ne : U ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.coeff 1) h0
    simp [U, E, PowerSeries.evalNegHom, PowerSeries.coeff_exp] at h1
  have hseries : PowerSeries.intPolyBernoulliSeries p = E * σ G1 :=
    mul_left_cancel₀ hU_ne (hkaneko.symm.trans hσ_poly)
  let P : Polynomial ℚ :=
    ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (genHarmonicRat (k + 1) p)
  let tail : PowerSeries ℚ := PowerSeries.mk fun k ↦ genHarmonicRat (k + n + 2) p
  have hG1_split : G1 = (P : PowerSeries ℚ) + PowerSeries.X ^ (n + 1) * tail := by
    ext m
    rw [map_add, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
    by_cases hm : m < n + 1
    · have hsum : (∑ k ∈ Finset.range (n + 1),
          (Polynomial.monomial k (genHarmonicRat (k + 1) p)).coeff m) =
          genHarmonicRat (m + 1) p := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm
          simp [Polynomial.coeff_monomial, hkm]
        · intro hmem
          exact False.elim (hmem (Finset.mem_range.mpr hm))
      rw [PowerSeries.coeff_mk, hsum, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega),
        add_zero]
    · have hsum : (∑ k ∈ Finset.range (n + 1),
          (Polynomial.monomial k (genHarmonicRat (k + 1) p)).coeff m) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hklt : k < n + 1 := Finset.mem_range.mp hk
        rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right (by omega)]
      have hge : n + 1 ≤ m := by omega
      have hidx : m - (n + 1) + n + 2 = m + 1 := by omega
      rw [PowerSeries.coeff_mk, hsum, zero_add, PowerSeries.coeff_X_pow_mul', ite_eq_left hge,
        PowerSeries.coeff_mk, hidx]
  let W : PowerSeries ℚ := PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) U
  have hU_eq : U = PowerSeries.X * W := by
    ext m
    cases m with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul]
      dsimp only [U, E]
      rw [map_sub, PowerSeries.coeff_one, ite_eq_left rfl, PowerSeries.evalNegHom,
        PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
      norm_num
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  have htail_zero : PowerSeries.coeff n (E * (U ^ (n + 1) * σ tail)) = 0 := by
    have hpow :
        E * (U ^ (n + 1) * σ tail) = PowerSeries.X ^ (n + 1) * (E * W ^ (n + 1) * σ tail) := by
      rw [hU_eq, mul_pow]
      ring
    rw [hpow, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  have hP_eval : E * σ (P : PowerSeries ℚ) =
      ∑ k ∈ Finset.range (n + 1), genHarmonicRat (k + 1) p • (E * U ^ k) := by
    rw [PowerSeries.substAlgHom_coe]
    simp only [P, map_sum, Polynomial.aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply, ← PowerSeries.smul_eq_C_mul,
      mul_smul_comm, PowerSeries.smul_eq_C_mul]
  have hcoeff := congrArg (PowerSeries.coeff n) hseries
  rw [PowerSeries.coeff_intPolyBernoulliSeries, hG1_split, map_add σ, map_mul σ,
    map_pow σ, PowerSeries.substAlgHom_X, mul_add, map_add (PowerSeries.coeff n),
    htail_zero, add_zero, hP_eval, map_sum] at hcoeff
  have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_eq_iff hfn] at hcoeff
  rw [hcoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [map_smul, smul_eq_mul, coeff_evalNegHom_exp_mul_one_sub_exp_neg_pow k n, ite_eq_left hkn]
  field_simp [hfn]

/-- Shifted Stirling transform equivalence over any additive commutative group $M$:
$a_n = \sum_{k=0}^n (-1)^{n-k} \genfrac{\{}{\}}{0pt}{}{n + 1}{k + 1} b_k$ for all $n \in \mathbb{N}$
if and only if
$b_n = \sum_{k=0}^n \genfrac{[}{]}{0pt}{}{n + 1}{k + 1} a_k$ for all $n \in \mathbb{N}$. -/
theorem stirling_transform_iff {M : Type*} [AddCommGroup M] (a b : ℕ → M) :
    (∀ n, a n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) • (Nat.stirlingSecond (n + 1) (k + 1) • b k)) ↔
      (∀ n, b n =
        ∑ k ∈ Finset.range (n + 1), Nat.stirlingFirst (n + 1) (k + 1) • a k) := by
  let f : ℕ → M
    | 0 => 0
    | k + 1 => (-1 : ℤ) ^ (k + 1) • b k
  let g : ℕ → M
    | 0 => 0
    | n + 1 => (-1 : ℤ) ^ (n + 1) • a n
  have hinv := Nat.stirling_inversion_iff f g
  have hleft :
      (∀ n, g n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k • f k) ↔
        (∀ n, a n =
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ (n - k) • (Nat.stirlingSecond (n + 1) (k + 1) • b k)) := by
    constructor
    · intro hg n
      have hgn := congrArg ((-1 : ℤ) ^ (n + 1) • ·) (hg (n + 1))
      rw [Finset.sum_range_succ' _ (n + 1), Nat.stirlingSecond_succ_zero, zero_smul, add_zero,
        Finset.smul_sum] at hgn
      dsimp only [g, f] at hgn
      rw [smul_smul, neg_one_pow_mul_eq_sub le_rfl, Nat.sub_self, pow_zero, one_smul] at hgn
      rw [hgn]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, smul_smul, mul_right_comm,
        neg_one_pow_mul_eq_sub (Nat.succ_le_succ hkn), Nat.succ_sub_succ_eq_sub]
    · intro ha n
      cases n with
      | zero => simp [f, g]
      | succ n =>
        rw [Finset.sum_range_succ' _ (n + 1), Nat.stirlingSecond_succ_zero, zero_smul, add_zero]
        dsimp only [g, f]
        rw [ha n, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, smul_smul,
          neg_one_pow_mul_eq_sub (by omega : n - k ≤ n + 1),
          show (n + 1) - (n - k) = k + 1 by omega, mul_comm]
  have hright :
      (∀ n, f n = ∑ k ∈ Finset.range (n + 1), Nat.signedStirlingFirst n k • g k) ↔
        (∀ n, b n =
          ∑ k ∈ Finset.range (n + 1), Nat.stirlingFirst (n + 1) (k + 1) • a k) := by
    constructor
    · intro hf n
      have hfn := congrArg ((-1 : ℤ) ^ (n + 1) • ·) (hf (n + 1))
      rw [Finset.sum_range_succ' _ (n + 1), Nat.signedStirlingFirst_succ_zero, zero_smul,
        add_zero, Finset.smul_sum] at hfn
      dsimp only [f, g] at hfn
      rw [smul_smul, neg_one_pow_mul_eq_sub le_rfl, Nat.sub_self, pow_zero, one_smul] at hfn
      rw [hfn]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← natCast_zsmul, Nat.signedStirlingFirst_def, Nat.succ_sub_succ_eq_sub, smul_smul,
        smul_smul]
      congr 1
      rw [← mul_assoc ((-1 : ℤ) ^ (n + 1)),
        neg_one_pow_mul_eq_sub (by omega : n - k ≤ n + 1),
        show (n + 1) - (n - k) = k + 1 by omega, mul_right_comm,
        neg_one_pow_mul_eq_sub le_rfl, Nat.sub_self, pow_zero, one_mul]
    · intro hb n
      cases n with
      | zero => simp [f, g]
      | succ n =>
        rw [Finset.sum_range_succ' _ (n + 1), Nat.signedStirlingFirst_succ_zero, zero_smul,
          add_zero]
        dsimp only [f, g]
        rw [hb n, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [← natCast_zsmul, Nat.signedStirlingFirst_def, Nat.succ_sub_succ_eq_sub, smul_smul,
          smul_smul]
        congr 1
        rw [mul_right_comm ((-1 : ℤ) ^ (n - k)), ← pow_add,
          show (n - k) + (k + 1) = n + 1 by omega]
  exact hleft.symm.trans (hinv.trans hright)

/-! ### Main theorem: generalized harmonic numbers and poly-Bernoulli numbers -/

/-- Reciprocal-sum form of $H_{n+1}^{(p)}$ over $\mathbb{Q}$. -/
theorem genHarmonicRat_succ_eq_sum_div (p : ℤ) (n : ℕ) :
    genHarmonicRat (n + 1) p = ∑ k ∈ Finset.Icc 1 (n + 1), 1 / (k : ℚ) ^ p :=
  genHarmonicRat_eq_sum_div (n + 1) p

/-- Representation of rational generalized harmonic numbers in terms of unsigned Stirling numbers of
the first kind and integer-order poly-Bernoulli numbers:
$H_{n+1}^{(p)} = \frac{1}{n!} \sum_{j=0}^n \genfrac{[}{]}{0pt}{}{n + 1}{j + 1} B_j^{(p)}$. -/
theorem genHarmonicRat_succ_eq (p : ℤ) (n : ℕ) :
    genHarmonicRat (n + 1) p =
      (1 / (n.factorial : ℚ)) *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.stirlingFirst (n + 1) (j + 1) : ℚ) * Bernoulli.intPolyBernoulli p j := by
  let a : ℕ → ℚ := fun k ↦ Bernoulli.intPolyBernoulli p k
  let b : ℕ → ℚ := fun k ↦ (k.factorial : ℚ) * genHarmonicRat (k + 1) p
  have ha : ∀ m, a m =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (m - k) • (Nat.stirlingSecond (m + 1) (k + 1) • b k) := by
    intro m
    dsimp only [a, b]
    rw [intPolyBernoulli_eq_sum_stirlingSecond_genHarmonic p m]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← natCast_zsmul, smul_smul, zsmul_eq_mul]
    push_cast
    rw [← mul_assoc]
  have hb := (stirling_transform_iff a b).mp ha n
  dsimp only [a, b] at hb
  have hfn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    genHarmonicRat (n + 1) p
        = (1 / (n.factorial : ℚ)) * ((n.factorial : ℚ) * genHarmonicRat (n + 1) p) := by
      field_simp [hfn]
    _ = (1 / (n.factorial : ℚ)) *
          ∑ j ∈ Finset.range (n + 1),
            (Nat.stirlingFirst (n + 1) (j + 1) : ℚ) * Bernoulli.intPolyBernoulli p j := by
      rw [hb]
      simp_rw [nsmul_eq_mul]

/-- Reciprocal-sum form of real generalized harmonic numbers:
$H_{n+1}^{(p)} = \sum_{k=1}^{n+1} \frac{1}{k^p}$ in $\mathbb{R}$. -/
theorem genHarmonic_succ_eq_sum_div (p : ℤ) (n : ℕ) :
    Harmonic.genHarmonic (n + 1) (p : ℝ) = ∑ k ∈ Finset.Icc 1 (n + 1), 1 / (k : ℝ) ^ p := by
  have h := congrArg (Rat.cast (K := ℝ)) (genHarmonicRat_succ_eq_sum_div p n)
  rw [ratCast_genHarmonicRat] at h
  push_cast at h
  exact h

/-- Representation of real generalized harmonic numbers in terms of unsigned Stirling numbers of the
first kind and integer-order poly-Bernoulli numbers:
$H_{n+1}^{(p)} = \frac{1}{n!} \sum_{j=0}^n \genfrac{[}{]}{0pt}{}{n + 1}{j + 1} B_j^{(p)}$
in $\mathbb{R}$. -/
theorem genHarmonic_succ_eq (p : ℤ) (n : ℕ) :
    Harmonic.genHarmonic (n + 1) (p : ℝ) =
      (1 / (n.factorial : ℝ)) *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.stirlingFirst (n + 1) (j + 1) : ℝ) * (Bernoulli.intPolyBernoulli p j : ℝ) := by
  have h := congrArg (Rat.cast (K := ℝ)) (genHarmonicRat_succ_eq p n)
  rw [ratCast_genHarmonicRat] at h
  push_cast at h
  exact h

/-- Representation of generalized harmonic sums over any characteristic-zero field $K$:
$\sum_{k=1}^{n+1} \frac{1}{k^p} = \frac{1}{n!} \sum_{j=0}^n \genfrac{[}{]}{0pt}{}{n + 1}{j + 1}
B_j^{(p)}$ in $K$. -/
theorem genHarmonic_succ_eq_field {K : Type*} [Field K] [CharZero K] (p : ℤ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n + 1), 1 / (k : K) ^ p) =
      (1 / (n.factorial : K)) *
        ∑ j ∈ Finset.range (n + 1),
          (Nat.stirlingFirst (n + 1) (j + 1) : K) * (Bernoulli.intPolyBernoulli p j : K) := by
  have h := congrArg (Rat.cast (K := K))
    ((genHarmonicRat_succ_eq_sum_div p n).symm.trans (genHarmonicRat_succ_eq p n))
  push_cast at h
  exact h

/-! ### Specialization at p = 1 and Cheon--El-Mikkawy identity -/

/-- Specialization of integer-order poly-Bernoulli numbers at $p = 1$:
$B_k^{(1)} = (-1)^k B_k$ for all $k \in \mathbb{N}$. -/
theorem intPolyBernoulli_one_eq_neg_one_pow_mul_bernoulli (k : ℕ) :
    Bernoulli.intPolyBernoulli 1 k = (-1 : ℚ) ^ k * bernoulli k :=
  (Bernoulli.intPolyBernoulli_one_left k).trans (bernoulli'_eq_bernoulli k)

/-- Cheon--El-Mikkawy harmonic identity:
$H_{n+1} = \frac{1}{n!} \sum_{k=0}^n (-1)^k \genfrac{[}{]}{0pt}{}{n + 1}{k + 1} B_k$
for all $n \in \mathbb{N}$. -/
theorem harmonic_succ_eq (n : ℕ) :
    harmonic (n + 1) =
      (1 / (n.factorial : ℚ)) *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ k * (Nat.stirlingFirst (n + 1) (k + 1) : ℚ) * bernoulli k := by
  rw [← genHarmonicRat_one_right (n + 1), genHarmonicRat_succ_eq 1 n]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intPolyBernoulli_one_eq_neg_one_pow_mul_bernoulli k, mul_left_comm, mul_assoc]

/-! ### Concrete non-vacuity witnesses -/

/-- Concrete non-vacuity witness for the generalized harmonic number identity at $p = 2, n = 2$:
$H_3^{(2)} = \frac{49}{36}$ agrees with the Stirling--poly-Bernoulli expansion. -/
theorem genHarmonic_succ_witness :
    genHarmonicRat 3 2 = 49 / 36 ∧
      Harmonic.genHarmonic 3 (2 : ℝ) = 49 / 36 ∧
      (1 / ((2 : ℕ).factorial : ℚ)) *
        ∑ j ∈ Finset.range 3,
          (Nat.stirlingFirst 3 (j + 1) : ℚ) * Bernoulli.intPolyBernoulli 2 j = 49 / 36 := by
  have hrat : genHarmonicRat 3 2 = 49 / 36 := by
    rw [genHarmonicRat_succ, genHarmonicRat_succ, genHarmonicRat_one_left]
    norm_num
  have hreal : Harmonic.genHarmonic 3 (2 : ℝ) = 49 / 36 := by
    rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num, ← ratCast_genHarmonicRat 3 2, hrat]
    norm_num
  have hsum :
      (1 / ((2 : ℕ).factorial : ℚ)) *
        ∑ j ∈ Finset.range 3,
          (Nat.stirlingFirst 3 (j + 1) : ℚ) * Bernoulli.intPolyBernoulli 2 j = 49 / 36 := by
    rw [← genHarmonicRat_succ_eq 2 2, hrat]
  exact ⟨hrat, hreal, hsum⟩

/-- Concrete non-vacuity witness for the Cheon--El-Mikkawy harmonic identity at $n = 2$:
$H_3 = \frac{11}{6}$ agrees with the signed Stirling--Bernoulli sum. -/
theorem harmonic_succ_witness :
    harmonic 3 = 11 / 6 ∧
      (1 / ((2 : ℕ).factorial : ℚ)) *
        ∑ k ∈ Finset.range 3,
          (-1 : ℚ) ^ k * (Nat.stirlingFirst 3 (k + 1) : ℚ) * bernoulli k = 11 / 6 := by
  have hhar : harmonic 3 = 11 / 6 := by
    norm_num [harmonic_succ]
  have hsum :
      (1 / ((2 : ℕ).factorial : ℚ)) *
        ∑ k ∈ Finset.range 3,
          (-1 : ℚ) ^ k * (Nat.stirlingFirst 3 (k + 1) : ℚ) * bernoulli k = 11 / 6 := by
    rw [← harmonic_succ_eq 2, hhar]
  exact ⟨hhar, hsum⟩

end Papers.arxiv_2006_01132
