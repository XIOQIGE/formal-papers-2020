module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Bellin, "Degrees in random uniform
   minimal factorizations", arXiv:2012.06358, https://arxiv.org/abs/2012.06358, DOI:
   https://doi.org/10.1016/j.disc.2021.112715. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.Algebra.Algebra.Rat

import PaperLib.Analysis.SpecialFunctions.LambertWSeries
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Abel's Binomial Variants, Formal Lambert $W$ Series, and Auxiliary Generating Series

This module formalizes under standard Lean axioms the algebraic and formal power series
identities underlying Bellin's enumeration of vertex degrees in random uniform minimal
factorizations (`arXiv:2012.06358`):

1. **Abel's binomial theorem and its three rational variants** over arbitrary fields (with no
   characteristic restriction), proved from the ring-level Abel binomial identity together with
   generic polynomial specialization in a rational function field to handle vanishing sums
   $x + y + n = 0$.
2. **The formal Lambert $W$ power series** $W(X) = -T_{\mathrm{tree}}(-X) \in R\llbracket X
   \rrbracket$ over any commutative $\mathbb{Q}$-algebra $R$, its functional equation
   $W(X) \exp(W(X)) = X$ and uniqueness characterization, its Maclaurin coefficients
   $[X^n] W(X) = (-n)^{n-1} / n!$, and the exponential family
   $E_r(X) := \exp(-r W(-X)) = \exp(r T_{\mathrm{tree}}(X))$ satisfying
   $[X^n] E_r(X) = r (n + r)^{n-1} / n!$ for every $r \in R$ and $n \ge 1$.
3. **Shifted tree-power identities and the auxiliary polynomial sequence** $P_n(u)$, together with
   its exponential generating series $\sum_{n \ge 0} \frac{P_n(u)}{n!} X^n = e^{-X} e^{-u W(-X)}$.

## Main declarations

- `abel_binomial_zpow`, `abel_variant_one`, `abel_variant_two`, `abel_variant_three`,
  `abel_variant_three_of_pos`: Abel's binomial formula with integer exponents and its three
  field-level variants.
- `lambertWSeries`, `lambertWSeries_mul_exp_subst`, `eq_lambertWSeries_iff`,
  `coeff_lambertWSeries_of_pos`: formal Lambert $W$ power series over commutative
  $\mathbb{Q}$-algebras.
- `expNegMulLambertWNeg`, `coeff_expNegMulLambertWNeg_of_pos`,
  `expNegMulLambertWNeg_neg_one_mul_rootedTreeSeries_pow`,
  `coeff_exp_lambertWNeg_mul_rootedTreeSeries_pow`: the formal series $e^{-r W(-X)}$ and its
  universal coefficient and forest-reduction formulas.
- `bellinPolyP`, `mk_bellinPolyP_div_factorial`: the auxiliary sequence $P_n(u)$ and its
  exponential generating series.

## Source correspondence

- Section 3 (Proposition 11 and Corollary 12 of `arXiv:2012.06358`): `abel_binomial_zpow`,
  `abel_variant_one`, `abel_variant_two`, `abel_variant_three`, `abel_variant_three_of_pos`.
- Section 4.2 (Equation (5) and Equation (8) of `arXiv:2012.06358`): `lambertWSeries`,
  `lambertWSeries_mul_exp_subst`, `eq_lambertWSeries_iff`, `coeff_lambertWSeries_of_pos`,
  `expNegMulLambertWNeg`, `X_pow_mul_expNegMulLambertWNeg_natCast`,
  `coeff_expNegMulLambertWNeg_of_pos`, `expNegMulLambertWNeg_neg_one_mul_rootedTreeSeries_pow`,
  `coeff_exp_lambertWNeg_mul_rootedTreeSeries_pow`, `bellinPolyP`, `mk_bellinPolyP_div_factorial`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped PowerSeries

namespace Papers.arxiv_2012_06358

/-! ### Abel's binomial theorem and its three variants over arbitrary fields -/

section AbelVariants

private lemma range_succ_eq_insert_zero_icc (n : ℕ) :
    Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
  ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

private lemma range_succ_eq_insert_zero_insert_self_icc {n : ℕ} (hn : 1 ≤ n) :
    Finset.range (n + 1) = insert 0 (insert n (Finset.Icc 1 (n - 1))) := by
  ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

/-- **Abel's binomial theorem** over an arbitrary field $K$: for every $n \in \mathbb{N}$,
$x \in K \setminus \{0\}$, and $y, z \in K$,
$$\sum_{k=0}^{n} \binom{n}{k} x (x - k z)^{k - 1} (y + k z)^{n - k} = (x + y)^n.$$ -/
theorem abel_binomial_zpow {K : Type*} [Field K] (n : ℕ) {x : K} (y z : K) (hx : x ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : K) * x * (x - (k : K) * z) ^ ((k : ℤ) - 1) * (y + (k : K) * z) ^ (n - k) =
    (x + y) ^ n := by
  rw [range_succ_eq_insert_zero_icc, Finset.sum_insert (by simp)]
  have h0 :
      (n.choose 0 : K) * x * (x - ((0 : ℕ) : K) * z) ^ (((0 : ℕ) : ℤ) - 1) *
        (y + ((0 : ℕ) : K) * z) ^ (n - 0) =
        ((y + (n : K) * z) + (n : K) * (-z)) ^ n := by
    simp [hx]
  have hsum :
      (∑ k ∈ Finset.Icc 1 n,
        (n.choose k : K) * x * (x - (k : K) * z) ^ ((k : ℤ) - 1) *
          (y + (k : K) * z) ^ (n - k)) =
      ∑ k ∈ Finset.Icc 1 n,
        (n.choose k : K) * x * (x + (k : K) * (-z)) ^ (k - 1) *
          ((y + (n : K) * z) + ((n - k : ℕ) : K) * (-z)) ^ (n - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hexp : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast, Nat.cast_sub hkn]
    ring
  rw [h0, hsum, ← abel_binomial n x (y + (n : K) * z) (-z)]
  ring

/-- **First variant of Abel's binomial theorem**: over any field $K$, for every $n \in \mathbb{N}$,
$x \in K \setminus \{0\}$, and $y \in K$,
$$\sum_{k=0}^{n} \binom{n}{k} (x + k)^{k - 1} (y - k)^{n - k} = \frac{(x + y)^n}{x}.$$ -/
theorem abel_variant_one {K : Type*} [Field K] (n : ℕ) {x : K} (y : K) (hx : x ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : K) * (x + k) ^ ((k : ℤ) - 1) * (y - k) ^ (n - k) =
    (x + y) ^ n / x := by
  rw [eq_div_iff hx]
  have h := abel_binomial_zpow n y (-1 : K) hx
  rw [← h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : x - (k : K) * (-1 : K) = x + k := by ring
  have h2 : y + (k : K) * (-1 : K) = y - k := by ring
  rw [h1, h2]
  ring

/-- **Second variant of Abel's binomial theorem**: over any field $K$, for every
$n \in \mathbb{N}$, $x \in K$, and $y \in K \setminus \{0\}$,
$$\sum_{k=0}^{n} \binom{n}{k} (x + k)^k (n - k + y)^{n - k - 1} = \frac{(x + y + n)^n}{y}.$$ -/
theorem abel_variant_two {K : Type*} [Field K] (n : ℕ) (x : K) {y : K} (hy : y ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : K) * (x + k) ^ k * ((n : K) - k + y) ^ ((n : ℤ) - k - 1) =
    (x + y + n) ^ n / y := by
  rw [← Finset.sum_range_reflect _ (n + 1)]
  have hsum :
      (∑ k ∈ Finset.range (n + 1),
        (n.choose (n + 1 - 1 - k) : K) * (x + ((n + 1 - 1 - k : ℕ) : K)) ^ (n + 1 - 1 - k) *
          ((n : K) - ((n + 1 - 1 - k : ℕ) : K) + y) ^
            ((n : ℤ) - ((n + 1 - 1 - k : ℕ) : ℤ) - 1)) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (y + k) ^ ((k : ℤ) - 1) * ((x + n) - k) ^ (n - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : n + 1 - 1 - k = n - k := by omega
    rw [hsub, Nat.choose_symm hkn, Nat.cast_sub hkn]
    have hexp : (n : ℤ) - ((n - k : ℕ) : ℤ) - 1 = (k : ℤ) - 1 := by omega
    have hbase1 : x + ((n : K) - k) = (x + n) - k := by ring
    have hbase2 : (n : K) - ((n : K) - k) + y = y + k := by ring
    rw [hexp, hbase1, hbase2]
    ring
  rw [hsum, abel_variant_one n (x + n) hy]
  congr 2
  ring

private lemma mul_sum_abel_variant_three {K : Type*} [Field K] (n : ℕ) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (x + y + n) *
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (x + k) ^ ((k : ℤ) - 1) * ((n : K) - k + y) ^ ((n : ℤ) - k - 1)) =
      (x + y) / (x * y) * (x + y + n) ^ n := by
  rw [Finset.mul_sum]
  have hsplit : ∀ k ∈ Finset.range (n + 1),
      (x + y + n) *
        ((n.choose k : K) * (x + k) ^ ((k : ℤ) - 1) * ((n : K) - k + y) ^ ((n : ℤ) - k - 1)) =
      (n.choose k : K) * (x + k) ^ k * ((n : K) - k + y) ^ ((n : ℤ) - k - 1) +
        (n.choose k : K) * (x + k) ^ ((k : ℤ) - 1) * ((y + n) - k) ^ (n - k) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hx_pow : (x + k) * (x + k) ^ ((k : ℤ) - 1) = (x + k) ^ k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [hx]
      · have hexp : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
        rw [hexp, zpow_natCast, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)]
    have hy_pow :
        ((n : K) - k + y) * ((n : K) - k + y) ^ ((n : ℤ) - k - 1) = ((y + n) - k) ^ (n - k) := by
      have hbase : (n : K) - k + y = (y + n) - k := by ring
      rw [hbase]
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · have hy' : (y + (k : K)) - k = y := by ring
        rw [hy', Nat.sub_self, pow_zero]
        have hexp : (k : ℤ) - k - 1 = -1 := by omega
        rw [hexp, zpow_neg_one, mul_inv_cancel₀ hy]
      · have hexp : (n : ℤ) - k - 1 = ((n - k - 1 : ℕ) : ℤ) := by omega
        rw [hexp, zpow_natCast, ← pow_succ', show n - k - 1 + 1 = n - k by omega]
    calc
      (x + y + n) *
          ((n.choose k : K) * (x + k) ^ ((k : ℤ) - 1) * ((n : K) - k + y) ^ ((n : ℤ) - k - 1))
        = (n.choose k : K) * ((x + k) * (x + k) ^ ((k : ℤ) - 1)) *
            ((n : K) - k + y) ^ ((n : ℤ) - k - 1) +
          (n.choose k : K) * (x + k) ^ ((k : ℤ) - 1) *
            (((n : K) - k + y) * ((n : K) - k + y) ^ ((n : ℤ) - k - 1)) := by ring
      _ = (n.choose k : K) * (x + k) ^ k * ((n : K) - k + y) ^ ((n : ℤ) - k - 1) +
          (n.choose k : K) * (x + k) ^ ((k : ℤ) - 1) * ((y + n) - k) ^ (n - k) := by
        rw [hx_pow, hy_pow]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, abel_variant_two n x hy,
    abel_variant_one n (y + n) hx]
  have hadd : x + (y + n) = x + y + n := by ring
  rw [hadd]
  field_simp [hx, hy]

private lemma abel_variant_three_of_pos_of_sum_ne_zero {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hsum : x + y + n ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : K) * (x + k) ^ ((k : ℤ) - 1) * ((n : K) - k + y) ^ ((n : ℤ) - k - 1) =
    (x + y) / (x * y) * (x + y + n) ^ (n - 1) := by
  apply mul_left_cancel₀ hsum
  rw [mul_sum_abel_variant_three n hx hy]
  have hpow : (x + y + n) ^ n = (x + y + n) * (x + y + n) ^ (n - 1) := by
    conv_lhs => rhs; rw [← Nat.sub_add_cancel hn]
    rw [pow_succ']
  rw [hpow]
  ring

private lemma mul_abel_variant_three_lhs_eq {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n)
    {x y : K} (hy : y ≠ 0) :
    y * (∑ k ∈ Finset.range (n + 1),
      (n.choose k : K) * (x + k) ^ ((k : ℤ) - 1) * ((n : K) - k + y) ^ ((n : ℤ) - k - 1)) =
    y * (x⁻¹ * (y + n) ^ (n - 1)) + (x + n) ^ (n - 1) +
      y * ∑ k ∈ Finset.Icc 1 (n - 1),
        (n.choose k : K) * (x + k) ^ (k - 1) * ((n : K) - k + y) ^ (n - 1 - k) := by
  have h0_mem : (0 : ℕ) ∉ insert n (Finset.Icc 1 (n - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hn_mem : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [range_succ_eq_insert_zero_insert_self_icc hn, Finset.sum_insert h0_mem,
    Finset.sum_insert hn_mem, mul_add, mul_add]
  have h0 :
      y * ((n.choose 0 : K) * (x + ((0 : ℕ) : K)) ^ (((0 : ℕ) : ℤ) - 1) *
        ((n : K) - ((0 : ℕ) : K) + y) ^ ((n : ℤ) - ((0 : ℕ) : ℤ) - 1)) =
      y * (x⁻¹ * (y + n) ^ (n - 1)) := by
    have hexp : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, add_zero, sub_zero, one_mul,
      zero_sub, zpow_neg_one]
    rw [hexp, zpow_natCast, add_comm (n : K) y]
  have hn_term :
      y * ((n.choose n : K) * (x + n) ^ ((n : ℤ) - 1) *
        ((n : K) - n + y) ^ ((n : ℤ) - n - 1)) =
      (x + n) ^ (n - 1) := by
    have hexp1 : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
    simp only [Nat.choose_self, Nat.cast_one, one_mul, sub_self, zero_add, zero_sub, zpow_neg_one]
    rw [hexp1, zpow_natCast]
    calc
      y * ((x + n) ^ (n - 1) * y⁻¹) = (x + n) ^ (n - 1) * (y * y⁻¹) := by ring
      _ = (x + n) ^ (n - 1) := by rw [mul_inv_cancel₀ hy, mul_one]
  have hicc :
      (∑ k ∈ Finset.Icc 1 (n - 1),
        (n.choose k : K) * (x + k) ^ ((k : ℤ) - 1) * ((n : K) - k + y) ^ ((n : ℤ) - k - 1)) =
      ∑ k ∈ Finset.Icc 1 (n - 1),
        (n.choose k : K) * (x + k) ^ (k - 1) * ((n : K) - k + y) ^ (n - 1 - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hexp1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
    have hexp2 : (n : ℤ) - k - 1 = ((n - 1 - k : ℕ) : ℤ) := by omega
    rw [hexp1, hexp2, zpow_natCast, zpow_natCast]
  rw [h0, hn_term, hicc, add_assoc]

/-- **Third variant of Abel's binomial theorem (positive-degree natural-power form)**: over any
field $K$, for every integer $n \ge 1$ and $x, y \in K \setminus \{0\}$,
$$\sum_{k=0}^{n} \binom{n}{k} (x + k)^{k - 1} (n - k + y)^{n - k - 1} =
  \frac{x + y}{x y} (x + y + n)^{n - 1}.$$ -/
theorem abel_variant_three_of_pos {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : K) * (x + k) ^ ((k : ℤ) - 1) * ((n : K) - k + y) ^ ((n : ℤ) - k - 1) =
    (x + y) / (x * y) * (x + y + n) ^ (n - 1) := by
  open Polynomial in
  let ι : K[X] →+* FractionRing K[X] := algebraMap K[X] (FractionRing K[X])
  have hinj : Function.Injective ι := IsFractionRing.injective K[X] (FractionRing K[X])
  let P : K[X] :=
    X * (C x⁻¹ * (X + C (n : K)) ^ (n - 1)) + C ((x + n) ^ (n - 1)) +
      X * ∑ k ∈ Finset.Icc 1 (n - 1),
        C ((n.choose k : K) * (x + k) ^ (k - 1)) * (C ((n : K) - k) + X) ^ (n - 1 - k)
  let Q : K[X] := C x⁻¹ * (C x + X) * (C x + X + C (n : K)) ^ (n - 1)
  have hxF : ι (C x) ≠ 0 := fun h ↦ hx (C_eq_zero.mp (hinj (h.trans (map_zero ι).symm)))
  have hXF : ι X ≠ 0 := fun h ↦ X_ne_zero (hinj (h.trans (map_zero ι).symm))
  have hsum_poly : C x + X + C (n : K) ≠ 0 := by
    intro h
    simpa using congrArg (fun p : K[X] ↦ p.coeff 1) h
  have hsumF : ι (C x) + ι X + (n : FractionRing K[X]) ≠ 0 := by
    intro h
    apply hsum_poly
    apply hinj
    rw [map_zero, map_add, map_add, C_eq_natCast, map_natCast]
    exact h
  have hF := abel_variant_three_of_pos_of_sum_ne_zero hn hxF hXF hsumF
  have hF_mul :
      ι X * (∑ k ∈ Finset.range (n + 1),
        (n.choose k : FractionRing K[X]) * (ι (C x) + k) ^ ((k : ℤ) - 1) *
          ((n : FractionRing K[X]) - k + ι X) ^ ((n : ℤ) - k - 1)) =
      ι X * ((ι (C x) + ι X) / (ι (C x) * ι X) * (ι (C x) + ι X + n) ^ (n - 1)) :=
    congrArg (ι X * ·) hF
  rw [mul_abel_variant_three_lhs_eq hn hXF] at hF_mul
  have hinv : ι (C x⁻¹) = (ι (C x))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← C_mul, inv_mul_cancel₀ hx, C_1, map_one]
  have hP_map : ι P =
      ι X * ((ι (C x))⁻¹ * (ι X + n) ^ (n - 1)) + (ι (C x) + n) ^ (n - 1) +
        ι X * ∑ k ∈ Finset.Icc 1 (n - 1),
          (n.choose k : FractionRing K[X]) * (ι (C x) + k) ^ (k - 1) *
            ((n : FractionRing K[X]) - k + ι X) ^ (n - 1 - k) := by
    simp only [P, map_add, map_mul, map_pow, map_sum, hinv, map_sub, map_natCast]
  have hQ_map : ι Q =
      ι X * ((ι (C x) + ι X) / (ι (C x) * ι X) * (ι (C x) + ι X + n) ^ (n - 1)) := by
    simp only [Q, map_mul, map_add, map_pow, map_natCast, hinv]
    field_simp [hxF, hXF]
  have hPQ : P = Q := hinj (by rw [hP_map, hQ_map, hF_mul])
  have heval := congrArg (evalRingHom y) hPQ
  have hevalP : evalRingHom y P =
      y * (∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * (x + k) ^ ((k : ℤ) - 1) * ((n : K) - k + y) ^ ((n : ℤ) - k - 1)) := by
    rw [mul_abel_variant_three_lhs_eq hn hy]
    simp only [P, map_add, map_mul, map_pow, map_sum, coe_evalRingHom, eval_X, eval_C]
  have hevalQ : evalRingHom y Q = y * ((x + y) / (x * y) * (x + y + n) ^ (n - 1)) := by
    simp only [Q, map_mul, map_add, map_pow, coe_evalRingHom, eval_X, eval_C]
    field_simp [hx, hy]
  exact mul_left_cancel₀ hy (by rw [← hevalP, heval, hevalQ])

/-- **Third variant of Abel's binomial theorem**: over any field $K$, for every
$n \in \mathbb{N}$ and $x, y \in K \setminus \{0\}$ (with $x + y \ne 0$ when $n = 0$),
$$\sum_{k=0}^{n} \binom{n}{k} (x + k)^{k - 1} (n - k + y)^{n - k - 1} =
  \frac{x + y}{x y} (x + y + n)^{n - 1}.$$ -/
theorem abel_variant_three {K : Type*} [Field K] (n : ℕ) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : n = 0 → x + y ≠ 0) :
    ∑ k ∈ Finset.range (n + 1),
      (n.choose k : K) * (x + k) ^ ((k : ℤ) - 1) * ((n : K) - k + y) ^ ((n : ℤ) - k - 1) =
    (x + y) / (x * y) * (x + y + n) ^ ((n : ℤ) - 1) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hxy0 : x + y ≠ 0 := hxy rfl
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
      Nat.cast_zero, add_zero, one_mul, zero_sub, neg_zero, zpow_neg_one]
    field_simp [hx, hy, hxy0]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hexp : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
    exact abel_variant_three_of_pos hn hx hy

end AbelVariants

/-! ### Formal Lambert $W$ series and exponential powers $e^{-r W(-X)}$ -/

section LambertWPowerSeries

private lemma hasSubst_neg_X (R : Type*) [CommRing R] :
    PowerSeries.HasSubst (-PowerSeries.X : R⟦X⟧) :=
  .of_constantCoeff_zero' (by simp)

private lemma constantCoeff_rescale_eq {A : Type*} [CommSemiring A] (a : A) (f : A⟦X⟧) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
  simp

private lemma subst_neg_X_eq_rescale {R : Type*} [CommRing R] (f : R⟦X⟧) :
    f.subst (-PowerSeries.X : R⟦X⟧) = PowerSeries.rescale (-1 : R) f := by
  rw [PowerSeries.rescale_eq_subst, neg_one_smul]

private lemma exp_subst_C_mul {R : Type*} [CommRing R] [Algebra ℚ R] (r : R)
    {T : R⟦X⟧} (hT : PowerSeries.HasSubst T) :
    (PowerSeries.exp R).subst (PowerSeries.C r * T) =
      (PowerSeries.rescale r (PowerSeries.exp R)).subst T := by
  rw [PowerSeries.rescale_eq_subst,
    PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.smul_X' r) hT,
    PowerSeries.subst_smul hT, PowerSeries.subst_X hT, PowerSeries.smul_eq_C_mul]

private lemma neg_subst_neg_X_involution {A : Type*} [CommRing A] (f : A⟦X⟧) :
    -PowerSeries.subst (-PowerSeries.X : A⟦X⟧) (-PowerSeries.subst (-PowerSeries.X : A⟦X⟧) f) =
      f := by
  have hneg : PowerSeries.HasSubst (-PowerSeries.X : A⟦X⟧) := hasSubst_neg_X A
  rw [← PowerSeries.coe_substAlgHom hneg, map_neg, neg_neg, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_comp_subst_apply hneg hneg, ← PowerSeries.coe_substAlgHom hneg, map_neg,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_X hneg, neg_neg, PowerSeries.X_subst]

private lemma exp_subst_neg_mul_self {A : Type*} [CommRing A] [Algebra ℚ A] {T : A⟦X⟧}
    (hT : PowerSeries.HasSubst T) :
    (PowerSeries.exp A).subst (-T) * (PowerSeries.exp A).subst T = 1 := by
  have hm1 : -T = PowerSeries.C (-1 : A) * T := by simp
  have hp1 : T = PowerSeries.C (1 : A) * T := by simp
  conv_lhs => rw [hm1, exp_subst_C_mul (-1 : A) hT]
  conv_lhs => rhs; rw [hp1, exp_subst_C_mul (1 : A) hT]
  rw [← PowerSeries.coe_substAlgHom hT, ← map_mul, PowerSeries.exp_mul_exp_eq_exp_add,
    neg_add_cancel, PowerSeries.rescale_zero, RingHom.comp_apply, PowerSeries.constantCoeff_exp,
    map_one, map_one]

/-- The formal Lambert $W$ power series $W(X) := -T_{\mathrm{tree}, R}(-X) \in
R\llbracket X \rrbracket$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def lambertWSeries (R : Type*) [CommRing R] [Algebra ℚ R] : R⟦X⟧ :=
  -(PowerSeries.rootedTreeSeries R).subst (-PowerSeries.X)

/-- Explicit unfolding formula for `lambertWSeries`. -/
theorem lambertWSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    lambertWSeries R = -(PowerSeries.rootedTreeSeries R).subst (-PowerSeries.X) := by rfl

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The constant coefficient of `lambertWSeries R` is `0`. -/
@[simp, grind =]
theorem constantCoeff_lambertWSeries : PowerSeries.constantCoeff (lambertWSeries R) = 0 := by
  rw [lambertWSeries_def, map_neg, subst_neg_X_eq_rescale, constantCoeff_rescale_eq,
    PowerSeries.constantCoeff_rootedTreeSeries, neg_zero]

/-- Because `lambertWSeries R` has zero constant term, it may be substituted into arbitrary
formal power series over $R$. -/
theorem hasSubst_lambertWSeries : PowerSeries.HasSubst (lambertWSeries R) :=
  .of_constantCoeff_zero' constantCoeff_lambertWSeries

/-- Applying any ring homomorphism between commutative $\mathbb{Q}$-algebras to coefficients sends
`lambertWSeries R` to `lambertWSeries S`. -/
@[simp]
theorem map_lambertWSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    (lambertWSeries R).map f = lambertWSeries S := by
  rw [lambertWSeries_def, lambertWSeries_def, map_neg, PowerSeries.map,
    PowerSeries.map_subst (hasSubst_neg_X R), ← PowerSeries.map,
    PowerSeries.map_rootedTreeSeries, map_neg, PowerSeries.map_X]

/-- Negating both the input and output of `lambertWSeries R` recovers Cayley's rooted labeled tree
series: $-W(-X) = T_{\mathrm{tree}, R}(X)$. -/
theorem neg_lambertWSeries_subst_neg_X :
    -(lambertWSeries R).subst (-PowerSeries.X) = PowerSeries.rootedTreeSeries R :=
  neg_subst_neg_X_involution (PowerSeries.rootedTreeSeries R)

variable (R) in
/-- **Formal functional equation of the Lambert $W$ series**: over any commutative
$\mathbb{Q}$-algebra $R$, $W(X) \exp(W(X)) = X$. -/
theorem lambertWSeries_mul_exp_subst :
    lambertWSeries R * (PowerSeries.exp R).subst (lambertWSeries R) = PowerSeries.X := by
  have hneg : PowerSeries.HasSubst (-PowerSeries.X : R⟦X⟧) := hasSubst_neg_X R
  have hT : PowerSeries.HasSubst (PowerSeries.rootedTreeSeries R) :=
    .of_constantCoeff_zero' (PowerSeries.constantCoeff_rootedTreeSeries R)
  have hsub := congrArg (PowerSeries.subst (-PowerSeries.X : R⟦X⟧))
    (PowerSeries.rootedTreeSeries_eq_X_mul_exp_subst R)
  rw [PowerSeries.subst_mul hneg, PowerSeries.subst_X hneg,
    PowerSeries.subst_comp_subst_apply hT hneg,
    show (PowerSeries.rootedTreeSeries R).subst (-PowerSeries.X) = -lambertWSeries R by
      simp [lambertWSeries_def], neg_mul] at hsub
  calc
    lambertWSeries R * (PowerSeries.exp R).subst (lambertWSeries R)
      = PowerSeries.X * ((PowerSeries.exp R).subst (-lambertWSeries R) *
          (PowerSeries.exp R).subst (lambertWSeries R)) := by
        conv_lhs => lhs; rw [neg_inj.mp hsub]
        rw [mul_assoc]
    _ = PowerSeries.X := by rw [exp_subst_neg_mul_self hasSubst_lambertWSeries, mul_one]

/-- **Uniqueness characterization of the formal Lambert $W$ series**: over any commutative
$\mathbb{Q}$-algebra $R$, a formal power series $W \in R\llbracket X \rrbracket$ equals
`lambertWSeries R` if and only if $W(0) = 0$ and $W(X) \exp(W(X)) = X$. -/
theorem eq_lambertWSeries_iff {W : R⟦X⟧} :
    W = lambertWSeries R ↔
      PowerSeries.constantCoeff W = 0 ∧ W * (PowerSeries.exp R).subst W = PowerSeries.X := by
  constructor
  · rintro rfl; exact ⟨constantCoeff_lambertWSeries, lambertWSeries_mul_exp_subst R⟩
  · rintro ⟨hW0, hW⟩
    have hneg : PowerSeries.HasSubst (-PowerSeries.X : R⟦X⟧) := hasSubst_neg_X R
    let T : R⟦X⟧ := -W.subst (-PowerSeries.X)
    have hT0 : PowerSeries.constantCoeff T = 0 := by
      rw [show T = -W.subst (-PowerSeries.X) from rfl, map_neg, subst_neg_X_eq_rescale,
        constantCoeff_rescale_eq, hW0, neg_zero]
    have hsub := congrArg (PowerSeries.subst (-PowerSeries.X : R⟦X⟧)) hW
    rw [PowerSeries.subst_mul hneg,
      PowerSeries.subst_comp_subst_apply (.of_constantCoeff_zero' hW0) hneg,
      PowerSeries.subst_X hneg, show W.subst (-PowerSeries.X : R⟦X⟧) = -T by simp [T],
      neg_mul] at hsub
    have hTeq : T = PowerSeries.X * (PowerSeries.exp R).subst T := by
      calc
        T = T * ((PowerSeries.exp R).subst (-T) * (PowerSeries.exp R).subst T) := by
          rw [exp_subst_neg_mul_self (.of_constantCoeff_zero' hT0), mul_one]
        _ = (T * (PowerSeries.exp R).subst (-T)) * (PowerSeries.exp R).subst T := by rw [mul_assoc]
        _ = PowerSeries.X * (PowerSeries.exp R).subst T := by rw [neg_inj.mp hsub]
    have hT_tree : T = PowerSeries.rootedTreeSeries R :=
      PowerSeries.eq_rootedTreeSeries_iff.mpr ⟨hT0, hTeq⟩
    have hrec := congrArg (fun S : R⟦X⟧ ↦ -PowerSeries.subst (-PowerSeries.X : R⟦X⟧) S) hT_tree
    dsimp only [T] at hrec
    rwa [neg_subst_neg_X_involution, ← lambertWSeries_def] at hrec

/-- **Maclaurin coefficients of the formal Lambert $W$ series**: for every integer $n \ge 1$,
$$[X^n] W(X) = \frac{(-n)^{n - 1}}{n!}.$$ -/
theorem coeff_lambertWSeries_of_pos {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (lambertWSeries R) =
      algebraMap ℚ R ((-(n : ℚ)) ^ (n - 1) / n.factorial) := by
  rw [lambertWSeries_def, map_neg, subst_neg_X_eq_rescale, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rootedTreeSeries_of_pos R hn]
  have hcast : (-1 : R) = algebraMap ℚ R (-1 : ℚ) := by simp
  rw [hcast, ← map_pow, ← map_mul, ← map_neg]; congr 1
  have hpow : (-1 : ℚ) ^ n = -((-1 : ℚ) ^ (n - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    ring
  rw [hpow, neg_mul, neg_neg, mul_div_assoc', ← mul_pow, neg_one_mul]

/-- The formal power series $E_r(X) := \exp(-r W(-X)) = \exp(r T_{\mathrm{tree}, R}(X)) \in
R\llbracket X \rrbracket$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def expNegMulLambertWNeg (r : R) : R⟦X⟧ :=
  (PowerSeries.exp R).subst (PowerSeries.C r * PowerSeries.rootedTreeSeries R)

/-- Explicit unfolding formula for `expNegMulLambertWNeg`. -/
theorem expNegMulLambertWNeg_def (r : R) :
    expNegMulLambertWNeg r =
      (PowerSeries.exp R).subst (PowerSeries.C r * PowerSeries.rootedTreeSeries R) := by rfl

/-- Expression of `expNegMulLambertWNeg r` directly in terms of `lambertWSeries R`:
$E_r(X) = \exp(-r W(-X))$. -/
theorem expNegMulLambertWNeg_eq_subst_lambertW (r : R) :
    expNegMulLambertWNeg r =
      (PowerSeries.exp R).subst (-PowerSeries.C r * (lambertWSeries R).subst (-PowerSeries.X)) := by
  rw [expNegMulLambertWNeg_def, ← neg_lambertWSeries_subst_neg_X, neg_mul, mul_neg]

private lemma expNegMulLambertWNeg_eq_rescale_subst (r : R) :
    expNegMulLambertWNeg r =
      (PowerSeries.rescale r (PowerSeries.exp R)).subst (PowerSeries.rootedTreeSeries R) :=
  exp_subst_C_mul r (.of_constantCoeff_zero' (PowerSeries.constantCoeff_rootedTreeSeries R))

/-- At $r = 0$, the formal series $e^{-0 \cdot W(-X)}$ equals $1$. -/
@[simp, grind =]
theorem expNegMulLambertWNeg_zero : expNegMulLambertWNeg (0 : R) = 1 := by
  have hT : PowerSeries.HasSubst (PowerSeries.rootedTreeSeries R) :=
    .of_constantCoeff_zero' (PowerSeries.constantCoeff_rootedTreeSeries R)
  rw [expNegMulLambertWNeg_eq_rescale_subst, PowerSeries.rescale_zero, RingHom.comp_apply,
    PowerSeries.constantCoeff_exp, map_one, ← PowerSeries.coe_substAlgHom hT, map_one]

/-- Addition law $e^{-(r + s) W(-X)} = e^{-r W(-X)} e^{-s W(-X)}$ for `expNegMulLambertWNeg`. -/
theorem expNegMulLambertWNeg_add (r s : R) :
    expNegMulLambertWNeg (r + s) = expNegMulLambertWNeg r * expNegMulLambertWNeg s := by
  have hT : PowerSeries.HasSubst (PowerSeries.rootedTreeSeries R) :=
    .of_constantCoeff_zero' (PowerSeries.constantCoeff_rootedTreeSeries R)
  rw [expNegMulLambertWNeg_eq_rescale_subst, expNegMulLambertWNeg_eq_rescale_subst,
    expNegMulLambertWNeg_eq_rescale_subst, ← PowerSeries.exp_mul_exp_eq_exp_add,
    PowerSeries.subst_mul hT]

/-- Multiplicative inverse identity $e^{r W(-X)} e^{-r W(-X)} = 1$. -/
theorem expNegMulLambertWNeg_neg_mul_self (r : R) :
    expNegMulLambertWNeg (-r) * expNegMulLambertWNeg r = 1 := by
  rw [← expNegMulLambertWNeg_add, neg_add_cancel, expNegMulLambertWNeg_zero]

/-- Multiplicative inverse identity $e^{-r W(-X)} e^{r W(-X)} = 1$. -/
theorem expNegMulLambertWNeg_mul_neg_self (r : R) :
    expNegMulLambertWNeg r * expNegMulLambertWNeg (-r) = 1 := by
  rw [mul_comm, expNegMulLambertWNeg_neg_mul_self]

/-- Applying any ring homomorphism between commutative $\mathbb{Q}$-algebras commutes with
`expNegMulLambertWNeg`. -/
@[simp]
theorem map_expNegMulLambertWNeg {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (r : R) :
    (expNegMulLambertWNeg r).map f = expNegMulLambertWNeg (f r) := by
  have hCrT : PowerSeries.HasSubst (PowerSeries.C r * PowerSeries.rootedTreeSeries R) :=
    .of_constantCoeff_zero' (by simp)
  rw [expNegMulLambertWNeg_def, expNegMulLambertWNeg_def, PowerSeries.map,
    PowerSeries.map_subst hCrT, ← PowerSeries.map, PowerSeries.map_exp, map_mul,
    PowerSeries.map_C, PowerSeries.map_rootedTreeSeries]

private lemma expNegMulLambertWNeg_natCast (k : ℕ) :
    expNegMulLambertWNeg (k : R) =
      ((PowerSeries.exp R).subst (PowerSeries.rootedTreeSeries R)) ^ k := by
  have hT : PowerSeries.HasSubst (PowerSeries.rootedTreeSeries R) :=
    .of_constantCoeff_zero' (PowerSeries.constantCoeff_rootedTreeSeries R)
  rw [expNegMulLambertWNeg_eq_rescale_subst, ← PowerSeries.exp_pow_eq_rescale_exp,
    PowerSeries.subst_pow hT]

/-- Formal-series ratio identity $X^k e^{-k W(-X)} = T_{\mathrm{tree}, R}(X)^k$ for $k \in
\mathbb{N}$. -/
theorem X_pow_mul_expNegMulLambertWNeg_natCast_eq_rootedTreeSeries_pow (k : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ k * expNegMulLambertWNeg (k : R) =
      (PowerSeries.rootedTreeSeries R) ^ k := by
  rw [expNegMulLambertWNeg_natCast, ← mul_pow, ← PowerSeries.rootedTreeSeries_eq_X_mul_exp_subst]

/-- Formal-series ratio identity $X^k e^{-k W(-X)} = (-W(-X))^k$ for $k \in \mathbb{N}$. -/
theorem X_pow_mul_expNegMulLambertWNeg_natCast (k : ℕ) :
    (PowerSeries.X : R⟦X⟧) ^ k * expNegMulLambertWNeg (k : R) =
      (-(lambertWSeries R).subst (-PowerSeries.X)) ^ k := by
  rw [X_pow_mul_expNegMulLambertWNeg_natCast_eq_rootedTreeSeries_pow,
    neg_lambertWSeries_subst_neg_X]

/-- The constant coefficient of `expNegMulLambertWNeg r` is `1` for every $r \in R$. -/
@[simp, grind =]
theorem constantCoeff_expNegMulLambertWNeg (r : R) :
    PowerSeries.constantCoeff (expNegMulLambertWNeg r) = 1 := by
  have h0 : MvPowerSeries.constantCoeff (PowerSeries.C r * PowerSeries.rootedTreeSeries R) = 0 := by
    change PowerSeries.constantCoeff _ = 0; simp
  rw [expNegMulLambertWNeg_def]; change MvPowerSeries.constantCoeff _ = 1
  rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0, PowerSeries.constantCoeff_exp,
    map_one]

private lemma coeff_expNegMulLambertWNeg_natCast_rat (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (expNegMulLambertWNeg (k : ℚ)) =
      (1 / (n.factorial : ℚ)) * ((k : ℚ) * ((n : ℚ) + (k : ℚ)) ^ (n - 1)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [PowerSeries.coeff_one, show n ≠ 0 by omega]
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hcoeff := congrArg (PowerSeries.coeff (n + k))
      (X_pow_mul_expNegMulLambertWNeg_natCast_eq_rootedTreeSeries_pow (R := ℚ) k)
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_add_rootedTreeSeries_pow ℚ hk n,
      Algebra.algebraMap_self, RingHom.id_apply] at hcoeff
    rw [hcoeff]
    have hnk : (n : ℚ) + (k : ℚ) ≠ 0 := by positivity
    have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hpow : ((n : ℚ) + (k : ℚ)) ^ n = ((n : ℚ) + (k : ℚ)) * ((n : ℚ) + (k : ℚ)) ^ (n - 1) := by
      conv_lhs => rhs; rw [← Nat.sub_add_cancel hn]
      rw [pow_succ']
    rw [hpow]; field_simp [hnk, hfac]

/-- **Universal coefficient expansion of $e^{-r W(-X)}$**: over any commutative
$\mathbb{Q}$-algebra $R$, for every $r \in R$ and every integer $n \ge 1$,
$$[X^n] \exp(-r W(-X)) = \frac{r (n + r)^{n - 1}}{n!}.$$ -/
theorem coeff_expNegMulLambertWNeg_of_pos (r : R) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (expNegMulLambertWNeg r) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * (r * (n + r) ^ (n - 1)) := by
  open Polynomial in
  let p₁ : ℚ[X] := PowerSeries.coeff n (expNegMulLambertWNeg (X : ℚ[X]))
  let p₂ : ℚ[X] := C (1 / (n.factorial : ℚ)) * (X * ((n : ℚ[X]) + X) ^ (n - 1))
  have hpoly : p₁ = p₂ := by
    refine eq_of_infinite_eval_eq p₁ p₂
      ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_)
    rintro _ ⟨k, rfl⟩; simp only [Set.mem_ofPred_eq]
    have hp₁ : eval (k : ℚ) p₁ = PowerSeries.coeff n (expNegMulLambertWNeg (k : ℚ)) := by
      change (evalRingHom (k : ℚ)) (PowerSeries.coeff n (expNegMulLambertWNeg (X : ℚ[X]))) = _
      rw [← PowerSeries.coeff_map, map_expNegMulLambertWNeg, coe_evalRingHom, eval_X]
    have hp₂ : eval (k : ℚ) p₂ =
        (1 / (n.factorial : ℚ)) * ((k : ℚ) * ((n : ℚ) + (k : ℚ)) ^ (n - 1)) := by simp [p₂]
    rw [hp₁, hp₂, coeff_expNegMulLambertWNeg_natCast_rat k hn]
  have haeval := congrArg (aeval r).toRingHom hpoly
  have ha₁ : (aeval r).toRingHom p₁ = PowerSeries.coeff n (expNegMulLambertWNeg r) := by
    dsimp only [p₁]
    rw [← PowerSeries.coeff_map, map_expNegMulLambertWNeg, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_X]
  have ha₂ : (aeval r).toRingHom p₂ =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * (r * (n + r) ^ (n - 1)) := by simp [p₂, aeval_def]
  rw [← ha₁, haeval, ha₂]

/-- Field-level coefficient formula for $e^{-r W(-X)}$ valid for all $n \in \mathbb{N}$ when
$r \ne 0$: $[X^n] \exp(-r W(-X)) = r (n + r)^{n - 1} / n!$. -/
theorem coeff_expNegMulLambertWNeg_field {K : Type*} [Field K] [CharZero K] {r : K} (hr : r ≠ 0)
    (n : ℕ) :
    PowerSeries.coeff n (expNegMulLambertWNeg r) =
      r * (n + r) ^ ((n : ℤ) - 1) / (n.factorial : K) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [PowerSeries.coeff_zero_eq_constantCoeff, hr]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hexp : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
    rw [coeff_expNegMulLambertWNeg_of_pos r hn, hexp, zpow_natCast]
    simp only [map_div₀, map_one, map_natCast]
    ring

/-- Formal-series reduction $e^{W(-X)} T_{\mathrm{tree}, R}(X) = X$. -/
theorem expNegMulLambertWNeg_neg_one_mul_rootedTreeSeries :
    expNegMulLambertWNeg (-1 : R) * PowerSeries.rootedTreeSeries R = PowerSeries.X := by
  have h1 : (PowerSeries.exp R).subst (PowerSeries.rootedTreeSeries R) =
      expNegMulLambertWNeg (1 : R) := by
    simp [expNegMulLambertWNeg_def]
  calc
    expNegMulLambertWNeg (-1 : R) * PowerSeries.rootedTreeSeries R
      = expNegMulLambertWNeg (-1 : R) *
          (PowerSeries.X * expNegMulLambertWNeg (1 : R)) := by
        conv_lhs => rhs; rw [PowerSeries.rootedTreeSeries_eq_X_mul_exp_subst, h1]
    _ = PowerSeries.X * (expNegMulLambertWNeg (-1 : R) * expNegMulLambertWNeg (1 : R)) := by ring
    _ = PowerSeries.X := by rw [expNegMulLambertWNeg_neg_mul_self, mul_one]

/-- Formal-series reduction $e^{W(-X)} T_{\mathrm{tree}, R}(X)^\ell =
X \cdot T_{\mathrm{tree}, R}(X)^{\ell - 1}$ for every integer $\ell \ge 1$. -/
theorem expNegMulLambertWNeg_neg_one_mul_rootedTreeSeries_pow {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    expNegMulLambertWNeg (-1 : R) * (PowerSeries.rootedTreeSeries R) ^ ℓ =
      PowerSeries.X * (PowerSeries.rootedTreeSeries R) ^ (ℓ - 1) := by
  conv_lhs => rhs; rw [← Nat.sub_add_cancel hℓ, pow_succ']
  rw [← mul_assoc, expNegMulLambertWNeg_neg_one_mul_rootedTreeSeries]

/-- Exact rational coefficient $[X^m]\bigl(e^{W(-X)} T_{\mathrm{tree}, \mathbb{Q}}(X)^\ell\bigr)$
for $1 \le \ell \le m$: equal to $1$ at $m = 1$, and to
$(\ell - 1) (m - 1)^{m - \ell - 1} / (m - \ell)!$ for $m \ge 2$. -/
theorem coeff_exp_lambertWNeg_mul_rootedTreeSeries_pow {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) :
    PowerSeries.coeff m (expNegMulLambertWNeg (-1 : ℚ) * (PowerSeries.rootedTreeSeries ℚ) ^ ℓ) =
      if m = 1 then 1
      else ((ℓ : ℚ) - 1) * ((m : ℚ) - 1) ^ ((m : ℤ) - ℓ - 1) / ((m - ℓ).factorial : ℚ) := by
  rw [expNegMulLambertWNeg_neg_one_mul_rootedTreeSeries_pow hℓ]
  have hm1 : 1 ≤ m := hℓ.trans hℓm
  conv_lhs => rw [← Nat.sub_add_cancel hm1]
  rw [PowerSeries.coeff_succ_X_mul]
  split_ifs with hm_eq
  · obtain rfl : m = 1 := hm_eq
    obtain rfl : ℓ = 1 := by omega
    simp
  · rcases eq_or_lt_of_le hℓ with rfl | hℓ2
    · have hm_sub_ne : m - 1 ≠ 0 := by omega
      simp [PowerSeries.coeff_one, hm_sub_ne]
    · have hk : 1 ≤ ℓ - 1 := by omega
      have hidx : m - 1 = (m - ℓ) + (ℓ - 1) := by omega
      rw [hidx, PowerSeries.coeff_add_rootedTreeSeries_pow ℚ hk (m - ℓ),
        Algebra.algebraMap_self, RingHom.id_apply]
      have hcast_l : ((ℓ - 1 : ℕ) : ℚ) = (ℓ : ℚ) - 1 := by rw [Nat.cast_sub hℓ, Nat.cast_one]
      have hcast_m : ((m - ℓ : ℕ) + (ℓ - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
        rw [← Nat.cast_add, ← hidx, Nat.cast_sub hm1, Nat.cast_one]
      rw [hcast_m, hcast_l]
      have hm_ne : (m : ℚ) - 1 ≠ 0 := by
        have hm2 : (2 : ℚ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
        linarith
      have hfac : ((m - ℓ).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rcases eq_or_lt_of_le hℓm with rfl | hlt
      · have hexp : (ℓ : ℤ) - ℓ - 1 = -1 := by omega
        rw [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
          hexp, zpow_neg_one, div_one]
        field_simp [hm_ne]
      · have hexp : (m : ℤ) - ℓ - 1 = ((m - ℓ - 1 : ℕ) : ℤ) := by omega
        have hpow : ((m : ℚ) - 1) ^ (m - ℓ) =
            ((m : ℚ) - 1) * ((m : ℚ) - 1) ^ (m - ℓ - 1) := by
          conv_lhs => rw [show m - ℓ = (m - ℓ - 1) + 1 by omega, pow_succ']
        rw [hexp, zpow_natCast, hpow]
        field_simp [hm_ne, hfac]

/-- Closed-form rational coefficient $[X^m]\bigl(e^{W(-X)}
T_{\mathrm{tree}, \mathbb{Q}}(X)^\ell\bigr) = (\ell - 1) (m - 1)^{m - \ell - 1} / (m - \ell)!$ for
$1 \le \ell \le m$ and $m \ge 2$. -/
theorem coeff_exp_lambertWNeg_mul_rootedTreeSeries_pow_of_two_le {ℓ m : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓm : ℓ ≤ m) (hm : 2 ≤ m) :
    PowerSeries.coeff m (expNegMulLambertWNeg (-1 : ℚ) * (PowerSeries.rootedTreeSeries ℚ) ^ ℓ) =
      ((ℓ : ℚ) - 1) * ((m : ℚ) - 1) ^ ((m : ℤ) - ℓ - 1) / ((m - ℓ).factorial : ℚ) := by
  rw [coeff_exp_lambertWNeg_mul_rootedTreeSeries_pow hℓ hℓm, ite_eq_right (by omega)]

end LambertWPowerSeries

/-! ### Auxiliary polynomial sequence $P_n(u)$ and its exponential generating series -/

section BellinPolyP

/-- The auxiliary sequence $P_n(u) := \sum_{k=0}^{n} u \binom{n}{k} (-1)^{n - k} (k + u)^{k - 1}$
over a field $K$. -/
def bellinPolyP {K : Type*} [Field K] (n : ℕ) (u : K) : K :=
  ∑ k ∈ Finset.range (n + 1),
    u * (n.choose k : K) * (-1 : K) ^ (n - k) * (k + u) ^ ((k : ℤ) - 1)

/-- Explicit unfolding formula for `bellinPolyP`. -/
theorem bellinPolyP_def {K : Type*} [Field K] (n : ℕ) (u : K) :
    bellinPolyP n u =
      ∑ k ∈ Finset.range (n + 1),
        u * (n.choose k : K) * (-1 : K) ^ (n - k) * (k + u) ^ ((k : ℤ) - 1) := by rfl

/-- At $n = 0$ and $u \ne 0$, $P_0(u) = 1$. -/
theorem bellinPolyP_zero {K : Type*} [Field K] {u : K} (hu : u ≠ 0) :
    bellinPolyP 0 u = 1 := by
  simp [bellinPolyP_def, hu]

/-- Polynomial expansion of `bellinPolyP n u` for $u \ne 0$ separating the $k = 0$ term $(-1)^n$
so that all remaining exponents are natural numbers:
$$P_n(u) = (-1)^n + \sum_{k=1}^{n} u \binom{n}{k} (-1)^{n - k} (k + u)^{k - 1}.$$ -/
theorem bellinPolyP_eq_of_ne_zero {K : Type*} [Field K] (n : ℕ) {u : K} (hu : u ≠ 0) :
    bellinPolyP n u = (-1 : K) ^ n +
      ∑ k ∈ Finset.Icc 1 n,
        u * (n.choose k : K) * (-1 : K) ^ (n - k) * (k + u) ^ (k - 1) := by
  rw [bellinPolyP_def, range_succ_eq_insert_zero_icc, Finset.sum_insert (by simp)]
  have h0 :
      u * (n.choose 0 : K) * (-1 : K) ^ (n - 0) * (((0 : ℕ) : K) + u) ^ (((0 : ℕ) : ℤ) - 1) =
        (-1 : K) ^ n := by
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, Nat.cast_zero, zero_add,
      zero_sub, zpow_neg_one]
    calc
      u * (-1 : K) ^ n * u⁻¹ = (-1 : K) ^ n * (u * u⁻¹) := by ring
      _ = (-1 : K) ^ n := by rw [mul_inv_cancel₀ hu, mul_one]
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hexp : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast]

/-- **Exponential generating series of $P_n(u)$**: over any field $K$ of characteristic zero, for
every $u \in K \setminus \{0\}$,
$$\sum_{n \ge 0} \frac{P_n(u)}{n!} X^n = e^{-X} e^{-u W(-X)}.$$ -/
theorem mk_bellinPolyP_div_factorial {K : Type*} [Field K] [CharZero K] {u : K} (hu : u ≠ 0) :
    PowerSeries.mk (fun n ↦ bellinPolyP n u / (n.factorial : K)) =
      (PowerSeries.exp K).subst (-PowerSeries.X) * expNegMulLambertWNeg u := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, subst_neg_X_eq_rescale,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.rescale (-1 : K) (PowerSeries.exp K)) *
        PowerSeries.coeff j (expNegMulLambertWNeg u)),
    bellinPolyP_def, div_eq_mul_inv, Finset.sum_mul]
  conv_rhs => rw [← Finset.sum_range_reflect _ (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub1 : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := by omega
  rw [hsub1, hsub2, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    coeff_expNegMulLambertWNeg_field hu k]
  simp only [map_div₀, map_one, map_natCast]
  have hfac_n : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_k : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac_nk : ((n - k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hchoose : (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) =
      (n.factorial : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  field_simp [hfac_n, hfac_k, hfac_nk]
  rw [← hchoose]
  ring

end BellinPolyP

end Papers.arxiv_2012_06358

end
