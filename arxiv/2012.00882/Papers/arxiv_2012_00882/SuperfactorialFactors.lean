module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vignesh Raman, "The Generalized
   Superfactorial, Hyperfactorial and Primorial Functions", arXiv:2012.00882 (v1),
   https://arxiv.org/abs/2012.00882. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00882.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Order

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Prime-Power Valuations and Digit-Sum Formulas for Generalized Superfactorials

This module formalizes Section 8 of Vignesh Raman's *The Generalized Superfactorial, Hyperfactorial
and Primorial Functions* (`arXiv:2012.00882v1`) inside `namespace Papers.«arxiv-2012.00882»`:

1. **Generalized superfactorial valuation (`genSuperFactorialVal`)**: the `p`-adic valuation
   `${}^{sf}\nu_p^{(n)}(x) = \nu_p(\mathrm{sf}^{(n)}(x))`, its boundary values, degree recurrence,
   identification with `multiplicity`, and polytopic expansion via `k.factorization p`.
2. **Legendre's formula (de Polignac's formula)**: summability of `fun k ↦ x / p ^ (k + 1)` and
   expressions for `genSuperFactorialVal p 0 x` as a finite interval sum, an infinite `tsum`, and a
   `tsum` of rational floors.
3. **Polytopic expansion of `genSuperFactorialVal` (`1 ≤ n`)**: weighted sums with polytopic weights
   `polytopicNumber (n - 1) (x + 1 - i)` against `genSuperFactorialVal p 0 i`, the quotient `tsum`,
   and the rational-floor `tsum`.
4. **Shift identity across superfactorial degrees (`1 ≤ j ≤ n`)**: expressing
   `genSuperFactorialVal p n x` as a polytopic-weighted sum of `genSuperFactorialVal p (j - 1) i`.
5. **Base-`p` digit sums and Miheţ's formula**: the base-`p` digit sum `(p.digits x).sum` via
   modulo differences, the identity `(p - 1) * genSuperFactorialVal p 0 x = x - (p.digits x).sum`,
   divisibility, integer division, and rational quotient forms.
6. **Nested digit sums (`nestedDigitSum`)**: `n`-fold nested base-`p` digit sums, polytopic-weight
   and monotone-tuple representations, upper bound
   `nestedDigitSum p n x ≤ polytopicNumber (n + 1) x`, and the generalized Miheţ formula
   `(p - 1) * genSuperFactorialVal p n x = polytopicNumber (n + 1) x - nestedDigitSum p n x`.
7. **Benchmark checks**: small concrete evaluations verifying the formulas.

## Main declarations

* `genSuperFactorialVal`, `genSuperFactorialVal_def`, `genSuperFactorialVal_zero`,
  `genSuperFactorialVal_zero_right`, `genSuperFactorialVal_one_right`,
  `genSuperFactorialVal_succ`, `genSuperFactorialVal_eq_multiplicity`,
  `genSuperFactorialVal_eq_sum_polytopicNumber_mul_factorization`.
* `summable_div_pow_succ`, `genSuperFactorialVal_zero_eq_sum_Ico`,
  `genSuperFactorialVal_zero_eq_tsum`, `genSuperFactorialVal_zero_eq_tsum_ratFloor`.
* `genSuperFactorialVal_eq_sum_polytopicNumber_mul_val`,
  `genSuperFactorialVal_eq_sum_polytopicNumber_mul_tsum`,
  `genSuperFactorialVal_eq_sum_polytopicNumber_mul_tsum_ratFloor`.
* `genSuperFactorialVal_eq_sum_polytopicNumber_mul_genSuperFactorialVal`.
* `sum_digits_eq_sum_mod_sub_mod_div`, `sum_digits_rat_eq_sum_Icc`,
  `sub_one_mul_genSuperFactorialVal_zero`, `sub_one_dvd_sub_sum_digits`,
  `genSuperFactorialVal_zero_eq_sub_sum_digits_div`, `genSuperFactorialVal_zero_rat_eq`.
* `nestedDigitSum`, `nestedDigitSum_zero`, `nestedDigitSum_succ`, `nestedDigitSum_zero_right`,
  `nestedDigitSum_eq_sum_polytopicNumber`, `nestedDigitSum_le_polytopicNumber`,
  `mem_monotone_Icc_piFinset_iff`, `nestedDigitSum_eq_sum_monotone`,
  `sub_one_mul_genSuperFactorialVal_eq`, `sub_one_dvd_polytopicNumber_sub_nestedDigitSum`,
  `genSuperFactorialVal_eq_polytopicNumber_sub_nestedDigitSum_div`, `genSuperFactorialVal_rat_eq`.

## Source correspondence

From Vignesh Raman, *The Generalized Superfactorial, Hyperfactorial and Primorial Functions*,
`arXiv:2012.00882v1` (`AIOS.tex`, Section 8, lines 628–698):

* Eq. (8.1) (`\label{eq:9}`, Legendre's formula) — `summable_div_pow_succ`,
  `genSuperFactorialVal_zero_eq_sum_Ico`, `genSuperFactorialVal_zero_eq_tsum`,
  `genSuperFactorialVal_zero_eq_tsum_ratFloor`
* Definition `${}^{sf}\nu_p^{(n)}(x)` (lines 636–640) — `genSuperFactorialVal`,
  `genSuperFactorialVal_def`, `genSuperFactorialVal_succ`, `genSuperFactorialVal_eq_multiplicity`
* Theorem 8.1 (lines 642–681) — `genSuperFactorialVal_eq_sum_polytopicNumber_mul_val`,
  `genSuperFactorialVal_eq_sum_polytopicNumber_mul_tsum`,
  `genSuperFactorialVal_eq_sum_polytopicNumber_mul_tsum_ratFloor`
* Corollary 8.1.1 (lines 682–686, repaired) —
  `genSuperFactorialVal_eq_sum_polytopicNumber_mul_genSuperFactorialVal`
* Base-`p` digit sum and Miheţ's formula (lines 690–691) — `sum_digits_eq_sum_mod_sub_mod_div`,
  `sum_digits_rat_eq_sum_Icc`, `sub_one_mul_genSuperFactorialVal_zero`,
  `sub_one_dvd_sub_sum_digits`, `genSuperFactorialVal_zero_eq_sub_sum_digits_div`,
  `genSuperFactorialVal_zero_rat_eq`
* Corollary 8.1.2 (lines 693–697) — `nestedDigitSum`, `nestedDigitSum_eq_sum_polytopicNumber`,
  `nestedDigitSum_le_polytopicNumber`, `nestedDigitSum_eq_sum_monotone`,
  `sub_one_mul_genSuperFactorialVal_eq`, `sub_one_dvd_polytopicNumber_sub_nestedDigitSum`,
  `genSuperFactorialVal_eq_polytopicNumber_sub_nestedDigitSum_div`, `genSuperFactorialVal_rat_eq`

## Formalization notes

In `arXiv:2012.00882v1` Section 8, Corollary 8.1.1 (line 684) omits the `${}^{sf}$` prefix on
`\nu_p^{(j-1)}` and writes `x` instead of the summation index `i` inside `\nu_p^{(j-1)}(x)`.
That literal right-hand side evaluates to `2` at `n = 1, j = 1, p = 2, x = 2`, whereas the
left-hand side `${}^{sf}\nu_2^{(1)}(2) = \nu_2(1! \cdot 2!) = 1`. Here
`genSuperFactorialVal_eq_sum_polytopicNumber_mul_genSuperFactorialVal` formalizes the repaired
identity with `genSuperFactorialVal p (j - 1) i`. In addition, the display formula for `s_p(x)`
(line 691) writes `b` in place of the base `p`, and requires `x ≥ 1` for
`\lfloor \log_p(x) \rfloor`.
-/

public section

namespace Papers.arxiv_2012_00882

open Nat Finset

/-! ### Private combinatorial and arithmetic helpers -/

private lemma sum_Icc_polytopicNumber_sub_add {r i x : ℕ} (hix : i ≤ x) :
    (∑ y ∈ Finset.Icc i x, polytopicNumber r (y + 1 - i)) =
      polytopicNumber (r + 1) (x + 1 - i) := by
  rw [polytopicNumber_succ_eq_sum]
  refine Finset.sum_nbij' (fun y ↦ y + 1 - i) (fun m ↦ i + m - 1) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_Icc] at hy ⊢
    omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm ⊢
    omega
  · intro y hy
    simp only [Finset.mem_Icc] at hy
    omega
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    omega
  · intro _ _; rfl

private lemma sum_Icc_swap_mul {f : ℕ → ℕ → ℕ} {g : ℕ → ℕ} (x : ℕ) :
    (∑ i ∈ Finset.Icc 1 x, ∑ j ∈ Finset.Icc 1 i, f i j * g j) =
      ∑ j ∈ Finset.Icc 1 x, (∑ i ∈ Finset.Icc j x, f i j) * g j := by
  have h1 :
      (∑ i ∈ Finset.Icc 1 x, ∑ j ∈ Finset.Icc 1 i, f i j * g j) =
        ∑ a ∈ (Finset.Icc 1 x).sigma fun i ↦ Finset.Icc 1 i, f a.1 a.2 * g a.2 := by
    rw [Finset.sum_sigma']
  have hswap :
      (∑ a ∈ (Finset.Icc 1 x).sigma fun i ↦ Finset.Icc 1 i, f a.1 a.2 * g a.2) =
        ∑ b ∈ (Finset.Icc 1 x).sigma fun j ↦ Finset.Icc j x, f b.2 b.1 * g b.1 := by
    refine Finset.sum_nbij' (fun a ↦ ⟨a.2, a.1⟩) (fun b ↦ ⟨b.2, b.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_sigma, Finset.mem_Icc] at ha ⊢
      omega
    · intro b hb
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hb ⊢
      omega
    · intro a _; rfl
    · intro b _; rfl
    · intro a _; rfl
  have h2 :
      (∑ b ∈ (Finset.Icc 1 x).sigma fun j ↦ Finset.Icc j x, f b.2 b.1 * g b.1) =
        ∑ j ∈ Finset.Icc 1 x, ∑ i ∈ Finset.Icc j x, f i j * g j :=
    (Finset.sum_sigma' (Finset.Icc 1 x) (fun j ↦ Finset.Icc j x) fun j i ↦ f i j * g j).symm
  rw [h1, hswap, h2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul]

private lemma mod_pow_succ_eq_mul_add {p k x : ℕ} (hp : 2 ≤ p) :
    x % p ^ (k + 1) = p ^ k * ((x / p ^ k) % p) + x % p ^ k := by
  have hpk : 0 < p ^ k := pow_pos (by omega) k
  have hp0 : 0 < p := by omega
  have hlt : p ^ k * ((x / p ^ k) % p) + x % p ^ k < p ^ (k + 1) := by
    have hmod_p : (x / p ^ k) % p + 1 ≤ p := Nat.mod_lt _ hp0
    have hmul : p ^ k * ((x / p ^ k) % p) + p ^ k ≤ p ^ k * p := by
      calc
        p ^ k * ((x / p ^ k) % p) + p ^ k = p ^ k * ((x / p ^ k) % p + 1) := by ring
        _ ≤ p ^ k * p := Nat.mul_le_mul_left (p ^ k) hmod_p
    have hmod_pk : x % p ^ k < p ^ k := Nat.mod_lt _ hpk
    rw [pow_succ]
    omega
  have hdecomp : x = (p ^ k * ((x / p ^ k) % p) + x % p ^ k) + p ^ (k + 1) * (x / p ^ k / p) := by
    have hx1 : x = p ^ k * (x / p ^ k) + x % p ^ k := (Nat.div_add_mod x (p ^ k)).symm
    have hx2 : x / p ^ k = p * (x / p ^ k / p) + (x / p ^ k) % p :=
      (Nat.div_add_mod (x / p ^ k) p).symm
    calc
      x = p ^ k * (p * (x / p ^ k / p) + (x / p ^ k) % p) + x % p ^ k := by
            conv_lhs => rw [hx1, hx2]
      _ = (p ^ k * ((x / p ^ k) % p) + x % p ^ k) + p ^ (k + 1) * (x / p ^ k / p) := by
            rw [pow_succ]
            ring
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma mod_sub_mod_div_pow_eq {p k x : ℕ} (hp : 2 ≤ p) :
    (x % p ^ (k + 1) - x % p ^ k) / p ^ k = (x / p ^ k) % p := by
  rw [mod_pow_succ_eq_mul_add hp, Nat.add_sub_cancel, Nat.mul_div_right _ (pow_pos (by omega) k)]

private lemma sum_digits_eq_sum_div_pow_mod {p : ℕ} (hp : 2 ≤ p) (x : ℕ) :
    (p.digits x).sum = ∑ k ∈ Finset.range (Nat.log p x + 1), (x / p ^ k) % p := by
  induction x using Nat.strong_induction_on with | _ x ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [Nat.digits_eq_cons_digits_div hp hx, List.sum_cons]
      rcases lt_or_ge x p with hxp | hpx
      · have hdiv : x / p = 0 := Nat.div_eq_of_lt hxp
        have hlog : Nat.log p x = 0 := Nat.log_of_lt hxp
        simp [hdiv, hlog]
      · have hlt : x / p < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx) hp
        have hlog_pos : 1 ≤ Nat.log p x := Nat.log_pos hp hpx
        have hlog : Nat.log p x = Nat.log p (x / p) + 1 := by
          rw [Nat.log_div_base]
          omega
        rw [ih (x / p) hlt, ← hlog, Finset.sum_range_succ', pow_zero, Nat.div_one, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [_root_.pow_succ', Nat.div_div_eq_div_mul]

/-! ### 1. Generalized superfactorial valuation -/

/-- The `p`-adic valuation of the `n`-th degree generalized superfactorial of `x`:
`genSuperFactorialVal p n x = (genSuperFactorial n x).factorization p`. -/
def genSuperFactorialVal (p n x : ℕ) : ℕ :=
  (genSuperFactorial n x).factorization p

/-- Definitional unfolding of `genSuperFactorialVal`. -/
theorem genSuperFactorialVal_def (p n x : ℕ) :
    genSuperFactorialVal p n x = (genSuperFactorial n x).factorization p := by
  rfl

/-- Zero-th degree evaluation of `genSuperFactorialVal`:
`genSuperFactorialVal p 0 x = (x !).factorization p`. -/
theorem genSuperFactorialVal_zero (p x : ℕ) :
    genSuperFactorialVal p 0 x = (x !).factorization p := by
  rw [genSuperFactorialVal_def, genSuperFactorial_zero]

/-- `genSuperFactorialVal p n 0 = 0` for all `p, n : ℕ`. -/
@[simp, grind =]
theorem genSuperFactorialVal_zero_right (p n : ℕ) :
    genSuperFactorialVal p n 0 = 0 := by
  simp [genSuperFactorialVal]

/-- `genSuperFactorialVal p n 1 = 0` for all `p, n : ℕ`. -/
@[simp, grind =]
theorem genSuperFactorialVal_one_right (p n : ℕ) :
    genSuperFactorialVal p n 1 = 0 := by
  simp [genSuperFactorialVal]

/-- Degree recurrence for `genSuperFactorialVal`:
`genSuperFactorialVal p (n + 1) x = ∑ i ∈ Finset.Icc 1 x, genSuperFactorialVal p n i`. -/
theorem genSuperFactorialVal_succ (p n x : ℕ) :
    genSuperFactorialVal p (n + 1) x = ∑ i ∈ Finset.Icc 1 x, genSuperFactorialVal p n i := by
  rw [genSuperFactorialVal_def, genSuperFactorial_succ,
    Nat.factorization_prod_apply fun i _ ↦ genSuperFactorial_ne_zero n i]
  rfl

/-- For prime `p`, `genSuperFactorialVal p n x` equals `multiplicity p (genSuperFactorial n x)`. -/
theorem genSuperFactorialVal_eq_multiplicity {p : ℕ} (hp : p.Prime) (n x : ℕ) :
    genSuperFactorialVal p n x = multiplicity p (genSuperFactorial n x) := by
  rw [genSuperFactorialVal_def, Nat.multiplicity_eq_factorization hp]

/-- Polytopic-weighted prime-factorization expansion of `genSuperFactorialVal p n x`:
`genSuperFactorialVal p n x = ∑ k ∈ Finset.Icc 1 x, polytopicNumber n (x - k + 1) *
k.factorization p`. -/
theorem genSuperFactorialVal_eq_sum_polytopicNumber_mul_factorization (p n x : ℕ) :
    genSuperFactorialVal p n x =
      ∑ k ∈ Finset.Icc 1 x, polytopicNumber n (x - k + 1) * k.factorization p := by
  rw [genSuperFactorialVal_def, genSuperFactorial_eq_prod_pow_polytopicNumber,
    Nat.factorization_prod_apply fun k hk ↦ pow_ne_zero _ (by
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      omega)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

/-! ### 2. Legendre's formula -/

/-- For `1 < p`, the sequence `k ↦ x / p ^ (k + 1)` has finite support and is summable. -/
theorem summable_div_pow_succ (p x : ℕ) (hp : 1 < p) :
    Summable (fun k : ℕ ↦ x / p ^ (k + 1)) := by
  refine summable_of_ne_finset_zero (s := Finset.range (Nat.log p x + 1)) fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hp (by omega))

/-- Legendre's formula over `Finset.Ico 1 b` for a prime `p` and `Nat.log p x < b`. -/
theorem genSuperFactorialVal_zero_eq_sum_Ico {p : ℕ} (hp : p.Prime) {x b : ℕ}
    (hb : Nat.log p x < b) :
    genSuperFactorialVal p 0 x = ∑ k ∈ Finset.Ico 1 b, x / p ^ k := by
  rw [genSuperFactorialVal_zero, Nat.factorization_factorial hp hb]

/-- Legendre's formula for `genSuperFactorialVal p 0 x` (`p.Prime`) as an infinite sum
`∑' k : ℕ, x / p ^ (k + 1)`. -/
theorem genSuperFactorialVal_zero_eq_tsum {p : ℕ} (hp : p.Prime) (x : ℕ) :
    genSuperFactorialVal p 0 x = ∑' k : ℕ, x / p ^ (k + 1) := by
  rw [genSuperFactorialVal_zero_eq_sum_Ico hp (Nat.lt_add_of_pos_right (by decide : 0 < 2)),
    ← Finset.sum_Ico_add' _ 0 (Nat.log p x + 1) 1, Nat.Ico_zero_eq_range]
  refine (tsum_eq_sum (s := Finset.range (Nat.log p x + 1)) fun k hk ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hk
  exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hp.one_lt (by omega))

/-- Legendre's formula for prime `p` expressed with rational floor terms
`⌊(x : ℚ) / (p : ℚ) ^ (k + 1)⌋₊`. -/
theorem genSuperFactorialVal_zero_eq_tsum_ratFloor {p : ℕ} (hp : p.Prime) (x : ℕ) :
    genSuperFactorialVal p 0 x = ∑' k : ℕ, ⌊(x : ℚ) / (p : ℚ) ^ (k + 1)⌋₊ := by
  rw [genSuperFactorialVal_zero_eq_tsum hp x]
  refine tsum_congr fun k ↦ ?_
  have hcast : (p : ℚ) ^ (k + 1) = ((p ^ (k + 1) : ℕ) : ℚ) := by push_cast; rfl
  rw [hcast, Rat.natFloor_natCast_div_natCast]

/-! ### 3. Polytopic sum formula for `genSuperFactorialVal` -/

/-- For a prime `p` and `1 ≤ n`, `genSuperFactorialVal p n x` equals the polytopic-weighted
Legendre `tsum` over `i ∈ Finset.Icc 1 x`. -/
theorem genSuperFactorialVal_eq_sum_polytopicNumber_mul_tsum {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (x : ℕ) :
    genSuperFactorialVal p n x =
      ∑ i ∈ Finset.Icc 1 x, polytopicNumber (n - 1) (x + 1 - i) * ∑' k : ℕ, i / p ^ (k + 1) := by
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    rw [genSuperFactorialVal_succ, Nat.sub_self]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [polytopicNumber_zero_left, one_mul, genSuperFactorialVal_zero_eq_tsum hp i]
  | succ n hn ih =>
    rw [genSuperFactorialVal_succ]
    calc
      ∑ i ∈ Finset.Icc 1 x, genSuperFactorialVal p n i
        = ∑ i ∈ Finset.Icc 1 x,
            ∑ j ∈ Finset.Icc 1 i,
              polytopicNumber (n - 1) (i + 1 - j) * ∑' k : ℕ, j / p ^ (k + 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ih i
      _ = ∑ j ∈ Finset.Icc 1 x,
            (∑ i ∈ Finset.Icc j x, polytopicNumber (n - 1) (i + 1 - j)) *
              ∑' k : ℕ, j / p ^ (k + 1) :=
          sum_Icc_swap_mul x
      _ = ∑ j ∈ Finset.Icc 1 x,
            polytopicNumber (n + 1 - 1) (x + 1 - j) * ∑' k : ℕ, j / p ^ (k + 1) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjx : j ≤ x := (Finset.mem_Icc.mp hj).2
          rw [sum_Icc_polytopicNumber_sub_add hjx, show n - 1 + 1 = n + 1 - 1 by omega]

/-- For a prime `p` and `1 ≤ n`, `genSuperFactorialVal p n x` equals
`∑ i ∈ Finset.Icc 1 x, polytopicNumber (n - 1) (x + 1 - i) * genSuperFactorialVal p 0 i`. -/
theorem genSuperFactorialVal_eq_sum_polytopicNumber_mul_val {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (x : ℕ) :
    genSuperFactorialVal p n x =
      ∑ i ∈ Finset.Icc 1 x, polytopicNumber (n - 1) (x + 1 - i) * genSuperFactorialVal p 0 i := by
  rw [genSuperFactorialVal_eq_sum_polytopicNumber_mul_tsum hp hn x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [genSuperFactorialVal_zero_eq_tsum hp i]

/-- Rational-floor `tsum` variant of the polytopic expansion for `genSuperFactorialVal p n x`
when `p.Prime` and `1 ≤ n`. -/
theorem genSuperFactorialVal_eq_sum_polytopicNumber_mul_tsum_ratFloor {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (x : ℕ) :
    genSuperFactorialVal p n x =
      ∑ i ∈ Finset.Icc 1 x,
        polytopicNumber (n - 1) (x + 1 - i) * ∑' k : ℕ, ⌊(i : ℚ) / (p : ℚ) ^ (k + 1)⌋₊ := by
  rw [genSuperFactorialVal_eq_sum_polytopicNumber_mul_val hp hn x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [genSuperFactorialVal_zero_eq_tsum_ratFloor hp i]

/-! ### 4. Degree-shift corollary for `genSuperFactorialVal` -/

/-- For a prime `p` and `1 ≤ j ≤ n`, `genSuperFactorialVal p n x` equals the polytopic-weighted
sum of `genSuperFactorialVal p (j - 1) i` over `i ∈ Finset.Icc 1 x`. -/
theorem genSuperFactorialVal_eq_sum_polytopicNumber_mul_genSuperFactorialVal {p n j : ℕ}
    (hp : p.Prime) (hj : 1 ≤ j) (hjn : j ≤ n) (x : ℕ) :
    genSuperFactorialVal p n x =
      ∑ i ∈ Finset.Icc 1 x,
        polytopicNumber (n - j) (x + 1 - i) * genSuperFactorialVal p (j - 1) i := by
  induction j, hj using Nat.le_induction with
  | base =>
    exact genSuperFactorialVal_eq_sum_polytopicNumber_mul_val hp hjn x
  | succ j hj ih =>
    rw [ih (Nat.le_of_succ_le hjn)]
    have hstep :
        ∑ k ∈ Finset.Icc 1 x,
          polytopicNumber (n - (j + 1)) (x + 1 - k) * genSuperFactorialVal p (j + 1 - 1) k =
          ∑ i ∈ Finset.Icc 1 x,
            (∑ k ∈ Finset.Icc i x, polytopicNumber (n - (j + 1)) (x + 1 - k)) *
              genSuperFactorialVal p (j - 1) i := by
      calc
        ∑ k ∈ Finset.Icc 1 x,
            polytopicNumber (n - (j + 1)) (x + 1 - k) * genSuperFactorialVal p (j + 1 - 1) k
          = ∑ k ∈ Finset.Icc 1 x,
              ∑ i ∈ Finset.Icc 1 k,
                polytopicNumber (n - (j + 1)) (x + 1 - k) * genSuperFactorialVal p (j - 1) i := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [show j + 1 - 1 = (j - 1) + 1 by omega, genSuperFactorialVal_succ,
                Finset.mul_sum]
        _ = ∑ i ∈ Finset.Icc 1 x,
              (∑ k ∈ Finset.Icc i x, polytopicNumber (n - (j + 1)) (x + 1 - k)) *
                genSuperFactorialVal p (j - 1) i :=
            sum_Icc_swap_mul x
    rw [hstep]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hix : i ≤ x := (Finset.mem_Icc.mp hi).2
    have hsum :
        (∑ k ∈ Finset.Icc i x, polytopicNumber (n - (j + 1)) (x + 1 - k)) =
          polytopicNumber (n - j) (x + 1 - i) := by
      rw [show n - j = n - (j + 1) + 1 by omega, polytopicNumber_succ_eq_sum]
      refine Finset.sum_nbij' (fun k ↦ x + 1 - k) (fun m ↦ x + 1 - m) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm ⊢
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        omega
      · intro _ _; rfl
    rw [hsum]

/-! ### 5. Base-`p` digit sum and Miheţ's formula -/

/-- Expression of the base-`p` digit sum `(p.digits x).sum` via modulo differences for `2 ≤ p`. -/
theorem sum_digits_eq_sum_mod_sub_mod_div {p : ℕ} (hp : 2 ≤ p) (x : ℕ) :
    (p.digits x).sum =
      ∑ k ∈ Finset.range (Nat.log p x + 1), (x % p ^ (k + 1) - x % p ^ k) / p ^ k := by
  rw [sum_digits_eq_sum_div_pow_mod hp x]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (mod_sub_mod_div_pow_eq hp).symm

/-- Rational identity for the base-`p` digit sum over `Finset.Icc 0 (Nat.log p x)` for `2 ≤ p`
and `1 ≤ x`. -/
theorem sum_digits_rat_eq_sum_Icc {p : ℕ} (hp : 2 ≤ p) {x : ℕ} (hx : 1 ≤ x) :
    ((p.digits x).sum : ℚ) =
      ∑ k ∈ Finset.Icc 0 (Nat.log p x),
        (1 / (p : ℚ) ^ k) * (((x % p ^ (k + 1) : ℕ) : ℚ) - ((x % p ^ k : ℕ) : ℚ)) := by
  have hlen : (p.digits x).length = Nat.log p x + 1 := Nat.length_digits p x hp (by omega)
  rw [sum_digits_eq_sum_mod_sub_mod_div hp x, ← hlen, hlen,
    ← Finset.Ico_add_one_right_eq_Icc, Nat.Ico_zero_eq_range, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmod_nat :
      x % p ^ (k + 1) = p ^ k * ((x % p ^ (k + 1) - x % p ^ k) / p ^ k) + x % p ^ k := by
    rw [mod_sub_mod_div_pow_eq hp, ← mod_pow_succ_eq_mul_add hp]
  have hmod_rat :
      ((x % p ^ (k + 1) : ℕ) : ℚ) =
        (p : ℚ) ^ k * (((x % p ^ (k + 1) - x % p ^ k) / p ^ k : ℕ) : ℚ) +
          ((x % p ^ k : ℕ) : ℚ) := by
    exact_mod_cast hmod_nat
  have hpq : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (by positivity)
  field_simp
  linarith

/-- Miheţ's product identity for prime `p`:
`(p - 1) * genSuperFactorialVal p 0 x = x - (p.digits x).sum`. -/
theorem sub_one_mul_genSuperFactorialVal_zero {p : ℕ} (hp : p.Prime) (x : ℕ) :
    (p - 1) * genSuperFactorialVal p 0 x = x - (p.digits x).sum := by
  rw [genSuperFactorialVal_zero, Nat.sub_one_mul_factorization_factorial hp]

/-- Divisibility consequence of Miheţ's formula for prime `p`: `p - 1 ∣ x - (p.digits x).sum`. -/
theorem sub_one_dvd_sub_sum_digits {p : ℕ} (hp : p.Prime) (x : ℕ) :
    p - 1 ∣ x - (p.digits x).sum :=
  ⟨genSuperFactorialVal p 0 x, (sub_one_mul_genSuperFactorialVal_zero hp x).symm⟩

/-- Integer-division form of Miheţ's formula for prime `p`:
`genSuperFactorialVal p 0 x = (x - (p.digits x).sum) / (p - 1)`. -/
theorem genSuperFactorialVal_zero_eq_sub_sum_digits_div {p : ℕ} (hp : p.Prime) (x : ℕ) :
    genSuperFactorialVal p 0 x = (x - (p.digits x).sum) / (p - 1) := by
  rw [← sub_one_mul_genSuperFactorialVal_zero hp x,
    Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hp.one_lt)]

/-- Rational quotient form of Miheţ's formula for `genSuperFactorialVal p 0 x` (`p.Prime`). -/
theorem genSuperFactorialVal_zero_rat_eq {p : ℕ} (hp : p.Prime) (x : ℕ) :
    (genSuperFactorialVal p 0 x : ℚ) = ((x : ℚ) - ((p.digits x).sum : ℚ)) / ((p : ℚ) - 1) := by
  have hmul : (((p - 1) * genSuperFactorialVal p 0 x : ℕ) : ℚ) =
      ((x - (p.digits x).sum : ℕ) : ℚ) := by
    exact_mod_cast sub_one_mul_genSuperFactorialVal_zero hp x
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hsum_le : (p.digits x).sum ≤ x := Nat.digit_sum_le p x
  rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_sub hsum_le, Nat.cast_one] at hmul
  have hpq : (p : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
    linarith
  exact eq_div_of_mul_eq hpq (by linarith)

/-! ### 6. Nested base-`p` digit sums and generalized Miheţ formula -/

/-- The `n`-fold nested base-`p` digit sum:
`nestedDigitSum p 0 x = (p.digits x).sum` and
`nestedDigitSum p (n + 1) x = ∑ a ∈ Finset.Icc 1 x, nestedDigitSum p n a`. -/
def nestedDigitSum (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => (p.digits x).sum
  | n + 1, x => ∑ a ∈ Finset.Icc 1 x, nestedDigitSum p n a

/-- Base degree of `nestedDigitSum`: `nestedDigitSum p 0 x = (p.digits x).sum`. -/
@[simp, grind =]
theorem nestedDigitSum_zero (p x : ℕ) : nestedDigitSum p 0 x = (p.digits x).sum := by
  rfl

/-- Recursive step of `nestedDigitSum`. -/
theorem nestedDigitSum_succ (p n x : ℕ) :
    nestedDigitSum p (n + 1) x = ∑ a ∈ Finset.Icc 1 x, nestedDigitSum p n a := by
  rfl

/-- `nestedDigitSum p n 0 = 0` for all `p, n : ℕ`. -/
@[simp, grind =]
theorem nestedDigitSum_zero_right (p n : ℕ) : nestedDigitSum p n 0 = 0 := by
  cases n <;> simp [nestedDigitSum]

/-- Polytopic-weighted sum formula for `nestedDigitSum` (`1 ≤ n`). -/
theorem nestedDigitSum_eq_sum_polytopicNumber {p n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    nestedDigitSum p n x =
      ∑ i ∈ Finset.Icc 1 x, polytopicNumber (n - 1) (x + 1 - i) * (p.digits i).sum := by
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    simp [nestedDigitSum_succ, nestedDigitSum_zero]
  | succ n hn ih =>
    rw [nestedDigitSum_succ]
    calc
      ∑ a ∈ Finset.Icc 1 x, nestedDigitSum p n a
        = ∑ a ∈ Finset.Icc 1 x,
            ∑ i ∈ Finset.Icc 1 a, polytopicNumber (n - 1) (a + 1 - i) * (p.digits i).sum := by
          refine Finset.sum_congr rfl fun a _ ↦ ih a
      _ = ∑ i ∈ Finset.Icc 1 x,
            (∑ a ∈ Finset.Icc i x, polytopicNumber (n - 1) (a + 1 - i)) * (p.digits i).sum :=
          sum_Icc_swap_mul x
      _ = ∑ i ∈ Finset.Icc 1 x, polytopicNumber (n + 1 - 1) (x + 1 - i) * (p.digits i).sum := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hix : i ≤ x := (Finset.mem_Icc.mp hi).2
          rw [sum_Icc_polytopicNumber_sub_add hix, show n - 1 + 1 = n + 1 - 1 by omega]

/-- Upper bound `nestedDigitSum p n x ≤ polytopicNumber (n + 1) x`. -/
theorem nestedDigitSum_le_polytopicNumber (p n x : ℕ) :
    nestedDigitSum p n x ≤ polytopicNumber (n + 1) x := by
  induction n generalizing x with
  | zero =>
    rw [nestedDigitSum_zero]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [polytopicNumber_one_left (Nat.pos_of_ne_zero hx)]
      exact Nat.digit_sum_le p x
  | succ n ih =>
    rw [nestedDigitSum_succ, polytopicNumber_succ_eq_sum]
    exact Finset.sum_le_sum fun a _ ↦ ih a

/-- Membership equivalence for monotone tuples in `Fintype.piFinset` over `Finset.Icc 1 x`
for `1 ≤ n`. -/
theorem mem_monotone_Icc_piFinset_iff {n x : ℕ} (hn : 1 ≤ n) (a : Fin n → ℕ) :
    a ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 x).filter Monotone ↔
      1 ≤ a ⟨0, hn⟩ ∧ Monotone a ∧ a ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ≤ x := by
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨hmem, hmono⟩
    exact ⟨(hmem ⟨0, hn⟩).1, hmono, (hmem ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).2⟩
  · rintro ⟨h0, hmono, hlast⟩
    refine ⟨fun i ↦ ⟨?_, ?_⟩, hmono⟩
    · exact h0.trans (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le i.1)))
    · exact (hmono (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt i.isLt))).trans hlast

/-- Representation of `nestedDigitSum p n x` (`1 ≤ n`) as the sum of `(p.digits (a 0)).sum` over
all monotone `n`-tuples `1 ≤ a 0 ≤ a 1 ≤ ... ≤ a (n - 1) ≤ x`. -/
theorem nestedDigitSum_eq_sum_monotone {p n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    nestedDigitSum p n x =
      ∑ a ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 x).filter Monotone,
        (p.digits (a ⟨0, hn⟩)).sum := by
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    rw [nestedDigitSum_succ]
    refine Finset.sum_nbij' (fun i _ ↦ i) (fun a ↦ a ⟨0, Nat.zero_lt_one⟩) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
      exact ⟨fun _ ↦ Finset.mem_Icc.mp hi, monotone_const⟩
    · intro a ha
      simp only [Finset.mem_filter, Fintype.mem_piFinset] at ha
      exact ha.1 ⟨0, Nat.zero_lt_one⟩
    · intro _ _; rfl
    · intro a _
      ext k
      rw [Fin.eq_zero k]
      rfl
    · intro _ _; rfl
  | succ n hn ih =>
    rw [nestedDigitSum_succ]
    have hsigma :
        ∑ y ∈ Finset.Icc 1 x, nestedDigitSum p n y =
          ∑ q ∈ (Finset.Icc 1 x).sigma
            (fun y ↦ (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 y).filter Monotone),
              (p.digits (q.2 ⟨0, hn⟩)).sum := by
      have hsum :
          ∑ q ∈ (Finset.Icc 1 x).sigma
            (fun y ↦ (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 y).filter Monotone),
              (p.digits (q.2 ⟨0, hn⟩)).sum =
            ∑ y ∈ Finset.Icc 1 x,
              ∑ b ∈ (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 y).filter Monotone,
                (p.digits (b ⟨0, hn⟩)).sum := by
        symm
        exact Finset.sum_sigma' (Finset.Icc 1 x)
          (fun y ↦ (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 y).filter Monotone)
          fun _ b ↦ (p.digits (b ⟨0, hn⟩)).sum
      rw [hsum]
      refine Finset.sum_congr rfl fun y _ ↦ ih y
    rw [hsigma]
    refine Finset.sum_nbij' (fun q ↦ Fin.snoc q.2 q.1)
      (fun a ↦ ⟨a (Fin.last n), fun i ↦ a i.castSucc⟩) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_Icc] at hq ⊢
      rcases hq with ⟨⟨hy1, hyx⟩, hqmem, hqmono⟩
      refine ⟨?_, ?_⟩
      · intro k
        cases k using Fin.lastCases with
        | last => simpa [Fin.snoc_last] using ⟨hy1, hyx⟩
        | cast i =>
          have hi := hqmem i
          simpa [Fin.snoc_castSucc] using ⟨hi.1, hi.2.trans hyx⟩
      · intro i j hij
        cases j using Fin.lastCases with
        | last =>
          cases i using Fin.lastCases with
          | last => exact le_rfl
          | cast i' =>
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact (hqmem i').2
        | cast j' =>
          cases i using Fin.lastCases with
          | last =>
            exfalso
            have hval : n ≤ j'.1 := Fin.le_iff_val_le_val.mp hij
            omega
          | cast i' =>
            simp only [Fin.snoc_castSucc]
            exact hqmono (Fin.castSucc_le_castSucc_iff.mp hij)
    · intro a ha
      simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_Icc] at ha ⊢
      rcases ha with ⟨hamem, hamono⟩
      refine ⟨hamem (Fin.last n), ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩⟩
      · exact ⟨(hamem i.castSucc).1, hamono (Fin.le_last i.castSucc)⟩
      · exact hamono (Fin.castSucc_le_castSucc_iff.mpr hij)
    · intro q _
      refine Sigma.ext (by simp [Fin.snoc_last]) (heq_of_eq ?_)
      ext i
      simp [Fin.snoc_castSucc]
    · intro a _
      ext k
      cases k using Fin.lastCases <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
    · intro q _
      have h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) = Fin.castSucc ⟨0, hn⟩ := rfl
      rw [h0, Fin.snoc_castSucc]

private lemma sub_one_mul_genSuperFactorialVal_add_nestedDigitSum {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (x : ℕ) :
    (p - 1) * genSuperFactorialVal p n x + nestedDigitSum p n x = polytopicNumber (n + 1) x := by
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    rw [genSuperFactorialVal_succ, nestedDigitSum_succ, Finset.mul_sum,
      ← Finset.sum_add_distrib, polytopicNumber_succ_eq_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    rw [nestedDigitSum_zero, sub_one_mul_genSuperFactorialVal_zero hp a,
      Nat.sub_add_cancel (Nat.digit_sum_le p a), polytopicNumber_one_left ha1]
  | succ n hn ih =>
    rw [genSuperFactorialVal_succ, nestedDigitSum_succ, Finset.mul_sum,
      ← Finset.sum_add_distrib, polytopicNumber_succ_eq_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ih a

/-- Generalized Miheţ product identity for prime `p` and `1 ≤ n`:
`(p - 1) * genSuperFactorialVal p n x = polytopicNumber (n + 1) x - nestedDigitSum p n x`. -/
theorem sub_one_mul_genSuperFactorialVal_eq {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (x : ℕ) :
    (p - 1) * genSuperFactorialVal p n x = polytopicNumber (n + 1) x - nestedDigitSum p n x :=
  Nat.eq_sub_of_add_eq (sub_one_mul_genSuperFactorialVal_add_nestedDigitSum hp hn x)

/-- Divisibility consequence of the generalized Miheţ identity for prime `p` and `1 ≤ n`:
`p - 1 ∣ polytopicNumber (n + 1) x - nestedDigitSum p n x`. -/
theorem sub_one_dvd_polytopicNumber_sub_nestedDigitSum {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (x : ℕ) :
    p - 1 ∣ polytopicNumber (n + 1) x - nestedDigitSum p n x :=
  ⟨genSuperFactorialVal p n x, (sub_one_mul_genSuperFactorialVal_eq hp hn x).symm⟩

/-- Integer-division form of the generalized Miheţ identity for prime `p` and `1 ≤ n`:
`genSuperFactorialVal p n x = (polytopicNumber (n + 1) x - nestedDigitSum p n x) / (p - 1)`. -/
theorem genSuperFactorialVal_eq_polytopicNumber_sub_nestedDigitSum_div {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (x : ℕ) :
    genSuperFactorialVal p n x = (polytopicNumber (n + 1) x - nestedDigitSum p n x) / (p - 1) := by
  rw [← sub_one_mul_genSuperFactorialVal_eq hp hn x,
    Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hp.one_lt)]

/-- Rational quotient form of the generalized Miheţ identity for prime `p` and `1 ≤ n`. -/
theorem genSuperFactorialVal_rat_eq {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (x : ℕ) :
    (genSuperFactorialVal p n x : ℚ) =
      ((polytopicNumber (n + 1) x : ℚ) - (nestedDigitSum p n x : ℚ)) / ((p : ℚ) - 1) := by
  have hmul : (((p - 1) * genSuperFactorialVal p n x : ℕ) : ℚ) =
      ((polytopicNumber (n + 1) x - nestedDigitSum p n x : ℕ) : ℚ) := by
    exact_mod_cast sub_one_mul_genSuperFactorialVal_eq hp hn x
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hle : nestedDigitSum p n x ≤ polytopicNumber (n + 1) x :=
    nestedDigitSum_le_polytopicNumber p n x
  rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_sub hle, Nat.cast_one] at hmul
  have hpq : (p : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
    linarith
  exact eq_div_of_mul_eq hpq (by linarith)

/-! ### 7. Concrete benchmark evaluations -/

/-- Benchmark evaluation of Legendre/Miheţ formula at `p = 2, n = 0, x = 3`:
`genSuperFactorialVal 2 0 3 = 1`. -/
theorem genSuperFactorialVal_two_zero_three : genSuperFactorialVal 2 0 3 = 1 := by
  rw [genSuperFactorialVal_zero_eq_sub_sum_digits_div Nat.prime_two 3]
  decide

/-- Benchmark evaluation at `p = 2, n = 1, x = 3`: `genSuperFactorialVal 2 1 3 = 2`. -/
theorem genSuperFactorialVal_two_one_three : genSuperFactorialVal 2 1 3 = 2 := by
  rw [genSuperFactorialVal_eq_polytopicNumber_sub_nestedDigitSum_div Nat.prime_two (by decide) 3,
    polytopicNumber_def]
  decide

/-- Benchmark evaluation at `p = 2, n = 2, x = 3`: `genSuperFactorialVal 2 2 3 = 3`. -/
theorem genSuperFactorialVal_two_two_three : genSuperFactorialVal 2 2 3 = 3 := by
  rw [genSuperFactorialVal_eq_polytopicNumber_sub_nestedDigitSum_div Nat.prime_two (by decide) 3,
    polytopicNumber_def]
  decide

/-- Benchmark evaluation at `p = 3, n = 1, x = 5`: `genSuperFactorialVal 3 1 5 = 3`. -/
theorem genSuperFactorialVal_three_one_five : genSuperFactorialVal 3 1 5 = 3 := by
  rw [genSuperFactorialVal_eq_polytopicNumber_sub_nestedDigitSum_div Nat.prime_three (by decide) 5,
    polytopicNumber_def]
  decide

/-- Benchmark verification at `p = 2, n = 3, x = 4`:
`genSuperFactorialVal 2 3 4 = 12`. -/
theorem genSuperFactorialVal_two_three_four : genSuperFactorialVal 2 3 4 = 12 := by
  rw [genSuperFactorialVal_eq_polytopicNumber_sub_nestedDigitSum_div Nat.prime_two (by decide) 4,
    polytopicNumber_def]
  decide

/-- Benchmark check for `nestedDigitSum` at `p = 2, n = 2, x = 3`:
`nestedDigitSum 2 2 3 = 7`. -/
theorem nestedDigitSum_two_two_three : nestedDigitSum 2 2 3 = 7 := by
  decide

/-- Benchmark evaluation of the polytopic valuation sum at `p = 2, n = 2, x = 3`. -/
theorem sum_polytopicNumber_mul_val_two_two_three :
    ∑ i ∈ Finset.Icc 1 3, polytopicNumber 1 (3 + 1 - i) * genSuperFactorialVal 2 0 i = 3 := by
  rw [← genSuperFactorialVal_eq_sum_polytopicNumber_mul_val Nat.prime_two (by decide : 1 ≤ 2) 3]
  exact genSuperFactorialVal_two_two_three

/-- Benchmark evaluation of the shifted-degree polytopic valuation sum at
`p = 2, n = 3, j = 2, x = 4`. -/
theorem sum_polytopicNumber_mul_genSuperFactorialVal_two_three_two_four :
    ∑ i ∈ Finset.Icc 1 4,
      polytopicNumber (3 - 2) (4 + 1 - i) * genSuperFactorialVal 2 (2 - 1) i = 12 := by
  rw [← genSuperFactorialVal_eq_sum_polytopicNumber_mul_genSuperFactorialVal
    Nat.prime_two (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) 4]
  exact genSuperFactorialVal_two_three_four

end Papers.arxiv_2012_00882
