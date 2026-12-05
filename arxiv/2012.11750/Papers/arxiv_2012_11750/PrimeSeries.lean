module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Juan Luis Varona, "A Couple of Transcendental Prime-Representing Constants", arXiv:2012.11750v2,
https://arxiv.org/abs/2012.11750 (Amer. Math. Monthly 128 (2021), no. 10, 922–928;
DOI: 10.1080/00029890.2021.1977885). Original paper copyright (c) 2020 Juan Luis Varona, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Positivity

/-!
# Prime-Representing Series, Preliminary Lemma, and Scale Functions (`arXiv:2012.11750v2`)

Formalization of the prime-representing series machinery from Sections 1 and 2 of
Juan Luis Varona, *A Couple of Transcendental Prime-Representing Constants*
(`main.tex`, `arXiv:2012.11750v2`):

1. **Bertrand's prime upper bound**: `p_{k + 1} ≤ 2 ^ (k + 1)` via
   `Nat.exists_prime_lt_and_le_two_mul` and `Nat.nth_prime_zero_eq_two`.
2. **General prime series `primeSeries`**: positivity, transitive divisibility, and summability
   under eventual growth `2 ^ (k + 1) * f (k - 1) ≤ f k` from any threshold `N ≥ 2`.
3. **Tail bounds, rational partial sums, irrationality, and floor extraction**: sharp termwise tail
   bounds, positivity, geometric upper bound `1 / 2 + 1 / 2 ^ (n + 2) < 1`, partial-sum error
   identities, a general tail-smallness irrationality criterion, general floor-sum extraction
   `floor_mul_primeSeries_eq_sum`, and consecutive recurrence extraction
   `prime_eq_floor_sub_mul_floor_of_eq_sum`.
4. **Preliminary Lemma**: `primeSeries_floor_one`, `primeSeries_recurrence`,
   `primeSeries_recurrence_real`, and `preliminary_lemma`.
5. **Minimal admissible scale function**: `minimalPrimeScale` (`f(1) = 1`,
   `f(k) = 2 ^ (3 + 4 + ⋯ + (k + 1))` for `k > 1`) with evaluation lemmas, admissibility, and
   minimality among all admissible scales.
6. **Hardy–Wright examples** (Eq. (1) and Eq. (2)): `hardyWrightConstOne` and
   `hardyWrightConstTwo`.
7. **Section 2 remark scale functions**: growth and divisibility lemmas for `r ^ k * a ^ (m ^ k)`
   and `r ^ k * a ^ (k!)`, including the exact threshold `8 ≤ r * a` at `k = 2`.

## Main declarations

- `Papers.arxiv_2012_11750.nth_prime_le_two_pow`,
  `Papers.arxiv_2012_11750.nth_prime_sub_one_le_two_pow`
- `Papers.arxiv_2012_11750.primeSeries`, `Papers.arxiv_2012_11750.primeSeries_def`,
  `Papers.arxiv_2012_11750.primeSeries_congr`, `Papers.arxiv_2012_11750.pos_of_ge_two_pow_mul`,
  `Papers.arxiv_2012_11750.dvd_of_dvd_succ`,
  `Papers.arxiv_2012_11750.summable_primeSeries_of_eventually_ge_two_pow_mul`,
  `Papers.arxiv_2012_11750.summable_primeSeries_of_ge_two_pow_mul`
- `Papers.arxiv_2012_11750.primeSeries_tail_first_term_le`,
  `Papers.arxiv_2012_11750.primeSeries_tail_term_le`,
  `Papers.arxiv_2012_11750.primeSeries_tail_pos`, `Papers.arxiv_2012_11750.primeSeries_tail_le`,
  `Papers.arxiv_2012_11750.primeSeries_tail_lt_one`,
  `Papers.arxiv_2012_11750.abs_primeSeries_sub_div_eq_tail`,
  `Papers.arxiv_2012_11750.irrational_primeSeries_of_tail_lt`,
  `Papers.arxiv_2012_11750.floor_mul_primeSeries_eq_sum`,
  `Papers.arxiv_2012_11750.prime_eq_floor_sub_mul_floor_of_eq_sum`
- `Papers.arxiv_2012_11750.primeSeries_floor_one`, `Papers.arxiv_2012_11750.primeSeries_recurrence`,
  `Papers.arxiv_2012_11750.primeSeries_recurrence_real`, `Papers.arxiv_2012_11750.preliminary_lemma`
- `Papers.arxiv_2012_11750.minimalPrimeScale`, `Papers.arxiv_2012_11750.minimalPrimeScale_def`,
  `Papers.arxiv_2012_11750.minimalPrimeScale_one`, `Papers.arxiv_2012_11750.minimalPrimeScale_two`,
  `minimalPrimeScale_three`, `minimalPrimeScale_succ`,
  `minimalPrimeScale_pos`, `minimalPrimeScale_growth`,
  `Papers.arxiv_2012_11750.minimalPrimeScale_dvd`,
  `Papers.arxiv_2012_11750.minimalPrimeScale_le_of_admissible`,
  `Papers.arxiv_2012_11750.minimalPrimeScale_tail_term_three_gt`
- `Papers.arxiv_2012_11750.hardyWrightConstOne`, `Papers.arxiv_2012_11750.hardyWrightConstOne_def`,
  `Papers.arxiv_2012_11750.hardyWrightConstOne_eq_primeSeries`,
  `Papers.arxiv_2012_11750.hardyWrightConstOne_prime_recurrence`,
  `Papers.arxiv_2012_11750.hardyWrightConstTwo`, `Papers.arxiv_2012_11750.hardyWrightConstTwo_def`,
  `Papers.arxiv_2012_11750.hardyWrightConstTwo_eq_primeSeries`,
  `Papers.arxiv_2012_11750.hardyWrightConstTwo_floor_one`,
  `Papers.arxiv_2012_11750.hardyWrightConstTwo_prime_recurrence`,
  `Papers.arxiv_2012_11750.hardyWrightConstTwo_prime_recurrence_of_three_le`,
  `Papers.arxiv_2012_11750.hardyWrightConstTwo_two_n_one_ne`
- `Papers.arxiv_2012_11750.powMulPowPow_growth`, `Papers.arxiv_2012_11750.powMulPowPow_dvd`,
  `Papers.arxiv_2012_11750.powMulPowFactorial_growth_iff_at_two`,
  `Papers.arxiv_2012_11750.powMulPowFactorial_growth_of_three_le`,
  `Papers.arxiv_2012_11750.powMulPowFactorial_growth_of_eight_le`,
  `Papers.arxiv_2012_11750.powMulPowFactorial_dvd`

## Source correspondence

All references are to `main.tex` (`arXiv:2012.11750v2`):
- Section 1 (Eq. (1), Eq. (2), lines 115–127):
  `Papers.arxiv_2012_11750.hardyWrightConstOne`,
  `Papers.arxiv_2012_11750.hardyWrightConstOne_prime_recurrence`,
  `Papers.arxiv_2012_11750.hardyWrightConstTwo`,
  `Papers.arxiv_2012_11750.hardyWrightConstTwo_floor_one`,
  `Papers.arxiv_2012_11750.hardyWrightConstTwo_prime_recurrence`,
  `Papers.arxiv_2012_11750.hardyWrightConstTwo_prime_recurrence_of_three_le`,
  `Papers.arxiv_2012_11750.hardyWrightConstTwo_two_n_one_ne`.
- Section 2, Bertrand bound (lines 192, 214): `Papers.arxiv_2012_11750.nth_prime_le_two_pow`,
  `Papers.arxiv_2012_11750.nth_prime_sub_one_le_two_pow`.
- Section 2, Preliminary Lemma (lines 194–205): `Papers.arxiv_2012_11750.primeSeries`,
  `Papers.arxiv_2012_11750.primeSeries_floor_one`, `Papers.arxiv_2012_11750.primeSeries_recurrence`,
  `Papers.arxiv_2012_11750.primeSeries_recurrence_real`,
  `Papers.arxiv_2012_11750.preliminary_lemma`.
- Section 2, Proof of Preliminary Lemma (lines 207–247):
  `Papers.arxiv_2012_11750.primeSeries_tail_first_term_le`,
  `Papers.arxiv_2012_11750.primeSeries_tail_term_le`,
  `Papers.arxiv_2012_11750.primeSeries_tail_pos`, `Papers.arxiv_2012_11750.primeSeries_tail_le`,
  `Papers.arxiv_2012_11750.primeSeries_tail_lt_one`,
  `Papers.arxiv_2012_11750.abs_primeSeries_sub_div_eq_tail`,
  `Papers.arxiv_2012_11750.irrational_primeSeries_of_tail_lt`,
  `Papers.arxiv_2012_11750.floor_mul_primeSeries_eq_sum`,
  `Papers.arxiv_2012_11750.prime_eq_floor_sub_mul_floor_of_eq_sum`.
- Section 2, minimal scale and remarks (lines 249–255):
  `Papers.arxiv_2012_11750.minimalPrimeScale`,
  `Papers.arxiv_2012_11750.minimalPrimeScale_le_of_admissible`,
  `Papers.arxiv_2012_11750.powMulPowPow_growth`, `Papers.arxiv_2012_11750.powMulPowPow_dvd`,
  `Papers.arxiv_2012_11750.powMulPowFactorial_growth_iff_at_two`,
  `Papers.arxiv_2012_11750.powMulPowFactorial_growth_of_three_le`,
  `Papers.arxiv_2012_11750.powMulPowFactorial_growth_of_eight_le`,
  `Papers.arxiv_2012_11750.powMulPowFactorial_dvd`.

## Formalization notes

- In Eq. (2) (`main.tex` lines 122–127), the displayed formula omits the restriction `n ≥ 2` (or
  `r ≥ 3`). At `r = 2, n = 1`, the right-hand side evaluates to `0 ≠ 2 = p_1`
  (`Papers.arxiv_2012_11750.hardyWrightConstTwo_two_n_one_ne`), while the recurrence holds for all
  `r ≥ 2, n ≥ 2` (`Papers.arxiv_2012_11750.hardyWrightConstTwo_prime_recurrence`) and for all
  `r ≥ 3, n ≥ 1` (`Papers.arxiv_2012_11750.hardyWrightConstTwo_prime_recurrence_of_three_le`).
- In the proof of the Preliminary Lemma (`main.tex` lines 224–231), the text estimates
  `f(n) / f(k) * p_k ≤ 2 ^ (-k - 3)` for `k > n + 1` and sums to `1 / 2 + 1 / 2 ^ (n + 4) < 1`.
  For the minimal admissible function `minimalPrimeScale` at `n = 1, k = 3`,
  `f(1) / f(3) * p_3 = 5 / 128 > 1 / 64 = 2 ^ (-3 - 3)`
  (`Papers.arxiv_2012_11750.minimalPrimeScale_tail_term_three_gt`). The sharp bound
  `2 ^ (-(k + 1))` holds for all `k ≥ n + 2` (`Papers.arxiv_2012_11750.primeSeries_tail_term_le`)
  and gives the tail bound `1 / 2 + 1 / 2 ^ (n + 2) < 1`
  (`primeSeries_tail_le`, `primeSeries_tail_lt_one`),
  leaving the Preliminary Lemma statement valid.
- In the remark on `main.tex` lines 253–255, it is stated that `f(k) = r ^ k * a ^ (k!)` satisfies
  the growth condition of the Preliminary Lemma for all `r, a ≥ 2`. At `k = 2`,
  `2 ^ 3 * f(1) ≤ f(2)` holds if and only if `8 ≤ r * a`
  (`Papers.arxiv_2012_11750.powMulPowFactorial_growth_iff_at_two`), so it fails when `r * a < 8`
  (for example `r = a = 2`), while holding for all `k ≥ 3` whenever `r, a ≥ 2`
  (`Papers.arxiv_2012_11750.powMulPowFactorial_growth_of_three_le`).
-/

@[expose] public section

namespace Papers.arxiv_2012_11750

section Bertrand

/-- Bertrand's upper bound on the `(k + 1)`-st prime (`Nat.nth Nat.Prime k`):
`Nat.nth Nat.Prime k ≤ 2 ^ (k + 1)`. -/
theorem nth_prime_le_two_pow (k : ℕ) : Nat.nth Nat.Prime k ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ k ih =>
    have hpk : Nat.nth Nat.Prime k ≠ 0 := (Nat.prime_nth_prime k).ne_zero
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime k) hpk
    have hnth : Nat.nth Nat.Prime (k + 1) ≤ p :=
      (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hp).mpr hlt
    calc
      Nat.nth Nat.Prime (k + 1) ≤ p := hnth
      _ ≤ 2 * Nat.nth Nat.Prime k := hle
      _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1 + 1) := by rw [← pow_succ']

/-- One-indexed Bertrand upper bound: for `1 ≤ k`, `Nat.nth Nat.Prime (k - 1) ≤ 2 ^ k`. -/
theorem nth_prime_sub_one_le_two_pow {k : ℕ} (hk : 1 ≤ k) :
    Nat.nth Nat.Prime (k - 1) ≤ 2 ^ k := by
  have h := nth_prime_le_two_pow (k - 1)
  rwa [Nat.sub_add_cancel hk] at h

end Bertrand

section PrimeSeries

/-- The prime-representing series `∑_{k = 1}^∞ p_k / f(k)`, indexed over `k : ℕ` from `0` as
`Nat.nth Nat.Prime k / f (k + 1)`. -/
noncomputable def primeSeries (f : ℕ → ℕ) : ℝ :=
  ∑' k : ℕ, (Nat.nth Nat.Prime k : ℝ) / (f (k + 1) : ℝ)

/-- Defining series formula for `Papers.arxiv_2012_11750.primeSeries`. -/
theorem primeSeries_def (f : ℕ → ℕ) :
    primeSeries f = ∑' k : ℕ, (Nat.nth Nat.Prime k : ℝ) / (f (k + 1) : ℝ) := rfl

/-- `Papers.arxiv_2012_11750.primeSeries` depends only on values at positive indices `k ≥ 1`. -/
theorem primeSeries_congr {f g : ℕ → ℕ} (h : ∀ k, 1 ≤ k → f k = g k) :
    primeSeries f = primeSeries g := by
  simp only [primeSeries_def]
  refine tsum_congr fun k ↦ ?_
  rw [h (k + 1) (Nat.succ_pos k)]

/-- Positivity propagation from `0 < f 1` and `2 ^ (k + 1) * f (k - 1) ≤ f k` for `k ≥ 2`. -/
theorem pos_of_ge_two_pow_mul {f : ℕ → ℕ} (hf1 : 0 < f 1)
    (hgrow : ∀ k, 2 ≤ k → 2 ^ (k + 1) * f (k - 1) ≤ f k) {k : ℕ} (hk : 1 ≤ k) :
    0 < f k := by
  induction k, hk using Nat.le_induction with
  | base => exact hf1
  | succ m hm ih =>
    have hstep := hgrow (m + 1) (Nat.succ_le_succ hm)
    simp only [Nat.add_sub_cancel] at hstep
    exact lt_of_lt_of_le (Nat.mul_pos (pow_pos (by norm_num) _) ih) hstep

/-- Transitive divisibility for `1 ≤ j ≤ k` from consecutive divisibility `f (m - 1) ∣ f m`. -/
theorem dvd_of_dvd_succ {f : ℕ → ℕ} (hdvd : ∀ k, 2 ≤ k → f (k - 1) ∣ f k)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) : f j ∣ f k := by
  induction k, hjk using Nat.le_induction with
  | base => exact dvd_rfl
  | succ m hm ih =>
    have hstep := hdvd (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    exact dvd_trans ih hstep

private lemma two_pow_mul_le_of_ge_two_pow_mul {f : ℕ → ℕ} {n k : ℕ} (hk : n + 2 ≤ k)
    (hgrow : ∀ j, n + 1 ≤ j → 2 ^ (j + 1) * f (j - 1) ≤ f j) :
    2 ^ (2 * k + 1) * f n ≤ f k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 := hgrow (n + 1) le_rfl
    have h2 := hgrow (n + 2) (by omega)
    simp only [Nat.add_sub_cancel] at h1 h2
    have hexp : 2 * (n + 2) + 1 = (n + 3) + (n + 2) := by omega
    calc
      2 ^ (2 * (n + 2) + 1) * f n
        = 2 ^ (n + 3) * (2 ^ (n + 2) * f n) := by rw [hexp, pow_add, mul_assoc]
      _ ≤ 2 ^ (n + 3) * f (n + 1) := Nat.mul_le_mul_left _ h1
      _ ≤ f (n + 2) := h2
  | succ m hm ih =>
    have hstep := hgrow (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    have hexp : 2 * (m + 1) + 1 ≤ (m + 2) + (2 * m + 1) := by omega
    calc
      2 ^ (2 * (m + 1) + 1) * f n
        ≤ 2 ^ ((m + 2) + (2 * m + 1)) * f n :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hexp)
      _ = 2 ^ (m + 2) * (2 ^ (2 * m + 1) * f n) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (m + 2) * f m := Nat.mul_le_mul_left _ ih
      _ ≤ f (m + 1) := hstep

/-- Sharp termwise tail bound for the first tail summand `k = n + 1`:
`(f n : ℝ) / (f (n + 1) : ℝ) * (Nat.nth Nat.Prime n : ℝ) ≤ 1 / 2`. -/
theorem primeSeries_tail_first_term_le {f : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hfn : 0 < f n) (hfn1 : 0 < f (n + 1)) (hgrow : 2 ^ (n + 2) * f n ≤ f (n + 1)) :
    (f n : ℝ) / (f (n + 1) : ℝ) * (Nat.nth Nat.Prime n : ℝ) ≤ 1 / 2 := by
  have hfn_nonneg : (0 : ℝ) ≤ (f n : ℝ) := by exact_mod_cast hfn.le
  have hfn1_pos : (0 : ℝ) < (f (n + 1) : ℝ) := by exact_mod_cast hfn1
  have hp : (Nat.nth Nat.Prime n : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast nth_prime_sub_one_le_two_pow (k := n + 1) (by omega)
  have hbound : (2 : ℝ) ^ (n + 2) * (f n : ℝ) ≤ (f (n + 1) : ℝ) := by exact_mod_cast hgrow
  have hmul : (f n : ℝ) * (Nat.nth Nat.Prime n : ℝ) ≤ (f n : ℝ) * (2 : ℝ) ^ (n + 1) :=
    mul_le_mul_of_nonneg_left hp hfn_nonneg
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hfn1_pos two_pos]
  calc
    (f n : ℝ) * (Nat.nth Nat.Prime n : ℝ) * 2
      ≤ (f n : ℝ) * (2 : ℝ) ^ (n + 1) * 2 := mul_le_mul_of_nonneg_right hmul zero_le_two
    _ = 1 * ((2 : ℝ) ^ (n + 2) * (f n : ℝ)) := by rw [pow_succ]; ring
    _ ≤ 1 * (f (n + 1) : ℝ) := mul_le_mul_of_nonneg_left hbound zero_le_one

/-- Sharp termwise tail bound for `k ≥ n + 2` (`n ≥ 1`):
`(f n : ℝ) / (f k : ℝ) * (Nat.nth Nat.Prime (k - 1) : ℝ) ≤ 1 / (2 : ℝ) ^ (k + 1)`. -/
theorem primeSeries_tail_term_le {f : ℕ → ℕ} {n k : ℕ} (hn : 1 ≤ n) (hk : n + 2 ≤ k)
    (hpos : ∀ j, 1 ≤ j → 0 < f j)
    (hgrow : ∀ j, n + 1 ≤ j → 2 ^ (j + 1) * f (j - 1) ≤ f j) :
    (f n : ℝ) / (f k : ℝ) * (Nat.nth Nat.Prime (k - 1) : ℝ) ≤ 1 / (2 : ℝ) ^ (k + 1) := by
  have hfk_pos : (0 : ℝ) < (f k : ℝ) := by exact_mod_cast hpos k (by omega)
  have hbound_nat : 2 ^ (2 * k + 1) * f n ≤ f k :=
    two_pow_mul_le_of_ge_two_pow_mul hk hgrow
  have hp_nat : Nat.nth Nat.Prime (k - 1) ≤ 2 ^ k :=
    nth_prime_sub_one_le_two_pow (by omega)
  have hbound : (2 : ℝ) ^ (2 * k + 1) * (f n : ℝ) ≤ (f k : ℝ) := by exact_mod_cast hbound_nat
  have hp : (Nat.nth Nat.Prime (k - 1) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hp_nat
  have hmul : (f n : ℝ) * (Nat.nth Nat.Prime (k - 1) : ℝ) ≤ (f n : ℝ) * (2 : ℝ) ^ k :=
    mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
  have hsplit : (2 : ℝ) ^ (2 * k + 1) = (2 : ℝ) ^ k * (2 : ℝ) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hfk_pos (by positivity)]
  calc
    (f n : ℝ) * (Nat.nth Nat.Prime (k - 1) : ℝ) * (2 : ℝ) ^ (k + 1)
      ≤ (f n : ℝ) * (2 : ℝ) ^ k * (2 : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_right hmul (by positivity)
    _ = 1 * ((2 : ℝ) ^ (2 * k + 1) * (f n : ℝ)) := by
        rw [one_mul, hsplit]; ring
    _ ≤ 1 * (f k : ℝ) := mul_le_mul_of_nonneg_left hbound zero_le_one

/-- Summability of the prime series from positivity on `k ≥ 1` and eventual growth
`2 ^ (k + 1) * f (k - 1) ≤ f k` for `k ≥ N` (`N ≥ 2`). -/
theorem summable_primeSeries_of_eventually_ge_two_pow_mul {f : ℕ → ℕ}
    (hpos : ∀ k, 1 ≤ k → 0 < f k) {N : ℕ} (hN : 2 ≤ N)
    (hgrow : ∀ k, N ≤ k → 2 ^ (k + 1) * f (k - 1) ≤ f k) :
    Summable (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ) / (f (k + 1) : ℝ)) := by
  rw [← summable_nat_add_iff (N + 1)]
  have hfn_pos : (0 : ℝ) < (f (N - 1) : ℝ) := by exact_mod_cast hpos (N - 1) (by omega)
  have hgrow' : ∀ j, (N - 1) + 1 ≤ j → 2 ^ (j + 1) * f (j - 1) ≤ f j := by
    intro j hj
    exact hgrow j (by omega)
  have hmaj :
      Summable (fun t : ℕ ↦ (f (N - 1) : ℝ)⁻¹ * (1 / (2 : ℝ) ^ (N + 3)) * (1 / 2 : ℝ) ^ t) :=
    summable_geometric_two.mul_left _
  refine Summable.of_nonneg_of_le (fun t ↦ by positivity) (fun t ↦ ?_) hmaj
  have hterm := primeSeries_tail_term_le (n := N - 1) (k := t + (N + 1) + 1)
    (by omega) (by omega) hpos hgrow'
  simp only [Nat.add_sub_cancel] at hterm
  have hpow : (1 : ℝ) / (2 : ℝ) ^ (t + (N + 1) + 1 + 1) =
      (1 / (2 : ℝ) ^ (N + 3)) * (1 / 2 : ℝ) ^ t := by
    have hexp : t + (N + 1) + 1 + 1 = (N + 3) + t := by omega
    rw [hexp, pow_add, one_div_pow]
    ring
  rw [hpow] at hterm
  calc
    (Nat.nth Nat.Prime (t + (N + 1)) : ℝ) / (f (t + (N + 1) + 1) : ℝ)
      = (f (N - 1) : ℝ)⁻¹ * ((f (N - 1) : ℝ) / (f (t + (N + 1) + 1) : ℝ) *
          (Nat.nth Nat.Prime (t + (N + 1)) : ℝ)) := by
        field_simp
    _ ≤ (f (N - 1) : ℝ)⁻¹ * ((1 / (2 : ℝ) ^ (N + 3)) * (1 / 2 : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hfn_pos.le)
    _ = (f (N - 1) : ℝ)⁻¹ * (1 / (2 : ℝ) ^ (N + 3)) * (1 / 2 : ℝ) ^ t := by ring

/-- Summability of the prime series from `0 < f 1` and `2 ^ (k + 1) * f (k - 1) ≤ f k` for
`k ≥ 2`. -/
theorem summable_primeSeries_of_ge_two_pow_mul {f : ℕ → ℕ} (hf1 : 0 < f 1)
    (hgrow : ∀ k, 2 ≤ k → 2 ^ (k + 1) * f (k - 1) ≤ f k) :
    Summable (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ) / (f (k + 1) : ℝ)) :=
  summable_primeSeries_of_eventually_ge_two_pow_mul (fun _ hk ↦ pos_of_ge_two_pow_mul hf1 hgrow hk)
    le_rfl hgrow

/-- Strict positivity of the scaled tail `∑_{j = 0}^∞ f(n) * p_{n + j + 1} / f(n + j + 1)`
when `1 ≤ n`, `f` is positive on `k ≥ 1`, and the prime series is summable. -/
theorem primeSeries_tail_pos {f : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∀ k, 1 ≤ k → 0 < f k)
    (hsum : Summable (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ) / (f (k + 1) : ℝ))) :
    0 < ∑' j : ℕ, (f n : ℝ) * ((Nat.nth Nat.Prime (n + j) : ℝ) / (f (n + j + 1) : ℝ)) := by
  have hsum_tail : Summable
      (fun j : ℕ ↦ (f n : ℝ) * ((Nat.nth Nat.Prime (n + j) : ℝ) / (f (n + j + 1) : ℝ))) := by
    have hshift : Summable (fun j : ℕ ↦ (Nat.nth Nat.Prime (j + n) : ℝ) / (f (j + n + 1) : ℝ)) :=
      (summable_nat_add_iff n).mpr hsum
    simpa only [add_comm _ n] using hshift.mul_left (f n : ℝ)
  refine hsum_tail.tsum_pos (fun j ↦ by positivity) 0 ?_
  have hfn : (0 : ℝ) < (f n : ℝ) := by exact_mod_cast hpos n hn
  have hfn1 : (0 : ℝ) < (f (n + 0 + 1) : ℝ) := by exact_mod_cast hpos (n + 0 + 1) (by omega)
  have hp : (0 : ℝ) < (Nat.nth Nat.Prime (n + 0) : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime (n + 0)).pos
  positivity

/-- Upper bound `1 / 2 + 1 / 2 ^ (n + 2)` on the scaled tail when `1 ≤ n`, `f` is positive on
`k ≥ 1`, and `2 ^ (k + 1) * f (k - 1) ≤ f k` for all `k ≥ n + 1`. -/
theorem primeSeries_tail_le {f : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∀ k, 1 ≤ k → 0 < f k)
    (hgrow : ∀ k, n + 1 ≤ k → 2 ^ (k + 1) * f (k - 1) ≤ f k) :
    ∑' j : ℕ, (f n : ℝ) * ((Nat.nth Nat.Prime (n + j) : ℝ) / (f (n + j + 1) : ℝ)) ≤
      1 / 2 + 1 / (2 : ℝ) ^ (n + 2) := by
  have hsum := summable_primeSeries_of_eventually_ge_two_pow_mul hpos (by omega : 2 ≤ n + 1) hgrow
  have hsum_tail : Summable
      (fun j : ℕ ↦ (f n : ℝ) * ((Nat.nth Nat.Prime (n + j) : ℝ) / (f (n + j + 1) : ℝ))) := by
    have hshift : Summable (fun j : ℕ ↦ (Nat.nth Nat.Prime (j + n) : ℝ) / (f (j + n + 1) : ℝ)) :=
      (summable_nat_add_iff n).mpr hsum
    simpa only [add_comm _ n] using hshift.mul_left (f n : ℝ)
  rw [hsum_tail.tsum_eq_zero_add]
  have hfirst : (f n : ℝ) * ((Nat.nth Nat.Prime (n + 0) : ℝ) / (f (n + 0 + 1) : ℝ)) ≤ 1 / 2 := by
    have hsplit_term : (f n : ℝ) * ((Nat.nth Nat.Prime (n + 0) : ℝ) / (f (n + 0 + 1) : ℝ)) =
        (f n : ℝ) / (f (n + 1) : ℝ) * (Nat.nth Nat.Prime n : ℝ) := by
      simp only [add_zero]
      ring
    rw [hsplit_term]
    exact primeSeries_tail_first_term_le hn (hpos n hn) (hpos (n + 1) (by omega))
      (by simpa only [Nat.add_sub_cancel] using hgrow (n + 1) le_rfl)
  have hrest_sum : Summable
      (fun j : ℕ ↦ (f n : ℝ) * ((Nat.nth Nat.Prime (n + (j + 1)) : ℝ) /
        (f (n + (j + 1) + 1) : ℝ))) :=
    (summable_nat_add_iff 1).mpr hsum_tail
  have hmaj : Summable (fun j : ℕ ↦ (1 / (2 : ℝ) ^ (n + 3)) * (1 / 2 : ℝ) ^ j) :=
    summable_geometric_two.mul_left _
  have hrest : ∑' j : ℕ, (f n : ℝ) * ((Nat.nth Nat.Prime (n + (j + 1)) : ℝ) /
      (f (n + (j + 1) + 1) : ℝ)) ≤ 1 / (2 : ℝ) ^ (n + 2) := by
    calc
      ∑' j : ℕ, (f n : ℝ) * ((Nat.nth Nat.Prime (n + (j + 1)) : ℝ) /
          (f (n + (j + 1) + 1) : ℝ))
        ≤ ∑' j : ℕ, (1 / (2 : ℝ) ^ (n + 3)) * (1 / 2 : ℝ) ^ j := by
          refine hrest_sum.tsum_le_tsum (fun j ↦ ?_) hmaj
          have hterm := primeSeries_tail_term_le hn (by omega : n + 2 ≤ n + (j + 1) + 1)
            hpos hgrow
          simp only [Nat.add_sub_cancel] at hterm
          have hsplit_term :
              (f n : ℝ) * ((Nat.nth Nat.Prime (n + (j + 1)) : ℝ) /
                (f (n + (j + 1) + 1) : ℝ)) =
                (f n : ℝ) / (f (n + (j + 1) + 1) : ℝ) *
                  (Nat.nth Nat.Prime (n + (j + 1)) : ℝ) := by ring
          rw [hsplit_term]
          refine hterm.trans_eq ?_
          have hexp : n + (j + 1) + 1 + 1 = (n + 3) + j := by omega
          rw [hexp, pow_add, one_div_pow]
          ring
      _ = (1 / (2 : ℝ) ^ (n + 3)) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := tsum_mul_left
      _ = 1 / (2 : ℝ) ^ (n + 2) := by
        rw [tsum_geometric_two, pow_succ]
        ring
  linarith

/-- Strict upper bound `< 1` on the scaled tail when `1 ≤ n`, `f` is positive on `k ≥ 1`, and
`2 ^ (k + 1) * f (k - 1) ≤ f k` for all `k ≥ n + 1`. -/
theorem primeSeries_tail_lt_one {f : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∀ k, 1 ≤ k → 0 < f k)
    (hgrow : ∀ k, n + 1 ≤ k → 2 ^ (k + 1) * f (k - 1) ≤ f k) :
    ∑' j : ℕ, (f n : ℝ) * ((Nat.nth Nat.Prime (n + j) : ℝ) / (f (n + j + 1) : ℝ)) < 1 := by
  have hle := primeSeries_tail_le hn hpos hgrow
  have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
    have : 2 ^ 3 ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hdiv : 1 / (2 : ℝ) ^ (n + 2) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) hpow
  linarith

private lemma mul_primeSeries_eq_int_add_tail {f : ℕ → ℕ} {n : ℕ}
    (hpos : ∀ k, 1 ≤ k → 0 < f k) (hdvd : ∀ k, 1 ≤ k → k ≤ n → f k ∣ f n)
    (hsum : Summable (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ) / (f (k + 1) : ℝ))) :
    (f n : ℝ) * primeSeries f =
      ((∑ k ∈ Finset.range n,
        ((f n / f (k + 1) : ℕ) : ℤ) * (Nat.nth Nat.Prime k : ℤ) : ℤ) : ℝ) +
        ∑' j : ℕ, (f n : ℝ) * ((Nat.nth Nat.Prime (n + j) : ℝ) / (f (n + j + 1) : ℝ)) := by
  have hsplit : primeSeries f =
      ∑ k ∈ Finset.range n, (Nat.nth Nat.Prime k : ℝ) / (f (k + 1) : ℝ) +
        ∑' j : ℕ, (Nat.nth Nat.Prime (n + j) : ℝ) / (f (n + j + 1) : ℝ) := by
    rw [primeSeries_def, ← hsum.sum_add_tsum_nat_add n]
    congr 1
    exact tsum_congr fun j ↦ by rw [add_comm j n]
  have htail_shift : Summable
      (fun j : ℕ ↦ (Nat.nth Nat.Prime (n + j) : ℝ) / (f (n + j + 1) : ℝ)) := by
    simpa only [add_comm _ n] using (summable_nat_add_iff n).mpr hsum
  have hhead :
      (f n : ℝ) * (∑ k ∈ Finset.range n, (Nat.nth Nat.Prime k : ℝ) / (f (k + 1) : ℝ)) =
        ((∑ k ∈ Finset.range n,
          ((f n / f (k + 1) : ℕ) : ℤ) * (Nat.nth Nat.Prime k : ℤ) : ℤ) : ℝ) := by
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk_pos : (0 : ℝ) < (f (k + 1) : ℝ) := by
      exact_mod_cast hpos (k + 1) (Nat.succ_pos k)
    have hdiv_eq : ((f n / f (k + 1) : ℕ) : ℝ) * (f (k + 1) : ℝ) = (f n : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd (k + 1) (Nat.succ_pos k) hk)
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ← hdiv_eq]
    field_simp
  rw [hsplit, mul_add, hhead, ← htail_shift.tsum_mul_left (f n : ℝ)]

/-- Rational partial-sum error identity for `primeSeries f` at index `n ≥ 1`: setting
`r = ∑ k ∈ Finset.range n, (f n / f (k + 1)) * p_{k + 1}`, the distance
`|primeSeries f - r / f n|` equals the remaining tail `∑_{j = 0}^∞ p_{n + j + 1} / f(n + j + 1)`.
-/
theorem abs_primeSeries_sub_div_eq_tail {f : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∀ k, 1 ≤ k → 0 < f k) (hdvd : ∀ k, 1 ≤ k → k ≤ n → f k ∣ f n)
    (hsum : Summable (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ) / (f (k + 1) : ℝ))) :
    |primeSeries f -
        ((∑ k ∈ Finset.range n, (f n / f (k + 1)) * Nat.nth Nat.Prime k : ℕ) : ℝ) /
          (f n : ℝ)| =
      ∑' j : ℕ, (Nat.nth Nat.Prime (n + j) : ℝ) / (f (n + j + 1) : ℝ) := by
  have hfn_pos : (0 : ℝ) < (f n : ℝ) := by exact_mod_cast hpos n hn
  have htail_shift : Summable
      (fun j : ℕ ↦ (Nat.nth Nat.Prime (n + j) : ℝ) / (f (n + j + 1) : ℝ)) := by
    simpa only [add_comm _ n] using (summable_nat_add_iff n).mpr hsum
  have hmul := mul_primeSeries_eq_int_add_tail hpos hdvd hsum
  have hsum_cast :
      ((∑ k ∈ Finset.range n,
          ((f n / f (k + 1) : ℕ) : ℤ) * (Nat.nth Nat.Prime k : ℤ) : ℤ) : ℝ) =
        ((∑ k ∈ Finset.range n, (f n / f (k + 1)) * Nat.nth Nat.Prime k : ℕ) : ℝ) := by
    push_cast
    rfl
  rw [hsum_cast, htail_shift.tsum_mul_left (f n : ℝ)] at hmul
  have hsub :
      primeSeries f -
          ((∑ k ∈ Finset.range n, (f n / f (k + 1)) * Nat.nth Nat.Prime k : ℕ) : ℝ) /
            (f n : ℝ) =
        ∑' j : ℕ, (Nat.nth Nat.Prime (n + j) : ℝ) / (f (n + j + 1) : ℝ) := by
    apply mul_left_cancel₀ hfn_pos.ne'
    calc
      (f n : ℝ) * (primeSeries f -
          ((∑ k ∈ Finset.range n, (f n / f (k + 1)) * Nat.nth Nat.Prime k : ℕ) : ℝ) /
            (f n : ℝ))
        = (f n : ℝ) * primeSeries f -
            ((∑ k ∈ Finset.range n, (f n / f (k + 1)) * Nat.nth Nat.Prime k : ℕ) : ℝ) := by
          field_simp
      _ = (f n : ℝ) * ∑' j : ℕ, (Nat.nth Nat.Prime (n + j) : ℝ) / (f (n + j + 1) : ℝ) := by
          linarith
  have htail_nonneg :
      0 ≤ ∑' j : ℕ, (Nat.nth Nat.Prime (n + j) : ℝ) / (f (n + j + 1) : ℝ) := by
    refine tsum_nonneg fun j ↦ div_nonneg (Nat.cast_nonneg _) ?_
    exact_mod_cast (hpos (n + j + 1) (by omega)).le
  rw [hsub, abs_of_nonneg htail_nonneg]

/-- Irrationality of `primeSeries f` when `f` is positive and divisible (`f (k - 1) ∣ f k`),
the series is summable, and the scaled tail `(f j : ℝ) * ∑' t, p_{j + t + 1} / f (j + t + 1)`
becomes arbitrarily small. -/
theorem irrational_primeSeries_of_tail_lt {f : ℕ → ℕ}
    (hpos : ∀ k, 1 ≤ k → 0 < f k) (hdvd : ∀ k, 2 ≤ k → f (k - 1) ∣ f k)
    (hsum : Summable (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ) / (f (k + 1) : ℝ)))
    (hsmall : ∀ M : ℕ, ∃ j, 1 ≤ j ∧
      ∑' t : ℕ, (f j : ℝ) * ((Nat.nth Nat.Prime (j + t) : ℝ) / (f (j + t + 1) : ℝ)) <
        1 / ((M : ℝ) + 1)) :
    Irrational (primeSeries f) := by
  rintro ⟨q, hq⟩
  obtain ⟨j, hj1, hj_lt⟩ := hsmall q.den
  have htail_pos :
      0 < ∑' t : ℕ, (f j : ℝ) * ((Nat.nth Nat.Prime (j + t) : ℝ) / (f (j + t + 1) : ℝ)) :=
    primeSeries_tail_pos hj1 hpos hsum
  have hdvd_j : ∀ k, 1 ≤ k → k ≤ j → f k ∣ f j := fun _ hk1 hkj ↦ dvd_of_dvd_succ hdvd hk1 hkj
  have hmul := mul_primeSeries_eq_int_add_tail hpos hdvd_j hsum
  set H : ℤ := ∑ k ∈ Finset.range j, ((f j / f (k + 1) : ℕ) : ℤ) * (Nat.nth Nat.Prime k : ℤ)
  set T : ℝ := ∑' t : ℕ, (f j : ℝ) * ((Nat.nth Nat.Prime (j + t) : ℝ) / (f (j + t + 1) : ℝ))
  have hqden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hq_mul : (q.den : ℝ) * ((q : ℝ) * (f j : ℝ)) = ((q.num * (f j : ℤ) : ℤ) : ℝ) := by
    rw [Rat.cast_def]
    push_cast
    field_simp
  have hprod : (q.den : ℝ) * T = ((q.num * (f j : ℤ) - (q.den : ℤ) * H : ℤ) : ℝ) := by
    have h1 : (q.den : ℝ) * ((f j : ℝ) * primeSeries f) = (q.den : ℝ) * ((H : ℝ) + T) :=
      congrArg ((q.den : ℝ) * ·) hmul
    rw [← hq, mul_comm (f j : ℝ) (q : ℝ), hq_mul] at h1
    push_cast at h1 ⊢
    linarith [h1]
  have hqT_pos : 0 < (q.den : ℝ) * T := mul_pos hqden_pos htail_pos
  have hqT_lt : (q.den : ℝ) * T < 1 := by
    have hmul_lt := mul_lt_mul_of_pos_left hj_lt hqden_pos
    have hdiv_lt : (q.den : ℝ) * (1 / ((q.den : ℝ) + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by linarith)]
      linarith
    exact hmul_lt.trans hdiv_lt
  have hzero : 0 < q.num * (f j : ℤ) - (q.den : ℤ) * H ∧
      q.num * (f j : ℤ) - (q.den : ℤ) * H < 1 := by
    constructor
    · exact_mod_cast (hprod ▸ hqT_pos)
    · exact_mod_cast (hprod ▸ hqT_lt)
  omega

/-- General floor extraction identity for `(f n : ℝ) * primeSeries f` whenever `f k ∣ f n` for
`1 ≤ k ≤ n` and the scaled tail is strictly less than `1`. -/
theorem floor_mul_primeSeries_eq_sum {f : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hpos : ∀ k, 1 ≤ k → 0 < f k) (hdvd : ∀ k, 1 ≤ k → k ≤ n → f k ∣ f n)
    (hsum : Summable (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ) / (f (k + 1) : ℝ)))
    (htail : ∑' j : ℕ, (f n : ℝ) * ((Nat.nth Nat.Prime (n + j) : ℝ) / (f (n + j + 1) : ℝ)) < 1) :
    ⌊(f n : ℝ) * primeSeries f⌋ =
      ∑ k ∈ Finset.range n, ((f n / f (k + 1) : ℕ) : ℤ) * (Nat.nth Nat.Prime k : ℤ) := by
  have hmul := mul_primeSeries_eq_int_add_tail hpos hdvd hsum
  have hfn_pos : (0 : ℝ) ≤ (f n : ℝ) := by exact_mod_cast (hpos n hn).le
  have htail_nonneg :
      0 ≤ ∑' j : ℕ, (f n : ℝ) * ((Nat.nth Nat.Prime (n + j) : ℝ) / (f (n + j + 1) : ℝ)) := by
    refine tsum_nonneg fun j ↦ mul_nonneg hfn_pos (div_nonneg (Nat.cast_nonneg _) ?_)
    exact_mod_cast (hpos (n + j + 1) (by omega)).le
  have hfloor_zero :
      ⌊∑' j : ℕ, (f n : ℝ) * ((Nat.nth Nat.Prime (n + j) : ℝ) / (f (n + j + 1) : ℝ))⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨htail_nonneg, htail⟩
  rw [hmul, add_comm, Int.floor_add_intCast, hfloor_zero, zero_add]

/-- Consecutive prime extraction from two floor-sum identities at `n` and `n - 1` (`n ≥ 2`). -/
theorem prime_eq_floor_sub_mul_floor_of_eq_sum {f : ℕ → ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hfn1 : 0 < f (n - 1)) (hfn : 0 < f n) (hdvd_succ : f (n - 1) ∣ f n)
    (hdvd : ∀ k, 1 ≤ k → k ≤ n - 1 → f k ∣ f (n - 1))
    (hfloor_n : ⌊(f n : ℝ) * primeSeries f⌋ =
      ∑ k ∈ Finset.range n, ((f n / f (k + 1) : ℕ) : ℤ) * (Nat.nth Nat.Prime k : ℤ))
    (hfloor_pred : ⌊(f (n - 1) : ℝ) * primeSeries f⌋ =
      ∑ k ∈ Finset.range (n - 1),
        ((f (n - 1) / f (k + 1) : ℕ) : ℤ) * (Nat.nth Nat.Prime k : ℤ)) :
    (Nat.nth Nat.Prime (n - 1) : ℤ) =
      ⌊(f n : ℝ) * primeSeries f⌋ -
        ((f n / f (n - 1) : ℕ) : ℤ) * ⌊(f (n - 1) : ℝ) * primeSeries f⌋ := by
  rw [hfloor_n, hfloor_pred]
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hsum_split :
      ∑ k ∈ Finset.range n, ((f n / f (k + 1) : ℕ) : ℤ) * (Nat.nth Nat.Prime k : ℤ) =
        (∑ k ∈ Finset.range (n - 1),
          ((f n / f (k + 1) : ℕ) : ℤ) * (Nat.nth Nat.Prime k : ℤ)) +
          ((f n / f n : ℕ) : ℤ) * (Nat.nth Nat.Prime (n - 1) : ℤ) := by
    conv_lhs => rw [hn_eq, Finset.sum_range_succ, ← hn_eq]
  rw [hsum_split, Finset.mul_sum]
  have hmatch :
      ∑ k ∈ Finset.range (n - 1), ((f n / f (k + 1) : ℕ) : ℤ) * (Nat.nth Nat.Prime k : ℤ) =
        ∑ k ∈ Finset.range (n - 1),
          ((f n / f (n - 1) : ℕ) : ℤ) *
            (((f (n - 1) / f (k + 1) : ℕ) : ℤ) * (Nat.nth Nat.Prime k : ℤ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hk_dvd : f (k + 1) ∣ f (n - 1) := hdvd (k + 1) (Nat.succ_pos k) (by omega)
    have hk_pos : 0 < f (k + 1) := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_dvd_iff] at hk_dvd
      omega
    have hnat : f n / f (k + 1) = (f n / f (n - 1)) * (f (n - 1) / f (k + 1)) := by
      refine Nat.mul_right_cancel hk_pos ?_
      calc
        (f n / f (k + 1)) * f (k + 1) = f n := Nat.div_mul_cancel (dvd_trans hk_dvd hdvd_succ)
        _ = (f n / f (n - 1)) * f (n - 1) := (Nat.div_mul_cancel hdvd_succ).symm
        _ = (f n / f (n - 1)) * ((f (n - 1) / f (k + 1)) * f (k + 1)) := by
          rw [Nat.div_mul_cancel hk_dvd]
        _ = (f n / f (n - 1)) * (f (n - 1) / f (k + 1)) * f (k + 1) := (mul_assoc _ _ _).symm
    rw [hnat]
    push_cast
    ring
  rw [hmatch, Nat.div_self hfn, Int.natCast_one, one_mul]
  ring

end PrimeSeries

section PreliminaryLemma

/-- Base case `n = 1` of floor prime extraction: `p_1 = ⌊f(1) * primeSeries f⌋` whenever
`0 < f 1` and `2 ^ (k + 1) * f (k - 1) ≤ f k` for `k ≥ 2`. -/
theorem primeSeries_floor_one {f : ℕ → ℕ} (hf1 : 0 < f 1)
    (hgrow : ∀ k, 2 ≤ k → 2 ^ (k + 1) * f (k - 1) ≤ f k) :
    (Nat.nth Nat.Prime 0 : ℤ) = ⌊(f 1 : ℝ) * primeSeries f⌋ := by
  have hpos : ∀ k, 1 ≤ k → 0 < f k := fun _ hk ↦ pos_of_ge_two_pow_mul hf1 hgrow hk
  have hsum := summable_primeSeries_of_ge_two_pow_mul hf1 hgrow
  have htail := primeSeries_tail_lt_one (n := 1) le_rfl hpos fun k hk ↦ hgrow k hk
  have hdvd1 : ∀ k, 1 ≤ k → k ≤ 1 → f k ∣ f 1 := fun k hk1 hk2 ↦ by
    have : k = 1 := by omega
    subst this
    exact dvd_rfl
  have hfloor := floor_mul_primeSeries_eq_sum (n := 1) le_rfl hpos hdvd1 hsum htail
  rw [hfloor, Finset.range_one, Finset.sum_singleton, Nat.div_self hf1, Int.natCast_one, one_mul]

/-- Recurrence extraction in `ℤ` for `n ≥ 2` from growth and divisibility of `f`. -/
theorem primeSeries_recurrence {f : ℕ → ℕ} (hf1 : 0 < f 1)
    (hgrow : ∀ k, 2 ≤ k → 2 ^ (k + 1) * f (k - 1) ≤ f k)
    (hdvd : ∀ k, 2 ≤ k → f (k - 1) ∣ f k) {n : ℕ} (hn : 2 ≤ n) :
    (Nat.nth Nat.Prime (n - 1) : ℤ) =
      ⌊(f n : ℝ) * primeSeries f⌋ -
        ((f n / f (n - 1) : ℕ) : ℤ) * ⌊(f (n - 1) : ℝ) * primeSeries f⌋ := by
  have hpos : ∀ k, 1 ≤ k → 0 < f k := fun _ hk ↦ pos_of_ge_two_pow_mul hf1 hgrow hk
  have hsum := summable_primeSeries_of_ge_two_pow_mul hf1 hgrow
  have hdvd_n : ∀ k, 1 ≤ k → k ≤ n → f k ∣ f n := fun k hk1 hkn ↦ dvd_of_dvd_succ hdvd hk1 hkn
  have hdvd_pred : ∀ k, 1 ≤ k → k ≤ n - 1 → f k ∣ f (n - 1) :=
    fun k hk1 hkn ↦ dvd_of_dvd_succ hdvd hk1 hkn
  have htail_n := primeSeries_tail_lt_one (n := n) (by omega) hpos fun k hk ↦ hgrow k (by omega)
  have htail_pred :=
    primeSeries_tail_lt_one (n := n - 1) (by omega) hpos fun k hk ↦ hgrow k (by omega)
  have hfloor_n := floor_mul_primeSeries_eq_sum (by omega : 1 ≤ n) hpos hdvd_n hsum htail_n
  have hfloor_pred :=
    floor_mul_primeSeries_eq_sum (by omega : 1 ≤ n - 1) hpos hdvd_pred hsum htail_pred
  have hdvd_succ : f (n - 1) ∣ f n := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hdvd n hn
  exact prime_eq_floor_sub_mul_floor_of_eq_sum hn (hpos (n - 1) (by omega)) (hpos n (by omega))
    hdvd_succ hdvd_pred hfloor_n hfloor_pred

/-- Recurrence extraction in `ℝ` with exact real division `(f n : ℝ) / (f (n - 1) : ℝ)` for
`n ≥ 2` from growth and divisibility of `f`. -/
theorem primeSeries_recurrence_real {f : ℕ → ℕ} (hf1 : 0 < f 1)
    (hgrow : ∀ k, 2 ≤ k → 2 ^ (k + 1) * f (k - 1) ≤ f k)
    (hdvd : ∀ k, 2 ≤ k → f (k - 1) ∣ f k) {n : ℕ} (hn : 2 ≤ n) :
    (Nat.nth Nat.Prime (n - 1) : ℝ) =
      (⌊(f n : ℝ) * primeSeries f⌋ : ℝ) -
        ((f n : ℝ) / (f (n - 1) : ℝ)) * (⌊(f (n - 1) : ℝ) * primeSeries f⌋ : ℝ) := by
  have hpos : ∀ k, 1 ≤ k → 0 < f k := fun _ hk ↦ pos_of_ge_two_pow_mul hf1 hgrow hk
  have hrec := primeSeries_recurrence hf1 hgrow hdvd hn
  have hrec_r : (Nat.nth Nat.Prime (n - 1) : ℝ) =
      ((⌊(f n : ℝ) * primeSeries f⌋ -
        ((f n / f (n - 1) : ℕ) : ℤ) * ⌊(f (n - 1) : ℝ) * primeSeries f⌋ : ℤ) : ℝ) := by
    exact_mod_cast hrec
  have hdvd_succ : f (n - 1) ∣ f n := hdvd n hn
  have hfn1_pos : (0 : ℝ) < (f (n - 1) : ℝ) := by exact_mod_cast hpos (n - 1) (by omega)
  have hdiv : ((f n / f (n - 1) : ℕ) : ℝ) = (f n : ℝ) / (f (n - 1) : ℝ) := by
    have hnat : ((f n / f (n - 1) : ℕ) : ℝ) * (f (n - 1) : ℝ) = (f n : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd_succ
    exact (eq_div_iff hfn1_pos.ne').mpr hnat
  rw [hrec_r, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hdiv]

/-- Combined prime-extraction lemma: `p_1 = ⌊f(1) * primeSeries f⌋` and
`p_n = ⌊f(n) * primeSeries f⌋ - (f(n) / f(n - 1)) * ⌊f(n - 1) * primeSeries f⌋` for `n ≥ 2`. -/
theorem preliminary_lemma {f : ℕ → ℕ} (hf1 : 0 < f 1)
    (hgrow : ∀ k, 2 ≤ k → 2 ^ (k + 1) * f (k - 1) ≤ f k)
    (hdvd : ∀ k, 2 ≤ k → f (k - 1) ∣ f k) :
    (Nat.nth Nat.Prime 0 : ℤ) = ⌊(f 1 : ℝ) * primeSeries f⌋ ∧
      ∀ n, 2 ≤ n →
        (Nat.nth Nat.Prime (n - 1) : ℤ) =
          ⌊(f n : ℝ) * primeSeries f⌋ -
            ((f n / f (n - 1) : ℕ) : ℤ) * ⌊(f (n - 1) : ℝ) * primeSeries f⌋ :=
  ⟨primeSeries_floor_one hf1 hgrow, fun _ hn ↦ primeSeries_recurrence hf1 hgrow hdvd hn⟩

end PreliminaryLemma

section MinimalScale

/-- The minimal admissible scale function `f(1) = 1` and `f(k) = 2 ^ (3 + 4 + ⋯ + (k + 1))`
for `k > 1`, given uniformly by `2 ^ (∑ i ∈ Finset.Icc 2 k, (i + 1))`. -/
def minimalPrimeScale (k : ℕ) : ℕ :=
  2 ^ (∑ i ∈ Finset.Icc 2 k, (i + 1))

/-- Defining formula for `Papers.arxiv_2012_11750.minimalPrimeScale`. -/
theorem minimalPrimeScale_def (k : ℕ) :
    minimalPrimeScale k = 2 ^ (∑ i ∈ Finset.Icc 2 k, (i + 1)) := rfl

@[simp]
theorem minimalPrimeScale_one : minimalPrimeScale 1 = 1 := by
  simp [minimalPrimeScale_def]

/-- Value of `minimalPrimeScale` at `2`: `minimalPrimeScale 2 = 8`. -/
theorem minimalPrimeScale_two : minimalPrimeScale 2 = 8 := by
  simp [minimalPrimeScale_def]

/-- Value of `minimalPrimeScale` at `3`: `minimalPrimeScale 3 = 128`. -/
theorem minimalPrimeScale_three : minimalPrimeScale 3 = 128 := by
  norm_num [minimalPrimeScale_def, Finset.sum_Icc_succ_top]

@[simp]
theorem minimalPrimeScale_succ {k : ℕ} (hk : 1 ≤ k) :
    minimalPrimeScale (k + 1) = 2 ^ (k + 2) * minimalPrimeScale k := by
  simp only [minimalPrimeScale_def]
  have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), pow_add]

/-- Every value of `minimalPrimeScale` is strictly positive. -/
theorem minimalPrimeScale_pos (k : ℕ) : 0 < minimalPrimeScale k := by
  rw [minimalPrimeScale_def]
  exact pow_pos (by norm_num) _

/-- `minimalPrimeScale` satisfies the growth hypothesis `2 ^ (k + 1) * f (k - 1) ≤ f k` for
`k ≥ 2`. -/
theorem minimalPrimeScale_growth {k : ℕ} (hk : 2 ≤ k) :
    2 ^ (k + 1) * minimalPrimeScale (k - 1) ≤ minimalPrimeScale k := by
  have hsucc := minimalPrimeScale_succ (k := k - 1) (by omega)
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  have hk2 : k - 1 + 2 = k + 1 := by omega
  rw [hk1, hk2] at hsucc
  exact hsucc.ge

/-- `minimalPrimeScale` satisfies the divisibility hypothesis `f (k - 1) ∣ f k` for `k ≥ 2`. -/
theorem minimalPrimeScale_dvd {k : ℕ} (hk : 2 ≤ k) :
    minimalPrimeScale (k - 1) ∣ minimalPrimeScale k := by
  have hsucc := minimalPrimeScale_succ (k := k - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hsucc
  rw [hsucc]
  exact dvd_mul_left _ _

/-- `minimalPrimeScale` is pointwise minimal among all functions `f` with `0 < f 1` and
`2 ^ (k + 1) * f (k - 1) ≤ f k` for `k ≥ 2`. -/
theorem minimalPrimeScale_le_of_admissible {f : ℕ → ℕ} (hf1 : 0 < f 1)
    (hgrow : ∀ k, 2 ≤ k → 2 ^ (k + 1) * f (k - 1) ≤ f k) {k : ℕ} (hk : 1 ≤ k) :
    minimalPrimeScale k ≤ f k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [minimalPrimeScale_one]
    exact hf1
  | succ m hm ih =>
    rw [minimalPrimeScale_succ hm]
    have hstep := hgrow (m + 1) (Nat.succ_le_succ hm)
    simp only [Nat.add_sub_cancel] at hstep
    exact le_trans (Nat.mul_le_mul_left _ ih) hstep

/-- Witness at `n = 1, k = 3` for `minimalPrimeScale`:
`f(1) / f(3) * p_3 = 5 / 128 > 1 / 64 = 1 / 2 ^ (3 + 3)`. -/
theorem minimalPrimeScale_tail_term_three_gt :
    1 / (2 : ℝ) ^ (3 + 3) <
      (minimalPrimeScale 1 : ℝ) / (minimalPrimeScale 3 : ℝ) * (Nat.nth Nat.Prime 2 : ℝ) := by
  rw [minimalPrimeScale_one, minimalPrimeScale_three, Nat.nth_prime_two_eq_five]
  norm_num

end MinimalScale

section HardyWright

/-- First Hardy–Wright prime-representing constant `∑_{k = 1}^∞ p_k / 10 ^ (2 ^ k)`. -/
noncomputable def hardyWrightConstOne : ℝ :=
  ∑' k : ℕ, (Nat.nth Nat.Prime k : ℝ) / (10 : ℝ) ^ (2 ^ (k + 1))

/-- Defining series formula for `Papers.arxiv_2012_11750.hardyWrightConstOne`. -/
theorem hardyWrightConstOne_def :
    hardyWrightConstOne = ∑' k : ℕ, (Nat.nth Nat.Prime k : ℝ) / (10 : ℝ) ^ (2 ^ (k + 1)) := rfl

/-- Expression of `hardyWrightConstOne` as `primeSeries (fun k ↦ 10 ^ (2 ^ k))`. -/
theorem hardyWrightConstOne_eq_primeSeries :
    hardyWrightConstOne = primeSeries (fun k ↦ 10 ^ (2 ^ k)) := by
  simp only [hardyWrightConstOne_def, primeSeries_def]
  refine tsum_congr fun k ↦ ?_
  push_cast
  rfl

private lemma ten_pow_two_pow_growth {k : ℕ} (hk : 2 ≤ k) :
    2 ^ (k + 1) * 10 ^ (2 ^ (k - 1)) ≤ 10 ^ (2 ^ k) := by
  have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hpow : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
    conv_lhs => rw [hk1, pow_succ, mul_two]
  have hsplit : 10 ^ (2 ^ k) = 10 ^ (2 ^ (k - 1)) * 10 ^ (2 ^ (k - 1)) := by
    rw [hpow, pow_add]
  have hexp : k + 1 ≤ 3 * 2 ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ k)
    clear hk hk1 hpow hsplit
    induction m with
    | zero => norm_num
    | succ m ih =>
      have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      calc
        m + 1 + 2 + 1 = (m + 2 + 1) + 1 := by omega
        _ ≤ 3 * 2 ^ (m + 1) + 1 := Nat.add_le_add_right ih 1
        _ ≤ 3 * 2 ^ (m + 1) + 3 * 2 ^ (m + 1) := Nat.add_le_add_left (by omega) _
        _ = 3 * 2 ^ (m + 1 + 1) := by rw [pow_succ]; ring
  have hbase : 2 ^ (k + 1) ≤ 10 ^ (2 ^ (k - 1)) :=
    calc
      2 ^ (k + 1) ≤ 2 ^ (3 * 2 ^ (k - 1)) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = 8 ^ (2 ^ (k - 1)) := by rw [pow_mul]; norm_num
      _ ≤ 10 ^ (2 ^ (k - 1)) := Nat.pow_le_pow_left (by norm_num) _
  rw [hsplit]
  exact Nat.mul_le_mul_right _ hbase

private lemma ten_pow_two_pow_dvd {k : ℕ} (hk : 2 ≤ k) :
    10 ^ (2 ^ (k - 1)) ∣ 10 ^ (2 ^ k) :=
  Nat.pow_dvd_pow 10 (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Prime recurrence for `hardyWrightConstOne` valid for all `n ≥ 1`. -/
theorem hardyWrightConstOne_prime_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (Nat.nth Nat.Prime (n - 1) : ℤ) =
      ⌊(10 : ℝ) ^ (2 ^ n) * hardyWrightConstOne⌋ -
        (10 : ℤ) ^ (2 ^ (n - 1)) * ⌊(10 : ℝ) ^ (2 ^ (n - 1)) * hardyWrightConstOne⌋ := by
  let f : ℕ → ℕ := fun k ↦ 10 ^ (2 ^ k)
  have hf1 : 0 < f 1 := by norm_num [f]
  have hgrow : ∀ k, 2 ≤ k → 2 ^ (k + 1) * f (k - 1) ≤ f k := fun _ hk ↦ ten_pow_two_pow_growth hk
  have hdvd : ∀ k, 2 ≤ k → f (k - 1) ∣ f k := fun _ hk ↦ ten_pow_two_pow_dvd hk
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hfloor1 := primeSeries_floor_one hf1 hgrow
    rw [← hardyWrightConstOne_eq_primeSeries] at hfloor1
    have hf1_eq : (f 1 : ℝ) = (10 : ℝ) ^ (2 ^ 1) := by norm_num [f]
    rw [hf1_eq, Nat.nth_prime_zero_eq_two] at hfloor1
    have hlt3 : (10 : ℝ) ^ (2 ^ 1) * hardyWrightConstOne < 3 := by
      have h := (Int.floor_eq_iff.mp hfloor1.symm).2
      rw [Int.cast_natCast, Nat.cast_ofNat] at h
      linarith
    have hnonneg0 : 0 ≤ (10 : ℝ) ^ (2 ^ (1 - 1)) * hardyWrightConstOne := by
      have h0 : 0 ≤ hardyWrightConstOne := tsum_nonneg fun k ↦ by positivity
      positivity
    have hlt1 : (10 : ℝ) ^ (2 ^ (1 - 1)) * hardyWrightConstOne < 1 := by
      calc
        (10 : ℝ) ^ (2 ^ (1 - 1)) * hardyWrightConstOne
          = (1 / 10 : ℝ) * ((10 : ℝ) ^ (2 ^ 1) * hardyWrightConstOne) := by norm_num; ring
        _ < (1 / 10 : ℝ) * 3 := mul_lt_mul_of_pos_left hlt3 (by norm_num)
        _ < 1 := by norm_num
    have hfloor0 : ⌊(10 : ℝ) ^ (2 ^ (1 - 1)) * hardyWrightConstOne⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨hnonneg0, hlt1⟩
    rw [Nat.sub_self, ← hfloor1, hfloor0, mul_zero, sub_zero]
    simp [Nat.nth_prime_zero_eq_two]
  · have hrec := primeSeries_recurrence hf1 hgrow hdvd hn2
    rw [← hardyWrightConstOne_eq_primeSeries] at hrec
    have hdiv : f n / f (n - 1) = 10 ^ (2 ^ (n - 1)) := by
      have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
        conv_lhs => rw [hn1, pow_succ, mul_two]
      have hsplit : f n = 10 ^ (2 ^ (n - 1)) * f (n - 1) := by
        simp only [f, hpow, pow_add]
      rw [hsplit]
      exact Nat.mul_div_right _ (pow_pos (by norm_num) _)
    rw [hdiv] at hrec
    simpa only [f, Nat.cast_pow, Nat.cast_ofNat] using hrec

/-- Second Hardy–Wright prime-representing constant `∑_{k = 1}^∞ p_k / r ^ (k ^ 2)`. -/
noncomputable def hardyWrightConstTwo (r : ℕ) : ℝ :=
  ∑' k : ℕ, (Nat.nth Nat.Prime k : ℝ) / (r : ℝ) ^ ((k + 1) ^ 2)

/-- Defining series formula for `Papers.arxiv_2012_11750.hardyWrightConstTwo`. -/
theorem hardyWrightConstTwo_def (r : ℕ) :
    hardyWrightConstTwo r = ∑' k : ℕ, (Nat.nth Nat.Prime k : ℝ) / (r : ℝ) ^ ((k + 1) ^ 2) := rfl

/-- Expression of `hardyWrightConstTwo r` as `primeSeries (fun k ↦ r ^ (k ^ 2))`. -/
theorem hardyWrightConstTwo_eq_primeSeries (r : ℕ) :
    hardyWrightConstTwo r = primeSeries (fun k ↦ r ^ (k ^ 2)) := by
  simp only [hardyWrightConstTwo_def, primeSeries_def]
  refine tsum_congr fun k ↦ ?_
  push_cast
  rfl

private lemma pow_sq_growth {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    2 ^ (k + 1) * r ^ ((k - 1) ^ 2) ≤ r ^ (k ^ 2) := by
  have hk_sq : k ^ 2 = (2 * k - 1) + (k - 1) ^ 2 := by
    zify [show 1 ≤ k by omega, show 1 ≤ 2 * k by omega]
    ring
  have hexp : k + 1 ≤ 2 * k - 1 := by omega
  have hbase : 2 ^ (k + 1) ≤ r ^ (2 * k - 1) :=
    calc
      2 ^ (k + 1) ≤ 2 ^ (2 * k - 1) := Nat.pow_le_pow_right (by norm_num) hexp
      _ ≤ r ^ (2 * k - 1) := Nat.pow_le_pow_left hr _
  conv_rhs => rw [hk_sq, pow_add]
  exact Nat.mul_le_mul_right _ hbase

private lemma pow_sq_dvd {r k : ℕ} (hk : 2 ≤ k) :
    r ^ ((k - 1) ^ 2) ∣ r ^ (k ^ 2) :=
  Nat.pow_dvd_pow r (Nat.pow_le_pow_left (by omega) 2)

/-- Base case `p_1 = ⌊r * hardyWrightConstTwo r⌋` for all `r ≥ 2`. -/
theorem hardyWrightConstTwo_floor_one {r : ℕ} (hr : 2 ≤ r) :
    (Nat.nth Nat.Prime 0 : ℤ) = ⌊(r : ℝ) * hardyWrightConstTwo r⌋ := by
  let f : ℕ → ℕ := fun k ↦ r ^ (k ^ 2)
  have hf1 : 0 < f 1 := by simpa [f] using Nat.lt_of_lt_of_le (by norm_num) hr
  have hgrow : ∀ k, 2 ≤ k → 2 ^ (k + 1) * f (k - 1) ≤ f k := fun _ hk ↦ pow_sq_growth hr hk
  have hfloor := primeSeries_floor_one hf1 hgrow
  rw [← hardyWrightConstTwo_eq_primeSeries] at hfloor
  simpa [f] using hfloor

/-- Prime recurrence for `hardyWrightConstTwo r` valid for `r ≥ 2` and `n ≥ 2`. -/
theorem hardyWrightConstTwo_prime_recurrence {r : ℕ} (hr : 2 ≤ r) {n : ℕ} (hn : 2 ≤ n) :
    (Nat.nth Nat.Prime (n - 1) : ℤ) =
      ⌊(r : ℝ) ^ (n ^ 2) * hardyWrightConstTwo r⌋ -
        (r : ℤ) ^ (2 * n - 1) * ⌊(r : ℝ) ^ ((n - 1) ^ 2) * hardyWrightConstTwo r⌋ := by
  let f : ℕ → ℕ := fun k ↦ r ^ (k ^ 2)
  have hf1 : 0 < f 1 := by simpa [f] using Nat.lt_of_lt_of_le (by norm_num) hr
  have hgrow : ∀ k, 2 ≤ k → 2 ^ (k + 1) * f (k - 1) ≤ f k := fun _ hk ↦ pow_sq_growth hr hk
  have hdvd : ∀ k, 2 ≤ k → f (k - 1) ∣ f k := fun _ hk ↦ pow_sq_dvd hk
  have hrec := primeSeries_recurrence hf1 hgrow hdvd hn
  rw [← hardyWrightConstTwo_eq_primeSeries] at hrec
  have hdiv : f n / f (n - 1) = r ^ (2 * n - 1) := by
    have hn_sq : n ^ 2 = (2 * n - 1) + (n - 1) ^ 2 := by
      zify [show 1 ≤ n by omega, show 1 ≤ 2 * n by omega]
      ring
    have hsplit : f n = r ^ (2 * n - 1) * f (n - 1) := by
      simp only [f, hn_sq, pow_add]
    have hfn1_pos : 0 < f (n - 1) := pow_pos (by omega : 0 < r) _
    rw [hsplit]
    exact Nat.mul_div_left _ hfn1_pos
  rw [hdiv] at hrec
  simpa only [f, Nat.cast_pow] using hrec

/-- Prime recurrence for `hardyWrightConstTwo r` extended to all `n ≥ 1` when `r ≥ 3`. -/
theorem hardyWrightConstTwo_prime_recurrence_of_three_le {r : ℕ} (hr : 3 ≤ r)
    {n : ℕ} (hn : 1 ≤ n) :
    (Nat.nth Nat.Prime (n - 1) : ℤ) =
      ⌊(r : ℝ) ^ (n ^ 2) * hardyWrightConstTwo r⌋ -
        (r : ℤ) ^ (2 * n - 1) * ⌊(r : ℝ) ^ ((n - 1) ^ 2) * hardyWrightConstTwo r⌋ := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hfloor1 := hardyWrightConstTwo_floor_one (by omega : 2 ≤ r)
    rw [Nat.nth_prime_zero_eq_two] at hfloor1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hlt3 : (r : ℝ) * hardyWrightConstTwo r < 3 := by
      have h := (Int.floor_eq_iff.mp hfloor1.symm).2
      norm_num at h
      exact h
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hlt1 : hardyWrightConstTwo r < 1 := by
      have hmul : (r : ℝ) * hardyWrightConstTwo r < (r : ℝ) * 1 := by linarith
      exact lt_of_mul_lt_mul_left hmul hr_pos.le
    have hnonneg : 0 ≤ hardyWrightConstTwo r := tsum_nonneg fun k ↦ by positivity
    have hfloor0 : ⌊(r : ℝ) ^ ((1 - 1) ^ 2) * hardyWrightConstTwo r⌋ = 0 := by
      rw [Nat.sub_self, zero_pow two_ne_zero, pow_zero, one_mul]
      exact Int.floor_eq_zero_iff.mpr ⟨hnonneg, hlt1⟩
    rw [Nat.sub_self, one_pow, pow_one, ← hfloor1, hfloor0, mul_zero, sub_zero]
    simp [Nat.nth_prime_zero_eq_two]
  · exact hardyWrightConstTwo_prime_recurrence (by omega) hn2

/-- Witness at `r = 2` and `n = 1` showing `⌊2 ^ (1 ^ 2) * hardyWrightConstTwo 2⌋ -`
`2 ^ (2 * 1 - 1) * ⌊2 ^ ((1 - 1) ^ 2) * hardyWrightConstTwo 2⌋` differs from
`Nat.nth Nat.Prime (1 - 1)` (the left-hand side is `0`, while `p_1 = 2`). -/
theorem hardyWrightConstTwo_two_n_one_ne :
    ⌊(2 : ℝ) ^ (1 ^ 2) * hardyWrightConstTwo 2⌋ -
        (2 : ℤ) ^ (2 * 1 - 1) * ⌊(2 : ℝ) ^ ((1 - 1) ^ 2) * hardyWrightConstTwo 2⌋ ≠
      (Nat.nth Nat.Prime (1 - 1) : ℤ) := by
  have hfloor1 := hardyWrightConstTwo_floor_one (r := 2) le_rfl
  rw [Nat.nth_prime_zero_eq_two] at hfloor1
  have hlt3 : (2 : ℝ) * hardyWrightConstTwo 2 < 3 := by
    have h := (Int.floor_eq_iff.mp hfloor1.symm).2
    norm_num at h
    exact h
  have hsum : Summable (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ) / ((2 : ℕ) : ℝ) ^ ((k + 1) ^ 2)) := by
    have h := summable_primeSeries_of_ge_two_pow_mul (f := fun k ↦ 2 ^ (k ^ 2)) (by norm_num)
      (fun _ hk ↦ pow_sq_growth le_rfl hk)
    simpa [Nat.cast_pow] using h
  have htsum := hsum.tsum_eq_zero_add
  have htail_pos : 0 < ∑' k : ℕ,
      (Nat.nth Nat.Prime (k + 1) : ℝ) / ((2 : ℕ) : ℝ) ^ ((k + 1 + 1) ^ 2) := by
    have hshift : Summable (fun k : ℕ ↦
        (Nat.nth Nat.Prime (k + 1) : ℝ) / ((2 : ℕ) : ℝ) ^ ((k + 1 + 1) ^ 2)) :=
      (summable_nat_add_iff 1).mpr hsum
    refine hshift.tsum_pos (fun k ↦ by positivity) 0 ?_
    have hp : (0 : ℝ) < (Nat.nth Nat.Prime 1 : ℝ) := by exact_mod_cast (Nat.prime_nth_prime 1).pos
    positivity
  have hge1 : 1 ≤ hardyWrightConstTwo 2 := by
    rw [hardyWrightConstTwo_def, htsum, Nat.nth_prime_zero_eq_two]
    norm_num
    linarith
  have hlt2 : hardyWrightConstTwo 2 < 2 := by linarith
  have hfloor0 : ⌊hardyWrightConstTwo 2⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; exact hge1, by norm_num; exact hlt2⟩
  have hfloor1' : ⌊(2 : ℝ) * hardyWrightConstTwo 2⌋ = 2 := by
    simpa only [Nat.cast_ofNat] using hfloor1.symm
  norm_num
  rw [hfloor1', hfloor0]
  norm_num

end HardyWright

section RemarkScales

/-- Admissible growth inequality for `f(k) = r ^ k * a ^ (m ^ k)` when `r, a, m ≥ 2` and
`k ≥ 2`. -/
theorem powMulPowPow_growth {r a m k : ℕ} (hr : 2 ≤ r) (ha : 2 ≤ a) (hm : 2 ≤ m)
    (hk : 2 ≤ k) :
    2 ^ (k + 1) * (r ^ (k - 1) * a ^ (m ^ (k - 1))) ≤ r ^ k * a ^ (m ^ k) := by
  have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hmk : m ^ k = (m - 1) * m ^ (k - 1) + m ^ (k - 1) := by
    calc
      m ^ k = m * m ^ (k - 1) := by conv_lhs => rw [hk1, pow_succ']
      _ = ((m - 1) + 1) * m ^ (k - 1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = (m - 1) * m ^ (k - 1) + m ^ (k - 1) := by rw [add_mul, one_mul]
  have hsplit : r ^ k * a ^ (m ^ k) =
      (r * a ^ ((m - 1) * m ^ (k - 1))) * (r ^ (k - 1) * a ^ (m ^ (k - 1))) := by
    conv_lhs =>
      rw [hmk, pow_add]
      lhs
      rw [hk1, pow_succ']
    ring
  have hk_le_pow : k ≤ 2 ^ (k - 1) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hk
    clear hk hk1 hmk hsplit
    induction t with
    | zero => norm_num
    | succ t ih =>
      calc
        t + 1 + 2 = (t + 2) + 1 := by omega
        _ ≤ 2 ^ (t + 2 - 1) + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ (t + 2 - 1) + 2 ^ (t + 2 - 1) :=
          Nat.add_le_add_left (Nat.one_le_two_pow) _
        _ = 2 ^ (t + 1 + 2 - 1) := by
          have hexp : t + 1 + 2 - 1 = (t + 2 - 1) + 1 := by omega
          rw [hexp, pow_succ, mul_two]
  have hexp : k ≤ (m - 1) * m ^ (k - 1) :=
    calc
      k ≤ 2 ^ (k - 1) := hk_le_pow
      _ ≤ m ^ (k - 1) := Nat.pow_le_pow_left hm _
      _ = 1 * m ^ (k - 1) := (one_mul _).symm
      _ ≤ (m - 1) * m ^ (k - 1) := Nat.mul_le_mul_right _ (by omega)
  have hfactor : 2 ^ (k + 1) ≤ r * a ^ ((m - 1) * m ^ (k - 1)) := by
    rw [pow_succ']
    refine Nat.mul_le_mul hr ?_
    exact le_trans (Nat.pow_le_pow_right (by norm_num) hexp) (Nat.pow_le_pow_left ha _)
  rw [hsplit]
  exact Nat.mul_le_mul_right _ hfactor

/-- Consecutive divisibility for `f(k) = r ^ k * a ^ (m ^ k)` when `m ≥ 1` and `k ≥ 2`. -/
theorem powMulPowPow_dvd {r a m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    r ^ (k - 1) * a ^ (m ^ (k - 1)) ∣ r ^ k * a ^ (m ^ k) := by
  refine mul_dvd_mul (Nat.pow_dvd_pow r (by omega)) (Nat.pow_dvd_pow a ?_)
  have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  rw [hk1, pow_succ']
  exact Nat.le_mul_of_pos_left _ hm

/-- Exact threshold for the `k = 2` growth inequality of `f(k) = r ^ k * a ^ (k!)` when
`r, a ≥ 1`: `2 ^ 3 * f(1) ≤ f(2) ↔ 8 ≤ r * a`. -/
theorem powMulPowFactorial_growth_iff_at_two {r a : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) :
    2 ^ 3 * (r ^ 1 * a ^ Nat.factorial 1) ≤ r ^ 2 * a ^ Nat.factorial 2 ↔ 8 ≤ r * a := by
  simp only [Nat.factorial_one, Nat.factorial_two, pow_one]
  have hra_pos : 0 < r * a := Nat.mul_pos hr ha
  have hsq : r ^ 2 * a ^ 2 = (r * a) * (r * a) := by ring
  rw [hsq, show (2 ^ 3 : ℕ) = 8 by norm_num]
  exact Nat.mul_le_mul_right_iff hra_pos

/-- Admissible growth inequality for `f(k) = r ^ k * a ^ (k!)` at all `k ≥ 3` when
`r, a ≥ 2`. -/
theorem powMulPowFactorial_growth_of_three_le {r a k : ℕ} (hr : 2 ≤ r) (ha : 2 ≤ a)
    (hk : 3 ≤ k) :
    2 ^ (k + 1) * (r ^ (k - 1) * a ^ Nat.factorial (k - 1)) ≤ r ^ k * a ^ Nat.factorial k := by
  have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hfact : Nat.factorial k = (k - 1) * Nat.factorial (k - 1) + Nat.factorial (k - 1) := by
    conv_lhs => rw [hk1, Nat.factorial_succ, add_mul, one_mul]
  have hsplit : r ^ k * a ^ Nat.factorial k =
      (r * a ^ ((k - 1) * Nat.factorial (k - 1))) *
        (r ^ (k - 1) * a ^ Nat.factorial (k - 1)) := by
    conv_lhs =>
      rw [hfact, pow_add]
      lhs
      rw [hk1, pow_succ']
    ring
  have hle_fact : 2 ≤ Nat.factorial (k - 1) :=
    le_trans (by omega : 2 ≤ k - 1) (Nat.self_le_factorial (k - 1))
  have hexp : k ≤ (k - 1) * Nat.factorial (k - 1) := by
    calc
      k ≤ 2 * (k - 1) := by omega
      _ = (k - 1) * 2 := Nat.mul_comm _ _
      _ ≤ (k - 1) * Nat.factorial (k - 1) := Nat.mul_le_mul_left _ hle_fact
  have hfactor : 2 ^ (k + 1) ≤ r * a ^ ((k - 1) * Nat.factorial (k - 1)) := by
    rw [pow_succ']
    refine Nat.mul_le_mul hr ?_
    exact le_trans (Nat.pow_le_pow_right (by norm_num) hexp) (Nat.pow_le_pow_left ha _)
  rw [hsplit]
  exact Nat.mul_le_mul_right _ hfactor

/-- Admissible growth inequality for `f(k) = r ^ k * a ^ (k!)` for all `k ≥ 2` when
`r, a ≥ 2` and `8 ≤ r * a`. -/
theorem powMulPowFactorial_growth_of_eight_le {r a k : ℕ} (hr : 2 ≤ r) (ha : 2 ≤ a)
    (hra : 8 ≤ r * a) (hk : 2 ≤ k) :
    2 ^ (k + 1) * (r ^ (k - 1) * a ^ Nat.factorial (k - 1)) ≤ r ^ k * a ^ Nat.factorial k := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · exact (powMulPowFactorial_growth_iff_at_two (by omega) (by omega)).mpr hra
  · exact powMulPowFactorial_growth_of_three_le hr ha hk3

/-- Consecutive divisibility for `f(k) = r ^ k * a ^ (k!)` when `k ≥ 2`. -/
theorem powMulPowFactorial_dvd {r a k : ℕ} (hk : 2 ≤ k) :
    r ^ (k - 1) * a ^ Nat.factorial (k - 1) ∣ r ^ k * a ^ Nat.factorial k :=
  mul_dvd_mul (Nat.pow_dvd_pow r (by omega))
    (Nat.pow_dvd_pow a (Nat.factorial_le (by omega)))

end RemarkScales

end Papers.arxiv_2012_11750
