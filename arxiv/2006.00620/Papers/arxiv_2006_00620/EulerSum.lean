module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mümün Can, Levent Kargın, Ayhan Dil, Gültekin Soylu, "Euler sums of generalized harmonic numbers
and connected extensions", arXiv:2006.00620v2 (revised March 17, 2021),
https://arxiv.org/abs/2006.00620. Original paper copyright (c) 2020-2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2006_00620.ClassicalEvaluations
public import Papers.arxiv_2006_00620.HyperharmonicReduction

import PaperLib.NumberTheory.Harmonic.OddZetaBound

/-!
# Euler Sums of Generalized Hyperharmonic Numbers and Theorem 3 Reduction

This module formalizes the Dirichlet series, Dil–Boyadzhiev formula, and Theorem 3 reduction for
Euler sums of generalized hyperharmonic numbers from Sections 1 and 2 of Mümün Can, Levent Kargın,
Ayhan Dil, and Gültekin Soylu, *Euler sums of generalized harmonic numbers and connected
extensions* (`arXiv:2006.00620v2`):
* Euler sums of generalized hyperharmonic numbers
  $\zeta_{H^{(p, q)}}(r) = \sum_{n=1}^\infty \frac{H_n^{(p, q)}}{n^r}$
  (`genHyperharmonicEulerSum`) and Conway–Guy hyperharmonic Euler sums
  $\zeta_{h^{(q)}}(r) = \zeta_{H^{(1, q)}}(r)$ (`hyperharmonicEulerSum`), together with their
  specializations, summability for $p \ge 1$ and $r > q + 1$, nonnegativity, and strict lower
  bound $> 1$;
* the Dil–Boyadzhiev Stirling-number evaluation of $\zeta_{h^{(q)}}(r)$ in terms of classical
  Euler sums $\zeta_H(r - k + 1)$, Riemann zeta values, and shifted reciprocal series
  $\mu(r - k + 1, j)$ (`hyperharmonicEulerSum_eq_stirling_sum`, Eq. `(6)`);
* Theorem 3 (`genHyperharmonicEulerSum_succ`), expressing $\zeta_{H^{(p, q + 1)}}(r)$ as a finite
  linear combination of generalized-harmonic Euler sums $\zeta_{H^{(p - k)}}(r + k - m)$, explicit
  low-order specializations at $q + 1 \in \{2, 3, 4\}$, and counterexamples refuting the
  swapped-argument formulas printed in Section 1.

## Main declarations

- `Papers.arxiv_2006_00620.genHyperharmonicEulerSum`,
  `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_def`,
  `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_one_mid`,
  `Papers.arxiv_2006_00620.hyperharmonicEulerSum`,
  `Papers.arxiv_2006_00620.hyperharmonicEulerSum_def`,
  `Papers.arxiv_2006_00620.hyperharmonicEulerSum_eq_tsum`,
  `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_one_left`,
  `Papers.arxiv_2006_00620.hyperharmonicEulerSum_one_left`,
  `Papers.arxiv_2006_00620.summable_genHyperharmonicEulerSum`,
  `Papers.arxiv_2006_00620.summable_hyperharmonicEulerSum`,
  `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_nonneg`,
  `Papers.arxiv_2006_00620.one_lt_genHyperharmonicEulerSum`,
  `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_pos`,
  `Papers.arxiv_2006_00620.one_lt_hyperharmonicEulerSum`: generalized and classical
  hyperharmonic Euler sums, convergence, and positivity.
- `Papers.arxiv_2006_00620.hyperharmonicEulerSum_eq_stirling_sum`: Dil–Boyadzhiev identity for
  $\zeta_{h^{(q)}}(r)$ ($q \ge 1$, $r > q$).
- `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_succ`,
  `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_two`,
  `Papers.arxiv_2006_00620.two_mul_genHyperharmonicEulerSum_three`,
  `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_four`,
  `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_two_ne_swapped`,
  `Papers.arxiv_2006_00620.two_mul_genHyperharmonicEulerSum_three_ne_swapped`: Theorem 3
  reduction, order-$2, 3, 4$ specializations, and counterexamples to the swapped-argument formulas
  printed in Section 1.

## Source correspondence

- `arXiv:2006.00620v2`, Section 1, Eq. `(5)` (`main.tex` line 168) and `main.tex` line 231:
  `genHyperharmonicEulerSum`, `genHyperharmonicEulerSum_def`, `genHyperharmonicEulerSum_one_mid`,
  `hyperharmonicEulerSum`, `hyperharmonicEulerSum_def`, `hyperharmonicEulerSum_eq_tsum`,
  `genHyperharmonicEulerSum_one_left`, `hyperharmonicEulerSum_one_left`,
  `summable_genHyperharmonicEulerSum`, `summable_hyperharmonicEulerSum`,
  `genHyperharmonicEulerSum_nonneg`, `one_lt_genHyperharmonicEulerSum`,
  `genHyperharmonicEulerSum_pos`, `one_lt_hyperharmonicEulerSum`.
- `arXiv:2006.00620v2`, Section 1, Eq. `(6)` (`main.tex` lines 172–183):
  `hyperharmonicEulerSum_eq_stirling_sum`.
- `arXiv:2006.00620v2`, Section 1 (`main.tex` lines 239–247, 265–272) and Section 2, Theorem 3
  (`main.tex` lines 506–518, 559–568): `genHyperharmonicEulerSum_succ`,
  `genHyperharmonicEulerSum_two`, `two_mul_genHyperharmonicEulerSum_three`,
  `genHyperharmonicEulerSum_four`, `genHyperharmonicEulerSum_two_ne_swapped`,
  `two_mul_genHyperharmonicEulerSum_three_ne_swapped`.

## Formalization notes

- In `arXiv:2006.00620v2`, Section 1 (`main.tex` lines 239–247), the introductory formulas for
  $\zeta_{H^{(p, 2)}}(r)$ and $2\zeta_{H^{(p, 3)}}(r)$ interchange the numerator weight and
  denominator exponent in every $\zeta_{H^{(\cdot)}}(\cdot)$ term on the right-hand side. The
  convergent specializations $(p, r) = (3, 5)$ and $(p, r) = (4, 5)$ refute the printed right-hand
  sides (`genHyperharmonicEulerSum_two_ne_swapped`,
  `two_mul_genHyperharmonicEulerSum_three_ne_swapped`), while Theorem 3 yields the repaired
  identities `genHyperharmonicEulerSum_two` and `two_mul_genHyperharmonicEulerSum_three`.
-/

@[expose] public section

namespace Papers.arxiv_2006_00620

open Finset Harmonic

/-! ### Generalized Hyperharmonic and Conway–Guy Hyperharmonic Euler Sums -/

/-- For an integer weight $p \in \mathbb{Z}$, an integer order $q \in \mathbb{Z}$, and a
denominator exponent $r \in \mathbb{N}$, the generalized hyperharmonic Euler sum
$\zeta_{H^{(p, q)}}(r)$ is $\sum_{n=0}^\infty \frac{H_{n+1}^{(p, q)}}{(n + 1)^r}$. -/
noncomputable def genHyperharmonicEulerSum (p q : ℤ) (r : ℕ) : ℝ :=
  ∑' n : ℕ, genHyperharmonic p q (n + 1) / ((n : ℝ) + 1) ^ r

/-- Defining series representation of `genHyperharmonicEulerSum`. -/
theorem genHyperharmonicEulerSum_def (p q : ℤ) (r : ℕ) :
    genHyperharmonicEulerSum p q r =
      ∑' n : ℕ, genHyperharmonic p q (n + 1) / ((n : ℝ) + 1) ^ r := rfl

/-- At order $q = 1$, $\zeta_{H^{(p, 1)}}(r)$ coincides with `intLinearEulerSum` at $(p, r)$. -/
@[simp, grind =]
theorem genHyperharmonicEulerSum_one_mid (p : ℤ) (r : ℕ) :
    genHyperharmonicEulerSum p 1 r = intLinearEulerSum p r := by
  rw [genHyperharmonicEulerSum_def, intLinearEulerSum_def]
  refine tsum_congr fun n ↦ ?_
  rw [genHyperharmonic_one_mid]

/-- For a nonnegative integer order $q \in \mathbb{N}$ and a denominator exponent
$r \in \mathbb{N}$, the Conway–Guy hyperharmonic Euler sum is
$\zeta_{h^{(q)}}(r) = \zeta_{H^{(1, q)}}(r)$. -/
noncomputable def hyperharmonicEulerSum (q r : ℕ) : ℝ :=
  genHyperharmonicEulerSum 1 (q : ℤ) r

/-- Defining identity of `hyperharmonicEulerSum` in terms of `genHyperharmonicEulerSum`. -/
theorem hyperharmonicEulerSum_def (q r : ℕ) :
    hyperharmonicEulerSum q r = genHyperharmonicEulerSum 1 (q : ℤ) r := rfl

/-- Series representation $\zeta_{h^{(q)}}(r) = \sum_{n=0}^\infty \frac{h_{n+1}^{(q)}}{(n + 1)^r}$
in terms of `hyperharmonic`. -/
theorem hyperharmonicEulerSum_eq_tsum (q r : ℕ) :
    hyperharmonicEulerSum q r =
      ∑' n : ℕ, hyperharmonic q (n + 1) / ((n : ℝ) + 1) ^ r := by
  rw [hyperharmonicEulerSum_def, genHyperharmonicEulerSum_def]
  simp_rw [genHyperharmonic_one_left]

/-- At weight $p = 1$ and nonnegative integer order $q \in \mathbb{N}$,
`genHyperharmonicEulerSum` simplifies to `hyperharmonicEulerSum`. -/
@[simp, grind =]
theorem genHyperharmonicEulerSum_one_left (q r : ℕ) :
    genHyperharmonicEulerSum 1 (q : ℤ) r = hyperharmonicEulerSum q r := rfl

/-- At order $q = 1$, `hyperharmonicEulerSum` coincides with classical
`Harmonic.linearEulerSum` at $(1, r)$. -/
@[simp, grind =]
theorem hyperharmonicEulerSum_one_left (r : ℕ) :
    hyperharmonicEulerSum 1 r = linearEulerSum 1 r := by
  rw [hyperharmonicEulerSum_def, Nat.cast_one, genHyperharmonicEulerSum_one_mid, ← Nat.cast_one,
    intLinearEulerSum_natCast]

private lemma hasSum_genHyperharmonicEulerSum_succ {p : ℤ} {q r : ℕ} (hp : 1 ≤ p)
    (hr : q + 1 < r) :
    HasSum (fun n : ℕ ↦ genHyperharmonic p ((q : ℤ) + 1) (n + 1) / ((n : ℝ) + 1) ^ r)
      (1 / (q.factorial : ℝ) *
        ∑ m ∈ range (q + 1), ∑ k ∈ range (m + 1),
          (-1 : ℝ) ^ k * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
            intLinearEulerSum (p - (k : ℤ)) (r + k - m)) := by
  have hsum :
      HasSum
        (fun n : ℕ ↦
          1 / (q.factorial : ℝ) *
            ∑ m ∈ range (q + 1), ∑ k ∈ range (m + 1),
              (-1 : ℝ) ^ k * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
                (genHarmonic (n + 1) (((p - (k : ℤ)) : ℤ) : ℝ) / ((n : ℝ) + 1) ^ (r + k - m)))
        (1 / (q.factorial : ℝ) *
          ∑ m ∈ range (q + 1), ∑ k ∈ range (m + 1),
            (-1 : ℝ) ^ k * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
              intLinearEulerSum (p - (k : ℤ)) (r + k - m)) := by
    refine (hasSum_sum fun m hm ↦ hasSum_sum fun k hk ↦ ?_).mul_left (1 / (q.factorial : ℝ))
    rw [mem_range] at hm hk
    have hrkm : 2 ≤ r + k - m := by omega
    have hprkm : 2 < ((r + k - m : ℕ) : ℤ) + (p - (k : ℤ)) := by omega
    have hs := intLinearEulerSum_def (p - (k : ℤ)) (r + k - m) ▸
      (summable_intLinearEulerSum hrkm hprkm).hasSum
    exact hs.mul_left ((-1 : ℝ) ^ k * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ))
  refine hsum.congr_fun fun n ↦ ?_
  rw [genHyperharmonic_succ_eq_sum_stirlingFirst p q (n + 1), mul_div_assoc]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [sum_div]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hm hk
  have hn1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hpow : ((n : ℝ) + 1) ^ r = ((n : ℝ) + 1) ^ (m - k) * ((n : ℝ) + 1) ^ (r + k - m) := by
    rw [← pow_add]
    congr 1
    omega
  have hne : ((n : ℝ) + 1) ^ (m - k) ≠ 0 := pow_ne_zero _ (by positivity)
  rw [hn1, hpow]
  field_simp [hne]

/-- For every integer weight $p \ge 1$ and natural numbers $q, r \in \mathbb{N}$ with $r > q + 1$,
the Dirichlet series $\sum_{n=0}^\infty \frac{H_{n+1}^{(p, q + 1)}}{(n + 1)^r}$ is summable. -/
theorem summable_genHyperharmonicEulerSum {p : ℤ} {q r : ℕ} (hp : 1 ≤ p) (hr : q + 1 < r) :
    Summable (fun n : ℕ ↦ genHyperharmonic p ((q : ℤ) + 1) (n + 1) / ((n : ℝ) + 1) ^ r) :=
  (hasSum_genHyperharmonicEulerSum_succ hp hr).summable

/-- For all natural numbers $q \ge 1$ and $r > q$, the Conway–Guy hyperharmonic Dirichlet series
$\sum_{n=0}^\infty \frac{h_{n+1}^{(q)}}{(n + 1)^r}$ is summable. -/
theorem summable_hyperharmonicEulerSum {q r : ℕ} (hq : 1 ≤ q) (hr : q < r) :
    Summable (fun n : ℕ ↦ hyperharmonic q (n + 1) / ((n : ℝ) + 1) ^ r) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; rfl
  refine (summable_genHyperharmonicEulerSum (p := 1) (q := m) (r := r) le_rfl hr).congr fun n ↦ ?_
  rw [hyperharmonic_def, hcast]

/-- For every nonnegative integer order $q \ge 0$, integer weight $p \in \mathbb{Z}$, and
denominator exponent $r \in \mathbb{N}$, `genHyperharmonicEulerSum` is nonnegative. -/
theorem genHyperharmonicEulerSum_nonneg {q : ℤ} (hq : 0 ≤ q) (p : ℤ) (r : ℕ) :
    0 ≤ genHyperharmonicEulerSum p q r := by
  rw [genHyperharmonicEulerSum_def]
  exact tsum_nonneg fun n ↦ div_nonneg (genHyperharmonic_nonneg hq p (n + 1)) (by positivity)

/-- For every integer weight $p \ge 1$ and natural numbers $q, r \in \mathbb{N}$ with $r > q + 1$,
$\zeta_{H^{(p, q + 1)}}(r) > 1$. -/
theorem one_lt_genHyperharmonicEulerSum {p : ℤ} {q r : ℕ} (hp : 1 ≤ p) (hr : q + 1 < r) :
    1 < genHyperharmonicEulerSum p ((q : ℤ) + 1) r := by
  have hq0 : (0 : ℤ) ≤ (q : ℤ) + 1 := by positivity
  have hle := (summable_genHyperharmonicEulerSum hp hr).sum_le_tsum ({0, 1} : Finset ℕ) fun n _ ↦
    div_nonneg (genHyperharmonic_nonneg hq0 p (n + 1)) (by positivity)
  rw [sum_pair (by decide), ← genHyperharmonicEulerSum_def] at hle
  have h0 : genHyperharmonic p ((q : ℤ) + 1) (0 + 1) / (((0 : ℕ) : ℝ) + 1) ^ r = 1 := by
    simp [genHyperharmonic_one_right hq0 p]
  have h1 : 0 < genHyperharmonic p ((q : ℤ) + 1) (1 + 1) / (((1 : ℕ) : ℝ) + 1) ^ r :=
    div_pos (genHyperharmonic_pos hq0 p (by omega)) (by positivity)
  linarith

/-- Strict positivity of $\zeta_{H^{(p, q + 1)}}(r)$ for $p \ge 1$ and $r > q + 1$. -/
theorem genHyperharmonicEulerSum_pos {p : ℤ} {q r : ℕ} (hp : 1 ≤ p) (hr : q + 1 < r) :
    0 < genHyperharmonicEulerSum p ((q : ℤ) + 1) r :=
  lt_trans zero_lt_one (one_lt_genHyperharmonicEulerSum hp hr)

/-- Strict lower bound $\zeta_{h^{(q)}}(r) > 1$ for $q \ge 1$ and $r > q$. -/
theorem one_lt_hyperharmonicEulerSum {q r : ℕ} (hq : 1 ≤ q) (hr : q < r) :
    1 < hyperharmonicEulerSum q r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [hyperharmonicEulerSum_def, Nat.cast_add, Nat.cast_one]
  exact one_lt_genHyperharmonicEulerSum le_rfl hr

/-! ### Dil–Boyadzhiev Identity for Conway–Guy Hyperharmonic Euler Sums -/

private lemma prod_nat_add_one_eq_mul_factorial_choose (n m : ℕ) :
    ∏ j ∈ range (m + 1), (n + 1 + j) = (n + 1) * (m.factorial * (n + 1 + m).choose m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih]
    have hch := Nat.add_one_mul_choose_eq (n + 1 + m) m
    calc
      (n + 1) * (m.factorial * (n + 1 + m).choose m) * (n + 1 + (m + 1))
          = (n + 1) * m.factorial * ((n + 1 + m + 1) * (n + 1 + m).choose m) := by ring
      _ = (n + 1) * m.factorial * ((n + 1 + m + 1).choose (m + 1) * (m + 1)) := by rw [hch]
      _ = (n + 1) * ((m + 1).factorial * (n + 1 + (m + 1)).choose (m + 1)) := by
        rw [Nat.factorial_succ, show n + 1 + (m + 1) = n + 1 + m + 1 by omega]
        ring

private lemma choose_nat_add_eq_sum_stirlingFirst {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    ((n + q).choose (q - 1) : ℝ) =
      1 / ((q - 1).factorial : ℝ) *
        ∑ k ∈ Icc 1 q, (Nat.stirlingFirst q k : ℝ) * ((n : ℝ) + 1) ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  simp only [Nat.add_sub_cancel]
  have hprod_real :
      ∏ j ∈ range (m + 1), (((n : ℝ) + 1) + (0 : ℕ) + (j : ℝ)) =
        ((n : ℝ) + 1) * ((m.factorial : ℝ) * ((n + (m + 1)).choose m : ℝ)) := by
    have hnat := congrArg (Nat.cast (R := ℝ)) (prod_nat_add_one_eq_mul_factorial_choose n m)
    rw [Nat.cast_prod, show n + 1 + m = n + (m + 1) by omega] at hnat
    push_cast at hnat
    refine (prod_congr rfl fun j _ ↦ ?_).trans hnat
    push_cast
    ring
  rw [prod_add_eq_sum_rStirlingFirst 0 (m + 1) ((n : ℝ) + 1)] at hprod_real
  simp only [rStirlingFirst_zero_left] at hprod_real
  have hrange : range (m + 1 + 1) = insert 0 (Icc 1 (m + 1)) := by
    ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hrange, sum_insert (by simp), Nat.stirlingFirst_succ_zero, Nat.cast_zero, zero_mul,
    zero_add] at hprod_real
  have hpull :
      ∑ k ∈ Icc 1 (m + 1), (Nat.stirlingFirst (m + 1) k : ℝ) * ((n : ℝ) + 1) ^ k =
        ((n : ℝ) + 1) *
          ∑ k ∈ Icc 1 (m + 1), (Nat.stirlingFirst (m + 1) k : ℝ) * ((n : ℝ) + 1) ^ (k - 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hpow : ((n : ℝ) + 1) ^ k = ((n : ℝ) + 1) ^ (k - 1) * ((n : ℝ) + 1) := by
      conv_lhs => rw [Nat.eq_add_of_sub_eq hk1 rfl, pow_succ]
    rw [hpow]
    ring
  rw [hpull] at hprod_real
  have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hcancel := mul_left_cancel₀ hn_ne hprod_real
  rw [hcancel, ← mul_assoc, one_div_mul_cancel hfac_ne, one_mul]

private lemma harmonic_add_sub_harmonic {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    (harmonic (n + q) : ℝ) - (harmonic (q - 1) : ℝ) =
      (harmonic (n + 1) : ℝ) - (harmonic (q - 1) : ℝ) +
        ∑ j ∈ Icc 1 (q - 1), 1 / ((n : ℝ) + 1 + (j : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  clear hq
  simp only [Nat.add_sub_cancel]
  suffices hadd :
      (harmonic (n + (m + 1)) : ℝ) =
        (harmonic (n + 1) : ℝ) + ∑ j ∈ Icc 1 m, 1 / ((n : ℝ) + 1 + (j : ℝ)) by
    linarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show n + (m + 1 + 1) = (n + (m + 1)) + 1 by omega, harmonic_succ, Rat.cast_add,
      Rat.cast_inv, Rat.cast_natCast, ih, sum_Icc_succ_top (Nat.succ_pos m), ← one_div]
    have hcast : ((n + (m + 1) + 1 : ℕ) : ℝ) = (n : ℝ) + 1 + ((m + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast, add_assoc]

/-- Dil–Boyadzhiev identity expressing the Conway–Guy hyperharmonic Euler sum
$\zeta_{h^{(q)}}(r)$ ($q \ge 1$, $r > q$) in terms of classical Euler sums
$\zeta_H(r - k + 1)$, Riemann zeta values $\mathrm{Re}\,\zeta(r - k + 1)$, and shifted reciprocal
series $\mu(r - k + 1, j)$. -/
theorem hyperharmonicEulerSum_eq_stirling_sum {q r : ℕ} (hq : 1 ≤ q) (hr : q < r) :
    hyperharmonicEulerSum q r =
      1 / ((q - 1).factorial : ℝ) *
        ∑ k ∈ Finset.Icc 1 q,
          (Nat.stirlingFirst q k : ℝ) *
            (linearEulerSum 1 (r - k + 1) -
              (harmonic (q - 1) : ℝ) * (riemannZeta (((r - k + 1 : ℕ) : ℂ))).re +
              ∑ j ∈ Finset.Icc 1 (q - 1), shiftedHarmonicSeries (r - k + 1) j) := by
  rw [hyperharmonicEulerSum_eq_tsum]
  have hsum :
      HasSum
        (fun n : ℕ ↦
          1 / ((q - 1).factorial : ℝ) *
            ∑ k ∈ Icc 1 q,
              (Nat.stirlingFirst q k : ℝ) *
                ((harmonic (n + 1) : ℝ) / ((n : ℝ) + 1) ^ (r - k + 1) -
                  (harmonic (q - 1) : ℝ) * (1 / ((n : ℝ) + 1) ^ (r - k + 1)) +
                  ∑ j ∈ Icc 1 (q - 1),
                    1 / (((n : ℝ) + 1) ^ (r - k + 1) * ((n : ℝ) + 1 + (j : ℝ)))))
        (1 / ((q - 1).factorial : ℝ) *
          ∑ k ∈ Icc 1 q,
            (Nat.stirlingFirst q k : ℝ) *
              (linearEulerSum 1 (r - k + 1) -
                (harmonic (q - 1) : ℝ) * (riemannZeta (((r - k + 1 : ℕ) : ℂ))).re +
                ∑ j ∈ Icc 1 (q - 1), shiftedHarmonicSeries (r - k + 1) j)) := by
    refine (hasSum_sum fun k hk ↦ ?_).mul_left (1 / ((q - 1).factorial : ℝ))
    have hs_ge : 2 ≤ r - k + 1 := by rw [mem_Icc] at hk; omega
    have hs1 : HasSum (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) / ((n : ℝ) + 1) ^ (r - k + 1))
        (linearEulerSum 1 (r - k + 1)) := by
      refine (linearEulerSum_def 1 (r - k + 1) ▸
        (summable_linearEulerSum le_rfl hs_ge).hasSum).congr_fun fun n ↦ ?_
      rw [Nat.cast_one, genHarmonic_one]
    have hs2 : HasSum (fun n : ℕ ↦ (harmonic (q - 1) : ℝ) * (1 / ((n : ℝ) + 1) ^ (r - k + 1)))
        ((harmonic (q - 1) : ℝ) * (riemannZeta (((r - k + 1 : ℕ) : ℂ))).re) :=
      (hasSum_one_div_nat_add_one_pow hs_ge).mul_left (harmonic (q - 1) : ℝ)
    have hs3 :
        HasSum
          (fun n : ℕ ↦
            ∑ j ∈ Icc 1 (q - 1), 1 / (((n : ℝ) + 1) ^ (r - k + 1) * ((n : ℝ) + 1 + (j : ℝ))))
          (∑ j ∈ Icc 1 (q - 1), shiftedHarmonicSeries (r - k + 1) j) :=
      hasSum_sum fun j _ ↦ shiftedHarmonicSeries_def (r - k + 1) j ▸
        (summable_shiftedHarmonicSeries (by omega) j).hasSum
    exact ((hs1.sub hs2).add hs3).mul_left (Nat.stirlingFirst q k : ℝ)
  refine (hsum.congr_fun fun n ↦ ?_).tsum_eq
  rw [hyperharmonic_eq_choose_mul_sub hq (n + 1), show n + 1 + q - 1 = n + q by omega,
    choose_nat_add_eq_sum_stirlingFirst hq n, harmonic_add_sub_harmonic hq n, mul_assoc,
    mul_div_assoc]
  congr 1
  rw [sum_mul, sum_div]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_Icc] at hk
  have hpow : ((n : ℝ) + 1) ^ r = ((n : ℝ) + 1) ^ (k - 1) * ((n : ℝ) + 1) ^ (r - k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hne1 : ((n : ℝ) + 1) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by positivity)
  have hne2 : ((n : ℝ) + 1) ^ (r - k + 1) ≠ 0 := pow_ne_zero _ (by positivity)
  rw [hpow, mul_assoc ((Nat.stirlingFirst q k : ℝ)), mul_div_assoc]
  congr 1
  have hinner :
      ((n : ℝ) + 1) ^ (k - 1) *
          ((harmonic (n + 1) : ℝ) - (harmonic (q - 1) : ℝ) +
            ∑ j ∈ Icc 1 (q - 1), 1 / ((n : ℝ) + 1 + (j : ℝ))) /
          (((n : ℝ) + 1) ^ (k - 1) * ((n : ℝ) + 1) ^ (r - k + 1)) =
        ((harmonic (n + 1) : ℝ) - (harmonic (q - 1) : ℝ) +
            ∑ j ∈ Icc 1 (q - 1), 1 / ((n : ℝ) + 1 + (j : ℝ))) /
          ((n : ℝ) + 1) ^ (r - k + 1) :=
    mul_div_mul_left _ _ hne1
  rw [hinner, add_div, sub_div, sum_div]
  have hmid :
      (harmonic (q - 1) : ℝ) / ((n : ℝ) + 1) ^ (r - k + 1) =
        (harmonic (q - 1) : ℝ) * (1 / ((n : ℝ) + 1) ^ (r - k + 1)) := by ring
  rw [hmid]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [div_div, mul_comm ((n : ℝ) + 1 + (j : ℝ))]

/-! ### Order-Reduction Formula for $\zeta_{H^{(p, q + 1)}}(r)$ and Low-Order Specializations -/

/-- Closed formula reducing the generalized hyperharmonic Euler sum $\zeta_{H^{(p, q + 1)}}(r)$
($p \ge 1$, $q \in \mathbb{N}$, $r > q + 1$) to a finite linear combination of integer-order
generalized-harmonic Euler sums $\zeta_{H^{(p - k)}}(r + k - m)$ weighted by unsigned Stirling
numbers of the first kind and binomial coefficients. -/
theorem genHyperharmonicEulerSum_succ {p : ℤ} {q r : ℕ} (hp : 1 ≤ p) (hr : q + 1 < r) :
    genHyperharmonicEulerSum p ((q : ℤ) + 1) r =
      1 / (q.factorial : ℝ) *
        ∑ m ∈ Finset.range (q + 1), ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
            intLinearEulerSum (p - (k : ℤ)) (r + k - m) := by
  rw [genHyperharmonicEulerSum_def]
  exact (hasSum_genHyperharmonicEulerSum_succ hp hr).tsum_eq

/-- Order-$2$ specialization ($q + 1 = 2$) for $p \ge 1$ and $r > 2$:
$\zeta_{H^{(p, 2)}}(r) =
\zeta_{H^{(p)}}(r) + \zeta_{H^{(p)}}(r - 1) - \zeta_{H^{(p - 1)}}(r)$. -/
theorem genHyperharmonicEulerSum_two {p : ℤ} {r : ℕ} (hp : 1 ≤ p) (hr : 2 < r) :
    genHyperharmonicEulerSum p 2 r =
      intLinearEulerSum p r + intLinearEulerSum p (r - 1) - intLinearEulerSum (p - 1) r := by
  have h := genHyperharmonicEulerSum_succ (q := 1) hp hr
  norm_num [sum_range_succ, Nat.stirlingFirst, Nat.choose, Nat.factorial] at h ⊢
  linarith

/-- Order-$3$ specialization ($q + 1 = 3$) for $p \ge 1$ and $r > 3$:
$2\zeta_{H^{(p, 3)}}(r) = 2\zeta_{H^{(p)}}(r) + 3\zeta_{H^{(p)}}(r - 1) +
\zeta_{H^{(p)}}(r - 2) - 3\zeta_{H^{(p - 1)}}(r) + \zeta_{H^{(p - 2)}}(r) -
2\zeta_{H^{(p - 1)}}(r - 1)$. -/
theorem two_mul_genHyperharmonicEulerSum_three {p : ℤ} {r : ℕ} (hp : 1 ≤ p) (hr : 3 < r) :
    2 * genHyperharmonicEulerSum p 3 r =
      2 * intLinearEulerSum p r + 3 * intLinearEulerSum p (r - 1) +
        intLinearEulerSum p (r - 2) - 3 * intLinearEulerSum (p - 1) r +
        intLinearEulerSum (p - 2) r - 2 * intLinearEulerSum (p - 1) (r - 1) := by
  have h := genHyperharmonicEulerSum_succ (q := 2) hp hr
  norm_num [sum_range_succ, Nat.stirlingFirst, Nat.choose, Nat.factorial] at h ⊢
  linarith

/-- Order-$4$ specialization ($q + 1 = 4$) for $p \ge 1$ and $r > 4$:
$\zeta_{H^{(p, 4)}}(r) = \zeta_{H^{(p)}}(r) + \frac{11}{6}\zeta_{H^{(p)}}(r - 1) +
\zeta_{H^{(p)}}(r - 2) + \frac{1}{6}\zeta_{H^{(p)}}(r - 3) -
\frac{11}{6}\zeta_{H^{(p - 1)}}(r) - 2\zeta_{H^{(p - 1)}}(r - 1) -
\frac{1}{2}\zeta_{H^{(p - 1)}}(r - 2) + \zeta_{H^{(p - 2)}}(r) +
\frac{1}{2}\zeta_{H^{(p - 2)}}(r - 1) - \frac{1}{6}\zeta_{H^{(p - 3)}}(r)$. -/
theorem genHyperharmonicEulerSum_four {p : ℤ} {r : ℕ} (hp : 1 ≤ p) (hr : 4 < r) :
    genHyperharmonicEulerSum p 4 r =
      intLinearEulerSum p r + 11 / 6 * intLinearEulerSum p (r - 1) +
        intLinearEulerSum p (r - 2) + 1 / 6 * intLinearEulerSum p (r - 3) -
        11 / 6 * intLinearEulerSum (p - 1) r - 2 * intLinearEulerSum (p - 1) (r - 1) -
        1 / 2 * intLinearEulerSum (p - 1) (r - 2) + intLinearEulerSum (p - 2) r +
        1 / 2 * intLinearEulerSum (p - 2) (r - 1) - 1 / 6 * intLinearEulerSum (p - 3) r := by
  have h := genHyperharmonicEulerSum_succ (q := 3) hp hr
  norm_num [sum_range_succ, Nat.stirlingFirst, Nat.choose, Nat.factorial] at h ⊢
  linarith

private lemma re_riemannZeta_le_intLinearEulerSum {p r : ℕ} (hp : 1 ≤ p) (hr : 2 ≤ r) :
    (riemannZeta (r : ℂ)).re ≤ intLinearEulerSum (p : ℤ) r := by
  rw [intLinearEulerSum_natCast, linearEulerSum_def, ← tsum_one_div_nat_add_one_pow hr]
  refine (summable_one_div_nat_add_one_pow hr).tsum_le_tsum (fun k ↦ ?_)
    (summable_linearEulerSum hp hr)
  have h1 : 1 ≤ genHarmonic (k + 1) (p : ℝ) := by
    rw [genHarmonic_eq_sum_range]
    exact le_trans (by simp)
      (single_le_sum (fun j _ ↦ by positivity) (mem_range.mpr (Nat.succ_pos k)))
  exact div_le_div_of_nonneg_right h1 (by positivity)

private lemma intLinearEulerSum_le_one_add_mul {p r : ℕ} (hp : 2 ≤ p) (hr : 2 ≤ r) :
    intLinearEulerSum (p : ℤ) r ≤
      1 + (riemannZeta (p : ℂ)).re * ((riemannZeta (r : ℂ)).re - 1) := by
  rw [intLinearEulerSum_natCast, linearEulerSum_def,
    ← (summable_linearEulerSum (by omega) hr).sum_add_tsum_nat_add 1]
  have h0 : ∑ k ∈ range 1, genHarmonic (k + 1) (p : ℝ) / ((k : ℝ) + 1) ^ r = 1 := by simp
  rw [h0]
  have htail_eq :
      (riemannZeta (p : ℂ)).re * ((riemannZeta (r : ℂ)).re - 1) =
        ∑' k : ℕ, (riemannZeta (p : ℂ)).re * (1 / ((k : ℝ) + 1 + 1) ^ r) := by
    have ht := tsum_one_div_nat_add_pow hr 1
    simp only [Nat.cast_one, genHarmonic_one_left] at ht
    rw [tsum_mul_left, ht]
  rw [htail_eq]
  have hdom : Summable (fun k : ℕ ↦ (riemannZeta (p : ℂ)).re * (1 / ((k : ℝ) + 1 + 1) ^ r)) := by
    simpa only [Nat.cast_one] using
      (hasSum_one_div_nat_add_pow hr 1).summable.mul_left (riemannZeta (p : ℂ)).re
  have hsh : Summable (fun k : ℕ ↦ genHarmonic (k + 1 + 1) (p : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ r) :=
    (summable_nat_add_iff 1).mpr (summable_linearEulerSum (by omega) hr)
  have hle :
      (∑' k : ℕ, genHarmonic (k + 1 + 1) (p : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ r) ≤
        ∑' k : ℕ, (riemannZeta (p : ℂ)).re * (1 / ((k : ℝ) + 1 + 1) ^ r) := by
    refine hsh.tsum_le_tsum (fun k ↦ ?_) hdom
    have hgh : genHarmonic (k + 2) (p : ℝ) ≤ (riemannZeta (p : ℂ)).re := by
      rw [genHarmonic_natCast_eq_sum_range, ← tsum_one_div_nat_add_one_pow hp]
      exact (summable_one_div_nat_add_one_pow hp).sum_le_tsum (range (k + 2)) fun _ _ ↦
        by positivity
    have hden : (((k + 1 : ℕ) : ℝ) + 1) ^ r = ((k : ℝ) + 1 + 1) ^ r := by push_cast; ring
    rw [show k + 1 + 1 = k + 2 by omega, hden, ← mul_one_div]
    exact mul_le_mul_of_nonneg_right hgh (by positivity)
  linarith

/-- Counterexample at $(p, r) = (3, 5)$ refuting the swapped-argument $q + 1 = 2$ identity
$\zeta_{H^{(p, 2)}}(r) = \zeta_{H^{(r - 1)}}(p) - \zeta_{H^{(r)}}(p - 1) + \zeta_{H^{(r)}}(p)$
printed in Section 1 (`main.tex` line 239). Every Dirichlet series on both sides is strictly
convergent. -/
theorem genHyperharmonicEulerSum_two_ne_swapped :
    genHyperharmonicEulerSum 3 2 5 ≠
      intLinearEulerSum 4 3 - intLinearEulerSum 5 2 + intLinearEulerSum 5 3 := by
  have hlhs : 1 < genHyperharmonicEulerSum 3 2 5 :=
    one_lt_genHyperharmonicEulerSum (p := 3) (q := 1) (r := 5) (by omega) (by omega)
  have h43 : intLinearEulerSum 4 3 ≤ 1 + (riemannZeta 4).re * ((riemannZeta 3).re - 1) :=
    intLinearEulerSum_le_one_add_mul (p := 4) (r := 3) (by omega) (by omega)
  have h53 : intLinearEulerSum 5 3 ≤ 1 + (riemannZeta 5).re * ((riemannZeta 3).re - 1) :=
    intLinearEulerSum_le_one_add_mul (p := 5) (r := 3) (by omega) (by omega)
  have h52 : (riemannZeta 2).re ≤ intLinearEulerSum 5 2 :=
    re_riemannZeta_le_intLinearEulerSum (p := 5) (r := 2) (by omega) (by omega)
  have hz2 : (1644 : ℝ) / 1000 < (riemannZeta 2).re := by linarith [riemannZeta_two_re_gt_d20]
  have hz4 : (riemannZeta 4).re < (1083 : ℝ) / 1000 := by linarith [riemannZeta_four_re_lt_d20]
  have hz3_gt : (1 : ℝ) < (riemannZeta 3).re := by linarith [riemannZeta_three_re_gt_d20]
  have hz3_lt : (riemannZeta 3).re < (1203 : ℝ) / 1000 := by linarith [riemannZeta_three_re_lt_d20]
  have hz5_lt : (riemannZeta 5).re < (1037 : ℝ) / 1000 := by linarith [riemannZeta_five_re_lt_d20]
  have hprod43 :
      (riemannZeta 4).re * ((riemannZeta 3).re - 1) ≤ (1083 / 1000) * (1203 / 1000 - 1) :=
    mul_le_mul hz4.le (by linarith) (by linarith) (by norm_num)
  have hprod53 :
      (riemannZeta 5).re * ((riemannZeta 3).re - 1) ≤ (1037 / 1000) * (1203 / 1000 - 1) :=
    mul_le_mul hz5_lt.le (by linarith) (by linarith) (by norm_num)
  intro heq
  linarith

/-- Counterexample at $(p, r) = (4, 5)$ refuting the swapped-argument $q + 1 = 3$ identity
$2\zeta_{H^{(p, 3)}}(r) = 2\zeta_{H^{(r)}}(p) + 3\zeta_{H^{(r - 1)}}(p) +
\zeta_{H^{(r - 2)}}(p) - 3\zeta_{H^{(r)}}(p - 1) + \zeta_{H^{(r)}}(p - 2) -
2\zeta_{H^{(r - 1)}}(p - 1)$ printed in Section 1 (`main.tex` lines 242–247). Every Dirichlet
series on both sides is strictly convergent. -/
theorem two_mul_genHyperharmonicEulerSum_three_ne_swapped :
    2 * genHyperharmonicEulerSum 4 3 5 ≠
      2 * intLinearEulerSum 5 4 + 3 * intLinearEulerSum 4 4 + intLinearEulerSum 3 4 -
        3 * intLinearEulerSum 5 3 + intLinearEulerSum 5 2 - 2 * intLinearEulerSum 4 3 := by
  rw [two_mul_genHyperharmonicEulerSum_three (p := 4) (r := 5) (by omega) (by omega)]
  norm_num
  have h45_lo := re_riemannZeta_le_intLinearEulerSum (p := 4) (r := 5) (by omega) (by omega)
  have h43_lo := re_riemannZeta_le_intLinearEulerSum (p := 4) (r := 3) (by omega) (by omega)
  have h25_lo := re_riemannZeta_le_intLinearEulerSum (p := 2) (r := 5) (by omega) (by omega)
  have h53_lo := re_riemannZeta_le_intLinearEulerSum (p := 5) (r := 3) (by omega) (by omega)
  have h54_hi := intLinearEulerSum_le_one_add_mul (p := 5) (r := 4) (by omega) (by omega)
  have h34_hi := intLinearEulerSum_le_one_add_mul (p := 3) (r := 4) (by omega) (by omega)
  have h52_hi := intLinearEulerSum_le_one_add_mul (p := 5) (r := 2) (by omega) (by omega)
  have h35_hi := intLinearEulerSum_le_one_add_mul (p := 3) (r := 5) (by omega) (by omega)
  norm_num at h45_lo h43_lo h25_lo h53_lo h54_hi h34_hi h52_hi h35_hi
  have hz2_gt : (1 : ℝ) < (riemannZeta 2).re := by linarith [riemannZeta_two_re_gt_d20]
  have hz2_lt : (riemannZeta 2).re < (1645 : ℝ) / 1000 := by linarith [riemannZeta_two_re_lt_d20]
  have hz3_gt : (1202 : ℝ) / 1000 < (riemannZeta 3).re := by linarith [riemannZeta_three_re_gt_d20]
  have hz3_lt : (riemannZeta 3).re < (1203 : ℝ) / 1000 := by linarith [riemannZeta_three_re_lt_d20]
  have hz4_gt : (1 : ℝ) < (riemannZeta 4).re := by linarith [riemannZeta_four_re_gt_d20]
  have hz4_lt : (riemannZeta 4).re < (1083 : ℝ) / 1000 := by linarith [riemannZeta_four_re_lt_d20]
  have hz5_gt : (10369 : ℝ) / 10000 < (riemannZeta 5).re := by linarith [riemannZeta_five_re_gt_d20]
  have hz5_lt : (riemannZeta 5).re < (10370 : ℝ) / 10000 := by linarith [riemannZeta_five_re_lt_d20]
  have hp54 :
      (riemannZeta 5).re * ((riemannZeta 4).re - 1) ≤ (10370 / 10000) * (1083 / 1000 - 1) :=
    mul_le_mul hz5_lt.le (by linarith) (by linarith) (by norm_num)
  have hp34 :
      (riemannZeta 3).re * ((riemannZeta 4).re - 1) ≤ (1203 / 1000) * (1083 / 1000 - 1) :=
    mul_le_mul hz3_lt.le (by linarith) (by linarith) (by norm_num)
  have hp52 :
      (riemannZeta 5).re * ((riemannZeta 2).re - 1) ≤ (10370 / 10000) * (1645 / 1000 - 1) :=
    mul_le_mul hz5_lt.le (by linarith) (by linarith) (by norm_num)
  have hp35 :
      (riemannZeta 3).re * ((riemannZeta 5).re - 1) ≤ (1203 / 1000) * (10370 / 10000 - 1) :=
    mul_le_mul hz3_lt.le (by linarith) (by linarith) (by norm_num)
  intro heq
  linarith

end Papers.arxiv_2006_00620
