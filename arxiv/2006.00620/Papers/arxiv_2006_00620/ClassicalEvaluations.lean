module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mümün Can, Levent Kargın, Ayhan Dil, Gültekin Soylu, "Euler sums of generalized harmonic numbers
and connected extensions", arXiv:2006.00620v2 (revised March 17, 2021),
https://arxiv.org/abs/2006.00620. Original paper copyright (c) 2020-2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.NumberTheory.Harmonic.EulerSum

/-!
# Classical Linear Euler Sums and Shifted Reciprocal Series

This module formalizes the classical generalized-harmonic Euler sum identities and shifted
reciprocal series from Section 1 of Mümün Can, Levent Kargın, Ayhan Dil, and Gültekin Soylu,
*Euler sums of generalized harmonic numbers and connected extensions* (`arXiv:2006.00620v2`):
* integer-order linear Euler sums $\zeta_{H^{(p)}}(r) = \sum_{n=1}^\infty \frac{H_n^{(p)}}{n^r}$
  (`intLinearEulerSum`) for $p \in \mathbb{Z}$ and $r \in \mathbb{N}$, their bridge to
  `Harmonic.linearEulerSum` for $p \in \mathbb{N}$, summability for $r \ge 2$ and $r + p > 2$, and
  closed-form Faulhaber zeta evaluations at $p \in \{0, -1, -2, -3\}$;
* Euler's identity for $2\zeta_H(r)$ at every integer $r \ge 2$, the Huard–Williams–Zhang odd-weight
  evaluation formula for $\zeta_{H^{(p)}}(N - p)$, and the stuffle reflection identity for
  $\zeta_{H^{(p)}}(r) + \zeta_{H^{(r)}}(p)$;
* partial-fraction evaluation and step recursion of the shifted reciprocal series
  $\mu(r, j) = \sum_{n=1}^\infty \frac{1}{n^r(n + j)}$ (`shiftedHarmonicSeries`,
  `shiftedHarmonicClosed`).

## Main declarations

- `Papers.arxiv_2006_00620.intLinearEulerSum`, `intLinearEulerSum_def`,
  `intLinearEulerSum_natCast`, `summable_intLinearEulerSum`, `intLinearEulerSum_zero`,
  `intLinearEulerSum_neg_one`, `intLinearEulerSum_neg_two`, `intLinearEulerSum_neg_three`:
  integer-order linear Euler sums and Faulhaber evaluations for nonpositive numerator orders.
- `Papers.arxiv_2006_00620.two_mul_linearEulerSum_one`,
  `Papers.arxiv_2006_00620.linearEulerSum_odd_weight_huard`,
  `Papers.arxiv_2006_00620.intLinearEulerSum_reflection`: Euler's general-weight $p = 1$
  identity, the Huard–Williams–Zhang odd-weight formula, and the stuffle reflection identity.
- `Papers.arxiv_2006_00620.shiftedHarmonicSeries`, `shiftedHarmonicSeries_def`,
  `shiftedHarmonicClosed`, `shiftedHarmonicClosed_def`, `summable_shiftedHarmonicSeries`,
  `not_summable_shiftedHarmonicSeries_zero`, `shiftedHarmonicClosed_zero`,
  `shiftedHarmonicClosed_one`, `shiftedHarmonicSeries_zero`,
  `shiftedHarmonicSeries_eq_closed`, `shiftedHarmonicClosed_succ`: shifted reciprocal series
  $\mu(r, j)$, convergence threshold, $j = 0$ evaluation, closed form, and step recursion.

## Source correspondence

- `arXiv:2006.00620v2`, Section 1, Eq. `(1)`: `two_mul_linearEulerSum_one`.
- `arXiv:2006.00620v2`, Section 1, Eq. `(2)`: `intLinearEulerSum`, `intLinearEulerSum_def`,
  `intLinearEulerSum_natCast`, `summable_intLinearEulerSum`, `intLinearEulerSum_zero`,
  `intLinearEulerSum_neg_one`, `intLinearEulerSum_neg_two`, `intLinearEulerSum_neg_three`.
- `arXiv:2006.00620v2`, Section 1, Eq. `(3)`: `linearEulerSum_odd_weight_huard`.
- `arXiv:2006.00620v2`, Section 1, Eq. `(4)`: `intLinearEulerSum_reflection`.
- `arXiv:2006.00620v2`, Section 1, Eq. `(7)`: `shiftedHarmonicSeries`, `shiftedHarmonicSeries_def`,
  `summable_shiftedHarmonicSeries`, `not_summable_shiftedHarmonicSeries_zero`,
  `shiftedHarmonicClosed`, `shiftedHarmonicClosed_def`, `shiftedHarmonicClosed_zero`,
  `shiftedHarmonicClosed_one`, `shiftedHarmonicSeries_zero`, `shiftedHarmonicSeries_eq_closed`,
  `shiftedHarmonicClosed_succ`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2006_00620

open Finset Harmonic

/-! ### Integer-Order Linear Euler Sums and Faulhaber Evaluations -/

/-- For an integer order $p \in \mathbb{Z}$ and a denominator exponent $r \in \mathbb{N}$, the
linear Euler sum $\zeta_{H^{(p)}}(r)$ is $\sum_{n=0}^\infty \frac{H_{n+1,p}}{(n + 1)^r}$. -/
noncomputable def intLinearEulerSum (p : ℤ) (r : ℕ) : ℝ :=
  ∑' n : ℕ, genHarmonic (n + 1) (p : ℝ) / ((n : ℝ) + 1) ^ r

/-- Defining series representation of `intLinearEulerSum`. -/
theorem intLinearEulerSum_def (p : ℤ) (r : ℕ) :
    intLinearEulerSum p r = ∑' n : ℕ, genHarmonic (n + 1) (p : ℝ) / ((n : ℝ) + 1) ^ r := rfl

/-- For natural-number numerator order $p \in \mathbb{N}$, `intLinearEulerSum` agrees with
`Harmonic.linearEulerSum`. -/
@[simp, grind =]
theorem intLinearEulerSum_natCast (p r : ℕ) :
    intLinearEulerSum (p : ℤ) r = linearEulerSum p r := by
  rw [intLinearEulerSum_def, linearEulerSum_def, Int.cast_natCast]

/-- For $r \ge 2$ and $p \in \mathbb{Z}$ with $r + p > 2$, the Dirichlet series
$\sum_{n=0}^\infty \frac{H_{n+1,p}}{(n + 1)^r}$ is summable. -/
theorem summable_intLinearEulerSum {p : ℤ} {r : ℕ} (hr : 2 ≤ r) (hpr : 2 < (r : ℤ) + p) :
    Summable (fun n : ℕ ↦ genHarmonic (n + 1) (p : ℝ) / ((n : ℝ) + 1) ^ r) :=
  summable_genHarmonic_div_pow_of_lt hr (by exact_mod_cast hpr)

private lemma hasSum_pow_div_nat_add_one_pow {d r : ℕ} (hdr : d + 2 ≤ r) :
    HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ d / ((n : ℝ) + 1) ^ r)
      (riemannZeta (((r - d : ℕ) : ℂ))).re := by
  refine (hasSum_one_div_nat_add_one_pow (n := r - d) (by omega)).congr_fun fun n ↦ ?_
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hr_eq : ((n : ℝ) + 1) ^ r = ((n : ℝ) + 1) ^ d * ((n : ℝ) + 1) ^ (r - d) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [hr_eq, div_mul_eq_div_div, div_self (pow_ne_zero d hn)]

/-- At numerator order $p = 0$, $\zeta_{H^{(0)}}(r) = \mathrm{Re}\,\zeta(r - 1)$ for every
$r \ge 3$. -/
theorem intLinearEulerSum_zero {r : ℕ} (hr : 3 ≤ r) :
    intLinearEulerSum 0 r = (riemannZeta (((r - 1 : ℕ) : ℂ))).re := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have h0 : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
  have hsub : m + 3 - 1 = m + 2 := by omega
  rw [h0, intLinearEulerSum_natCast, linearEulerSum_zero_add_three, hsub]

/-- At numerator order $p = -1$,
$\zeta_{H^{(-1)}}(r) = \frac{\mathrm{Re}\,\zeta(r - 2) + \mathrm{Re}\,\zeta(r - 1)}{2}$ for every
$r \ge 4$. -/
theorem intLinearEulerSum_neg_one {r : ℕ} (hr : 4 ≤ r) :
    intLinearEulerSum (-1) r =
      ((riemannZeta (((r - 2 : ℕ) : ℂ))).re + (riemannZeta (((r - 1 : ℕ) : ℂ))).re) / 2 := by
  rw [intLinearEulerSum_def]
  have hs := ((hasSum_pow_div_nat_add_one_pow (d := 2) (r := r) (by omega)).add
    (hasSum_pow_div_nat_add_one_pow (d := 1) (r := r) (by omega))).div_const 2
  refine (hs.congr_fun fun n ↦ ?_).tsum_eq
  have hc : ((-1 : ℤ) : ℝ) = -1 := by norm_num
  rw [hc, genHarmonic_neg_one]; push_cast; ring

/-- At numerator order $p = -2$, $\zeta_{H^{(-2)}}(r) =
\frac{2\,\mathrm{Re}\,\zeta(r - 3) + 3\,\mathrm{Re}\,\zeta(r - 2) + \mathrm{Re}\,\zeta(r - 1)}{6}$
for every $r \ge 5$. -/
theorem intLinearEulerSum_neg_two {r : ℕ} (hr : 5 ≤ r) :
    intLinearEulerSum (-2) r =
      (2 * (riemannZeta (((r - 3 : ℕ) : ℂ))).re + 3 * (riemannZeta (((r - 2 : ℕ) : ℂ))).re +
        (riemannZeta (((r - 1 : ℕ) : ℂ))).re) / 6 := by
  rw [intLinearEulerSum_def]
  have hs := ((((hasSum_pow_div_nat_add_one_pow (d := 3) (r := r) (by omega)).mul_left 2).add
    ((hasSum_pow_div_nat_add_one_pow (d := 2) (r := r) (by omega)).mul_left 3)).add
    (hasSum_pow_div_nat_add_one_pow (d := 1) (r := r) (by omega))).div_const 6
  refine (hs.congr_fun fun n ↦ ?_).tsum_eq
  have hc : ((-2 : ℤ) : ℝ) = -2 := by norm_num
  rw [hc, genHarmonic_neg_two]; push_cast; ring

/-- At numerator order $p = -3$, $\zeta_{H^{(-3)}}(r) =
\frac{\mathrm{Re}\,\zeta(r - 4) + 2\,\mathrm{Re}\,\zeta(r - 3) + \mathrm{Re}\,\zeta(r - 2)}{4}$
for every $r \ge 6$. -/
theorem intLinearEulerSum_neg_three {r : ℕ} (hr : 6 ≤ r) :
    intLinearEulerSum (-3) r =
      ((riemannZeta (((r - 4 : ℕ) : ℂ))).re + 2 * (riemannZeta (((r - 3 : ℕ) : ℂ))).re +
        (riemannZeta (((r - 2 : ℕ) : ℂ))).re) / 4 := by
  rw [intLinearEulerSum_def]
  have hs := (((hasSum_pow_div_nat_add_one_pow (d := 4) (r := r) (by omega)).add
    ((hasSum_pow_div_nat_add_one_pow (d := 3) (r := r) (by omega)).mul_left 2)).add
    (hasSum_pow_div_nat_add_one_pow (d := 2) (r := r) (by omega))).div_const 4
  refine (hs.congr_fun fun n ↦ ?_).tsum_eq
  have hc : ((-3 : ℤ) : ℝ) = -3 := by norm_num
  rw [hc, genHarmonic_neg_three]; push_cast; ring

/-! ### Classical Section 1 Identities -/

/-- Euler's general-weight evaluation of $2\zeta_H(r)$: for every natural number $r \ge 2$,
$2 S_{1,r} = (r + 2)\,\mathrm{Re}\,\zeta(r + 1) -
\sum_{j=1}^{r-2} \mathrm{Re}\,\zeta(r - j)\,\mathrm{Re}\,\zeta(j + 1)$. -/
theorem two_mul_linearEulerSum_one {r : ℕ} (hr : 2 ≤ r) :
    2 * linearEulerSum 1 r =
      ((r : ℝ) + 2) * (riemannZeta (((r + 1 : ℕ) : ℂ))).re -
        ∑ j ∈ Finset.Icc 1 (r - 2),
          (riemannZeta (((r - j : ℕ) : ℂ))).re * (riemannZeta (((j + 1 : ℕ) : ℂ))).re := by
  have h1r : 1 + r - 1 = r := by omega
  have hP := hurwitzDoubleSum_eq_head_add_sum
    (x := fun j : ℕ ↦ (j : ℝ) + 1) (y := fun k : ℕ ↦ (k : ℝ) + 1)
    (g := fun k ↦ genHarmonic (k + 1) 1) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (a := 1) (b := r) le_rfl hr hasSum_one_div_nat_add_one_sub_add
    (by simpa [h1r] using summable_linearEulerSum le_rfl hr)
  have h1 : 1 + r - 2 = r - 1 := by omega
  have hIcc1 : Icc 2 1 = (∅ : Finset ℕ) := by decide
  rw [h1, h1r, Nat.choose_self, hIcc1] at hP
  simp only [Nat.sub_self, pow_zero, Nat.cast_one, one_mul, sum_empty, add_zero, pow_one,
    neg_one_mul, Nat.choose_zero_right] at hP
  have hlin1 : (∑' k : ℕ, genHarmonic (k + 1) 1 / ((k : ℝ) + 1) ^ r) = linearEulerSum 1 r := by
    rw [linearEulerSum_def]; push_cast; rfl
  have hw_lhs : hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun k : ℕ ↦ (k : ℝ) + 1) 1 r =
      linearEulerSum 1 r - (riemannZeta (((r + 1 : ℕ) : ℂ))).re := by
    simpa [Nat.add_comm] using hurwitzDoubleSum_nat_add_one (a := 1) (b := r) le_rfl hr
  have hsplit : Icc 2 r = insert r (Icc 2 (r - 1)) := by
    ext d; simp only [mem_Icc, mem_insert]; omega
  have htop : 1 + r - r = 1 := by omega
  rw [hlin1, hsplit, sum_insert (by rw [mem_Icc]; omega), htop, hw_lhs] at hP
  have hrev : (∑ d ∈ Icc 2 (r - 1),
      hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun k : ℕ ↦ (k : ℝ) + 1) (1 + r - d) d) =
      ∑ d ∈ Icc 2 (r - 1),
        hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun k : ℕ ↦ (k : ℝ) + 1) d (1 + r - d) := by
    refine sum_bij (fun d _ ↦ 1 + r - d)
      (fun d hd ↦ by rw [mem_Icc] at hd ⊢; omega)
      (fun d₁ hd₁ d₂ hd₂ heq ↦ by rw [mem_Icc] at hd₁ hd₂; omega)
      (fun d hd ↦ ⟨1 + r - d, mem_Icc.mpr ⟨by rw [mem_Icc] at hd; omega,
        by rw [mem_Icc] at hd; omega⟩, by rw [mem_Icc] at hd; omega⟩)
      fun d hd ↦ by rw [mem_Icc] at hd; congr 1; omega
  have hterm : ∀ d ∈ Icc 2 (r - 1),
      hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun k : ℕ ↦ (k : ℝ) + 1) (1 + r - d) d +
        hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun k : ℕ ↦ (k : ℝ) + 1) d (1 + r - d) =
        (riemannZeta (((1 + r - d : ℕ) : ℂ))).re * (riemannZeta (d : ℂ)).re -
          (riemannZeta (((r + 1 : ℕ) : ℂ))).re := fun d hd ↦ by
    rw [mem_Icc] at hd
    have hw1 := hurwitzDoubleSum_nat_add_one (a := 1 + r - d) (b := d) (by omega) hd.1
    have hw2 := hurwitzDoubleSum_nat_add_one (a := d) (b := 1 + r - d) (by omega) (by omega)
    have hst := linearEulerSum_add_symm (n := 1 + r - d) (m := d) (by omega) hd.1
    have hadd : 1 + r - d + d = r + 1 := by omega
    have hadd' : d + (1 + r - d) = r + 1 := by omega
    rw [hadd] at hw1 hst; rw [hadd'] at hw2; linarith
  have hcard : r - 1 + 1 - 2 = r - 2 := by omega
  have hmid : 2 * ∑ d ∈ Icc 2 (r - 1),
      hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun k : ℕ ↦ (k : ℝ) + 1) (1 + r - d) d =
      (∑ d ∈ Icc 2 (r - 1),
          (riemannZeta (((1 + r - d : ℕ) : ℂ))).re * (riemannZeta (d : ℂ)).re) -
        ((r : ℝ) - 2) * (riemannZeta (((r + 1 : ℕ) : ℂ))).re := by
    calc 2 * ∑ d ∈ Icc 2 (r - 1),
          hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun k : ℕ ↦ (k : ℝ) + 1) (1 + r - d) d
        = ∑ d ∈ Icc 2 (r - 1),
            (hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun k : ℕ ↦ (k : ℝ) + 1) (1 + r - d) d +
              hurwitzDoubleSum (fun j : ℕ ↦ (j : ℝ) + 1) (fun k : ℕ ↦ (k : ℝ) + 1)
                d (1 + r - d)) := by rw [sum_add_distrib, ← hrev, two_mul]
      _ = (∑ d ∈ Icc 2 (r - 1),
            (riemannZeta (((1 + r - d : ℕ) : ℂ))).re * (riemannZeta (d : ℂ)).re) -
          ((r : ℝ) - 2) * (riemannZeta (((r + 1 : ℕ) : ℂ))).re := by
            rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, Nat.card_Icc, hcard, nsmul_eq_mul,
              Nat.cast_sub hr]
            push_cast; ring
  have hshift : (∑ d ∈ Icc 2 (r - 1),
      (riemannZeta (((1 + r - d : ℕ) : ℂ))).re * (riemannZeta (d : ℂ)).re) =
      ∑ j ∈ Icc 1 (r - 2),
        (riemannZeta (((r - j : ℕ) : ℂ))).re * (riemannZeta (((j + 1 : ℕ) : ℂ))).re := by
    refine sum_bij (fun d _ ↦ d - 1)
      (fun d hd ↦ by rw [mem_Icc] at hd ⊢; omega)
      (fun d₁ hd₁ d₂ hd₂ heq ↦ by rw [mem_Icc] at hd₁ hd₂; omega)
      (fun j hj ↦ ⟨j + 1, mem_Icc.mpr ⟨by rw [mem_Icc] at hj; omega,
        by rw [mem_Icc] at hj; omega⟩, by omega⟩)
      fun d hd ↦ ?_
    rw [mem_Icc] at hd
    have hsub : 1 + r - d = r - (d - 1) := by omega
    have hadd : d - 1 + 1 = d := by omega
    rw [hsub, hadd]
  rw [← hshift]; linarith

private lemma sum_range_succ_eq_zero_add_Icc (M : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (M + 1), f j) = f 0 + ∑ j ∈ Icc 1 M, f j := by
  have h : range (M + 1) = insert 0 (Icc 1 M) := by
    ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [h, sum_insert (by simp)]

/-- Odd-weight evaluation of $\zeta_{H^{(p)}}(N - p)$: for every odd natural number $N \ge 3$ and
every $1 \le p \le N - 2$, $S_{p,N-p}$ is expressed in terms of products
$\mathrm{Re}\,\zeta(N - 2j)\,\mathrm{Re}\,\zeta(2j)$ and
$\mathrm{Re}\,\zeta(0)\,\mathrm{Re}\,\zeta(N)$. -/
theorem linearEulerSum_odd_weight_huard {N p : ℕ} (hN : 3 ≤ N) (hodd : Odd N)
    (hp1 : 1 ≤ p) (hp2 : p ≤ N - 2) :
    linearEulerSum p (N - p) =
      (-1 : ℝ) ^ p * (∑ j ∈ Finset.range ((N - p - 1) / 2 + 1),
          ((N - 2 * j - 1).choose (p - 1) : ℝ) *
            (riemannZeta (((N - 2 * j : ℕ) : ℂ))).re *
            (riemannZeta (((2 * j : ℕ) : ℂ))).re) +
        (-1 : ℝ) ^ p * (∑ j ∈ Finset.range (p / 2 + 1),
          ((N - 2 * j - 1).choose (N - p - 1) : ℝ) *
            (riemannZeta (((N - 2 * j : ℕ) : ℂ))).re *
            (riemannZeta (((2 * j : ℕ) : ℂ))).re) -
        (riemannZeta 0).re * (riemannZeta (N : ℂ)).re := by
  have hpN : p + (N - p) = N := by omega
  have hw_odd : Odd (p + (N - p)) := by rwa [hpN]
  rw [linearEulerSum_odd_weight hp1 (by omega) hw_odd, hpN]
  rw [sum_range_succ_eq_zero_add_Icc ((N - p - 1) / 2), sum_range_succ_eq_zero_add_Icc (p / 2)]
  obtain ⟨K, hK⟩ := hodd
  have hK1 : 1 ≤ K := by omega
  have hN3 : (N - 3) / 2 = K - 1 := by omega
  have hz0 : (riemannZeta 0).re = -1 / 2 := by
    rw [riemannZeta_zero]; norm_num
  have hch0 : ((N - 1).choose (p - 1) : ℝ) + ((N - 1).choose (N - p - 1) : ℝ) =
      (N.choose p : ℝ) := by
    have hsym : (N - 1).choose (N - p - 1) = (N - 1).choose p := by
      have hsub : N - 1 - p = N - p - 1 := by omega
      rw [← hsub, Nat.choose_symm (by omega)]
    have hpas := Nat.choose_succ_succ (N - 1) (p - 1)
    have hn1 : N - 1 + 1 = N := by omega
    have hp1' : p - 1 + 1 = p := by omega
    simp only [Nat.succ_eq_add_one, hn1, hp1'] at hpas
    rw [hsym, ← Nat.cast_add, ← hpas]
  have hsgn_p : (-1 : ℝ) ^ (p - 1) = -((-1 : ℝ) ^ p) := by
    conv_rhs => rw [Nat.eq_add_of_sub_eq hp1 rfl, pow_succ]
    ring
  have hhead :
      (1 + (-1 : ℝ) ^ (p - 1) * (N.choose p : ℝ)) / 2 * (riemannZeta (N : ℂ)).re =
        (-1 : ℝ) ^ p * (((N - 2 * 0 - 1).choose (p - 1) : ℝ) *
            (riemannZeta (((N - 2 * 0 : ℕ) : ℂ))).re * (riemannZeta (((2 * 0 : ℕ) : ℂ))).re) +
          (-1 : ℝ) ^ p * (((N - 2 * 0 - 1).choose (N - p - 1) : ℝ) *
            (riemannZeta (((N - 2 * 0 : ℕ) : ℂ))).re * (riemannZeta (((2 * 0 : ℕ) : ℂ))).re) -
          (riemannZeta 0).re * (riemannZeta (N : ℂ)).re := by
    simp only [mul_zero, Nat.sub_zero, Nat.cast_zero, hz0, hsgn_p, ← hch0]
    ring
  have hsumB :
      (∑ k ∈ Icc 1 (K - 1), ((N - 1 - 2 * k).choose (N - p - 1) : ℝ) *
          (riemannZeta ((2 * k : ℕ) : ℂ)).re * (riemannZeta (((N - 2 * k : ℕ) : ℂ))).re) =
        ∑ j ∈ Icc 1 (p / 2), ((N - 2 * j - 1).choose (N - p - 1) : ℝ) *
          (riemannZeta (((N - 2 * j : ℕ) : ℂ))).re * (riemannZeta (((2 * j : ℕ) : ℂ))).re := by
    rw [← sum_subset (Icc_subset_Icc_right (by omega : p / 2 ≤ K - 1))]
    · refine sum_congr rfl fun j _ ↦ ?_
      have hsub : N - 1 - 2 * j = N - 2 * j - 1 := by omega
      rw [hsub]; ring
    · intro k hk hnot
      rw [mem_Icc] at hk hnot
      rw [Nat.choose_eq_zero_of_lt (by omega : N - 1 - 2 * k < N - p - 1), Nat.cast_zero]; ring
  have hsumA :
      (if 2 ≤ p ∧ Odd p then
          (riemannZeta (p : ℂ)).re * (riemannZeta (((N - p : ℕ) : ℂ))).re else 0) +
        (-1 : ℝ) ^ p * (∑ k ∈ Icc 1 (K - 1), ((N - 1 - 2 * k).choose (p - 1) : ℝ) *
          (riemannZeta ((2 * k : ℕ) : ℂ)).re * (riemannZeta (((N - 2 * k : ℕ) : ℂ))).re) =
        (-1 : ℝ) ^ p * ∑ j ∈ Icc 1 ((N - p - 1) / 2), ((N - 2 * j - 1).choose (p - 1) : ℝ) *
          (riemannZeta (((N - 2 * j : ℕ) : ℂ))).re * (riemannZeta (((2 * j : ℕ) : ℂ))).re := by
    by_cases hpo : 2 ≤ p ∧ Odd p
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hpo).elim]
      obtain ⟨r, hr⟩ := hpo.2
      have hr1 : 1 ≤ r := by omega
      have hsub_K : (N - 1 - 2 * (K - r)) = p - 1 := by omega
      have h2Kr : 2 * (K - r) = N - p := by omega
      have hNNp : N - (N - p) = p := by omega
      have hdiv_Np : (N - p - 1) / 2 = K - r - 1 := by omega
      have hred :
          (∑ k ∈ Icc 1 (K - 1), ((N - 1 - 2 * k).choose (p - 1) : ℝ) *
              (riemannZeta ((2 * k : ℕ) : ℂ)).re * (riemannZeta (((N - 2 * k : ℕ) : ℂ))).re) =
            ∑ k ∈ Icc 1 (K - r), ((N - 1 - 2 * k).choose (p - 1) : ℝ) *
              (riemannZeta ((2 * k : ℕ) : ℂ)).re * (riemannZeta (((N - 2 * k : ℕ) : ℂ))).re := by
        refine (sum_subset (Icc_subset_Icc_right (by omega : K - r ≤ K - 1))
          fun k hk hnot ↦ ?_).symm
        rw [mem_Icc] at hk hnot
        rw [Nat.choose_eq_zero_of_lt (by omega : N - 1 - 2 * k < p - 1), Nat.cast_zero]; ring
      have hins : Icc 1 (K - r) = insert (K - r) (Icc 1 (K - r - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hred, hins, sum_insert (by rw [mem_Icc]; omega), hsub_K, Nat.choose_self, Nat.cast_one,
        h2Kr, hNNp, Odd.neg_one_pow hpo.2, hdiv_Np]
      have htail :
          (∑ k ∈ Icc 1 (K - r - 1), ((N - 1 - 2 * k).choose (p - 1) : ℝ) *
              (riemannZeta ((2 * k : ℕ) : ℂ)).re * (riemannZeta (((N - 2 * k : ℕ) : ℂ))).re) =
            ∑ j ∈ Icc 1 (K - r - 1), ((N - 2 * j - 1).choose (p - 1) : ℝ) *
              (riemannZeta (((N - 2 * j : ℕ) : ℂ))).re * (riemannZeta (((2 * j : ℕ) : ℂ))).re := by
        refine sum_congr rfl fun j _ ↦ ?_
        have hsub : N - 1 - 2 * j = N - 2 * j - 1 := by omega
        rw [hsub]; ring
      rw [htail]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ (hpo h).elim, zero_add]
      congr 1
      have hle_Np : (N - p - 1) / 2 ≤ K - 1 := by omega
      rw [← sum_subset (Icc_subset_Icc_right hle_Np)]
      · refine sum_congr rfl fun j _ ↦ ?_
        have hsub : N - 1 - 2 * j = N - 2 * j - 1 := by omega
        rw [hsub]; ring
      · intro k hk hnot
        rw [mem_Icc] at hk hnot
        have hlt : N - 1 - 2 * k < p - 1 := by
          rcases Nat.even_or_odd p with ⟨m, rfl⟩ | hod
          · omega
          · have hp_eq : p = 1 := by
              by_contra hne
              exact hpo ⟨by omega, hod⟩
            omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]; ring
  rw [hN3]
  have hsplit_main :
      (∑ k ∈ Icc 1 (K - 1),
          (((N - 1 - 2 * k).choose (p - 1) : ℝ) + ((N - 1 - 2 * k).choose (N - p - 1) : ℝ)) *
            (riemannZeta ((2 * k : ℕ) : ℂ)).re * (riemannZeta (((N - 2 * k : ℕ) : ℂ))).re) =
        (∑ k ∈ Icc 1 (K - 1), ((N - 1 - 2 * k).choose (p - 1) : ℝ) *
            (riemannZeta ((2 * k : ℕ) : ℂ)).re * (riemannZeta (((N - 2 * k : ℕ) : ℂ))).re) +
          ∑ k ∈ Icc 1 (K - 1), ((N - 1 - 2 * k).choose (N - p - 1) : ℝ) *
            (riemannZeta ((2 * k : ℕ) : ℂ)).re * (riemannZeta (((N - 2 * k : ℕ) : ℂ))).re := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun k _ ↦ by ring
  rw [hsplit_main, mul_add, hsumB]
  linarith [hhead, hsumA]

/-- Stuffle reflection identity for `intLinearEulerSum`: for all natural numbers
$p \ge 2$ and $r \ge 2$,
$\zeta_{H^{(p)}}(r) + \zeta_{H^{(r)}}(p) =
\mathrm{Re}\,\zeta(p + r) + \mathrm{Re}\,\zeta(p)\,\mathrm{Re}\,\zeta(r)$. -/
theorem intLinearEulerSum_reflection {p r : ℕ} (hp : 2 ≤ p) (hr : 2 ≤ r) :
    intLinearEulerSum (p : ℤ) r + intLinearEulerSum (r : ℤ) p =
      (riemannZeta (((p + r : ℕ) : ℂ))).re +
        (riemannZeta (p : ℂ)).re * (riemannZeta (r : ℂ)).re := by
  rw [intLinearEulerSum_natCast, intLinearEulerSum_natCast, linearEulerSum_add_symm hp hr, add_comm]

/-! ### Shifted Reciprocal Series $\mu(r, j)$ -/

/-- For $r, j \in \mathbb{N}$, the shifted reciprocal series is
$\mu(r, j) = \sum_{n=0}^\infty \frac{1}{(n + 1)^r (n + 1 + j)}$. -/
noncomputable def shiftedHarmonicSeries (r j : ℕ) : ℝ :=
  ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ r * ((n : ℝ) + 1 + (j : ℝ)))

/-- Defining series representation of `shiftedHarmonicSeries`. -/
theorem shiftedHarmonicSeries_def (r j : ℕ) :
    shiftedHarmonicSeries r j =
      ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ r * ((n : ℝ) + 1 + (j : ℝ))) := rfl

/-- For every natural number $r \ge 1$ and every $j \in \mathbb{N}$, the shifted reciprocal series
$\sum_{n=0}^\infty \frac{1}{(n + 1)^r (n + 1 + j)}$ is summable. -/
theorem summable_shiftedHarmonicSeries {r : ℕ} (hr : 1 ≤ r) (j : ℕ) :
    Summable (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ r * ((n : ℝ) + 1 + (j : ℝ)))) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (summable_one_div_nat_add_one_pow (n := r + 1) (by omega))
  have hle : ((n : ℝ) + 1) ^ (r + 1) ≤ ((n : ℝ) + 1) ^ r * ((n : ℝ) + 1 + (j : ℝ)) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)
  exact one_div_le_one_div_of_le (by positivity) hle

/-- At $r = 0$, the shifted reciprocal series $\sum_{n=0}^\infty \frac{1}{(n + 1)^0 (n + 1 + j)}$
is a tail of the harmonic series and is not summable for any $j \in \mathbb{N}$. -/
theorem not_summable_shiftedHarmonicSeries_zero (j : ℕ) :
    ¬ Summable (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ 0 * ((n : ℝ) + 1 + (j : ℝ)))) := by
  intro hs
  have heq : (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ 0 * ((n : ℝ) + 1 + (j : ℝ)))) =
      fun n : ℕ ↦ (((n + (j + 1) : ℕ) : ℝ))⁻¹ := funext fun n ↦ by
    rw [pow_zero, one_mul, one_div]; congr 1; push_cast; ring
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) (j + 1)).mp (heq ▸ hs))

/-- At $j = 0$ and $p \ge 1$, $\mu(p, 0) = \mathrm{Re}\,\zeta(p + 1)$. -/
theorem shiftedHarmonicSeries_zero {p : ℕ} (hp : 1 ≤ p) :
    shiftedHarmonicSeries p 0 = (riemannZeta (((p + 1 : ℕ) : ℂ))).re := by
  rw [shiftedHarmonicSeries_def, Nat.cast_zero,
    ← tsum_one_div_nat_add_one_pow (n := p + 1) (by omega)]
  refine tsum_congr fun n ↦ ?_
  rw [add_zero, ← pow_succ]

/-- Closed-form algebraic expression
$\sum_{k=1}^{r-1} \frac{(-1)^{k-1}}{j^k}\,\mathrm{Re}\,\zeta(r + 1 - k) +
(-1)^{r-1} \frac{H_j}{j^r}$ associated with $\mu(r, j)$. -/
noncomputable def shiftedHarmonicClosed (r j : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 (r - 1),
      (-1 : ℝ) ^ (k - 1) / (j : ℝ) ^ k * (riemannZeta (((r + 1 - k : ℕ) : ℂ))).re) +
    (-1 : ℝ) ^ ((r : ℤ) - 1) * (harmonic j : ℝ) / (j : ℝ) ^ r

/-- Defining expression of `shiftedHarmonicClosed`. -/
theorem shiftedHarmonicClosed_def (r j : ℕ) :
    shiftedHarmonicClosed r j =
      (∑ k ∈ Finset.Icc 1 (r - 1),
          (-1 : ℝ) ^ (k - 1) / (j : ℝ) ^ k * (riemannZeta (((r + 1 - k : ℕ) : ℂ))).re) +
        (-1 : ℝ) ^ ((r : ℤ) - 1) * (harmonic j : ℝ) / (j : ℝ) ^ r := rfl

/-- At $r = 0$, `shiftedHarmonicClosed` evaluates to $-H_j$ for every $j \in \mathbb{N}$. -/
@[simp, grind =]
theorem shiftedHarmonicClosed_zero (j : ℕ) :
    shiftedHarmonicClosed 0 j = -(harmonic j : ℝ) := by
  rw [shiftedHarmonicClosed_def]; norm_num

/-- Step recursion for `shiftedHarmonicClosed`: for $r \ge 1$ and $j \ge 1$,
$\mu_{\mathrm{closed}}(r + 1, j) =
\frac{\mathrm{Re}\,\zeta(r + 1) - \mu_{\mathrm{closed}}(r, j)}{j}$. -/
theorem shiftedHarmonicClosed_succ {r j : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j) :
    shiftedHarmonicClosed (r + 1) j =
      ((riemannZeta (((r + 1 : ℕ) : ℂ))).re - shiftedHarmonicClosed r j) / (j : ℝ) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eq_div_iff hj0, shiftedHarmonicClosed_def, shiftedHarmonicClosed_def, add_mul, sum_mul]
  have hsub_r : r + 1 - 1 = r := by omega
  have hins : Icc 1 r = insert 1 (Icc 2 r) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  rw [hsub_r, hins, sum_insert (by simp)]
  have hk1 :
      (-1 : ℝ) ^ (1 - 1) / (j : ℝ) ^ 1 * (riemannZeta (((r + 1 + 1 - 1 : ℕ) : ℂ))).re * (j : ℝ) =
        (riemannZeta (((r + 1 : ℕ) : ℂ))).re := by
    have hr1 : r + 1 + 1 - 1 = r + 1 := by omega
    rw [hr1, Nat.sub_self, pow_zero, pow_one, one_div_mul_eq_div, div_mul_eq_mul_div,
      mul_div_cancel_right₀ _ hj0]
  have hshift :
      (∑ k ∈ Icc 2 r, (-1 : ℝ) ^ (k - 1) / (j : ℝ) ^ k *
          (riemannZeta (((r + 1 + 1 - k : ℕ) : ℂ))).re * (j : ℝ)) =
        -(∑ m ∈ Icc 1 (r - 1), (-1 : ℝ) ^ (m - 1) / (j : ℝ) ^ m *
          (riemannZeta (((r + 1 - m : ℕ) : ℂ))).re) := by
    rw [← sum_neg_distrib]
    refine sum_bij (fun k _ ↦ k - 1)
      (fun k hk ↦ by rw [mem_Icc] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ by rw [mem_Icc] at hk₁ hk₂; omega)
      (fun m hm ↦ ⟨m + 1, mem_Icc.mpr ⟨by rw [mem_Icc] at hm; omega,
        by rw [mem_Icc] at hm; omega⟩, by omega⟩)
      fun k hk ↦ ?_
    rw [mem_Icc] at hk
    have hk_pow : (j : ℝ) ^ k = (j : ℝ) ^ (k - 1) * (j : ℝ) := by
      conv_lhs => rw [Nat.eq_add_of_sub_eq (by omega : 1 ≤ k) rfl, pow_succ]
    have hsgn : (-1 : ℝ) ^ (k - 1) = -((-1 : ℝ) ^ (k - 1 - 1)) := by
      conv_lhs => rw [Nat.eq_add_of_sub_eq (by omega : 1 ≤ k - 1) rfl, pow_succ]
      ring
    have hidx : r + 1 + 1 - k = r + 1 - (k - 1) := by omega
    rw [hk_pow, hsgn, hidx]; field_simp
  have hharm :
      (-1 : ℝ) ^ (((r + 1 : ℕ) : ℤ) - 1) * (harmonic j : ℝ) / (j : ℝ) ^ (r + 1) * (j : ℝ) =
        -((-1 : ℝ) ^ ((r : ℤ) - 1) * (harmonic j : ℝ) / (j : ℝ) ^ r) := by
    have hz : (((r + 1 : ℕ) : ℤ) - 1) = ((r : ℤ) - 1) + 1 := by omega
    rw [hz, zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), pow_succ]; field_simp
  rw [hk1, hshift, hharm]; ring

private lemma shiftedHarmonicSeries_one {j : ℕ} (hj : 1 ≤ j) :
    shiftedHarmonicSeries 1 j = (harmonic j : ℝ) / (j : ℝ) := by
  rw [shiftedHarmonicSeries_def, ← genHarmonic_one j, ← tsum_one_div_nat_add_one_mul_add hj]
  refine tsum_congr fun n ↦ ?_
  rw [pow_one]; congr 2; ring

private lemma shiftedHarmonicSeries_succ {r j : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j) :
    shiftedHarmonicSeries (r + 1) j =
      ((riemannZeta (((r + 1 : ℕ) : ℂ))).re - shiftedHarmonicSeries r j) / (j : ℝ) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs2 : HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ r * ((n : ℝ) + 1 + (j : ℝ))))
      (shiftedHarmonicSeries r j) :=
    shiftedHarmonicSeries_def r j ▸ (summable_shiftedHarmonicSeries hr j).hasSum
  have hs := ((hasSum_one_div_nat_add_one_pow (n := r + 1) (by omega)).sub hs2).div_const (j : ℝ)
  rw [shiftedHarmonicSeries_def]
  refine (hs.congr_fun fun n ↦ ?_).tsum_eq
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnj : (n : ℝ) + 1 + (j : ℝ) ≠ 0 := by positivity
  rw [pow_succ ((n : ℝ) + 1) r]; field_simp; ring

/-- Partial-fraction evaluation of `shiftedHarmonicSeries`: for all natural numbers
$r \ge 1$ and $j \ge 1$, $\mu(r, j)$ equals `shiftedHarmonicClosed` at $(r, j)$. -/
theorem shiftedHarmonicSeries_eq_closed {r j : ℕ} (hr : 1 ≤ r) (hj : 1 ≤ j) :
    shiftedHarmonicSeries r j = shiftedHarmonicClosed r j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr
  induction m with
  | zero =>
    rw [zero_add, shiftedHarmonicSeries_one hj, shiftedHarmonicClosed_def]
    norm_num
  | succ m ih =>
    rw [shiftedHarmonicSeries_succ (by omega) hj, ih,
      ← shiftedHarmonicClosed_succ (by omega) hj]

/-- At $r = 1$ and $j \ge 1$, `shiftedHarmonicClosed` evaluates to $\frac{H_j}{j}$. -/
@[simp]
theorem shiftedHarmonicClosed_one {j : ℕ} (hj : 1 ≤ j) :
    shiftedHarmonicClosed 1 j = (harmonic j : ℝ) / (j : ℝ) := by
  rw [← shiftedHarmonicSeries_eq_closed le_rfl hj, shiftedHarmonicSeries_one hj]

end Papers.arxiv_2006_00620
