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

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Even Zeta Values and Remark 5 Tabulated Linear Euler Sums

This module formalizes the even Riemann zeta evaluations $\mathrm{Re}\,\zeta(10)$ and
$\mathrm{Re}\,\zeta(12)$, the weight-$6$ exceptional pair $S_{4,2}$ and $S_{2,4}$, and all $22$
explicit evaluations tabulated in Section 2 (Remark 5) of Mümün Can, Levent Kargın, Ayhan Dil, and
Gültekin Soylu, *Euler sums of generalized harmonic numbers and connected extensions*
(`arXiv:2006.00620v2`).

## Main declarations

- `Papers.arxiv_2006_00620.riemannZeta_ten_re`,
  `Papers.arxiv_2006_00620.riemannZeta_twelve_re`: exact closed forms for $\mathrm{Re}\,\zeta(10)$
  and $\mathrm{Re}\,\zeta(12)$.
- `Papers.arxiv_2006_00620.linearEulerSum_four_two`,
  `Papers.arxiv_2006_00620.linearEulerSum_two_four`: weight-$6$ classical Euler sum
  evaluations $S_{4,2}$ and $S_{2,4}$.
- `Papers.arxiv_2006_00620.intLinearEulerSum_one_two` ..
  `Papers.arxiv_2006_00620.intLinearEulerSum_six_five`: all $22$ tabulated evaluations of
  $\zeta_{H^{(p)}}(r)$ in terms of $\pi$ and odd zeta values.

## Source correspondence

- `arXiv:2006.00620v2`, Section 2, Remark 5 (`main.tex` lines 689–753): `riemannZeta_ten_re`,
  `riemannZeta_twelve_re`, `linearEulerSum_four_two`, `linearEulerSum_two_four`,
  `intLinearEulerSum_one_two`, `intLinearEulerSum_one_three`, `intLinearEulerSum_one_four`,
  `intLinearEulerSum_one_five`, `intLinearEulerSum_two_two`, `intLinearEulerSum_two_three`,
  `intLinearEulerSum_two_four`, `intLinearEulerSum_two_five`, `intLinearEulerSum_three_two`,
  `intLinearEulerSum_three_three`, `intLinearEulerSum_three_four`, `intLinearEulerSum_three_six`,
  `intLinearEulerSum_four_two`, `intLinearEulerSum_four_three`, `intLinearEulerSum_four_four`,
  `intLinearEulerSum_four_five`, `intLinearEulerSum_five_two`, `intLinearEulerSum_five_four`,
  `intLinearEulerSum_five_five`, `intLinearEulerSum_five_six`, `intLinearEulerSum_six_three`,
  `intLinearEulerSum_six_five`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2006_00620

open Finset Harmonic

/-! ### Even Zeta Values $\zeta(10)$, $\zeta(12)$, and Weight-Six Exceptional Pair -/

private lemma bernoulli_six_val : (bernoulli 6 : ℝ) = 1 / 42 := by
  have h := riemannZeta_six_re
  have h6 : (6 : ℂ) = 2 * ((3 : ℕ) : ℂ) := by norm_num
  rw [h6, riemannZeta_two_mul_nat_re (by decide)] at h
  norm_num [Nat.factorial] at h
  have hpi : Real.pi ^ 6 ≠ 0 := pow_ne_zero 6 Real.pi_ne_zero
  apply mul_left_cancel₀ hpi; linarith

private lemma bernoulli_eight_val : (bernoulli 8 : ℝ) = -1 / 30 := by
  have h := riemannZeta_eight_re
  have h8 : (8 : ℂ) = 2 * ((4 : ℕ) : ℂ) := by norm_num
  rw [h8, riemannZeta_two_mul_nat_re (by decide)] at h
  norm_num [Nat.factorial] at h
  have hpi : Real.pi ^ 8 ≠ 0 := pow_ne_zero 8 Real.pi_ne_zero
  apply mul_left_cancel₀ hpi; linarith

private lemma bernoulli_ten : bernoulli 10 = 5 / 66 := by
  have h : ((∑ k ∈ range 11, ((11 : ℕ).choose k : ℚ) * bernoulli k : ℚ) : ℝ) = 0 := by
    exact_mod_cast sum_bernoulli 11
  push_cast [sum_range_succ, sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four,
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 5),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 7),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 9)] at h
  rw [bernoulli_six_val, bernoulli_eight_val] at h
  norm_num [Nat.choose] at h
  exact Rat.cast_injective (α := ℝ) (by push_cast; linarith)

private lemma bernoulli_twelve : bernoulli 12 = -691 / 2730 := by
  have h : ((∑ k ∈ range 13, ((13 : ℕ).choose k : ℚ) * bernoulli k : ℚ) : ℝ) = 0 := by
    exact_mod_cast sum_bernoulli 13
  push_cast [sum_range_succ, sum_range_zero, bernoulli_zero, bernoulli_one, bernoulli_two,
    bernoulli_ten, bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1), bernoulli'_four,
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 5),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 7),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 9),
    bernoulli_eq_zero_of_odd (by decide) (by decide : 1 < 11)] at h
  rw [bernoulli_six_val, bernoulli_eight_val] at h
  norm_num [Nat.choose] at h
  exact Rat.cast_injective (α := ℝ) (by push_cast; linarith)

/-- At $s = 10$, $\mathrm{Re}\,\zeta(10) = \pi^{10} / 93555$. -/
theorem riemannZeta_ten_re : (riemannZeta 10).re = Real.pi ^ 10 / 93555 := by
  have h10 : (10 : ℂ) = 2 * ((5 : ℕ) : ℂ) := by norm_num
  rw [h10, riemannZeta_two_mul_nat_re (by decide)]; norm_num [bernoulli_ten, Nat.factorial]; ring

/-- At $s = 12$, $\mathrm{Re}\,\zeta(12) = 691 \pi^{12} / 638512875$. -/
theorem riemannZeta_twelve_re : (riemannZeta 12).re = 691 * Real.pi ^ 12 / 638512875 := by
  have h12 : (12 : ℂ) = 2 * ((6 : ℕ) : ℂ) := by norm_num
  rw [h12, riemannZeta_two_mul_nat_re (by decide)]
  norm_num [bernoulli_twelve, Nat.factorial]; ring

/-- Weight-$6$ evaluation $S_{4,2} = -(\mathrm{Re}\,\zeta(3))^2 + \frac{37 \pi^6}{11340}$. -/
theorem linearEulerSum_four_two :
    linearEulerSum 4 2 = -(riemannZeta 3).re ^ 2 + 37 * Real.pi ^ 6 / 11340 := by
  have hQ33 := tsum_inv_pow_mul_tsum_inv_pow_eq
    (x := fun j : ℕ ↦ (j : ℝ) + 1) (y := fun r : ℕ ↦ (r : ℝ) + 1)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (a := 3) (b := 3) (by decide) (by decide)
  have hQ24 := tsum_inv_pow_mul_tsum_inv_pow_eq
    (x := fun j : ℕ ↦ (j : ℝ) + 1) (y := fun r : ℕ ↦ (r : ℝ) + 1)
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (a := 2) (b := 4) (by decide) (by decide)
  rw [tsum_one_div_nat_add_one_pow (by decide : 2 ≤ 3)] at hQ33
  rw [tsum_one_div_nat_add_one_pow (by decide : 2 ≤ 2),
    tsum_one_div_nat_add_one_pow (by decide : 2 ≤ 4)] at hQ24
  have hI2 : Icc (1 : ℕ) 2 = {1, 2} := by decide
  have hI3 : Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
  have hI4 : Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
  rw [hI3] at hQ33; rw [hI2, hI4] at hQ24
  simp only [sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), sum_singleton] at hQ33 hQ24
  norm_num [Nat.choose] at hQ33 hQ24
  have hw33 := hurwitzDoubleSum_nat_add_one (a := 3) (b := 3) (by decide) (by decide)
  have hw42 := hurwitzDoubleSum_nat_add_one (a := 4) (b := 2) (by decide) (by decide)
  have hd3 := linearEulerSum_diag (n := 3) (by decide)
  norm_num at hw33 hw42 hd3
  rw [hw33, hd3] at hQ33
  rw [hw33, hw42, hd3, riemannZeta_two_re, riemannZeta_four_re] at hQ24
  rw [riemannZeta_six_re] at hQ33 hQ24
  linarith

/-- Weight-$6$ evaluation $S_{2,4} = (\mathrm{Re}\,\zeta(3))^2 - \frac{\pi^6}{2835}$. -/
theorem linearEulerSum_two_four :
    linearEulerSum 2 4 = (riemannZeta 3).re ^ 2 - Real.pi ^ 6 / 2835 := by
  have h := linearEulerSum_add_symm (n := 2) (m := 4) (by decide) (by decide)
  norm_num at h
  rw [linearEulerSum_four_two, riemannZeta_two_re, riemannZeta_four_re, riemannZeta_six_re] at h
  linarith

/-! ### Explicit Tabulated Evaluations of $\zeta_{H^{(p)}}(r)$ -/

/-- Evaluation $\zeta_{H^{(1)}}(2) = 2\,\mathrm{Re}\,\zeta(3)$. -/
theorem intLinearEulerSum_one_two :
    intLinearEulerSum 1 2 = 2 * (riemannZeta 3).re := by
  rw [← Nat.cast_one, intLinearEulerSum_natCast, linearEulerSum_one_two]

/-- Evaluation $\zeta_{H^{(1)}}(3) = \frac{\pi^4}{72}$. -/
theorem intLinearEulerSum_one_three :
    intLinearEulerSum 1 3 = Real.pi ^ 4 / 72 := by
  rw [← Nat.cast_one, intLinearEulerSum_natCast, linearEulerSum_one_three, riemannZeta_four_re]
  ring

/-- Evaluation $\zeta_{H^{(1)}}(4) = 3\,\mathrm{Re}\,\zeta(5) -
\frac{\pi^2}{6}\,\mathrm{Re}\,\zeta(3)$. -/
theorem intLinearEulerSum_one_four :
    intLinearEulerSum 1 4 =
      3 * (riemannZeta 5).re - Real.pi ^ 2 / 6 * (riemannZeta 3).re := by
  rw [← Nat.cast_one, intLinearEulerSum_natCast, linearEulerSum_one_four, riemannZeta_two_re]

/-- Evaluation $\zeta_{H^{(1)}}(5) = -\frac{1}{2}(\mathrm{Re}\,\zeta(3))^2 + \frac{\pi^6}{540}$. -/
theorem intLinearEulerSum_one_five :
    intLinearEulerSum 1 5 = -1 / 2 * (riemannZeta 3).re ^ 2 + Real.pi ^ 6 / 540 := by
  rw [← Nat.cast_one, intLinearEulerSum_natCast]
  have h := two_mul_linearEulerSum_one (r := 5) (by decide)
  have hI : Icc (1 : ℕ) (5 - 2) = {1, 2, 3} := by decide
  rw [hI, sum_insert (by decide), sum_insert (by decide), sum_singleton] at h
  norm_num [riemannZeta_two_re, riemannZeta_four_re, riemannZeta_six_re] at h
  linarith

/-- Evaluation $\zeta_{H^{(2)}}(2) = \frac{7 \pi^4}{360}$. -/
theorem intLinearEulerSum_two_two :
    intLinearEulerSum 2 2 = 7 * Real.pi ^ 4 / 360 := by
  rw [← Nat.cast_ofNat, intLinearEulerSum_natCast, linearEulerSum_two_two, riemannZeta_four_re]
  ring

/-- Evaluation $\zeta_{H^{(2)}}(3) = -\frac{9}{2}\,\mathrm{Re}\,\zeta(5) +
\frac{\pi^2}{2}\,\mathrm{Re}\,\zeta(3)$. -/
theorem intLinearEulerSum_two_three :
    intLinearEulerSum 2 3 =
      -9 / 2 * (riemannZeta 5).re + Real.pi ^ 2 / 2 * (riemannZeta 3).re := by
  rw [← Nat.cast_ofNat, intLinearEulerSum_natCast, linearEulerSum_two_three, riemannZeta_two_re]
  ring

/-- Evaluation $\zeta_{H^{(2)}}(4) = (\mathrm{Re}\,\zeta(3))^2 - \frac{\pi^6}{2835}$. -/
theorem intLinearEulerSum_two_four :
    intLinearEulerSum 2 4 = (riemannZeta 3).re ^ 2 - Real.pi ^ 6 / 2835 := by
  rw [← Nat.cast_ofNat, intLinearEulerSum_natCast, linearEulerSum_two_four]

/-- Evaluation $\zeta_{H^{(2)}}(5) = -10\,\mathrm{Re}\,\zeta(7) +
\frac{5 \pi^2}{6}\,\mathrm{Re}\,\zeta(5) + \frac{\pi^4}{45}\,\mathrm{Re}\,\zeta(3)$. -/
theorem intLinearEulerSum_two_five :
    intLinearEulerSum 2 5 =
      -10 * (riemannZeta 7).re + 5 * Real.pi ^ 2 / 6 * (riemannZeta 5).re +
        Real.pi ^ 4 / 45 * (riemannZeta 3).re := by
  rw [← Nat.cast_ofNat, intLinearEulerSum_natCast, linearEulerSum_two_five, riemannZeta_two_re,
    riemannZeta_four_re]
  ring

/-- Evaluation $\zeta_{H^{(3)}}(2) = \frac{11}{2}\,\mathrm{Re}\,\zeta(5) -
\frac{\pi^2}{3}\,\mathrm{Re}\,\zeta(3)$. -/
theorem intLinearEulerSum_three_two :
    intLinearEulerSum 3 2 =
      11 / 2 * (riemannZeta 5).re - Real.pi ^ 2 / 3 * (riemannZeta 3).re := by
  rw [← Nat.cast_ofNat, intLinearEulerSum_natCast, linearEulerSum_three_two, riemannZeta_two_re]
  ring

/-- Evaluation $\zeta_{H^{(3)}}(3) = \frac{1}{2}(\mathrm{Re}\,\zeta(3))^2 + \frac{\pi^6}{1890}$. -/
theorem intLinearEulerSum_three_three :
    intLinearEulerSum 3 3 = 1 / 2 * (riemannZeta 3).re ^ 2 + Real.pi ^ 6 / 1890 := by
  rw [← Nat.cast_ofNat, intLinearEulerSum_natCast, linearEulerSum_diag (by decide)]
  norm_num [riemannZeta_six_re]; ring

/-- Evaluation $\zeta_{H^{(3)}}(4) = 18\,\mathrm{Re}\,\zeta(7) -
\frac{5 \pi^2}{3}\,\mathrm{Re}\,\zeta(5)$. -/
theorem intLinearEulerSum_three_four :
    intLinearEulerSum 3 4 =
      18 * (riemannZeta 7).re - 5 * Real.pi ^ 2 / 3 * (riemannZeta 5).re := by
  rw [← Nat.cast_ofNat, intLinearEulerSum_natCast, linearEulerSum_three_four, riemannZeta_two_re]
  ring

private lemma linearEulerSum_weight_nine {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) (hw : p + q = 9) :
    linearEulerSum p q =
      (1 + (-1 : ℝ) ^ (p - 1) * ((9 : ℕ).choose p : ℝ)) / 2 * (riemannZeta 9).re +
        (if 2 ≤ p ∧ Odd p then (riemannZeta (p : ℂ)).re * (riemannZeta (q : ℂ)).re else 0) +
        (-1 : ℝ) ^ p * ((((8 - 2).choose (p - 1) : ℝ) + ((8 - 2).choose (q - 1) : ℝ)) *
            (riemannZeta 2).re * (riemannZeta 7).re +
          (((8 - 4).choose (p - 1) : ℝ) + ((8 - 4).choose (q - 1) : ℝ)) *
            (riemannZeta 4).re * (riemannZeta 5).re +
          (((8 - 6).choose (p - 1) : ℝ) + ((8 - 6).choose (q - 1) : ℝ)) *
            (riemannZeta 6).re * (riemannZeta 3).re) := by
  rw [linearEulerSum_odd_weight hp hq (hw ▸ by decide), hw]
  have hI : Icc (1 : ℕ) ((9 - 3) / 2) = {1, 2, 3} := by decide
  rw [hI, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  norm_num; ring

/-- Evaluation $\zeta_{H^{(3)}}(6) = \frac{85}{2}\,\mathrm{Re}\,\zeta(9) -
\frac{7 \pi^2}{2}\,\mathrm{Re}\,\zeta(7) - \frac{\pi^4}{15}\,\mathrm{Re}\,\zeta(5)$. -/
theorem intLinearEulerSum_three_six :
    intLinearEulerSum 3 6 =
      85 / 2 * (riemannZeta 9).re - 7 * Real.pi ^ 2 / 2 * (riemannZeta 7).re -
        Real.pi ^ 4 / 15 * (riemannZeta 5).re := by
  rw [← Nat.cast_ofNat, intLinearEulerSum_natCast,
    linearEulerSum_weight_nine (by decide) (by decide) rfl]
  have hyes : 2 ≤ 3 ∧ Odd 3 := by decide
  rw [ite_eq_left_iff.mpr fun h ↦ (h hyes).elim]
  norm_num [Nat.choose, riemannZeta_two_re, riemannZeta_four_re, riemannZeta_six_re]; ring

/-- Evaluation $\zeta_{H^{(4)}}(2) = -(\mathrm{Re}\,\zeta(3))^2 + \frac{37 \pi^6}{11340}$. -/
theorem intLinearEulerSum_four_two :
    intLinearEulerSum 4 2 = -(riemannZeta 3).re ^ 2 + 37 * Real.pi ^ 6 / 11340 := by
  rw [← Nat.cast_ofNat, intLinearEulerSum_natCast, linearEulerSum_four_two]

/-- Evaluation $\zeta_{H^{(4)}}(3) = -17\,\mathrm{Re}\,\zeta(7) +
\frac{5 \pi^2}{3}\,\mathrm{Re}\,\zeta(5) + \frac{\pi^4}{90}\,\mathrm{Re}\,\zeta(3)$. -/
theorem intLinearEulerSum_four_three :
    intLinearEulerSum 4 3 =
      -17 * (riemannZeta 7).re + 5 * Real.pi ^ 2 / 3 * (riemannZeta 5).re +
        Real.pi ^ 4 / 90 * (riemannZeta 3).re := by
  rw [← Nat.cast_ofNat, intLinearEulerSum_natCast, linearEulerSum_four_three, riemannZeta_two_re,
    riemannZeta_four_re]
  ring

/-- Evaluation $\zeta_{H^{(4)}}(4) = \frac{13 \pi^8}{113400}$. -/
theorem intLinearEulerSum_four_four :
    intLinearEulerSum 4 4 = 13 * Real.pi ^ 8 / 113400 := by
  rw [← Nat.cast_ofNat, intLinearEulerSum_natCast, linearEulerSum_diag (by decide)]
  norm_num [riemannZeta_four_re, riemannZeta_eight_re]; ring

/-- Evaluation $\zeta_{H^{(4)}}(5) = -\frac{125}{2}\,\mathrm{Re}\,\zeta(9) +
\frac{35 \pi^2}{6}\,\mathrm{Re}\,\zeta(7) + \frac{\pi^4}{18}\,\mathrm{Re}\,\zeta(5)$. -/
theorem intLinearEulerSum_four_five :
    intLinearEulerSum 4 5 =
      -125 / 2 * (riemannZeta 9).re + 35 * Real.pi ^ 2 / 6 * (riemannZeta 7).re +
        Real.pi ^ 4 / 18 * (riemannZeta 5).re := by
  rw [← Nat.cast_ofNat, intLinearEulerSum_natCast,
    linearEulerSum_weight_nine (by decide) (by decide) rfl]
  have hno : ¬ (2 ≤ 4 ∧ Odd 4) := by decide
  rw [ite_eq_right_iff.mpr fun h ↦ (hno h).elim]
  norm_num [Nat.choose, riemannZeta_two_re, riemannZeta_four_re]; ring

/-- Evaluation $\zeta_{H^{(5)}}(2) = 11\,\mathrm{Re}\,\zeta(7) -
\frac{2 \pi^2}{3}\,\mathrm{Re}\,\zeta(5) - \frac{\pi^4}{45}\,\mathrm{Re}\,\zeta(3)$. -/
theorem intLinearEulerSum_five_two :
    intLinearEulerSum 5 2 =
      11 * (riemannZeta 7).re - 2 * Real.pi ^ 2 / 3 * (riemannZeta 5).re -
        Real.pi ^ 4 / 45 * (riemannZeta 3).re := by
  rw [← Nat.cast_ofNat, intLinearEulerSum_natCast, linearEulerSum_five_two, riemannZeta_two_re,
    riemannZeta_four_re]
  ring

/-- Evaluation $\zeta_{H^{(5)}}(4) = \frac{127}{2}\,\mathrm{Re}\,\zeta(9) -
\frac{35 \pi^2}{6}\,\mathrm{Re}\,\zeta(7) - \frac{2 \pi^4}{45}\,\mathrm{Re}\,\zeta(5)$. -/
theorem intLinearEulerSum_five_four :
    intLinearEulerSum 5 4 =
      127 / 2 * (riemannZeta 9).re - 35 * Real.pi ^ 2 / 6 * (riemannZeta 7).re -
        2 * Real.pi ^ 4 / 45 * (riemannZeta 5).re := by
  have h := intLinearEulerSum_reflection (p := 4) (r := 5) (by decide) (by decide)
  norm_num [intLinearEulerSum_four_five, riemannZeta_four_re] at h
  linarith

/-- Evaluation $\zeta_{H^{(5)}}(5) = \frac{1}{2}(\mathrm{Re}\,\zeta(5))^2 +
\frac{\pi^{10}}{187110}$. -/
theorem intLinearEulerSum_five_five :
    intLinearEulerSum 5 5 = 1 / 2 * (riemannZeta 5).re ^ 2 + Real.pi ^ 10 / 187110 := by
  rw [← Nat.cast_ofNat, intLinearEulerSum_natCast, linearEulerSum_diag (by decide)]
  norm_num [riemannZeta_ten_re]; ring

/-- Evaluation $\zeta_{H^{(5)}}(6) = \frac{463}{2}\,\mathrm{Re}\,\zeta(11) -
21 \pi^2\,\mathrm{Re}\,\zeta(9) - \frac{7}{30} \pi^4\,\mathrm{Re}\,\zeta(7)$. -/
theorem intLinearEulerSum_five_six :
    intLinearEulerSum 5 6 =
      463 / 2 * (riemannZeta 11).re - 21 * Real.pi ^ 2 * (riemannZeta 9).re -
        7 / 30 * Real.pi ^ 4 * (riemannZeta 7).re := by
  rw [← Nat.cast_ofNat, intLinearEulerSum_natCast,
    linearEulerSum_odd_weight (by decide) (by decide) (by decide)]
  have hyes : 2 ≤ 5 ∧ Odd 5 := by decide
  have hI : Icc (1 : ℕ) ((5 + 6 - 3) / 2) = {1, 2, 3, 4} := by decide
  rw [ite_eq_left_iff.mpr fun h ↦ (h hyes).elim, hI, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  norm_num [Nat.choose, riemannZeta_two_re, riemannZeta_four_re, riemannZeta_six_re]; ring

/-- Evaluation $\zeta_{H^{(6)}}(3) = \frac{7 \pi^2}{2}\,\mathrm{Re}\,\zeta(7) -
\frac{83}{2}\,\mathrm{Re}\,\zeta(9) + \frac{\pi^4}{15}\,\mathrm{Re}\,\zeta(5) +
\frac{\pi^6}{945}\,\mathrm{Re}\,\zeta(3)$. -/
theorem intLinearEulerSum_six_three :
    intLinearEulerSum 6 3 =
      7 * Real.pi ^ 2 / 2 * (riemannZeta 7).re - 83 / 2 * (riemannZeta 9).re +
        Real.pi ^ 4 / 15 * (riemannZeta 5).re + Real.pi ^ 6 / 945 * (riemannZeta 3).re := by
  have h := intLinearEulerSum_reflection (p := 3) (r := 6) (by decide) (by decide)
  norm_num [intLinearEulerSum_three_six, riemannZeta_six_re] at h
  linarith

/-- Evaluation $\zeta_{H^{(6)}}(5) = 21 \pi^2\,\mathrm{Re}\,\zeta(9) -
\frac{461}{2}\,\mathrm{Re}\,\zeta(11) + \frac{7 \pi^4}{30}\,\mathrm{Re}\,\zeta(7) +
\frac{\pi^6}{945}\,\mathrm{Re}\,\zeta(5)$. -/
theorem intLinearEulerSum_six_five :
    intLinearEulerSum 6 5 =
      21 * Real.pi ^ 2 * (riemannZeta 9).re - 461 / 2 * (riemannZeta 11).re +
        7 * Real.pi ^ 4 / 30 * (riemannZeta 7).re +
        Real.pi ^ 6 / 945 * (riemannZeta 5).re := by
  have h := intLinearEulerSum_reflection (p := 5) (r := 6) (by decide) (by decide)
  norm_num [intLinearEulerSum_five_six, riemannZeta_six_re] at h
  linarith

end Papers.arxiv_2006_00620
