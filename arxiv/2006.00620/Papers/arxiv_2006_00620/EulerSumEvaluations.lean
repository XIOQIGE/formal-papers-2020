module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mümün Can, Levent Kargın, Ayhan Dil, Gültekin Soylu, "Euler sums of generalized harmonic numbers
and connected extensions", arXiv:2006.00620v2 (revised March 17, 2021),
https://arxiv.org/abs/2006.00620. Original paper copyright (c) 2020-2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2006_00620.EulerSum
public import Papers.arxiv_2006_00620.TabulatedEvaluations

import PaperLib.NumberTheory.Harmonic.OddZetaBound

/-!
# Corollary 4 Reflection Formulas and Explicit Generalized Hyperharmonic Euler Sums

This module formalizes the concrete evaluations of $\zeta_{H^{(p, 4)}}(5)$ ($1 \le p \le 5$), the
reflection formula Corollary 4, and the worked demonstration $2\zeta_{H^{(6, 5)}}(6)$ from
Sections 1 and 2 of Mümün Can, Levent Kargın, Ayhan Dil, and Gültekin Soylu, *Euler sums of
generalized harmonic numbers and connected extensions* (`arXiv:2006.00620v2`).

## Main declarations

- `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_one_four_five`,
  `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_one_four_five_ne_paper_rhs`,
  `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_two_four_five`,
  `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_three_four_five`,
  `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_four_four_five`,
  `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_four_four_five_ne_paper_rhs`,
  `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_five_four_five`: concrete evaluations of
  $\zeta_{H^{(p, 4)}}(5)$ for $1 \le p \le 5$ and disproofs of the two misprinted right-hand sides.
- `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_reflection`,
  `Papers.arxiv_2006_00620.genHyperharmonicEulerSum_reflection_even`,
  `Papers.arxiv_2006_00620.two_mul_genHyperharmonicEulerSum_six_five_six`,
  `Papers.arxiv_2006_00620.two_mul_genHyperharmonicEulerSum_six_five_six_ne_paper_rhs`:
  Corollary 4 reflection formula, even-weight pure-zeta reduction, closed evaluation of
  $2\zeta_{H^{(6, 5)}}(6)$, and disproof of the Section 1 demonstration right-hand side.

## Source correspondence

- `arXiv:2006.00620v2`, Section 2 (`main.tex` lines 574–604):
  `genHyperharmonicEulerSum_one_four_five`, `genHyperharmonicEulerSum_one_four_five_ne_paper_rhs`,
  `genHyperharmonicEulerSum_two_four_five`, `genHyperharmonicEulerSum_three_four_five`,
  `genHyperharmonicEulerSum_four_four_five`,
  `genHyperharmonicEulerSum_four_four_five_ne_paper_rhs`,
  `genHyperharmonicEulerSum_five_four_five`.
- `arXiv:2006.00620v2`, Section 2, Corollary 4 (`main.tex` lines 608–635) and Section 1
  (`main.tex` lines 275–285): `genHyperharmonicEulerSum_reflection`,
  `genHyperharmonicEulerSum_reflection_even`, `two_mul_genHyperharmonicEulerSum_six_five_six`,
  `two_mul_genHyperharmonicEulerSum_six_five_six_ne_paper_rhs`.

## Formalization notes

- In `arXiv:2006.00620v2`, Section 2 (`main.tex` lines 574–577), the evaluation of
  $\zeta_{H^{(1, 4)}}(5)$ prints $-\bigl(1 - \frac{11}{36}\pi^2\bigr)\zeta(3)$ instead of
  $-\bigl(1 + \frac{11}{36}\pi^2\bigr)\zeta(3)$, differing by $-\frac{11}{18}\pi^2 \zeta(3) < 0$
  (`genHyperharmonicEulerSum_one_four_five`, `genHyperharmonicEulerSum_one_four_five_ne_paper_rhs`).
- In `arXiv:2006.00620v2`, Section 2 (`main.tex` lines 590–596), the evaluation of
  $\zeta_{H^{(4, 4)}}(5)$ omits $+\frac{1}{6}(\zeta(3))^2$ and prints $-\frac{\pi^6}{1944}$ in
  place of $-\frac{\pi^6}{4860}$, differing by $\frac{1}{6}(\zeta(3))^2 + \frac{\pi^6}{3240} > 0$
  (`genHyperharmonicEulerSum_four_four_five`,
  `genHyperharmonicEulerSum_four_four_five_ne_paper_rhs`).
- In `arXiv:2006.00620v2`, Section 1 (`main.tex` lines 275–285), the worked example for
  $2\zeta_{H^{(6, 4 + 1)}}(6)$ contains discrepant coefficients on $\zeta(9)$, $\zeta(7)$, and
  $\zeta(5)$ and omits $+\frac{31 \pi^8}{680400}$
  (`two_mul_genHyperharmonicEulerSum_six_five_six`,
  `two_mul_genHyperharmonicEulerSum_six_five_six_ne_paper_rhs`).
-/

@[expose] public section

namespace Papers.arxiv_2006_00620

open Finset Harmonic

/-! ### Concrete Evaluations of $\zeta_{H^{(p, 4)}}(5)$ for $1 \le p \le 5$ -/

/-- Closed-form evaluation of $\zeta_{H^{(1, 4)}}(5)$:
$\zeta_{H^{(1, 4)}}(5) = \frac{11}{2}\,\mathrm{Re}\,\zeta(5) -
\bigl(1 + \frac{11}{36}\pi^2\bigr)\,\mathrm{Re}\,\zeta(3) -
\frac{1}{2}(\mathrm{Re}\,\zeta(3))^2 - \frac{11}{216}\pi^2 -
\frac{\pi^4}{810} + \frac{\pi^6}{540}$. -/
theorem genHyperharmonicEulerSum_one_four_five :
    genHyperharmonicEulerSum 1 4 5 =
      11 / 2 * (riemannZeta 5).re - (1 + 11 / 36 * Real.pi ^ 2) * (riemannZeta 3).re -
        1 / 2 * (riemannZeta 3).re ^ 2 - 11 / 216 * Real.pi ^ 2 -
        Real.pi ^ 4 / 810 + Real.pi ^ 6 / 540 := by
  rw [genHyperharmonicEulerSum_four (p := 1) (r := 5) (by omega) (by omega)]
  norm_num [intLinearEulerSum_one_five, intLinearEulerSum_one_four, intLinearEulerSum_one_three,
    intLinearEulerSum_one_two, intLinearEulerSum_zero, intLinearEulerSum_neg_one,
    intLinearEulerSum_neg_two, riemannZeta_two_re, riemannZeta_four_re]
  ring

/-- Disproof of the sign-flipped right-hand side printed for $\zeta_{H^{(1, 4)}}(5)$ in Section 2
(`main.tex` lines 574–577). -/
theorem genHyperharmonicEulerSum_one_four_five_ne_paper_rhs :
    genHyperharmonicEulerSum 1 4 5 ≠
      11 / 2 * (riemannZeta 5).re - (1 - 11 / 36 * Real.pi ^ 2) * (riemannZeta 3).re -
        1 / 2 * (riemannZeta 3).re ^ 2 - 11 / 216 * Real.pi ^ 2 -
        Real.pi ^ 4 / 810 + Real.pi ^ 6 / 540 := by
  rw [genHyperharmonicEulerSum_one_four_five]
  have hpos : 0 < Real.pi ^ 2 * (riemannZeta 3).re :=
    mul_pos (pow_pos Real.pi_pos 2) (riemannZeta_nat_re_pos (by decide : 2 ≤ 3))
  intro heq
  linarith

/-- Closed-form evaluation of $\zeta_{H^{(2, 4)}}(5)$:
$\zeta_{H^{(2, 4)}}(5) = -10\,\mathrm{Re}\,\zeta(7) +
\bigl(\frac{5}{6}\pi^2 - \frac{21}{2}\bigr)\,\mathrm{Re}\,\zeta(5) +
\bigl(\frac{\pi^4}{45} + \frac{5}{6}\pi^2 + \frac{5}{12}\bigr)\,\mathrm{Re}\,\zeta(3) +
\frac{11}{4}(\mathrm{Re}\,\zeta(3))^2 + \frac{7\pi^4}{1080} - \frac{55\pi^6}{13608}$. -/
theorem genHyperharmonicEulerSum_two_four_five :
    genHyperharmonicEulerSum 2 4 5 =
      -10 * (riemannZeta 7).re + (5 / 6 * Real.pi ^ 2 - 21 / 2) * (riemannZeta 5).re +
        (Real.pi ^ 4 / 45 + 5 / 6 * Real.pi ^ 2 + 5 / 12) * (riemannZeta 3).re +
        11 / 4 * (riemannZeta 3).re ^ 2 + 7 * Real.pi ^ 4 / 1080 -
        55 * Real.pi ^ 6 / 13608 := by
  rw [genHyperharmonicEulerSum_four (p := 2) (r := 5) (by omega) (by omega)]
  norm_num [intLinearEulerSum_two_five, intLinearEulerSum_two_four, intLinearEulerSum_two_three,
    intLinearEulerSum_two_two, intLinearEulerSum_one_five, intLinearEulerSum_one_four,
    intLinearEulerSum_one_three, intLinearEulerSum_zero, intLinearEulerSum_neg_one,
    riemannZeta_two_re, riemannZeta_four_re]
  ring

/-- Closed-form evaluation of $\zeta_{H^{(3, 4)}}(5)$ in terms of $\zeta_{H^{(3)}}(5)$, $\pi$, and
odd zeta values:
$\zeta_{H^{(3, 4)}}(5) = \zeta_{H^{(3)}}(5) + \frac{154}{3}\,\mathrm{Re}\,\zeta(7) +
\bigl(\frac{14}{3} - \frac{55}{12}\pi^2\bigr)\,\mathrm{Re}\,\zeta(5) -
2(\mathrm{Re}\,\zeta(3))^2 -
\bigl(\frac{7\pi^2}{18} + \frac{11\pi^4}{270}\bigr)\,\mathrm{Re}\,\zeta(3) -
\frac{\pi^4}{540} + \frac{\pi^6}{324}$. -/
theorem genHyperharmonicEulerSum_three_four_five :
    genHyperharmonicEulerSum 3 4 5 =
      intLinearEulerSum 3 5 + 154 / 3 * (riemannZeta 7).re +
        (14 / 3 - 55 / 12 * Real.pi ^ 2) * (riemannZeta 5).re -
        2 * (riemannZeta 3).re ^ 2 -
        (7 * Real.pi ^ 2 / 18 + 11 * Real.pi ^ 4 / 270) * (riemannZeta 3).re -
        Real.pi ^ 4 / 540 + Real.pi ^ 6 / 324 := by
  rw [genHyperharmonicEulerSum_four (p := 3) (r := 5) (by omega) (by omega)]
  norm_num [intLinearEulerSum_three_four, intLinearEulerSum_three_three,
    intLinearEulerSum_three_two, intLinearEulerSum_two_five, intLinearEulerSum_two_four,
    intLinearEulerSum_two_three, intLinearEulerSum_one_five, intLinearEulerSum_one_four,
    intLinearEulerSum_zero, riemannZeta_four_re]
  ring

/-- Closed-form evaluation of $\zeta_{H^{(4, 4)}}(5)$ in terms of $\zeta_{H^{(3)}}(5)$, $\pi$, and
odd zeta values:
$\zeta_{H^{(4, 4)}}(5) = -\frac{11}{6}\zeta_{H^{(3)}}(5) -
\frac{125}{2}\,\mathrm{Re}\,\zeta(9) +
\bigl(\frac{35}{6}\pi^2 - 63\bigr)\,\mathrm{Re}\,\zeta(7) +
\bigl(\frac{35}{6}\pi^2 + \frac{\pi^4}{18}\bigr)\,\mathrm{Re}\,\zeta(5) +
\frac{\pi^4}{30}\,\mathrm{Re}\,\zeta(3) + \frac{1}{6}(\mathrm{Re}\,\zeta(3))^2 -
\frac{\pi^6}{4860} + \frac{143\pi^8}{680400}$. -/
theorem genHyperharmonicEulerSum_four_four_five :
    genHyperharmonicEulerSum 4 4 5 =
      -11 / 6 * intLinearEulerSum 3 5 - 125 / 2 * (riemannZeta 9).re +
        (35 / 6 * Real.pi ^ 2 - 63) * (riemannZeta 7).re +
        (35 / 6 * Real.pi ^ 2 + Real.pi ^ 4 / 18) * (riemannZeta 5).re +
        Real.pi ^ 4 / 30 * (riemannZeta 3).re + 1 / 6 * (riemannZeta 3).re ^ 2 -
        Real.pi ^ 6 / 4860 + 143 * Real.pi ^ 8 / 680400 := by
  rw [genHyperharmonicEulerSum_four (p := 4) (r := 5) (by omega) (by omega)]
  norm_num [intLinearEulerSum_four_five, intLinearEulerSum_four_four, intLinearEulerSum_four_three,
    intLinearEulerSum_four_two, intLinearEulerSum_three_four, intLinearEulerSum_three_three,
    intLinearEulerSum_two_five, intLinearEulerSum_two_four, intLinearEulerSum_one_five]
  ring

/-- Disproof of the right-hand side printed for $\zeta_{H^{(4, 4)}}(5)$ in Section 2
(`main.tex` lines 590–596), which omits $+\frac{1}{6}(\mathrm{Re}\,\zeta(3))^2$ and writes
$-\frac{\pi^6}{1944}$ in place of $-\frac{\pi^6}{4860}$. -/
theorem genHyperharmonicEulerSum_four_four_five_ne_paper_rhs :
    genHyperharmonicEulerSum 4 4 5 ≠
      -11 / 6 * intLinearEulerSum 3 5 - 125 / 2 * (riemannZeta 9).re +
        (35 / 6 * Real.pi ^ 2 - 63) * (riemannZeta 7).re +
        (35 / 6 * Real.pi ^ 2 + Real.pi ^ 4 / 18) * (riemannZeta 5).re +
        Real.pi ^ 4 / 30 * (riemannZeta 3).re - Real.pi ^ 6 / 1944 +
        143 * Real.pi ^ 8 / 680400 := by
  rw [genHyperharmonicEulerSum_four_four_five]
  have hsq : 0 ≤ (riemannZeta 3).re ^ 2 := sq_nonneg _
  have hpi : 0 < Real.pi ^ 6 := pow_pos Real.pi_pos 6
  intro heq
  linarith

/-- Closed-form evaluation of $\zeta_{H^{(5, 4)}}(5)$:
$\zeta_{H^{(5, 4)}}(5) = 231\,\mathrm{Re}\,\zeta(9) +
\bigl(21 - \frac{385}{18}\pi^2\bigr)\,\mathrm{Re}\,\zeta(7) -
\bigl(\frac{11}{60}\pi^4 + \frac{23}{12}\pi^2\bigr)\,\mathrm{Re}\,\zeta(5) +
\frac{1}{2}(\mathrm{Re}\,\zeta(5))^2 + \mathrm{Re}\,\zeta(3)\,\mathrm{Re}\,\zeta(5) -
\frac{7\pi^4}{540}\,\mathrm{Re}\,\zeta(3) - \frac{\pi^8}{8100} + \frac{\pi^{10}}{187110}$. -/
theorem genHyperharmonicEulerSum_five_four_five :
    genHyperharmonicEulerSum 5 4 5 =
      231 * (riemannZeta 9).re + (21 - 385 / 18 * Real.pi ^ 2) * (riemannZeta 7).re -
        (11 / 60 * Real.pi ^ 4 + 23 / 12 * Real.pi ^ 2) * (riemannZeta 5).re +
        1 / 2 * (riemannZeta 5).re ^ 2 + (riemannZeta 3).re * (riemannZeta 5).re -
        7 * Real.pi ^ 4 / 540 * (riemannZeta 3).re - Real.pi ^ 8 / 8100 +
        Real.pi ^ 10 / 187110 := by
  rw [genHyperharmonicEulerSum_four (p := 5) (r := 5) (by omega) (by omega)]
  have href := intLinearEulerSum_reflection (p := 5) (r := 3) (by decide) (by decide)
  norm_num [riemannZeta_eight_re] at href
  norm_num [intLinearEulerSum_five_five, intLinearEulerSum_five_four, intLinearEulerSum_five_two,
    intLinearEulerSum_four_five, intLinearEulerSum_four_four, intLinearEulerSum_four_three,
    intLinearEulerSum_three_four, intLinearEulerSum_two_five]
  linarith

/-! ### Reflection Formula and Worked Evaluation of $2\zeta_{H^{(6, 5)}}(6)$ -/

private lemma alternating_sum_choose (m : ℕ) :
    (∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ)) = if m = 0 then 1 else 0 := by
  have h := add_pow (-1 : ℝ) 1 m
  rw [neg_add_cancel] at h
  have hsum : (∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ)) = 0 ^ m := by
    rw [h]
    refine sum_congr rfl fun k _ ↦ ?_
    simp
  rw [hsum]
  cases m <;> simp

private lemma stirlingFirst_succ_one (q : ℕ) : Nat.stirlingFirst (q + 1) 1 = q.factorial := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_succ_zero, add_zero, ih,
      Nat.factorial_succ]

/-- Reflection formula for generalized hyperharmonic Euler sums ($p > q + 1$, $r > q + 1$):
$\zeta_{H^{(p, q + 1)}}(r) + \zeta_{H^{(r, q + 1)}}(p) =
\mathrm{Re}\,\zeta(p + r) +
\frac{2}{q!} \sum_{\substack{0 \le m \le q \\ m \text{ odd}}} \sum_{k=0}^m
(-1)^k \genfrac{[}{]}{0pt}{}{q + 1}{m + 1} \binom{m}{k} \zeta_{H^{(p - k)}}(r + k - m) +
\frac{1}{q!} \sum_{m=0}^q \sum_{k=0}^m (-1)^{m + k} \genfrac{[}{]}{0pt}{}{q + 1}{m + 1}
\binom{m}{k} \mathrm{Re}\,\zeta(p - k)\,\mathrm{Re}\,\zeta(r + k - m)$. -/
theorem genHyperharmonicEulerSum_reflection {p q r : ℕ} (hp : q + 1 < p) (hr : q + 1 < r) :
    genHyperharmonicEulerSum (p : ℤ) ((q : ℤ) + 1) r +
        genHyperharmonicEulerSum (r : ℤ) ((q : ℤ) + 1) p =
      (riemannZeta (((p + r : ℕ) : ℂ))).re +
        2 / (q.factorial : ℝ) *
          (∑ m ∈ (Finset.range (q + 1)).filter Odd, ∑ k ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ k * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
              intLinearEulerSum ((p : ℤ) - (k : ℤ)) (r + k - m)) +
        1 / (q.factorial : ℝ) *
          ∑ m ∈ Finset.range (q + 1), ∑ k ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ (m + k) * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
              (riemannZeta (((p - k : ℕ) : ℂ))).re *
              (riemannZeta (((r + k - m : ℕ) : ℂ))).re := by
  have hp1 : (1 : ℤ) ≤ (p : ℤ) := by omega
  have hr1 : (1 : ℤ) ≤ (r : ℤ) := by omega
  rw [genHyperharmonicEulerSum_succ hp1 hr, genHyperharmonicEulerSum_succ hr1 hp, ← mul_add,
    ← sum_add_distrib]
  have hreflect : ∀ m ∈ range (q + 1),
      (∑ j ∈ range (m + 1),
          (-1 : ℝ) ^ j * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose j : ℝ) *
            intLinearEulerSum ((r : ℤ) - (j : ℤ)) (p + j - m)) =
        ∑ k ∈ range (m + 1),
          (-1 : ℝ) ^ k * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
            ((-1 : ℝ) ^ m * intLinearEulerSum (((r + k - m : ℕ) : ℤ)) (p - k)) := by
    intro m hm
    rw [mem_range] at hm
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    have hsub : m + 1 - 1 - k = m - k := by omega
    have hch : m.choose (m - k) = m.choose k := Nat.choose_symm (by omega)
    have hr_idx : (r : ℤ) - ((m - k : ℕ) : ℤ) = ((r + k - m : ℕ) : ℤ) := by omega
    have hp_idx : p + (m - k) - m = p - k := by omega
    have hsgn : (-1 : ℝ) ^ (m - k) = (-1 : ℝ) ^ m * (-1 : ℝ) ^ k := by
      have hm_eq : m = (m - k) + k := by omega
      conv_rhs => rw [hm_eq, pow_add, mul_assoc, ← mul_pow]
      norm_num
    rw [hsub, hch, hr_idx, hp_idx, hsgn]
    ring
  have hcombine : ∀ m ∈ range (q + 1),
      (∑ k ∈ range (m + 1),
          (-1 : ℝ) ^ k * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
            intLinearEulerSum ((p : ℤ) - (k : ℤ)) (r + k - m)) +
        (∑ j ∈ range (m + 1),
          (-1 : ℝ) ^ j * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose j : ℝ) *
            intLinearEulerSum ((r : ℤ) - (j : ℤ)) (p + j - m)) =
      ((-1 : ℝ) ^ m * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) *
          (riemannZeta (((p + r - m : ℕ) : ℂ))).re *
          ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ)) +
        ((1 - (-1 : ℝ) ^ m) *
          ∑ k ∈ range (m + 1),
            (-1 : ℝ) ^ k * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
              intLinearEulerSum ((p : ℤ) - (k : ℤ)) (r + k - m)) +
        ∑ k ∈ range (m + 1),
          (-1 : ℝ) ^ (m + k) * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
            (riemannZeta (((p - k : ℕ) : ℂ))).re *
            (riemannZeta (((r + k - m : ℕ) : ℂ))).re := by
    intro m hm
    rw [hreflect m hm, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    rw [mem_range] at hm
    refine sum_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    have ha : 2 ≤ p - k := by omega
    have hb : 2 ≤ r + k - m := by omega
    have hp_cast : (p : ℤ) - (k : ℤ) = ((p - k : ℕ) : ℤ) := by omega
    have hab : p - k + (r + k - m) = p + r - m := by omega
    have href := intLinearEulerSum_reflection (p := p - k) (r := r + k - m) ha hb
    rw [hab, ← hp_cast] at href
    have hsub_ref :
        intLinearEulerSum (((r + k - m : ℕ) : ℤ)) (p - k) =
          (riemannZeta (((p + r - m : ℕ) : ℂ))).re +
            (riemannZeta (((p - k : ℕ) : ℂ))).re * (riemannZeta (((r + k - m : ℕ) : ℂ))).re -
            intLinearEulerSum ((p : ℤ) - (k : ℤ)) (r + k - m) := by linarith
    rw [hsub_ref, pow_add]
    ring
  rw [sum_congr rfl hcombine, sum_add_distrib, sum_add_distrib, mul_add, mul_add]
  have hhead :
      1 / (q.factorial : ℝ) *
          (∑ m ∈ range (q + 1),
            (-1 : ℝ) ^ m * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) *
              (riemannZeta (((p + r - m : ℕ) : ℂ))).re *
              ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ)) =
        (riemannZeta (((p + r : ℕ) : ℂ))).re := by
    simp_rw [alternating_sum_choose, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
    rw [ite_eq_left (Nat.succ_pos q), pow_zero, one_mul, zero_add, Nat.sub_zero,
      stirlingFirst_succ_one]
    have hfac : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    field_simp [hfac]
  have hodd :
      1 / (q.factorial : ℝ) *
          (∑ m ∈ range (q + 1),
            (1 - (-1 : ℝ) ^ m) *
              ∑ k ∈ range (m + 1),
                (-1 : ℝ) ^ k * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
                  intLinearEulerSum ((p : ℤ) - (k : ℤ)) (r + k - m)) =
        2 / (q.factorial : ℝ) *
          (∑ m ∈ (range (q + 1)).filter Odd, ∑ k ∈ range (m + 1),
            (-1 : ℝ) ^ k * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
              intLinearEulerSum ((p : ℤ) - (k : ℤ)) (r + k - m)) := by
    rw [sum_filter]
    have hpar : ∀ m : ℕ, ∀ x : ℝ, (1 - (-1 : ℝ) ^ m) * x = 2 * if Odd m then x else 0 := by
      intro m x
      by_cases hod : Odd m
      · rw [ite_eq_left hod, Odd.neg_one_pow hod]; ring
      · rw [ite_eq_right hod, Even.neg_one_pow (Nat.not_odd_iff_even.mp hod)]; ring
    simp_rw [hpar]
    rw [← mul_sum]
    ring
  rw [hhead, hodd]

/-- Even-weight pure-zeta reflection formula ($p > q + 1$, $r > q + 1$, $p + r$ even): combining
`genHyperharmonicEulerSum_reflection` with `linearEulerSum_odd_weight_huard` expresses
$\zeta_{H^{(p, q + 1)}}(r) + \zeta_{H^{(r, q + 1)}}(p)$ purely in terms of Riemann zeta
values. -/
theorem genHyperharmonicEulerSum_reflection_even {p q r : ℕ} (hp : q + 1 < p) (hr : q + 1 < r)
    (heven : Even (p + r)) :
    genHyperharmonicEulerSum (p : ℤ) ((q : ℤ) + 1) r +
        genHyperharmonicEulerSum (r : ℤ) ((q : ℤ) + 1) p =
      (riemannZeta (((p + r : ℕ) : ℂ))).re +
        2 / (q.factorial : ℝ) *
          (∑ m ∈ (Finset.range (q + 1)).filter Odd, ∑ k ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ k * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
              ((-1 : ℝ) ^ (p - k) *
                  (∑ j ∈ Finset.range ((r + k - m - 1) / 2 + 1),
                    ((p + r - m - 2 * j - 1).choose (p - k - 1) : ℝ) *
                      (riemannZeta (((p + r - m - 2 * j : ℕ) : ℂ))).re *
                      (riemannZeta (((2 * j : ℕ) : ℂ))).re) +
                (-1 : ℝ) ^ (p - k) *
                  (∑ j ∈ Finset.range ((p - k) / 2 + 1),
                    ((p + r - m - 2 * j - 1).choose (r + k - m - 1) : ℝ) *
                      (riemannZeta (((p + r - m - 2 * j : ℕ) : ℂ))).re *
                      (riemannZeta (((2 * j : ℕ) : ℂ))).re) -
                (riemannZeta 0).re * (riemannZeta (((p + r - m : ℕ) : ℂ))).re)) +
        1 / (q.factorial : ℝ) *
          ∑ m ∈ Finset.range (q + 1), ∑ k ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ (m + k) * (Nat.stirlingFirst (q + 1) (m + 1) : ℝ) * (m.choose k : ℝ) *
              (riemannZeta (((p - k : ℕ) : ℂ))).re *
              (riemannZeta (((r + k - m : ℕ) : ℂ))).re := by
  rw [genHyperharmonicEulerSum_reflection hp hr]
  congr 2
  congr 1
  refine sum_congr rfl fun m hm ↦ sum_congr rfl fun k hk ↦ ?_
  rw [mem_filter, mem_range] at hm
  rw [mem_range] at hk
  obtain ⟨u, hu⟩ := heven
  obtain ⟨v, hv⟩ := hm.2
  have hN_odd : Odd (p + r - m) := ⟨u - v - 1, by omega⟩
  have hcast : (p : ℤ) - (k : ℤ) = ((p - k : ℕ) : ℤ) := by omega
  have hsub : p + r - m - (p - k) = r + k - m := by omega
  rw [hcast, intLinearEulerSum_natCast, ← hsub,
    linearEulerSum_odd_weight_huard (N := p + r - m) (p := p - k) (by omega) hN_odd
      (by omega) (by omega),
    hsub]

/-- Explicit closed-form evaluation of $2\zeta_{H^{(6, 5)}}(6)$ in terms of $\pi$ and odd zeta
values via `genHyperharmonicEulerSum_reflection` at $(p, q, r) = (6, 4, 6)$. -/
theorem two_mul_genHyperharmonicEulerSum_six_five_six :
    2 * genHyperharmonicEulerSum 6 5 6 =
      -1925 * (riemannZeta 11).re + (175 * Real.pi ^ 2 - 385) * (riemannZeta 9).re +
        (35 * Real.pi ^ 2 + 35 * Real.pi ^ 4 / 18) * (riemannZeta 7).re +
        (13 * Real.pi ^ 4 / 36 + 5 * Real.pi ^ 6 / 1134) * (riemannZeta 5).re -
        35 / 12 * (riemannZeta 5).re ^ 2 - 1 / 3 * (riemannZeta 3).re * (riemannZeta 5).re +
        Real.pi ^ 6 / 1134 * (riemannZeta 3).re + 31 * Real.pi ^ 8 / 680400 +
        Real.pi ^ 10 / 29160 + 1406 * Real.pi ^ 12 / 638512875 := by
  have h := genHyperharmonicEulerSum_reflection (p := 6) (q := 4) (r := 6) (by decide) (by decide)
  have hfilt : (range (4 + 1)).filter Odd = ({1, 3} : Finset ℕ) := by decide
  rw [hfilt] at h
  norm_num [sum_insert, sum_singleton, sum_range_succ, Nat.stirlingFirst, Nat.choose,
    Nat.factorial, intLinearEulerSum_six_five, intLinearEulerSum_five_six,
    intLinearEulerSum_six_three, intLinearEulerSum_five_four, intLinearEulerSum_four_five,
    intLinearEulerSum_three_six, riemannZeta_two_re, riemannZeta_four_re, riemannZeta_six_re,
    riemannZeta_twelve_re] at h ⊢
  linarith

/-- Disproof of the expression printed for $2\zeta_{H^{(6, 4 + 1)}}(6)$ in Section 1
(`main.tex` lines 275–285). -/
theorem two_mul_genHyperharmonicEulerSum_six_five_six_ne_paper_rhs :
    2 * genHyperharmonicEulerSum 6 5 6 ≠
      -1925 * (riemannZeta 11).re +
        (175 * Real.pi ^ 2 - 905 / 4 - 3937 * Real.pi ^ 8 / 544320) * (riemannZeta 9).re +
        (245 * Real.pi ^ 2 / 12 + 35 * Real.pi ^ 4 / 18 + 31 * Real.pi ^ 10 / 46656) *
          (riemannZeta 7).re +
        (Real.pi ^ 4 / 4 + 5 * Real.pi ^ 6 / 1134 + 31 * Real.pi ^ 12 / 6123600) *
          (riemannZeta 5).re -
        35 / 12 * (riemannZeta 5).re ^ 2 - 1 / 3 * (riemannZeta 3).re * (riemannZeta 5).re +
        Real.pi ^ 6 / 1134 * (riemannZeta 3).re + Real.pi ^ 10 / 29160 +
        1406 * Real.pi ^ 12 / 638512875 := by
  rw [two_mul_genHyperharmonicEulerSum_six_five_six]
  have hpi_lo : (3141 : ℝ) / 1000 < Real.pi := by linarith [pi_gt_d20_rat]
  have hpi_hi : Real.pi < (3142 : ℝ) / 1000 := by linarith [pi_lt_d20_rat]
  have hz5_lo : (1036 : ℝ) / 1000 < (riemannZeta 5).re := by linarith [riemannZeta_five_re_gt_d20]
  have hz5_hi : (riemannZeta 5).re < (1037 : ℝ) / 1000 := by linarith [riemannZeta_five_re_lt_d20]
  have hz7_lo : (1008 : ℝ) / 1000 < (riemannZeta 7).re := by linarith [riemannZeta_seven_re_gt_d20]
  have hz7_hi : (riemannZeta 7).re < (1009 : ℝ) / 1000 := by linarith [riemannZeta_seven_re_lt_d20]
  have hz9_lo : (1002 : ℝ) / 1000 < (riemannZeta 9).re := by linarith [riemannZeta_nine_re_gt_d20]
  have hz9_hi : (riemannZeta 9).re < (1003 : ℝ) / 1000 := by linarith [riemannZeta_nine_re_lt_d20]
  have hp2_hi : Real.pi ^ 2 ≤ ((3142 : ℝ) / 1000) ^ 2 :=
    pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 2
  have hp4_hi : Real.pi ^ 4 ≤ ((3142 : ℝ) / 1000) ^ 4 :=
    pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 4
  have hp8_hi : Real.pi ^ 8 ≤ ((3142 : ℝ) / 1000) ^ 8 :=
    pow_le_pow_left₀ Real.pi_pos.le hpi_hi.le 8
  have hp10_lo : ((3141 : ℝ) / 1000) ^ 10 ≤ Real.pi ^ 10 :=
    pow_le_pow_left₀ (by norm_num) hpi_lo.le 10
  have hp12_lo : ((3141 : ℝ) / 1000) ^ 12 ≤ Real.pi ^ 12 :=
    pow_le_pow_left₀ (by norm_num) hpi_lo.le 12
  have hm1 : Real.pi ^ 8 * (riemannZeta 9).re ≤ ((3142 : ℝ) / 1000) ^ 8 * (1003 / 1000) :=
    mul_le_mul hp8_hi hz9_hi.le (by positivity) (by positivity)
  have hm2 : Real.pi ^ 2 * (riemannZeta 7).re ≤ ((3142 : ℝ) / 1000) ^ 2 * (1009 / 1000) :=
    mul_le_mul hp2_hi hz7_hi.le (by positivity) (by positivity)
  have hm3 : ((3141 : ℝ) / 1000) ^ 10 * (1008 / 1000) ≤ Real.pi ^ 10 * (riemannZeta 7).re :=
    mul_le_mul hp10_lo hz7_lo.le (by norm_num) (by positivity)
  have hm4 : Real.pi ^ 4 * (riemannZeta 5).re ≤ ((3142 : ℝ) / 1000) ^ 4 * (1037 / 1000) :=
    mul_le_mul hp4_hi hz5_hi.le (by positivity) (by positivity)
  have hm5 : ((3141 : ℝ) / 1000) ^ 12 * (1036 / 1000) ≤ Real.pi ^ 12 * (riemannZeta 5).re :=
    mul_le_mul hp12_lo hz5_lo.le (by norm_num) (by positivity)
  norm_num at hp8_hi hm1 hm2 hm3 hm4 hm5
  intro heq
  linarith

end Papers.arxiv_2006_00620
