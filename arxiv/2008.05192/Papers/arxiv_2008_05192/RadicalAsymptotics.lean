module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Rosenfeld, "Lower-bounds on the
   growth of power-free languages over large alphabets", arXiv:2008.05192 (v1),
   https://arxiv.org/abs/2008.05192. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.FractionalPower
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quadratic Radical Bounds, Taylor Asymptotics, and Growth-Rate Counterexamples

This module formalizes the quadratic radical bounds, Taylor-profile expansion, large-alphabet
asymptotics, and a counterexample to an un-strictified growth-rate lemma from Matthieu Rosenfeld,
*"Lower-bounds on the growth of power-free languages over large alphabets"* (`arXiv:2008.05192v1`),
under standard Lean axioms:

1. **Quadratic radical roots and Taylor profile**:
   `firstRadicalBound`, `secondRadicalBound`, the shift identity
   `secondRadicalBound_eq_firstRadicalBound_succ`, and the rescaled profile `taylorProfile`.
2. **Exact quadratic root and largest-solution properties**:
   Under `2 ≤ n` and `(n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)` (and even under
   `(n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ) + 1` for `secondRadicalBound`), proofs that
   the radical bounds exceed `1`, solve the corresponding quadratic step-ratio equations, and
   characterize the greatest real solutions via `IsGreatest`.
3. **Small-parameter benchmark evaluations**:
   Exact radical values and threshold checks at `(k, n) = (6, 2)`, `(5, 2)`, and `(7, 3)`.
4. **Taylor expansion at `0` and $O(1 / k^2)$ asymptotics**:
   Algebraic conjugate expansion `taylorProfile_isBigO_cube` at `0`, yielding
   `firstRadicalBound_sub_isBigO` and `secondRadicalBound_sub_isBigO` along `Filter.atTop`.
5. **Growth-rate disproof for the un-strictified second lower bound**:
   Combining `Language.powerFreeGrowthRate_le_sub` with `1 / k → 0` disproves the literal
   `α(k, n / (n - 1)) ≥ k + 2 - n - (n - 1) / k + O(1 / k^2)` claim for all `n ≥ 2`
   (`not_powerFreeGrowthRate_ge_add_two`) and specifically at `n = 3`
   (`not_powerFreeGrowthRate_ge_add_two_three`).

## Main declarations

- `Papers.arxiv_2008_05192.firstRadicalBound`,
  `Papers.arxiv_2008_05192.secondRadicalBound`,
  `Papers.arxiv_2008_05192.secondRadicalBound_eq_firstRadicalBound_succ`,
  `Papers.arxiv_2008_05192.taylorProfile`.
- `Papers.arxiv_2008_05192.lt_of_radical_threshold`,
  `Papers.arxiv_2008_05192.radicand_firstRadicalBound_pos`,
  `Papers.arxiv_2008_05192.one_lt_firstRadicalBound`,
  `Papers.arxiv_2008_05192.firstRadicalBound_quad_eq`,
  `Papers.arxiv_2008_05192.firstRadicalBound_quad_le`,
  `Papers.arxiv_2008_05192.isGreatest_quad_firstRadicalBound`,
  `Papers.arxiv_2008_05192.firstRadicalBound_eq_mul_taylorProfile`.
- `Papers.arxiv_2008_05192.one_lt_secondRadicalBound`,
  `Papers.arxiv_2008_05192.secondRadicalBound_quad_eq`,
  `Papers.arxiv_2008_05192.secondRadicalBound_quad_le`,
  `Papers.arxiv_2008_05192.isGreatest_quad_secondRadicalBound`.
- `Papers.arxiv_2008_05192.taylorProfile_isBigO_cube`,
  `Papers.arxiv_2008_05192.firstRadicalBound_sub_isBigO`,
  `Papers.arxiv_2008_05192.secondRadicalBound_sub_isBigO`.
- `Papers.arxiv_2008_05192.not_powerFreeGrowthRate_ge_add_two`,
  `Papers.arxiv_2008_05192.not_powerFreeGrowthRate_ge_add_two_three`.

## Source correspondence

Corresponds to the quadratic root analysis, Taylor asymptotic expansion, and large-alphabet
conclusions in `main.tex` (`arXiv:2008.05192v1`, Section 2 "The lower bounds" — eq. `(8)`, Lemma 2,
and Lemma 4 — and Section 3 "Conclusion").

## Formalization notes

In Subsection 2.2 ("The second lower bound") of `main.tex` (`arXiv:2008.05192v1`, lines 220–223),
Lemma 4 (unlabelled in TeX) omits both the superscript `^+` on `n / (n - 1)` and the standing
hypothesis `2 ≤ n` from Theorem 1, stating `α(k, n / (n - 1)) ≥ k + 2 - n - (n - 1) / k +
O(1 / k^2)` instead of `α(k, (n / (n - 1))^+)`. Theorems `not_powerFreeGrowthRate_ge_add_two` and
`not_powerFreeGrowthRate_ge_add_two_three` establish that the literal un-strictified inequality
fails for every integer `n ≥ 2`, including `n = 3`. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2008_05192

open Filter
open scoped Topology

/-! ### 1. Quadratic Radical Roots and Taylor Profile Function -/

section Definitions

/-- Largest real solution of the step-ratio quadratic inequality `k - (n - 1) * x / (x - 1) ≥ x`
for `(n / (n - 1))`-free words over a `k`-letter alphabet. -/
noncomputable def firstRadicalBound (k n : ℕ) : ℝ :=
  ((k : ℝ) + 2 - (n : ℝ) + Real.sqrt (4 + ((k : ℝ) - (n : ℝ)) ^ 2 - 4 * (n : ℝ))) / 2

/-- Unfolding identity for `firstRadicalBound`. -/
lemma firstRadicalBound_def (k n : ℕ) :
    firstRadicalBound k n =
      ((k : ℝ) + 2 - (n : ℝ) + Real.sqrt (4 + ((k : ℝ) - (n : ℝ)) ^ 2 - 4 * (n : ℝ))) / 2 :=
  rfl

/-- Largest real solution of the step-ratio quadratic inequality
`k + 1 - (n - 1) * x / (x - 1) ≥ x` for `(n / (n - 1))^+`-free words over a `k`-letter
alphabet. -/
noncomputable def secondRadicalBound (k n : ℕ) : ℝ :=
  ((k : ℝ) + 3 - (n : ℝ) +
    Real.sqrt (5 + 2 * (k : ℝ) + (k : ℝ) ^ 2 - 2 * (3 + (k : ℝ)) * (n : ℝ) + (n : ℝ) ^ 2)) / 2

/-- Unfolding identity for `secondRadicalBound`. -/
lemma secondRadicalBound_def (k n : ℕ) :
    secondRadicalBound k n =
      ((k : ℝ) + 3 - (n : ℝ) +
        Real.sqrt (5 + 2 * (k : ℝ) + (k : ℝ) ^ 2 - 2 * (3 + (k : ℝ)) * (n : ℝ) +
          (n : ℝ) ^ 2)) / 2 :=
  rfl

/-- Shifting the alphabet size by `1` identifies `secondRadicalBound k n` with
`firstRadicalBound (k + 1) n`. -/
@[simp] theorem secondRadicalBound_eq_firstRadicalBound_succ (k n : ℕ) :
    secondRadicalBound k n = firstRadicalBound (k + 1) n := by
  simp only [secondRadicalBound_def, firstRadicalBound_def, Nat.cast_add, Nat.cast_one]
  have hrad :
      5 + 2 * (k : ℝ) + (k : ℝ) ^ 2 - 2 * (3 + (k : ℝ)) * (n : ℝ) + (n : ℝ) ^ 2 =
        4 + ((k : ℝ) + 1 - (n : ℝ)) ^ 2 - 4 * (n : ℝ) := by
    ring
  rw [hrad]
  ring

/-- Normalized Taylor-profile function `f_n(y)` satisfying
`firstRadicalBound k n = k * taylorProfile n (1 / k)` for `k > 0`. -/
noncomputable def taylorProfile (n : ℕ) (y : ℝ) : ℝ :=
  (1 + 2 * y - (n : ℝ) * y +
    Real.sqrt (4 * y ^ 2 + (1 - (n : ℝ) * y) ^ 2 - 4 * (n : ℝ) * y ^ 2)) / 2

/-- Unfolding identity for `taylorProfile`. -/
lemma taylorProfile_def (n : ℕ) (y : ℝ) :
    taylorProfile n y =
      (1 + 2 * y - (n : ℝ) * y +
        Real.sqrt (4 * y ^ 2 + (1 - (n : ℝ) * y) ^ 2 - 4 * (n : ℝ) * y ^ 2)) / 2 :=
  rfl

/-- Evaluation of `taylorProfile` at `0`: `taylorProfile n 0 = 1`. -/
@[simp] theorem taylorProfile_zero (n : ℕ) : taylorProfile n 0 = 1 := by
  simp only [taylorProfile_def]
  norm_num

/-- Rescaling identity expressing `firstRadicalBound k n` in terms of `taylorProfile n (1 / k)` for
positive alphabet size `k`. -/
theorem firstRadicalBound_eq_mul_taylorProfile {k n : ℕ} (hk : 0 < k) :
    firstRadicalBound k n = (k : ℝ) * taylorProfile n (1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  let y : ℝ := 1 / (k : ℝ)
  rw [firstRadicalBound_def, taylorProfile_def]
  have hlin : (k : ℝ) * (1 + 2 * y - (n : ℝ) * y) = (k : ℝ) + 2 - (n : ℝ) := by
    dsimp only [y]; field_simp
  have hsqrt :
      (k : ℝ) * Real.sqrt (4 * y ^ 2 + (1 - (n : ℝ) * y) ^ 2 - 4 * (n : ℝ) * y ^ 2) =
        Real.sqrt (4 + ((k : ℝ) - (n : ℝ)) ^ 2 - 4 * (n : ℝ)) := by
    conv_lhs => rw [← Real.sqrt_sq hk_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; dsimp only [y]; field_simp
  calc
    ((k : ℝ) + 2 - (n : ℝ) + Real.sqrt (4 + ((k : ℝ) - (n : ℝ)) ^ 2 - 4 * (n : ℝ))) / 2
        = ((k : ℝ) * (1 + 2 * y - (n : ℝ) * y) +
            (k : ℝ) * Real.sqrt
              (4 * y ^ 2 + (1 - (n : ℝ) * y) ^ 2 - 4 * (n : ℝ) * y ^ 2)) / 2 := by
          rw [hlin, hsqrt]
    _ = (k : ℝ) * ((1 + 2 * y - (n : ℝ) * y +
          Real.sqrt (4 * y ^ 2 + (1 - (n : ℝ) * y) ^ 2 - 4 * (n : ℝ) * y ^ 2)) / 2) := by
          ring

/-- Rescaling identity expressing `secondRadicalBound k n` in terms of
`taylorProfile n (1 / (k + 1))`. -/
theorem secondRadicalBound_eq_mul_taylorProfile (k n : ℕ) :
    secondRadicalBound k n = ((k : ℝ) + 1) * taylorProfile n (1 / ((k : ℝ) + 1)) := by
  rw [secondRadicalBound_eq_firstRadicalBound_succ,
    firstRadicalBound_eq_mul_taylorProfile (Nat.succ_pos k), Nat.cast_succ]

end Definitions

/-! ### 2. Thresholds, Quadratic Roots, and Largest-Solution Characterization -/

section RadicalRoots

/-- The radical threshold `(n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)` implies `n < k`. -/
theorem lt_of_radical_threshold {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) : n < k := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
  have hlt : (n : ℝ) < (k : ℝ) := by linarith
  exact Nat.cast_lt.mp hlt

/-- Under the radical threshold `(n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)`, the radicand
of `firstRadicalBound k n` is at least `8`. -/
theorem eight_le_radicand_firstRadicalBound {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) :
    8 ≤ 4 + ((k : ℝ) - (n : ℝ)) ^ 2 - 4 * (n : ℝ) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub : 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ) - (n : ℝ) := by linarith
  have hsq : (2 * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ ((k : ℝ) - (n : ℝ)) ^ 2 := by
    nlinarith [Real.sqrt_nonneg ((n : ℝ) + 1)]
  have hsq_eq : (2 * Real.sqrt ((n : ℝ) + 1)) ^ 2 = 4 * ((n : ℝ) + 1) := by
    calc
      (2 * Real.sqrt ((n : ℝ) + 1)) ^ 2 = 4 * (Real.sqrt ((n : ℝ) + 1)) ^ 2 := by ring
      _ = 4 * ((n : ℝ) + 1) := by rw [Real.sq_sqrt (by linarith)]
  linarith

/-- Under `2 ≤ n` and `(n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)`, the radicand of
`firstRadicalBound k n` is strictly positive. -/
theorem radicand_firstRadicalBound_pos {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) :
    0 < 4 + ((k : ℝ) - (n : ℝ)) ^ 2 - 4 * (n : ℝ) := by
  linarith [eight_le_radicand_firstRadicalBound hn hk]

/-- Under `2 ≤ n` and `(n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)`, we have
`1 < firstRadicalBound k n`. -/
theorem one_lt_firstRadicalBound {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) : 1 < firstRadicalBound k n := by
  have hkn : (n : ℝ) < (k : ℝ) := Nat.cast_lt.mpr (lt_of_radical_threshold hn hk)
  have hrad : 0 < 4 + ((k : ℝ) - (n : ℝ)) ^ 2 - 4 * (n : ℝ) :=
    radicand_firstRadicalBound_pos hn hk
  have hsqrt : 0 < Real.sqrt (4 + ((k : ℝ) - (n : ℝ)) ^ 2 - 4 * (n : ℝ)) :=
    Real.sqrt_pos.mpr hrad
  rw [firstRadicalBound_def]
  linarith

/-- Positivity of `firstRadicalBound k n` above the radical threshold. -/
theorem firstRadicalBound_pos {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) : 0 < firstRadicalBound k n :=
  zero_lt_one.trans (one_lt_firstRadicalBound hn hk)

/-- Exact quadratic equation solved by `x = firstRadicalBound k n`:
`k - (n - 1) * (x / (x - 1)) = x`. -/
theorem firstRadicalBound_quad_eq {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) :
    (k : ℝ) - ((n : ℝ) - 1) * (firstRadicalBound k n / (firstRadicalBound k n - 1)) =
      firstRadicalBound k n := by
  have hx1 : firstRadicalBound k n - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_firstRadicalBound hn hk).ne'
  have hrad_nonneg : 0 ≤ 4 + ((k : ℝ) - (n : ℝ)) ^ 2 - 4 * (n : ℝ) :=
    (radicand_firstRadicalBound_pos hn hk).le
  set s : ℝ := Real.sqrt (4 + ((k : ℝ) - (n : ℝ)) ^ 2 - 4 * (n : ℝ))
  have hs_sq : s ^ 2 = 4 + ((k : ℝ) - (n : ℝ)) ^ 2 - 4 * (n : ℝ) := Real.sq_sqrt hrad_nonneg
  have hx_eq : firstRadicalBound k n = ((k : ℝ) + 2 - (n : ℝ) + s) / 2 :=
    firstRadicalBound_def k n
  have hquad :
      firstRadicalBound k n ^ 2 - ((k : ℝ) + 2 - (n : ℝ)) * firstRadicalBound k n + (k : ℝ) =
        0 := by
    rw [hx_eq]
    calc
      (((k : ℝ) + 2 - (n : ℝ) + s) / 2) ^ 2 -
          ((k : ℝ) + 2 - (n : ℝ)) * (((k : ℝ) + 2 - (n : ℝ) + s) / 2) + (k : ℝ)
          = (s ^ 2 - (4 + ((k : ℝ) - (n : ℝ)) ^ 2 - 4 * (n : ℝ))) / 4 := by ring
      _ = 0 := by rw [hs_sq, sub_self, zero_div]
  field_simp
  linarith

/-- Quadratic step-ratio inequality `x ≤ k - (n - 1) * (x / (x - 1))` satisfied by
`x = firstRadicalBound k n`. -/
theorem firstRadicalBound_quad_le {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) :
    firstRadicalBound k n ≤
      (k : ℝ) - ((n : ℝ) - 1) * (firstRadicalBound k n / (firstRadicalBound k n - 1)) :=
  (firstRadicalBound_quad_eq hn hk).ge

/-- Strict window-distinctness ceiling `firstRadicalBound k n < k + 1 - n` above the radical
threshold for `2 ≤ n`. -/
theorem firstRadicalBound_lt_add_one_sub {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) :
    firstRadicalBound k n < (k : ℝ) + 1 - (n : ℝ) := by
  have hx1 : 1 < firstRadicalBound k n := one_lt_firstRadicalBound hn hk
  have hx1_pos : 0 < firstRadicalBound k n - 1 := sub_pos.mpr hx1
  have hfrac : 1 < firstRadicalBound k n / (firstRadicalBound k n - 1) :=
    (one_lt_div hx1_pos).mpr (by linarith)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmul : (n : ℝ) - 1 < ((n : ℝ) - 1) * (firstRadicalBound k n / (firstRadicalBound k n - 1)) :=
    lt_mul_of_one_lt_right hn1 hfrac
  linarith [firstRadicalBound_quad_eq hn hk]

/-- Upper bound `firstRadicalBound k n < k - 1` used for length-two word counts (`C_2 ≥ x C_1`). -/
theorem firstRadicalBound_lt_sub_one {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) :
    firstRadicalBound k n < (k : ℝ) - 1 := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [firstRadicalBound_lt_add_one_sub hn hk]

/-- Largest-solution characterization of `firstRadicalBound k n`: it is the greatest real `x > 1`
satisfying `x ≤ k - (n - 1) * (x / (x - 1))`. -/
theorem isGreatest_quad_firstRadicalBound {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) :
    IsGreatest {x : ℝ | 1 < x ∧ x ≤ (k : ℝ) - ((n : ℝ) - 1) * (x / (x - 1))}
      (firstRadicalBound k n) := by
  refine ⟨⟨one_lt_firstRadicalBound hn hk, firstRadicalBound_quad_le hn hk⟩, ?_⟩
  rintro x ⟨hx1, hxle⟩
  have hx_pos : 0 < x - 1 := sub_pos.mpr hx1
  have hmul :
      x * (x - 1) ≤ ((k : ℝ) - ((n : ℝ) - 1) * (x / (x - 1))) * (x - 1) :=
    mul_le_mul_of_nonneg_right hxle hx_pos.le
  have hclear : x * (x - 1) ≤ (k : ℝ) * (x - 1) - ((n : ℝ) - 1) * x := by
    have hdiv : ((n : ℝ) - 1) * (x / (x - 1)) * (x - 1) = ((n : ℝ) - 1) * x := by
      rw [mul_assoc, div_mul_cancel₀ _ hx_pos.ne']
    linarith [mul_sub_right_distrib (k : ℝ) (((n : ℝ) - 1) * (x / (x - 1))) (x - 1)]
  have hquad : x ^ 2 - ((k : ℝ) + 2 - (n : ℝ)) * x + (k : ℝ) ≤ 0 := by linarith
  have hrad_nonneg : 0 ≤ 4 + ((k : ℝ) - (n : ℝ)) ^ 2 - 4 * (n : ℝ) :=
    (radicand_firstRadicalBound_pos hn hk).le
  have hsq_le :
      (2 * x - ((k : ℝ) + 2 - (n : ℝ))) ^ 2 ≤
        (Real.sqrt (4 + ((k : ℝ) - (n : ℝ)) ^ 2 - 4 * (n : ℝ))) ^ 2 := by
    rw [Real.sq_sqrt hrad_nonneg]
    linarith
  have habs :
      |2 * x - ((k : ℝ) + 2 - (n : ℝ))| ≤
        Real.sqrt (4 + ((k : ℝ) - (n : ℝ)) ^ 2 - 4 * (n : ℝ)) := by
    simpa only [abs_of_nonneg (Real.sqrt_nonneg _)] using sq_le_sq.mp hsq_le
  have hlin :
      2 * x - ((k : ℝ) + 2 - (n : ℝ)) ≤
        Real.sqrt (4 + ((k : ℝ) - (n : ℝ)) ^ 2 - 4 * (n : ℝ)) :=
    (le_abs_self _).trans habs
  rw [firstRadicalBound_def]
  linarith

/-- Under `2 ≤ n` and `(n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)`, the radicand of
`secondRadicalBound k n` is strictly positive. -/
theorem radicand_secondRadicalBound_pos {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) :
    0 < 5 + 2 * (k : ℝ) + (k : ℝ) ^ 2 - 2 * (3 + (k : ℝ)) * (n : ℝ) + (n : ℝ) ^ 2 := by
  have hk' : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hpos := radicand_firstRadicalBound_pos hn hk'
  have hcast :
      5 + 2 * (k : ℝ) + (k : ℝ) ^ 2 - 2 * (3 + (k : ℝ)) * (n : ℝ) + (n : ℝ) ^ 2 =
        4 + (((k + 1 : ℕ) : ℝ) - (n : ℝ)) ^ 2 - 4 * (n : ℝ) := by
    push_cast
    ring
  linarith

/-- Under `2 ≤ n` and `(n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ) + 1`, we have
`1 < secondRadicalBound k n`. -/
theorem one_lt_secondRadicalBound_of_succ_le {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ) + 1) : 1 < secondRadicalBound k n := by
  have hk' : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hk
  rw [secondRadicalBound_eq_firstRadicalBound_succ]
  exact one_lt_firstRadicalBound hn hk'

/-- Under `2 ≤ n` and `(n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)`, we have
`1 < secondRadicalBound k n`. -/
theorem one_lt_secondRadicalBound {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) : 1 < secondRadicalBound k n :=
  one_lt_secondRadicalBound_of_succ_le hn (hk.trans (le_add_of_nonneg_right zero_le_one))

/-- Exact quadratic equation solved by `x = secondRadicalBound k n` under the sharper threshold
`(n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ) + 1`. -/
theorem secondRadicalBound_quad_eq_of_succ_le {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ) + 1) :
    (k : ℝ) + 1 - ((n : ℝ) - 1) * (secondRadicalBound k n / (secondRadicalBound k n - 1)) =
      secondRadicalBound k n := by
  have hk' : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hk
  rw [secondRadicalBound_eq_firstRadicalBound_succ]
  simpa only [Nat.cast_add, Nat.cast_one] using firstRadicalBound_quad_eq hn hk'

/-- Exact quadratic equation solved by `x = secondRadicalBound k n`:
`k + 1 - (n - 1) * (x / (x - 1)) = x`. -/
theorem secondRadicalBound_quad_eq {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) :
    (k : ℝ) + 1 - ((n : ℝ) - 1) * (secondRadicalBound k n / (secondRadicalBound k n - 1)) =
      secondRadicalBound k n :=
  secondRadicalBound_quad_eq_of_succ_le hn (hk.trans (le_add_of_nonneg_right zero_le_one))

/-- Quadratic step-ratio inequality `x ≤ k + 1 - (n - 1) * (x / (x - 1))` for
`x = secondRadicalBound k n` under `(n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ) + 1`. -/
theorem secondRadicalBound_quad_le_of_succ_le {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ) + 1) :
    secondRadicalBound k n ≤
      (k : ℝ) + 1 - ((n : ℝ) - 1) * (secondRadicalBound k n / (secondRadicalBound k n - 1)) :=
  (secondRadicalBound_quad_eq_of_succ_le hn hk).ge

/-- Quadratic step-ratio inequality `x ≤ k + 1 - (n - 1) * (x / (x - 1))` for
`x = secondRadicalBound k n`. -/
theorem secondRadicalBound_quad_le {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) :
    secondRadicalBound k n ≤
      (k : ℝ) + 1 - ((n : ℝ) - 1) * (secondRadicalBound k n / (secondRadicalBound k n - 1)) :=
  (secondRadicalBound_quad_eq hn hk).ge

/-- Strict upper bound `secondRadicalBound k n < k + 2 - n` under the sharper threshold
`(n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ) + 1`. -/
theorem secondRadicalBound_lt_add_two_sub_of_succ_le {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ) + 1) :
    secondRadicalBound k n < (k : ℝ) + 2 - (n : ℝ) := by
  have hk' : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hk
  rw [secondRadicalBound_eq_firstRadicalBound_succ]
  have h := firstRadicalBound_lt_add_one_sub hn hk'
  push_cast at h
  linarith

/-- Strict upper bound `secondRadicalBound k n < k + 2 - n`. -/
theorem secondRadicalBound_lt_add_two_sub {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) :
    secondRadicalBound k n < (k : ℝ) + 2 - (n : ℝ) :=
  secondRadicalBound_lt_add_two_sub_of_succ_le hn
    (hk.trans (le_add_of_nonneg_right zero_le_one))

/-- Largest-solution characterization of `secondRadicalBound k n` under the sharper threshold
`(n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ) + 1`. -/
theorem isGreatest_quad_secondRadicalBound_of_succ_le {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ) + 1) :
    IsGreatest {x : ℝ | 1 < x ∧ x ≤ (k : ℝ) + 1 - ((n : ℝ) - 1) * (x / (x - 1))}
      (secondRadicalBound k n) := by
  have hk' : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hk
  rw [secondRadicalBound_eq_firstRadicalBound_succ]
  simpa only [Nat.cast_add, Nat.cast_one] using isGreatest_quad_firstRadicalBound hn hk'

/-- Largest-solution characterization of `secondRadicalBound k n`: it is the greatest real `x > 1`
satisfying `x ≤ k + 1 - (n - 1) * (x / (x - 1))`. -/
theorem isGreatest_quad_secondRadicalBound {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) :
    IsGreatest {x : ℝ | 1 < x ∧ x ≤ (k : ℝ) + 1 - ((n : ℝ) - 1) * (x / (x - 1))}
      (secondRadicalBound k n) :=
  isGreatest_quad_secondRadicalBound_of_succ_le hn
    (hk.trans (le_add_of_nonneg_right zero_le_one))

end RadicalRoots

/-! ### 3. Benchmark Evaluations at Small Parameters -/

section Benchmarks

/-- Benchmark evaluation: `firstRadicalBound 6 2 = 3 + Real.sqrt 3`. -/
theorem firstRadicalBound_six_two : firstRadicalBound 6 2 = 3 + Real.sqrt 3 := by
  rw [firstRadicalBound_def]
  have h12 : Real.sqrt (4 + ((6 : ℝ) - 2) ^ 2 - 4 * 2) = 2 * Real.sqrt 3 := by
    rw [show 4 + ((6 : ℝ) - 2) ^ 2 - 4 * 2 = 2 ^ 2 * 3 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [Nat.cast_ofNat, Nat.cast_ofNat, h12]
  ring

/-- Benchmark evaluation: `secondRadicalBound 5 2 = 3 + Real.sqrt 3`. -/
theorem secondRadicalBound_five_two : secondRadicalBound 5 2 = 3 + Real.sqrt 3 := by
  rw [secondRadicalBound_eq_firstRadicalBound_succ]
  exact firstRadicalBound_six_two

/-- Sharp threshold check at `(k, n) = (6, 2)`: `2 + 2 * Real.sqrt 3 ≤ 6`. -/
theorem radical_threshold_six_two :
    ((2 : ℕ) : ℝ) + 2 * Real.sqrt (((2 : ℕ) : ℝ) + 1) ≤ ((6 : ℕ) : ℝ) := by
  have hsqrt : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  norm_num
  linarith

/-- Sharpness witness for the shifted threshold: `(5, 2)` satisfies
`2 + 2 * Real.sqrt 3 ≤ 5 + 1` even though `5 < 2 + 2 * Real.sqrt 3`, so `secondRadicalBound 5 2`
solves the `k = 5, n = 2` quadratic equation. -/
theorem secondRadicalBound_five_two_quad_eq :
    (5 : ℝ) + 1 - ((2 : ℝ) - 1) * (secondRadicalBound 5 2 / (secondRadicalBound 5 2 - 1)) =
      secondRadicalBound 5 2 := by
  have hk : ((2 : ℕ) : ℝ) + 2 * Real.sqrt (((2 : ℕ) : ℝ) + 1) ≤ ((5 : ℕ) : ℝ) + 1 := by
    simpa only [Nat.cast_ofNat, show (5 : ℝ) + 1 = 6 by norm_num] using radical_threshold_six_two
  simpa only [Nat.cast_ofNat] using secondRadicalBound_quad_eq_of_succ_le (by omega : 2 ≤ 2) hk

/-- Sharp equality threshold at `(k, n) = (7, 3)`: `3 + 2 * Real.sqrt (3 + 1) = 7`. -/
theorem radical_threshold_seven_three :
    ((3 : ℕ) : ℝ) + 2 * Real.sqrt (((3 : ℕ) : ℝ) + 1) ≤ ((7 : ℕ) : ℝ) := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  norm_num [h4]

/-- Benchmark evaluation at the equality threshold `(k, n) = (7, 3)`:
`firstRadicalBound 7 3 = 3 + Real.sqrt 2`. -/
theorem firstRadicalBound_seven_three : firstRadicalBound 7 3 = 3 + Real.sqrt 2 := by
  rw [firstRadicalBound_def]
  have h8 : Real.sqrt (4 + ((7 : ℝ) - 3) ^ 2 - 4 * 3) = 2 * Real.sqrt 2 := by
    rw [show 4 + ((7 : ℝ) - 3) ^ 2 - 4 * 3 = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [Nat.cast_ofNat, Nat.cast_ofNat, h8]
  ring

end Benchmarks

/-! ### 4. Taylor Expansion at Zero and $O(1 / k^2)$ Asymptotics -/

section Asymptotics

private lemma tendsto_one_div_nat_atTop_nhds_zero :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def] using
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_one_div_nat_sq_atTop_nhds_zero :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 0) := by
  simpa only [one_div, inv_pow, zero_pow (by decide : 2 ≠ 0)] using
    tendsto_one_div_nat_atTop_nhds_zero.pow 2

private lemma taylorProfile_radicand_sub_sq (n : ℕ) (y : ℝ) :
    (4 * y ^ 2 + (1 - (n : ℝ) * y) ^ 2 - 4 * (n : ℝ) * y ^ 2) -
        (1 - (n : ℝ) * y + 2 * (1 - (n : ℝ)) * y ^ 2) ^ 2 =
      4 * (1 - (n : ℝ)) * y ^ 3 * ((n : ℝ) - (1 - (n : ℝ)) * y) := by
  ring

/-- Taylor expansion of `taylorProfile n` around `0` to order `y ^ 2`:
`taylorProfile n y = 1 + (1 - n) * y + (1 - n) * y ^ 2 + O(y ^ 3)` as `y → 0`. -/
theorem taylorProfile_isBigO_cube (n : ℕ) :
    (fun y : ℝ ↦ taylorProfile n y - (1 + (1 - (n : ℝ)) * y + (1 - (n : ℝ)) * y ^ 2))
      =O[nhds (0 : ℝ)] (fun y : ℝ ↦ y ^ 3) := by
  let R : ℝ → ℝ := fun y ↦ 4 * y ^ 2 + (1 - (n : ℝ) * y) ^ 2 - 4 * (n : ℝ) * y ^ 2
  let B : ℝ → ℝ := fun y ↦ 1 - (n : ℝ) * y + 2 * (1 - (n : ℝ)) * y ^ 2
  have hR_cont : ContinuousAt R 0 := by fun_prop
  have hB_cont : ContinuousAt B 0 := by fun_prop
  have hR0 : R 0 = 1 := by simp only [R]; norm_num
  have hB0 : B 0 = 1 := by simp only [B]; norm_num
  have hR_ev : ∀ᶠ y : ℝ in nhds (0 : ℝ), (1 / 4 : ℝ) < R y :=
    hR_cont.tendsto.eventually (Ioi_mem_nhds (by linarith [hR0]))
  have hB_ev : ∀ᶠ y : ℝ in nhds (0 : ℝ), (1 / 2 : ℝ) < B y :=
    hB_cont.tendsto.eventually (Ioi_mem_nhds (by linarith [hB0]))
  have hy_ev : ∀ᶠ y : ℝ in nhds (0 : ℝ), |y| < 1 :=
    (continuous_abs.continuousAt.tendsto).eventually
      (Iio_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
  let C : ℝ := 4 * |1 - (n : ℝ)| * ((n : ℝ) + |1 - (n : ℝ)|)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hR_ev, hB_ev, hy_ev] with y hR hB hy
  have hR_pos : 0 < R y := by linarith
  have hdenom_ge : 1 ≤ 2 * (Real.sqrt (R y) + B y) := by
    linarith [Real.sqrt_nonneg (R y)]
  have hdenom_pos : 0 < 2 * (Real.sqrt (R y) + B y) := by linarith
  have hconj :
      (Real.sqrt (R y) - B y) * (Real.sqrt (R y) + B y) = R y - (B y) ^ 2 := by
    calc
      (Real.sqrt (R y) - B y) * (Real.sqrt (R y) + B y)
          = (Real.sqrt (R y)) ^ 2 - (B y) ^ 2 := by ring
      _ = R y - (B y) ^ 2 := by rw [Real.sq_sqrt hR_pos.le]
  have hdiff :
      taylorProfile n y - (1 + (1 - (n : ℝ)) * y + (1 - (n : ℝ)) * y ^ 2) =
        (4 * (1 - (n : ℝ)) * ((n : ℝ) - (1 - (n : ℝ)) * y)) * y ^ 3 /
          (2 * (Real.sqrt (R y) + B y)) := by
    have hsplit :
        taylorProfile n y - (1 + (1 - (n : ℝ)) * y + (1 - (n : ℝ)) * y ^ 2) =
          (Real.sqrt (R y) - B y) / 2 := by
      rw [taylorProfile_def]
      dsimp only [R, B]
      ring
    rw [hsplit]
    have hsum_ne : Real.sqrt (R y) + B y ≠ 0 := by linarith [Real.sqrt_nonneg (R y)]
    calc
      (Real.sqrt (R y) - B y) / 2
          = ((Real.sqrt (R y) - B y) * (Real.sqrt (R y) + B y)) /
              (2 * (Real.sqrt (R y) + B y)) := by
            field_simp
      _ = (R y - (B y) ^ 2) / (2 * (Real.sqrt (R y) + B y)) := by rw [hconj]
      _ = (4 * (1 - (n : ℝ)) * ((n : ℝ) - (1 - (n : ℝ)) * y)) * y ^ 3 /
            (2 * (Real.sqrt (R y) + B y)) := by
            rw [taylorProfile_radicand_sub_sq]
            ring
  have hlin_bound : |(n : ℝ) - (1 - (n : ℝ)) * y| ≤ (n : ℝ) + |1 - (n : ℝ)| := by
    calc
      |(n : ℝ) - (1 - (n : ℝ)) * y| ≤ |(n : ℝ)| + |(1 - (n : ℝ)) * y| := abs_sub _ _
      _ = (n : ℝ) + |1 - (n : ℝ)| * |y| := by
            rw [abs_of_nonneg (Nat.cast_nonneg n), abs_mul]
      _ ≤ (n : ℝ) + |1 - (n : ℝ)| * 1 := by gcongr
      _ = (n : ℝ) + |1 - (n : ℝ)| := by rw [mul_one]
  have hcoeff_bound : |4 * (1 - (n : ℝ)) * ((n : ℝ) - (1 - (n : ℝ)) * y)| ≤ C := by
    calc
      |4 * (1 - (n : ℝ)) * ((n : ℝ) - (1 - (n : ℝ)) * y)|
          = 4 * |1 - (n : ℝ)| * |(n : ℝ) - (1 - (n : ℝ)) * y| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4)]
      _ ≤ 4 * |1 - (n : ℝ)| * ((n : ℝ) + |1 - (n : ℝ)|) := by
            gcongr
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_pos hdenom_pos]
  calc
    |4 * (1 - (n : ℝ)) * ((n : ℝ) - (1 - (n : ℝ)) * y)| * |y ^ 3| /
          (2 * (Real.sqrt (R y) + B y))
        ≤ C * |y ^ 3| / 1 := by
          exact div_le_div₀ (mul_nonneg (by positivity) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hcoeff_bound (abs_nonneg _)) zero_lt_one hdenom_ge
    _ = C * |y ^ 3| := div_one _

/-- Asymptotic expansion of `firstRadicalBound k n`:
`firstRadicalBound k n = k + 1 - n - (n - 1) / k + O(1 / k ^ 2)` as `k → ∞`. -/
theorem firstRadicalBound_sub_isBigO (n : ℕ) :
    (fun k : ℕ ↦ firstRadicalBound k n - ((k : ℝ) + 1 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ)))
      =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
  have hcomp :
      (fun k : ℕ ↦ taylorProfile n (1 / (k : ℝ)) -
          (1 + (1 - (n : ℝ)) * (1 / (k : ℝ)) + (1 - (n : ℝ)) * (1 / (k : ℝ)) ^ 2))
        =O[atTop] (fun k : ℕ ↦ (1 / (k : ℝ)) ^ 3) :=
    (taylorProfile_isBigO_cube n).comp_tendsto tendsto_one_div_nat_atTop_nhds_zero
  have hmul := (Asymptotics.isBigO_refl (fun k : ℕ ↦ (k : ℝ)) atTop).mul hcomp
  refine hmul.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [firstRadicalBound_eq_mul_taylorProfile hk]
    field_simp
    ring
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp

/-- Asymptotic expansion of `secondRadicalBound k n`:
`secondRadicalBound k n = k + 2 - n - (n - 1) / k + O(1 / k ^ 2)` as `k → ∞`. -/
theorem secondRadicalBound_sub_isBigO (n : ℕ) :
    (fun k : ℕ ↦ secondRadicalBound k n - ((k : ℝ) + 2 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ)))
      =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
  have hshift := (firstRadicalBound_sub_isBigO n).comp_tendsto (tendsto_add_atTop_nat 1)
  have hdom :
      (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) =O[atTop]
        (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hk_pos)
      (pow_le_pow_left₀ hk_pos.le (by exact_mod_cast Nat.le_succ k) 2)
  have hmain :
      (fun k : ℕ ↦ firstRadicalBound (k + 1) n -
          (((k + 1 : ℕ) : ℝ) + 1 - (n : ℝ) - ((n : ℝ) - 1) / ((k + 1 : ℕ) : ℝ)))
        =O[atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) :=
    hshift.trans hdom
  have hcorr :
      (fun k : ℕ ↦ ((n : ℝ) - 1) / (k : ℝ) - ((n : ℝ) - 1) / ((k + 1 : ℕ) : ℝ))
        =O[atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
    refine Asymptotics.IsBigO.of_bound |(n : ℝ) - 1| ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hdiff :
        ((n : ℝ) - 1) / (k : ℝ) - ((n : ℝ) - 1) / ((k + 1 : ℕ) : ℝ) =
          ((n : ℝ) - 1) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
      field_simp
      push_cast
      ring
    have hle_prod : (k : ℝ) ^ 2 ≤ (k : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      rw [sq]
      gcongr
      exact_mod_cast Nat.le_succ k
    rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos hk_pos hk1_pos), abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hk_pos)),
      mul_one_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hk_pos) hle_prod
  refine (hmain.add hcorr).congr (fun k ↦ ?_) (fun _ ↦ rfl)
  rw [secondRadicalBound_eq_firstRadicalBound_succ]
  push_cast
  ring

/-- Convergence to `0` of the remainder `firstRadicalBound k n - (k + 1 - n - (n - 1) / k)`. -/
theorem firstRadicalBound_sub_tendsto_zero (n : ℕ) :
    Tendsto
      (fun k : ℕ ↦ firstRadicalBound k n - ((k : ℝ) + 1 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ)))
      atTop (𝓝 0) :=
  (firstRadicalBound_sub_isBigO n).trans_tendsto tendsto_one_div_nat_sq_atTop_nhds_zero

/-- Convergence to `0` of the remainder `secondRadicalBound k n - (k + 2 - n - (n - 1) / k)`. -/
theorem secondRadicalBound_sub_tendsto_zero (n : ℕ) :
    Tendsto
      (fun k : ℕ ↦ secondRadicalBound k n - ((k : ℝ) + 2 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ)))
      atTop (𝓝 0) :=
  (secondRadicalBound_sub_isBigO n).trans_tendsto tendsto_one_div_nat_sq_atTop_nhds_zero

/-- Eventual satisfaction of the radical threshold `(n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)`
for every fixed `n : ℕ`. -/
theorem eventually_radical_threshold (n : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1))
  filter_upwards [eventually_ge_atTop K] with k hk
  exact hK.trans (by exact_mod_cast hk)

/-- Converting an eventual lower bound `firstRadicalBound k n ≤ f k` into an explicit
`O(1 / k ^ 2)` asymptotic lower bound `k + 1 - n - (n - 1) / k + r k ≤ f k`. -/
theorem exists_isBigO_add_le_of_eventually_firstRadicalBound_le {n : ℕ} {f : ℕ → ℝ}
    (hf : ∀ᶠ k : ℕ in Filter.atTop, firstRadicalBound k n ≤ f k) :
    ∃ r : ℕ → ℝ, r =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        (k : ℝ) + 1 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ) + r k ≤ f k := by
  refine ⟨fun k ↦ firstRadicalBound k n - ((k : ℝ) + 1 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ)),
    firstRadicalBound_sub_isBigO n, ?_⟩
  filter_upwards [hf] with k hk
  linarith

/-- Converting an eventual lower bound `secondRadicalBound k n ≤ f k` into an explicit
`O(1 / k ^ 2)` asymptotic lower bound `k + 2 - n - (n - 1) / k + r k ≤ f k`. -/
theorem exists_isBigO_add_le_of_eventually_secondRadicalBound_le {n : ℕ} {f : ℕ → ℝ}
    (hf : ∀ᶠ k : ℕ in Filter.atTop, secondRadicalBound k n ≤ f k) :
    ∃ r : ℕ → ℝ, r =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        (k : ℝ) + 2 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ) + r k ≤ f k := by
  refine ⟨fun k ↦ secondRadicalBound k n - ((k : ℝ) + 2 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ)),
    secondRadicalBound_sub_isBigO n, ?_⟩
  filter_upwards [hf] with k hk
  linarith

end Asymptotics

/-! ### 5. Standing-Assumption Disproof for the Un-Strictified Second Bound -/

section ErrataCounterexample

/-- For every integer `n ≥ 2`, the literal un-strictified growth-rate inequality
`α(k, n / (n - 1)) ≥ k + 2 - n - (n - 1) / k + O(1 / k ^ 2)` is false: combining
`Language.powerFreeGrowthRate_le_sub` (`α(k, n / (n - 1)) ≤ k + 1 - n`) with
`(n - 1) / k → 0` and `r k → 0` yields a contradiction for large `k`. -/
theorem not_powerFreeGrowthRate_ge_add_two {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ r : ℕ → ℝ, r =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        (k : ℝ) + 2 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ) + r k ≤
          Language.powerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) := by
  rintro ⟨r, hrO, hge⟩
  have hr0 : Tendsto r atTop (𝓝 0) :=
    hrO.trans_tendsto tendsto_one_div_nat_sq_atTop_nhds_zero
  have hdiv0 : Tendsto (fun k : ℕ ↦ ((n : ℝ) - 1) / (k : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using
      tendsto_one_div_nat_atTop_nhds_zero.const_mul ((n : ℝ) - 1)
  have hsum0 : Tendsto (fun k : ℕ ↦ -(((n : ℝ) - 1) / (k : ℝ)) + r k) atTop (𝓝 0) := by
    simpa only [neg_zero, zero_add] using hdiv0.neg.add hr0
  have hhalf : ∀ᶠ k : ℕ in atTop, -(1 / 2 : ℝ) < -(((n : ℝ) - 1) / (k : ℝ)) + r k :=
    hsum0.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨k, hkn, hhalf_k, hge_k⟩ := ((eventually_ge_atTop n).and (hhalf.and hge)).exists
  have hupper : Language.powerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) ≤ (k : ℝ) + 1 - (n : ℝ) :=
    Language.powerFreeGrowthRate_le_sub hn hkn
  linarith

/-- Concrete `n = 3` (`β = 3 / 2 ∈ [9 / 8, 2)`) specialization of
`not_powerFreeGrowthRate_ge_add_two`. -/
theorem not_powerFreeGrowthRate_ge_add_two_three :
    ¬ ∃ r : ℕ → ℝ, r =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        (k : ℝ) + 2 - 3 - ((3 : ℝ) - 1) / (k : ℝ) + r k ≤
          Language.powerFreeGrowthRate k ((3 : ℝ) / ((3 : ℝ) - 1)) := by
  simpa only [Nat.cast_ofNat] using not_powerFreeGrowthRate_ge_add_two (n := 3) (by omega)

end ErrataCounterexample

end Papers.arxiv_2008_05192
