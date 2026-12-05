module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Lynch, "Derangements and Continued
   Fractions for $e$", arXiv:2012.12692 (v1), https://arxiv.org/abs/2012.12692v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Analytic
public import PaperLib.Combinatorics.Derangements.Rencontre
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arrangements, Derangements, and Integral Representations

This module formalizes the introductory theory of arrangements and derangements from
Peter Lynch, *Derangements and Continued Fractions for $e$* (`arXiv:2012.12692v1`),
under standard Lean axioms:

1. **Enumerations and the six-student example**: We connect `Fintype.card (derangements α)` to
   `numDerangements (Fintype.card α)`, compute the first eight subfactorials
   `[1, 0, 1, 2, 9, 44, 265, 1854]`, and verify the six-student derangement probability
   $265 / 720 \approx e^{-1}$ within $10^{-3}$.
2. **Recurrences and de Montmort's formula**: We establish the second-order recurrence
   $!n = (n - 1)(!(n - 1) + !(n - 2))$ for $n \ge 2$, the first-order recurrence
   $!n = n \cdot !(n - 1) + (-1)^n$ for $n \ge 1$, and de Montmort's alternating-sum formula
   over any characteristic-zero field $K$.
3. **Asymptotics**: From de Montmort's series and the unit-interval remainder bound, we prove
   $!n / n! \to e^{-1}$, $n! / !n \to e$, and $!n - n! / e \to 0$ as $n \to \infty$.
4. **Nearest-integer formulas and erratum analysis**: We formalize the valid rounding and
   half-shifted floor identities $\mathrm{round}(n! / e) = \lfloor n! / e + 1/2 \rfloor = !n$
   for all $n \ge 1$, exhibit explicit failure witnesses at $n = 0$ and $n = 2$ for the
   misplaced-parenthesis formula $\lfloor (n! + 1/2) / e \rfloor$, and prove the sharp
   characterization $\lfloor (n! + 1/2) / e \rfloor = !n \iff n = 1 \lor 3 \le n$.
5. **Integral representation and direct binomial expansion**: We prove Euler's integral
   $\int_0^\infty x^n e^{-x}\,dx = n!$ and the derangement integral
   $\int_0^\infty (x - 1)^n e^{-x}\,dx = !n$, and derive de Montmort's formula directly by
   expanding $(x - 1)^n$ via the binomial theorem.

## Main declarations

- `card_derangements_eq_subfactorial`, `subfactorial_first_eight`, `six_students_probability`:
  finite derangement count, first eight subfactorials, and the six-student example.
- `subfactorial_rec_two`, `subfactorial_rec_one`, `deMontmort_formula`: first- and second-order
  subfactorial recurrences and de Montmort's alternating-sum identity.
- `tendsto_subfactorial_div_factorial`, `tendsto_factorial_div_subfactorial`,
  `tendsto_subfactorial_sub_factorial_div_exp`: asymptotic limits as $n \to \infty$.
- `subfactorial_eq_round_factorial_div_exp`, `subfactorial_eq_floor_factorial_div_exp_add_half`,
  `floor_factorial_zero_add_half_div_exp_ne`, `floor_factorial_two_add_half_div_exp_ne`,
  `floor_factorial_zero_div_exp_add_half_ne`, `floor_factorial_add_half_div_exp_eq_iff`:
  nearest-integer formulas, erratum witnesses, and sharp characterization.
- `integral_factorial_Ioi`, `integral_subfactorial_Ioi`, `deMontmort_from_integral`:
  integral representations on $(0, \infty)$ and direct binomial-expansion proof of de Montmort's
  formula.

## Source correspondence

- `ArXiV-Derangements-01.tex` (`arXiv:2012.12692v1`), *Arrangements and Derangements*
  (lines 50–114) and lines 212–217:
  - Six-student exam probability (lines 52–56): `six_students_probability`.
  - Subfactorial count and first eight values (lines 60–68, 101–102):
    `card_derangements_eq_subfactorial`, `subfactorial_first_eight`.
  -  (lines 75–80): `deMontmort_formula`.
  - Asymptotic limits (lines 81, 212–217): `tendsto_subfactorial_div_factorial`,
    `tendsto_factorial_div_subfactorial`, `tendsto_subfactorial_sub_factorial_div_exp`.
  - Nearest-integer floor formula (lines 82–87): `subfactorial_eq_round_factorial_div_exp`,
    `subfactorial_eq_floor_factorial_div_exp_add_half`, `floor_factorial_add_half_div_exp_eq_iff`.
  - Second- and first-order recurrences (lines 91–101): `subfactorial_rec_two`,
    `subfactorial_rec_one`.
  -  and binomial expansion (lines 104–111): `integral_subfactorial_Ioi`,
    `integral_factorial_Ioi`, `deMontmort_from_integral`.

## Formalization Notes

- Lines 84–87 (`!n = ⌊(n! + 1/2)/e⌋`): placing `+ 1/2` inside the numerator before dividing by
  `e` fails at `n = 0` (`floor_factorial_zero_add_half_div_exp_ne`) and `n = 2`
  (`floor_factorial_two_add_half_div_exp_ne`), holding iff `n = 1 ∨ 3 ≤ n`
  (`floor_factorial_add_half_div_exp_eq_iff`); the intended nearest-integer formula
  `⌊n! / e + 1/2⌋ = !n` fails at `n = 0` (`floor_factorial_zero_div_exp_add_half_ne`) and holds
  for all `1 ≤ n` (`subfactorial_eq_floor_factorial_div_exp_add_half`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2012_12692

open Filter MeasureTheory Set
open scoped Topology

/-! ### Enumerations and the six-student probability -/

/-- The number of derangements of a finite type $\alpha$ equals the subfactorial
`numDerangements (Fintype.card α)`. -/
theorem card_derangements_eq_subfactorial (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card (derangements α) = numDerangements (Fintype.card α) :=
  _root_.card_derangements_eq_numDerangements α

/-- The first eight values of the subfactorial sequence $!n$ for $0 \le n \le 7$ are
`[1, 0, 1, 2, 9, 44, 265, 1854]`. -/
theorem subfactorial_first_eight :
    [numDerangements 0, numDerangements 1, numDerangements 2, numDerangements 3,
      numDerangements 4, numDerangements 5, numDerangements 6, numDerangements 7] =
      [1, 0, 1, 2, 9, 44, 265, 1854] := by
  decide

/-- Among permutations of $6$ students' phones, $265$ of the $720$ permutations are
derangements, and the probability $265 / 720$ lies within $10^{-3}$ of $e^{-1}$. -/
theorem six_students_probability :
    Fintype.card (derangements (Fin 6)) = 265 ∧
      Fintype.card (Equiv.Perm (Fin 6)) = 720 ∧
      |(265 : ℝ) / 720 - (Real.exp 1)⁻¹| < 1 / 1000 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_derangements_eq_subfactorial, Fintype.card_fin]
    decide
  · rw [Fintype.card_perm, Fintype.card_fin]
    decide
  · have h6 := Nat.abs_factorial_div_exp_sub_numDerangements_lt_one_div_succ 6
    have h6' : |(720 : ℝ) / Real.exp 1 - 265| < 1 / 7 := by
      simpa [show Nat.factorial 6 = 720 by decide, show numDerangements 6 = 265 by decide]
        using h6
    have heq : (265 : ℝ) / 720 - (Real.exp 1)⁻¹ =
        -(((720 : ℝ) / Real.exp 1 - 265) / 720) := by
      ring
    rw [heq, abs_neg, abs_div, show |(720 : ℝ)| = 720 by norm_num]
    linarith

/-! ### Recurrence relations and de Montmort's formula -/

/-- Second-order recurrence relation $!n = (n - 1)(!(n - 1) + !(n - 2))$ for $n \ge 2$. -/
theorem subfactorial_rec_two {n : ℕ} (hn : 2 ≤ n) :
    numDerangements n =
      (n - 1) * (numDerangements (n - 1) + numDerangements (n - 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega, numDerangements_add_two]
  ring

/-- First-order recurrence relation $!n = n \cdot !(n - 1) + (-1)^n$ in $\mathbb{Z}$ for
every $n \ge 1$. -/
theorem subfactorial_rec_one {n : ℕ} (hn : 1 ≤ n) :
    (numDerangements n : ℤ) =
      (n : ℤ) * (numDerangements (n - 1) : ℤ) + (-1 : ℤ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, numDerangements_succ, pow_succ]
  push_cast
  ring

/-- de Montmort's alternating-sum formula
$!n = n! \sum_{k=0}^n \frac{(-1)^k}{k!}$ over any characteristic-zero field $K$. -/
theorem deMontmort_formula (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (numDerangements n : K) =
      (n.factorial : K) * ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k / (k.factorial : K) :=
  Nat.numDerangements_eq_factorial_mul_altSum_of_charZero K n

/-! ### Asymptotic limits -/

/-- The ratio $!n / n!$ converges to $e^{-1}$ as $n \to \infty$, deduced directly from
de Montmort's formula and the exponential series for $e^{-1}$. -/
theorem tendsto_subfactorial_div_factorial :
    Tendsto (fun n : ℕ ↦ (numDerangements n : ℝ) / (n.factorial : ℝ))
      atTop (𝓝 (Real.exp 1)⁻¹) := by
  have hsum : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k / (k.factorial : ℝ)) (Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg 1, Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)
  have hpart := hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine hpart.congr fun n ↦ ?_
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Function.comp_apply, deMontmort_formula ℝ n, mul_div_cancel_left₀ _ hfac]

/-- The ratio $n! / !n$ converges to $e$ as $n \to \infty$. -/
theorem tendsto_factorial_div_subfactorial :
    Tendsto (fun n : ℕ ↦ (n.factorial : ℝ) / (numDerangements n : ℝ))
      atTop (𝓝 (Real.exp 1)) := by
  have h := tendsto_subfactorial_div_factorial.inv₀ (inv_ne_zero (Real.exp_ne_zero 1))
  rw [inv_inv] at h
  refine h.congr fun n ↦ ?_
  rw [inv_div]

/-- The approximation error $!n - n! / e$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_subfactorial_sub_factorial_div_exp :
    Tendsto (fun n : ℕ ↦ (numDerangements n : ℝ) - (n.factorial : ℝ) / Real.exp 1)
      atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact (Nat.abs_factorial_div_exp_sub_numDerangements_lt_one_div_succ n).le.trans_eq
    (by simp)

/-! ### Nearest-integer identities, erratum witnesses, and sharp characterization -/

/-- For every $n \ge 1$, the subfactorial $!n$ is the nearest integer to $n! / e$. -/
theorem subfactorial_eq_round_factorial_div_exp {n : ℕ} (hn : 1 ≤ n) :
    round ((n.factorial : ℝ) / Real.exp 1) = (numDerangements n : ℤ) :=
  Nat.round_factorial_div_exp_eq_numDerangements hn

/-- For every $n \ge 1$, the half-shifted floor formula $\lfloor n! / e + 1/2 \rfloor = !n$
holds. -/
theorem subfactorial_eq_floor_factorial_div_exp_add_half {n : ℕ} (hn : 1 ≤ n) :
    ⌊(n.factorial : ℝ) / Real.exp 1 + 1 / 2⌋ = (numDerangements n : ℤ) :=
  Nat.floor_factorial_div_exp_add_half_eq_numDerangements hn

private theorem floor_factorial_zero_add_half_div_exp_eq_zero :
    ⌊((Nat.factorial 0 : ℝ) + 1 / 2) / Real.exp 1⌋ = 0 := by
  rw [Int.floor_eq_zero_iff]
  have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  simp only [Nat.factorial_zero, Nat.cast_one, Set.mem_Ico]
  refine ⟨by positivity, (div_lt_one hepos).mpr ?_⟩
  linarith

private theorem floor_factorial_one_add_half_div_exp_eq_zero :
    ⌊((Nat.factorial 1 : ℝ) + 1 / 2) / Real.exp 1⌋ = 0 := by
  simpa using floor_factorial_zero_add_half_div_exp_eq_zero

private theorem floor_factorial_two_add_half_div_exp_eq_zero :
    ⌊((Nat.factorial 2 : ℝ) + 1 / 2) / Real.exp 1⌋ = 0 := by
  rw [Int.floor_eq_zero_iff]
  have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  simp only [show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat, Set.mem_Ico]
  refine ⟨by positivity, (div_lt_one hepos).mpr ?_⟩
  linarith

/-- Erratum witness at $n = 0$: $\lfloor (0! + 1/2) / e \rfloor = 0 \neq 1 = !0$. -/
theorem floor_factorial_zero_add_half_div_exp_ne :
    ⌊((Nat.factorial 0 : ℝ) + 1 / 2) / Real.exp 1⌋ ≠ (numDerangements 0 : ℤ) := by
  rw [floor_factorial_zero_add_half_div_exp_eq_zero]
  simp

/-- Erratum witness at $n = 2$: $\lfloor (2! + 1/2) / e \rfloor = 0 \neq 1 = !2$. -/
theorem floor_factorial_two_add_half_div_exp_ne :
    ⌊((Nat.factorial 2 : ℝ) + 1 / 2) / Real.exp 1⌋ ≠ (numDerangements 2 : ℤ) := by
  rw [floor_factorial_two_add_half_div_exp_eq_zero]
  simp

/-- Sharpness witness at $n = 0$ for the corrected half-shifted floor formula:
$\lfloor 0! / e + 1/2 \rfloor = 0 \neq 1 = !0$. -/
theorem floor_factorial_zero_div_exp_add_half_ne :
    ⌊(Nat.factorial 0 : ℝ) / Real.exp 1 + 1 / 2⌋ ≠ (numDerangements 0 : ℤ) := by
  rw [← round_eq]
  exact Nat.round_factorial_zero_div_exp_ne_numDerangements

private theorem integral_exp_mul_pow_four_lt_half :
    (∫ t in (0 : ℝ)..1, Real.exp t * t ^ 4) < 1 / 2 := by
  have h4 := Nat.factorial_div_exp_sub_numDerangements_eq_pow_mul_integral 4
  have h4' : (24 : ℝ) / Real.exp 1 - 9 =
      -1 / Real.exp 1 * (∫ t in (0 : ℝ)..1, Real.exp t * t ^ 4) := by
    simpa [show Nat.factorial 4 = 24 by decide, show numDerangements 4 = 9 by decide,
      show (-1 : ℝ) ^ 5 = -1 by norm_num] using h4
  have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  have hI4 : ∫ t in (0 : ℝ)..1, Real.exp t * t ^ 4 = 9 * Real.exp 1 - 24 := by
    have hmul := congrArg (fun x : ℝ ↦ Real.exp 1 * x) h4'
    have h1 : Real.exp 1 * ((24 : ℝ) / Real.exp 1 - 9) = 24 - 9 * Real.exp 1 := by
      field_simp
    have h2 : Real.exp 1 * (-1 / Real.exp 1 * (∫ t in (0 : ℝ)..1, Real.exp t * t ^ 4)) =
        -(∫ t in (0 : ℝ)..1, Real.exp t * t ^ 4) := by
      field_simp
    linarith [hmul]
  have he_lt := Real.exp_one_lt_d9
  linarith

/-- Sharp characterization of Lynch's misplaced-parenthesis floor formula:
$\lfloor (n! + 1/2) / e \rfloor = !n$ holds if and only if $n = 1$ or $n \ge 3$. -/
theorem floor_factorial_add_half_div_exp_eq_iff (n : ℕ) :
    ⌊((n.factorial : ℝ) + 1 / 2) / Real.exp 1⌋ = (numDerangements n : ℤ) ↔ n = 1 ∨ 3 ≤ n := by
  constructor
  · intro h
    by_contra hnot
    have hle : n = 0 ∨ n = 2 := by omega
    rcases hle with rfl | rfl
    · exact floor_factorial_zero_add_half_div_exp_ne h
    · exact floor_factorial_two_add_half_div_exp_ne h
  · intro hn
    rcases hn with rfl | hn3
    · rw [floor_factorial_one_add_half_div_exp_eq_zero]
      simp
    · rw [Int.floor_eq_iff]
      push_cast
      have hepos : 0 < Real.exp 1 := Real.exp_pos 1
      have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hrem := Nat.factorial_div_exp_sub_numDerangements_eq_pow_mul_integral n
      have hI_pos : 0 < ∫ t in (0 : ℝ)..1, Real.exp t * t ^ n :=
        lt_trans (by positivity) (Nat.one_div_succ_lt_integral_exp_mul_pow_zero_one n)
      have hdiff : ((n.factorial : ℝ) + 1 / 2) / Real.exp 1 - (numDerangements n : ℝ) =
          ((-1 : ℝ) ^ (n + 1) * (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) + 1 / 2) /
            Real.exp 1 := by
        rw [add_div]
        have h1 : (n.factorial : ℝ) / Real.exp 1 - (numDerangements n : ℝ) =
            (-1 : ℝ) ^ (n + 1) * (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) / Real.exp 1 := by
          rw [hrem]
          ring
        linarith [show ((-1 : ℝ) ^ (n + 1) *
            (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) + 1 / 2) / Real.exp 1 =
            (-1 : ℝ) ^ (n + 1) * (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) / Real.exp 1 +
              (1 / 2) / Real.exp 1 by ring]
      suffices hnum :
          0 ≤ (-1 : ℝ) ^ (n + 1) * (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) + 1 / 2 ∧
          (-1 : ℝ) ^ (n + 1) * (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) + 1 / 2 < Real.exp 1 by
        have hdiv_nonneg : 0 ≤ (((-1 : ℝ) ^ (n + 1) *
            (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) + 1 / 2) / Real.exp 1) :=
          div_nonneg hnum.1 hepos.le
        have hdiv_lt : ((-1 : ℝ) ^ (n + 1) *
            (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) + 1 / 2) / Real.exp 1 < 1 :=
          (div_lt_one hepos).mpr hnum.2
        constructor <;> linarith
      rcases Nat.even_or_odd n with hev | hod
      · have hn4 : 4 ≤ n := by
          rcases hev with ⟨k, hk⟩
          omega
        have hpow : (-1 : ℝ) ^ (n + 1) = -1 := by
          rw [pow_succ, hev.neg_one_pow]
          norm_num
        have hI_le : (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) ≤
            ∫ t in (0 : ℝ)..1, Real.exp t * t ^ 4 :=
          Nat.strictAnti_integral_exp_mul_pow_zero_one.antitone hn4
        have hI4 := integral_exp_mul_pow_four_lt_half
        rw [hpow]
        constructor <;> linarith
      · have hpow : (-1 : ℝ) ^ (n + 1) = 1 := by
          rw [pow_succ, hod.neg_one_pow]
          norm_num
        have hI_le : (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) ≤ 1 := by
          have h1 : (∫ t in (0 : ℝ)..1, Real.exp t * t ^ n) ≤
              ∫ t in (0 : ℝ)..1, Real.exp t * t ^ 1 :=
            Nat.strictAnti_integral_exp_mul_pow_zero_one.antitone (by omega)
          rw [Nat.integral_exp_mul_pow_one_zero_one] at h1
          exact h1
        rw [hpow]
        constructor <;> linarith

/-! ### Integral representation and direct expansion proof of de Montmort's formula -/

/-- Euler's Gamma integral representation of the factorial:
$\int_0^\infty x^n e^{-x}\,dx = n!$. -/
theorem integral_factorial_Ioi (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-x) = (n.factorial : ℝ) := by
  have hcongr : (fun x : ℝ ↦ x ^ n * Real.exp (-x)) = fun x : ℝ ↦ Real.exp (-x) * x ^ n := by
    funext x
    ring
  rw [hcongr, Nat.integral_exp_neg_mul_pow_Ioi_zero]

private theorem integrableOn_sub_one_pow_mul_exp_neg_Ioi (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ (x - 1) ^ n * Real.exp (-x)) (Set.Ioi (0 : ℝ)) volume := by
  have hexp : ∀ x : ℝ, (x - 1) ^ n * Real.exp (-x) =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k * (n.choose k : ℝ)) * (Real.exp (-x) * x ^ (n - k)) := by
    intro x
    have hpow := add_pow (-1 : ℝ) x n
    rw [show (-1 : ℝ) + x = x - 1 by ring] at hpow
    rw [hpow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp_rw [hexp]
  refine MeasureTheory.integrable_finsetSum _ fun k _ ↦ ?_
  exact (Nat.integrableOn_exp_neg_mul_pow_Ioi (n - k) 0).const_mul _

/-- Integral representation of the subfactorial:
$\int_0^\infty (x - 1)^n e^{-x}\,dx = !n$, proved via the change of variables $x = t + 1$
from Hassani's integral on $(-1, \infty)$. -/
theorem integral_subfactorial_Ioi (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), (x - 1) ^ n * Real.exp (-x) = (numDerangements n : ℝ) := by
  let f : ℝ → ℝ := fun x ↦ (x - 1) ^ n * Real.exp (-x)
  have hint_f : IntegrableOn f (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_sub_one_pow_mul_exp_neg_Ioi n
  have hlim_lhs :
      Tendsto (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, f x) atTop
        (𝓝 (∫ x in Set.Ioi (0 : ℝ), f x)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_f tendsto_id
  have hlim_rhs :
      Tendsto (fun b : ℝ ↦ Real.exp (-1) * ∫ t in (-1 : ℝ)..(b - 1), Real.exp (-t) * t ^ n)
        atTop (𝓝 (Real.exp (-1) * ∫ t in Set.Ioi (-1 : ℝ), Real.exp (-t) * t ^ n)) :=
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi (-1)
      (Nat.integrableOn_exp_neg_mul_pow_Ioi n (-1))
      (by simpa [sub_eq_add_neg] using
        Filter.tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)).const_mul _
  have heq : ∀ b : ℝ,
      (∫ x in (0 : ℝ)..b, f x) =
        Real.exp (-1) * ∫ t in (-1 : ℝ)..(b - 1), Real.exp (-t) * t ^ n := by
    intro b
    have hshift := intervalIntegral.integral_comp_add_right
      (f := f) (a := (-1 : ℝ)) (b := b - 1) (d := 1)
    have hfa : (fun t : ℝ ↦ f (t + 1)) = fun t : ℝ ↦ Real.exp (-1) * (Real.exp (-t) * t ^ n) := by
      funext t
      simp only [f]
      have hexp : Real.exp (-(t + 1)) = Real.exp (-1) * Real.exp (-t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    rw [hfa, intervalIntegral.integral_const_mul] at hshift
    simpa [sub_add_cancel] using hshift.symm
  have hint_eq := tendsto_nhds_unique (hlim_lhs.congr heq) hlim_rhs
  rw [Nat.integral_exp_neg_mul_pow_Ioi_neg_one] at hint_eq
  rw [hint_eq, ← mul_assoc, ← Real.exp_add]
  simp

/-- Direct proof of de Montmort's formula from the integral representation
$\int_0^\infty (x - 1)^n e^{-x}\,dx$ by expanding $(x - 1)^n$ via the binomial theorem
and integrating term by term using Euler's factorial integral. -/
theorem deMontmort_from_integral (n : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), (x - 1) ^ n * Real.exp (-x)) =
      (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) := by
  have hexp : (fun x : ℝ ↦ (x - 1) ^ n * Real.exp (-x)) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k * (n.choose k : ℝ)) * (x ^ (n - k) * Real.exp (-x)) := by
    funext x
    have hpow := add_pow (-1 : ℝ) x n
    rw [show (-1 : ℝ) + x = x - 1 by ring] at hpow
    rw [hpow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hint : ∀ k ∈ Finset.range (n + 1),
      IntegrableOn
        (fun x : ℝ ↦ ((-1 : ℝ) ^ k * (n.choose k : ℝ)) * (x ^ (n - k) * Real.exp (-x)))
        (Set.Ioi (0 : ℝ)) volume := by
    intro k _
    have h0 := (Nat.integrableOn_exp_neg_mul_pow_Ioi (n - k) 0).const_mul
      ((-1 : ℝ) ^ k * (n.choose k : ℝ))
    have hcongr : (fun x : ℝ ↦ ((-1 : ℝ) ^ k * (n.choose k : ℝ)) *
        (Real.exp (-x) * x ^ (n - k))) =
        fun x : ℝ ↦ ((-1 : ℝ) ^ k * (n.choose k : ℝ)) * (x ^ (n - k) * Real.exp (-x)) := by
      funext x
      ring
    rwa [← hcongr]
  rw [hexp, MeasureTheory.integral_finsetSum _ hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Finset.mem_range_succ_iff.mp hk
  rw [MeasureTheory.integral_const_mul, integral_factorial_Ioi (n - k)]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hchoose : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  rw [← mul_div_assoc, eq_div_iff hk0]
  calc
    (-1 : ℝ) ^ k * (n.choose k : ℝ) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) =
        (-1 : ℝ) ^ k * ((n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
      ring
    _ = (n.factorial : ℝ) * (-1 : ℝ) ^ k := by
      rw [hchoose, mul_comm]

end Papers.arxiv_2012_12692
