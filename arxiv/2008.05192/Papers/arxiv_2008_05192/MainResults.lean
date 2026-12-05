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

public import Papers.arxiv_2008_05192.RadicalAsymptotics
public import Papers.arxiv_2008_05192.RatioBounds

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Lower Bounds, Asymptotic Expansions, and Conjectural Tightness

This module assembles the main unconditional lower bounds, asymptotic expansions, conjectural
implications, and concrete numeric benchmarks for fractional-power-free language growth rates, all
proved under standard Lean axioms:

1. **Closed-form radical growth-rate lower bounds**:
   Combining the quadratic step-ratio bounds from `RatioBounds` with the radical root analysis from
   `RadicalAsymptotics` gives `firstRadicalBound_le_powerFreeGrowthRate`,
   `secondRadicalBound_le_strictPowerFreeGrowthRate_of_succ_le`, and
   `secondRadicalBound_le_strictPowerFreeGrowthRate` for all `2 ≤ n` above the explicit radical
   threshold `n + 2 * Real.sqrt (n + 1) ≤ k` (respectively `k + 1`).
2. **Large-alphabet asymptotic lower bounds and Theorem 1**:
   Taylor expansion of the radical bounds yields `taylorexpansion`, the repaired strict-threshold
   expansion `taylorexpansion_strict`, the combined `mainth`, its `{1, ..., k}` alphabet
   realization `mainth_Icc`, and explicit-constant `C / k^2` corollaries
   `exists_const_powerFreeGrowthRate_ge` and `exists_const_strictPowerFreeGrowthRate_ge`.
3. **2-tail-bounded growth rates**:
   `alphaPrime`, `alphaPrimePlus`, and `alphaPrimeExt` package `α'_2(k, β)` and `α'_2(k, β^+)`,
   with monotonicity `alphaPrimeExt_monotone` and the comparison `alphaExt_le_alphaPrimeExt`.
4. **Conjectural implications and $O(1 / k^2)$-tightness**:
   Squeezing `α` between the unconditional lower bounds and `α'` shows that Rosenfeld's
   2-tail-bounded conjecture implies Shur's conjecture
   (`shurConjecture_of_rosenfeldBoundedTailConjecture`), and that both conjectures imply
   `O(1 / k^2)`-tightness of `firstRadicalBound` and `secondRadicalBound`.
5. **Intended-domain benchmark evaluations**:
   Explicit numeric and radical lower bounds at `(k, n) = (7, 3)`, `(6, 2)`, and `(5, 2)`.

## Main declarations

- `firstRadicalBound_le_powerFreeGrowthRate`,
  `secondRadicalBound_le_strictPowerFreeGrowthRate_of_succ_le`,
  `secondRadicalBound_le_strictPowerFreeGrowthRate`.
- `taylorexpansion`, `taylorexpansion_strict`, `mainth`, `mainth_Icc`,
  `exists_const_powerFreeGrowthRate_ge`, `exists_const_strictPowerFreeGrowthRate_ge`.
- `alphaPrime`, `alphaPrimePlus`, `alphaPrimeExt`, `powerFreeGrowthRate_le_alphaPrime`,
  `strictPowerFreeGrowthRate_le_alphaPrimePlus`, `alphaPrimeExt_monotone`,
  `alphaExt_le_alphaPrimeExt`.
- `powerFreeGrowthRate_sub_isBigO_of_rosenfeldConjecture`,
  `strictPowerFreeGrowthRate_sub_isBigO_of_rosenfeldConjecture`,
  `shurConjecture_of_rosenfeldBoundedTailConjecture`,
  `powerFreeGrowthRate_sub_firstRadicalBound_isBigO_of_shurConjecture`,
  `strictPowerFreeGrowthRate_sub_secondRadicalBound_isBigO_of_shurConjecture`,
  `powerFreeGrowthRate_sub_firstRadicalBound_isBigO_of_rosenfeldConjecture`,
  `strictPowerFreeGrowthRate_sub_secondRadicalBound_isBigO_of_rosenfeldConjecture`.
- `three_add_sqrt_two_le_powerFreeGrowthRate_seven_three_halves`,
  `seven_add_sqrt_seventeen_div_two_le_strictPowerFreeGrowthRate_seven_three_halves`,
  `three_add_sqrt_three_le_powerFreeGrowthRate_six_two`,
  `three_add_sqrt_three_le_strictPowerFreeGrowthRate_five_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.05192v1`):
- Abstract and Section 2 (Theorem 1, eqs. `(5)`–`(6)`) — `mainth`, `mainth_Icc`.
- Section 2.1 (Lemma 2, eq. at line 169) —
  `firstRadicalBound_le_powerFreeGrowthRate`, `taylorexpansion`.
- Section 2.2 (eq. at line 218, repaired Lemma 4 at lines 220–223) —
  `secondRadicalBound_le_strictPowerFreeGrowthRate_of_succ_le`,
  `secondRadicalBound_le_strictPowerFreeGrowthRate`, `taylorexpansion_strict`.
- Section 3 (Conjecture 2, eqs. `(10)`–`(11)`, lines 231–245) — `alphaPrime`, `alphaPrimePlus`,
  `shurConjecture_of_rosenfeldBoundedTailConjecture`, and the `O(1 / k^2)`-tightness theorems.

## Formalization notes

- Subsection 2.2 (`main.tex` lines 220–223, `arXiv:2008.05192v1`) states Lemma 4 (unlabelled in
  TeX) for `α(k, n / (n - 1))` without `^+` or standing `2 ≤ n`. Here `taylorexpansion_strict`
  formalizes the repaired `strictPowerFreeGrowthRate` statement under `2 ≤ n` (matching eq. `(6)`
  of Theorem 1), while `RadicalAsymptotics.not_powerFreeGrowthRate_ge_add_two` disproves the
  literal version. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Filter

namespace Papers.arxiv_2008_05192

/-! ### 1. Closed-Form Radical Lower Bounds on Growth Rates -/

section RadicalLowerBounds

/-- Closed-form radical lower bound for `(n / (n - 1))`-free words: for `2 ≤ n` and
`n + 2 * Real.sqrt (n + 1) ≤ k`, `firstRadicalBound k n ≤ α(k, n / (n - 1))`. -/
theorem firstRadicalBound_le_powerFreeGrowthRate {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) :
    firstRadicalBound k n ≤ Language.powerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) :=
  le_powerFreeGrowthRate_of_quad (by omega : 1 < n) (one_lt_firstRadicalBound hn hk)
    (firstRadicalBound_quad_le hn hk)

/-- Closed-form radical lower bound for `(n / (n - 1))^+`-free words under the sharper threshold
`n + 2 * Real.sqrt (n + 1) ≤ k + 1`: `secondRadicalBound k n ≤ α(k, (n / (n - 1))^+)`. -/
theorem secondRadicalBound_le_strictPowerFreeGrowthRate_of_succ_le {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ) + 1) :
    secondRadicalBound k n ≤ Language.strictPowerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) :=
  le_strictPowerFreeGrowthRate_of_quad (by omega : 1 < n)
    (one_lt_secondRadicalBound_of_succ_le hn hk) (secondRadicalBound_quad_le_of_succ_le hn hk)

/-- Closed-form radical lower bound for `(n / (n - 1))^+`-free words for `2 ≤ n` and
`n + 2 * Real.sqrt (n + 1) ≤ k`. -/
theorem secondRadicalBound_le_strictPowerFreeGrowthRate {k n : ℕ} (hn : 2 ≤ n)
    (hk : (n : ℝ) + 2 * Real.sqrt ((n : ℝ) + 1) ≤ (k : ℝ)) :
    secondRadicalBound k n ≤ Language.strictPowerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) :=
  secondRadicalBound_le_strictPowerFreeGrowthRate_of_succ_le hn
    (hk.trans (le_add_of_nonneg_right zero_le_one))

end RadicalLowerBounds

/-! ### 2. Asymptotic Lower Bounds and Main Theorem -/

section MainTheorem

/-- Large-alphabet asymptotic lower bound for `(n / (n - 1))`-free growth rates (`2 ≤ n`):
`α(k, n / (n - 1)) ≥ k + 1 - n - (n - 1) / k + O(1 / k^2)` as `k → ∞`. -/
theorem taylorexpansion {n : ℕ} (hn : 2 ≤ n) :
    ∃ r : ℕ → ℝ, r =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        (k : ℝ) + 1 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ) + r k ≤
          Language.powerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) :=
  exists_isBigO_add_le_of_eventually_firstRadicalBound_le
    ((eventually_radical_threshold n).mono fun _ hk ↦
      firstRadicalBound_le_powerFreeGrowthRate hn hk)

/-- Repaired large-alphabet asymptotic lower bound for `(n / (n - 1))^+`-free growth rates
(`2 ≤ n`): `α(k, (n / (n - 1))^+) ≥ k + 2 - n - (n - 1) / k + O(1 / k^2)` as `k → ∞`. -/
theorem taylorexpansion_strict {n : ℕ} (hn : 2 ≤ n) :
    ∃ r : ℕ → ℝ, r =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        (k : ℝ) + 2 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ) + r k ≤
          Language.strictPowerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) :=
  exists_isBigO_add_le_of_eventually_secondRadicalBound_le
    ((eventually_radical_threshold n).mono fun _ hk ↦
      secondRadicalBound_le_strictPowerFreeGrowthRate hn hk)

/-- Main lower-bound theorem: for every integer `n ≥ 2`, as `k → ∞`, both
`α(k, n / (n - 1)) ≥ k + 1 - n - (n - 1) / k + O(1 / k^2)` and
`α(k, (n / (n - 1))^+) ≥ k + 2 - n - (n - 1) / k + O(1 / k^2)` hold. -/
theorem mainth {n : ℕ} (hn : 2 ≤ n) :
    (∃ r : ℕ → ℝ, r =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        (k : ℝ) + 1 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ) + r k ≤
          Language.powerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1))) ∧
    (∃ r : ℕ → ℝ, r =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        (k : ℝ) + 2 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ) + r k ≤
          Language.strictPowerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1))) :=
  ⟨taylorexpansion hn, taylorexpansion_strict hn⟩

/-- Alphabet `{1, ..., k}` (`↥(Finset.Icc 1 k)`) formulation of `mainth`. -/
theorem mainth_Icc {n : ℕ} (hn : 2 ≤ n) :
    (∃ r : ℕ → ℝ, r =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        (k : ℝ) + 1 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ) + r k ≤
          (Language.powerFree ↥(Finset.Icc 1 k) ((n : ℝ) / ((n : ℝ) - 1))).growthRate) ∧
    (∃ r : ℕ → ℝ, r =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        (k : ℝ) + 2 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ) + r k ≤
          (Language.strictPowerFree ↥(Finset.Icc 1 k)
            ((n : ℝ) / ((n : ℝ) - 1))).growthRate) := by
  simpa only [Language.powerFree_growthRate_Icc, Language.strictPowerFree_growthRate_Icc] using
    mainth hn

private lemma exists_const_sub_le_of_isBigO_add_le {f g : ℕ → ℝ}
    (h : ∃ r : ℕ → ℝ, r =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) ∧
      ∀ᶠ k : ℕ in Filter.atTop, g k + r k ≤ f k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop, g k - C / (k : ℝ) ^ 2 ≤ f k := by
  rcases h with ⟨r, hrO, hge⟩
  obtain ⟨C, hC_bound⟩ := hrO.bound
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  filter_upwards [hge, hC_bound] with k hgk hkb
  have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ) ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg] at hkb
  have hle_max : |r k| ≤ max C 0 * ((1 : ℝ) / (k : ℝ) ^ 2) :=
    hkb.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hnonneg)
  have hneg : -(max C 0 / (k : ℝ) ^ 2) ≤ r k := by
    have h1 : -r k ≤ |r k| := neg_le_abs (r k)
    rw [mul_one_div] at hle_max
    linarith
  linarith

/-- Explicit-constant form of `taylorexpansion`: there exists `C ≥ 0` such that eventually
`k + 1 - n - (n - 1) / k - C / k^2 ≤ α(k, n / (n - 1))`. -/
theorem exists_const_powerFreeGrowthRate_ge {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        (k : ℝ) + 1 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ) - C / (k : ℝ) ^ 2 ≤
          Language.powerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) :=
  exists_const_sub_le_of_isBigO_add_le (taylorexpansion hn)

/-- Explicit-constant form of `taylorexpansion_strict`: there exists `C ≥ 0` such that eventually
`k + 2 - n - (n - 1) / k - C / k^2 ≤ α(k, (n / (n - 1))^+)`. -/
theorem exists_const_strictPowerFreeGrowthRate_ge {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k : ℕ in Filter.atTop,
        (k : ℝ) + 2 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ) - C / (k : ℝ) ^ 2 ≤
          Language.strictPowerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) :=
  exists_const_sub_le_of_isBigO_add_le (taylorexpansion_strict hn)

end MainTheorem

/-! ### 3. 2-Tail-Bounded Power-Free Growth Rates -/

section BoundedTailGrowth

/-- Growth rate `α'(k, β)` of `k`-letter words avoiding `β`-powers of repetition tail at most
`2`. -/
noncomputable def alphaPrime (k : ℕ) (β : ℝ) : ℝ :=
  Language.boundedTailPowerFreeGrowthRate k 2 β

/-- Unfolding identity for `alphaPrime`. -/
lemma alphaPrime_def (k : ℕ) (β : ℝ) :
    alphaPrime k β = Language.boundedTailPowerFreeGrowthRate k 2 β := rfl

/-- Growth rate `α'(k, β^+)` of `k`-letter words avoiding `β^+`-powers of repetition tail at most
`2`. -/
noncomputable def alphaPrimePlus (k : ℕ) (β : ℝ) : ℝ :=
  Language.boundedTailStrictPowerFreeGrowthRate k 2 β

/-- Unfolding identity for `alphaPrimePlus`. -/
lemma alphaPrimePlus_def (k : ℕ) (β : ℝ) :
    alphaPrimePlus k β = Language.boundedTailStrictPowerFreeGrowthRate k 2 β := rfl

/-- Avoiding all `β`-powers is stronger than avoiding only those of tail length at most `2`, so
`α(k, β) ≤ α'(k, β)`. -/
theorem powerFreeGrowthRate_le_alphaPrime (k : ℕ) (β : ℝ) :
    Language.powerFreeGrowthRate k β ≤ alphaPrime k β :=
  Language.powerFreeGrowthRate_le_boundedTailPowerFreeGrowthRate k 2 β

/-- Avoiding all `β^+`-powers is stronger than avoiding only those of tail length at most `2`, so
`α(k, β^+) ≤ α'(k, β^+)`. -/
theorem strictPowerFreeGrowthRate_le_alphaPrimePlus (k : ℕ) (β : ℝ) :
    Language.strictPowerFreeGrowthRate k β ≤ alphaPrimePlus k β :=
  Language.strictPowerFreeGrowthRate_le_boundedTailStrictPowerFreeGrowthRate k 2 β

/-- Extended 2-tail-bounded power-free growth rate on `PowerThreshold`. -/
noncomputable def alphaPrimeExt (k : ℕ) : PowerThreshold → ℝ
  | .exact β => alphaPrime k β
  | .plus β => alphaPrimePlus k β

/-- Unfolding identity for `alphaPrimeExt`. -/
lemma alphaPrimeExt_def (k : ℕ) (t : PowerThreshold) :
    alphaPrimeExt k t = match t with
      | .exact β => alphaPrime k β
      | .plus β => alphaPrimePlus k β := by
  cases t <;> rfl

@[simp, grind =] lemma alphaPrimeExt_exact (k : ℕ) (β : ℝ) :
    alphaPrimeExt k (PowerThreshold.exact β) = alphaPrime k β := rfl

@[simp, grind =] lemma alphaPrimeExt_plus (k : ℕ) (β : ℝ) :
    alphaPrimeExt k (PowerThreshold.plus β) = alphaPrimePlus k β := rfl

/-- Monotonicity of `alphaPrimeExt k` with respect to the extended threshold order. -/
theorem alphaPrimeExt_monotone (k : ℕ) : Monotone (alphaPrimeExt k) := by
  intro a b hab
  cases a with
  | exact x =>
    cases b with
    | exact y =>
      rw [exact_le_exact_iff] at hab
      exact Language.boundedTailPowerFreeGrowthRate_mono_right hab
    | plus y =>
      rw [exact_le_plus_iff] at hab
      exact (Language.boundedTailPowerFreeGrowthRate_mono_right hab).trans
        (Language.boundedTailPowerFreeGrowthRate_le_boundedTailStrictPowerFreeGrowthRate k 2 y)
  | plus x =>
    cases b with
    | exact y =>
      rw [plus_le_exact_iff] at hab
      exact Language.boundedTailStrictPowerFreeGrowthRate_le_boundedTailPowerFreeGrowthRate_of_lt
        hab
    | plus y =>
      rw [plus_le_plus_iff] at hab
      exact Language.boundedTailStrictPowerFreeGrowthRate_mono_right hab

/-- Pointwise dominance `alphaExt k t ≤ alphaPrimeExt k t` on all extended thresholds. -/
theorem alphaExt_le_alphaPrimeExt (k : ℕ) (t : PowerThreshold) :
    alphaExt k t ≤ alphaPrimeExt k t := by
  cases t with
  | exact β => exact powerFreeGrowthRate_le_alphaPrime k β
  | plus β => exact strictPowerFreeGrowthRate_le_alphaPrimePlus k β

end BoundedTailGrowth

/-! ### 4. Conjectural Implications and $O(1 / k^2)$-Tightness -/

section ConjecturalImplications

private lemma isBigO_of_eventually_between {u l m w : ℕ → ℝ}
    (hl : l =O[Filter.atTop] w) (hm : m =O[Filter.atTop] w)
    (hbtw : ∀ᶠ k : ℕ in Filter.atTop, l k ≤ u k ∧ u k ≤ m k) :
    u =O[Filter.atTop] w := by
  obtain ⟨C, hC⟩ := (hl.norm_left.add hm.norm_left).bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC, hbtw] with k hk ⟨hlk, hmk⟩
  have habs : ‖u k‖ ≤ ‖‖l k‖ + ‖m k‖‖ := by
    have hsum_nonneg : (0 : ℝ) ≤ |l k| + |m k| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hsum_nonneg]
    exact abs_le.mpr ⟨by linarith [neg_abs_le (l k), abs_nonneg (m k)],
      by linarith [le_abs_self (m k), abs_nonneg (l k)]⟩
  exact habs.trans hk

/-- Assuming `Language.RosenfeldBoundedTailGrowthConjecture`, for every `n ≥ 2` the
non-strict growth rate satisfies `α(k, n / (n - 1)) = k + 1 - n - (n - 1) / k + O(1 / k^2)`. -/
theorem powerFreeGrowthRate_sub_isBigO_of_rosenfeldConjecture
    (h : Language.RosenfeldBoundedTailGrowthConjecture) {n : ℕ} (hn : 2 ≤ n) :
    (fun k : ℕ ↦
      Language.powerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) -
        ((k : ℝ) + 1 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ))) =O[Filter.atTop]
      (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
  rcases taylorexpansion hn with ⟨r, hrO, hge⟩
  have hm := (h n hn).1
  refine isBigO_of_eventually_between hrO hm ?_
  filter_upwards [hge] with k hk
  exact ⟨by linarith, sub_le_sub_right (powerFreeGrowthRate_le_alphaPrime k _) _⟩

/-- Assuming `Language.RosenfeldBoundedTailGrowthConjecture`, for every `n ≥ 2` the strict
growth rate satisfies `α(k, (n / (n - 1))^+) = k + 2 - n - (n - 1) / k + O(1 / k^2)`. -/
theorem strictPowerFreeGrowthRate_sub_isBigO_of_rosenfeldConjecture
    (h : Language.RosenfeldBoundedTailGrowthConjecture) {n : ℕ} (hn : 2 ≤ n) :
    (fun k : ℕ ↦
      Language.strictPowerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) -
        ((k : ℝ) + 2 - (n : ℝ) - ((n : ℝ) - 1) / (k : ℝ))) =O[Filter.atTop]
      (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
  rcases taylorexpansion_strict hn with ⟨r, hrO, hge⟩
  have hm := (h n hn).2
  refine isBigO_of_eventually_between hrO hm ?_
  filter_upwards [hge] with k hk
  exact ⟨by linarith, sub_le_sub_right (strictPowerFreeGrowthRate_le_alphaPrimePlus k _) _⟩

/-- Rosenfeld's 2-tail-bounded conjecture implies Shur's conjecture via the unconditional
asymptotic lower bounds of `mainth` and the pointwise inequality `α ≤ α'`. -/
theorem shurConjecture_of_rosenfeldBoundedTailConjecture
    (h : Language.RosenfeldBoundedTailGrowthConjecture) :
    Language.ShurPowerFreeGrowthConjecture :=
  fun _ hn ↦
    ⟨powerFreeGrowthRate_sub_isBigO_of_rosenfeldConjecture h (by omega),
      strictPowerFreeGrowthRate_sub_isBigO_of_rosenfeldConjecture h (by omega)⟩

/-- Under Shur's conjecture, `firstRadicalBound k n` is tight up to `O(1 / k^2)` for all
`3 ≤ n`. -/
theorem powerFreeGrowthRate_sub_firstRadicalBound_isBigO_of_shurConjecture
    (h : Language.ShurPowerFreeGrowthConjecture) {n : ℕ} (hn : 3 ≤ n) :
    (fun k : ℕ ↦
      Language.powerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) - firstRadicalBound k n)
      =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
  refine ((h n hn).1.sub (firstRadicalBound_sub_isBigO n)).congr (fun k ↦ ?_) (fun _ ↦ rfl)
  ring

/-- Under Shur's conjecture, `secondRadicalBound k n` is tight up to `O(1 / k^2)` for all
`3 ≤ n`. -/
theorem strictPowerFreeGrowthRate_sub_secondRadicalBound_isBigO_of_shurConjecture
    (h : Language.ShurPowerFreeGrowthConjecture) {n : ℕ} (hn : 3 ≤ n) :
    (fun k : ℕ ↦
      Language.strictPowerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) - secondRadicalBound k n)
      =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
  refine ((h n hn).2.sub (secondRadicalBound_sub_isBigO n)).congr (fun k ↦ ?_) (fun _ ↦ rfl)
  ring

/-- Under Rosenfeld's 2-tail-bounded conjecture, `firstRadicalBound k n` is tight up to
`O(1 / k^2)` for all `2 ≤ n`. -/
theorem powerFreeGrowthRate_sub_firstRadicalBound_isBigO_of_rosenfeldConjecture
    (h : Language.RosenfeldBoundedTailGrowthConjecture) {n : ℕ} (hn : 2 ≤ n) :
    (fun k : ℕ ↦
      Language.powerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) - firstRadicalBound k n)
      =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
  refine ((powerFreeGrowthRate_sub_isBigO_of_rosenfeldConjecture h hn).sub
    (firstRadicalBound_sub_isBigO n)).congr (fun k ↦ ?_) (fun _ ↦ rfl)
  ring

/-- Under Rosenfeld's 2-tail-bounded conjecture, `secondRadicalBound k n` is tight up to
`O(1 / k^2)` for all `2 ≤ n`. -/
theorem strictPowerFreeGrowthRate_sub_secondRadicalBound_isBigO_of_rosenfeldConjecture
    (h : Language.RosenfeldBoundedTailGrowthConjecture) {n : ℕ} (hn : 2 ≤ n) :
    (fun k : ℕ ↦
      Language.strictPowerFreeGrowthRate k ((n : ℝ) / ((n : ℝ) - 1)) - secondRadicalBound k n)
      =O[Filter.atTop] (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) := by
  refine ((strictPowerFreeGrowthRate_sub_isBigO_of_rosenfeldConjecture h hn).sub
    (secondRadicalBound_sub_isBigO n)).congr (fun k ↦ ?_) (fun _ ↦ rfl)
  ring

end ConjecturalImplications

/-! ### 5. Intended-Domain Concrete Benchmark Evaluations -/

section Benchmarks

/-- Concrete radical lower bound at `k = 7, n = 3`:
`3 + Real.sqrt 2 ≤ α(7, 3 / 2)`. -/
theorem three_add_sqrt_two_le_powerFreeGrowthRate_seven_three_halves :
    3 + Real.sqrt 2 ≤ Language.powerFreeGrowthRate 7 (3 / 2 : ℝ) := by
  have h32 : (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) := by norm_num
  rw [h32, ← firstRadicalBound_seven_three]
  exact firstRadicalBound_le_powerFreeGrowthRate (k := 7) (n := 3) (by omega)
    radical_threshold_seven_three

/-- Concrete numeric lower bound at `k = 7, n = 3`: `4.41 ≤ α(7, 3 / 2)`. -/
theorem numeric_le_powerFreeGrowthRate_seven_three_halves :
    (441 / 100 : ℝ) ≤ Language.powerFreeGrowthRate 7 (3 / 2 : ℝ) := by
  have hsqrt : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith [three_add_sqrt_two_le_powerFreeGrowthRate_seven_three_halves]

/-- Concrete radical lower bound at `k = 7, n = 3` for strict `(3 / 2)^+`-free words:
`(7 + Real.sqrt 17) / 2 ≤ α(7, (3 / 2)^+)`. -/
theorem seven_add_sqrt_seventeen_div_two_le_strictPowerFreeGrowthRate_seven_three_halves :
    (7 + Real.sqrt 17) / 2 ≤ Language.strictPowerFreeGrowthRate 7 (3 / 2 : ℝ) := by
  have h32 : (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) := by norm_num
  have hval : secondRadicalBound 7 3 = (7 + Real.sqrt 17) / 2 := by
    rw [secondRadicalBound_def]
    have hrad :
        5 + 2 * (7 : ℝ) + (7 : ℝ) ^ 2 - 2 * (3 + (7 : ℝ)) * (3 : ℝ) + (3 : ℝ) ^ 2 = 17 := by
      norm_num
    rw [Nat.cast_ofNat, Nat.cast_ofNat, hrad]
    ring
  rw [h32, ← hval]
  exact secondRadicalBound_le_strictPowerFreeGrowthRate (k := 7) (n := 3) (by omega)
    radical_threshold_seven_three

/-- Concrete numeric lower bound at `k = 7, n = 3`: `5.56 ≤ α(7, (3 / 2)^+)`. -/
theorem numeric_le_strictPowerFreeGrowthRate_seven_three_halves :
    (556 / 100 : ℝ) ≤ Language.strictPowerFreeGrowthRate 7 (3 / 2 : ℝ) := by
  have hsqrt : (412 / 100 : ℝ) ≤ Real.sqrt 17 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith [seven_add_sqrt_seventeen_div_two_le_strictPowerFreeGrowthRate_seven_three_halves]

/-- Concrete radical lower bound for 6-letter square-free words (`n = 2`):
`3 + Real.sqrt 3 ≤ α(6, 2)`. -/
theorem three_add_sqrt_three_le_powerFreeGrowthRate_six_two :
    3 + Real.sqrt 3 ≤ Language.powerFreeGrowthRate 6 2 := by
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) := by norm_num
  rw [h2, ← firstRadicalBound_six_two]
  exact firstRadicalBound_le_powerFreeGrowthRate (k := 6) (n := 2) (by omega)
    radical_threshold_six_two

/-- Concrete radical lower bound for 5-letter overlap-free words (`n = 2`, sharp threshold
`2 + 2 * Real.sqrt 3 ≤ 5 + 1`): `3 + Real.sqrt 3 ≤ α(5, 2^+)`. -/
theorem three_add_sqrt_three_le_strictPowerFreeGrowthRate_five_two :
    3 + Real.sqrt 3 ≤ Language.strictPowerFreeGrowthRate 5 2 := by
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1) := by norm_num
  have hk : ((2 : ℕ) : ℝ) + 2 * Real.sqrt (((2 : ℕ) : ℝ) + 1) ≤ ((5 : ℕ) : ℝ) + 1 := by
    simpa only [Nat.cast_ofNat, show (5 : ℝ) + 1 = 6 by norm_num] using radical_threshold_six_two
  rw [h2, ← secondRadicalBound_five_two]
  exact secondRadicalBound_le_strictPowerFreeGrowthRate_of_succ_le (k := 5) (n := 2) (by omega) hk

end Benchmarks

end Papers.arxiv_2008_05192
