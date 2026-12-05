module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Curious convergent
   series of integers with missing digits", arXiv:2006.13345v5, https://arxiv.org/abs/2006.13345.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2006_13345.BlockCounting
public import Papers.arxiv_2006_13345.DensitySeries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Bounded-Quotient Convergence and Divergence Criteria

This module formalizes Theorem 1 from Section 2 of Melvyn B. Nathanson, *"Curious convergent
series of integers with missing digits"* (`arXiv:2006.13345v5`, `main.tex`):

- **Convergence regime (Eqs. (8), (10))**:
  `hasAsymptoticDensity_zero_and_summable_recip_of_isBoundedQuotients`,
  `summable_recip_of_isBoundedQuotients`, `hasAsymptoticDensity_zero_of_isBoundedQuotients`.
- **Divergence regime (Eqs. (9), (11))**:
  `not_summable_recip_of_isBoundedQuotients`.

## Main declarations

- `Papers.arxiv_2006_13345.hasAsymptoticDensity_zero_and_summable_recip_of_isBoundedQuotients`,
  `Papers.arxiv_2006_13345.summable_recip_of_isBoundedQuotients`,
  `Papers.arxiv_2006_13345.hasAsymptoticDensity_zero_of_isBoundedQuotients`
- `Papers.arxiv_2006_13345.not_summable_recip_of_isBoundedQuotients`
- `Papers.arxiv_2006_13345.isBoundedQuotients_converges_and_diverges`

## Source correspondence

- `main.tex` (`arXiv:2006.13345v5`):
  - Section 2, Theorem 1 (Eqs. (7)–(11)):
    `hasAsymptoticDensity_zero_and_summable_recip_of_isBoundedQuotients`,
    `not_summable_recip_of_isBoundedQuotients`,
    `isBoundedQuotients_converges_and_diverges`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `Papers/arxiv_2006_13345/KempnerAndBinary.lean`
(`theorem_converges_proof_step_counterexample`) for the proof-step note on `main.tex` lines
390–401; `not_summable_recip_of_isBoundedQuotients` proves the theorem verbatim via dyadic-block
counting.
-/

public section

open Filter PaperLib
open scoped Topology

namespace Papers.arxiv_2006_13345

/-! ### Convergence regime for bounded quotients -/

section Theorem1Convergence

private theorem one_sub_one_div_rpow_le {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {k m : ℕ}
    (hk : 1 ≤ k)
    (hm : ((1 + δ) * Real.log (k : ℝ)) / Real.log ((d : ℝ) / ((d : ℝ) - 1)) ≤ (m : ℝ)) :
    (1 - 1 / (d : ℝ)) ^ m ≤ 1 / (k : ℝ) ^ (1 + δ) := by
  have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hratio_gt : (1 : ℝ) < (d : ℝ) / ((d : ℝ) - 1) :=
    (one_lt_div hd_sub_pos).mpr (by linarith)
  have hlog_pos : 0 < Real.log ((d : ℝ) / ((d : ℝ) - 1)) := Real.log_pos hratio_gt
  have hr_eq : (1 - 1 / (d : ℝ)) = ((d : ℝ) / ((d : ℝ) - 1))⁻¹ := by
    field_simp
  have hr_pos : 0 < 1 - 1 / (d : ℝ) := by
    rw [hr_eq]
    positivity
  have hr_lt : 1 - 1 / (d : ℝ) < 1 := by
    have hinv_pos : 0 < 1 / (d : ℝ) := by positivity
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let exp0 : ℝ := ((1 + δ) * Real.log (k : ℝ)) / Real.log ((d : ℝ) / ((d : ℝ) - 1))
  have hrpow_mono :
      (1 - 1 / (d : ℝ)) ^ (m : ℝ) ≤ (1 - 1 / (d : ℝ)) ^ exp0 :=
    Real.rpow_le_rpow_of_exponent_ge hr_pos hr_lt.le hm
  have hrpow_nat : (1 - 1 / (d : ℝ)) ^ m = (1 - 1 / (d : ℝ)) ^ (m : ℝ) :=
    (Real.rpow_natCast _ m).symm
  have hrpow_eval : (1 - 1 / (d : ℝ)) ^ exp0 = 1 / (k : ℝ) ^ (1 + δ) := by
    have hlog_r : Real.log (1 - 1 / (d : ℝ)) = -Real.log ((d : ℝ) / ((d : ℝ) - 1)) := by
      rw [hr_eq, Real.log_inv]
    rw [Real.rpow_def_of_pos hr_pos, hlog_r]
    have hprod :
        -Real.log ((d : ℝ) / ((d : ℝ) - 1)) * exp0 = -(1 + δ) * Real.log (k : ℝ) := by
      dsimp only [exp0]
      field_simp [hlog_pos.ne']
    rw [hprod, show -(1 + δ) * Real.log (k : ℝ) = Real.log (k : ℝ) * (-(1 + δ)) by ring,
      ← Real.rpow_def_of_pos hk_pos, Real.rpow_neg hk_pos.le, one_div]
  rw [hrpow_nat, ← hrpow_eval]
  exact hrpow_mono

private theorem block_recip_sum_le_mul_pow {g : ℕ → ℕ} {d : ℕ}
    (hgd : Nat.GAdic.IsBoundedQuotients g d) {I : Set ℕ} {U : ℕ → Finset ℕ}
    (hU : IsProperDigitFilter g I U) (k : ℕ) :
    ∑ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ) ≤
      (d : ℝ) * (1 - 1 / (d : ℝ)) ^ (countingFn I k) := by
  have hg := hgd.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by have := hgd.two_le; omega)
  have hgk_pos : (0 : ℝ) < (g k : ℝ) := Nat.cast_pos.mpr (hg.pos k)
  have hgk1_pos : (0 : ℝ) < (g (k + 1) : ℝ) := Nat.cast_pos.mpr (hg.pos (k + 1))
  have h1 : ∑ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ) ≤
      ((missingDigitsBlock g I U k).card : ℝ) / (g k : ℝ) :=
    sum_missingDigitsBlock_recip_le hg I U k
  have hmul_g : (g k : ℝ) * (Nat.GAdic.quotBase g k : ℝ) = (g (k + 1) : ℝ) := by
    exact_mod_cast hg.mul_quotBase k
  have hdiv_eq :
      ((missingDigitsBlock g I U k).card : ℝ) / (g k : ℝ) =
        (Nat.GAdic.quotBase g k : ℝ) *
          (((missingDigitsBlock g I U k).card : ℝ) / (g (k + 1) : ℝ)) := by
    rw [← hmul_g]
    have hq_ne : (Nat.GAdic.quotBase g k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (hg.quotBase_pos k).ne'
    field_simp [hgk_pos.ne', hq_ne]
  have hcard_bd :
      (((missingDigitsBlock g I U k).card : ℝ) / (g (k + 1) : ℝ)) ≤
        ∏ i ∈ activeRange I (k + 1),
          (1 - ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ)) := by
    rw [← prod_one_sub_card_div_quotBase hg hU k]
    refine div_le_div_of_nonneg_right ?_ hgk1_pos.le
    exact_mod_cast card_missingDigitsBlock_le hg hU k
  have hprod_le :
      ∏ i ∈ activeRange I (k + 1),
          (1 - ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ)) ≤
        (1 - 1 / (d : ℝ)) ^ (countingFn I k) := by
    rw [← card_activeRange_eq_countingFn I k, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · have hiI : i ∈ I := (mem_activeRange_iff.mp hi).2
      have hq_pos : (0 : ℝ) < (Nat.GAdic.quotBase g i : ℝ) :=
        Nat.cast_pos.mpr (hg.quotBase_pos i)
      have hle : ((U i).card : ℝ) ≤ (Nat.GAdic.quotBase g i : ℝ) :=
        Nat.cast_le.mpr (hU.card_lt hiI).le
      have hdiv : ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ) ≤ 1 :=
        (div_le_one hq_pos).mpr hle
      linarith
    · have hiI : i ∈ I := (mem_activeRange_iff.mp hi).2
      have hU_ge : (1 : ℝ) ≤ ((U i).card : ℝ) := by exact_mod_cast hU.one_le_card hiI
      have hq_pos : (0 : ℝ) < (Nat.GAdic.quotBase g i : ℝ) :=
        Nat.cast_pos.mpr (hg.quotBase_pos i)
      have hq_le : (Nat.GAdic.quotBase g i : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (hgd.2 i)
      have hratio : 1 / (d : ℝ) ≤ ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ) :=
        div_le_div₀ (Nat.cast_nonneg _) hU_ge hq_pos hq_le
      linarith
  have hq_le_d : (Nat.GAdic.quotBase g k : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (hgd.2 k)
  have hprod_nonneg :
      0 ≤ ∏ i ∈ activeRange I (k + 1),
        (1 - ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ)) :=
    Finset.prod_nonneg fun i hi ↦ by
      have hiI : i ∈ I := (mem_activeRange_iff.mp hi).2
      have hq_pos : (0 : ℝ) < (Nat.GAdic.quotBase g i : ℝ) :=
        Nat.cast_pos.mpr (hg.quotBase_pos i)
      have hle : ((U i).card : ℝ) ≤ (Nat.GAdic.quotBase g i : ℝ) :=
        Nat.cast_le.mpr (hU.card_lt hiI).le
      linarith [(div_le_one hq_pos).mpr hle]
  calc ∑ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ)
      ≤ ((missingDigitsBlock g I U k).card : ℝ) / (g k : ℝ) := h1
    _ = (Nat.GAdic.quotBase g k : ℝ) *
          (((missingDigitsBlock g I U k).card : ℝ) / (g (k + 1) : ℝ)) := hdiv_eq
    _ ≤ (Nat.GAdic.quotBase g k : ℝ) *
          ∏ i ∈ activeRange I (k + 1),
            (1 - ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard_bd (Nat.cast_nonneg _)
    _ ≤ (d : ℝ) *
          ∏ i ∈ activeRange I (k + 1),
            (1 - ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ)) :=
        mul_le_mul_of_nonneg_right hq_le_d hprod_nonneg
    _ ≤ (d : ℝ) * (1 - 1 / (d : ℝ)) ^ (countingFn I k) :=
        mul_le_mul_of_nonneg_left hprod_le hd_pos.le

/-- If `g` has `d`-bounded quotients, `U` is a proper digit filter on `I`, and there exist
`δ > 0` and `k₀` such that `countingFn I k ≥ (1 + δ) * log k / log (d / (d - 1))` for all
`k ≥ k₀`, then `missingDigitsSet g I U` has asymptotic density zero and its harmonic series
converges. -/
theorem hasAsymptoticDensity_zero_and_summable_recip_of_isBoundedQuotients
    {g : ℕ → ℕ} {d : ℕ} (hgd : Nat.GAdic.IsBoundedQuotients g d)
    {I : Set ℕ} {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U)
    {δ : ℝ} (hδ : 0 < δ) {k₀ : ℕ}
    (hI : ∀ k ≥ k₀,
      ((1 + δ) * Real.log (k : ℝ)) / Real.log ((d : ℝ) / ((d : ℝ) - 1)) ≤
        (countingFn I k : ℝ)) :
    ProbabilityTheory.HasAsymptoticDensity (missingDigitsSet g I U) 0 ∧
      Summable (fun a : missingDigitsSet g I U ↦ (1 : ℝ) / (a : ℝ)) := by
  have hg := hgd.1
  have hd_two := hgd.two_le
  let k₁ : ℕ := max k₀ 1
  have hp_summable : Summable (fun k : ℕ ↦ (d : ℝ) * (1 / (k : ℝ) ^ (1 + δ))) :=
    (Real.summable_one_div_nat_rpow.mpr (by linarith)).mul_left (d : ℝ)
  have htail_maj :
      Summable (fun k : ℕ ↦ (d : ℝ) * (1 / ((k + k₁ : ℕ) : ℝ) ^ (1 + δ))) :=
    (summable_nat_add_iff k₁).mpr hp_summable
  have htail_sum :
      Summable (fun k : ℕ ↦ ∑ a ∈ missingDigitsBlock g I U (k + k₁), (1 : ℝ) / (a : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      (fun k ↦ ?_) htail_maj
    have hk_ge_k₀ : k₀ ≤ k + k₁ := le_trans (le_max_left k₀ 1) (Nat.le_add_left k₁ k)
    have hk_ge_one : 1 ≤ k + k₁ := le_trans (le_max_right k₀ 1) (Nat.le_add_left k₁ k)
    have hpow_le : (1 - 1 / (d : ℝ)) ^ (countingFn I (k + k₁)) ≤
        1 / ((k + k₁ : ℕ) : ℝ) ^ (1 + δ) :=
      one_sub_one_div_rpow_le hd_two hk_ge_one (hI (k + k₁) hk_ge_k₀)
    have hblock := block_recip_sum_le_mul_pow hgd hU (k + k₁)
    exact hblock.trans (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg d))
  have hsum : Summable (fun a : missingDigitsSet g I U ↦ (1 : ℝ) / (a : ℝ)) :=
    (summable_recip_missingDigitsSet_iff_tail hg I U k₁).mpr htail_sum
  exact ⟨hasAsymptoticDensity_zero_of_summable_recip hsum, hsum⟩

/-- Harmonic-series convergence under `d`-bounded quotients and logarithmic lower bound on
`countingFn I k`. -/
theorem summable_recip_of_isBoundedQuotients
    {g : ℕ → ℕ} {d : ℕ} (hgd : Nat.GAdic.IsBoundedQuotients g d)
    {I : Set ℕ} {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U)
    {δ : ℝ} (hδ : 0 < δ) {k₀ : ℕ}
    (hI : ∀ k ≥ k₀,
      ((1 + δ) * Real.log (k : ℝ)) / Real.log ((d : ℝ) / ((d : ℝ) - 1)) ≤
        (countingFn I k : ℝ)) :
    Summable (fun a : missingDigitsSet g I U ↦ (1 : ℝ) / (a : ℝ)) :=
  (hasAsymptoticDensity_zero_and_summable_recip_of_isBoundedQuotients hgd hU hδ hI).2

/-- Asymptotic-density-zero conclusion under `d`-bounded quotients and logarithmic lower bound on
`countingFn I k`. -/
theorem hasAsymptoticDensity_zero_of_isBoundedQuotients
    {g : ℕ → ℕ} {d : ℕ} (hgd : Nat.GAdic.IsBoundedQuotients g d)
    {I : Set ℕ} {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U)
    {δ : ℝ} (hδ : 0 < δ) {k₀ : ℕ}
    (hI : ∀ k ≥ k₀,
      ((1 + δ) * Real.log (k : ℝ)) / Real.log ((d : ℝ) / ((d : ℝ) - 1)) ≤
        (countingFn I k : ℝ)) :
    ProbabilityTheory.HasAsymptoticDensity (missingDigitsSet g I U) 0 :=
  (hasAsymptoticDensity_zero_and_summable_recip_of_isBoundedQuotients hgd hU hδ hI).1

end Theorem1Convergence

/-! ### Divergence regime for bounded quotients -/

section Theorem1Divergence

private theorem one_div_pow_ge_inv_rpow {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} {k m : ℕ} (hk : 2 ≤ k)
    (hm : (m : ℝ) ≤ ((1 - δ) * Real.log (k : ℝ)) / Real.log (d : ℝ)) :
    1 / (k : ℝ) ^ (1 - δ) ≤ (1 / (d : ℝ)) ^ m := by
  have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinv_pos : 0 < 1 / (d : ℝ) := by positivity
  have hinv_le : 1 / (d : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let exp0 : ℝ := ((1 - δ) * Real.log (k : ℝ)) / Real.log (d : ℝ)
  have hrpow_mono : (1 / (d : ℝ)) ^ exp0 ≤ (1 / (d : ℝ)) ^ (m : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hinv_pos hinv_le hm
  have hrpow_nat : (1 / (d : ℝ)) ^ m = (1 / (d : ℝ)) ^ (m : ℝ) := (Real.rpow_natCast _ m).symm
  have hrpow_eval : (1 / (d : ℝ)) ^ exp0 = 1 / (k : ℝ) ^ (1 - δ) := by
    rw [one_div, Real.rpow_def_of_pos (by positivity), Real.log_inv]
    have hprod : -Real.log (d : ℝ) * exp0 = -(1 - δ) * Real.log (k : ℝ) := by
      dsimp only [exp0]
      field_simp [hlogd_pos.ne']
    rw [hprod, show -(1 - δ) * Real.log (k : ℝ) = Real.log (k : ℝ) * (-(1 - δ)) by ring,
      ← Real.rpow_def_of_pos hk_pos, Real.rpow_neg hk_pos.le, one_div]
  rw [hrpow_nat, ← hrpow_eval]
  exact hrpow_mono

private theorem nonempty_block_recip_ge {g : ℕ → ℕ} {d : ℕ}
    (hgd : Nat.GAdic.IsBoundedQuotients g d) {I : Set ℕ} {U : ℕ → Finset ℕ}
    (hU : IsProperDigitFilter g I U) {k : ℕ} (hne : (missingDigitsBlock g I U k).Nonempty) :
    (1 / 2 : ℝ) * (1 / (d : ℝ)) ^ (countingFn I k) ≤
      ∑ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ) := by
  have hg := hgd.1
  have hgk1_pos : (0 : ℝ) < (g (k + 1) : ℝ) := Nat.cast_pos.mpr (hg.pos (k + 1))
  have htwo := (card_missingDigitsBlock_le_and_le_two_mul hg hU hne).2
  have htwo_cast :
      (((∏ i ∈ activeRange I (k + 1), (Nat.GAdic.quotBase g i - (U i).card)) *
          (∏ i ∈ inactiveRange I (k + 1), Nat.GAdic.quotBase g i) : ℕ) : ℝ) ≤
        2 * ((missingDigitsBlock g I U k).card : ℝ) := by
    exact_mod_cast htwo
  have hdiv_le :
      (1 / 2 : ℝ) *
          (∏ i ∈ activeRange I (k + 1),
            (1 - ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ))) ≤
        ((missingDigitsBlock g I U k).card : ℝ) / (g (k + 1) : ℝ) := by
    rw [← prod_one_sub_card_div_quotBase hg hU k]
    have hstep := div_le_div_of_nonneg_right htwo_cast hgk1_pos.le
    linarith [show (2 * ((missingDigitsBlock g I U k).card : ℝ)) / (g (k + 1) : ℝ) =
      2 * (((missingDigitsBlock g I U k).card : ℝ) / (g (k + 1) : ℝ)) by ring]
  have hprod_ge :
      (1 / (d : ℝ)) ^ (countingFn I k) ≤
        ∏ i ∈ activeRange I (k + 1),
          (1 - ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ)) := by
    rw [← card_activeRange_eq_countingFn I k, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i hi ↦ ?_)
    have hiI : i ∈ I := (mem_activeRange_iff.mp hi).2
    have hq_pos : (0 : ℝ) < (Nat.GAdic.quotBase g i : ℝ) :=
      Nat.cast_pos.mpr (hg.quotBase_pos i)
    have hq_le : (Nat.GAdic.quotBase g i : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (hgd.2 i)
    have hrem_pos : 1 ≤ Nat.GAdic.quotBase g i - (U i).card := hU.one_le_quotBase_sub_card hiI
    have hU_le : (U i).card ≤ Nat.GAdic.quotBase g i := (hU.card_lt hiI).le
    have hrem_eq :
        1 - ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ) =
          ((Nat.GAdic.quotBase g i - (U i).card : ℕ) : ℝ) / (Nat.GAdic.quotBase g i : ℝ) := by
      rw [Nat.cast_sub hU_le, sub_div, div_self hq_pos.ne']
    rw [hrem_eq]
    have h1_le : (1 : ℝ) ≤ ((Nat.GAdic.quotBase g i - (U i).card : ℕ) : ℝ) := by
      exact_mod_cast hrem_pos
    exact div_le_div₀ (Nat.cast_nonneg _) h1_le hq_pos hq_le
  calc (1 / 2 : ℝ) * (1 / (d : ℝ)) ^ (countingFn I k)
      ≤ (1 / 2 : ℝ) *
          ∏ i ∈ activeRange I (k + 1),
            (1 - ((U i).card : ℝ) / (Nat.GAdic.quotBase g i : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod_ge (by norm_num)
    _ ≤ ((missingDigitsBlock g I U k).card : ℝ) / (g (k + 1) : ℝ) := hdiv_le
    _ ≤ ∑ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ) :=
        le_sum_missingDigitsBlock_recip hg I U k

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog : 1 < Real.log 4 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h1
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

private theorem log_two_mul_div_log_two_le_half {M : ℕ} (hM : 128 ≤ M) :
    Real.log ((2 * M : ℕ) : ℝ) / Real.log 2 ≤ (M : ℝ) / 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h2M_pos : (0 : ℝ) < (2 * M : ℝ) := by positivity
  have hsqrt_pos : 0 < √(2 * M : ℝ) := Real.sqrt_pos.mpr h2M_pos
  have hlog_sqrt : Real.log ((2 * M : ℕ) : ℝ) = 2 * Real.log √(2 * M : ℝ) := by
    have hcast : ((2 * M : ℕ) : ℝ) = √(2 * M : ℝ) ^ 2 := by
      push_cast
      exact (Real.sq_sqrt h2M_pos.le).symm
    rw [hcast, Real.log_pow]
    norm_num
  have hlog_le_sqrt : Real.log √(2 * M : ℝ) ≤ √(2 * M : ℝ) :=
    (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
  have hsqrt_le : 4 * √(2 * M : ℝ) ≤ (M : ℝ) / 2 := by
    have hsq_le : (4 * √(2 * M : ℝ)) ^ 2 ≤ ((M : ℝ) / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h2M_pos.le]
      have hM_real : (128 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      nlinarith
    nlinarith [Real.sqrt_nonneg (2 * M : ℝ)]
  have hlog2 := half_lt_log_two
  calc Real.log ((2 * M : ℕ) : ℝ) / Real.log 2
      ≤ (2 * √(2 * M : ℝ)) / (1 / 2 : ℝ) := by
        rw [hlog_sqrt]
        exact div_le_div₀ (by positivity) (by linarith) (by norm_num) hlog2.le
    _ = 4 * √(2 * M : ℝ) := by ring
    _ ≤ (M : ℝ) / 2 := hsqrt_le

/-- If `g` has `d`-bounded quotients, `U` is a proper digit filter on `I`, and there exist
`δ > 0` and `k₁` such that `countingFn I k ≤ (1 - δ) * log k / log d` for all `k ≥ k₁`, then
the harmonic series $\sum_{a \in A} 1/a$ diverges. -/
theorem not_summable_recip_of_isBoundedQuotients
    {g : ℕ → ℕ} {d : ℕ} (hgd : Nat.GAdic.IsBoundedQuotients g d)
    {I : Set ℕ} {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U)
    {δ : ℝ} (hδ : 0 < δ) {k₁ : ℕ}
    (hI : ∀ k ≥ k₁,
      (countingFn I k : ℝ) ≤ ((1 - δ) * Real.log (k : ℝ)) / Real.log (d : ℝ)) :
    ¬ Summable (fun a : missingDigitsSet g I U ↦ (1 : ℝ) / (a : ℝ)) := by
  have hg := hgd.1
  have hd_two := hgd.two_le
  have hd_gt : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hlogd_pos : 0 < Real.log (d : ℝ) := Real.log_pos hd_gt
  have hlog2_le_d : Real.log 2 ≤ Real.log (d : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hd_two)
  -- Reduce to `0 < δ' < 1` without loss of generality.
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_lt_one : δ' < 1 := (min_le_right δ (1 / 2)).trans_lt (by norm_num)
  have hI' : ∀ k ≥ max k₁ 1,
      (countingFn I k : ℝ) ≤ ((1 - δ') * Real.log (k : ℝ)) / Real.log (d : ℝ) := by
    intro k hk
    have hk1 : k₁ ≤ k := (le_max_left k₁ 1).trans hk
    have hk_one : 1 ≤ k := (le_max_right k₁ 1).trans hk
    have hlogk_nonneg : 0 ≤ Real.log (k : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hk_one)
    have h1_le : 1 - δ ≤ 1 - δ' := sub_le_sub_left (min_le_left δ (1 / 2)) 1
    refine (hI k hk1).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1_le hlogk_nonneg) hlogd_pos.le
  rw [summable_recip_missingDigitsSet_iff_block hg I U]
  intro hsum
  let S_total : ℝ := ∑' k : ℕ, ∑ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ)
  have hdyadic : ∀ M : ℕ, max k₁ 128 ≤ M →
      ((M : ℝ) / 2) * ((1 / 2 : ℝ) * (1 / (2 * (M : ℝ)) ^ (1 - δ'))) ≤ S_total := by
    intro M hM
    have hM_128 : 128 ≤ M := (le_max_right k₁ 128).trans hM
    have hM_k1 : k₁ ≤ M := (le_max_left k₁ 128).trans hM
    have hM_pos : 0 < M := by omega
    let win := Finset.Ico M (2 * M)
    let good := win.filter fun k ↦ (missingDigitsBlock g I U k).Nonempty
    let bad := win.filter fun k ↦ missingDigitsBlock g I U k = ∅
    have hbad_sub : bad ⊆ activeRange I (2 * M + 1) := by
      intro k hk
      have hk_mem := Finset.mem_filter.mp hk
      have hk_ico := Finset.mem_Ico.mp hk_mem.1
      have hk_empty : missingDigitsBlock g I U k = ∅ := hk_mem.2
      have hkI : k ∈ I := ((missingDigitsBlock_eq_empty_iff hg hU k).mp hk_empty).1
      exact mem_activeRange_iff.mpr ⟨by omega, hkI⟩
    have hbad_card_le : (bad.card : ℝ) ≤ (M : ℝ) / 2 := by
      have h1 : bad.card ≤ (activeRange I (2 * M + 1)).card := Finset.card_le_card hbad_sub
      rw [card_activeRange_eq_countingFn] at h1
      have h2 : (countingFn I (2 * M) : ℝ) ≤
          ((1 - δ') * Real.log ((2 * M : ℕ) : ℝ)) / Real.log (d : ℝ) :=
        hI' (2 * M) (max_le (by omega) (by omega))
      have hlog_2M_nonneg : 0 ≤ Real.log ((2 * M : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * M))
      have h3 : ((1 - δ') * Real.log ((2 * M : ℕ) : ℝ)) / Real.log (d : ℝ) ≤
          Real.log ((2 * M : ℕ) : ℝ) / Real.log 2 := by
        calc ((1 - δ') * Real.log ((2 * M : ℕ) : ℝ)) / Real.log (d : ℝ)
            ≤ (1 * Real.log ((2 * M : ℕ) : ℝ)) / Real.log (d : ℝ) := by
              refine div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith) hlog_2M_nonneg) hlogd_pos.le
          _ = Real.log ((2 * M : ℕ) : ℝ) / Real.log (d : ℝ) := by rw [one_mul]
          _ ≤ Real.log ((2 * M : ℕ) : ℝ) / Real.log 2 :=
              div_le_div_of_nonneg_left hlog_2M_nonneg (Real.log_pos (by norm_num)) hlog2_le_d
      exact (Nat.cast_le (α := ℝ).mpr h1).trans
        (h2.trans (h3.trans (log_two_mul_div_log_two_le_half hM_128)))
    have hpart_card : good.card + bad.card = M := by
      classical
      have hunion : good ∪ bad = win := by
        ext k
        simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.nonempty_iff_ne_empty]
        tauto
      have hdisj : Disjoint good bad := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have hne := (Finset.mem_filter.mp hk1).2
        have heq := (Finset.mem_filter.mp hk2).2
        exact hne.ne_empty heq
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Nat.card_Ico]
      omega
    have hgood_card : (M : ℝ) / 2 ≤ (good.card : ℝ) := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hpart_card
      push_cast at hcast
      linarith
    have hgood_term : ∀ k ∈ good,
        (1 / 2 : ℝ) * (1 / (2 * (M : ℝ)) ^ (1 - δ')) ≤
          ∑ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ) := by
      intro k hk
      have hk_mem := Finset.mem_filter.mp hk
      have hk_ico := Finset.mem_Ico.mp hk_mem.1
      have hk_ge_two : 2 ≤ k := by omega
      have hk_ge_max : max k₁ 1 ≤ k := max_le (by omega) (by omega)
      have hk_le_2M : (k : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hk_ico.2.le
      have h1 : (1 / 2 : ℝ) * (1 / (k : ℝ) ^ (1 - δ')) ≤
          ∑ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ) := by
        have hpow := one_div_pow_ge_inv_rpow hd_two hk_ge_two (hI' k hk_ge_max)
        exact (mul_le_mul_of_nonneg_left hpow (by norm_num)).trans
          (nonempty_block_recip_ge hgd hU hk_mem.2)
      have hkr_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hrpow_mono : (k : ℝ) ^ (1 - δ') ≤ (2 * (M : ℝ)) ^ (1 - δ') :=
        Real.rpow_le_rpow hkr_pos.le hk_le_2M (by linarith)
      have hdiv_mono : 1 / (2 * (M : ℝ)) ^ (1 - δ') ≤ 1 / (k : ℝ) ^ (1 - δ') :=
        div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hkr_pos _) hrpow_mono
      exact (mul_le_mul_of_nonneg_left hdiv_mono (by norm_num)).trans h1
    have hsum_good :
        ((M : ℝ) / 2) * ((1 / 2 : ℝ) * (1 / (2 * (M : ℝ)) ^ (1 - δ'))) ≤
          ∑ k ∈ good, ∑ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ) := by
      have hconst := Finset.sum_le_sum hgood_term
      rw [Finset.sum_const, nsmul_eq_mul] at hconst
      have hterm_nonneg : 0 ≤ (1 / 2 : ℝ) * (1 / (2 * (M : ℝ)) ^ (1 - δ')) := by positivity
      exact (mul_le_mul_of_nonneg_right hgood_card hterm_nonneg).trans hconst
    have hsum_le_total :
        ∑ k ∈ good, ∑ a ∈ missingDigitsBlock g I U k, (1 : ℝ) / (a : ℝ) ≤ S_total :=
      hsum.sum_le_tsum good fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    exact hsum_good.trans hsum_le_total
  have hc_pos : 0 < (1 / (4 * (2 : ℝ) ^ (1 - δ'))) := by positivity
  have htend : Tendsto (fun M : ℕ ↦ (1 / (4 * (2 : ℝ) ^ (1 - δ'))) * (M : ℝ) ^ δ')
      atTop atTop :=
    Tendsto.const_mul_atTop hc_pos ((tendsto_rpow_atTop hδ'_pos).comp tendsto_natCast_atTop_atTop)
  obtain ⟨M, hM_gt, hM_ge⟩ := ((htend.eventually_gt_atTop S_total).and
    (eventually_ge_atTop (max k₁ 128))).exists
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 128 ≤ M := (le_max_right k₁ 128).trans hM_ge
    exact_mod_cast (by omega : 0 < M)
  have heq :
      ((M : ℝ) / 2) * ((1 / 2 : ℝ) * (1 / (2 * (M : ℝ)) ^ (1 - δ'))) =
        (1 / (4 * (2 : ℝ) ^ (1 - δ'))) * (M : ℝ) ^ δ' := by
    rw [Real.mul_rpow (by norm_num) hM_pos.le]
    have hpow_M : (M : ℝ) / (M : ℝ) ^ (1 - δ') = (M : ℝ) ^ δ' := by
      rw [show (M : ℝ) / (M : ℝ) ^ (1 - δ') = (M : ℝ) ^ (1 : ℝ) / (M : ℝ) ^ (1 - δ') by
          rw [Real.rpow_one],
        ← Real.rpow_sub hM_pos]
      ring_nf
    calc ((M : ℝ) / 2) * ((1 / 2 : ℝ) * (1 / ((2 : ℝ) ^ (1 - δ') * (M : ℝ) ^ (1 - δ'))))
        = (1 / (4 * (2 : ℝ) ^ (1 - δ'))) * ((M : ℝ) / (M : ℝ) ^ (1 - δ')) := by ring
      _ = (1 / (4 * (2 : ℝ) ^ (1 - δ'))) * (M : ℝ) ^ δ' := by rw [hpow_M]
  have hle := hdyadic M hM_ge
  rw [heq] at hle
  linarith

end Theorem1Divergence

/-- Combined statement of Theorem 1: for any
$\mathcal{G}$-adic sequence `g` with `d`-bounded quotients and proper digit filter `U` on `I`,
super-critical logarithmic growth of `countingFn I k` yields asymptotic density zero and
harmonic-series convergence, while sub-critical logarithmic growth yields harmonic-series
divergence. -/
theorem isBoundedQuotients_converges_and_diverges
    {g : ℕ → ℕ} {d : ℕ} (hgd : Nat.GAdic.IsBoundedQuotients g d)
    {I : Set ℕ} {U : ℕ → Finset ℕ} (hU : IsProperDigitFilter g I U) :
    (∀ δ : ℝ, 0 < δ → ∀ k₀ : ℕ,
      (∀ k ≥ k₀,
        ((1 + δ) * Real.log (k : ℝ)) / Real.log ((d : ℝ) / ((d : ℝ) - 1)) ≤
          (countingFn I k : ℝ)) →
      ProbabilityTheory.HasAsymptoticDensity (missingDigitsSet g I U) 0 ∧
        Summable (fun a : missingDigitsSet g I U ↦ (1 : ℝ) / (a : ℝ))) ∧
    (∀ δ : ℝ, 0 < δ → ∀ k₁ : ℕ,
      (∀ k ≥ k₁,
        (countingFn I k : ℝ) ≤ ((1 - δ) * Real.log (k : ℝ)) / Real.log (d : ℝ)) →
      ¬ Summable (fun a : missingDigitsSet g I U ↦ (1 : ℝ) / (a : ℝ))) :=
  ⟨fun _ hδ _ hI ↦
    hasAsymptoticDensity_zero_and_summable_recip_of_isBoundedQuotients hgd hU hδ hI,
   fun _ hδ _ hI ↦ not_summable_recip_of_isBoundedQuotients hgd hU hδ hI⟩

end Papers.arxiv_2006_13345
