module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Nikhil S. Mande, Rajat
   Mittal, Tulasimohan Molli, Manaswi Paraashar, Swagato Sanyal, "Tight Chang's-lemma-type
   bounds for Boolean functions", arXiv:2012.02335, https://arxiv.org/abs/2012.02335. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02335.LowerBounds
public import Papers.arxiv_2012_02335.Tightness

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dominating Chang's Lemma Across All Thresholds (`arXiv:2012.02335v2`, Section 7)

This module formalizes Section 7 (`sec:beating changs lemma for all thresholds`, Claim 7.1,
`claim: beating changs lemma for all thresholds for ADtt'`) of `arXiv:2012.02335v2` under standard
Lean axioms: for the diagonal Addressing-of-AND function `AD_{t, t}` with `t = 2^m ≥ 8` (`m ≥ 3`),
`δ(AD_{t, t}) = 1 / t` and all three of the paper's lower bounds (Theorems 1.3, 1.4, and 1.6)
yield `Ω(1 / t)` (`≥ (1/9)/t`, `≥ 2/t`, and `≥ (2/3)/t`), whereas Chang's lemma yields at most
`3 / t^(3/2)` simultaneously across every threshold `x > 0` with `dim(𝒮_x) > 1`.
-/

public section

namespace Papers.arxiv_2012_02335

open Cslib Cslib.BitString Finset PaperLib PaperLib.BooleanFunction
open scoped BigOperators

section BeatingChangForAllThresholds

/-- Claim `claim: beating changs lemma for all thresholds for ADtt'` (`main.tex:2673`, Section 7):
for any `m ≥ 3` (`t = 2^m > 4`), the Boolean function `f = AD_{t, t} = adAnd m m` satisfies:
1. `δ(f) = 1 / t`,
2. For every threshold `x > 0` with `dim(𝒮_x(f)) > 1`, we have `x^2 / dim(𝒮_x(f)) > 1` and Chang's
   lemma lower-bound expression satisfies
   `√(dim(𝒮_x(f))) / (x * √(log₂(x^2 / dim(𝒮_x(f))))) ≤ 3 / t^(3/2)`,
3. All three of the paper's lower-bound expressions match the true weight `Ω(1 / t)`:
   * `(1 / k(f)) * (r(f) / log₂ k(f))^2 ≥ (1 / 9) * (1 / t)`,
   * `k(f) / k'(f)^2 ≥ 2 * (1 / t)`,
   * `r(f) / (k''(f) * log₂ k(f)) ≥ (2 / 3) * (1 / t)`. -/
public theorem beating_chang_all_thresholds {m : ℕ} (hm : 3 ≤ m) :
    let t : ℕ := 2 ^ m
    let f := adAnd m m
    weight f = 1 / (t : ℝ) ∧
    (∀ x : ℝ, 0 < x → 1 < parityDim (largeSpectrum f x) →
      let d : ℝ := parityDim (largeSpectrum f x)
      1 < x ^ 2 / d ∧
      Real.sqrt d / (x * Real.sqrt (Real.logb 2 (x ^ 2 / d))) ≤
        3 / (t : ℝ) ^ ((3 : ℝ) / 2)) ∧
    (1 / 9 : ℝ) * (1 / (t : ℝ)) ≤
      (1 / (sparsity f : ℝ)) * ((rank f : ℝ) / Real.logb 2 (sparsity f)) ^ 2 ∧
    2 * (1 / (t : ℝ)) ≤ (sparsity f : ℝ) / maxSuppEntropy f ^ 2 ∧
    (2 / 3 : ℝ) * (1 / (t : ℝ)) ≤
      (rank f : ℝ) / (maxRankEntropy f * Real.logb 2 (sparsity f)) := by
  intro t f
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hr, hk, hk', hk'', hδ⟩ := properties_of_adAnd hm1 hm
  have ht_cast : (t : ℝ) = (2 : ℝ) ^ m := by dsimp [t]; push_cast; rfl
  have ht_ge8 : 8 ≤ t := Nat.pow_le_pow_right (n := 2) (by omega) (i := 3) hm
  have ht_r8 : (8 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge8
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  -- Helper: 2 * m ≤ 2^m for m ≥ 3
  have h2m_le_t : 2 * m ≤ t := by
    have hstep : ∀ k : ℕ, 3 ≤ k → 2 * k ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ]; omega
    exact hstep m hm
  have hlog_t : Real.logb 2 (t : ℝ) = (m : ℝ) := by
    rw [ht_cast, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  -- Sparsity bounds: t^3 / 2 ≤ k(f) ≤ t^3, and 0 < log₂ k(f) ≤ 3 m
  have hk_cast : (sparsity f : ℝ) = 1 + (t : ℝ) ^ 2 * ((t : ℝ) - 1) := by
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
  have hk_lo : (t : ℝ) ^ (3 : ℕ) / 2 ≤ (sparsity f : ℝ) := by rw [hk_cast]; nlinarith
  have hk_hi : (sparsity f : ℝ) ≤ (t : ℝ) ^ (3 : ℕ) := by rw [hk_cast]; nlinarith
  have hlogk_pos : 0 < Real.logb 2 (sparsity f) :=
    Real.logb_pos (by norm_num) (by linarith [show (1 : ℝ) < (t : ℝ) ^ (3 : ℕ) / 2 by nlinarith])
  have hk_pos : (0 : ℝ) < sparsity f := lt_of_lt_of_le (by positivity) hk_lo
  have hlogk_hi : Real.logb 2 (sparsity f) ≤ 3 * (m : ℝ) := by
    calc Real.logb 2 (sparsity f) ≤ Real.logb 2 ((t : ℝ) ^ (3 : ℕ)) :=
          Real.logb_le_logb_of_le (b := 2) (by norm_num) hk_pos hk_hi
      _ = 3 * (m : ℝ) := by rw [Real.logb_pow, hlog_t]; norm_num
  have hr_lo : (t : ℝ) * (m : ℝ) ≤ (rank f : ℝ) := by
    change rank f = t * m + m at hr; rw [hr]; push_cast; linarith
  refine ⟨hδ, ?_, ?_, ?_, ?_⟩
  · -- Part 2: Chang bound ≤ 3 / t^(3/2) for every x > 0 with dim(𝒮_x) > 1
    intro x hx hdim d
    have hx_ge : (t : ℝ) ^ 2 / 2 ≤ x := by
      by_contra hlt
      push Not at hlt
      have hsub : largeSpectrum f x ⊆ {∅} := by
        intro W hW
        rw [mem_singleton]
        by_contra hne
        have hm' := mem_largeSpectrum.1 hW
        have habs := abs_fourierCoeff_adAnd_of_mem_supp hm1
          (largeSpectrum_subset_boolSupport hx hW) hne
        rw [← ht_cast] at habs
        change |boolFourierCoeff f W| = 2 / ((t : ℝ) * (t : ℝ)) at habs
        rw [habs, ← sq] at hm'
        have hstrict : 2 / (t : ℝ) ^ 2 < 1 / x := by
          rw [← one_div_div ((t : ℝ) ^ 2) 2]
          exact one_div_lt_one_div_of_lt hx hlt
        linarith
      have hd0 := parityDim_eq_zero_iff.2 hsub
      omega
    have hls_eq : largeSpectrum f x = supp f :=
      (largeSpectrum_eq_supp_iff hx).2 (by rw [hk', ← sq]; exact hx_ge)
    have hd_eq : d = ((t : ℝ) + 1) * (m : ℝ) := by
      change (parityDim (largeSpectrum f x) : ℝ) = _
      rw [hls_eq]
      change (rank f : ℝ) = _
      change rank f = t * m + m at hr
      rw [hr]; push_cast; ring
    have hd_pos : 0 < d := by rw [hd_eq]; positivity
    have hd_le_t2 : d ≤ (t : ℝ) ^ 2 := by
      have hm_r : 2 * (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast h2m_le_t
      rw [hd_eq]; nlinarith
    have hx2_div_d : (t : ℝ) ≤ x ^ 2 / d := by
      rw [le_div_iff₀ hd_pos]
      have hx2 : (t : ℝ) ^ 4 / 4 ≤ x ^ 2 := by
        calc (t : ℝ) ^ 4 / 4 = ((t : ℝ) ^ 2 / 2) ^ 2 := by ring
          _ ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx_ge 2
      have htd : (t : ℝ) * d ≤ (t : ℝ) ^ 3 := by nlinarith
      nlinarith
    have hgt1 : 1 < x ^ 2 / d := by linarith
    have hlog_ge_m : (m : ℝ) ≤ Real.logb 2 (x ^ 2 / d) := by
      rw [← hlog_t]
      exact Real.logb_le_logb_of_le (by norm_num) ht_pos hx2_div_d
    refine ⟨hgt1, ?_⟩
    have hnum : Real.sqrt d = Real.sqrt ((t : ℝ) + 1) * Real.sqrt (m : ℝ) := by
      rw [hd_eq, Real.sqrt_mul (by positivity)]
    have hden : ((t : ℝ) ^ 2 / 2) * Real.sqrt (m : ℝ) ≤
        x * Real.sqrt (Real.logb 2 (x ^ 2 / d)) :=
      mul_le_mul hx_ge (Real.sqrt_le_sqrt hlog_ge_m) (Real.sqrt_nonneg _) hx.le
    have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm_pos
    have h2sqrt : 2 * Real.sqrt ((t : ℝ) + 1) ≤ 3 * Real.sqrt (t : ℝ) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt ht_pos.le]
      linarith
    have hrpow : (t : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (t : ℝ) = (t : ℝ) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos]
      norm_num
    calc Real.sqrt d / (x * Real.sqrt (Real.logb 2 (x ^ 2 / d)))
        ≤ (Real.sqrt ((t : ℝ) + 1) * Real.sqrt (m : ℝ)) /
            (((t : ℝ) ^ 2 / 2) * Real.sqrt (m : ℝ)) := by
          rw [← hnum]
          exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hden
      _ = 2 * Real.sqrt ((t : ℝ) + 1) / (t : ℝ) ^ 2 := by field_simp
      _ ≤ 3 * Real.sqrt (t : ℝ) / (t : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right h2sqrt (sq_nonneg _)
      _ = 3 / (t : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [div_eq_div_iff (sq_pos_of_pos ht_pos).ne' (by positivity), ← hrpow]; ring
  · -- Part 3a: (1 / k(f)) * (r(f) / log₂ k(f))^2 ≥ (1/9) * (1/t)
    have hratio : (t : ℝ) / 3 ≤ (rank f : ℝ) / Real.logb 2 (sparsity f) := by
      calc (t : ℝ) / 3 = ((t : ℝ) * (m : ℝ)) / (3 * (m : ℝ)) := by field_simp
        _ ≤ (rank f : ℝ) / Real.logb 2 (sparsity f) :=
            div_le_div₀ (by positivity) hr_lo hlogk_pos hlogk_hi
    calc (1 / 9 : ℝ) * (1 / (t : ℝ)) = (1 / (t : ℝ) ^ (3 : ℕ)) * ((t : ℝ) / 3) ^ 2 := by
          field_simp; ring
      _ ≤ (1 / (sparsity f : ℝ)) * ((rank f : ℝ) / Real.logb 2 (sparsity f)) ^ 2 :=
          mul_le_mul (one_div_le_one_div_of_le hk_pos hk_hi)
            (pow_le_pow_left₀ (by positivity) hratio 2) (by positivity) (by positivity)
  · -- Part 3b: k(f) / k'(f)^2 ≥ 2 / t
    rw [hk']
    calc 2 * (1 / (t : ℝ)) = ((t : ℝ) ^ (3 : ℕ) / 2) / ((t : ℝ) * (t : ℝ) / 2) ^ 2 := by
          field_simp
      _ ≤ (sparsity f : ℝ) / ((t : ℝ) * (t : ℝ) / 2) ^ 2 :=
          div_le_div_of_nonneg_right hk_lo (sq_nonneg _)
  · -- Part 3c: r(f) / (k''(f) * log₂ k(f)) ≥ (2/3) / t
    rw [hk'']
    calc (2 / 3 : ℝ) * (1 / (t : ℝ))
        = ((t : ℝ) * (m : ℝ)) / (((t : ℝ) * (t : ℝ) / 2) * (3 * (m : ℝ))) := by field_simp
      _ ≤ (rank f : ℝ) / (((t : ℝ) * (t : ℝ) / 2) * Real.logb 2 (sparsity f)) :=
          div_le_div₀ (by positivity) hr_lo (by positivity)
            (mul_le_mul_of_nonneg_left hlogk_hi (by positivity))

/-- Concrete non-vacuity witness confirming that the parameter regimes of Theorems 1.5 and 1.7 and
Claim 7.1 are all inhabited by genuine non-degenerate Boolean functions (at `ε = 1/8`, `κ = 2^16`,
`ρ = 16`, `κ' = 2^8`, `κ'' = 32`, and `AD_{8, 8}` with `m = 3`). -/
public theorem tightness_nonvacuity_witness :
    let ε : ℝ := 1 / 8
    let κ : ℕ := 2 ^ 16
    let ρ : ℕ := 16
    let κ' : ℕ := 2 ^ 8
    let κ'' : ℕ := 32
    (16 ≤ κ ∧ Real.logb 2 κ ≤ ρ ∧ (ρ : ℝ) ≤ (κ : ℝ) ^ ((1 : ℝ) / 2 - ε) ∧
      (κ : ℝ) ^ ((1 : ℝ) / 2) ≤ κ' ∧ κ' ≤ κ ∧ 2 * (ρ : ℝ) ≤ κ'' ∧ κ'' ≤ κ) ∧
    (weight (adAnd 3 3) = 1 / 8 ∧ rank (adAnd 3 3) = 27 ∧ sparsity (adAnd 3 3) = 449 ∧
      1 < parityDim (largeSpectrum (adAnd 3 3) 32)) := by
  intro ε κ ρ κ' κ''
  have hκ_cast : (κ : ℝ) = (2 : ℝ) ^ (16 : ℕ) := by dsimp [κ]; norm_num
  have hlog : Real.logb 2 (κ : ℝ) = 16 := by
    rw [hκ_cast, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  have hrpow1 : ((κ : ℝ)) ^ ((1 : ℝ) / 2 - ε) = 64 := by
    rw [hκ_cast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp [ε]; norm_num
  have hrpow2 : ((κ : ℝ)) ^ ((1 : ℝ) / 2) = 256 := by
    rw [hκ_cast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  obtain ⟨hr, hk, hk', _, hδ⟩ := properties_of_adAnd (by norm_num : 1 ≤ 3) (by norm_num : 3 ≤ 3)
  have hls : largeSpectrum (adAnd 3 3) 32 = supp (adAnd 3 3) :=
    (largeSpectrum_eq_supp_iff (by norm_num : (0 : ℝ) < 32)).2 (by rw [hk']; norm_num)
  have hdim : parityDim (largeSpectrum (adAnd 3 3) 32) = 27 := by
    rw [hls]; change rank (adAnd 3 3) = 27; omega
  refine ⟨⟨by norm_num, by rw [hlog]; norm_num, by rw [hrpow1]; norm_num,
    by rw [hrpow2]; norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num at hδ; exact hδ, by omega, by omega, by omega⟩⟩

end BeatingChangForAllThresholds

end Papers.arxiv_2012_02335
