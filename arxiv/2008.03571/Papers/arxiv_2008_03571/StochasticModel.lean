module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Koroliouk, V. S. Koroliuk, "Differential
   diffusion model with two equilibrium states", arXiv:2008.03571,
   https://arxiv.org/abs/2008.03571. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2008_03571.StimulationRestraint
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Probability.Kernel.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differential Stochastic Model and Statistical Experiments

Formalization of binary and frequency statistical experiments (SE), their martingale-difference
increments, conditional first and second moments, and a canonical homogeneous Markov-chain
realization from Definition 0.1 and Section 4 of D. Koroliouk and V. S. Koroliuk, "Differential
diffusion model with two equilibrium states" (`arXiv:2008.03571`), formalized in Lean with
standard axioms.

## Main declarations
- Statistical experiment indicators, empirical averages, and empirical frequencies:
  `sampleIndPlus`, `sampleIndMinus`, `empBinaryAvg`, `empFreqPlus`, `empFreqMinus`, together with
  pointwise and empirical balance identities and range bounds (`sampleIndPlus_add_sampleIndMinus`,
  `sample_eq_sampleIndPlus_sub`, `sampleIndPlus_sq`, `sample_sq`, `empFreqPlus_add_empFreqMinus`,
  `empBinaryAvg_eq_sub`, `empFreqPlus_eq_half`, `empFreqMinus_eq_half`, `abs_empBinaryAvg_le_one`,
  `empFreqPlus_mem_Icc`, `empFreqMinus_mem_Icc`).
- Martingale-difference increments and centered sum representations:
  `freqMartDiffPlus`, `freqMartDiffMinus`, `binaryMartDiff`,
  `freqMartDiffPlus_add_freqMartDiffMinus`, `binaryMartDiff_eq_two_mul`,
  `freqMartDiffPlus_eq_avg_centered`, `binaryMartDiff_eq_avg_centered`.
- Martingale-difference, zero-mean, and conditional second-moment theorems:
  `isMartingaleDifference_freqMartDiffPlus`, `isMartingaleDifference_freqMartDiffMinus`,
  `isMartingaleDifference_binaryMartDiff`, `integral_freqMartDiffPlus_eq_zero`,
  `integral_binaryMartDiff_eq_zero`, `condExp_freqMartDiffPlus_sq`, `condExp_binaryMartDiff_sq`.
- Canonical Markov-chain statistical experiment witness:
  `seTransitionKernel`, `exists_statisticalExperiment_witness`.

## Source correspondence
- Introduction, Definition 0.1 and Eqs. (0.1)–(0.4): `sampleIndPlus`, `sampleIndMinus`,
  `empBinaryAvg`, `empFreqPlus`, `empFreqMinus`, and their balance and range properties.
- Section 4, Eqs. (4.1)–(4.16): `freqMartDiffPlus`, `freqMartDiffMinus`, `binaryMartDiff`,
  martingale-difference properties, zero-mean identities, and conditional variance formulas.

## Formalization Notes
- In Eq. (4.8) of `arXiv:2008.03571`, the conditional expectation functions are printed as
  `V±(p±) := p± ∓ V±(p±)`, which gives `V₋(p₋) = p₋ + V⁻(p₋)` with a `+` sign for `V⁻`; the
  conditional second-moment formulas `condExp_freqMartDiffPlus_sq` and `condExp_binaryMartDiff_sq`
  use the corrected `freqCondMeanPlus` and `freqCondMeanMinus` (`p± + V±(p±)`).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2008_03571

/-! ### Statistical experiments: sample indicators, empirical averages, and frequencies -/

/-- Positive binary sample indicator `δₙ⁺(ω) = I{δₙ(ω) = 1}`. -/
noncomputable def sampleIndPlus {Ω : Type*} (δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if δ n ω = 1 then 1 else 0

/-- Definitional unfolding of `sampleIndPlus`. -/
theorem sampleIndPlus_def {Ω : Type*} (δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleIndPlus δ n ω = if δ n ω = 1 then 1 else 0 :=
  rfl

/-- Simplification rule for `sampleIndPlus`. -/
@[simp, grind =]
theorem sampleIndPlus_apply {Ω : Type*} (δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleIndPlus δ n ω = if δ n ω = 1 then 1 else 0 :=
  rfl

/-- Negative binary sample indicator `δₙ⁻(ω) = I{δₙ(ω) = -1}`. -/
noncomputable def sampleIndMinus {Ω : Type*} (δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if δ n ω = -1 then 1 else 0

/-- Definitional unfolding of `sampleIndMinus`. -/
theorem sampleIndMinus_def {Ω : Type*} (δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleIndMinus δ n ω = if δ n ω = -1 then 1 else 0 :=
  rfl

/-- Simplification rule for `sampleIndMinus`. -/
@[simp, grind =]
theorem sampleIndMinus_apply {Ω : Type*} (δ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sampleIndMinus δ n ω = if δ n ω = -1 then 1 else 0 :=
  rfl

/-- Empirical binary average `S_N(ω) = (1 / N) ∑_{r < N} δᵣ(ω)`. -/
noncomputable def empBinaryAvg {Ω : Type*} (N : ℕ) (δ : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / (N : ℝ)) * ∑ r ∈ Finset.range N, δ r ω

/-- Definitional unfolding of `empBinaryAvg`. -/
theorem empBinaryAvg_def {Ω : Type*} (N : ℕ) (δ : ℕ → Ω → ℝ) (ω : Ω) :
    empBinaryAvg N δ ω = (1 / (N : ℝ)) * ∑ r ∈ Finset.range N, δ r ω :=
  rfl

/-- Simplification rule for `empBinaryAvg`. -/
@[simp, grind =]
theorem empBinaryAvg_apply {Ω : Type*} (N : ℕ) (δ : ℕ → Ω → ℝ) (ω : Ω) :
    empBinaryAvg N δ ω = (1 / (N : ℝ)) * ∑ r ∈ Finset.range N, δ r ω :=
  rfl

/-- Empirical positive frequency `S_N⁺(ω) = (1 / N) ∑_{n < N} δₙ⁺(ω)`. -/
noncomputable def empFreqPlus {Ω : Type*} (N : ℕ) (δ : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, sampleIndPlus δ n ω

/-- Definitional unfolding of `empFreqPlus`. -/
theorem empFreqPlus_def {Ω : Type*} (N : ℕ) (δ : ℕ → Ω → ℝ) (ω : Ω) :
    empFreqPlus N δ ω = (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, sampleIndPlus δ n ω :=
  rfl

/-- Simplification rule for `empFreqPlus`. -/
@[simp, grind =]
theorem empFreqPlus_apply {Ω : Type*} (N : ℕ) (δ : ℕ → Ω → ℝ) (ω : Ω) :
    empFreqPlus N δ ω = (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, sampleIndPlus δ n ω :=
  rfl

/-- Empirical negative frequency `S_N⁻(ω) = (1 / N) ∑_{n < N} δₙ⁻(ω)`. -/
noncomputable def empFreqMinus {Ω : Type*} (N : ℕ) (δ : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, sampleIndMinus δ n ω

/-- Definitional unfolding of `empFreqMinus`. -/
theorem empFreqMinus_def {Ω : Type*} (N : ℕ) (δ : ℕ → Ω → ℝ) (ω : Ω) :
    empFreqMinus N δ ω = (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, sampleIndMinus δ n ω :=
  rfl

/-- Simplification rule for `empFreqMinus`. -/
@[simp, grind =]
theorem empFreqMinus_apply {Ω : Type*} (N : ℕ) (δ : ℕ → Ω → ℝ) (ω : Ω) :
    empFreqMinus N δ ω = (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, sampleIndMinus δ n ω :=
  rfl

/-- For a binary sample `δ r ω ∈ {1, -1}`, the positive and negative indicators sum to `1`. -/
theorem sampleIndPlus_add_sampleIndMinus {Ω : Type*} {δ : ℕ → Ω → ℝ} {r : ℕ} {ω : Ω}
    (hδ : δ r ω = 1 ∨ δ r ω = -1) :
    sampleIndPlus δ r ω + sampleIndMinus δ r ω = 1 := by
  rcases hδ with h | h <;> rw [sampleIndPlus_apply, sampleIndMinus_apply, h] <;> norm_num

/-- Any binary sample `δ r ω ∈ {1, -1}` equals `δᵣ⁺(ω) - δᵣ⁻(ω)`. -/
theorem sample_eq_sampleIndPlus_sub {Ω : Type*} {δ : ℕ → Ω → ℝ} {r : ℕ} {ω : Ω}
    (hδ : δ r ω = 1 ∨ δ r ω = -1) :
    δ r ω = sampleIndPlus δ r ω - sampleIndMinus δ r ω := by
  rcases hδ with h | h <;> rw [sampleIndPlus_apply, sampleIndMinus_apply, h] <;> norm_num

/-- Idempotence of the `0`-`1` indicator `sampleIndPlus δ r ω ^ 2 = sampleIndPlus δ r ω`. -/
theorem sampleIndPlus_sq {Ω : Type*} (δ : ℕ → Ω → ℝ) (r : ℕ) (ω : Ω) :
    sampleIndPlus δ r ω ^ 2 = sampleIndPlus δ r ω := by
  simp only [sampleIndPlus_apply]
  split_ifs <;> norm_num

/-- Every binary sample `δ r ω ∈ {1, -1}` satisfies `δ r ω ^ 2 = 1`. -/
theorem sample_sq {Ω : Type*} {δ : ℕ → Ω → ℝ} {r : ℕ} {ω : Ω}
    (hδ : δ r ω = 1 ∨ δ r ω = -1) :
    δ r ω ^ 2 = 1 := by
  rcases hδ with h | h <;> rw [h] <;> norm_num

private lemma nat_cast_ne_zero_of_one_le {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by omega)

/-- Empirical frequency balance `S_N⁺(ω) + S_N⁻(ω) = 1` for `1 ≤ N` and `±1`-valued samples. -/
theorem empFreqPlus_add_empFreqMinus {Ω : Type*} {N : ℕ} (hN : 1 ≤ N)
    {δ : ℕ → Ω → ℝ} {ω : Ω} (hδ : ∀ r < N, δ r ω = 1 ∨ δ r ω = -1) :
    empFreqPlus N δ ω + empFreqMinus N δ ω = 1 := by
  simp only [empFreqPlus_apply, empFreqMinus_apply, ← mul_add, ← Finset.sum_add_distrib]
  have hsum : ∑ r ∈ Finset.range N, (sampleIndPlus δ r ω + sampleIndMinus δ r ω) =
      ∑ _r ∈ Finset.range N, (1 : ℝ) :=
    Finset.sum_congr rfl fun r hr ↦ sampleIndPlus_add_sampleIndMinus (hδ r (Finset.mem_range.mp hr))
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    one_div_mul_cancel (nat_cast_ne_zero_of_one_le hN)]

/-- Connection `S_N(ω) = S_N⁺(ω) - S_N⁻(ω)` between empirical average and frequencies. -/
theorem empBinaryAvg_eq_sub {Ω : Type*} {N : ℕ} {δ : ℕ → Ω → ℝ} {ω : Ω}
    (hδ : ∀ r < N, δ r ω = 1 ∨ δ r ω = -1) :
    empBinaryAvg N δ ω = empFreqPlus N δ ω - empFreqMinus N δ ω := by
  simp only [empBinaryAvg_apply, empFreqPlus_apply, empFreqMinus_apply, ← mul_sub,
    ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun r hr ↦
    sample_eq_sampleIndPlus_sub (hδ r (Finset.mem_range.mp hr))

/-- Representation `S_N⁺(ω) = (1 + S_N(ω)) / 2` for `1 ≤ N` and `±1`-valued samples. -/
theorem empFreqPlus_eq_half {Ω : Type*} {N : ℕ} (hN : 1 ≤ N)
    {δ : ℕ → Ω → ℝ} {ω : Ω} (hδ : ∀ r < N, δ r ω = 1 ∨ δ r ω = -1) :
    empFreqPlus N δ ω = (1 + empBinaryAvg N δ ω) / 2 := by
  have h1 := empFreqPlus_add_empFreqMinus hN hδ
  have h2 := empBinaryAvg_eq_sub hδ
  linarith

/-- Representation `S_N⁻(ω) = (1 - S_N(ω)) / 2` for `1 ≤ N` and `±1`-valued samples. -/
theorem empFreqMinus_eq_half {Ω : Type*} {N : ℕ} (hN : 1 ≤ N)
    {δ : ℕ → Ω → ℝ} {ω : Ω} (hδ : ∀ r < N, δ r ω = 1 ∨ δ r ω = -1) :
    empFreqMinus N δ ω = (1 - empBinaryAvg N δ ω) / 2 := by
  have h1 := empFreqPlus_add_empFreqMinus hN hδ
  have h2 := empBinaryAvg_eq_sub hδ
  linarith

private lemma sampleIndPlus_nonneg {Ω : Type*} (δ : ℕ → Ω → ℝ) (r : ℕ) (ω : Ω) :
    0 ≤ sampleIndPlus δ r ω := by
  simp only [sampleIndPlus_apply]
  split_ifs <;> norm_num

private lemma sampleIndPlus_le_one {Ω : Type*} (δ : ℕ → Ω → ℝ) (r : ℕ) (ω : Ω) :
    sampleIndPlus δ r ω ≤ 1 := by
  simp only [sampleIndPlus_apply]
  split_ifs <;> norm_num

private lemma sampleIndMinus_nonneg {Ω : Type*} (δ : ℕ → Ω → ℝ) (r : ℕ) (ω : Ω) :
    0 ≤ sampleIndMinus δ r ω := by
  simp only [sampleIndMinus_apply]
  split_ifs <;> norm_num

private lemma sampleIndMinus_le_one {Ω : Type*} (δ : ℕ → Ω → ℝ) (r : ℕ) (ω : Ω) :
    sampleIndMinus δ r ω ≤ 1 := by
  simp only [sampleIndMinus_apply]
  split_ifs <;> norm_num

/-- Every empirical positive frequency `empFreqPlus N δ ω` lies in `[0, 1]`. -/
theorem empFreqPlus_mem_Icc {Ω : Type*} (N : ℕ) (δ : ℕ → Ω → ℝ) (ω : Ω) :
    empFreqPlus N δ ω ∈ Set.Icc 0 1 := by
  rw [empFreqPlus_apply]
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ sampleIndPlus_nonneg δ r ω), ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hsum : ∑ r ∈ Finset.range N, sampleIndPlus δ r ω ≤ (N : ℝ) := by
      calc ∑ r ∈ Finset.range N, sampleIndPlus δ r ω
          ≤ ∑ _r ∈ Finset.range N, (1 : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ sampleIndPlus_le_one δ r ω
        _ = (N : ℝ) := by simp
    calc (1 / (N : ℝ)) * ∑ r ∈ Finset.range N, sampleIndPlus δ r ω
        ≤ (1 / (N : ℝ)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel (nat_cast_ne_zero_of_one_le hN)

/-- Every empirical negative frequency `empFreqMinus N δ ω` lies in `[0, 1]`. -/
theorem empFreqMinus_mem_Icc {Ω : Type*} (N : ℕ) (δ : ℕ → Ω → ℝ) (ω : Ω) :
    empFreqMinus N δ ω ∈ Set.Icc 0 1 := by
  rw [empFreqMinus_apply]
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ sampleIndMinus_nonneg δ r ω), ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hsum : ∑ r ∈ Finset.range N, sampleIndMinus δ r ω ≤ (N : ℝ) := by
      calc ∑ r ∈ Finset.range N, sampleIndMinus δ r ω
          ≤ ∑ _r ∈ Finset.range N, (1 : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ sampleIndMinus_le_one δ r ω
        _ = (N : ℝ) := by simp
    calc (1 / (N : ℝ)) * ∑ r ∈ Finset.range N, sampleIndMinus δ r ω
        ≤ (1 / (N : ℝ)) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := one_div_mul_cancel (nat_cast_ne_zero_of_one_le hN)

/-- Every empirical binary average `empBinaryAvg N δ ω` of `±1`-valued samples satisfies
`|empBinaryAvg N δ ω| ≤ 1`. -/
theorem abs_empBinaryAvg_le_one {Ω : Type*} {N : ℕ} {δ : ℕ → Ω → ℝ} {ω : Ω}
    (hδ : ∀ r < N, δ r ω = 1 ∨ δ r ω = -1) :
    |empBinaryAvg N δ ω| ≤ 1 := by
  rw [empBinaryAvg_eq_sub hδ, abs_le]
  have hp := empFreqPlus_mem_Icc N δ ω
  have hm := empFreqMinus_mem_Icc N δ ω
  exact ⟨by linarith [hp.1, hm.2], by linarith [hp.2, hm.1]⟩

/-! ### Martingale-difference increments and centered sum representations -/

/-- Positive frequency martingale-difference increment
`Δμ_N⁺(k + 1) = (S_N⁺(k + 1) - S_N⁺(k)) - V⁺(S_N⁺(k))`. -/
noncomputable def freqMartDiffPlus {Ω : Type*} (πPlus πMinus V : ℝ) (N : ℕ)
    (δ : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (empFreqPlus N (δ (k + 1)) ω - empFreqPlus N (δ k) ω) -
    freqDriftPlus πPlus πMinus V (empFreqPlus N (δ k) ω)

/-- Definitional unfolding of `freqMartDiffPlus`. -/
theorem freqMartDiffPlus_def {Ω : Type*} (πPlus πMinus V : ℝ) (N : ℕ)
    (δ : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    freqMartDiffPlus πPlus πMinus V N δ k ω =
      (empFreqPlus N (δ (k + 1)) ω - empFreqPlus N (δ k) ω) -
        freqDriftPlus πPlus πMinus V (empFreqPlus N (δ k) ω) :=
  rfl

/-- Simplification rule for `freqMartDiffPlus`. -/
@[simp, grind =]
theorem freqMartDiffPlus_apply {Ω : Type*} (πPlus πMinus V : ℝ) (N : ℕ)
    (δ : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    freqMartDiffPlus πPlus πMinus V N δ k ω =
      (empFreqPlus N (δ (k + 1)) ω - empFreqPlus N (δ k) ω) -
        freqDriftPlus πPlus πMinus V (empFreqPlus N (δ k) ω) :=
  rfl

/-- Negative frequency martingale-difference increment
`Δμ_N⁻(k + 1) = (S_N⁻(k + 1) - S_N⁻(k)) - V⁻(S_N⁻(k))`. -/
noncomputable def freqMartDiffMinus {Ω : Type*} (πPlus πMinus V : ℝ) (N : ℕ)
    (δ : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (empFreqMinus N (δ (k + 1)) ω - empFreqMinus N (δ k) ω) -
    freqDriftMinus πPlus πMinus V (empFreqMinus N (δ k) ω)

/-- Definitional unfolding of `freqMartDiffMinus`. -/
theorem freqMartDiffMinus_def {Ω : Type*} (πPlus πMinus V : ℝ) (N : ℕ)
    (δ : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    freqMartDiffMinus πPlus πMinus V N δ k ω =
      (empFreqMinus N (δ (k + 1)) ω - empFreqMinus N (δ k) ω) -
        freqDriftMinus πPlus πMinus V (empFreqMinus N (δ k) ω) :=
  rfl

/-- Simplification rule for `freqMartDiffMinus`. -/
@[simp, grind =]
theorem freqMartDiffMinus_apply {Ω : Type*} (πPlus πMinus V : ℝ) (N : ℕ)
    (δ : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    freqMartDiffMinus πPlus πMinus V N δ k ω =
      (empFreqMinus N (δ (k + 1)) ω - empFreqMinus N (δ k) ω) -
        freqDriftMinus πPlus πMinus V (empFreqMinus N (δ k) ω) :=
  rfl

/-- Binary martingale-difference increment
`Δμ_N(k + 1) = (S_N(k + 1) - S_N(k)) + V₀(S_N(k))`. -/
noncomputable def binaryMartDiff {Ω : Type*} (πPlus πMinus V : ℝ) (N : ℕ)
    (δ : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (empBinaryAvg N (δ (k + 1)) ω - empBinaryAvg N (δ k) ω) +
    binaryDrift πPlus πMinus V (empBinaryAvg N (δ k) ω)

/-- Definitional unfolding of `binaryMartDiff`. -/
theorem binaryMartDiff_def {Ω : Type*} (πPlus πMinus V : ℝ) (N : ℕ)
    (δ : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    binaryMartDiff πPlus πMinus V N δ k ω =
      (empBinaryAvg N (δ (k + 1)) ω - empBinaryAvg N (δ k) ω) +
        binaryDrift πPlus πMinus V (empBinaryAvg N (δ k) ω) :=
  rfl

/-- Simplification rule for `binaryMartDiff`. -/
@[simp, grind =]
theorem binaryMartDiff_apply {Ω : Type*} (πPlus πMinus V : ℝ) (N : ℕ)
    (δ : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    binaryMartDiff πPlus πMinus V N δ k ω =
      (empBinaryAvg N (δ (k + 1)) ω - empBinaryAvg N (δ k) ω) +
        binaryDrift πPlus πMinus V (empBinaryAvg N (δ k) ω) :=
  rfl

/-- Conservation identity `Δμ_N⁺(k + 1) + Δμ_N⁻(k + 1) = 0` under `1 ≤ N`, `π₊ + π₋ = 1`, and
`±1`-valued samples. -/
theorem freqMartDiffPlus_add_freqMartDiffMinus {Ω : Type*} {πPlus πMinus V : ℝ}
    {N : ℕ} (hN : 1 ≤ N) (hπ : πPlus + πMinus = 1) {δ : ℕ → ℕ → Ω → ℝ} {k : ℕ} {ω : Ω}
    (hδ : ∀ m, ∀ r < N, δ m r ω = 1 ∨ δ m r ω = -1) :
    freqMartDiffPlus πPlus πMinus V N δ k ω + freqMartDiffMinus πPlus πMinus V N δ k ω = 0 := by
  simp only [freqMartDiffPlus_apply, freqMartDiffMinus_apply]
  have hk := empFreqPlus_add_empFreqMinus hN (hδ k)
  have hk1 := empFreqPlus_add_empFreqMinus hN (hδ (k + 1))
  have hdrift := freqDriftPlus_add_freqDriftMinus (V := V) hπ hk
  linarith

/-- Proportionality `Δμ_N(k + 1) = 2 Δμ_N⁺(k + 1)` under `1 ≤ N`, `π₊ + π₋ = 1`, and
`±1`-valued samples. -/
theorem binaryMartDiff_eq_two_mul {Ω : Type*} {πPlus πMinus V : ℝ}
    {N : ℕ} (hN : 1 ≤ N) (hπ : πPlus + πMinus = 1) {δ : ℕ → ℕ → Ω → ℝ} {k : ℕ} {ω : Ω}
    (hδ : ∀ m, ∀ r < N, δ m r ω = 1 ∨ δ m r ω = -1) :
    binaryMartDiff πPlus πMinus V N δ k ω = 2 * freqMartDiffPlus πPlus πMinus V N δ k ω := by
  simp only [binaryMartDiff_apply, freqMartDiffPlus_apply]
  have hk := empFreqPlus_eq_half hN (hδ k)
  have hk1 := empFreqPlus_eq_half hN (hδ (k + 1))
  have hdrift := freqDriftPlus_half_add_eq (V := V) hπ (c := empBinaryAvg N (δ k) ω)
  rw [← hk] at hdrift
  linarith

/-- Centered average representation of `freqMartDiffPlus` for `1 ≤ N`. -/
theorem freqMartDiffPlus_eq_avg_centered {Ω : Type*} (πPlus πMinus V : ℝ)
    {N : ℕ} (hN : 1 ≤ N) (δ : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    freqMartDiffPlus πPlus πMinus V N δ k ω =
      (1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
        (sampleIndPlus (δ (k + 1)) r ω -
          freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω)) := by
  have hN0 : (N : ℝ) ≠ 0 := nat_cast_ne_zero_of_one_le hN
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
    ← mul_assoc, one_div_mul_cancel hN0, one_mul, ← empFreqPlus_apply, freqMartDiffPlus_apply,
    freqCondMeanPlus_apply]
  ring

/-- Centered average representation of `binaryMartDiff` for `1 ≤ N`. -/
theorem binaryMartDiff_eq_avg_centered {Ω : Type*} (πPlus πMinus V : ℝ)
    {N : ℕ} (hN : 1 ≤ N) (δ : ℕ → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    binaryMartDiff πPlus πMinus V N δ k ω =
      (1 / (N : ℝ)) * ∑ r ∈ Finset.range N,
        (δ (k + 1) r ω - binaryCondMean πPlus πMinus V (empBinaryAvg N (δ k) ω)) := by
  have hN0 : (N : ℝ) ≠ 0 := nat_cast_ne_zero_of_one_le hN
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
    ← mul_assoc, one_div_mul_cancel hN0, one_mul, ← empBinaryAvg_apply, binaryMartDiff_apply,
    binaryCondMean_apply]
  ring

/-! ### Probabilistic martingale and conditional second-moment theorems -/

section ProbabilisticMoments

private lemma stronglyMeasurable_sampleIndPlus {Ω : Type*} {m : MeasurableSpace Ω}
    {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) :
    StronglyMeasurable[m] (fun ω ↦ sampleIndPlus (fun _ ↦ f) 0 ω) := by
  have hm : Measurable[m] (fun ω ↦ sampleIndPlus (fun _ ↦ f) 0 ω) := by
    simp only [sampleIndPlus_apply]
    exact Measurable.ite (hf.measurable (measurableSet_singleton 1))
      measurable_const measurable_const
  exact hm.stronglyMeasurable

private lemma stronglyMeasurable_empFreqPlus {Ω : Type*} {m : MeasurableSpace Ω}
    {N : ℕ} (f : ℕ → Ω → ℝ) (hf : ∀ r < N, StronglyMeasurable[m] (f r)) :
    StronglyMeasurable[m] (empFreqPlus N f) := by
  change StronglyMeasurable[m] (fun ω ↦ (1 / (N : ℝ)) * ∑ r ∈ Finset.range N, sampleIndPlus f r ω)
  refine StronglyMeasurable.const_mul ?_ (1 / (N : ℝ))
  exact Finset.stronglyMeasurable_fun_sum (Finset.range N) fun r hr ↦
    stronglyMeasurable_sampleIndPlus (hf r (Finset.mem_range.mp hr))

private lemma continuous_freqCondMeanPlus (πPlus πMinus V : ℝ) :
    Continuous (freqCondMeanPlus πPlus πMinus V) := by
  change Continuous (fun p ↦ p + freqDriftPlus πPlus πMinus V p)
  exact continuous_id.add continuous_freqDriftPlus

private lemma abs_freqCondMeanPlus_le (πPlus πMinus V : ℝ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    |freqCondMeanPlus πPlus πMinus V p| ≤
      1 + |V| * (1 + |πPlus|) * (1 + |πMinus|) := by
  rw [freqCondMeanPlus_apply, freqDriftPlus_apply]
  have hp_abs : |p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
  have h1p_abs : |1 - p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hpp_abs : |p - πPlus| ≤ 1 + |πPlus| :=
    (abs_sub p πPlus).trans (add_le_add hp_abs le_rfl)
  have hpm_abs : |p - πMinus| ≤ 1 + |πMinus| :=
    (abs_sub p πMinus).trans (add_le_add hp_abs le_rfl)
  calc |p + -V * p * (1 - p) * (p - πPlus) * (p - πMinus)|
      ≤ |p| + |-V * p * (1 - p) * (p - πPlus) * (p - πMinus)| := abs_add_le _ _
    _ = |p| + |V| * |p| * |1 - p| * |p - πPlus| * |p - πMinus| := by
        simp only [abs_mul, abs_neg]
    _ ≤ 1 + |V| * 1 * 1 * (1 + |πPlus|) * (1 + |πMinus|) := by
        gcongr
    _ = 1 + |V| * (1 + |πPlus|) * (1 + |πMinus|) := by ring

private lemma integrable_freqMartDiffPlus {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (πPlus πMinus V : ℝ) (N : ℕ) (δ : ℕ → ℕ → Ω → ℝ)
    (hδ_meas : ∀ k, ∀ r < N, StronglyMeasurable[ℱ k] (δ k r)) (k : ℕ) :
    Integrable (freqMartDiffPlus πPlus πMinus V N δ k) μ := by
  have hmeas_k : StronglyMeasurable[ℱ k] (empFreqPlus N (δ k)) :=
    stronglyMeasurable_empFreqPlus (δ k) (hδ_meas k)
  have hmeas_k1 : StronglyMeasurable[ℱ (k + 1)] (empFreqPlus N (δ (k + 1))) :=
    stronglyMeasurable_empFreqPlus (δ (k + 1)) (hδ_meas (k + 1))
  have hmeas_drift : StronglyMeasurable[ℱ k]
      (fun ω ↦ freqDriftPlus πPlus πMinus V (empFreqPlus N (δ k) ω)) :=
    (continuous_freqDriftPlus.measurable.comp hmeas_k.measurable).stronglyMeasurable
  have hsm : StronglyMeasurable (freqMartDiffPlus πPlus πMinus V N δ k) := by
    refine StronglyMeasurable.sub ?_ (hmeas_drift.mono (ℱ.le k))
    exact hmeas_k1.sub (hmeas_k.mono (ℱ.mono (Nat.le_succ k))) |>.mono (ℱ.le (k + 1))
  refine Integrable.of_bound hsm.aestronglyMeasurable
    (2 + |V| * (1 + |πPlus|) * (1 + |πMinus|)) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, freqMartDiffPlus_apply]
  have hk1 := empFreqPlus_mem_Icc N (δ (k + 1)) ω
  have hk := empFreqPlus_mem_Icc N (δ k) ω
  have hk1_abs : |empFreqPlus N (δ (k + 1)) ω| ≤ 1 := abs_le.mpr ⟨by linarith [hk1.1], hk1.2⟩
  have hmean_abs := abs_freqCondMeanPlus_le πPlus πMinus V hk
  have hsub : empFreqPlus N (δ (k + 1)) ω - empFreqPlus N (δ k) ω -
      freqDriftPlus πPlus πMinus V (empFreqPlus N (δ k) ω) =
      empFreqPlus N (δ (k + 1)) ω -
        freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω) := by
    rw [freqCondMeanPlus_apply]
    ring
  rw [hsub]
  calc |empFreqPlus N (δ (k + 1)) ω -
        freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω)|
      ≤ |empFreqPlus N (δ (k + 1)) ω| +
          |freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω)| := abs_sub _ _
    _ ≤ 1 + (1 + |V| * (1 + |πPlus|) * (1 + |πMinus|)) := add_le_add hk1_abs hmean_abs
    _ = 2 + |V| * (1 + |πPlus|) * (1 + |πMinus|) := by ring

private lemma condExp_finset_sum {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, μ[f i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change μ[(0 : Ω → ℝ) | m] =ᵐ[μ] 0
    rw [condExp_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
      convert integrable_finsetSum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_apply]
    filter_upwards [condExp_add hfa hfs m,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)] with ω hadd hs
    simp only [Pi.add_apply] at hadd
    change μ[fun ω ↦ f a ω + ∑ i ∈ s, f i ω | m] ω = _ at hadd
    rw [hadd, hs]

/-- Under conditional expectation matching `freqCondMeanPlus`, the positive frequency increment
process `freqMartDiffPlus` is a `MeasureTheory.IsMartingaleDifference` sequence. -/
theorem isMartingaleDifference_freqMartDiffPlus {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (πPlus πMinus V : ℝ) {N : ℕ} (hN : 1 ≤ N) (δ : ℕ → ℕ → Ω → ℝ)
    (hδ_meas : ∀ k, ∀ r < N, StronglyMeasurable[ℱ k] (δ k r))
    (hδ_mean : ∀ k, ∀ r < N, μ[sampleIndPlus (δ (k + 1)) r | ℱ k] =ᵐ[μ]
      fun ω ↦ freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω)) :
    MeasureTheory.IsMartingaleDifference (freqMartDiffPlus πPlus πMinus V N δ) ℱ μ := by
  rw [isMartingaleDifference_iff]
  refine ⟨fun k ↦ ?_, integrable_freqMartDiffPlus πPlus πMinus V N δ hδ_meas, fun k ↦ ?_⟩
  · have hmeas_k : StronglyMeasurable[ℱ k] (empFreqPlus N (δ k)) :=
      stronglyMeasurable_empFreqPlus (δ k) (hδ_meas k)
    have hmeas_k1 : StronglyMeasurable[ℱ (k + 1)] (empFreqPlus N (δ (k + 1))) :=
      stronglyMeasurable_empFreqPlus (δ (k + 1)) (hδ_meas (k + 1))
    have hmeas_drift : StronglyMeasurable[ℱ k]
        (fun ω ↦ freqDriftPlus πPlus πMinus V (empFreqPlus N (δ k) ω)) :=
      (continuous_freqDriftPlus.measurable.comp hmeas_k.measurable).stronglyMeasurable
    exact (hmeas_k1.sub (hmeas_k.mono (ℱ.mono (Nat.le_succ k)))).sub
      (hmeas_drift.mono (ℱ.mono (Nat.le_succ k)))
  · let M : Ω → ℝ := fun ω ↦ freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω)
    have hmeas_k : StronglyMeasurable[ℱ k] (empFreqPlus N (δ k)) :=
      stronglyMeasurable_empFreqPlus (δ k) (hδ_meas k)
    have hM_meas : StronglyMeasurable[ℱ k] M :=
      ((continuous_freqCondMeanPlus πPlus πMinus V).measurable.comp
        hmeas_k.measurable).stronglyMeasurable
    have hM_int : Integrable M μ :=
      Integrable.of_bound (hM_meas.mono (ℱ.le k)).aestronglyMeasurable
        (1 + |V| * (1 + |πPlus|) * (1 + |πMinus|))
        (ae_of_all _ fun ω ↦ abs_freqCondMeanPlus_le πPlus πMinus V
          (empFreqPlus_mem_Icc N (δ k) ω))
    have hX_int : ∀ r ∈ Finset.range N, Integrable (sampleIndPlus (δ (k + 1)) r) μ := by
      intro r hr
      have hsm := (stronglyMeasurable_sampleIndPlus
        (hδ_meas (k + 1) r (Finset.mem_range.mp hr))).mono (ℱ.le (k + 1))
      exact Integrable.of_bound hsm.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [sampleIndPlus_nonneg (δ (k + 1)) r ω],
          sampleIndPlus_le_one (δ (k + 1)) r ω⟩)
    have hterm_int : ∀ r ∈ Finset.range N,
        Integrable (fun ω ↦ sampleIndPlus (δ (k + 1)) r ω - M ω) μ :=
      fun r hr ↦ (hX_int r hr).sub hM_int
    have hterm_ce : ∀ r ∈ Finset.range N,
        μ[fun ω ↦ sampleIndPlus (δ (k + 1)) r ω - M ω | ℱ k] =ᵐ[μ] 0 := by
      intro r hr
      have hcondM : μ[M | ℱ k] = M := condExp_of_stronglyMeasurable (ℱ.le k) hM_meas hM_int
      filter_upwards [condExp_sub (hX_int r hr) hM_int (ℱ k),
        hδ_mean k r (Finset.mem_range.mp hr)] with ω hsub hmean
      simp only [Pi.sub_apply, Pi.zero_apply] at hsub ⊢
      change μ[fun ω ↦ sampleIndPlus (δ (k + 1)) r ω - M ω | ℱ k] ω = _ at hsub
      rw [hsub, hmean, hcondM, sub_self]
    have hfn_eq : freqMartDiffPlus πPlus πMinus V N δ k =
        (1 / (N : ℝ)) • fun ω ↦ ∑ r ∈ Finset.range N, (sampleIndPlus (δ (k + 1)) r ω - M ω) := by
      ext ω
      simp only [Pi.smul_apply, smul_eq_mul]
      exact freqMartDiffPlus_eq_avg_centered πPlus πMinus V hN δ k ω
    rw [hfn_eq]
    have hsum_ce := condExp_finset_sum (m := ℱ k) (Finset.range N)
      (fun r ω ↦ sampleIndPlus (δ (k + 1)) r ω - M ω) hterm_int
    have hae_all : ∀ᵐ ω ∂μ, ∀ r : ↥(Finset.range N),
        μ[fun ω' ↦ sampleIndPlus (δ (k + 1)) r.1 ω' - M ω' | ℱ k] ω = 0 :=
      ae_all_iff.mpr fun r ↦ hterm_ce r.1 r.2
    filter_upwards [condExp_smul (1 / (N : ℝ))
        (fun ω ↦ ∑ r ∈ Finset.range N, (sampleIndPlus (δ (k + 1)) r ω - M ω)) (ℱ k),
      hsum_ce, hae_all] with ω hsm hsum hall
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hsm hsum ⊢
    rw [hsm, hsum]
    have hzero : ∑ r ∈ Finset.range N,
        μ[fun ω' ↦ sampleIndPlus (δ (k + 1)) r ω' - M ω' | ℱ k] ω = 0 :=
      Finset.sum_eq_zero fun r hr ↦ hall ⟨r, hr⟩
    rw [hzero, mul_zero]

/-- Under `1 ≤ N`, `π₊ + π₋ = 1`, `±1`-valued samples, and conditional expectation matching
`freqCondMeanPlus`, the negative frequency increment process `freqMartDiffMinus` is a
`MeasureTheory.IsMartingaleDifference` sequence. -/
theorem isMartingaleDifference_freqMartDiffMinus {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {πPlus πMinus V : ℝ} (hπ : πPlus + πMinus = 1) {N : ℕ} (hN : 1 ≤ N)
    (δ : ℕ → ℕ → Ω → ℝ)
    (hδ_meas : ∀ k, ∀ r < N, StronglyMeasurable[ℱ k] (δ k r))
    (hδ_val : ∀ k, ∀ r < N, ∀ ω, δ k r ω = 1 ∨ δ k r ω = -1)
    (hδ_mean : ∀ k, ∀ r < N, μ[sampleIndPlus (δ (k + 1)) r | ℱ k] =ᵐ[μ]
      fun ω ↦ freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω)) :
    MeasureTheory.IsMartingaleDifference (freqMartDiffMinus πPlus πMinus V N δ) ℱ μ := by
  have hplus := isMartingaleDifference_freqMartDiffPlus πPlus πMinus V hN δ hδ_meas hδ_mean
  have heq : freqMartDiffMinus πPlus πMinus V N δ =
      fun k ω ↦ -freqMartDiffPlus πPlus πMinus V N δ k ω := by
    ext k ω
    exact eq_neg_of_add_eq_zero_right
      (freqMartDiffPlus_add_freqMartDiffMinus hN hπ (fun m r hr ↦ hδ_val m r hr ω))
  rw [heq]
  exact hplus.neg

/-- Under `1 ≤ N`, `π₊ + π₋ = 1`, `±1`-valued samples, and conditional expectation matching
`freqCondMeanPlus`, the binary increment process `binaryMartDiff` is a
`MeasureTheory.IsMartingaleDifference` sequence. -/
theorem isMartingaleDifference_binaryMartDiff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {πPlus πMinus V : ℝ} (hπ : πPlus + πMinus = 1) {N : ℕ} (hN : 1 ≤ N)
    (δ : ℕ → ℕ → Ω → ℝ)
    (hδ_meas : ∀ k, ∀ r < N, StronglyMeasurable[ℱ k] (δ k r))
    (hδ_val : ∀ k, ∀ r < N, ∀ ω, δ k r ω = 1 ∨ δ k r ω = -1)
    (hδ_mean : ∀ k, ∀ r < N, μ[sampleIndPlus (δ (k + 1)) r | ℱ k] =ᵐ[μ]
      fun ω ↦ freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω)) :
    MeasureTheory.IsMartingaleDifference (binaryMartDiff πPlus πMinus V N δ) ℱ μ := by
  have hplus := isMartingaleDifference_freqMartDiffPlus πPlus πMinus V hN δ hδ_meas hδ_mean
  have heq : binaryMartDiff πPlus πMinus V N δ =
      fun k ω ↦ (2 : ℝ) • freqMartDiffPlus πPlus πMinus V N δ k ω := by
    ext k ω
    simpa only [smul_eq_mul] using
      binaryMartDiff_eq_two_mul hN hπ (fun m r hr ↦ hδ_val m r hr ω)
  rw [heq]
  exact hplus.const_smul 2

/-- Unconditional zero-mean property `∫ ω, Δμ_N⁺(k + 1)(ω) ∂μ = 0`. -/
theorem integral_freqMartDiffPlus_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (πPlus πMinus V : ℝ) {N : ℕ} (hN : 1 ≤ N) (δ : ℕ → ℕ → Ω → ℝ)
    (hδ_meas : ∀ k, ∀ r < N, StronglyMeasurable[ℱ k] (δ k r))
    (hδ_mean : ∀ k, ∀ r < N, μ[sampleIndPlus (δ (k + 1)) r | ℱ k] =ᵐ[μ]
      fun ω ↦ freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω))
    (k : ℕ) :
    ∫ ω, freqMartDiffPlus πPlus πMinus V N δ k ω ∂μ = 0 := by
  have hmd := isMartingaleDifference_freqMartDiffPlus πPlus πMinus V hN δ hδ_meas hδ_mean
  rw [← integral_condExp (ℱ.le k), integral_congr_ae (hmd.condExp_ae_eq_zero k)]
  simp only [Pi.zero_apply, integral_zero]

/-- Unconditional zero-mean property `∫ ω, Δμ_N(k + 1)(ω) ∂μ = 0`. -/
theorem integral_binaryMartDiff_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {πPlus πMinus V : ℝ} (hπ : πPlus + πMinus = 1) {N : ℕ} (hN : 1 ≤ N)
    (δ : ℕ → ℕ → Ω → ℝ)
    (hδ_meas : ∀ k, ∀ r < N, StronglyMeasurable[ℱ k] (δ k r))
    (hδ_val : ∀ k, ∀ r < N, ∀ ω, δ k r ω = 1 ∨ δ k r ω = -1)
    (hδ_mean : ∀ k, ∀ r < N, μ[sampleIndPlus (δ (k + 1)) r | ℱ k] =ᵐ[μ]
      fun ω ↦ freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω))
    (k : ℕ) :
    ∫ ω, binaryMartDiff πPlus πMinus V N δ k ω ∂μ = 0 := by
  have hmd := isMartingaleDifference_binaryMartDiff hπ hN δ hδ_meas hδ_val hδ_mean
  rw [← integral_condExp (ℱ.le k), integral_congr_ae (hmd.condExp_ae_eq_zero k)]
  simp only [Pi.zero_apply, integral_zero]

/-- Conditional second moment of `freqMartDiffPlus`:
`E[(Δμ_N⁺(k + 1))^2 | ℱ k] = V₊(S_N⁺(k)) V₋(S_N⁻(k)) / N` almost surely. -/
theorem condExp_freqMartDiffPlus_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {πPlus πMinus V : ℝ} (hπ : πPlus + πMinus = 1) {N : ℕ} (hN : 1 ≤ N)
    (δ : ℕ → ℕ → Ω → ℝ)
    (hδ_meas : ∀ k, ∀ r < N, StronglyMeasurable[ℱ k] (δ k r))
    (hδ_val : ∀ k, ∀ r < N, ∀ ω, δ k r ω = 1 ∨ δ k r ω = -1)
    (hδ_mean : ∀ k, ∀ r < N, μ[sampleIndPlus (δ (k + 1)) r | ℱ k] =ᵐ[μ]
      fun ω ↦ freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω))
    (hδ_orth : ∀ k, ∀ r < N, ∀ s < N, r ≠ s →
      μ[fun ω ↦
        (sampleIndPlus (δ (k + 1)) r ω -
          freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω)) *
        (sampleIndPlus (δ (k + 1)) s ω -
          freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω)) | ℱ k] =ᵐ[μ] 0)
    (k : ℕ) :
    μ[fun ω ↦ freqMartDiffPlus πPlus πMinus V N δ k ω ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ freqDiffCoeffSq πPlus πMinus V
        (empFreqPlus N (δ k) ω) (empFreqMinus N (δ k) ω) / (N : ℝ) := by
  let M : Ω → ℝ := fun ω ↦ freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω)
  let X : ℕ → Ω → ℝ := fun r ω ↦ sampleIndPlus (δ (k + 1)) r ω
  let Y : ℕ → Ω → ℝ := fun r ω ↦ X r ω - M ω
  let D : Ω → ℝ := fun ω ↦
    freqDiffCoeffSq πPlus πMinus V (empFreqPlus N (δ k) ω) (empFreqMinus N (δ k) ω)
  let C_M : ℝ := 1 + |V| * (1 + |πPlus|) * (1 + |πMinus|)
  have hmeas_k : StronglyMeasurable[ℱ k] (empFreqPlus N (δ k)) :=
    stronglyMeasurable_empFreqPlus (δ k) (hδ_meas k)
  have hM_meas : StronglyMeasurable[ℱ k] M :=
    ((continuous_freqCondMeanPlus πPlus πMinus V).measurable.comp
      hmeas_k.measurable).stronglyMeasurable
  have hM_bdd : ∀ ω, |M ω| ≤ C_M :=
    fun ω ↦ abs_freqCondMeanPlus_le πPlus πMinus V (empFreqPlus_mem_Icc N (δ k) ω)
  have hM_int : Integrable M μ :=
    Integrable.of_bound (hM_meas.mono (ℱ.le k)).aestronglyMeasurable C_M
      (ae_of_all _ fun ω ↦ hM_bdd ω)
  have hX_meas : ∀ r ∈ Finset.range N, StronglyMeasurable[ℱ (k + 1)] (X r) :=
    fun r hr ↦ stronglyMeasurable_sampleIndPlus (hδ_meas (k + 1) r (Finset.mem_range.mp hr))
  have hX_bdd : ∀ r ω, |X r ω| ≤ 1 := fun r ω ↦ by
    rw [abs_le]
    exact ⟨by linarith [sampleIndPlus_nonneg (δ (k + 1)) r ω],
      sampleIndPlus_le_one (δ (k + 1)) r ω⟩
  have hX_int : ∀ r ∈ Finset.range N, Integrable (X r) μ := fun r hr ↦
    Integrable.of_bound ((hX_meas r hr).mono (ℱ.le (k + 1))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ hX_bdd r ω)
  have hY_meas : ∀ r ∈ Finset.range N, StronglyMeasurable[ℱ (k + 1)] (Y r) :=
    fun r hr ↦ (hX_meas r hr).sub (hM_meas.mono (ℱ.mono (Nat.le_succ k)))
  have hY_bdd : ∀ r ω, |Y r ω| ≤ 1 + C_M := fun r ω ↦
    (abs_sub (X r ω) (M ω)).trans (add_le_add (hX_bdd r ω) (hM_bdd ω))
  have hYY_int : ∀ r ∈ Finset.range N, ∀ s ∈ Finset.range N,
      Integrable (fun ω ↦ Y r ω * Y s ω) μ := by
    intro r hr s hs
    refine Integrable.of_bound
      (((hY_meas r hr).mul (hY_meas s hs)).mono (ℱ.le (k + 1))).aestronglyMeasurable
      ((1 + C_M) * (1 + C_M)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hY_bdd r ω) (hY_bdd s ω) (abs_nonneg _) (by positivity)
  have hdiag : ∀ r ∈ Finset.range N, μ[fun ω ↦ Y r ω * Y r ω | ℱ k] =ᵐ[μ] D := by
    intro r hr
    have hMX_int : Integrable (fun ω ↦ M ω * X r ω) μ := by
      refine Integrable.of_bound
        (((hM_meas.mono (ℱ.mono (Nat.le_succ k))).mul (hX_meas r hr)).mono
          (ℱ.le (k + 1))).aestronglyMeasurable (C_M * 1) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM_bdd ω) (hX_bdd r ω) (abs_nonneg _) (by positivity)
    have h2MX_int : Integrable ((2 : ℝ) • (M * X r)) μ := hMX_int.smul 2
    have hM2_int : Integrable (M ^ 2) μ := by
      refine Integrable.of_bound
        ((hM_meas.pow 2).mono (ℱ.le k)).aestronglyMeasurable (C_M ^ 2)
        (ae_of_all _ fun ω ↦ ?_)
      rw [Pi.pow_apply, Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM_bdd ω) 2
    have hpt : (fun ω ↦ Y r ω * Y r ω) = (X r - (2 : ℝ) • (M * X r)) + M ^ 2 := by
      ext ω
      have hsq : X r ω ^ 2 = X r ω := sampleIndPlus_sq (δ (k + 1)) r ω
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
      calc Y r ω * Y r ω
          = X r ω ^ 2 - 2 * (M ω * X r ω) + M ω ^ 2 := by dsimp [Y]; ring
        _ = (X r ω - 2 * (M ω * X r ω)) + M ω ^ 2 := by rw [hsq]
    have hpull : μ[M * X r | ℱ k] =ᵐ[μ] M * M := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hM_meas hMX_int (hX_int r hr),
        hδ_mean k r (Finset.mem_range.mp hr)] with ω hp hm
      simp only [Pi.mul_apply] at hp hm ⊢
      rw [hp, hm]
    have h2pull : μ[(2 : ℝ) • (M * X r) | ℱ k] =ᵐ[μ] (2 : ℝ) • (M * M) := by
      filter_upwards [condExp_smul (2 : ℝ) (M * X r) (ℱ k), hpull] with ω hs hp
      simp only [Pi.smul_apply, smul_eq_mul] at hs hp ⊢
      rw [hs, hp]
    have hM2_ce : μ[M ^ 2 | ℱ k] = M ^ 2 :=
      condExp_of_stronglyMeasurable (ℱ.le k) (hM_meas.pow 2) hM2_int
    rw [hpt]
    filter_upwards [condExp_add ((hX_int r hr).sub h2MX_int) hM2_int (ℱ k),
      condExp_sub (hX_int r hr) h2MX_int (ℱ k),
      hδ_mean k r (Finset.mem_range.mp hr), h2pull] with ω hadd hsub hm h2p
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
      smul_eq_mul] at hadd hsub hm h2p ⊢
    rw [hadd, hsub, hm, h2p, hM2_ce]
    simp only [Pi.pow_apply]
    have hD : D ω = M ω * (1 - M ω) := by
      have hp := empFreqPlus_add_empFreqMinus hN (fun s hs ↦ hδ_val k s hs ω)
      exact (freqCondMeanPlus_mul_one_sub_eq (V := V) hπ hp).symm
    rw [hD]
    ring
  have hsq_eq : (fun ω ↦ freqMartDiffPlus πPlus πMinus V N δ k ω ^ 2) =
      (1 / (N : ℝ) ^ 2) • fun ω ↦
        ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, Y r ω * Y s ω := by
    ext ω
    simp only [Pi.smul_apply, smul_eq_mul,
      freqMartDiffPlus_eq_avg_centered πPlus πMinus V hN δ k ω]
    have hsum2 : (∑ r ∈ Finset.range N, Y r ω) ^ 2 =
        ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, Y r ω * Y s ω := by
      rw [sq, Finset.sum_mul_sum]
    change ((1 / (N : ℝ)) * ∑ r ∈ Finset.range N, Y r ω) ^ 2 = _
    rw [mul_pow, hsum2]
    ring
  rw [hsq_eq]
  have hrow_int : ∀ r ∈ Finset.range N,
      Integrable (fun ω ↦ ∑ s ∈ Finset.range N, Y r ω * Y s ω) μ := by
    intro r hr
    convert integrable_finsetSum' (Finset.range N) fun s hs ↦ hYY_int r hr s hs
    simp only [Finset.sum_apply]
  have houter := condExp_finset_sum (m := ℱ k) (Finset.range N)
    (fun r ω ↦ ∑ s ∈ Finset.range N, Y r ω * Y s ω) hrow_int
  have hinner_all : ∀ᵐ ω ∂μ, ∀ r : ↥(Finset.range N),
      μ[fun ω' ↦ ∑ s ∈ Finset.range N, Y r.1 ω' * Y s ω' | ℱ k] ω =
        ∑ s ∈ Finset.range N, μ[fun ω' ↦ Y r.1 ω' * Y s ω' | ℱ k] ω :=
    ae_all_iff.mpr fun r ↦
      condExp_finset_sum (m := ℱ k) (Finset.range N) (fun s ω ↦ Y r.1 ω * Y s ω) (hYY_int r.1 r.2)
  have hcell_all : ∀ᵐ ω ∂μ, ∀ p : ↥(Finset.range N ×ˢ Finset.range N),
      μ[fun ω' ↦ Y p.1.1 ω' * Y p.1.2 ω' | ℱ k] ω =
        if p.1.2 = p.1.1 then D ω else 0 := by
    refine ae_all_iff.mpr fun p ↦ ?_
    obtain ⟨⟨r, s⟩, hrs⟩ := p
    rw [Finset.mem_product] at hrs
    rcases eq_or_ne s r with rfl | hsr
    · filter_upwards [hdiag s hrs.1] with ω hd
      rw [hd]
      simp
    · filter_upwards [hδ_orth k r (Finset.mem_range.mp hrs.1)
        s (Finset.mem_range.mp hrs.2) (Ne.symm hsr)] with ω ho
      simp only [Pi.zero_apply] at ho
      rw [ho]
      simp [hsr]
  have hN0 : (N : ℝ) ≠ 0 := nat_cast_ne_zero_of_one_le hN
  filter_upwards [condExp_smul (1 / (N : ℝ) ^ 2)
      (fun ω ↦ ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, Y r ω * Y s ω) (ℱ k),
    houter, hinner_all, hcell_all] with ω hsm ho hi hc
  simp only [Pi.smul_apply, smul_eq_mul] at hsm ho ⊢
  rw [hsm, ho]
  have hsum_eq : ∑ r ∈ Finset.range N,
      μ[fun ω' ↦ ∑ s ∈ Finset.range N, Y r ω' * Y s ω' | ℱ k] ω = (N : ℝ) * D ω := by
    calc ∑ r ∈ Finset.range N, μ[fun ω' ↦ ∑ s ∈ Finset.range N, Y r ω' * Y s ω' | ℱ k] ω
        = ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
            μ[fun ω' ↦ Y r ω' * Y s ω' | ℱ k] ω :=
          Finset.sum_congr rfl fun r hr ↦ hi ⟨r, hr⟩
      _ = ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, (if s = r then D ω else 0) :=
          Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦
            hc ⟨(r, s), Finset.mem_product.mpr ⟨hr, hs⟩⟩
      _ = ∑ _r ∈ Finset.range N, D ω :=
          Finset.sum_congr rfl fun r hr ↦ by
            rw [Finset.sum_ite_eq']
            simp [hr]
      _ = (N : ℝ) * D ω := by simp
  rw [hsum_eq]
  field_simp
  rfl

/-- Conditional second moment of `binaryMartDiff`:
`E[(Δμ_N(k + 1))^2 | ℱ k] = (1 - V(S_N(k))^2) / N` almost surely. -/
theorem condExp_binaryMartDiff_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {πPlus πMinus V : ℝ} (hπ : πPlus + πMinus = 1) {N : ℕ} (hN : 1 ≤ N)
    (δ : ℕ → ℕ → Ω → ℝ)
    (hδ_meas : ∀ k, ∀ r < N, StronglyMeasurable[ℱ k] (δ k r))
    (hδ_val : ∀ k, ∀ r < N, ∀ ω, δ k r ω = 1 ∨ δ k r ω = -1)
    (hδ_mean : ∀ k, ∀ r < N, μ[sampleIndPlus (δ (k + 1)) r | ℱ k] =ᵐ[μ]
      fun ω ↦ freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω))
    (hδ_orth : ∀ k, ∀ r < N, ∀ s < N, r ≠ s →
      μ[fun ω ↦
        (sampleIndPlus (δ (k + 1)) r ω -
          freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω)) *
        (sampleIndPlus (δ (k + 1)) s ω -
          freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω)) | ℱ k] =ᵐ[μ] 0)
    (k : ℕ) :
    μ[fun ω ↦ binaryMartDiff πPlus πMinus V N δ k ω ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ binaryDiffCoeffSq πPlus πMinus V (empBinaryAvg N (δ k) ω) / (N : ℝ) := by
  have hsq : (fun ω ↦ binaryMartDiff πPlus πMinus V N δ k ω ^ 2) =
      (4 : ℝ) • fun ω ↦ freqMartDiffPlus πPlus πMinus V N δ k ω ^ 2 := by
    ext ω
    simp only [Pi.smul_apply, smul_eq_mul,
      binaryMartDiff_eq_two_mul hN hπ (fun m r hr ↦ hδ_val m r hr ω)]
    ring
  rw [hsq]
  filter_upwards [condExp_smul (4 : ℝ)
      (fun ω ↦ freqMartDiffPlus πPlus πMinus V N δ k ω ^ 2) (ℱ k),
    condExp_freqMartDiffPlus_sq hπ hN δ hδ_meas hδ_val hδ_mean hδ_orth k] with ω hsm hplus
  simp only [Pi.smul_apply, smul_eq_mul] at hsm hplus ⊢
  rw [hsm, hplus]
  have hp := empFreqPlus_eq_half hN (fun r hr ↦ hδ_val k r hr ω)
  have hm := empFreqMinus_eq_half hN (fun r hr ↦ hδ_val k r hr ω)
  have h4 := four_mul_freqDiffCoeffSq_eq (V := V) hπ (c := empBinaryAvg N (δ k) ω)
  rw [← hp, ← hm] at h4
  rw [← h4]
  ring

end ProbabilisticMoments

/-! ### Canonical Markov-chain statistical experiment realization -/

section CanonicalWitness

private noncomputable def boolStateFreqPlus (N : ℕ) (x : Fin N → Bool) : ℝ :=
  (1 / (N : ℝ)) * ∑ r : Fin N, if x r then 1 else 0

private lemma boolStateFreqPlus_mem_Icc {N : ℕ} (hN : 1 ≤ N) (x : Fin N → Bool) :
    boolStateFreqPlus N x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [boolStateFreqPlus]
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ by split_ifs <;> norm_num), ?_⟩
  have hsum : ∑ r : Fin N, (if x r then (1 : ℝ) else 0) ≤ (N : ℝ) := by
    calc ∑ r : Fin N, (if x r then (1 : ℝ) else 0)
        ≤ ∑ _r : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ by split_ifs <;> norm_num
      _ = (N : ℝ) := by simp
  calc (1 / (N : ℝ)) * ∑ r : Fin N, (if x r then (1 : ℝ) else 0)
      ≤ (1 / (N : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := one_div_mul_cancel (nat_cast_ne_zero_of_one_le hN)

/-- Explicit homogeneous Markov transition kernel on `Fin N → Bool` whose coordinates at the next
stage are independent Bernoulli trials with success probability `V₊(S_N⁺(x))` clamped to `[0, 1]`.
-/
noncomputable def seTransitionKernel (πPlus πMinus V : ℝ) (N : ℕ) :
    ProbabilityTheory.Kernel (Fin N → Bool) (Fin N → Bool) :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun x ↦
    Measure.pi fun _ : Fin N ↦
      ProbabilityTheory.bernoulliMeasure true false
        (Set.projIcc 0 1 zero_le_one
          (freqCondMeanPlus πPlus πMinus V
            ((1 / (N : ℝ)) * ∑ r : Fin N, if x r then 1 else 0)))

/-- Definitional unfolding of `seTransitionKernel`. -/
theorem seTransitionKernel_def (πPlus πMinus V : ℝ) (N : ℕ) :
    seTransitionKernel πPlus πMinus V N =
      ProbabilityTheory.Kernel.ofFunOfCountable fun x ↦
        Measure.pi fun _ : Fin N ↦
          ProbabilityTheory.bernoulliMeasure true false
            (Set.projIcc 0 1 zero_le_one
              (freqCondMeanPlus πPlus πMinus V
                ((1 / (N : ℝ)) * ∑ r : Fin N, if x r then 1 else 0))) :=
  rfl

/-- Evaluation of `seTransitionKernel` at a state `x : Fin N → Bool`. -/
@[simp, grind =]
theorem seTransitionKernel_apply (πPlus πMinus V : ℝ) (N : ℕ) (x : Fin N → Bool) :
    seTransitionKernel πPlus πMinus V N x =
      Measure.pi fun _ : Fin N ↦
        ProbabilityTheory.bernoulliMeasure true false
          (Set.projIcc 0 1 zero_le_one
            (freqCondMeanPlus πPlus πMinus V
              ((1 / (N : ℝ)) * ∑ r : Fin N, if x r then 1 else 0))) :=
  rfl

instance isMarkovKernel_seTransitionKernel (πPlus πMinus V : ℝ) (N : ℕ) :
    ProbabilityTheory.IsMarkovKernel (seTransitionKernel πPlus πMinus V N) :=
  ⟨fun x ↦ by
    rw [seTransitionKernel_apply]
    infer_instance⟩

private lemma integral_bernoulliMeasure_bool (p : Set.Icc (0 : ℝ) 1) :
    ∫ b : Bool, (if b then (1 : ℝ) else 0)
      ∂(ProbabilityTheory.bernoulliMeasure true false p) = (p : ℝ) := by
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  simp

private lemma integral_seTransitionKernel_coord (πPlus πMinus V : ℝ) (N : ℕ)
    (x : Fin N → Bool) (i : Fin N) :
    ∫ z : Fin N → Bool, (if z i then (1 : ℝ) else 0)
      ∂(seTransitionKernel πPlus πMinus V N x) =
      ((Set.projIcc 0 1 zero_le_one
        (freqCondMeanPlus πPlus πMinus V (boolStateFreqPlus N x)) : Set.Icc (0 : ℝ) 1) : ℝ) := by
  let p : Set.Icc (0 : ℝ) 1 :=
    Set.projIcc 0 1 zero_le_one (freqCondMeanPlus πPlus πMinus V (boolStateFreqPlus N x))
  let μ₀ : Fin N → Measure Bool := fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p
  let ind : Bool → ℝ := fun b ↦ if b then 1 else 0
  rw [seTransitionKernel_apply]
  change ∫ z : Fin N → Bool, ind (z i) ∂(Measure.pi μ₀) = (p : ℝ)
  rw [← integral_map (measurable_pi_apply i).aemeasurable
      (measurable_of_countable ind).aestronglyMeasurable,
    (measurePreserving_eval μ₀ i).map_eq]
  exact integral_bernoulliMeasure_bool p

private lemma integral_seTransitionKernel_mul_coord (πPlus πMinus V : ℝ) (N : ℕ)
    (x : Fin N → Bool) {i j : Fin N} (hij : i ≠ j) :
    ∫ z : Fin N → Bool,
      (if z i then (1 : ℝ) else 0) * (if z j then (1 : ℝ) else 0)
        ∂(seTransitionKernel πPlus πMinus V N x) =
      ((Set.projIcc 0 1 zero_le_one
        (freqCondMeanPlus πPlus πMinus V (boolStateFreqPlus N x)) : Set.Icc (0 : ℝ) 1) : ℝ) *
      ((Set.projIcc 0 1 zero_le_one
        (freqCondMeanPlus πPlus πMinus V (boolStateFreqPlus N x)) : Set.Icc (0 : ℝ) 1) : ℝ) := by
  let p : Set.Icc (0 : ℝ) 1 :=
    Set.projIcc 0 1 zero_le_one (freqCondMeanPlus πPlus πMinus V (boolStateFreqPlus N x))
  let μ₀ : Fin N → Measure Bool := fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p
  let ind : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hind_coord : iIndepFun (fun (r : Fin N) (z : Fin N → Bool) ↦ z r) (Measure.pi μ₀) :=
    iIndepFun_pi (X := fun (_ : Fin N) (b : Bool) ↦ b) (fun _ ↦ measurable_id.aemeasurable)
  have hind : IndepFun (fun z : Fin N → Bool ↦ ind (z i))
      (fun z : Fin N → Bool ↦ ind (z j)) (Measure.pi μ₀) :=
    (hind_coord.indepFun hij).comp (measurable_of_countable ind) (measurable_of_countable ind)
  have hmul := hind.integral_fun_mul_eq_mul_integral
    ((measurable_of_countable ind).comp (measurable_pi_apply i)).aestronglyMeasurable
    ((measurable_of_countable ind).comp (measurable_pi_apply j)).aestronglyMeasurable
  rw [seTransitionKernel_apply]
  change ∫ z : Fin N → Bool, ind (z i) * ind (z j) ∂(Measure.pi μ₀) = (p : ℝ) * (p : ℝ)
  rw [hmul]
  congr 1
  · exact integral_seTransitionKernel_coord πPlus πMinus V N x i
  · exact integral_seTransitionKernel_coord πPlus πMinus V N x j

private lemma condExp_comp_eval_succ_markovChainLaw {α : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α]
    (ν : Measure α) [IsProbabilityMeasure ν] (κ : Kernel α α)
    [ProbabilityTheory.IsMarkovKernel κ]
    (k : ℕ) (g : α → ℝ) (hg_bdd : ∃ C : ℝ, ∀ a, |g a| ≤ C) :
    (TauCeti.Probability.markovChainLaw ν κ)[fun x ↦ g (x (k + 1)) |
        MeasureTheory.Filtration.piLE k] =ᵐ[TauCeti.Probability.markovChainLaw ν κ]
      fun x ↦ ∫ z, g z ∂(κ (x k)) := by
  obtain ⟨C, hC⟩ := hg_bdd
  have hfin :
      IsFiniteMeasure (TauCeti.Probability.markovChainLaw ((κ ^ k : Kernel α α) ∘ₘ ν) κ) := by
    rw [← Measure.markovChainLaw_map_shift_iterate]
    infer_instance
  have hint_shift : Integrable (fun y : ℕ → α ↦ g (y 1))
      (TauCeti.Probability.markovChainLaw ((κ ^ k : Kernel α α) ∘ₘ ν) κ) :=
    Integrable.of_bound
      ((measurable_of_countable g).comp (measurable_pi_apply 1)).aestronglyMeasurable
      C (ae_of_all _ fun y ↦ hC (y 1))
  have hce := Measure.condExp_shift_iterate_markovChainLaw ν κ k hint_shift
  have hshift_eq : (fun x : ℕ → α ↦ g (((TauCeti.Probability.shift α)^[k] x) 1)) =
      fun x : ℕ → α ↦ g (x (k + 1)) := by
    ext x
    rw [TauCeti.Probability.shift_iterate_apply, Nat.add_comm 1 k]
  rw [hshift_eq] at hce
  refine hce.trans (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hmap : (TauCeti.Probability.markovChainLaw (Measure.dirac (x k)) κ).map
      (fun y : ℕ → α ↦ y 1) = κ (x k) := by
    rw [show (fun y : ℕ → α ↦ y 1) = fun y ↦ y (0 + 1) from rfl,
      TauCeti.Probability.markovChainLaw_map_eval_succ,
      TauCeti.Probability.markovChainLaw_map_eval_zero,
      Measure.dirac_bind (Kernel.measurable κ)]
  rw [← integral_map (measurable_pi_apply 1).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable, hmap]

/-- Existence of a canonical Markov-chain statistical experiment realization on path space
`ℕ → (Fin N → Bool)` satisfying all measurability, `±1`-valuedness, conditional mean, and
conditional orthogonality hypotheses for every `1 ≤ N`, `0 < π₋ < π₊ < 1` (`π₊ + π₋ = 1`),
and `0 < V ≤ 4`. -/
theorem exists_statisticalExperiment_witness
    {N : ℕ} (hN : 1 ≤ N) {πPlus πMinus V : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℕ mΩ) (δ : ℕ → ℕ → Ω → ℝ),
      IsProbabilityMeasure μ ∧
      (∀ k, ∀ r < N, StronglyMeasurable[ℱ k] (δ k r)) ∧
      (∀ k, ∀ r < N, ∀ ω, δ k r ω = 1 ∨ δ k r ω = -1) ∧
      (∀ k, ∀ r < N, μ[sampleIndPlus (δ (k + 1)) r | ℱ k] =ᵐ[μ]
        fun ω ↦ freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω)) ∧
      (∀ k, ∀ r < N, ∀ s < N, r ≠ s →
        μ[fun ω ↦
          (sampleIndPlus (δ (k + 1)) r ω -
            freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω)) *
          (sampleIndPlus (δ (k + 1)) s ω -
            freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω)) | ℱ k] =ᵐ[μ] 0) := by
  let S := Fin N → Bool
  let mS : MeasurableSpace S := inferInstance
  let Ω := ℕ → S
  let mΩ : MeasurableSpace Ω := inferInstance
  let ν₀ : Measure S := Measure.dirac (fun _ : Fin N ↦ true)
  let κ := seTransitionKernel πPlus πMinus V N
  let μ : Measure Ω := TauCeti.Probability.markovChainLaw ν₀ κ
  let ℱ : Filtration ℕ mΩ := MeasureTheory.Filtration.piLE (X := fun _ : ℕ ↦ S)
  let δ : ℕ → ℕ → Ω → ℝ :=
    fun k r ω ↦ if hr : r < N then (if ω k ⟨r, hr⟩ then 1 else -1) else 1
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hsamp : ∀ m r (hr : r < N) (ω : Ω),
      sampleIndPlus (δ m) r ω = if ω m ⟨r, hr⟩ then (1 : ℝ) else 0 := by
    intro m r hr ω
    simp only [sampleIndPlus_apply, δ, hr, ↓reduceDIte]
    cases ω m ⟨r, hr⟩ <;> norm_num
  have hemp : ∀ m (ω : Ω), empFreqPlus N (δ m) ω = boolStateFreqPlus N (ω m) := by
    intro m ω
    rw [empFreqPlus_apply, boolStateFreqPlus]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range fun r ↦ sampleIndPlus (δ m) r ω]
    exact Finset.sum_congr rfl fun r _ ↦ hsamp m r.1 r.2 ω
  have hclamp : ∀ x : S,
      ((Set.projIcc 0 1 zero_le_one
        (freqCondMeanPlus πPlus πMinus V (boolStateFreqPlus N x)) : Set.Icc (0 : ℝ) 1) : ℝ) =
        freqCondMeanPlus πPlus πMinus V (boolStateFreqPlus N x) := by
    intro x
    have hmem := freqCondMeanPlus_mem_Icc hπ hV0 hV4 hπMinus hπ_lt (boolStateFreqPlus_mem_Icc hN x)
    rw [Set.projIcc_of_mem zero_le_one hmem]
  refine ⟨Ω, mΩ, μ, ℱ, δ, hprob, ?_, ?_, ?_, ?_⟩
  · intro k r hr
    have hcomp : δ k r = (fun x : S ↦ if x ⟨r, hr⟩ then (1 : ℝ) else -1) ∘
        (fun ω : Ω ↦ ω k) := by
      ext ω
      simp [δ, hr]
    rw [hcomp]
    exact ((measurable_of_countable _).comp (Filtration.adapted_piLE k)).stronglyMeasurable
  · intro k r hr ω
    simp only [δ, hr, ↓reduceDIte]
    cases ω k ⟨r, hr⟩ <;> simp
  · intro k r hr
    have hfn : sampleIndPlus (δ (k + 1)) r =
        fun ω : Ω ↦ (fun x : S ↦ if x ⟨r, hr⟩ then (1 : ℝ) else 0) (ω (k + 1)) := by
      ext ω
      exact hsamp (k + 1) r hr ω
    rw [hfn]
    have hce := condExp_comp_eval_succ_markovChainLaw ν₀ κ k
      (fun x : S ↦ if x ⟨r, hr⟩ then (1 : ℝ) else 0)
      ⟨1, fun x ↦ by split_ifs <;> norm_num⟩
    refine hce.trans (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [integral_seTransitionKernel_coord, hclamp (ω k), hemp k ω]
  · intro k r hr s hs hrs
    let ir : Fin N := ⟨r, hr⟩
    let is : Fin N := ⟨s, hs⟩
    have hiris : ir ≠ is := fun h ↦ hrs (Fin.mk.inj h)
    let f₁ : S → ℝ := fun x ↦ if x ir then 1 else 0
    let f₂ : S → ℝ := fun x ↦ if x is then 1 else 0
    let M : S → ℝ := fun x ↦ freqCondMeanPlus πPlus πMinus V (boolStateFreqPlus N x)
    let F₁ : Ω → ℝ := fun ω ↦ f₁ (ω (k + 1))
    let F₂ : Ω → ℝ := fun ω ↦ f₂ (ω (k + 1))
    let Mk : Ω → ℝ := fun ω ↦ M (ω k)
    let CM : ℝ := 1 + |V| * (1 + |πPlus|) * (1 + |πMinus|)
    have hCM : ∀ x : S, |M x| ≤ CM :=
      fun x ↦ abs_freqCondMeanPlus_le πPlus πMinus V (boolStateFreqPlus_mem_Icc hN x)
    have hM_meas : StronglyMeasurable[ℱ k] Mk :=
      ((measurable_of_countable M).comp (Filtration.adapted_piLE k)).stronglyMeasurable
    have hf₁_int : Integrable F₁ μ :=
      Integrable.of_bound
        ((measurable_of_countable f₁).comp
          (measurable_pi_apply (k + 1))).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by dsimp [F₁, f₁]; split_ifs <;> norm_num)
    have hf₂_int : Integrable F₂ μ :=
      Integrable.of_bound
        ((measurable_of_countable f₂).comp
          (measurable_pi_apply (k + 1))).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by dsimp [F₂, f₂]; split_ifs <;> norm_num)
    have hf₁₂_int : Integrable (F₁ * F₂) μ :=
      Integrable.of_bound
        ((measurable_of_countable (fun x ↦ f₁ x * f₂ x)).comp
          (measurable_pi_apply (k + 1))).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by rw [Pi.mul_apply]; dsimp [F₁, F₂, f₁, f₂]; split_ifs <;> norm_num)
    have hMf₁_int : Integrable (Mk * F₁) μ := by
      refine Integrable.of_bound
        (((measurable_of_countable M).comp (measurable_pi_apply k)).mul
          ((measurable_of_countable f₁).comp (measurable_pi_apply (k + 1)))).aestronglyMeasurable
        (CM * 1) (ae_of_all _ fun ω ↦ ?_)
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCM (ω k)) (by dsimp [F₁, f₁]; split_ifs <;> norm_num)
        (abs_nonneg _) (by positivity)
    have hMf₂_int : Integrable (Mk * F₂) μ := by
      refine Integrable.of_bound
        (((measurable_of_countable M).comp (measurable_pi_apply k)).mul
          ((measurable_of_countable f₂).comp (measurable_pi_apply (k + 1)))).aestronglyMeasurable
        (CM * 1) (ae_of_all _ fun ω ↦ ?_)
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCM (ω k)) (by dsimp [F₂, f₂]; split_ifs <;> norm_num)
        (abs_nonneg _) (by positivity)
    have hMM_int : Integrable (Mk * Mk) μ := by
      refine Integrable.of_bound
        ((hM_meas.mul hM_meas).mono (ℱ.le k)).aestronglyMeasurable
        (CM * CM) (ae_of_all _ fun ω ↦ ?_)
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCM (ω k)) (hCM (ω k)) (abs_nonneg _) (by positivity)
    have hce1 : μ[F₁ | ℱ k] =ᵐ[μ] Mk := by
      refine (condExp_comp_eval_succ_markovChainLaw ν₀ κ k f₁
        ⟨1, fun x ↦ by dsimp [f₁]; split_ifs <;> norm_num⟩).trans (ae_of_all _ fun ω ↦ ?_)
      dsimp only [Mk]
      rw [integral_seTransitionKernel_coord, hclamp (ω k)]
    have hce2 : μ[F₂ | ℱ k] =ᵐ[μ] Mk := by
      refine (condExp_comp_eval_succ_markovChainLaw ν₀ κ k f₂
        ⟨1, fun x ↦ by dsimp [f₂]; split_ifs <;> norm_num⟩).trans (ae_of_all _ fun ω ↦ ?_)
      dsimp only [Mk]
      rw [integral_seTransitionKernel_coord, hclamp (ω k)]
    have hce12 : μ[F₁ * F₂ | ℱ k] =ᵐ[μ] Mk * Mk := by
      refine (condExp_comp_eval_succ_markovChainLaw ν₀ κ k (fun x ↦ f₁ x * f₂ x)
        ⟨1, fun x ↦ by dsimp [f₁, f₂]; split_ifs <;> norm_num⟩).trans (ae_of_all _ fun ω ↦ ?_)
      simp only [Pi.mul_apply, Mk]
      rw [integral_seTransitionKernel_mul_coord πPlus πMinus V N (ω k) hiris, hclamp (ω k)]
    have hpull1 : μ[Mk * F₁ | ℱ k] =ᵐ[μ] Mk * Mk := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hM_meas hMf₁_int hf₁_int,
        hce1] with ω hp h1
      simp only [Pi.mul_apply] at hp h1 ⊢
      rw [hp, h1]
    have hpull2 : μ[Mk * F₂ | ℱ k] =ᵐ[μ] Mk * Mk := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hM_meas hMf₂_int hf₂_int,
        hce2] with ω hp h2
      simp only [Pi.mul_apply] at hp h2 ⊢
      rw [hp, h2]
    have hMM_ce : μ[Mk * Mk | ℱ k] = Mk * Mk :=
      condExp_of_stronglyMeasurable (ℱ.le k) (hM_meas.mul hM_meas) hMM_int
    have hpt : (fun ω : Ω ↦
        (sampleIndPlus (δ (k + 1)) r ω -
          freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω)) *
        (sampleIndPlus (δ (k + 1)) s ω -
          freqCondMeanPlus πPlus πMinus V (empFreqPlus N (δ k) ω))) =
        ((F₁ * F₂ - Mk * F₁) - Mk * F₂) + Mk * Mk := by
      ext ω
      rw [hsamp (k + 1) r hr ω, hsamp (k + 1) s hs ω, hemp k ω]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      change (f₁ (ω (k + 1)) - M (ω k)) * (f₂ (ω (k + 1)) - M (ω k)) = _
      ring
    rw [hpt]
    filter_upwards [condExp_add ((hf₁₂_int.sub hMf₁_int).sub hMf₂_int) hMM_int (ℱ k),
      condExp_sub (hf₁₂_int.sub hMf₁_int) hMf₂_int (ℱ k),
      condExp_sub hf₁₂_int hMf₁_int (ℱ k), hce12, hpull1, hpull2] with ω ha hs2 hs1 h12 hp1 hp2
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply] at ha hs2 hs1 h12 hp1 hp2 ⊢
    rw [ha, hs2, hs1, h12, hp1, hp2, hMM_ce]
    simp only [Pi.mul_apply]
    ring

end CanonicalWitness

end Papers.arxiv_2008_03571
