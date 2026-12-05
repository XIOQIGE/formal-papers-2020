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
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Notation
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normal Approximation of the Stochastic Component

Conditional martingale increment decompositions, central limit theorems, and normal-approximated
difference stochastic equations (DSEs) from Section 6 of D. Koroliouk and V. S. Koroliuk,
"Differential diffusion model with two equilibrium states" (`arXiv:2008.03571`), formalized in
standard Lean axioms.

## Main declarations
- Centered single-sample steps and normalized martingale increments:
  `condCenteredFreqStep`, `condCenteredBinaryStep`, `condNormFreqMartDiff`,
  `condNormBinaryMartDiff`, together with their definitional and simplification lemmas.
- Single-sample and `N`-sample conditional first and second moment identities:
  `integral_condCenteredFreqStep_eq_zero`, `integral_condCenteredFreqStep_sq`,
  `integral_condCenteredBinaryStep_eq_zero`, `integral_condCenteredBinaryStep_sq`,
  `integral_condNormFreqMartDiff_eq_zero`, `integral_condNormFreqMartDiff_sq`,
  `integral_condNormBinaryMartDiff_eq_zero`, and `integral_condNormBinaryMartDiff_sq`.
- Conditional normal approximation theorems (Lyapunov CLT) and concrete product-space witness:
  `thm4_1_freq_clt`, `thm4_1_binary_clt`, `stageProductMeasure`, `stageFreqSample`,
  `stageBinarySample`, and `exists_thm4_1_witness`.
- Normal-approximated DSE recursions, step equations, conditional moments, and Gaussian process
  witness: `normalApproxFreqPlus`, `normalApproxBinary`, `prop6_1_normal_dse_freq`,
  `prop6_1_normal_dse_binary`, `prop6_1_normal_dse_condMoments`,
  `prop6_1_normal_dse_condMoments_zero`, `prop6_1_normal_dse_freq_condMoments`, and
  `exists_prop6_1_witness`.

## Source correspondence
- Section 6, Eqs. (6.7)–(6.15): `condCenteredFreqStep`, `condCenteredBinaryStep`,
  `condNormFreqMartDiff`, `condNormBinaryMartDiff` (representing the `√N`-normalized increments
  `√N Δμ_N⁺(p₊)` and `√N Δμ_N(c)`), and their single-sample and `N`-sample mean and second-moment
  identities.
- Section 6, Theorem 4.1, Eqs. (6.3)–(6.4): `thm4_1_freq_clt`, `thm4_1_binary_clt`, and
  `exists_thm4_1_witness`.
- Section 6, Proposition 6.1, Eqs. (6.16)–(6.17): `normalApproxFreqPlus`, `normalApproxBinary`,
  `prop6_1_normal_dse_freq`, `prop6_1_normal_dse_binary`, `prop6_1_normal_dse_condMoments`, and
  `prop6_1_normal_dse_freq_condMoments`.

## Formalization Notes
None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2008_03571

/-! ### Conditional centered steps and normalized martingale increments -/

/-- Centered single-sample frequency increment `η ω - V₊(p₊)` at state `p₊`. -/
def condCenteredFreqStep {Ω : Type*} (πPlus πMinus V pPlus : ℝ) (η : Ω → ℝ) (ω : Ω) : ℝ :=
  η ω - freqCondMeanPlus πPlus πMinus V pPlus

/-- Definitional unfolding of `condCenteredFreqStep`. -/
theorem condCenteredFreqStep_def {Ω : Type*} (πPlus πMinus V pPlus : ℝ) (η : Ω → ℝ) (ω : Ω) :
    condCenteredFreqStep πPlus πMinus V pPlus η ω =
      η ω - freqCondMeanPlus πPlus πMinus V pPlus := rfl

/-- Simplification rule for `condCenteredFreqStep`. -/
@[simp, grind =]
theorem condCenteredFreqStep_apply {Ω : Type*} (πPlus πMinus V pPlus : ℝ) (η : Ω → ℝ) (ω : Ω) :
    condCenteredFreqStep πPlus πMinus V pPlus η ω =
      η ω - freqCondMeanPlus πPlus πMinus V pPlus := rfl

/-- Centered single-sample binary increment `δ ω - V(c)` at state `c`. -/
noncomputable def condCenteredBinaryStep {Ω : Type*} (πPlus πMinus V c : ℝ)
    (δ : Ω → ℝ) (ω : Ω) : ℝ :=
  δ ω - binaryCondMean πPlus πMinus V c

/-- Definitional unfolding of `condCenteredBinaryStep`. -/
theorem condCenteredBinaryStep_def {Ω : Type*} (πPlus πMinus V c : ℝ) (δ : Ω → ℝ) (ω : Ω) :
    condCenteredBinaryStep πPlus πMinus V c δ ω = δ ω - binaryCondMean πPlus πMinus V c := rfl

/-- Simplification rule for `condCenteredBinaryStep`. -/
@[simp, grind =]
theorem condCenteredBinaryStep_apply {Ω : Type*} (πPlus πMinus V c : ℝ) (δ : Ω → ℝ) (ω : Ω) :
    condCenteredBinaryStep πPlus πMinus V c δ ω = δ ω - binaryCondMean πPlus πMinus V c := rfl

/-- Normalized conditional frequency martingale increment `(1 / √N) ∑ r < N, (η r ω - V₊(p₊))`. -/
noncomputable def condNormFreqMartDiff {Ω : Type*} (πPlus πMinus V pPlus : ℝ)
    (N : ℕ) (η : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / Real.sqrt (N : ℝ)) *
    ∑ r ∈ Finset.range N, condCenteredFreqStep πPlus πMinus V pPlus (η r) ω

/-- Definitional unfolding of `condNormFreqMartDiff`. -/
theorem condNormFreqMartDiff_def {Ω : Type*} (πPlus πMinus V pPlus : ℝ)
    (N : ℕ) (η : ℕ → Ω → ℝ) (ω : Ω) :
    condNormFreqMartDiff πPlus πMinus V pPlus N η ω = (1 / Real.sqrt (N : ℝ)) *
      ∑ r ∈ Finset.range N, condCenteredFreqStep πPlus πMinus V pPlus (η r) ω := rfl

/-- Simplification rule for `condNormFreqMartDiff`. -/
@[simp, grind =]
theorem condNormFreqMartDiff_apply {Ω : Type*} (πPlus πMinus V pPlus : ℝ)
    (N : ℕ) (η : ℕ → Ω → ℝ) (ω : Ω) :
    condNormFreqMartDiff πPlus πMinus V pPlus N η ω = (1 / Real.sqrt (N : ℝ)) *
      ∑ r ∈ Finset.range N, condCenteredFreqStep πPlus πMinus V pPlus (η r) ω := rfl

/-- Normalized conditional binary martingale increment `(1 / √N) ∑ r < N, (δ r ω - V(c))`. -/
noncomputable def condNormBinaryMartDiff {Ω : Type*} (πPlus πMinus V c : ℝ)
    (N : ℕ) (δ : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (1 / Real.sqrt (N : ℝ)) *
    ∑ r ∈ Finset.range N, condCenteredBinaryStep πPlus πMinus V c (δ r) ω

/-- Definitional unfolding of `condNormBinaryMartDiff`. -/
theorem condNormBinaryMartDiff_def {Ω : Type*} (πPlus πMinus V c : ℝ)
    (N : ℕ) (δ : ℕ → Ω → ℝ) (ω : Ω) :
    condNormBinaryMartDiff πPlus πMinus V c N δ ω = (1 / Real.sqrt (N : ℝ)) *
      ∑ r ∈ Finset.range N, condCenteredBinaryStep πPlus πMinus V c (δ r) ω := rfl

/-- Simplification rule for `condNormBinaryMartDiff`. -/
@[simp, grind =]
theorem condNormBinaryMartDiff_apply {Ω : Type*} (πPlus πMinus V c : ℝ)
    (N : ℕ) (δ : ℕ → Ω → ℝ) (ω : Ω) :
    condNormBinaryMartDiff πPlus πMinus V c N δ ω = (1 / Real.sqrt (N : ℝ)) *
      ∑ r ∈ Finset.range N, condCenteredBinaryStep πPlus πMinus V c (δ r) ω := rfl

/-! ### Single-sample and N-sample moment identities -/

section Moments

private lemma eq_indicator_one_of_zero_or_one {Ω : Type*} {η : Ω → ℝ}
    (hη01 : ∀ ω, η ω = 0 ∨ η ω = 1) :
    η = {ω | η ω = 1}.indicator (fun _ ↦ (1 : ℝ)) := by
  ext ω; rcases hη01 ω with h0 | h1 <;> simp [*]

private lemma integrable_of_zero_or_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {η : Ω → ℝ}
    (hη_meas : AEMeasurable η μ) (hη01 : ∀ ω, η ω = 0 ∨ η ω = 1) :
    Integrable η μ := by
  refine Integrable.of_bound hη_meas.aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
  rcases hη01 ω with h0 | h1 <;> simp [*]

private lemma integral_eq_of_zero_or_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {η : Ω → ℝ} {q : ℝ}
    (hη_meas : AEMeasurable η μ) (hη01 : ∀ ω, η ω = 0 ∨ η ω = 1)
    (hq : 0 ≤ q) (hprob : μ {ω | η ω = 1} = ENNReal.ofReal q) :
    ∫ ω, η ω ∂μ = q := by
  have hs : NullMeasurableSet {ω | η ω = 1} μ :=
    hη_meas.nullMeasurable (measurableSet_singleton (1 : ℝ))
  conv_lhs => rw [eq_indicator_one_of_zero_or_one hη01]
  rw [integral_indicator₀ hs, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, hprob, ENNReal.toReal_ofReal hq]

private lemma integrable_of_neg_one_or_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {δ : Ω → ℝ}
    (hδ_meas : AEMeasurable δ μ) (hδ11 : ∀ ω, δ ω = -1 ∨ δ ω = 1) :
    Integrable δ μ := by
  refine Integrable.of_bound hδ_meas.aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
  rcases hδ11 ω with h1 | h1 <;> simp [*]

private lemma integral_eq_of_neg_one_or_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {δ : Ω → ℝ} {m : ℝ}
    (hδ_meas : AEMeasurable δ μ) (hδ11 : ∀ ω, δ ω = -1 ∨ δ ω = 1)
    (hm : -1 ≤ m) (hprob : μ {ω | δ ω = 1} = ENNReal.ofReal ((1 + m) / 2)) :
    ∫ ω, δ ω ∂μ = m := by
  let η : Ω → ℝ := fun ω ↦ (δ ω + 1) / 2
  have hη_meas : AEMeasurable η μ := (hδ_meas.add_const 1).div_const 2
  have hη01 : ∀ ω, η ω = 0 ∨ η ω = 1 := fun ω ↦ by
    dsimp only [η]
    rcases hδ11 ω with h1 | h1 <;> [left; right] <;> (rw [h1]; norm_num)
  have hset : {ω | η ω = 1} = {ω | δ ω = 1} := by
    ext ω; simp only [η, Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hη_int : ∫ ω, η ω ∂μ = (1 + m) / 2 :=
    integral_eq_of_zero_or_one hη_meas hη01 (by linarith) (hset ▸ hprob)
  have hδ_eq : δ = fun ω ↦ 2 * η ω - 1 := funext fun ω ↦ by dsimp only [η]; ring
  rw [hδ_eq, integral_sub ((integrable_of_zero_or_one hη_meas hη01).const_mul 2)
    (integrable_const 1), integral_const_mul, hη_int, integral_const, probReal_univ,
    smul_eq_mul, mul_one]
  ring

private lemma memLp_two_condCenteredFreqStep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {πPlus πMinus V pPlus : ℝ}
    (hpPlus_mem : freqCondMeanPlus πPlus πMinus V pPlus ∈ Set.Icc 0 1)
    {η : Ω → ℝ} (hη_meas : AEMeasurable η μ) (hη01 : ∀ ω, η ω = 0 ∨ η ω = 1) :
    MemLp (condCenteredFreqStep πPlus πMinus V pPlus η) 2 μ := by
  refine MemLp.of_bound (hη_meas.sub_const _).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, condCenteredFreqStep_apply, abs_le]
  rcases hη01 ω with h0 | h1
  · rw [h0, zero_sub]; exact ⟨by linarith [hpPlus_mem.2], by linarith [hpPlus_mem.1]⟩
  · rw [h1]; exact ⟨by linarith [hpPlus_mem.2], by linarith [hpPlus_mem.1]⟩

private lemma memLp_two_condCenteredBinaryStep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {πPlus πMinus V c : ℝ}
    (hc_mem : binaryCondMean πPlus πMinus V c ∈ Set.Icc (-1) 1)
    {δ : Ω → ℝ} (hδ_meas : AEMeasurable δ μ) (hδ11 : ∀ ω, δ ω = -1 ∨ δ ω = 1) :
    MemLp (condCenteredBinaryStep πPlus πMinus V c δ) 2 μ := by
  refine MemLp.of_bound (hδ_meas.sub_const _).aestronglyMeasurable 2 (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, condCenteredBinaryStep_apply, abs_le]
  rcases hδ11 ω with h1 | h1
  · rw [h1]; exact ⟨by linarith [hc_mem.2], by linarith [hc_mem.1]⟩
  · rw [h1]; exact ⟨by linarith [hc_mem.2], by linarith [hc_mem.1]⟩

/-- A centered `{0, 1}`-valued sample increment `η - V₊(p₊)` with conditional success probability
`V₊(p₊)` has expectation `0`. -/
theorem integral_condCenteredFreqStep_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {πPlus πMinus V pPlus : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hpPlus : pPlus ∈ Set.Icc 0 1)
    {η : Ω → ℝ} (hη_meas : AEMeasurable η μ) (hη01 : ∀ ω, η ω = 0 ∨ η ω = 1)
    (hprob : μ {ω | η ω = 1} = ENNReal.ofReal (freqCondMeanPlus πPlus πMinus V pPlus)) :
    ∫ ω, condCenteredFreqStep πPlus πMinus V pPlus η ω ∂μ = 0 := by
  have hmem := freqCondMeanPlus_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hpPlus
  have hη_int := integrable_of_zero_or_one hη_meas hη01
  have hη_mean := integral_eq_of_zero_or_one hη_meas hη01 hmem.1 hprob
  simp_rw [condCenteredFreqStep_apply]
  rw [integral_sub hη_int (integrable_const _), hη_mean, integral_const, probReal_univ,
    smul_eq_mul, one_mul, sub_self]

/-- A centered `{0, 1}`-valued sample increment `η - V₊(p₊)` with conditional success probability
`V₊(p₊)` has second moment `V₊(p₊) * V₋(1 - p₊)`. -/
theorem integral_condCenteredFreqStep_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {πPlus πMinus V pPlus : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hpPlus : pPlus ∈ Set.Icc 0 1)
    {η : Ω → ℝ} (hη_meas : AEMeasurable η μ) (hη01 : ∀ ω, η ω = 0 ∨ η ω = 1)
    (hprob : μ {ω | η ω = 1} = ENNReal.ofReal (freqCondMeanPlus πPlus πMinus V pPlus)) :
    ∫ ω, condCenteredFreqStep πPlus πMinus V pPlus η ω ^ 2 ∂μ =
      freqDiffCoeffSq πPlus πMinus V pPlus (1 - pPlus) := by
  set q : ℝ := freqCondMeanPlus πPlus πMinus V pPlus
  have hmem := freqCondMeanPlus_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hpPlus
  have hη_int := integrable_of_zero_or_one hη_meas hη01
  have hη_mean := integral_eq_of_zero_or_one hη_meas hη01 hmem.1 hprob
  have hsq_eq : (fun ω ↦ condCenteredFreqStep πPlus πMinus V pPlus η ω ^ 2) =
      fun ω ↦ (1 - 2 * q) * η ω + q ^ 2 := by
    ext ω; rw [condCenteredFreqStep_apply]
    rcases hη01 ω with h0 | h1 <;> [rw [h0]; rw [h1]] <;> ring
  rw [hsq_eq, integral_add (hη_int.const_mul (1 - 2 * q)) (integrable_const (q ^ 2)),
    integral_const_mul, hη_mean, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hprod := freqCondMeanPlus_mul_one_sub_eq (V := V) hπ (add_sub_cancel pPlus 1)
  have halg : (1 - 2 * q) * q + q ^ 2 = q * (1 - q) := by ring
  rw [halg, hprod]

/-- A centered `{-1, 1}`-valued binary increment `δ - V(c)` with conditional `+1` probability
`(1 + V(c)) / 2` has expectation `0`. -/
theorem integral_condCenteredBinaryStep_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hc : c ∈ Set.Icc (-1) 1)
    {δ : Ω → ℝ} (hδ_meas : AEMeasurable δ μ) (hδ11 : ∀ ω, δ ω = -1 ∨ δ ω = 1)
    (hprob : μ {ω | δ ω = 1} = ENNReal.ofReal ((1 + binaryCondMean πPlus πMinus V c) / 2)) :
    ∫ ω, condCenteredBinaryStep πPlus πMinus V c δ ω ∂μ = 0 := by
  have hmem := binaryCondMean_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hc
  have hδ_int := integrable_of_neg_one_or_one hδ_meas hδ11
  have hδ_mean := integral_eq_of_neg_one_or_one hδ_meas hδ11 hmem.1 hprob
  simp_rw [condCenteredBinaryStep_apply]
  rw [integral_sub hδ_int (integrable_const _), hδ_mean, integral_const, probReal_univ,
    smul_eq_mul, one_mul, sub_self]

/-- A centered `{-1, 1}`-valued binary increment `δ - V(c)` with conditional `+1` probability
`(1 + V(c)) / 2` has second moment `σ²(c) = 1 - V(c)²`. -/
theorem integral_condCenteredBinaryStep_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hc : c ∈ Set.Icc (-1) 1)
    {δ : Ω → ℝ} (hδ_meas : AEMeasurable δ μ) (hδ11 : ∀ ω, δ ω = -1 ∨ δ ω = 1)
    (hprob : μ {ω | δ ω = 1} = ENNReal.ofReal ((1 + binaryCondMean πPlus πMinus V c) / 2)) :
    ∫ ω, condCenteredBinaryStep πPlus πMinus V c δ ω ^ 2 ∂μ =
      binaryDiffCoeffSq πPlus πMinus V c := by
  set m : ℝ := binaryCondMean πPlus πMinus V c
  have hmem := binaryCondMean_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hc
  have hδ_int := integrable_of_neg_one_or_one hδ_meas hδ11
  have hδ_mean := integral_eq_of_neg_one_or_one hδ_meas hδ11 hmem.1 hprob
  have hsq_eq : (fun ω ↦ condCenteredBinaryStep πPlus πMinus V c δ ω ^ 2) =
      fun ω ↦ (1 + m ^ 2) - 2 * m * δ ω := by
    ext ω; rw [condCenteredBinaryStep_apply]
    rcases hδ11 ω with h1 | h1 <;> rw [h1] <;> ring
  rw [hsq_eq, integral_sub (integrable_const (1 + m ^ 2)) (hδ_int.const_mul (2 * m)),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hδ_mean,
    binaryDiffCoeffSq_apply]
  ring

private lemma integral_sum_sq_of_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {N : ℕ} {X : ℕ → Ω → ℝ} {v : ℝ}
    (hmem : ∀ r < N, MemLp (X r) 2 μ)
    (hindep : iIndepFun ((Finset.range N).restrict X) μ)
    (hmean : ∀ r < N, ∫ ω, X r ω ∂μ = 0)
    (hsq : ∀ r < N, ∫ ω, X r ω ^ 2 ∂μ = v) :
    ∫ ω, (∑ r ∈ Finset.range N, X r ω) ^ 2 ∂μ = (N : ℝ) * v := by
  have hsq_exp : (fun ω ↦ (∑ r ∈ Finset.range N, X r ω) ^ 2) =
      fun ω ↦ ∑ r ∈ Finset.range N, ∑ q ∈ Finset.range N, X r ω * X q ω := by
    ext ω; rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
  have hint1 : ∀ r ∈ Finset.range N,
      Integrable (fun ω ↦ ∑ q ∈ Finset.range N, X r ω * X q ω) μ := fun r hr ↦
    integrable_finsetSum _ fun q hq ↦
      (hmem r (Finset.mem_range.mp hr)).integrable_mul (hmem q (Finset.mem_range.mp hq))
  rw [hsq_exp, integral_finsetSum (Finset.range N) hint1]
  have houter : ∀ r ∈ Finset.range N,
      ∫ ω, (∑ q ∈ Finset.range N, X r ω * X q ω) ∂μ = v := fun r hr ↦ by
    have hrN : r < N := Finset.mem_range.mp hr
    have hint2 : ∀ q ∈ Finset.range N, Integrable (fun ω ↦ X r ω * X q ω) μ := fun q hq ↦
      (hmem r hrN).integrable_mul (hmem q (Finset.mem_range.mp hq))
    rw [integral_finsetSum (Finset.range N) hint2,
      ← Finset.add_sum_erase (Finset.range N) (fun q ↦ ∫ ω, X r ω * X q ω ∂μ) hr]
    have hdiag : ∫ ω, X r ω * X r ω ∂μ = v := by simpa only [sq] using hsq r hrN
    have hoff : ∑ q ∈ (Finset.range N).erase r, ∫ ω, X r ω * X q ω ∂μ = 0 := by
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hqN : q < N := Finset.mem_range.mp (Finset.mem_of_mem_erase hq)
      have hrq : (⟨r, hr⟩ : Finset.range N) ≠ ⟨q, Finset.mem_of_mem_erase hq⟩ :=
        fun h ↦ Finset.ne_of_mem_erase hq (congrArg Subtype.val h).symm
      have hind : IndepFun (X r) (X q) μ := hindep.indepFun hrq
      rw [hind.integral_fun_mul_eq_mul_integral
        (hmem r hrN).aestronglyMeasurable (hmem q hqN).aestronglyMeasurable,
        hmean r hrN, zero_mul]
    rw [hdiag, hoff, add_zero]
  rw [Finset.sum_congr rfl houter, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The `N`-sample normalized conditional frequency martingale increment has expectation `0`. -/
theorem integral_condNormFreqMartDiff_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {πPlus πMinus V pPlus : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hpPlus : pPlus ∈ Set.Icc 0 1)
    (N : ℕ) {η : ℕ → Ω → ℝ}
    (hη_meas : ∀ r < N, AEMeasurable (η r) μ) (hη01 : ∀ r < N, ∀ ω, η r ω = 0 ∨ η r ω = 1)
    (hprob : ∀ r < N, μ {ω | η r ω = 1} = ENNReal.ofReal (freqCondMeanPlus πPlus πMinus V pPlus)) :
    ∫ ω, condNormFreqMartDiff πPlus πMinus V pPlus N η ω ∂μ = 0 := by
  have hmem := freqCondMeanPlus_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hpPlus
  simp_rw [condNormFreqMartDiff_apply]
  rw [integral_const_mul, integral_finsetSum _ fun r hr ↦
    (memLp_two_condCenteredFreqStep hmem (hη_meas r (Finset.mem_range.mp hr))
      (hη01 r (Finset.mem_range.mp hr))).integrable one_le_two]
  have hzero : ∑ r ∈ Finset.range N,
      ∫ ω, condCenteredFreqStep πPlus πMinus V pPlus (η r) ω ∂μ = 0 :=
    Finset.sum_eq_zero fun r hr ↦
      integral_condCenteredFreqStep_eq_zero hπ hV0 hV4 hπMinus hπ_lt hpPlus
        (hη_meas r (Finset.mem_range.mp hr)) (hη01 r (Finset.mem_range.mp hr))
        (hprob r (Finset.mem_range.mp hr))
  rw [hzero, mul_zero]

/-- For `0 < N`, the `N`-sample normalized conditional frequency martingale increment has second
moment `V₊(p₊) * V₋(1 - p₊)`. -/
theorem integral_condNormFreqMartDiff_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {πPlus πMinus V pPlus : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hpPlus : pPlus ∈ Set.Icc 0 1)
    {N : ℕ} (hN : 0 < N) {η : ℕ → Ω → ℝ}
    (hη_meas : ∀ r < N, AEMeasurable (η r) μ) (hη01 : ∀ r < N, ∀ ω, η r ω = 0 ∨ η r ω = 1)
    (hindep : iIndepFun ((Finset.range N).restrict η) μ)
    (hprob : ∀ r < N, μ {ω | η r ω = 1} = ENNReal.ofReal (freqCondMeanPlus πPlus πMinus V pPlus)) :
    ∫ ω, condNormFreqMartDiff πPlus πMinus V pPlus N η ω ^ 2 ∂μ =
      freqDiffCoeffSq πPlus πMinus V pPlus (1 - pPlus) := by
  have hmem := freqCondMeanPlus_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hpPlus
  let X : ℕ → Ω → ℝ := fun r ω ↦ condCenteredFreqStep πPlus πMinus V pPlus (η r) ω
  have hX_mem : ∀ r < N, MemLp (X r) 2 μ := fun r hr ↦
    memLp_two_condCenteredFreqStep hmem (hη_meas r hr) (hη01 r hr)
  have hX_indep : iIndepFun ((Finset.range N).restrict X) μ :=
    hindep.comp (fun _ y ↦ y - freqCondMeanPlus πPlus πMinus V pPlus) (fun _ ↦ by fun_prop)
  have hX_mean : ∀ r < N, ∫ ω, X r ω ∂μ = 0 := fun r hr ↦
    integral_condCenteredFreqStep_eq_zero hπ hV0 hV4 hπMinus hπ_lt hpPlus
      (hη_meas r hr) (hη01 r hr) (hprob r hr)
  have hX_sq : ∀ r < N, ∫ ω, X r ω ^ 2 ∂μ = freqDiffCoeffSq πPlus πMinus V pPlus (1 - pPlus) :=
    fun r hr ↦ integral_condCenteredFreqStep_sq hπ hV0 hV4 hπMinus hπ_lt hpPlus
      (hη_meas r hr) (hη01 r hr) (hprob r hr)
  have hrew : (fun ω ↦ condNormFreqMartDiff πPlus πMinus V pPlus N η ω ^ 2) =
      fun ω ↦ (1 / (N : ℝ)) * (∑ r ∈ Finset.range N, X r ω) ^ 2 := by
    ext ω; rw [condNormFreqMartDiff_apply, mul_pow, one_div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [hrew, integral_const_mul, integral_sum_sq_of_iIndepFun hX_mem hX_indep hX_mean hX_sq]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

/-- The `N`-sample normalized conditional binary martingale increment has expectation `0`. -/
theorem integral_condNormBinaryMartDiff_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hc : c ∈ Set.Icc (-1) 1)
    (N : ℕ) {δ : ℕ → Ω → ℝ}
    (hδ_meas : ∀ r < N, AEMeasurable (δ r) μ) (hδ11 : ∀ r < N, ∀ ω, δ r ω = -1 ∨ δ r ω = 1)
    (hprob : ∀ r < N,
      μ {ω | δ r ω = 1} = ENNReal.ofReal ((1 + binaryCondMean πPlus πMinus V c) / 2)) :
    ∫ ω, condNormBinaryMartDiff πPlus πMinus V c N δ ω ∂μ = 0 := by
  have hmem := binaryCondMean_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hc
  simp_rw [condNormBinaryMartDiff_apply]
  rw [integral_const_mul, integral_finsetSum _ fun r hr ↦
    (memLp_two_condCenteredBinaryStep hmem (hδ_meas r (Finset.mem_range.mp hr))
      (hδ11 r (Finset.mem_range.mp hr))).integrable one_le_two]
  have hzero : ∑ r ∈ Finset.range N,
      ∫ ω, condCenteredBinaryStep πPlus πMinus V c (δ r) ω ∂μ = 0 :=
    Finset.sum_eq_zero fun r hr ↦
      integral_condCenteredBinaryStep_eq_zero hπ hV0 hV4 hπMinus hπ_lt hc
        (hδ_meas r (Finset.mem_range.mp hr)) (hδ11 r (Finset.mem_range.mp hr))
        (hprob r (Finset.mem_range.mp hr))
  rw [hzero, mul_zero]

/-- For `0 < N`, the `N`-sample normalized conditional binary martingale increment has second moment
`σ²(c) = 1 - V(c)²`. -/
theorem integral_condNormBinaryMartDiff_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hc : c ∈ Set.Icc (-1) 1)
    {N : ℕ} (hN : 0 < N) {δ : ℕ → Ω → ℝ}
    (hδ_meas : ∀ r < N, AEMeasurable (δ r) μ) (hδ11 : ∀ r < N, ∀ ω, δ r ω = -1 ∨ δ r ω = 1)
    (hindep : iIndepFun ((Finset.range N).restrict δ) μ)
    (hprob : ∀ r < N,
      μ {ω | δ r ω = 1} = ENNReal.ofReal ((1 + binaryCondMean πPlus πMinus V c) / 2)) :
    ∫ ω, condNormBinaryMartDiff πPlus πMinus V c N δ ω ^ 2 ∂μ =
      binaryDiffCoeffSq πPlus πMinus V c := by
  have hmem := binaryCondMean_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hc
  let X : ℕ → Ω → ℝ := fun r ω ↦ condCenteredBinaryStep πPlus πMinus V c (δ r) ω
  have hX_mem : ∀ r < N, MemLp (X r) 2 μ := fun r hr ↦
    memLp_two_condCenteredBinaryStep hmem (hδ_meas r hr) (hδ11 r hr)
  have hX_indep : iIndepFun ((Finset.range N).restrict X) μ :=
    hindep.comp (fun _ y ↦ y - binaryCondMean πPlus πMinus V c) (fun _ ↦ by fun_prop)
  have hX_mean : ∀ r < N, ∫ ω, X r ω ∂μ = 0 := fun r hr ↦
    integral_condCenteredBinaryStep_eq_zero hπ hV0 hV4 hπMinus hπ_lt hc
      (hδ_meas r hr) (hδ11 r hr) (hprob r hr)
  have hX_sq : ∀ r < N, ∫ ω, X r ω ^ 2 ∂μ = binaryDiffCoeffSq πPlus πMinus V c :=
    fun r hr ↦ integral_condCenteredBinaryStep_sq hπ hV0 hV4 hπMinus hπ_lt hc
      (hδ_meas r hr) (hδ11 r hr) (hprob r hr)
  have hrew : (fun ω ↦ condNormBinaryMartDiff πPlus πMinus V c N δ ω ^ 2) =
      fun ω ↦ (1 / (N : ℝ)) * (∑ r ∈ Finset.range N, X r ω) ^ 2 := by
    ext ω; rw [condNormBinaryMartDiff_apply, mul_pow, one_div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [hrew, integral_const_mul, integral_sum_sq_of_iIndepFun hX_mem hX_indep hX_mean hX_sq]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

end Moments

/-! ### Conditional normal approximation theorems (Lyapunov CLT) -/

section ConditionalCLT

private lemma tendsto_const_div_sqrt_succ (C : ℝ) :
    Tendsto (fun N : ℕ ↦ C / Real.sqrt ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  simpa using tendsto_const_nhds.div_atTop hsqrt

private lemma tendstoInDistribution_inv_sqrt_bounded {Ω : ℕ → Type*}
    {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (v : ℝ≥0)
    {Y : (N : ℕ) → ℕ → Ω N → ℝ} {C : ℝ}
    (hY_meas : ∀ N, ∀ r < N + 1, AEStronglyMeasurable (Y N r) (P N))
    (hY_bdd : ∀ N, ∀ r < N + 1, ∀ ω, |Y N r ω| ≤ C)
    (hY_indep : ∀ N, iIndepFun ((Finset.range (N + 1)).restrict (Y N)) (P N))
    (hY_mean : ∀ N, ∀ r < N + 1, ∫ ω, Y N r ω ∂P N = 0)
    (hY_sq : ∀ N, ∀ r < N + 1, ∫ ω, Y N r ω ^ 2 ∂P N = (v : ℝ))
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution
      (fun N ω ↦ (1 / Real.sqrt ((N + 1 : ℕ) : ℝ)) * ∑ r ∈ Finset.range (N + 1), Y N r ω)
      atTop Z P P' := by
  let s : ℕ → ℝ := fun N ↦ 1 / Real.sqrt ((N + 1 : ℕ) : ℝ)
  let X : (N : ℕ) → ℕ → Ω N → ℝ := fun N r ω ↦ s N * Y N r ω
  have hs_pos : ∀ N, 0 < s N := fun N ↦ by dsimp only [s]; positivity
  have hbound_pt : ∀ N, ∀ r < N + 1, ∀ ω,
      |X N r ω| ^ (2 + (1 : ℝ)) ≤ (s N * C) ^ 3 := fun N r hr ω ↦ by
    have h21 : (2 + (1 : ℝ)) = ((3 : ℕ) : ℝ) := by norm_num
    dsimp only [X]
    rw [h21, Real.rpow_natCast, abs_mul, abs_of_pos (hs_pos N)]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (hY_bdd N r hr ω) (hs_pos N).le) 3
  have hX_meas : ∀ N, ∀ r < N + 1, AEStronglyMeasurable (X N r) (P N) := fun N r hr ↦
    (hY_meas N r hr).const_mul (s N)
  have hX_int : ∀ N, ∀ r < N + 1,
      Integrable (fun ω ↦ |X N r ω| ^ (2 + (1 : ℝ))) (P N) := fun N r hr ↦ by
    refine Integrable.of_bound
      ((continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)).comp_aestronglyMeasurable
        (hX_meas N r hr).norm)
      ((s N * C) ^ 3) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hbound_pt N r hr ω
  have hX_lyap : Tendsto (fun N ↦ ∑ r ∈ Finset.range (N + 1),
      ∫ ω, |X N r ω| ^ (2 + (1 : ℝ)) ∂P N) atTop (𝓝 0) := by
    have hle_sum : ∀ N : ℕ, ∑ r ∈ Finset.range (N + 1),
        ∫ ω, |X N r ω| ^ (2 + (1 : ℝ)) ∂P N ≤ C ^ 3 / Real.sqrt ((N + 1 : ℕ) : ℝ) := fun N ↦ by
      have hterm : ∀ r ∈ Finset.range (N + 1),
          ∫ ω, |X N r ω| ^ (2 + (1 : ℝ)) ∂P N ≤ (s N * C) ^ 3 := fun r hr ↦ by
        refine (integral_mono (hX_int N r (Finset.mem_range.mp hr))
          (integrable_const ((s N * C) ^ 3))
          (hbound_pt N r (Finset.mem_range.mp hr))).trans_eq ?_
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp only [s]
      have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have hsq : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 = ((N + 1 : ℕ) : ℝ) := Real.sq_sqrt hN_pos.le
      have hsqrt_ne : Real.sqrt ((N + 1 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      field_simp; rw [hsq]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_div_sqrt_succ (C ^ 3))
      (fun _ ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hle_sum
  have hX_indep : ∀ N, iIndepFun ((Finset.range (N + 1)).restrict (X N)) (P N) := fun N ↦
    (hY_indep N).comp (fun _ y ↦ s N * y) (fun _ ↦ by fun_prop)
  have hX_mean : ∀ N, ∀ r < N + 1, ∫ ω, X N r ω ∂P N = 0 := fun N r hr ↦ by
    dsimp only [X]; rw [integral_const_mul, hY_mean N r hr, mul_zero]
  have hX_var : Tendsto (fun N ↦ ∑ r ∈ Finset.range (N + 1), ∫ ω, X N r ω ^ 2 ∂P N)
      atTop (𝓝 (v : ℝ)) := by
    refine tendsto_const_nhds.congr fun N ↦ ?_
    symm
    have hterm : ∀ r ∈ Finset.range (N + 1),
        ∫ ω, X N r ω ^ 2 ∂P N = (1 / ((N + 1 : ℕ) : ℝ)) * (v : ℝ) := fun r hr ↦ by
      have hrN : r < N + 1 := Finset.mem_range.mp hr
      have hrew : (fun ω ↦ X N r ω ^ 2) =
          fun ω ↦ (1 / ((N + 1 : ℕ) : ℝ)) * Y N r ω ^ 2 := funext fun ω ↦ by
        dsimp only [X, s]; rw [mul_pow, one_div_pow, Real.sq_sqrt (Nat.cast_nonneg (N + 1))]
      rw [hrew, integral_const_mul, hY_sq N r hrN]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    field_simp
  have hsum_eq : (fun N ω ↦ s N * ∑ r ∈ Finset.range (N + 1), Y N r ω) =
      fun N ω ↦ ∑ r ∈ Finset.range (N + 1), X N r ω := funext₂ fun N ω ↦ Finset.mul_sum _ _ _
  rw [hsum_eq]
  exact tendstoInDistribution_sum_of_lyapunov one_pos hX_meas hX_int hX_lyap
    hX_indep hX_mean hX_var hZ

/-- Conditional central limit theorem for normalized frequency martingale increments: row-wise
independent `{0, 1}`-valued arrays with conditional success probability `V₊(p₊)` converge in
distribution to a centered Gaussian law with variance `V₊(p₊) * V₋(1 - p₊)`. -/
theorem thm4_1_freq_clt {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {πPlus πMinus V pPlus : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hpPlus : pPlus ∈ Set.Icc 0 1)
    {η : (N : ℕ) → ℕ → Ω N → ℝ}
    (hη_meas : ∀ N, ∀ r < N + 1, AEMeasurable (η N r) (P N))
    (hη01 : ∀ N, ∀ r < N + 1, ∀ ω, η N r ω = 0 ∨ η N r ω = 1)
    (hindep : ∀ N, iIndepFun ((Finset.range (N + 1)).restrict (η N)) (P N))
    (hprob : ∀ N, ∀ r < N + 1,
      P N {ω | η N r ω = 1} = ENNReal.ofReal (freqCondMeanPlus πPlus πMinus V pPlus))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨freqDiffCoeffSq πPlus πMinus V pPlus (1 - pPlus),
      freqDiffCoeffSq_nonneg hπ hV0 hV4 hπMinus hπ_lt hpPlus
        ⟨sub_nonneg.mpr hpPlus.2, sub_le_self 1 hpPlus.1⟩⟩) P') :
    TendstoInDistribution
      (fun N ω ↦ condNormFreqMartDiff πPlus πMinus V pPlus (N + 1) (η N) ω)
      atTop Z P P' := by
  have hmem := freqCondMeanPlus_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hpPlus
  let v : ℝ≥0 := ⟨freqDiffCoeffSq πPlus πMinus V pPlus (1 - pPlus),
    freqDiffCoeffSq_nonneg hπ hV0 hV4 hπMinus hπ_lt hpPlus
      ⟨sub_nonneg.mpr hpPlus.2, sub_le_self 1 hpPlus.1⟩⟩
  let Y : (N : ℕ) → ℕ → Ω N → ℝ := fun N r ω ↦
    condCenteredFreqStep πPlus πMinus V pPlus (η N r) ω
  have hY_bdd : ∀ N, ∀ r < N + 1, ∀ ω, |Y N r ω| ≤ 1 := fun N r hr ω ↦ by
    dsimp only [Y, condCenteredFreqStep]; rw [abs_le]
    rcases hη01 N r hr ω with h0 | h1
    · rw [h0, zero_sub]; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    · rw [h1]; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  exact tendstoInDistribution_inv_sqrt_bounded v
    (fun N r hr ↦ (hη_meas N r hr).aestronglyMeasurable.sub aestronglyMeasurable_const)
    hY_bdd
    (fun N ↦ (hindep N).comp (fun _ y ↦ y - freqCondMeanPlus πPlus πMinus V pPlus)
      (fun _ ↦ by fun_prop))
    (fun N r hr ↦ integral_condCenteredFreqStep_eq_zero hπ hV0 hV4 hπMinus hπ_lt hpPlus
      (hη_meas N r hr) (hη01 N r hr) (hprob N r hr))
    (fun N r hr ↦ integral_condCenteredFreqStep_sq hπ hV0 hV4 hπMinus hπ_lt hpPlus
      (hη_meas N r hr) (hη01 N r hr) (hprob N r hr))
    hZ

/-- Conditional central limit theorem for normalized binary martingale increments: row-wise
independent `{-1, 1}`-valued arrays with conditional `+1` probability `(1 + V(c)) / 2` converge
in distribution to a centered Gaussian law with variance `σ²(c) = 1 - V(c)²`. -/
theorem thm4_1_binary_clt {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)}
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hc : c ∈ Set.Icc (-1) 1)
    {δ : (N : ℕ) → ℕ → Ω N → ℝ}
    (hδ_meas : ∀ N, ∀ r < N + 1, AEMeasurable (δ N r) (P N))
    (hδ11 : ∀ N, ∀ r < N + 1, ∀ ω, δ N r ω = -1 ∨ δ N r ω = 1)
    (hindep : ∀ N, iIndepFun ((Finset.range (N + 1)).restrict (δ N)) (P N))
    (hprob : ∀ N, ∀ r < N + 1,
      P N {ω | δ N r ω = 1} = ENNReal.ofReal ((1 + binaryCondMean πPlus πMinus V c) / 2))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨binaryDiffCoeffSq πPlus πMinus V c,
      binaryDiffCoeffSq_nonneg hπ hV0 hV4 hπMinus hπ_lt hc⟩) P') :
    TendstoInDistribution
      (fun N ω ↦ condNormBinaryMartDiff πPlus πMinus V c (N + 1) (δ N) ω)
      atTop Z P P' := by
  have hmem := binaryCondMean_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hc
  let v : ℝ≥0 := ⟨binaryDiffCoeffSq πPlus πMinus V c,
    binaryDiffCoeffSq_nonneg hπ hV0 hV4 hπMinus hπ_lt hc⟩
  let Y : (N : ℕ) → ℕ → Ω N → ℝ := fun N r ω ↦
    condCenteredBinaryStep πPlus πMinus V c (δ N r) ω
  have hY_bdd : ∀ N, ∀ r < N + 1, ∀ ω, |Y N r ω| ≤ 2 := fun N r hr ω ↦ by
    dsimp only [Y, condCenteredBinaryStep]; rw [abs_le]
    rcases hδ11 N r hr ω with h1 | h1
    · rw [h1]; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    · rw [h1]; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  exact tendstoInDistribution_inv_sqrt_bounded v
    (fun N r hr ↦ (hδ_meas N r hr).aestronglyMeasurable.sub aestronglyMeasurable_const)
    hY_bdd
    (fun N ↦ (hindep N).comp (fun _ y ↦ y - binaryCondMean πPlus πMinus V c)
      (fun _ ↦ by fun_prop))
    (fun N r hr ↦ integral_condCenteredBinaryStep_eq_zero hπ hV0 hV4 hπMinus hπ_lt hc
      (hδ_meas N r hr) (hδ11 N r hr) (hprob N r hr))
    (fun N r hr ↦ integral_condCenteredBinaryStep_sq hπ hV0 hV4 hπMinus hπ_lt hc
      (hδ_meas N r hr) (hδ11 N r hr) (hprob N r hr))
    hZ

end ConditionalCLT

/-! ### Concrete product-measure witness for conditional normal approximation -/

section ProductWitness

/-- Product probability measure on `Fin (N + 1) → Bool` with independent Bernoulli marginals
assigning success probability `q` clamped to `[0, 1]`. -/
noncomputable def stageProductMeasure (N : ℕ) (q : ℝ) : Measure (Fin (N + 1) → Bool) :=
  Measure.pi fun _ : Fin (N + 1) ↦
    ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one q)

/-- Definitional unfolding of `stageProductMeasure`. -/
theorem stageProductMeasure_def (N : ℕ) (q : ℝ) :
    stageProductMeasure N q =
      Measure.pi fun _ : Fin (N + 1) ↦
        ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one q) := rfl

/-- Simplification rule for `stageProductMeasure`. -/
@[simp, grind =]
theorem stageProductMeasure_apply (N : ℕ) (q : ℝ) :
    stageProductMeasure N q =
      Measure.pi fun _ : Fin (N + 1) ↦
        ProbabilityTheory.bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one q) := rfl

/-- For every `q : ℝ`, the finite product measure `stageProductMeasure N q` is a probability
measure. -/
theorem isProbabilityMeasure_stageProductMeasure (N : ℕ) (q : ℝ) :
    IsProbabilityMeasure (stageProductMeasure N q) := by
  rw [stageProductMeasure_apply]
  infer_instance

/-- Coordinate indicator random variable on `Fin (N + 1) → Bool` taking values in `{0, 1}`. -/
def stageFreqSample (N r : ℕ) (ω : Fin (N + 1) → Bool) : ℝ :=
  if hr : r < N + 1 then if ω ⟨r, hr⟩ then 1 else 0 else 0

/-- Definitional unfolding of `stageFreqSample`. -/
theorem stageFreqSample_def (N r : ℕ) (ω : Fin (N + 1) → Bool) :
    stageFreqSample N r ω =
      if hr : r < N + 1 then if ω ⟨r, hr⟩ then 1 else 0 else 0 := rfl

/-- Simplification rule for `stageFreqSample`. -/
@[simp, grind =]
theorem stageFreqSample_apply (N r : ℕ) (ω : Fin (N + 1) → Bool) :
    stageFreqSample N r ω =
      if hr : r < N + 1 then if ω ⟨r, hr⟩ then 1 else 0 else 0 := rfl

/-- Coordinate binary random variable on `Fin (N + 1) → Bool` taking values in `{-1, 1}`. -/
def stageBinarySample (N r : ℕ) (ω : Fin (N + 1) → Bool) : ℝ :=
  2 * stageFreqSample N r ω - 1

/-- Definitional unfolding of `stageBinarySample`. -/
theorem stageBinarySample_def (N r : ℕ) (ω : Fin (N + 1) → Bool) :
    stageBinarySample N r ω = 2 * stageFreqSample N r ω - 1 := rfl

/-- Simplification rule for `stageBinarySample`. -/
@[simp, grind =]
theorem stageBinarySample_apply (N r : ℕ) (ω : Fin (N + 1) → Bool) :
    stageBinarySample N r ω = 2 * stageFreqSample N r ω - 1 := rfl

private lemma stageFreqSample_zero_or_one (N r : ℕ) (ω : Fin (N + 1) → Bool) :
    stageFreqSample N r ω = 0 ∨ stageFreqSample N r ω = 1 := by
  rw [stageFreqSample_apply]; split_ifs <;> simp

private lemma stageBinarySample_neg_one_or_one (N r : ℕ) (ω : Fin (N + 1) → Bool) :
    stageBinarySample N r ω = -1 ∨ stageBinarySample N r ω = 1 := by
  rw [stageBinarySample_apply]
  rcases stageFreqSample_zero_or_one N r ω with h0 | h1
  · left; rw [h0]; norm_num
  · right; rw [h1]; norm_num

private lemma iIndepFun_stageFreqSample (N : ℕ) (q : ℝ) :
    iIndepFun ((Finset.range (N + 1)).restrict (stageFreqSample N))
      (stageProductMeasure N q) := by
  have hpi : iIndepFun (fun (i : Fin (N + 1)) (ω : Fin (N + 1) → Bool) ↦
      if ω i then (1 : ℝ) else 0) (stageProductMeasure N q) := by
    rw [stageProductMeasure_apply]
    exact iIndepFun_pi (X := fun (_ : Fin (N + 1)) (b : Bool) ↦ if b then (1 : ℝ) else 0)
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
  let g : Finset.range (N + 1) → Fin (N + 1) := fun r ↦ ⟨r.1, Finset.mem_range.mp r.2⟩
  have hg : Function.Injective g := fun r₁ r₂ h ↦ Subtype.ext (congrArg Fin.val h)
  have hcomp := hpi.precomp hg
  have heq : (fun r : Finset.range (N + 1) ↦
      (fun (i : Fin (N + 1)) (ω : Fin (N + 1) → Bool) ↦ if ω i then (1 : ℝ) else 0) (g r)) =
      (Finset.range (N + 1)).restrict (stageFreqSample N) := by
    ext r ω
    have hr : r.1 < N + 1 := Finset.mem_range.mp r.2
    simp [g, stageFreqSample_apply, hr]
  rwa [heq] at hcomp

private lemma stageProductMeasure_stageFreqSample_eq_one (N r : ℕ) (hr : r < N + 1)
    {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    stageProductMeasure N q {ω | stageFreqSample N r ω = 1} = ENNReal.ofReal q := by
  let p : Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one q
  let μ₀ : Fin (N + 1) → Measure Bool := fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p
  let i : Fin (N + 1) := ⟨r, hr⟩
  let s : Fin (N + 1) → Set Bool := fun j ↦ if j = i then {true} else Set.univ
  have hset : {ω : Fin (N + 1) → Bool | stageFreqSample N r ω = 1} = Set.univ.pi s := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, s, stageFreqSample_apply]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst hj; simp [hr] at h; simpa using h
      · simp [hj]
    · intro h
      have hi : ω ⟨r, hr⟩ = true := by simpa [i] using h i
      simp [hr, hi]
  rw [hset, stageProductMeasure_apply]
  change Measure.pi μ₀ (Set.univ.pi s) = ENNReal.ofReal q
  rw [Measure.pi_pi μ₀ s]
  have hterm : ∀ j : Fin (N + 1), μ₀ j (s j) = if j = i then ENNReal.ofReal q else 1 := fun j ↦ by
    dsimp only [μ₀, s]
    split_ifs
    · rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem p
          (measurableSet_singleton true) (Set.mem_singleton true) (by simp)]
      have hp_eq : (p : ℝ) = q := by simp [p, Set.projIcc_of_mem zero_le_one hq]
      symm
      rw [← hp_eq]
      exact ENNReal.ofReal_eq_coe_nnreal p.2.1
    · exact measure_univ
  simp_rw [hterm]
  simp

private lemma stageProductMeasure_stageBinarySample_eq_one (N r : ℕ) (hr : r < N + 1)
    {q : ℝ} (hq : q ∈ Set.Icc 0 1) :
    stageProductMeasure N q {ω | stageBinarySample N r ω = 1} = ENNReal.ofReal q := by
  have hset : {ω : Fin (N + 1) → Bool | stageBinarySample N r ω = 1} =
      {ω : Fin (N + 1) → Bool | stageFreqSample N r ω = 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, stageBinarySample_apply]
    constructor <;> intro h <;> linarith
  rw [hset, stageProductMeasure_stageFreqSample_eq_one N r hr hq]

/-- Unconditional conditional CLT on the concrete product probability space `(Fin (N + 1) → Bool)`
for the frequency representation. -/
theorem tendstoInDistribution_stageFreqSample {πPlus πMinus V pPlus : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hpPlus : pPlus ∈ Set.Icc 0 1) :
    let q : ℝ := freqCondMeanPlus πPlus πMinus V pPlus
    let P : ∀ N, Measure (Fin (N + 1) → Bool) := fun N ↦ stageProductMeasure N q
    let v : ℝ≥0 := ⟨freqDiffCoeffSq πPlus πMinus V pPlus (1 - pPlus),
      freqDiffCoeffSq_nonneg hπ hV0 hV4 hπMinus hπ_lt hpPlus
        ⟨sub_nonneg.mpr hpPlus.2, sub_le_self 1 hpPlus.1⟩⟩
    @TendstoInDistribution ℕ ℝ ℝ (fun N ↦ Fin (N + 1) → Bool) (fun _ ↦ inferInstance)
      inferInstance inferInstance inferInstance inferInstance
      (fun N ω ↦ condNormFreqMartDiff πPlus πMinus V pPlus (N + 1) (stageFreqSample N) ω)
      atTop id P (fun N ↦ isProbabilityMeasure_stageProductMeasure N q)
      (gaussianReal 0 v) inferInstance := by
  intro q P v
  have hmem : q ∈ Set.Icc 0 1 := freqCondMeanPlus_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hpPlus
  exact @thm4_1_freq_clt (fun N ↦ Fin (N + 1) → Bool) (fun _ ↦ inferInstance)
    P (fun N ↦ isProbabilityMeasure_stageProductMeasure N q)
    ℝ inferInstance (gaussianReal 0 v) inferInstance
    πPlus πMinus V pPlus hπ hV0 hV4 hπMinus hπ_lt hpPlus
    stageFreqSample
    (fun N r _ ↦ Measurable.of_discrete.aemeasurable)
    (fun N r _ ω ↦ stageFreqSample_zero_or_one N r ω)
    (fun N ↦ iIndepFun_stageFreqSample N q)
    (fun N r hr ↦ stageProductMeasure_stageFreqSample_eq_one N r hr hmem)
    id ⟨aemeasurable_id, Measure.map_id⟩

/-- Unconditional conditional CLT on the concrete product probability space `(Fin (N + 1) → Bool)`
for the binary representation. -/
theorem tendstoInDistribution_stageBinarySample {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hc : c ∈ Set.Icc (-1) 1) :
    let q : ℝ := (1 + binaryCondMean πPlus πMinus V c) / 2
    let P : ∀ N, Measure (Fin (N + 1) → Bool) := fun N ↦ stageProductMeasure N q
    let v : ℝ≥0 := ⟨binaryDiffCoeffSq πPlus πMinus V c,
      binaryDiffCoeffSq_nonneg hπ hV0 hV4 hπMinus hπ_lt hc⟩
    @TendstoInDistribution ℕ ℝ ℝ (fun N ↦ Fin (N + 1) → Bool) (fun _ ↦ inferInstance)
      inferInstance inferInstance inferInstance inferInstance
      (fun N ω ↦ condNormBinaryMartDiff πPlus πMinus V c (N + 1) (stageBinarySample N) ω)
      atTop id P (fun N ↦ isProbabilityMeasure_stageProductMeasure N q)
      (gaussianReal 0 v) inferInstance := by
  intro q P v
  have hmem_c := binaryCondMean_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hc
  have hmem : q ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (by linarith [hmem_c.1]) zero_le_two,
     div_le_one_of_le₀ (by linarith [hmem_c.2]) zero_le_two⟩
  exact @thm4_1_binary_clt (fun N ↦ Fin (N + 1) → Bool) (fun _ ↦ inferInstance)
    P (fun N ↦ isProbabilityMeasure_stageProductMeasure N q)
    ℝ inferInstance (gaussianReal 0 v) inferInstance
    πPlus πMinus V c hπ hV0 hV4 hπMinus hπ_lt hc
    stageBinarySample
    (fun N r _ ↦ Measurable.of_discrete.aemeasurable)
    (fun N r _ ω ↦ stageBinarySample_neg_one_or_one N r ω)
    (fun N ↦ (iIndepFun_stageFreqSample N q).comp
      (fun _ y ↦ 2 * y - 1) (fun _ ↦ by fun_prop))
    (fun N r hr ↦ stageProductMeasure_stageBinarySample_eq_one N r hr hmem)
    id ⟨aemeasurable_id, Measure.map_id⟩

/-- Non-vacuity witness: for any admissible parameters and states `p₊ ∈ [0, 1]`, `c ∈ [-1, 1]`,
explicit finite product probability spaces `(Fin (N + 1) → Bool)` with Bernoulli marginals realize
both the frequency and binary conditional central limit theorems unconditionally. -/
theorem exists_thm4_1_witness {πPlus πMinus V pPlus c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus)
    (hpPlus : pPlus ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc (-1) 1) :
    let vFreq : ℝ≥0 := ⟨freqDiffCoeffSq πPlus πMinus V pPlus (1 - pPlus),
      freqDiffCoeffSq_nonneg hπ hV0 hV4 hπMinus hπ_lt hpPlus
        ⟨sub_nonneg.mpr hpPlus.2, sub_le_self 1 hpPlus.1⟩⟩
    let vBin : ℝ≥0 := ⟨binaryDiffCoeffSq πPlus πMinus V c,
      binaryDiffCoeffSq_nonneg hπ hV0 hV4 hπMinus hπ_lt hc⟩
    ∃ (Ω₁ : ℕ → Type) (_mΩ₁ : ∀ N, MeasurableSpace (Ω₁ N)) (P₁ : ∀ N, Measure (Ω₁ N))
      (_ : ∀ N, IsProbabilityMeasure (P₁ N)) (η : (N : ℕ) → ℕ → Ω₁ N → ℝ)
      (Ω₂ : ℕ → Type) (_mΩ₂ : ∀ N, MeasurableSpace (Ω₂ N)) (P₂ : ∀ N, Measure (Ω₂ N))
      (_ : ∀ N, IsProbabilityMeasure (P₂ N)) (δ : (N : ℕ) → ℕ → Ω₂ N → ℝ),
      (∀ N, ∀ r < N + 1, ∀ ω, η N r ω = 0 ∨ η N r ω = 1) ∧
      (∀ N, iIndepFun ((Finset.range (N + 1)).restrict (η N)) (P₁ N)) ∧
      (∀ N, ∀ r < N + 1,
        P₁ N {ω | η N r ω = 1} = ENNReal.ofReal (freqCondMeanPlus πPlus πMinus V pPlus)) ∧
      TendstoInDistribution
        (fun N ω ↦ condNormFreqMartDiff πPlus πMinus V pPlus (N + 1) (η N) ω)
        atTop id P₁ (gaussianReal 0 vFreq) ∧
      (∀ N, ∀ r < N + 1, ∀ ω, δ N r ω = -1 ∨ δ N r ω = 1) ∧
      (∀ N, iIndepFun ((Finset.range (N + 1)).restrict (δ N)) (P₂ N)) ∧
      (∀ N, ∀ r < N + 1,
        P₂ N {ω | δ N r ω = 1} = ENNReal.ofReal ((1 + binaryCondMean πPlus πMinus V c) / 2)) ∧
      TendstoInDistribution
        (fun N ω ↦ condNormBinaryMartDiff πPlus πMinus V c (N + 1) (δ N) ω)
        atTop id P₂ (gaussianReal 0 vBin) := by
  intro vFreq vBin
  let q₁ : ℝ := freqCondMeanPlus πPlus πMinus V pPlus
  let q₂ : ℝ := (1 + binaryCondMean πPlus πMinus V c) / 2
  have hmem₁ : q₁ ∈ Set.Icc 0 1 := freqCondMeanPlus_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hpPlus
  have hmem_c := binaryCondMean_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hc
  have hmem₂ : q₂ ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (by linarith [hmem_c.1]) zero_le_two,
     div_le_one_of_le₀ (by linarith [hmem_c.2]) zero_le_two⟩
  refine ⟨fun N ↦ Fin (N + 1) → Bool, fun _ ↦ inferInstance,
    fun N ↦ stageProductMeasure N q₁, fun N ↦ isProbabilityMeasure_stageProductMeasure N q₁,
    stageFreqSample,
    fun N ↦ Fin (N + 1) → Bool, fun _ ↦ inferInstance,
    fun N ↦ stageProductMeasure N q₂, fun N ↦ isProbabilityMeasure_stageProductMeasure N q₂,
    stageBinarySample, ?_⟩
  refine ⟨fun N r _ ω ↦ stageFreqSample_zero_or_one N r ω,
    fun N ↦ iIndepFun_stageFreqSample N q₁,
    fun N r hr ↦ stageProductMeasure_stageFreqSample_eq_one N r hr hmem₁,
    tendstoInDistribution_stageFreqSample hπ hV0 hV4 hπMinus hπ_lt hpPlus,
    fun N r _ ω ↦ stageBinarySample_neg_one_or_one N r ω,
    fun N ↦ (iIndepFun_stageFreqSample N q₂).comp (fun _ y ↦ 2 * y - 1) (fun _ ↦ by fun_prop),
    fun N r hr ↦ stageProductMeasure_stageBinarySample_eq_one N r hr hmem₂,
    tendstoInDistribution_stageBinarySample hπ hV0 hV4 hπMinus hπ_lt hc⟩

end ProductWitness

/-! ### Normal-approximated difference stochastic equations -/

section NormalApproxDSE

/-- Normal-approximated difference stochastic equation recursion for positive frequencies
`ζ_N⁺(k + 1) = ζ_N⁺(k) + V⁺(ζ_N⁺(k)) + (1 / √N) * √(V₊(ζ_N⁺(k)) V₋(1 - ζ_N⁺(k))) * W(k)`. -/
noncomputable def normalApproxFreqPlus (πPlus πMinus V p₀ : ℝ) (N : ℕ) (W : ℕ → ℝ) : ℕ → ℝ
  | 0 => p₀
  | k + 1 =>
      let p := normalApproxFreqPlus πPlus πMinus V p₀ N W k
      p + freqDriftPlus πPlus πMinus V p +
        (1 / Real.sqrt (N : ℝ)) * freqDiffCoeff πPlus πMinus V p (1 - p) * W k

/-- Definitional unfolding of `normalApproxFreqPlus` at `0`. -/
theorem normalApproxFreqPlus_zero_def (πPlus πMinus V p₀ : ℝ) (N : ℕ) (W : ℕ → ℝ) :
    normalApproxFreqPlus πPlus πMinus V p₀ N W 0 = p₀ := rfl

/-- Simplification rule for `normalApproxFreqPlus` at `0`. -/
@[simp, grind =]
theorem normalApproxFreqPlus_zero (πPlus πMinus V p₀ : ℝ) (N : ℕ) (W : ℕ → ℝ) :
    normalApproxFreqPlus πPlus πMinus V p₀ N W 0 = p₀ := rfl

/-- Definitional unfolding of `normalApproxFreqPlus` at `k + 1`. -/
theorem normalApproxFreqPlus_succ_def (πPlus πMinus V p₀ : ℝ) (N : ℕ) (W : ℕ → ℝ) (k : ℕ) :
    normalApproxFreqPlus πPlus πMinus V p₀ N W (k + 1) =
      let p := normalApproxFreqPlus πPlus πMinus V p₀ N W k
      p + freqDriftPlus πPlus πMinus V p +
        (1 / Real.sqrt (N : ℝ)) * freqDiffCoeff πPlus πMinus V p (1 - p) * W k := rfl

/-- Simplification rule for `normalApproxFreqPlus` at `k + 1`. -/
@[simp, grind =]
theorem normalApproxFreqPlus_succ (πPlus πMinus V p₀ : ℝ) (N : ℕ) (W : ℕ → ℝ) (k : ℕ) :
    normalApproxFreqPlus πPlus πMinus V p₀ N W (k + 1) =
      let p := normalApproxFreqPlus πPlus πMinus V p₀ N W k
      p + freqDriftPlus πPlus πMinus V p +
        (1 / Real.sqrt (N : ℝ)) * freqDiffCoeff πPlus πMinus V p (1 - p) * W k := rfl

/-- Normal-approximated difference stochastic equation recursion for binary states
`ζ_N(k + 1) = ζ_N(k) - V₀(ζ_N(k)) + (1 / √N) * σ(ζ_N(k)) * W(k)`. -/
noncomputable def normalApproxBinary (πPlus πMinus V c₀ : ℝ) (N : ℕ) (W : ℕ → ℝ) : ℕ → ℝ
  | 0 => c₀
  | k + 1 =>
      let c := normalApproxBinary πPlus πMinus V c₀ N W k
      c - binaryDrift πPlus πMinus V c +
        (1 / Real.sqrt (N : ℝ)) * binaryDiffCoeff πPlus πMinus V c * W k

/-- Definitional unfolding of `normalApproxBinary` at `0`. -/
theorem normalApproxBinary_zero_def (πPlus πMinus V c₀ : ℝ) (N : ℕ) (W : ℕ → ℝ) :
    normalApproxBinary πPlus πMinus V c₀ N W 0 = c₀ := rfl

/-- Simplification rule for `normalApproxBinary` at `0`. -/
@[simp, grind =]
theorem normalApproxBinary_zero (πPlus πMinus V c₀ : ℝ) (N : ℕ) (W : ℕ → ℝ) :
    normalApproxBinary πPlus πMinus V c₀ N W 0 = c₀ := rfl

/-- Definitional unfolding of `normalApproxBinary` at `k + 1`. -/
theorem normalApproxBinary_succ_def (πPlus πMinus V c₀ : ℝ) (N : ℕ) (W : ℕ → ℝ) (k : ℕ) :
    normalApproxBinary πPlus πMinus V c₀ N W (k + 1) =
      let c := normalApproxBinary πPlus πMinus V c₀ N W k
      c - binaryDrift πPlus πMinus V c +
        (1 / Real.sqrt (N : ℝ)) * binaryDiffCoeff πPlus πMinus V c * W k := rfl

/-- Simplification rule for `normalApproxBinary` at `k + 1`. -/
@[simp, grind =]
theorem normalApproxBinary_succ (πPlus πMinus V c₀ : ℝ) (N : ℕ) (W : ℕ → ℝ) (k : ℕ) :
    normalApproxBinary πPlus πMinus V c₀ N W (k + 1) =
      let c := normalApproxBinary πPlus πMinus V c₀ N W k
      c - binaryDrift πPlus πMinus V c +
        (1 / Real.sqrt (N : ℝ)) * binaryDiffCoeff πPlus πMinus V c * W k := rfl

/-- Increment identity for the normal-approximated frequency DSE. -/
theorem prop6_1_normal_dse_freq (πPlus πMinus V p₀ : ℝ) (N : ℕ) (W : ℕ → ℝ) (k : ℕ) :
    normalApproxFreqPlus πPlus πMinus V p₀ N W (k + 1) -
        normalApproxFreqPlus πPlus πMinus V p₀ N W k =
      freqDriftPlus πPlus πMinus V (normalApproxFreqPlus πPlus πMinus V p₀ N W k) +
        (1 / Real.sqrt (N : ℝ)) *
          freqDiffCoeff πPlus πMinus V (normalApproxFreqPlus πPlus πMinus V p₀ N W k)
            (1 - normalApproxFreqPlus πPlus πMinus V p₀ N W k) * W k := by
  rw [normalApproxFreqPlus_succ]; ring

/-- Increment identity for the normal-approximated binary DSE. -/
theorem prop6_1_normal_dse_binary (πPlus πMinus V c₀ : ℝ) (N : ℕ) (W : ℕ → ℝ) (k : ℕ) :
    normalApproxBinary πPlus πMinus V c₀ N W (k + 1) -
        normalApproxBinary πPlus πMinus V c₀ N W k =
      -binaryDrift πPlus πMinus V (normalApproxBinary πPlus πMinus V c₀ N W k) +
        (1 / Real.sqrt (N : ℝ)) *
          binaryDiffCoeff πPlus πMinus V (normalApproxBinary πPlus πMinus V c₀ N W k) * W k := by
  rw [normalApproxBinary_succ]; ring

/-- Squaring `binaryDiffCoeff` recovers `binaryDiffCoeffSq` whenever the latter is nonnegative. -/
theorem binaryDiffCoeff_sq_eq {πPlus πMinus V c : ℝ}
    (hnonneg : 0 ≤ binaryDiffCoeffSq πPlus πMinus V c) :
    binaryDiffCoeff πPlus πMinus V c ^ 2 = binaryDiffCoeffSq πPlus πMinus V c := by
  rw [binaryDiffCoeff_apply, Real.sq_sqrt hnonneg]

/-- On `[-1, 1]` under admissible parameters, `binaryDiffCoeff πPlus πMinus V c ^ 2` equals
`binaryDiffCoeffSq πPlus πMinus V c`. -/
theorem binaryDiffCoeff_sq_eq_of_mem_Icc {πPlus πMinus V c : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hc : c ∈ Set.Icc (-1) 1) :
    binaryDiffCoeff πPlus πMinus V c ^ 2 = binaryDiffCoeffSq πPlus πMinus V c :=
  binaryDiffCoeff_sq_eq (binaryDiffCoeffSq_nonneg hπ hV0 hV4 hπMinus hπ_lt hc)

/-- Squaring `freqDiffCoeff` recovers `freqDiffCoeffSq` whenever the latter is nonnegative. -/
theorem freqDiffCoeff_sq_eq {πPlus πMinus V pPlus pMinus : ℝ}
    (hnonneg : 0 ≤ freqDiffCoeffSq πPlus πMinus V pPlus pMinus) :
    freqDiffCoeff πPlus πMinus V pPlus pMinus ^ 2 =
      freqDiffCoeffSq πPlus πMinus V pPlus pMinus := by
  rw [freqDiffCoeff_apply, Real.sq_sqrt hnonneg]

/-- On `[0, 1]` under admissible parameters, `freqDiffCoeff πPlus πMinus V p (1 - p) ^ 2` equals
`freqDiffCoeffSq πPlus πMinus V p (1 - p)`. -/
theorem freqDiffCoeff_sq_eq_of_mem_Icc {πPlus πMinus V p : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hp : p ∈ Set.Icc 0 1) :
    freqDiffCoeff πPlus πMinus V p (1 - p) ^ 2 =
      freqDiffCoeffSq πPlus πMinus V p (1 - p) :=
  freqDiffCoeff_sq_eq (freqDiffCoeffSq_nonneg hπ hV0 hV4 hπMinus hπ_lt hp
    ⟨sub_nonneg.mpr hp.2, sub_le_self 1 hp.1⟩)

private lemma memLp_add_fun {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    MemLp (fun ω ↦ f ω + g ω) p μ :=
  (hf.add hg).ae_eq (.of_forall fun ω ↦ Pi.add_apply f g ω)

private lemma memLp_sub_fun {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    MemLp (fun ω ↦ f ω - g ω) p μ :=
  (hf.sub hg).ae_eq (.of_forall fun ω ↦ Pi.sub_apply f g ω)

private lemma memLp_neg_fun {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) :
    MemLp (fun ω ↦ -f ω) p μ :=
  hf.neg.ae_eq (.of_forall fun ω ↦ Pi.neg_apply f ω)

private lemma memLp_const_mul_fun {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ≥0∞} (c : ℝ) (hf : MemLp f p μ) :
    MemLp (fun ω ↦ c * f ω) p μ :=
  (hf.const_mul c).ae_eq (.of_forall fun ω ↦ Pi.smul_apply c f ω)

private lemma memLp_mul_nat {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} {p : ℕ}
    (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) μ) (hg : MemLp g ((2 * p : ℕ) : ℝ≥0∞) μ) :
    MemLp (fun ω ↦ f ω * g ω) (p : ℝ≥0∞) μ := by
  have : ENNReal.HolderTriple ((2 * p : ℕ) : ℝ≥0∞) ((2 * p : ℕ) : ℝ≥0∞) (p : ℝ≥0∞) := by
    constructor; push_cast
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  exact hf.fun_mul hg

private lemma memLp_pow_nat {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : ∀ q : ℕ, MemLp f q μ) (m p : ℕ) :
    MemLp (fun ω ↦ f ω ^ m) p μ := by
  induction m generalizing p with
  | zero => simp [memLp_const]
  | succ m ih => simp_rw [pow_succ]; exact memLp_mul_nat (ih (2 * p)) (hf (2 * p))

private lemma memLp_gaussianReal_nat {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {W : Ω → ℝ} (hW : HasLaw W (gaussianReal 0 1) μ) (p : ℕ) :
    MemLp W p μ := by
  refine (memLp_map_measure_iff measurable_id.aestronglyMeasurable hW.aemeasurable).mp ?_
  rw [hW.map_eq]; exact memLp_id_gaussianReal' (p : ℝ≥0∞) (by simp)

private lemma integral_gaussianReal_zero_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {W : Ω → ℝ} (hW : HasLaw W (gaussianReal 0 1) μ) :
    ∫ ω, W ω ∂μ = 0 := by
  rw [hW.integral_eq, integral_id_gaussianReal]

private lemma integral_sq_gaussianReal_zero_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {W : Ω → ℝ} (hW : HasLaw W (gaussianReal 0 1) μ) :
    ∫ ω, W ω ^ 2 ∂μ = 1 := by
  have hmap : Measure.map (fun ω ↦ W ω ^ 2) μ =
      Measure.map (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    change Measure.map ((fun x : ℝ ↦ x ^ 2) ∘ W) μ = _
    rw [← (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2)).aemeasurable.map_map_of_aemeasurable
      hW.aemeasurable, hW.map_eq]
  have hsq : HasLaw (fun ω ↦ W ω ^ 2) ((gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 2)) μ :=
    ⟨hW.aemeasurable.pow_const 2, hmap⟩
  have hvar : Var[id; gaussianReal (0 : ℝ) 1] = 1 := variance_id_gaussianReal
  rw [variance_eq_integral measurable_id.aemeasurable] at hvar
  simp only [id_eq] at hvar
  rw [integral_id_gaussianReal (μ := 0) (v := 1)] at hvar
  simp_rw [sub_zero] at hvar
  rw [hsq.integral_eq, integral_map (by fun_prop) (by fun_prop)]
  exact hvar

private lemma memLp_sqrt_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {p : ℕ} (hf : MemLp f p μ) :
    MemLp (fun ω ↦ Real.sqrt (f ω)) p μ := by
  have hdom : MemLp (fun ω ↦ (1 : ℝ) + |f ω|) p μ :=
    memLp_add_fun (memLp_const (1 : ℝ)) hf.abs
  refine hdom.mono (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
  rcases le_or_gt (f ω) 0 with hle | hgt
  · rw [Real.sqrt_eq_zero_of_nonpos hle]; positivity
  · have hsq : Real.sqrt (f ω) ^ 2 ≤ (1 + |f ω|) ^ 2 := by
      rw [Real.sq_sqrt hgt.le, abs_of_pos hgt]; nlinarith
    nlinarith [Real.sqrt_nonneg (f ω), abs_nonneg (f ω)]

private lemma memLp_quartic_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (c a b : ℝ) {ζ : Ω → ℝ}
    (hζ : ∀ q : ℕ, MemLp ζ q μ) (q : ℕ) :
    MemLp (fun ω ↦ c * ζ ω * (1 - ζ ω) * (ζ ω - a) * (ζ ω - b)) q μ :=
  memLp_mul_nat (memLp_mul_nat (memLp_mul_nat (memLp_const_mul_fun c (hζ _))
    (memLp_sub_fun (memLp_const 1) (hζ _))) (memLp_sub_fun (hζ _) (memLp_const a)))
    (memLp_sub_fun (hζ _) (memLp_const b))

private lemma memLp_binaryDrift_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (πPlus πMinus V : ℝ) {ζ : Ω → ℝ}
    (hζ : ∀ q : ℕ, MemLp ζ q μ) (q : ℕ) :
    MemLp (fun ω ↦ binaryDrift πPlus πMinus V (ζ ω)) q μ := by
  have h1z : ∀ r : ℕ, MemLp (fun ω ↦ (1 + ζ ω) / 2) r μ := fun r ↦ by
    simp_rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
    exact memLp_const_mul_fun (2 : ℝ)⁻¹ (memLp_add_fun (memLp_const 1) (hζ r))
  have h2z : ∀ r : ℕ, MemLp (fun ω ↦ (1 - ζ ω) / 2) r μ := fun r ↦ by
    simp_rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
    exact memLp_const_mul_fun (2 : ℝ)⁻¹ (memLp_sub_fun (memLp_const 1) (hζ r))
  simp_rw [binaryDrift_apply, freqDriftPlus_apply, freqDriftMinus_apply]
  exact memLp_neg_fun (memLp_sub_fun
    (memLp_quartic_comp (-V) πPlus πMinus h1z q) (memLp_quartic_comp V πMinus πPlus h2z q))

private lemma continuous_freqDiffCoeff_comp (πPlus πMinus V : ℝ) :
    Continuous (fun p : ℝ ↦ freqDiffCoeff πPlus πMinus V p (1 - p)) := by
  change Continuous (fun p : ℝ ↦ Real.sqrt
    (freqCondMeanPlus πPlus πMinus V p * freqCondMeanMinus πPlus πMinus V (1 - p)))
  refine Real.continuous_sqrt.comp ((continuous_id.add continuous_freqDriftPlus).mul
    ((continuous_const.sub continuous_id).add
      (continuous_freqDriftMinus.comp (continuous_const.sub continuous_id))))

private lemma memLp_binaryDiffCoeff_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (πPlus πMinus V : ℝ) {ζ : Ω → ℝ}
    (hζ : ∀ q : ℕ, MemLp ζ q μ) (p : ℕ) :
    MemLp (fun ω ↦ binaryDiffCoeff πPlus πMinus V (ζ ω)) p μ := by
  have hcm : ∀ q : ℕ, MemLp (fun ω ↦ binaryCondMean πPlus πMinus V (ζ ω)) q μ := fun q ↦ by
    simp_rw [binaryCondMean_apply]
    exact memLp_sub_fun (hζ q) (memLp_binaryDrift_comp πPlus πMinus V hζ q)
  have hdiffSq : ∀ q : ℕ, MemLp (fun ω ↦ binaryDiffCoeffSq πPlus πMinus V (ζ ω)) q μ := fun q ↦ by
    simp_rw [binaryDiffCoeffSq_apply]; exact memLp_sub_fun (memLp_const 1) (memLp_pow_nat hcm 2 q)
  simp_rw [binaryDiffCoeff_apply]
  exact memLp_sqrt_comp (hdiffSq p)

private lemma memLp_freqDiffCoeff_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (πPlus πMinus V : ℝ) {ζ : Ω → ℝ}
    (hζ : ∀ q : ℕ, MemLp ζ q μ) (p : ℕ) :
    MemLp (fun ω ↦ freqDiffCoeff πPlus πMinus V (ζ ω) (1 - ζ ω)) p μ := by
  have h1z : ∀ r : ℕ, MemLp (fun ω ↦ 1 - ζ ω) r μ := fun r ↦ memLp_sub_fun (memLp_const 1) (hζ r)
  have hcmPlus : ∀ q : ℕ, MemLp (fun ω ↦ freqCondMeanPlus πPlus πMinus V (ζ ω)) q μ := fun q ↦ by
    simp_rw [freqCondMeanPlus_apply, freqDriftPlus_apply]
    exact memLp_add_fun (hζ q) (memLp_quartic_comp (-V) πPlus πMinus hζ q)
  have hcmMinus : ∀ q : ℕ, MemLp (fun ω ↦ freqCondMeanMinus πPlus πMinus V (1 - ζ ω)) q μ :=
    fun q ↦ by
      simp_rw [freqCondMeanMinus_apply, freqDriftMinus_apply]
      exact memLp_add_fun (h1z q) (memLp_quartic_comp V πMinus πPlus h1z q)
  have hdiffSq : ∀ q : ℕ, MemLp (fun ω ↦ freqDiffCoeffSq πPlus πMinus V (ζ ω) (1 - ζ ω)) q μ :=
    fun q ↦ by
      simp_rw [freqDiffCoeffSq_apply]; exact memLp_mul_nat (hcmPlus (2 * q)) (hcmMinus (2 * q))
  simp_rw [freqDiffCoeff_apply]
  exact memLp_sqrt_comp (hdiffSq p)

private lemma memLp_dse_rec {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a b : ℝ → ℝ}
    (ha : ∀ {f : Ω → ℝ}, (∀ q : ℕ, MemLp f q μ) → ∀ q : ℕ, MemLp (fun ω ↦ a (f ω)) q μ)
    (hb : ∀ {f : Ω → ℝ}, (∀ q : ℕ, MemLp f q μ) → ∀ q : ℕ, MemLp (fun ω ↦ b (f ω)) q μ)
    (x₀ : ℝ) (N : ℕ) {W : ℕ → Ω → ℝ} (hW_law : ∀ k, HasLaw (W k) (gaussianReal 0 1) μ)
    (X : ℕ → Ω → ℝ) (hX0 : ∀ ω, X 0 ω = x₀)
    (hX_succ : ∀ k ω, X (k + 1) ω = X k ω + a (X k ω) + (1 / Real.sqrt (N : ℝ)) * b (X k ω) * W k ω)
    (k p : ℕ) : MemLp (X k) p μ := by
  induction k generalizing p with
  | zero => rw [show X 0 = fun _ ↦ x₀ from funext hX0]; exact memLp_const x₀
  | succ k ih =>
      have hstoch : MemLp (fun ω ↦ (1 / Real.sqrt (N : ℝ)) * b (X k ω) * W k ω) p μ := by
        simp_rw [mul_assoc]
        exact memLp_const_mul_fun (1 / Real.sqrt (N : ℝ))
          (memLp_mul_nat (hb ih (2 * p)) (memLp_gaussianReal_nat (hW_law k) (2 * p)))
      rw [show X (k + 1) = fun ω ↦ (X k ω + a (X k ω)) +
        (1 / Real.sqrt (N : ℝ)) * b (X k ω) * W k ω from funext (hX_succ k)]
      exact memLp_add_fun (memLp_add_fun (ih p) (ha ih p)) hstoch

private lemma measurable_dse_rec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b)
    (x₀ : ℝ) (N : ℕ) {W : ℕ → Ω → ℝ} (hW_meas : ∀ j, Measurable[ℱ (j + 1)] (W j))
    (X : ℕ → Ω → ℝ) (hX0 : ∀ ω, X 0 ω = x₀)
    (hX_succ : ∀ k ω, X (k + 1) ω = X k ω + a (X k ω) + (1 / Real.sqrt (N : ℝ)) * b (X k ω) * W k ω)
    (k : ℕ) : Measurable[ℱ k] (X k) := by
  induction k with
  | zero => rw [show X 0 = fun _ ↦ x₀ from funext hX0]; exact measurable_const
  | succ k ih =>
      have hk : Measurable[ℱ (k + 1)] (X k) := ih.mono (ℱ.mono (Nat.le_succ k)) le_rfl
      rw [show X (k + 1) = fun ω ↦ (X k ω + a (X k ω)) +
        (1 / Real.sqrt (N : ℝ)) * b (X k ω) * W k ω from funext (hX_succ k)]
      exact (hk.add (ha.comp hk)).add ((measurable_const.mul (hb.comp hk)).mul (hW_meas k))

private lemma condExp_fun_mul_of_stronglyMeasurable_left {Ω : Type*}
    {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m] f) (hfg : Integrable (fun ω ↦ f ω * g ω) μ)
    (hg : Integrable g μ) :
    μ[fun ω ↦ f ω * g ω | m] =ᵐ[μ] fun ω ↦ f ω * μ[g | m] ω := by
  have hpi : (fun ω ↦ f ω * g ω) =ᵐ[μ] f * g := .of_forall fun ω ↦ (Pi.mul_apply f g ω).symm
  refine (condExp_congr_ae hpi).trans
    ((condExp_mul_of_stronglyMeasurable_left hf (hfg.congr hpi) hg).trans ?_)
  exact .of_forall fun ω ↦ Pi.mul_apply f (μ[g | m]) ω

private lemma condExp_affine_innovation {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {A B W : Ω → ℝ} (hA_sm : StronglyMeasurable[m] A) (hB_sm : StronglyMeasurable[m] B)
    (hA_mem4 : MemLp A 4 μ) (hB_mem4 : MemLp B 4 μ)
    (hW_meas : Measurable W) (hW_mem4 : MemLp W 4 μ)
    (hW_indep : Indep (MeasurableSpace.comap W inferInstance) m μ)
    (hW_mean : ∫ ω, W ω ∂μ = 0) (hW_sq : ∫ ω, W ω ^ 2 ∂μ = 1) :
    (μ[fun ω ↦ A ω + B ω * W ω | m] =ᵐ[μ] A) ∧
    (μ[fun ω ↦ (A ω + B ω * W ω) ^ 2 | m] =ᵐ[μ] fun ω ↦ A ω ^ 2 + B ω ^ 2) ∧
    (μ[fun ω ↦ (A ω + B ω * W ω - A ω) ^ 2 | m] =ᵐ[μ] fun ω ↦ B ω ^ 2) := by
  have hW_comap_sm : StronglyMeasurable[MeasurableSpace.comap W inferInstance] W :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hW_int : Integrable W μ := hW_mem4.integrable (by norm_num)
  have hW2_mem2 : MemLp (fun ω ↦ W ω ^ 2) 2 μ := by
    simpa [sq] using memLp_mul_nat (p := 2) hW_mem4 hW_mem4
  have hW2_int : Integrable (fun ω ↦ W ω ^ 2) μ := hW2_mem2.integrable one_le_two
  have hcond_W : μ[W | m] =ᵐ[μ] 0 := by
    refine (condExp_indep_eq hW_meas.comap_le hm hW_comap_sm hW_indep).trans ?_; rw [hW_mean]; rfl
  have hcond_W2 : μ[fun ω ↦ W ω ^ 2 | m] =ᵐ[μ] 1 := by
    refine (condExp_indep_eq hW_meas.comap_le hm
      (hW_comap_sm.measurable.pow_const 2).stronglyMeasurable hW_indep).trans ?_; rw [hW_sq]; rfl
  have hA_mem2 := hA_mem4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hB_mem2 := hB_mem4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hW_mem2 := hW_mem4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hA_int : Integrable A μ := hA_mem2.integrable one_le_two
  have hBW_int : Integrable (fun ω ↦ B ω * W ω) μ := hB_mem2.integrable_mul hW_mem2
  have h1 : μ[fun ω ↦ A ω + B ω * W ω | m] =ᵐ[μ] A := by
    refine (condExp_add hA_int hBW_int m).trans ?_
    rw [condExp_of_stronglyMeasurable hm hA_sm hA_int]
    filter_upwards [condExp_fun_mul_of_stronglyMeasurable_left hB_sm hBW_int hW_int, hcond_W]
      with ω hBW hW0
    simp only [Pi.add_apply, Pi.zero_apply] at hW0 ⊢; rw [hBW, hW0, mul_zero, add_zero]
  have hA2_mem2 : MemLp (fun ω ↦ A ω ^ 2) 2 μ := by
    simpa [sq] using memLp_mul_nat (p := 2) hA_mem4 hA_mem4
  have hB2_mem2 : MemLp (fun ω ↦ B ω ^ 2) 2 μ := by
    simpa [sq] using memLp_mul_nat (p := 2) hB_mem4 hB_mem4
  have hA2_int : Integrable (fun ω ↦ A ω ^ 2) μ := hA2_mem2.integrable one_le_two
  have hABW_int : Integrable (fun ω ↦ (2 * A ω * B ω) * W ω) μ := by
    have hAB : MemLp (fun ω ↦ 2 * A ω * B ω) 2 μ := by
      simp_rw [mul_assoc]; exact memLp_const_mul_fun 2 (memLp_mul_nat (p := 2) hA_mem4 hB_mem4)
    exact hAB.integrable_mul hW_mem2
  have hB2W2_int : Integrable (fun ω ↦ B ω ^ 2 * W ω ^ 2) μ :=
    hB2_mem2.integrable_mul hW2_mem2
  have hB2W2_cond : μ[fun ω ↦ B ω ^ 2 * W ω ^ 2 | m] =ᵐ[μ] fun ω ↦ B ω ^ 2 := by
    filter_upwards [condExp_fun_mul_of_stronglyMeasurable_left (hB_sm.pow 2) hB2W2_int hW2_int,
      hcond_W2] with ω hmul h1'
    simp only [Pi.pow_apply, Pi.one_apply] at hmul h1'; rw [hmul, h1', mul_one]
  have h3 : μ[fun ω ↦ (A ω + B ω * W ω - A ω) ^ 2 | m] =ᵐ[μ] fun ω ↦ B ω ^ 2 := by
    rw [show (fun ω ↦ (A ω + B ω * W ω - A ω) ^ 2) = fun ω ↦ B ω ^ 2 * W ω ^ 2 from
      funext fun ω ↦ by ring]
    exact hB2W2_cond
  have h2 : μ[fun ω ↦ (A ω + B ω * W ω) ^ 2 | m] =ᵐ[μ] fun ω ↦ A ω ^ 2 + B ω ^ 2 := by
    rw [show (fun ω ↦ (A ω + B ω * W ω) ^ 2) =
      fun ω ↦ (A ω ^ 2 + (2 * A ω * B ω) * W ω) + B ω ^ 2 * W ω ^ 2 from funext fun ω ↦ by ring]
    refine (condExp_add (hA2_int.add hABW_int) hB2W2_int m).trans ?_
    filter_upwards [condExp_add hA2_int hABW_int m,
      condExp_fun_mul_of_stronglyMeasurable_left ((hA_sm.const_mul 2).mul hB_sm) hABW_int hW_int,
      hcond_W, hB2W2_cond] with ω hadd hmul hW0 hB2
    have hA2_eq : μ[fun ω ↦ A ω ^ 2 | m] ω = A ω ^ 2 :=
      congrFun (condExp_of_stronglyMeasurable hm (hA_sm.pow 2) hA2_int) ω
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at hadd hmul hW0 ⊢
    rw [hadd, hA2_eq, hmul, hW0, mul_zero, add_zero, hB2]
  exact ⟨h1, h2, h3⟩

private lemma div_nat_eq_mul_inv_sqrt_sq (b : ℝ) (N : ℕ) :
    ((1 / Real.sqrt (N : ℝ)) * b) ^ 2 = b ^ 2 / (N : ℝ) := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [mul_pow, one_div_pow, Real.sq_sqrt hpos.le, one_div, mul_comm, div_eq_mul_inv]

private lemma condMoments_dse_rec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {a b : ℝ → ℝ}
    (ha_cont : Continuous a) (hb_cont : Continuous b)
    (ha_mem : ∀ {f : Ω → ℝ}, (∀ q : ℕ, MemLp f q μ) → ∀ q : ℕ, MemLp (fun ω ↦ a (f ω)) q μ)
    (hb_mem : ∀ {f : Ω → ℝ}, (∀ q : ℕ, MemLp f q μ) → ∀ q : ℕ, MemLp (fun ω ↦ b (f ω)) q μ)
    (x₀ : ℝ) (N : ℕ) (W : ℕ → Ω → ℝ)
    (hW_meas : ∀ j, Measurable[ℱ (j + 1)] (W j))
    (hW_indep : ∀ k, Indep (MeasurableSpace.comap (W k) inferInstance) (ℱ k) μ)
    (hW_law : ∀ k, HasLaw (W k) (gaussianReal 0 1) μ)
    (X : ℕ → Ω → ℝ) (hX0 : ∀ ω, X 0 ω = x₀)
    (hX_succ : ∀ k ω, X (k + 1) ω = X k ω + a (X k ω) + (1 / Real.sqrt (N : ℝ)) * b (X k ω) * W k ω)
    (k : ℕ) :
    (μ[fun ω ↦ X (k + 1) ω - X k ω | ℱ k] =ᵐ[μ] fun ω ↦ a (X k ω)) ∧
    (μ[fun ω ↦ (X (k + 1) ω - X k ω) ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ a (X k ω) ^ 2 + b (X k ω) ^ 2 / (N : ℝ)) ∧
    (μ[fun ω ↦ (X (k + 1) ω - X k ω - a (X k ω)) ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ b (X k ω) ^ 2 / (N : ℝ)) := by
  let A : Ω → ℝ := fun ω ↦ a (X k ω)
  let B : Ω → ℝ := fun ω ↦ (1 / Real.sqrt (N : ℝ)) * b (X k ω)
  have hX_meas : Measurable[ℱ k] (X k) :=
    measurable_dse_rec ℱ ha_cont.measurable hb_cont.measurable x₀ N hW_meas X hX0 hX_succ k
  have hA_sm : StronglyMeasurable[ℱ k] A := (ha_cont.measurable.comp hX_meas).stronglyMeasurable
  have hB_sm : StronglyMeasurable[ℱ k] B :=
    ((continuous_const.mul hb_cont).measurable.comp hX_meas).stronglyMeasurable
  have hX_mem : ∀ q : ℕ, MemLp (X k) q μ :=
    memLp_dse_rec ha_mem hb_mem x₀ N hW_law X hX0 hX_succ k
  have hA_mem4 : MemLp A 4 μ := ha_mem hX_mem 4
  have hB_mem4 : MemLp B 4 μ := memLp_const_mul_fun _ (hb_mem hX_mem 4)
  obtain ⟨h1, h2, h3⟩ := condExp_affine_innovation (ℱ.le k) hA_sm hB_sm hA_mem4 hB_mem4
    ((hW_meas k).mono (ℱ.le (k + 1)) le_rfl) (memLp_gaussianReal_nat (hW_law k) 4)
    (hW_indep k) (integral_gaussianReal_zero_one (hW_law k))
    (integral_sq_gaussianReal_zero_one (hW_law k))
  have hinc_pt : ∀ ω, X (k + 1) ω - X k ω = A ω + B ω * W k ω := fun ω ↦ by
    dsimp only [A, B]; rw [hX_succ k ω]; ring
  have hB2 : ∀ ω, B ω ^ 2 = b (X k ω) ^ 2 / (N : ℝ) := fun ω ↦ by
    dsimp only [B]; exact div_nat_eq_mul_inv_sqrt_sq _ N
  simp_rw [hinc_pt]
  refine ⟨h1, ?_, ?_⟩
  · filter_upwards [h2] with ω hω
    rw [hB2 ω] at hω; exact hω
  · filter_upwards [h3] with ω hω
    rw [hB2 ω] at hω; exact hω

/-- Conditional first and second moments of the normal-approximated binary DSE increment
`Δζ_N(k + 1) = ζ_N(k + 1) - ζ_N(k)` given `ℱ k`, for adapted standard normal innovations `W`
independent of `ℱ k`. -/
theorem prop6_1_normal_dse_condMoments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (πPlus πMinus V c₀ : ℝ) (N : ℕ) (W : ℕ → Ω → ℝ)
    (hW_meas : ∀ j, Measurable[ℱ (j + 1)] (W j))
    (hW_indep : ∀ k, Indep (MeasurableSpace.comap (W k) inferInstance) (ℱ k) μ)
    (hW_law : ∀ k, HasLaw (W k) (gaussianReal 0 1) μ) (k : ℕ) :
    let ζ : ℕ → Ω → ℝ := fun j ω ↦ normalApproxBinary πPlus πMinus V c₀ N (fun i ↦ W i ω) j
    (μ[fun ω ↦ ζ (k + 1) ω - ζ k ω | ℱ k] =ᵐ[μ]
      fun ω ↦ -binaryDrift πPlus πMinus V (ζ k ω)) ∧
    (μ[fun ω ↦ (ζ (k + 1) ω - ζ k ω) ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ binaryDrift πPlus πMinus V (ζ k ω) ^ 2 +
        binaryDiffCoeff πPlus πMinus V (ζ k ω) ^ 2 / (N : ℝ)) ∧
    (μ[fun ω ↦ (ζ (k + 1) ω - ζ k ω + binaryDrift πPlus πMinus V (ζ k ω)) ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ binaryDiffCoeff πPlus πMinus V (ζ k ω) ^ 2 / (N : ℝ)) := by
  intro ζ
  obtain ⟨h1, h2, h3⟩ := condMoments_dse_rec ℱ
    (a := fun c ↦ -binaryDrift πPlus πMinus V c) (b := fun c ↦ binaryDiffCoeff πPlus πMinus V c)
    continuous_binaryDrift.neg continuous_binaryDiffCoeff
    (fun hf q ↦ memLp_neg_fun (memLp_binaryDrift_comp πPlus πMinus V hf q))
    (fun hf q ↦ memLp_binaryDiffCoeff_comp πPlus πMinus V hf q)
    c₀ N W hW_meas hW_indep hW_law ζ
    (fun ω ↦ normalApproxBinary_zero πPlus πMinus V c₀ N _)
    (fun j ω ↦ by dsimp only [ζ]; rw [normalApproxBinary_succ]; ring) k
  refine ⟨h1, ?_, ?_⟩
  · filter_upwards [h2] with ω hω
    dsimp only [ζ]; simp_rw [neg_sq] at hω; exact hω
  · filter_upwards [h3] with ω hω
    dsimp only [ζ]; simp_rw [sub_neg_eq_add] at hω; exact hω

/-- At initial state `c₀ ∈ [-1, 1]` under admissible parameters, the initial step `k = 0` of the
normal-approximated binary DSE has conditional second moment `V₀(c₀)² + σ²(c₀) / N` and centered
conditional variance `σ²(c₀) / N`. -/
theorem prop6_1_normal_dse_condMoments_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {πPlus πMinus V c₀ : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus) (hc₀ : c₀ ∈ Set.Icc (-1) 1)
    (N : ℕ) (W : ℕ → Ω → ℝ)
    (hW_meas : ∀ j, Measurable[ℱ (j + 1)] (W j))
    (hW_indep : ∀ k, Indep (MeasurableSpace.comap (W k) inferInstance) (ℱ k) μ)
    (hW_law : ∀ k, HasLaw (W k) (gaussianReal 0 1) μ) :
    let ζ : ℕ → Ω → ℝ := fun j ω ↦ normalApproxBinary πPlus πMinus V c₀ N (fun i ↦ W i ω) j
    (μ[fun ω ↦ (ζ 1 ω - ζ 0 ω) ^ 2 | ℱ 0] =ᵐ[μ]
      fun _ ↦ binaryDrift πPlus πMinus V c₀ ^ 2 + binaryDiffCoeffSq πPlus πMinus V c₀ / (N : ℝ)) ∧
    (μ[fun ω ↦ (ζ 1 ω - ζ 0 ω + binaryDrift πPlus πMinus V c₀) ^ 2 | ℱ 0] =ᵐ[μ]
      fun _ ↦ binaryDiffCoeffSq πPlus πMinus V c₀ / (N : ℝ)) := by
  intro ζ
  obtain ⟨_, h2, h3⟩ := prop6_1_normal_dse_condMoments ℱ πPlus πMinus V c₀ N W hW_meas
    hW_indep hW_law 0
  have hsq := binaryDiffCoeff_sq_eq_of_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hc₀
  have hζ0 : ∀ ω, ζ 0 ω = c₀ := fun ω ↦ normalApproxBinary_zero πPlus πMinus V c₀ N (fun i ↦ W i ω)
  refine ⟨?_, ?_⟩
  · filter_upwards [h2] with ω hω
    change μ[fun ω ↦ (ζ 1 ω - ζ 0 ω) ^ 2 | ℱ 0] ω =
      binaryDrift πPlus πMinus V (ζ 0 ω) ^ 2 +
        binaryDiffCoeff πPlus πMinus V (ζ 0 ω) ^ 2 / (N : ℝ) at hω
    rw [hζ0 ω, hsq] at hω; exact hω
  · filter_upwards [h3] with ω hω
    change μ[fun ω ↦ (ζ 1 ω - ζ 0 ω + binaryDrift πPlus πMinus V (ζ 0 ω)) ^ 2 | ℱ 0] ω =
      binaryDiffCoeff πPlus πMinus V (ζ 0 ω) ^ 2 / (N : ℝ) at hω
    rw [hζ0 ω, hsq] at hω; exact hω

/-- Conditional first and second moments of the normal-approximated frequency DSE increment
`Δζ_N⁺(k + 1) = ζ_N⁺(k + 1) - ζ_N⁺(k)` given `ℱ k`, for adapted standard normal innovations `W`
independent of `ℱ k`. -/
theorem prop6_1_normal_dse_freq_condMoments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (πPlus πMinus V p₀ : ℝ) (N : ℕ) (W : ℕ → Ω → ℝ)
    (hW_meas : ∀ j, Measurable[ℱ (j + 1)] (W j))
    (hW_indep : ∀ k, Indep (MeasurableSpace.comap (W k) inferInstance) (ℱ k) μ)
    (hW_law : ∀ k, HasLaw (W k) (gaussianReal 0 1) μ) (k : ℕ) :
    let ζ : ℕ → Ω → ℝ :=
      fun j ω ↦ normalApproxFreqPlus πPlus πMinus V p₀ N (fun i ↦ W i ω) j
    (μ[fun ω ↦ ζ (k + 1) ω - ζ k ω | ℱ k] =ᵐ[μ]
      fun ω ↦ freqDriftPlus πPlus πMinus V (ζ k ω)) ∧
    (μ[fun ω ↦ (ζ (k + 1) ω - ζ k ω) ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ freqDriftPlus πPlus πMinus V (ζ k ω) ^ 2 +
        freqDiffCoeff πPlus πMinus V (ζ k ω) (1 - ζ k ω) ^ 2 / (N : ℝ)) ∧
    (μ[fun ω ↦ (ζ (k + 1) ω - ζ k ω - freqDriftPlus πPlus πMinus V (ζ k ω)) ^ 2 | ℱ k] =ᵐ[μ]
      fun ω ↦ freqDiffCoeff πPlus πMinus V (ζ k ω) (1 - ζ k ω) ^ 2 / (N : ℝ)) := by
  intro ζ
  exact condMoments_dse_rec ℱ
    (a := fun p ↦ freqDriftPlus πPlus πMinus V p)
    (b := fun p ↦ freqDiffCoeff πPlus πMinus V p (1 - p))
    continuous_freqDriftPlus (continuous_freqDiffCoeff_comp πPlus πMinus V)
    (fun hf q ↦ by simp_rw [freqDriftPlus_apply]; exact memLp_quartic_comp (-V) πPlus πMinus hf q)
    (fun hf q ↦ memLp_freqDiffCoeff_comp πPlus πMinus V hf q)
    p₀ N W hW_meas hW_indep hW_law ζ
    (fun ω ↦ normalApproxFreqPlus_zero πPlus πMinus V p₀ N _)
    (fun j ω ↦ by dsimp only [ζ]; rw [normalApproxFreqPlus_succ]) k

private lemma comap_coord_le_restrict {Ω : Type*} (W : ℕ → Ω → ℝ) (s : Set ℕ) {j : ℕ}
    (hj : j ∈ s) :
    MeasurableSpace.comap (W j) inferInstance ≤
      MeasurableSpace.comap (fun (ω : Ω) (i : s) ↦ W i ω) MeasurableSpace.pi := by
  have hcomp : W j = (fun f : s → ℝ ↦ f ⟨j, hj⟩) ∘ (fun (ω : Ω) (i : s) ↦ W i ω) := rfl
  rw [hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le

/-- Non-vacuity witness for the normal-approximated DSE conditional moment theorems: on the
infinite Gaussian sequence space `(ℕ → ℝ)` with `Measure.infinitePi (fun _ ↦ gaussianReal 0 1)`
and natural filtration, the coordinate projections form an adapted standard normal innovation
sequence satisfying all conditional moment identities for every step `k`. -/
theorem exists_prop6_1_witness (πPlus πMinus V c₀ p₀ : ℝ) (N : ℕ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → ℝ),
      (∀ j, Measurable[ℱ (j + 1)] (W j)) ∧
      (∀ k, Indep (MeasurableSpace.comap (W k) inferInstance) (ℱ k) μ) ∧
      (∀ k, HasLaw (W k) (gaussianReal 0 1) μ) ∧
      (∀ k,
        let ζ : ℕ → Ω → ℝ := fun j ω ↦ normalApproxBinary πPlus πMinus V c₀ N (fun i ↦ W i ω) j
        (μ[fun ω ↦ ζ (k + 1) ω - ζ k ω | ℱ k] =ᵐ[μ]
          fun ω ↦ -binaryDrift πPlus πMinus V (ζ k ω)) ∧
        (μ[fun ω ↦ (ζ (k + 1) ω - ζ k ω) ^ 2 | ℱ k] =ᵐ[μ]
          fun ω ↦ binaryDrift πPlus πMinus V (ζ k ω) ^ 2 +
            binaryDiffCoeff πPlus πMinus V (ζ k ω) ^ 2 / (N : ℝ))) ∧
      (∀ k,
        let ζ : ℕ → Ω → ℝ :=
          fun j ω ↦ normalApproxFreqPlus πPlus πMinus V p₀ N (fun i ↦ W i ω) j
        (μ[fun ω ↦ ζ (k + 1) ω - ζ k ω | ℱ k] =ᵐ[μ]
          fun ω ↦ freqDriftPlus πPlus πMinus V (ζ k ω)) ∧
        (μ[fun ω ↦ (ζ (k + 1) ω - ζ k ω) ^ 2 | ℱ k] =ᵐ[μ]
          fun ω ↦ freqDriftPlus πPlus πMinus V (ζ k ω) ^ 2 +
            freqDiffCoeff πPlus πMinus V (ζ k ω) (1 - ζ k ω) ^ 2 / (N : ℝ))) := by
  let Ω := ℕ → ℝ
  let μ : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let W : ℕ → Ω → ℝ := fun j ω ↦ ω j
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun k ↦ ⨆ j ∈ Set.Iio k, MeasurableSpace.comap (W j) inferInstance
      mono' := fun k m hkm ↦ biSup_mono fun j (hj : j < k) ↦ lt_of_lt_of_le hj hkm
      le' := fun k ↦ iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le }
  have hW_meas : ∀ j, Measurable[ℱ (j + 1)] (W j) := fun j ↦
    measurable_iff_comap_le.mpr (le_biSup (fun i ↦ MeasurableSpace.comap (W i) inferInstance)
      (Nat.lt_succ_self j))
  have hW_law : ∀ k, HasLaw (W k) (gaussianReal 0 1) μ := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) k⟩
  have hpi_indep : iIndepFun W μ :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hW_indep : ∀ k, Indep (MeasurableSpace.comap (W k) inferInstance) (ℱ k) μ := fun k ↦ by
    have hind_set := hpi_indep.indepFun_set {k} (Set.Iio k)
      (Set.disjoint_singleton_left.mpr (lt_irrefl k)) measurable_pi_apply
    rw [IndepFun_iff_Indep] at hind_set
    exact indep_of_indep_of_le hind_set (comap_coord_le_restrict W {k} rfl)
      (iSup₂_le fun j hj ↦ comap_coord_le_restrict W (Set.Iio k) hj)
  refine ⟨Ω, inferInstance, μ, inferInstance, ℱ, W, hW_meas, hW_indep, hW_law, ?_, ?_⟩
  · intro k
    obtain ⟨h1, h2, _⟩ :=
      prop6_1_normal_dse_condMoments ℱ πPlus πMinus V c₀ N W hW_meas hW_indep hW_law k
    exact ⟨h1, h2⟩
  · intro k
    obtain ⟨h1, h2, _⟩ :=
      prop6_1_normal_dse_freq_condMoments ℱ πPlus πMinus V p₀ N W hW_meas hW_indep hW_law k
    exact ⟨h1, h2⟩

end NormalApproxDSE

end Papers.arxiv_2008_03571
