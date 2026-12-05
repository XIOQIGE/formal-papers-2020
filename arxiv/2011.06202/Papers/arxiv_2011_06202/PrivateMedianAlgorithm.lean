module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Tzamos, Emmanouil-Vasileios
   Vlatakis-Gkaragkounis, Ilias Zadik, "Optimal Private Median Estimation under Minimal
   Distributional Assumptions", arXiv:2011.06202v1, https://arxiv.org/abs/2011.06202. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06202.Defs
public import Papers.arxiv_2011_06202.ExtensionMechanism
public import Papers.arxiv_2011_06202.TypicalSetConcentration
public import Papers.arxiv_2011_06202.TypicalHamming
public import Papers.arxiv_2011_06202.UpperBound
public import Papers.arxiv_2011_06202.Samplers
public import Papers.arxiv_2011_06202.Sampling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# PrivateMedian Algorithm, Worst-Case & Average-Case Runtime (`arXiv:2011.06202v1`)

Formalizes Algorithm 1 (`alg:Estimator`) of Tzamos, Vlatakis-Gkaragkounis, and Zadik
(`arXiv:2011.06202v1`), its explicit operation-count complexity model, worst-case polynomial-time
bounds, asymptotic log-scaling inversion equivalence, and repaired average-case almost-linear
expected runtime:

1. **Algorithm 1 (`privateMedianAlg`)**: branches on `X ∈ repTypicalSet L R r C n` to sample from
   `restrictedMech` (Case A) and otherwise from `explicitExtendedMech` (Case B), coincides globally
   with `explicitExtendedMech`, and satisfies `IsPureDPAlg`.
2. **Operation-Count Model & Worst-Case Bounds**: counts sorting, typical-set binary-search
   verification, `Algorithm 2` oracle/arithmetic steps (`restricted_sampler_constant_time`),
   `TypicalHamming` evaluation (`typicalHamming_runtime_poly`), `Algorithms 4–7` concatenation
   sampling (`general_sampler_runtime_poly`), and combined accuracy-plus-runtime `Theorem 4.3` (i)
   (`privateMedian_worstCase_time`).
3. **Asymptotic Inversion & Average-Case Time Complexity**: proves `log_scaling_inversion_equiv`,
   the general atypical-tail bound `prob_compl_repTypicalSet_mul_pow_le`, measurability and
   integrability of `privateMedianOpCount`, and the repaired `1 / (L ^ 2 * r ^ 2)` average-case
   `O(n log n)` theorem (`average_case_time_complexity`).

## Source correspondence

Formalized from `arXiv:2011.06202v1` (`MainAlgorithm.tex`):
- `Algorithm 1` (`14-34`): `privateMedianAlg`,
  `privateMedianAlg_eq_restrictedMech_on_typical`, `privateMedianAlg_eq_explicitExtendedMech`,
  `privateMedianAlg_isPureDPAlg`.
- `Lemma 4.5` (`120-211`): `restricted_sampler_constant_time`.
- `Claim 4.7` (`249-253`): `typicalHamming_runtime_poly`.
- `Lemma 4.13` (`701-732`): `general_sampler_runtime_poly`.
- `Theorem 4.3` (`87-101`): `privateMedian_worstCase_time`,
  `log_scaling_inversion_equiv`, `average_case_time_complexity`.
- `Corollary 4.14` and `Theorem 4.15` (`735-779`): `log_scaling_inversion_equiv`,
  `prob_compl_repTypicalSet_mul_pow_le`, `average_case_time_complexity`.

## Formalization notes

- `MainAlgorithm.tex:743` states `n ≥ D₀ * Real.log (1 / (L * r)) / (L * r)`, which is insufficient
  for empirical-median Hoeffding concentration and refuted in `ErrataBounds.lean`
  (`erratum_avgCase_threshold_needs_sq`). `average_case_time_complexity` formalizes the repaired
  threshold `D₀ * Real.log (1 / (L * r)) / (L ^ 2 * r ^ 2) ≤ n`.
- `MainAlgorithm.tex:157-158` depicts the restricted-sampler crossover radius as `3 * C * r`
  matching the literal `L * r * n` cap (refuted in `Errata.lean`); we use the repaired
  `L * r * n / (2 * C)` cap and `(3 / 2) * r` crossover from `Defs.lean` and `Sampling.lean`.
-/

public section

namespace Papers.arxiv_2011_06202

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. `PrivateMedian` Branching Mechanism (`alg:Estimator`) -/

section PrivateMedianAlgorithmDef

/-- Algorithm 1 (`alg:Estimator`, `MainAlgorithm.tex:14-34`): given input sample `X : Fin n → ℝ`,
branches on membership in the repaired typical set `repTypicalSet L R r C n` to sample from the
restricted flattened-Laplace mechanism `restrictedMech` on Case (A), and otherwise samples from the
explicit extended mechanism `explicitExtendedMech` on Case (B). -/
noncomputable def privateMedianAlg (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) : Measure ℝ := by
  classical
  exact if X ∈ repTypicalSet L R r C n then restrictedMech L R r C ε n X
    else explicitExtendedMech L R r C ε n X

/-- On inputs in `repTypicalSet L R r C n` (Case A), `privateMedianAlg` evaluates to
`restrictedMech`. -/
theorem privateMedianAlg_eq_restrictedMech_on_typical {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    {X : Fin n → ℝ} (hX : X ∈ repTypicalSet L R r C n) :
    privateMedianAlg L R r C ε n X = restrictedMech L R r C ε n X := by
  classical
  rw [privateMedianAlg]
  split_ifs
  rfl

/-- On inputs outside `repTypicalSet L R r C n` (Case B), `privateMedianAlg` evaluates to
`explicitExtendedMech`. -/
theorem privateMedianAlg_eq_explicitExtendedMech_of_notMem {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    {X : Fin n → ℝ} (hX : X ∉ repTypicalSet L R r C n) :
    privateMedianAlg L R r C ε n X = explicitExtendedMech L R r C ε n X := by
  classical
  rw [privateMedianAlg]
  split_ifs
  rfl

/-- Global identity `privateMedianAlg = explicitExtendedMech`: under `0 < L`, `0 < r`,
`L * r ≤ 1 / 2`, `1 / 2 < C`, and `0 ≤ ε`, the fast-path branch on `repTypicalSet` agrees
identically with `explicitExtendedMech`. -/
theorem privateMedianAlg_eq_explicitExtendedMech {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) (hε : 0 ≤ ε) :
    privateMedianAlg L R r C ε n = explicitExtendedMech L R r C ε n := by
  classical
  ext1 X
  by_cases hX : X ∈ repTypicalSet L R r C n
  · rw [privateMedianAlg_eq_restrictedMech_on_typical hX,
      explicitExtendedMech_eq_restrictedMech hL hr hLr hC hε hX]
  · rw [privateMedianAlg_eq_explicitExtendedMech_of_notMem hX]

/-- `privateMedianAlg` is a measurable pure `ε`-differentially private randomized algorithm
(`IsPureDPAlg`) whenever `0 < L, R, r`, `L * r ≤ 1 / 2`, `1 / 2 < C`, and `0 ≤ ε`. -/
theorem privateMedianAlg_isPureDPAlg {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) (hε : 0 ≤ ε) :
    IsPureDPAlg (privateMedianAlg L R r C ε n) ε := by
  rw [privateMedianAlg_eq_explicitExtendedMech hL hr hLr hC hε]
  exact isPureDPAlg_explicitExtendedMech hL hR hr hLr hC hε

end PrivateMedianAlgorithmDef

/-! ### 2. Operation-Count Complexity Model and Worst-Case Bounds -/

section OperationCountModel

/-- Spacing cutoff index `K = ⌊L * n * r / (2 * C)⌋` appearing in `repTypicalSet`,
`typicalHamming`, and `anchorPointList`. -/
noncomputable def typicalCutoff (L r C : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (L * (n : ℝ) * r / (2 * C))

/-- Unfolding formula for `typicalCutoff`. -/
lemma typicalCutoff_def (L r C : ℝ) (n : ℕ) :
    typicalCutoff L r C n = Nat.floor (L * (n : ℝ) * r / (2 * C)) := by
  rw [typicalCutoff]

/-- Comparison-sorting operation count `n * (⌊log₂ n⌋ + 1)` on an `n`-element array. -/
def sortOpCount (n : ℕ) : ℕ :=
  n * (Nat.log 2 n + 1)

/-- Unfolding formula for `sortOpCount`. -/
lemma sortOpCount_def (n : ℕ) :
    sortOpCount n = n * (Nat.log 2 n + 1) := by
  rw [sortOpCount]

/-- Binary-search typical-set check count (`MainAlgorithm.tex:44, 756`): median extraction and
range check (`2` steps) plus `2 * (K + 1)` counting binary searches of cost `Nat.log 2 n + 1`. -/
def typicalCheckOpCount (K n : ℕ) : ℕ :=
  2 + 2 * (K + 1) * (Nat.log 2 n + 1)

/-- Unfolding formula for `typicalCheckOpCount`. -/
lemma typicalCheckOpCount_def (K n : ℕ) :
    typicalCheckOpCount K n = 2 + 2 * (K + 1) * (Nat.log 2 n + 1) := by
  rw [typicalCheckOpCount]

/-- Post-median sampler-oracle calls in Algorithm 2 (`restrictedMixtureSampler`): `1` categorical
trinary coin draw plus `max 1 (max 1 1) = 1` branch draw from `Uniform` or `TruncatedLaplace`. -/
def restrictedSamplerOracleCalls : ℕ :=
  1 + max 1 (max 1 1)

/-- Unfolding formula for `restrictedSamplerOracleCalls`. -/
lemma restrictedSamplerOracleCalls_def :
    restrictedSamplerOracleCalls = 1 + max 1 (max 1 1) := by
  rw [restrictedSamplerOracleCalls]

/-- Total post-median operations in Algorithm 2 (`restrictedMixtureSampler`): computing the `3`
interval masses, summing them (`1`), normalizing the `3` mixture weights (`3`), and executing
`restrictedSamplerOracleCalls`. -/
def restrictedPostMedianOpCount : ℕ :=
  7 + restrictedSamplerOracleCalls

/-- Unfolding formula for `restrictedPostMedianOpCount`. -/
lemma restrictedPostMedianOpCount_def :
    restrictedPostMedianOpCount = 7 + restrictedSamplerOracleCalls := by
  rw [restrictedPostMedianOpCount]

/-- Deterministic operation count for evaluating `typicalHamming` (`Algorithm 3`): sorting and
median rebalancing (`sortOpCount n + n`) plus scanning `n` coordinates across `K + 1` offsets for
both `typicalHammingNeedRight` and `typicalHammingNeedLeft`. -/
noncomputable def typicalHammingOpCount (L r C : ℝ) (n : ℕ) : ℕ :=
  sortOpCount n + n + 2 * (typicalCutoff L r C n + 1) * (n + 1)

/-- Unfolding formula for `typicalHammingOpCount`. -/
lemma typicalHammingOpCount_def (L r C : ℝ) (n : ℕ) :
    typicalHammingOpCount L r C n =
      sortOpCount n + n + 2 * (typicalCutoff L r C n + 1) * (n + 1) := by
  rw [typicalHammingOpCount]

/-- Deterministic operation count for Case (B) general-sampler execution (`Algorithms 4–7`):
building and sorting `A = (anchorPointSet L R r C n X).card` anchors, probing `typicalHamming` at
`2 * A + 1` points and scanning `Lvs = (nonemptyLevels L R r C n X).card` level sets, sorting the
piecewise partition bounded by `P = 8 * n ^ 2 + 4 * n + 2` (`concatPieces_length_le`), and
sampling the `P`-piece mixture. -/
noncomputable def generalSamplerOpCount (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) : ℕ :=
  let K := typicalCutoff L r C n
  let A := (anchorPointSet L R r C n X).card
  let Lvs := (nonemptyLevels L R r C n X).card
  let P := 8 * n ^ 2 + 4 * n + 2
  ((2 * K + 1) * n + 2) + A * (Nat.log 2 A + 1) +
    (2 * A + 1) * typicalHammingOpCount L r C n + Lvs * (2 * A + 1) +
    (3 * Lvs + 6 * Lvs * Lvs + (P + 1) * (Nat.log 2 (P + 1) + 1) + P * Lvs) +
    (4 * P + 2)

/-- Unfolding formula for `generalSamplerOpCount`. -/
lemma generalSamplerOpCount_def (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) :
    generalSamplerOpCount L R r C n X =
      let K := typicalCutoff L r C n
      let A := (anchorPointSet L R r C n X).card
      let Lvs := (nonemptyLevels L R r C n X).card
      let P := 8 * n ^ 2 + 4 * n + 2
      ((2 * K + 1) * n + 2) + A * (Nat.log 2 A + 1) +
        (2 * A + 1) * typicalHammingOpCount L r C n + Lvs * (2 * A + 1) +
        (3 * Lvs + 6 * Lvs * Lvs + (P + 1) * (Nat.log 2 (P + 1) + 1) + P * Lvs) +
        (4 * P + 2) := by
  rw [generalSamplerOpCount]

/-- Complete operation count of `privateMedianAlg` (`alg:Estimator`) on input `X`: sorting and
typical-set verification followed by Case (A) `restrictedPostMedianOpCount` on `repTypicalSet` or
Case (B) `generalSamplerOpCount` off `repTypicalSet`. -/
noncomputable def privateMedianOpCount (L R r C : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) : ℕ := by
  classical
  exact sortOpCount n + typicalCheckOpCount (typicalCutoff L r C n) n +
    if X ∈ repTypicalSet L R r C n then restrictedPostMedianOpCount
    else generalSamplerOpCount L R r C n X

/-- Value of `privateMedianOpCount` on `X ∈ repTypicalSet L R r C n`. -/
lemma privateMedianOpCount_eq_on_typical {L R r C : ℝ} {n : ℕ} [NeZero n]
    {X : Fin n → ℝ} (hX : X ∈ repTypicalSet L R r C n) :
    privateMedianOpCount L R r C n X =
      sortOpCount n + typicalCheckOpCount (typicalCutoff L r C n) n +
        restrictedPostMedianOpCount := by
  classical
  rw [privateMedianOpCount]
  split_ifs
  rfl

/-- Value of `privateMedianOpCount` on `X ∉ repTypicalSet L R r C n`. -/
lemma privateMedianOpCount_eq_of_notMem {L R r C : ℝ} {n : ℕ} [NeZero n]
    {X : Fin n → ℝ} (hX : X ∉ repTypicalSet L R r C n) :
    privateMedianOpCount L R r C n X =
      sortOpCount n + typicalCheckOpCount (typicalCutoff L r C n) n +
        generalSamplerOpCount L R r C n X := by
  classical
  rw [privateMedianOpCount]
  split_ifs
  rfl

private lemma two_mul_typicalCutoff_lt {L r C : ℝ} {n : ℕ} [NeZero n]
    (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) :
    2 * typicalCutoff L r C n < n := by
  rw [typicalCutoff_def]
  have hn_pos : 0 < n := NeZero.pos n
  by_cases hnonpos : L * (n : ℝ) * r / (2 * C) ≤ 0
  · rw [Nat.floor_of_nonpos hnonpos]; omega
  · rw [not_le] at hnonpos
    have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hnum : L * (n : ℝ) * r ≤ (1 / 2) * (n : ℝ) := by
      calc L * (n : ℝ) * r = (L * r) * (n : ℝ) := by ring
        _ ≤ (1 / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hLr hnR_pos.le
    have hdiv1 : L * (n : ℝ) * r / (2 * C) ≤ ((1 / 2) * (n : ℝ)) / (2 * C) :=
      div_le_div_of_nonneg_right hnum (by linarith)
    have hdiv2 : ((1 / 2) * (n : ℝ)) / (2 * C) < ((1 / 2) * (n : ℝ)) / 1 :=
      div_lt_div_of_pos_left (by positivity) zero_lt_one (by linarith)
    have hfloor : (Nat.floor (L * (n : ℝ) * r / (2 * C)) : ℝ) ≤ L * (n : ℝ) * r / (2 * C) :=
      Nat.floor_le hnonpos.le
    have hltR : ((2 * Nat.floor (L * (n : ℝ) * r / (2 * C)) : ℕ) : ℝ) < (n : ℝ) := by
      push_cast; linarith
    exact_mod_cast hltR

private lemma nat_log_two_add_one_le_self {m : ℕ} (hm : 1 ≤ m) :
    Nat.log 2 m + 1 ≤ m := by
  have hpow : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hlin : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih => have := Nat.one_le_pow k 2 (by norm_num); omega
  exact (hlin (Nat.log 2 m)).trans hpow

private lemma nat_log_two_add_one_le_real_log {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (n : ℝ) + 1) := by
  have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) :=
    by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_le : Real.log ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpow
  have hlog_eq : Real.log ((2 ^ Nat.log 2 n : ℕ) : ℝ) = (Nat.log 2 n : ℝ) * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hk_le : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg (Nat.log 2 n))
    linarith
  push_cast; linarith

private lemma privateMedianOpCount_le_on_typical {L R r C : ℝ} {n : ℕ} [NeZero n]
    (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) {X : Fin n → ℝ}
    (hX : X ∈ repTypicalSet L R r C n) :
    (privateMedianOpCount L R r C n X : ℝ) ≤ 17 * (n : ℝ) * (Real.log (n : ℝ) + 1) := by
  have hn1 : 1 ≤ n := NeZero.pos n
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR
  have hnlog_ge : (1 : ℝ) ≤ (n : ℝ) * (Real.log (n : ℝ) + 1) := by nlinarith
  have h2K : 2 * typicalCutoff L r C n < n := two_mul_typicalCutoff_lt hLr hC
  have hK1 : 2 * (typicalCutoff L r C n + 1) ≤ 2 * n := by omega
  have hlog_bd := nat_log_two_add_one_le_real_log hn1
  rw [privateMedianOpCount_eq_on_typical hX, sortOpCount_def, typicalCheckOpCount_def,
    restrictedPostMedianOpCount_def, restrictedSamplerOracleCalls_def]
  have hmul : 2 * (typicalCutoff L r C n + 1) * (Nat.log 2 n + 1) ≤
      2 * n * (Nat.log 2 n + 1) := Nat.mul_le_mul_right _ hK1
  have hadd : n * (Nat.log 2 n + 1) + 2 * n * (Nat.log 2 n + 1) =
      3 * n * (Nat.log 2 n + 1) := by ring
  have hnat : n * (Nat.log 2 n + 1) +
      (2 + 2 * (typicalCutoff L r C n + 1) * (Nat.log 2 n + 1)) +
      (7 + (1 + max 1 (max 1 1))) ≤ 3 * n * (Nat.log 2 n + 1) + 11 := by omega
  have hreal : ((n * (Nat.log 2 n + 1) +
      (2 + 2 * (typicalCutoff L r C n + 1) * (Nat.log 2 n + 1)) +
      (7 + (1 + max 1 (max 1 1))) : ℕ) : ℝ) ≤
      3 * (n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) + 11 := by exact_mod_cast hnat
  have h3n : 3 * (n : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤
      6 * (n : ℝ) * (Real.log (n : ℝ) + 1) := by nlinarith
  linarith

/-- Constant-time post-median sampling and `O(n log n)` Case (A) complexity (`lem:restr_time`):
on `X ∈ repTypicalSet L R r C n`, sampling `restrictedMech` via `restrictedMixtureSampler`
requires `restrictedSamplerOracleCalls ≤ 4` oracle draws (`O(1)` post-median), total Case (A)
operation count is bounded by `17 * n * (Real.log n + 1)`, and `restrictedMixtureSampler` pushes
`Unif[0, 1] × Unif[0, 1]` forward to `privateMedianAlg`. -/
theorem restricted_sampler_constant_time {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) (hε : 0 < ε)
    {X : Fin n → ℝ} (hX : X ∈ repTypicalSet L R r C n) :
    restrictedSamplerOracleCalls ≤ 4 ∧
      restrictedPostMedianOpCount ≤ 9 ∧
      (privateMedianOpCount L R r C n X : ℝ) ≤ 17 * (n : ℝ) * (Real.log (n : ℝ) + 1) ∧
      ((TauCeti.Probability.uniformMeasure 0 1).prod
          (TauCeti.Probability.uniformMeasure 0 1)).map
        (restrictedMixtureSampler L R r C ε n X) = privateMedianAlg L R r C ε n X := by
  refine ⟨?_, ?_, privateMedianOpCount_le_on_typical hLr hC hX, ?_⟩
  · rw [restrictedSamplerOracleCalls_def]; omega
  · rw [restrictedPostMedianOpCount_def, restrictedSamplerOracleCalls_def]; omega
  · rw [privateMedianAlg_eq_restrictedMech_on_typical hX]
    exact restrictedMech_eq_map_sampler hL hr hC hε hX

private lemma typicalHammingOpCount_le_six_sq {L r C : ℝ} {n : ℕ} [NeZero n]
    (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) :
    typicalHammingOpCount L r C n ≤ 6 * n ^ 2 := by
  have hn1 : 1 ≤ n := NeZero.pos n
  have hlog : Nat.log 2 n + 1 ≤ n := nat_log_two_add_one_le_self hn1
  have h2K : 2 * typicalCutoff L r C n < n := two_mul_typicalCutoff_lt hLr hC
  rw [typicalHammingOpCount_def, sortOpCount_def]
  have h1 : n * (Nat.log 2 n + 1) ≤ n * n := Nat.mul_le_mul_left n hlog
  have h2 : n ≤ n * n := Nat.le_mul_of_pos_right n hn1
  have h3 : 2 * (typicalCutoff L r C n + 1) * (n + 1) ≤ 2 * n * (2 * n) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
  nlinarith

/-- Quadratic worst-case complexity and optimality of `typicalHamming`
(`claim:algo:TypicalHamming`, part 2): `typicalHammingOpCount ≤ 6 * n ^ 2` (`O((K + 1) * n) ≤
O(n^2)`), and `typicalHammingGreedyOutput` constructs an optimal witness in `repTypicalSet` with
empirical left median `ξ`. -/
theorem typicalHamming_runtime_poly {L R r C : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (X : Fin n → ℝ) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (-R - r / 2) (R + r / 2)) :
    typicalHammingOpCount L r C n ≤ 6 * n ^ 2 ∧
      typicalHammingGreedyOutput L R r C n X ξ ∈ repTypicalSet L R r C n ∧
      leftMedian (typicalHammingGreedyOutput L R r C n X ξ) = ξ ∧
      hammingDist X (typicalHammingGreedyOutput L R r C n X ξ) =
        typicalHamming L R r C n X ξ :=
  ⟨typicalHammingOpCount_le_six_sq hLr hC, (typicalHamming_isMin hL hR hr hLr hC X hξ).1⟩

private lemma generalSamplerOpCount_le_nat {L R r C : ℝ} {n : ℕ} [NeZero n]
    (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) (X : Fin n → ℝ) :
    generalSamplerOpCount L R r C n X ≤ 412 * n ^ 4 := by
  have hn1 : 1 ≤ n := NeZero.pos n
  have h2K : 2 * typicalCutoff L r C n < n := two_mul_typicalCutoff_lt hLr hC
  have hA : (anchorPointSet L R r C n X).card ≤ 3 * n ^ 2 :=
    anchorPointSet_card_le_three_sq hLr hC X
  have hLvs : (nonemptyLevels L R r C n X).card ≤ n + 1 := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (nonemptyLevels L R r C n X)
  have hLvs2 : (nonemptyLevels L R r C n X).card ≤ 2 * n := by omega
  have hTH := typicalHammingOpCount_le_six_sq (L := L) (r := r) (C := C) (n := n) hLr hC
  let A : ℕ := (anchorPointSet L R r C n X).card
  let Lvs : ℕ := (nonemptyLevels L R r C n X).card
  let P : ℕ := 8 * n ^ 2 + 4 * n + 2
  have hP_le : P ≤ 14 * n ^ 2 := by dsimp [P]; nlinarith
  have hA_log : A * (Nat.log 2 A + 1) ≤ 9 * n ^ 4 := by
    by_cases hA0 : A = 0
    · simp [hA0]
    · have h1 := Nat.mul_le_mul_left A (nat_log_two_add_one_le_self (Nat.pos_of_ne_zero hA0))
      have h2 := Nat.mul_le_mul hA hA
      nlinarith
  have hP_log : (P + 1) * (Nat.log 2 (P + 1) + 1) ≤ 225 * n ^ 4 := by
    have hlogP := nat_log_two_add_one_le_self (show 1 ≤ P + 1 by omega)
    have h1 : (P + 1) * (Nat.log 2 (P + 1) + 1) ≤ (P + 1) * (P + 1) :=
      Nat.mul_le_mul_left (P + 1) hlogP
    have h2 : (P + 1) * (P + 1) ≤ (15 * n ^ 2) * (15 * n ^ 2) :=
      Nat.mul_le_mul (by nlinarith) (by nlinarith)
    nlinarith
  have hn1_4 : n ≤ n ^ 4 := Nat.le_self_pow (by norm_num) n
  have hn2_4 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn1 (by norm_num)
  have hanchor_gen : (2 * typicalCutoff L r C n + 1) * n + 2 ≤ 3 * n ^ 4 := by
    have h1 : (2 * typicalCutoff L r C n + 1) * n + 2 ≤ n * n + 2 := by
      have : 2 * typicalCutoff L r C n + 1 ≤ n := by omega
      nlinarith
    nlinarith
  have hprobe : (2 * A + 1) * typicalHammingOpCount L r C n ≤ 42 * n ^ 4 := by
    have := Nat.mul_le_mul (show 2 * A + 1 ≤ 7 * n ^ 2 by nlinarith) hTH
    nlinarith
  have hscan : Lvs * (2 * A + 1) ≤ 14 * n ^ 4 := by
    have := Nat.mul_le_mul hLvs2 (show 2 * A + 1 ≤ 7 * n ^ 2 by nlinarith)
    nlinarith
  have hbp_gen : 3 * Lvs + 6 * Lvs * Lvs ≤ 30 * n ^ 4 := by
    have := Nat.mul_le_mul hLvs2 hLvs2
    nlinarith
  have hpiece_build : P * Lvs ≤ 28 * n ^ 4 := by
    have := Nat.mul_le_mul hP_le hLvs2
    nlinarith
  have hsamp : 4 * P + 2 ≤ 58 * n ^ 4 := by nlinarith
  rw [generalSamplerOpCount_def]
  change ((2 * typicalCutoff L r C n + 1) * n + 2) + A * (Nat.log 2 A + 1) +
    (2 * A + 1) * typicalHammingOpCount L r C n + Lvs * (2 * A + 1) +
    (3 * Lvs + 6 * Lvs * Lvs + (P + 1) * (Nat.log 2 (P + 1) + 1) + P * Lvs) +
    (4 * P + 2) ≤ 412 * n ^ 4
  omega

private lemma privateMedianOpCount_le_worstCase_nat {L R r C : ℝ} {n : ℕ} [NeZero n]
    (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) (X : Fin n → ℝ) :
    privateMedianOpCount L R r C n X ≤ 427 * n ^ 4 := by
  have hn1 : 1 ≤ n := NeZero.pos n
  have hlog : Nat.log 2 n + 1 ≤ n := nat_log_two_add_one_le_self hn1
  have h2K : 2 * typicalCutoff L r C n < n := two_mul_typicalCutoff_lt hLr hC
  have hn2_4 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn1 (by norm_num)
  have hn4 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn1
  have hpre : sortOpCount n + typicalCheckOpCount (typicalCutoff L r C n) n ≤ 6 * n ^ 4 := by
    rw [sortOpCount_def, typicalCheckOpCount_def]
    have h1 : n * (Nat.log 2 n + 1) ≤ n * n := Nat.mul_le_mul_left n hlog
    have h2 : 2 * (typicalCutoff L r C n + 1) * (Nat.log 2 n + 1) ≤ 2 * n * n :=
      Nat.mul_le_mul (by omega) hlog
    have hnn : n * n = n ^ 2 := by ring
    nlinarith
  by_cases hX : X ∈ repTypicalSet L R r C n
  · rw [privateMedianOpCount_eq_on_typical hX, restrictedPostMedianOpCount_def,
      restrictedSamplerOracleCalls_def]
    omega
  · rw [privateMedianOpCount_eq_of_notMem hX]
    have hgen := generalSamplerOpCount_le_nat (L := L) (R := R) (r := r) (C := C) hLr hC X
    omega

/-- Polynomial worst-case complexity `O(n^4)` of Case (B) general sampling (`MainAlgorithm.tex`,
lines `701-703`): `anchorPointSet` has size `≤ 3 * n ^ 2`, `concatPieces` has at most
`8 * n ^ 2 + 4 * n + 2` pieces, `generalSamplerOpCount ≤ 412 * n ^ 4`, and
`extendedMixtureSampler` pushes `Unif[0, 1] × Unif[0, 1]` forward to `explicitExtendedMech`. -/
theorem general_sampler_runtime_poly {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) (hε : 0 ≤ ε)
    (X : Fin n → ℝ) :
    (anchorPointSet L R r C n X).card ≤ 3 * n ^ 2 ∧
      (concatPieces L R r C ε n X).length ≤ 8 * n ^ 2 + 4 * n + 2 ∧
      (generalSamplerOpCount L R r C n X : ℝ) ≤ 412 * (n : ℝ) ^ 4 ∧
      ((TauCeti.Probability.uniformMeasure 0 1).prod
          (TauCeti.Probability.uniformMeasure 0 1)).map
        (extendedMixtureSampler L R r C ε n X) = explicitExtendedMech L R r C ε n X := by
  refine ⟨anchorPointSet_card_le_three_sq hLr hC X, concatPieces_length_le L R r C ε X, ?_, ?_⟩
  · exact_mod_cast generalSamplerOpCount_le_nat (L := L) (R := R) (r := r) (C := C) hLr hC X
  · exact explicitExtendedMech_eq_map_sampler hL hR hr hLr hC hε X

/-- Theorem `thm:upp_gen`, part (i) (`MainAlgorithm.tex:87-95`): at `C = 12`, `privateMedianAlg`
is pure `ε`-differentially private, satisfies the `O(n^4)` worst-case operation-count bound
`privateMedianOpCount ≤ C_wc * n ^ 4` on every input `X`, and achieves `estRisk ≤ β` under the
optimal sample-complexity threshold of `thm_upper_bound`. -/
theorem privateMedian_worstCase_time :
    ∃ K > (0 : ℝ), ∃ C_wc > (0 : ℝ), ∀ {L R r ε α β : ℝ} {n : ℕ} [NeZero n],
      0 < L → 0 < R → 0 < r → L * r ≤ 1 / 2 → 0 < ε → ε ≤ 1 →
      0 < α → α < r → 0 < β → β < 1 →
      IsPureDPAlg (privateMedianAlg L R r 12 ε n) ε ∧
        (∀ X : Fin n → ℝ, (privateMedianOpCount L R r 12 n X : ℝ) ≤ C_wc * (n : ℝ) ^ 4) ∧
        (K * (Real.log (2 / β) / (L ^ 2 * α ^ 2) +
          Real.log (2 / β) / (ε * L * α) +
          Real.log (R / α + 1) / (ε * L * r)) ≤ (n : ℝ) →
          ∀ μ : Measure ℝ, IsAdmissibleDist L R r μ →
            estRisk μ (privateMedianAlg L R r 12 ε n) α ≤ β) := by
  obtain ⟨K, hK, hub⟩ := thm_upper_bound
  refine ⟨K, hK, 427, by norm_num, ?_⟩
  intro L R r ε α β n _ hL hR hr hLr hε0 hε1 hα0 hαr hβ0 hβ1
  have h12 : (1 / 2 : ℝ) < 12 := by norm_num
  refine ⟨privateMedianAlg_isPureDPAlg hL hR hr hLr h12 hε0.le, fun X ↦ ?_, fun hn μ hμ ↦ ?_⟩
  · exact_mod_cast privateMedianOpCount_le_worstCase_nat (L := L) (R := R) (r := r) (C := 12)
      hLr h12 X
  · rw [privateMedianAlg_eq_explicitExtendedMech hL hr hLr h12 hε0.le]
    exact hub hL hR hr hLr hε0 hε1 hα0 hαr hβ0 hβ1 hn μ hμ

end OperationCountModel

/-! ### 3. Measurability of `privateMedianOpCount` -/

section OperationCountMeasurability

private noncomputable def anchorFns (L R r C : ℝ) (n : ℕ) : List ((Fin n → ℝ) → ℝ) :=
  [fun _ ↦ -R - r / 2, fun _ ↦ R + r / 2] ++
    (List.finRange n).flatMap fun i ↦
      (fun X ↦ X i) :: (List.range (typicalCutoff L r C n)).flatMap fun k ↦
        [fun X ↦ X i + ((k + 1 : ℕ) : ℝ) * C / (L * (n : ℝ)),
         fun X ↦ X i - ((k + 1 : ℕ) : ℝ) * C / (L * (n : ℝ))]

private lemma measurable_mem_anchorFns {L R r C : ℝ} {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : f ∈ anchorFns L R r C n) : Measurable f := by
  rw [anchorFns, List.mem_append] at hf
  rcases hf with hf_end | hf_shift
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_end
    rcases hf_end with rfl | rfl <;> exact measurable_const
  · rw [List.mem_flatMap] at hf_shift
    rcases hf_shift with ⟨i, _, hi⟩
    rw [List.mem_cons] at hi
    rcases hi with rfl | hk
    · exact measurable_pi_apply i
    · rw [List.mem_flatMap] at hk
      rcases hk with ⟨k, _, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact (measurable_pi_apply i).add_const _
      · exact (measurable_pi_apply i).sub_const _

private lemma anchorPointList_eq_map_anchorFns (L R r C : ℝ) (n : ℕ) (X : Fin n → ℝ) :
    anchorPointList L R r C n X = (anchorFns L R r C n).map (fun f ↦ f X) := by
  rw [anchorPointList_def, anchorFns, typicalCutoff_def, List.map_append]
  congr 1
  rw [List.map_flatMap]
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [List.map_cons, List.map_flatMap]
  rfl

private lemma measurable_finset_card_image {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun ω ↦ (s.image fun i ↦ f i ω).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a t hat ih =>
    have hf_t : ∀ i ∈ t, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a t)
    have heq : (fun ω ↦ ((insert a t).image fun i ↦ f i ω).card) =
        fun ω ↦ if f a ω ∈ t.image (fun i ↦ f i ω) then (t.image fun i ↦ f i ω).card
          else (t.image fun i ↦ f i ω).card + 1 := by
      ext ω
      rw [Finset.image_insert]
      split_ifs with h
      · exact congrArg Finset.card (Finset.insert_eq_of_mem h)
      · exact Finset.card_insert_of_notMem h
    have hpred : MeasurableSet {ω | f a ω ∈ t.image (fun i ↦ f i ω)} := by
      have hset : {ω | f a ω ∈ t.image (fun i ↦ f i ω)} = ⋃ i ∈ t, {ω | f a ω = f i ω} := by
        ext ω; simp [eq_comm]
      rw [hset]
      exact Finset.measurableSet_biUnion t fun i hi ↦ measurableSet_eq_fun hfa (hf_t i hi)
    rw [heq]
    exact Measurable.ite hpred (ih hf_t) ((ih hf_t).add_const 1)

private lemma measurable_anchorPointSet_card (L R r C : ℝ) (n : ℕ) :
    Measurable fun X : Fin n → ℝ ↦ (anchorPointSet L R r C n X).card := by
  let Lfns := anchorFns L R r C n
  let fAt : Fin Lfns.length → (Fin n → ℝ) → ℝ := fun idx X ↦ Lfns[idx.1] X
  have heq : (fun X : Fin n → ℝ ↦ (anchorPointSet L R r C n X).card) =
      fun X ↦ (Finset.univ.image fun idx : Fin Lfns.length ↦ fAt idx X).card := by
    ext X
    congr 1
    rw [anchorPointSet_def, anchorPointList_eq_map_anchorFns]
    ext y
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
      exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨idx, rfl⟩
      exact ⟨Lfns[idx.1], List.getElem_mem idx.isLt, rfl⟩
  rw [heq]
  exact measurable_finset_card_image Finset.univ fAt fun idx _ ↦
    measurable_mem_anchorFns (List.getElem_mem idx.isLt)

private lemma measurable_sup_sub_card_fn {n K : ℕ} (c : ℕ → ℕ)
    (P : ℕ → Fin n → (Fin n → ℝ) → Prop) [∀ κ i, DecidablePred (P κ i)]
    (hP : ∀ κ i, MeasurableSet {X : Fin n → ℝ | P κ i X}) :
    Measurable fun X : Fin n → ℝ ↦ Finset.sup (Finset.range K) fun κ ↦
      c κ - (Finset.univ.filter fun i : Fin n ↦ P κ i X).card := by
  classical
  have hsup : ∀ s : Finset ℕ, Measurable fun X : Fin n → ℝ ↦
      s.sup fun κ ↦ c κ - (Finset.univ.filter fun i : Fin n ↦ P κ i X).card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [measurable_const]
    | insert a t _ ih =>
      have heq : (fun X : Fin n → ℝ ↦
            (insert a t).sup fun κ ↦ c κ - (Finset.univ.filter fun i : Fin n ↦ P κ i X).card) =
          fun X ↦ max (c a - (Finset.univ.filter fun i : Fin n ↦ P a i X).card)
            (t.sup fun κ ↦ c κ - (Finset.univ.filter fun i : Fin n ↦ P κ i X).card) := by
        ext X; rw [Finset.sup_insert]
      rw [heq]
      have hcard : Measurable fun X : Fin n → ℝ ↦
          (Finset.univ.filter fun i : Fin n ↦ P a i X).card := by
        have hsum : (fun X : Fin n → ℝ ↦
              (Finset.univ.filter fun i : Fin n ↦ P a i X).card) =
            fun X ↦ ∑ i : Fin n, if P a i X then (1 : ℕ) else 0 := by
          ext X; exact Finset.card_filter _ Finset.univ
        rw [hsum]
        exact Finset.measurable_sum Finset.univ fun i _ ↦
          Measurable.ite (hP a i) measurable_const measurable_const
      exact (measurable_const.sub hcard).max ih
  exact hsup (Finset.range K)

private lemma measurable_typicalHamming_comp (L R r C : ℝ) (n : ℕ)
    {g : (Fin n → ℝ) → ℝ} (hg : Measurable g) :
    Measurable fun X : Fin n → ℝ ↦ typicalHamming L R r C n X (g X) := by
  have heq : (fun X : Fin n → ℝ ↦ typicalHamming L R r C n X (g X)) =
      fun X ↦
        (Finset.sup (Finset.range (Nat.floor (L * (n : ℝ) * r / (2 * C)) + 1)) fun κ ↦
          ((n - 1) / 2 + κ + 1) - (Finset.univ.filter fun i : Fin n ↦
            X i ≤ g X + (κ : ℝ) * C / (L * (n : ℝ))).card) +
        (Finset.sup (Finset.range (Nat.floor (L * (n : ℝ) * r / (2 * C)) + 1)) fun κ ↦
          (n - (n - 1) / 2 + κ) - (Finset.univ.filter fun i : Fin n ↦
            g X - (κ : ℝ) * C / (L * (n : ℝ)) ≤ X i).card) := by
    ext X; rw [typicalHamming_def, typicalHammingNeedRight_def, typicalHammingNeedLeft_def]
  rw [heq]
  exact (measurable_sup_sub_card_fn _ _ fun κ i ↦
      measurableSet_le (measurable_pi_apply i) (hg.add_const _)).add
    (measurable_sup_sub_card_fn _ _ fun κ i ↦
      measurableSet_le (hg.sub_const _) (measurable_pi_apply i))

private lemma measurableSet_mem_nonemptyLevels {L R r C : ℝ} {n : ℕ}
    (hR : 0 < R) (hr : 0 < r) (k : Fin (n + 1)) :
    MeasurableSet {X : Fin n → ℝ | k ∈ nonemptyLevels L R r C n X} := by
  classical
  let a₀ : ℝ := -R - r / 2
  let b₀ : ℝ := R + r / 2
  let Lfns := anchorFns L R r C n
  let fAt : Fin Lfns.length → (Fin n → ℝ) → ℝ := fun idx X ↦ Lfns[idx.1] X
  have ha₀_le_b₀ : a₀ ≤ b₀ := by dsimp [a₀, b₀]; linarith
  have heq : {X : Fin n → ℝ | k ∈ nonemptyLevels L R r C n X} =
      (⋃ idx : Fin Lfns.length, {X | fAt idx X ∈ Set.Icc a₀ b₀ ∧
        typicalHamming L R r C n X (fAt idx X) = k.1}) ∪
      (⋃ idx : Fin Lfns.length, ⋃ jdx : Fin Lfns.length,
        {X | fAt idx X ∈ Set.Icc a₀ b₀ ∧ fAt jdx X ∈ Set.Icc a₀ b₀ ∧
          fAt idx X < fAt jdx X ∧
          typicalHamming L R r C n X ((fAt idx X + fAt jdx X) / 2) = k.1}) := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, mem_nonemptyLevels_iff]
    constructor
    · rintro ⟨ξ, hξ⟩
      rw [mem_levelSet_iff] at hξ
      rcases hξ with ⟨hξ_Icc, hξ_k⟩
      let S : Finset ℝ := (anchorPointSet L R r C n X).filter (fun p ↦ a₀ ≤ p ∧ p ≤ b₀)
      have ha₀_S : a₀ ∈ S := Finset.mem_filter.mpr ⟨by
        rw [anchorPointSet_def, List.mem_toFinset, anchorPointList_def]; simp [a₀],
        ⟨le_rfl, ha₀_le_b₀⟩⟩
      have hb₀_S : b₀ ∈ S := Finset.mem_filter.mpr ⟨by
        rw [anchorPointSet_def, List.mem_toFinset, anchorPointList_def]; simp [b₀],
        ⟨ha₀_le_b₀, le_rfl⟩⟩
      have hmem_fn : ∀ p ∈ anchorPointSet L R r C n X, ∃ idx : Fin Lfns.length, fAt idx X = p := by
        intro p hp
        rw [anchorPointSet_def, List.mem_toFinset, anchorPointList_eq_map_anchorFns,
          List.mem_map] at hp
        rcases hp with ⟨f, hf, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
        exact ⟨⟨j, hj⟩, rfl⟩
      by_cases hξS : ξ ∈ S
      · obtain ⟨idx, hidx⟩ := hmem_fn ξ (Finset.mem_filter.mp hξS).1
        exact Or.inl ⟨idx, hidx ▸ hξ_Icc, hidx ▸ hξ_k⟩
      · refine Or.inr ?_
        have ha₀_lt : a₀ < ξ := lt_of_le_of_ne hξ_Icc.1 fun h ↦ hξS (h ▸ ha₀_S)
        have hξ_lt_b₀ : ξ < b₀ := lt_of_le_of_ne hξ_Icc.2 fun h ↦ hξS (h.symm ▸ hb₀_S)
        let Slt := S.filter (fun p ↦ p < ξ)
        let Sgt := S.filter (fun p ↦ ξ < p)
        have hSlt : Slt.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨ha₀_S, ha₀_lt⟩⟩
        have hSgt : Sgt.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨hb₀_S, hξ_lt_b₀⟩⟩
        let pL := Slt.max' hSlt
        let pR := Sgt.min' hSgt
        have hpL_mem := Finset.max'_mem Slt hSlt
        have hpR_mem := Finset.min'_mem Sgt hSgt
        have hpL_S : pL ∈ S := (Finset.mem_filter.mp hpL_mem).1
        have hpR_S : pR ∈ S := (Finset.mem_filter.mp hpR_mem).1
        have hpL_lt : pL < ξ := (Finset.mem_filter.mp hpL_mem).2
        have hpR_gt : ξ < pR := (Finset.mem_filter.mp hpR_mem).2
        have hno : ∀ p ∈ anchorPointSet L R r C n X, (p ≤ ξ ↔ p ≤ (pL + pR) / 2) ∧
            (ξ ≤ p ↔ (pL + pR) / 2 ≤ p) := by
          intro p hp
          have hnot : ¬ (pL < p ∧ p < pR) := by
            rintro ⟨hp1, hp2⟩
            have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp,
              ⟨(Finset.mem_filter.mp hpL_S).2.1.trans hp1.le,
                hp2.le.trans (Finset.mem_filter.mp hpR_S).2.2⟩⟩
            rcases lt_trichotomy p ξ with h1 | rfl | h2
            · have := Finset.le_max' Slt p (Finset.mem_filter.mpr ⟨hpS, h1⟩); linarith
            · exact hξS hpS
            · have := Finset.min'_le Sgt p (Finset.mem_filter.mpr ⟨hpS, h2⟩); linarith
          rcases le_or_gt p pL with hle | hgt
          · constructor <;> constructor <;> intro _ <;> linarith
          · have hge : pR ≤ p := by by_contra hlt; exact hnot ⟨hgt, not_le.mp hlt⟩
            constructor <;> constructor <;> intro _ <;> linarith
        have hmid_Icc : (pL + pR) / 2 ∈ Set.Icc a₀ b₀ :=
          ⟨by linarith [(Finset.mem_filter.mp hpL_S).2.1],
            by linarith [(Finset.mem_filter.mp hpR_S).2.2]⟩
        have hmid_k : typicalHamming L R r C n X ((pL + pR) / 2) = k.1 := by
          rw [← hξ_k]
          exact (typicalHamming_eq_on_anchorFree_interval X hξ_Icc hmid_Icc hno).symm
        obtain ⟨idx, hidx⟩ := hmem_fn pL (Finset.mem_filter.mp hpL_S).1
        obtain ⟨jdx, hjdx⟩ := hmem_fn pR (Finset.mem_filter.mp hpR_S).1
        exact ⟨idx, jdx, hidx ▸ (Finset.mem_filter.mp hpL_S).2,
          hjdx ▸ (Finset.mem_filter.mp hpR_S).2, hidx ▸ hjdx ▸ hpL_lt.trans hpR_gt,
          hidx ▸ hjdx ▸ hmid_k⟩
    · rintro (⟨idx, hIcc, hk⟩ | ⟨idx, jdx, h1, h2, _, hk⟩)
      · exact ⟨fAt idx X, mem_levelSet_iff.mpr ⟨hIcc, hk⟩⟩
      · dsimp only [a₀, b₀] at h1 h2
        exact ⟨(fAt idx X + fAt jdx X) / 2, mem_levelSet_iff.mpr
          ⟨⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩, hk⟩⟩
  rw [heq]
  refine (MeasurableSet.iUnion fun idx ↦ ?_).union
    (MeasurableSet.iUnion fun idx ↦ MeasurableSet.iUnion fun jdx ↦ ?_)
  · have hfm := measurable_mem_anchorFns (List.getElem_mem idx.isLt)
    exact (measurableSet_Icc.preimage hfm).inter
      (measurableSet_eq_fun (measurable_typicalHamming_comp L R r C n hfm) measurable_const)
  · have hfm := measurable_mem_anchorFns (List.getElem_mem idx.isLt)
    have hgm := measurable_mem_anchorFns (List.getElem_mem jdx.isLt)
    have hmidm : Measurable fun X : Fin n → ℝ ↦ (fAt idx X + fAt jdx X) / 2 :=
      (hfm.add hgm).div_const 2
    exact (measurableSet_Icc.preimage hfm).inter ((measurableSet_Icc.preimage hgm).inter
      ((measurableSet_lt hfm hgm).inter
        (measurableSet_eq_fun (measurable_typicalHamming_comp L R r C n hmidm) measurable_const)))

private lemma measurable_nonemptyLevels_card {L R r C : ℝ} {n : ℕ} (hR : 0 < R) (hr : 0 < r) :
    Measurable fun X : Fin n → ℝ ↦ (nonemptyLevels L R r C n X).card := by
  classical
  have heq : (fun X : Fin n → ℝ ↦ (nonemptyLevels L R r C n X).card) =
      fun X ↦ ∑ k : Fin (n + 1), if k ∈ nonemptyLevels L R r C n X then (1 : ℕ) else 0 := by
    ext X
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    Measurable.ite (measurableSet_mem_nonemptyLevels hR hr k) measurable_const measurable_const

private lemma measurable_generalSamplerOpCount {L R r C : ℝ} {n : ℕ}
    (hR : 0 < R) (hr : 0 < r) :
    Measurable fun X : Fin n → ℝ ↦ generalSamplerOpCount L R r C n X := by
  have hA := measurable_anchorPointSet_card L R r C n
  have hLvs := measurable_nonemptyLevels_card (L := L) (C := C) (n := n) hR hr
  have hlog2 : Measurable (Nat.log 2) := measurable_from_top
  have hA_log : Measurable fun X : Fin n → ℝ ↦ Nat.log 2 (anchorPointSet L R r C n X).card + 1 :=
    (hlog2.comp hA).add_const 1
  unfold generalSamplerOpCount
  dsimp only
  exact (((((measurable_const.add (hA.mul hA_log)).add
      ((hA.const_mul 2 |>.add_const 1).mul measurable_const)).add
      (hLvs.mul (hA.const_mul 2 |>.add_const 1))).add
      ((((hLvs.const_mul 3).add ((hLvs.const_mul 6).mul hLvs)).add measurable_const).add
        (hLvs.const_mul _))).add measurable_const)

private lemma measurable_privateMedianOpCount {L R r C : ℝ} {n : ℕ} [NeZero n]
    (hR : 0 < R) (hr : 0 < r) :
    Measurable fun X : Fin n → ℝ ↦ (privateMedianOpCount L R r C n X : ℝ) := by
  classical
  have hrep : MeasurableSet (repTypicalSet L R r C n) := by
    rw [← goodSpacingEvent_zero]
    exact measurableSet_goodSpacingEvent L R r C n 0
  have heq : (fun X : Fin n → ℝ ↦ privateMedianOpCount L R r C n X) =
      fun X ↦ sortOpCount n + typicalCheckOpCount (typicalCutoff L r C n) n +
        if X ∈ repTypicalSet L R r C n then restrictedPostMedianOpCount
        else generalSamplerOpCount L R r C n X := by
    ext X
    by_cases hX : X ∈ repTypicalSet L R r C n
    · rw [privateMedianOpCount_eq_on_typical hX]; simp [hX]
    · rw [privateMedianOpCount_eq_of_notMem hX]; simp [hX]
  have hnat : Measurable fun X : Fin n → ℝ ↦ privateMedianOpCount L R r C n X := by
    rw [heq]
    exact measurable_const.add
      (Measurable.ite hrep measurable_const (measurable_generalSamplerOpCount hR hr))
  exact measurable_from_top.comp hnat

end OperationCountMeasurability

/-! ### 4. Asymptotic Inversion Remark and Average-Case Expected Runtime -/

section AverageCaseTimeComplexity

private lemma real_log_le_half (x : ℝ) (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log x = Real.log (x / 2) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
  linarith [Real.log_two_lt_d9]

private lemma div_log_mono_of_exp_one_le {u v : ℝ} (hu : Real.exp 1 ≤ u) (huv : u ≤ v) :
    u / Real.log u ≤ v / Real.log v := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
  have hlu1 : 1 ≤ Real.log u := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hu
  have hlv_pos : 0 < Real.log v :=
    lt_of_lt_of_le zero_lt_one (hlu1.trans (Real.log_le_log hu_pos huv))
  rw [div_le_div_iff₀ (by linarith) hlv_pos]
  have hdiv : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
  have hmul : u * Real.log (v / u) ≤ v - u := by
    have h := mul_le_mul_of_nonneg_left hdiv hu_pos.le
    rwa [mul_sub, mul_div_cancel₀ _ hu_pos.ne', mul_one] at h
  have hlogv : Real.log v = Real.log u + Real.log (v / u) := by
    rw [← Real.log_mul hu_pos.ne' (div_pos hv_pos hu_pos).ne', mul_div_cancel₀ _ hu_pos.ne']
  have hvu : v - u ≤ (v - u) * Real.log u := le_mul_of_one_le_right (sub_nonneg.mpr huv) hlu1
  rw [hlogv]; linarith

/-- Quantitative pointwise log-scaling inversion (`Remark` at `MainAlgorithm.tex:98-101, 737`)
with explicit constants `1 / 2` and `2`: for `2 ≤ a` and `2 ≤ b`,
(1) `b ≤ a / Real.log a → (1 / 2) * b * Real.log b ≤ a`, and
(2) `2 * b * Real.log b ≤ a → b ≤ a / Real.log a`. -/
theorem log_scaling_inversion_pointwise {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (b ≤ a / Real.log a → (1 / 2) * b * Real.log b ≤ a) ∧
      (2 * b * Real.log b ≤ a → b ≤ a / Real.log a) := by
  have hla_pos : 0 < Real.log a := Real.log_pos (by linarith)
  have hlb_pos : 0 < Real.log b := Real.log_pos (by linarith)
  constructor
  · intro h
    have hmul : b * Real.log a ≤ a := (le_div_iff₀ hla_pos).mp h
    rcases le_or_gt b a with hba | hab
    · have hlog_le : Real.log b ≤ Real.log a := Real.log_le_log (by linarith) hba
      have h1 : (1 / 2 : ℝ) * b * Real.log b ≤ b * Real.log b := by nlinarith
      exact h1.trans ((mul_le_mul_of_nonneg_left hlog_le (by linarith)).trans hmul)
    · have hla_lt : Real.log a < 1 := by
        by_contra h1; rw [not_lt] at h1
        have hdiv_le : a / Real.log a ≤ a := div_le_self (by linarith) h1
        linarith
      have ha_lt_exp : a < Real.exp 1 := by
        rw [← Real.exp_log (by linarith : 0 < a)]; exact Real.exp_lt_exp.mpr hla_lt
      have hla_ge : (0.693 : ℝ) < Real.log a := by
        have := Real.log_le_log (by norm_num) ha; linarith [Real.log_two_gt_d9]
      have hb_lt4 : b < 4 := by
        have ha_lt : a < 2.72 := lt_trans ha_lt_exp (by linarith [Real.exp_one_lt_d9])
        have h1 : a / Real.log a < 2.72 / 0.693 := by
          rw [div_lt_div_iff₀ hla_pos (by norm_num)]; nlinarith
        linarith
      have hlog4 : Real.log b ≤ 2 * Real.log 2 := by
        have h1 := Real.log_le_log (by linarith) hb_lt4.le
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow] at h1
        norm_num at h1 ⊢; exact h1
      have hlog_bd : Real.log b ≤ 2 * Real.log a := by
        linarith [Real.log_le_log (by norm_num) ha]
      have h1 : (1 / 2 : ℝ) * b * Real.log b ≤ (1 / 2 : ℝ) * b * (2 * Real.log a) :=
        mul_le_mul_of_nonneg_left hlog_bd (by linarith)
      linarith
  · intro h
    let u : ℝ := 2 * b * Real.log b
    have hlb_ge : (0.693 : ℝ) < Real.log b :=
      lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hb)
    have hu_ge_exp : Real.exp 1 ≤ u := by
      have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h2 : 4 * (0.693 : ℝ) < 2 * b * Real.log b := by nlinarith
      exact le_of_lt (lt_trans h1 (by linarith))
    have hmono := div_log_mono_of_exp_one_le hu_ge_exp h
    have hlog_2lb : Real.log (2 * Real.log b) ≤ Real.log b :=
      Real.log_le_log (by positivity) (by linarith [real_log_le_half b (by linarith)])
    have hlogu_eq : Real.log u = Real.log b + Real.log (2 * Real.log b) := by
      dsimp [u]
      rw [show 2 * b * Real.log b = b * (2 * Real.log b) by ring,
        Real.log_mul (by linarith) (by positivity)]
    have hlogu_pos : 0 < Real.log u := by
      have : 1 ≤ Real.log u := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hu_ge_exp
      linarith
    have hbu : b ≤ u / Real.log u := by
      rw [le_div_iff₀ hlogu_pos]
      have : b * Real.log u ≤ b * (2 * Real.log b) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith [show b * (2 * Real.log b) = u by dsimp [u]; ring]
    exact hbu.trans hmono

/-- Asymptotic equivalence (`Remark` at `MainAlgorithm.tex:98-101` & `MainAlgorithm.tex:737`) for
two diverging sequences `A, B : ℕ → ℝ`:
`(∃ c > 0, ∀ᶠ n in atTop, c * B n ≤ A n / Real.log (A n)) ↔
 (∃ c' > 0, ∀ᶠ n in atTop, c' * B n * Real.log (B n) ≤ A n)`. -/
theorem log_scaling_inversion_equiv {A B : ℕ → ℝ}
    (hA : Tendsto A atTop atTop) (hB : Tendsto B atTop atTop) :
    (∃ c > (0 : ℝ), ∀ᶠ n in atTop, c * B n ≤ A n / Real.log (A n)) ↔
      (∃ c' > (0 : ℝ), ∀ᶠ n in atTop, c' * B n * Real.log (B n) ≤ A n) := by
  constructor
  · rintro ⟨c, hc, hAB⟩
    refine ⟨c / 4, by positivity, ?_⟩
    filter_upwards [hAB, hA.eventually_ge_atTop 2,
      hB.eventually_ge_atTop (max (2 / c) (1 / c ^ 2))] with n hn ha2 hb_ge
    have hcB_ge2 : 2 ≤ c * B n := by
      have h1 : 2 / c ≤ B n := (le_max_left _ _).trans hb_ge
      rwa [div_le_iff₀ hc, mul_comm] at h1
    have hpt := (log_scaling_inversion_pointwise ha2 hcB_ge2).1 hn
    have hB1 : 1 / c ^ 2 ≤ B n := (le_max_right _ _).trans hb_ge
    have hB_pos : 0 < B n := lt_of_lt_of_le (by positivity) hB1
    have hsqrt_le : Real.sqrt (B n) ≤ c * B n := by
      have hsq : B n ≤ (c * B n) ^ 2 := by
        have hmul : 1 ≤ c ^ 2 * B n := (div_le_iff₀' (sq_pos_of_pos hc)).mp hB1
        calc B n = B n * 1 := (mul_one _).symm
          _ ≤ B n * (c ^ 2 * B n) := mul_le_mul_of_nonneg_left hmul hB_pos.le
          _ = (c * B n) ^ 2 := by ring
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have hlog_sqrt : (1 / 2 : ℝ) * Real.log (B n) ≤ Real.log (c * B n) := by
      have h1 := Real.log_le_log (Real.sqrt_pos.mpr hB_pos) hsqrt_le
      rw [Real.log_sqrt hB_pos.le] at h1; linarith
    have h2 : (c / 4) * B n * Real.log (B n) ≤ (1 / 2) * (c * B n) * Real.log (c * B n) := by
      have := mul_le_mul_of_nonneg_left hlog_sqrt (by positivity : 0 ≤ (1 / 2) * (c * B n))
      linarith [show (1 / 2 : ℝ) * (c * B n) * ((1 / 2 : ℝ) * Real.log (B n)) =
        (c / 4) * B n * Real.log (B n) by ring]
    exact h2.trans hpt
  · rintro ⟨c', hc', hBA⟩
    refine ⟨c' / 2, by positivity, ?_⟩
    filter_upwards [hBA, hA.eventually_ge_atTop 2,
      hB.eventually_ge_atTop (max 4 (max (c' ^ 2) (2 * Real.exp 1 / c')))] with n hn ha2 hb_ge
    have hb4 : 4 ≤ B n := (le_max_left _ _).trans hb_ge
    have hbc2 : c' ^ 2 ≤ B n := ((le_max_left _ _).trans (le_max_right _ _)).trans hb_ge
    have hbe : 2 * Real.exp 1 / c' ≤ B n :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hb_ge
    have hB_pos : 0 < B n := by linarith
    have hlogB_gt1 : 1 < Real.log (B n) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_three (by linarith))
    have hlogB_pos : 0 < Real.log (B n) := by linarith
    let u : ℝ := c' * B n * Real.log (B n)
    have hu_ge_exp : Real.exp 1 ≤ u := by
      have h1 : 2 * Real.exp 1 ≤ c' * B n := (div_le_iff₀' hc').mp hbe
      have h2 := mul_le_mul h1 hlogB_gt1.le zero_le_one (by positivity)
      dsimp [u]; linarith [Real.exp_pos 1]
    have hmono := div_log_mono_of_exp_one_le hu_ge_exp hn
    have hlog_c' : Real.log c' ≤ (1 / 2 : ℝ) * Real.log (B n) := by
      have h1 := Real.log_le_log (sq_pos_of_pos hc') hbc2
      rw [Real.log_pow] at h1; norm_num at h1; linarith
    have hlog_logB : Real.log (Real.log (B n)) ≤ (1 / 2 : ℝ) * Real.log (B n) := by
      linarith [real_log_le_half (Real.log (B n)) hlogB_pos]
    have hlogu_eq : Real.log u = Real.log c' + Real.log (B n) + Real.log (Real.log (B n)) := by
      dsimp [u]; rw [Real.log_mul (mul_ne_zero hc'.ne' hB_pos.ne') hlogB_pos.ne',
        Real.log_mul hc'.ne' hB_pos.ne']
    have hlogu_pos : 0 < Real.log u := by
      have : 1 ≤ Real.log u := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hu_ge_exp
      linarith
    have hle_u : (c' / 2) * B n ≤ u / Real.log u := by
      rw [le_div_iff₀ hlogu_pos]
      have := mul_le_mul_of_nonneg_left (by linarith : Real.log u ≤ 2 * Real.log (B n))
        (by positivity : 0 ≤ (c' / 2) * B n)
      linarith [show (c' / 2) * B n * (2 * Real.log (B n)) = u by dsimp [u]; ring]
    exact hle_u.trans hmono

/-- General atypical-event tail cost bound under `C = C₀ * Real.log n`: for any exponent
`M : ℕ`, any `C₀ ≥ max 10 (4 * (M + 1))`, and any `D₀ ≥ 128 * M ^ 2 + 8 * M + 4`, whenever
`n ≥ D₀ * Real.log (1 / (L * r)) / (L ^ 2 * r ^ 2)`, the complement probability weighted by
`C_wc * n ^ M` is at most `6 * C_wc`. -/
theorem prob_compl_repTypicalSet_mul_pow_le {M : ℕ} {C_wc C₀ D₀ L R r : ℝ}
    {μ : Measure ℝ} {n : ℕ} [NeZero n]
    (hμ : IsAdmissibleDist L R r μ) (hC_wc : 0 ≤ C_wc)
    (hC₀ : max 10 (4 * ((M : ℝ) + 1)) ≤ C₀)
    (hD₀ : 128 * (M : ℝ) ^ 2 + 8 * (M : ℝ) + 4 ≤ D₀)
    (hn : D₀ * Real.log (1 / (L * r)) / (L ^ 2 * r ^ 2) ≤ (n : ℝ)) :
    (Measure.pi fun _ : Fin n ↦ μ).real
        {X : Fin n → ℝ | X ∉ repTypicalSet L R r (C₀ * Real.log (n : ℝ)) n} *
        (C_wc * (n : ℝ) ^ M) ≤
      6 * C_wc := by
  have _ : IsProbabilityMeasure μ := hμ.prob
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have _ : IsProbabilityMeasure P := inferInstance
  let δ : ℝ := L * r
  have hδ_pos : 0 < δ := mul_pos hμ.L_pos hμ.r_pos
  have h1δ_ge2 : 2 ≤ 1 / δ := (le_div_iff₀ hδ_pos).mpr (by linarith [hμ.Lr_le])
  have hlog_δ : (1 / 2 : ℝ) < Real.log (1 / δ) := by
    have := Real.log_le_log (by norm_num) h1δ_ge2; linarith [Real.log_two_gt_d9]
  have hδ_sq_le : δ ^ 2 ≤ 1 / 4 := by nlinarith [hμ.Lr_le]
  have hD₀_ge4 : 4 ≤ D₀ := by
    have : 0 ≤ 128 * (M : ℝ) ^ 2 + 8 * (M : ℝ) := by positivity
    linarith
  have hδ_sq_eq : L ^ 2 * r ^ 2 = δ ^ 2 := by dsimp [δ]; ring
  have hxn : D₀ * Real.log (1 / δ) ≤ (n : ℝ) * δ ^ 2 := by
    rw [hδ_sq_eq] at hn; exact (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp hn
  have hn_ge8 : (8 : ℝ) ≤ (n : ℝ) := by
    have h1 : 4 * (1 / 2 : ℝ) ≤ D₀ * Real.log (1 / δ) :=
      mul_le_mul hD₀_ge4 hlog_δ.le (by norm_num) (by linarith)
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_three (by linarith))
  let C_n : ℝ := C₀ * Real.log (n : ℝ)
  have hC_ge4 : 4 ≤ C_n := by
    have h10 : 10 ≤ C₀ := (le_max_left _ _).trans hC₀
    dsimp [C_n]; nlinarith
  have hprob := prob_repTypicalSet_ge (L := L) (R := R) (r := r) (C := C_n) (n := n) hμ hC_ge4
  have hmeas : MeasurableSet (repTypicalSet L R r C_n n) := by
    rw [← goodSpacingEvent_zero]; exact measurableSet_goodSpacingEvent L R r C_n n 0
  have hcompl_eq : P.real {X : Fin n → ℝ | X ∉ repTypicalSet L R r C_n n} =
      1 - P.real (repTypicalSet L R r C_n n) := by
    rw [← probReal_compl_eq_one_sub hmeas]; rfl
  have htail_le : P.real {X : Fin n → ℝ | X ∉ repTypicalSet L R r C_n n} ≤
      2 * Real.exp (-((n : ℝ) * L ^ 2 * r ^ 2 / 2)) +
        4 * Real.exp (-((C_n - 1) ^ 2 / (2 * C_n))) := by linarith
  have hn_pow_eq : (n : ℝ) ^ M = Real.exp ((M : ℝ) * Real.log (n : ℝ)) := by
    conv_lhs => rw [← Real.exp_log hn_pos]
    rw [← Real.exp_nat_mul]
  have hterm_C : Real.exp (-((C_n - 1) ^ 2 / (2 * C_n))) * (n : ℝ) ^ M ≤ 1 := by
    have hC4 : C_n / 4 ≤ (C_n - 1) ^ 2 / (2 * C_n) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    have hMC : (M : ℝ) * Real.log (n : ℝ) ≤ C_n / 4 := by
      have h1 : (M : ℝ) ≤ C₀ / 4 := by linarith [(le_max_right _ _).trans hC₀]
      have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Real.log (n : ℝ))
      dsimp [C_n]; linarith
    rw [hn_pow_eq, ← Real.exp_add, Real.exp_le_one_iff]; linarith
  have hterm_n : Real.exp (-((n : ℝ) * L ^ 2 * r ^ 2 / 2)) * (n : ℝ) ^ M ≤ 1 := by
    let x : ℝ := (n : ℝ) * δ ^ 2
    have hx_pos : 0 < x := mul_pos hn_pos (sq_pos_of_pos hδ_pos)
    have hlog_n_eq : Real.log (n : ℝ) = Real.log x + 2 * Real.log (1 / δ) := by
      have hn_eq : (n : ℝ) = x * (1 / δ) ^ 2 := by
        dsimp [x, δ]; field_simp [hμ.L_pos.ne', hμ.r_pos.ne']
      rw [hn_eq, Real.log_mul hx_pos.ne' (by positivity), Real.log_pow]; push_cast; ring
    have hlogx_le : Real.log x ≤ 2 * Real.sqrt x := by
      calc Real.log x = 2 * Real.log (Real.sqrt x) := by
            conv_lhs => rw [← Real.sq_sqrt hx_pos.le, Real.log_pow]; norm_num
        _ ≤ 2 * (Real.sqrt x - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos))
              (by norm_num)
        _ ≤ 2 * Real.sqrt x := by linarith
    have hx_M2 : 64 * (M : ℝ) ^ 2 ≤ x := by
      have h1 : 128 * (M : ℝ) ^ 2 ≤ D₀ := by
        have : 0 ≤ 8 * (M : ℝ) + 4 := by positivity
        linarith
      have h2 : (128 * (M : ℝ) ^ 2) * (1 / 2) ≤ D₀ * Real.log (1 / δ) :=
        mul_le_mul h1 hlog_δ.le (by norm_num) (by positivity)
      exact h2.trans' (by linarith) |>.trans hxn
    have h8M_sqrt : 8 * (M : ℝ) ≤ Real.sqrt x :=
      Real.le_sqrt_of_sq_le (by linarith [show (8 * (M : ℝ)) ^ 2 = 64 * (M : ℝ) ^ 2 by ring])
    have hM_logx : (M : ℝ) * Real.log x ≤ x / 4 := by
      have h1 : (M : ℝ) * Real.log x ≤ 2 * (M : ℝ) * Real.sqrt x := by
        nlinarith [mul_le_mul_of_nonneg_left hlogx_le (Nat.cast_nonneg M)]
      have h2 : 8 * (M : ℝ) * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_right h8M_sqrt (Real.sqrt_nonneg x)
      rw [Real.mul_self_sqrt hx_pos.le] at h2; linarith
    have hM_logδ : 2 * (M : ℝ) * Real.log (1 / δ) ≤ x / 4 := by
      have h1 : 8 * (M : ℝ) ≤ D₀ := by
        have : 0 ≤ 128 * (M : ℝ) ^ 2 + 4 := by positivity
        linarith
      have h2 : 8 * (M : ℝ) * Real.log (1 / δ) ≤ D₀ * Real.log (1 / δ) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      linarith
    have hM_logn : (M : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * L ^ 2 * r ^ 2 / 2 := by
      rw [hlog_n_eq]
      have hx_eq : x = (n : ℝ) * L ^ 2 * r ^ 2 := by dsimp [x, δ]; ring
      linarith [show (M : ℝ) * (Real.log x + 2 * Real.log (1 / δ)) =
        (M : ℝ) * Real.log x + 2 * (M : ℝ) * Real.log (1 / δ) by ring]
    rw [hn_pow_eq, ← Real.exp_add, Real.exp_le_one_iff]; linarith
  have hmul := mul_le_mul_of_nonneg_right htail_le (by positivity : 0 ≤ C_wc * (n : ℝ) ^ M)
  have hexpand : (2 * Real.exp (-((n : ℝ) * L ^ 2 * r ^ 2 / 2)) +
      4 * Real.exp (-((C_n - 1) ^ 2 / (2 * C_n)))) * (C_wc * (n : ℝ) ^ M) =
      C_wc * (2 * (Real.exp (-((n : ℝ) * L ^ 2 * r ^ 2 / 2)) * (n : ℝ) ^ M) +
        4 * (Real.exp (-((C_n - 1) ^ 2 / (2 * C_n))) * (n : ℝ) ^ M)) := by ring
  have hbd : C_wc * (2 * (Real.exp (-((n : ℝ) * L ^ 2 * r ^ 2 / 2)) * (n : ℝ) ^ M) +
      4 * (Real.exp (-((C_n - 1) ^ 2 / (2 * C_n))) * (n : ℝ) ^ M)) ≤ C_wc * (2 * 1 + 4 * 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hC_wc
  linarith

/-- Average-case `O(n log n)` expected runtime and `thm:upp_gen` part (ii) (`MainAlgorithm.tex`,
lines `87-95, 742-779`) under the repaired `1 / (L ^ 2 * r ^ 2)` threshold: taking `C₀ = 56`,
`D₀ = 2084`, and `C = C₀ * Real.log n`, whenever
`n ≥ D₀ * Real.log (1 / (L * r)) / (L ^ 2 * r ^ 2)`, `privateMedianOpCount` is integrable under
`μ^{⊗ n}` with expectation at most `2579 * n * (Real.log n + 1)`, while `privateMedianAlg` remains
pure `ε`-DP and achieves `estRisk ≤ β` under `cor_upper_bound_explicit`. -/
theorem average_case_time_complexity :
    ∃ C₀ ≥ (10 : ℝ), ∃ D₀ > (0 : ℝ), ∃ C_fast > (0 : ℝ), ∃ K_acc > (0 : ℝ),
      ∀ {L R r : ℝ} {n : ℕ} [NeZero n] {μ : Measure ℝ},
        IsAdmissibleDist L R r μ →
        D₀ * Real.log (1 / (L * r)) / (L ^ 2 * r ^ 2) ≤ (n : ℝ) →
        let C_n : ℝ := C₀ * Real.log (n : ℝ)
        let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
        (3 ≤ n ∧ 10 ≤ C_n) ∧
          Integrable (fun X : Fin n → ℝ ↦ (privateMedianOpCount L R r C_n n X : ℝ)) P ∧
          P.real {X : Fin n → ℝ | X ∉ repTypicalSet L R r C_n n} *
            (427 * (n : ℝ) ^ 4) ≤ 2562 ∧
          ∫ X : Fin n → ℝ, (privateMedianOpCount L R r C_n n X : ℝ) ∂P ≤
            C_fast * (n : ℝ) * (Real.log (n : ℝ) + 1) ∧
          (∀ {ε : ℝ}, 0 ≤ ε → IsPureDPAlg (privateMedianAlg L R r C_n ε n) ε) ∧
          (∀ {ε α β : ℝ}, 0 < ε → ε ≤ 1 → 0 < α → α < r → 0 < β → β < 1 →
            let B : ℝ := Real.log (2 / β) / (L ^ 2 * α ^ 2) +
              Real.log (2 / β) / (ε * L * α) + Real.log (R / α + 1) / (ε * L * r)
            K_acc * (C₀ * B) * (Real.log (C₀ * B)) ^ 2 ≤ (n : ℝ) →
            estRisk μ (privateMedianAlg L R r C_n ε n) α ≤ β) := by
  obtain ⟨K_acc, hK_acc, hcor⟩ := cor_upper_bound_explicit
  refine ⟨56, by norm_num, 2084, by norm_num, 2579, by norm_num, K_acc, hK_acc, ?_⟩
  intro L R r n _ μ hμ hn C_n P
  have _ : IsProbabilityMeasure μ := hμ.prob
  have _ : IsProbabilityMeasure P := inferInstance
  have hL_pos : 0 < L := hμ.L_pos
  have hr_pos : 0 < r := hμ.r_pos
  have hδ_pos : 0 < L * r := mul_pos hL_pos hr_pos
  have h1δ_ge2 : 2 ≤ 1 / (L * r) := (le_div_iff₀ hδ_pos).mpr (by linarith [hμ.Lr_le])
  have hlog_δ : (1 / 2 : ℝ) < Real.log (1 / (L * r)) := by
    have := Real.log_le_log (by norm_num) h1δ_ge2; linarith [Real.log_two_gt_d9]
  have hn_ge8 : (8 : ℝ) ≤ (n : ℝ) := by
    have hL2r2 : L ^ 2 * r ^ 2 ≤ 1 / 4 := by
      have : (L * r) ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [hμ.Lr_le]
      linarith [show L ^ 2 * r ^ 2 = (L * r) ^ 2 by ring]
    have h1 : (2 : ℝ) ≤ 2084 * Real.log (1 / (L * r)) := by linarith
    have h2 : (8 : ℝ) ≤ 2084 * Real.log (1 / (L * r)) / (L ^ 2 * r ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hn3 : 3 ≤ n := by exact_mod_cast (by linarith : (3 : ℝ) ≤ (n : ℝ))
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le Real.exp_one_lt_three (by linarith))
  have hCn10 : 10 ≤ C_n := by dsimp [C_n]; nlinarith
  have hCn_half : 1 / 2 < C_n := by linarith
  have htail := prob_compl_repTypicalSet_mul_pow_le (M := 4) (C_wc := 427) (C₀ := 56)
    (D₀ := 2084) hμ (by norm_num) (by norm_num) (by norm_num) hn
  have htail_val : P.real {X : Fin n → ℝ | X ∉ repTypicalSet L R r C_n n} *
      (427 * (n : ℝ) ^ 4) ≤ 2562 := by linarith
  have hT_meas := measurable_privateMedianOpCount (L := L) (C := C_n) (n := n) hμ.R_pos hr_pos
  have hT_wc : ∀ X : Fin n → ℝ,
      (privateMedianOpCount L R r C_n n X : ℝ) ≤ 427 * (n : ℝ) ^ 4 := fun X ↦ by
    exact_mod_cast privateMedianOpCount_le_worstCase_nat (L := L) (R := R) (r := r) (C := C_n)
      hμ.Lr_le hCn_half X
  have hT_int : Integrable (fun X : Fin n → ℝ ↦ (privateMedianOpCount L R r C_n n X : ℝ)) P := by
    refine Integrable.of_bound hT_meas.aestronglyMeasurable (427 * (n : ℝ) ^ 4)
      (ae_of_all P fun X ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact hT_wc X
  have hHc_meas : MeasurableSet {X : Fin n → ℝ | X ∉ repTypicalSet L R r C_n n} := by
    have hH : MeasurableSet (repTypicalSet L R r C_n n) := by
      rw [← goodSpacingEvent_zero]; exact measurableSet_goodSpacingEvent L R r C_n n 0
    exact hH.compl
  let Hc : Set (Fin n → ℝ) := {X : Fin n → ℝ | X ∉ repTypicalSet L R r C_n n}
  let f_ub : (Fin n → ℝ) → ℝ :=
    fun X ↦ 17 * (n : ℝ) * (Real.log (n : ℝ) + 1) + Hc.indicator (fun _ ↦ 427 * (n : ℝ) ^ 4) X
  have hf_int : Integrable f_ub P :=
    ((integrable_const _).add ((integrable_indicator_iff hHc_meas).mpr
      (integrableOn_const (hs := measure_ne_top P Hc)))).congr
      (ae_of_all P fun X ↦ Pi.add_apply _ _ X)
  have hpw : ∀ X : Fin n → ℝ, (privateMedianOpCount L R r C_n n X : ℝ) ≤ f_ub X := fun X ↦ by
    dsimp [f_ub]
    by_cases hX : X ∈ repTypicalSet L R r C_n n
    · have hnot : X ∉ Hc := fun h ↦ h hX
      rw [Set.indicator_of_notMem hnot, add_zero]
      exact privateMedianOpCount_le_on_typical hμ.Lr_le hCn_half hX
    · have hmem : X ∈ Hc := hX
      rw [Set.indicator_of_mem hmem]
      have hfast_nn : 0 ≤ 17 * (n : ℝ) * (Real.log (n : ℝ) + 1) := by positivity
      linarith [hT_wc X]
  have hf_eval : ∫ X : Fin n → ℝ, f_ub X ∂P =
      17 * (n : ℝ) * (Real.log (n : ℝ) + 1) + P.real Hc * (427 * (n : ℝ) ^ 4) := by
    dsimp [f_ub]
    rw [integral_add (integrable_const _) ((integrable_indicator_iff hHc_meas).mpr
        (integrableOn_const (hs := measure_ne_top P Hc))),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_indicator hHc_meas, setIntegral_const, smul_eq_mul]
  have hint_le : ∫ X : Fin n → ℝ, (privateMedianOpCount L R r C_n n X : ℝ) ∂P ≤
      2579 * (n : ℝ) * (Real.log (n : ℝ) + 1) := by
    have h1 := integral_mono hT_int hf_int hpw
    rw [hf_eval] at h1
    have hnlog_ge : 1 ≤ (n : ℝ) * (Real.log (n : ℝ) + 1) := by nlinarith
    linarith
  refine ⟨⟨hn3, hCn10⟩, hT_int, htail_val, hint_le, ?_, ?_⟩
  · intro ε hε
    exact privateMedianAlg_isPureDPAlg hμ.L_pos hμ.R_pos hμ.r_pos hμ.Lr_le hCn_half hε
  · intro ε α β hε0 hε1 hα0 hαr hβ0 hβ1 B hB
    rw [privateMedianAlg_eq_explicitExtendedMech hμ.L_pos hμ.r_pos hμ.Lr_le hCn_half hε0.le]
    exact hcor (by norm_num) hμ.L_pos hμ.R_pos hμ.r_pos hμ.Lr_le hε0 hε1 hα0 hαr hβ0 hβ1 hB μ hμ

end AverageCaseTimeComplexity

end Papers.arxiv_2011_06202
