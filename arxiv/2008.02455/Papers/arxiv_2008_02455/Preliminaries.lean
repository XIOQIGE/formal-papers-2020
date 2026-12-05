module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanyang Wang, "Exact Convergence Analysis of the Independent Metropolis-Hastings Algorithms",
arXiv:2008.02455 (v6), https://arxiv.org/abs/2008.02455. Original paper copyright (c) 2020–2021
Guanyang Wang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Support
public import PaperLib.Probability.MarkovChain.FiniteMixing

/-!
# Preliminaries: Ergodicity, Maximal Variation Distance, and Convergence Rates

This module formalizes the foundational Markov-chain convergence notions from Sections 2–3 of
Guanyang Wang, *Exact Convergence Analysis of the Independent Metropolis-Hastings Algorithms*
(`arXiv:2008.02455v6`), under standard Lean axioms.

## Main declarations

- **Uniform and geometric ergodicity**: `Papers.arxiv_2008_02455.IsUniformlyErgodic`,
  `Papers.arxiv_2008_02455.IsGeometricallyErgodic`,
  `Papers.arxiv_2008_02455.IsUniformlyErgodic.isGeometricallyErgodic`,
  `Papers.arxiv_2008_02455.IsGeometricallyErgodic.isUniformlyErgodic_of_finite`,
  `Papers.arxiv_2008_02455.IsUniformlyErgodic.tendsto_probTvDist`.
- **Maximal variation distance**: `Papers.arxiv_2008_02455.maxVarDistOn`,
  `Papers.arxiv_2008_02455.maxVarDist`, `Papers.arxiv_2008_02455.maxVarDist_nonneg`,
  `Papers.arxiv_2008_02455.maxVarDist_le_one`, `Papers.arxiv_2008_02455.probTvDist_le_maxVarDist`,
  `Papers.arxiv_2008_02455.maxVarDist_le_iff`,
  `Papers.arxiv_2008_02455.isUniformlyErgodic_iff_maxVarDist`,
  `Papers.arxiv_2008_02455.IsUniformlyErgodic.tendsto_maxVarDist`.
- **Pointwise convergence rates**: `Papers.arxiv_2008_02455.convRateLower`,
  `Papers.arxiv_2008_02455.convRateUpper`, `Papers.arxiv_2008_02455.HasConvRate`,
  `Papers.arxiv_2008_02455.convRateLower_nonneg`, `Papers.arxiv_2008_02455.convRateUpper_le_one`,
  `Papers.arxiv_2008_02455.convRateLower_le_convRateUpper`,
  `Papers.arxiv_2008_02455.convRateUpper_le_of_eventually_le`,
  `Papers.arxiv_2008_02455.le_convRateLower_of_eventually_le`,
  `Papers.arxiv_2008_02455.hasConvRate_of_eventually_le_of_le`.

## Source correspondence

In `imh.tex` (`arXiv:2008.02455v6`):
- Definition 1 (`\label{def:uniform ergodic}`): `IsUniformlyErgodic`, `isUniformlyErgodic_def`,
  `isUniformlyErgodic_iff`, `isUniformlyErgodic_iff_maxVarDist`.
- Definition 2 (`\label{def:geometrically ergodic}`): `IsGeometricallyErgodic`,
  `isGeometricallyErgodic_def`, `isGeometricallyErgodic_iff`,
  `IsUniformlyErgodic.isGeometricallyErgodic`,
  `IsGeometricallyErgodic.isUniformlyErgodic_of_finite`.
- Definition 3 (`\label{def:total_variation_kernel}`): `maxVarDistOn`, `maxVarDist`,
  `maxVarDist_def`, `maxVarDist_nonneg`, `maxVarDist_le_one`, `probTvDist_le_maxVarDist`,
  `maxVarDist_le_iff`.
- Definition 4 (`\label{def:convergence rate}`): `convRateLower`, `convRateUpper`, `HasConvRate`,
  and asymptotic rate extraction theorems.
-/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2008_02455

open ProbabilityTheory

/-! ### 1. Uniform ergodicity, geometric ergodicity, and maximal variation distance -/

section ErgodicityAndMaxVarDist

variable {E : Type*} [MeasurableSpace E]

/-- A Markov transition kernel `P` on `E` is *uniformly ergodic* with respect to `π` if there
exist constants `C > 0` and `r ∈ (0, 1)` such that
`probTvDist ((P ^ n) x) π ≤ C * r ^ n` for all `n : ℕ` and all `x : E`. -/
def IsUniformlyErgodic (P : Kernel E E) (π : Measure E) : Prop :=
  ∃ C > (0 : ℝ), ∃ r ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (n : ℕ) (x : E), probTvDist ((P ^ n) x) π ≤ C * r ^ n

/-- Definitional unfolding of `Papers.arxiv_2008_02455.IsUniformlyErgodic`. -/
theorem isUniformlyErgodic_def (P : Kernel E E) (π : Measure E) :
    IsUniformlyErgodic P π =
      (∃ C > (0 : ℝ), ∃ r ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (n : ℕ) (x : E), probTvDist ((P ^ n) x) π ≤ C * r ^ n) :=
  rfl

/-- Characterization of `Papers.arxiv_2008_02455.IsUniformlyErgodic`. -/
@[simp, grind =]
theorem isUniformlyErgodic_iff {P : Kernel E E} {π : Measure E} :
    IsUniformlyErgodic P π ↔
      ∃ C > (0 : ℝ), ∃ r ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (n : ℕ) (x : E), probTvDist ((P ^ n) x) π ≤ C * r ^ n :=
  Iff.rfl

/-- A Markov transition kernel `P` on `E` is *geometrically ergodic* with respect to `π` if
there exists `r ∈ (0, 1)` such that for `π`-almost every `x : E`, there exists `C > 0`
satisfying `probTvDist ((P ^ n) x) π ≤ C * r ^ n` for all `n : ℕ`. -/
def IsGeometricallyErgodic (P : Kernel E E) (π : Measure E) : Prop :=
  ∃ r ∈ Set.Ioo (0 : ℝ) 1,
    ∀ᵐ x ∂π, ∃ C > (0 : ℝ), ∀ n : ℕ, probTvDist ((P ^ n) x) π ≤ C * r ^ n

/-- Definitional unfolding of `Papers.arxiv_2008_02455.IsGeometricallyErgodic`. -/
theorem isGeometricallyErgodic_def (P : Kernel E E) (π : Measure E) :
    IsGeometricallyErgodic P π =
      (∃ r ∈ Set.Ioo (0 : ℝ) 1,
        ∀ᵐ x ∂π, ∃ C > (0 : ℝ), ∀ n : ℕ, probTvDist ((P ^ n) x) π ≤ C * r ^ n) :=
  rfl

/-- Characterization of `Papers.arxiv_2008_02455.IsGeometricallyErgodic`. -/
@[simp, grind =]
theorem isGeometricallyErgodic_iff {P : Kernel E E} {π : Measure E} :
    IsGeometricallyErgodic P π ↔
      ∃ r ∈ Set.Ioo (0 : ℝ) 1,
        ∀ᵐ x ∂π, ∃ C > (0 : ℝ), ∀ n : ℕ, probTvDist ((P ^ n) x) π ≤ C * r ^ n :=
  Iff.rfl

/-- Every uniformly ergodic kernel is geometrically ergodic. -/
theorem IsUniformlyErgodic.isGeometricallyErgodic {P : Kernel E E} {π : Measure E}
    (h : IsUniformlyErgodic P π) : IsGeometricallyErgodic P π := by
  obtain ⟨C, hC, r, hr, hbound⟩ := h
  exact ⟨r, hr, Eventually.of_forall fun x ↦ ⟨C, hC, fun n ↦ hbound n x⟩⟩

/-- On a finite state space with positive `π`-mass at every state, geometric ergodicity implies
uniform ergodicity. -/
theorem IsGeometricallyErgodic.isUniformlyErgodic_of_finite [Finite E]
    {P : Kernel E E} {π : Measure E}
    (h : IsGeometricallyErgodic P π) (hπ : ∀ x : E, π {x} ≠ 0) :
    IsUniformlyErgodic P π := by
  have _ : Fintype E := Fintype.ofFinite E
  obtain ⟨r, hr, hae⟩ := h
  have hpt : ∀ x : E, ∃ C > (0 : ℝ), ∀ n : ℕ, probTvDist ((P ^ n) x) π ≤ C * r ^ n := by
    intro x
    by_contra hnot
    have hnull : π {y | ¬ ∃ C > (0 : ℝ), ∀ n : ℕ, probTvDist ((P ^ n) y) π ≤ C * r ^ n} = 0 :=
      ae_iff.mp hae
    have hle : π {x} ≤
        π {y | ¬ ∃ C > (0 : ℝ), ∀ n : ℕ, probTvDist ((P ^ n) y) π ≤ C * r ^ n} :=
      measure_mono (Set.singleton_subset_iff.mpr hnot)
    exact hπ x (le_antisymm (hle.trans_eq hnull) bot_le)
  choose C hC_pos hC_bound using hpt
  refine ⟨1 + ∑ y : E, C y,
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun y _ ↦ (hC_pos y).le),
    r, hr, fun n x ↦ ?_⟩
  have hle_sum : C x ≤ 1 + ∑ y : E, C y :=
    (single_le_sum (fun y _ ↦ (hC_pos y).le) (mem_univ x)).trans (le_add_of_nonneg_left zero_le_one)
  exact (hC_bound x n).trans (mul_le_mul_of_nonneg_right hle_sum (pow_nonneg hr.1.le n))

/-- Uniform ergodicity implies pointwise total-variation convergence to `π` at every initial
state. -/
theorem IsUniformlyErgodic.tendsto_probTvDist {P : Kernel E E} {π : Measure E}
    (h : IsUniformlyErgodic P π) (x : E) :
    Tendsto (fun n : ℕ ↦ probTvDist ((P ^ n) x) π) atTop (𝓝 0) := by
  obtain ⟨C, _, r, hr, hbound⟩ := h
  have hlim : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ probTvDist_nonneg _ _) (fun n ↦ hbound n x)

/-- The *maximal variation distance* at step `n` over an initialization subset `S ⊆ E`, defined as
`⨆ x : S, probTvDist ((P ^ n) x.1) π`. -/
noncomputable def maxVarDistOn (P : Kernel E E) (π : Measure E) (S : Set E) (n : ℕ) : ℝ :=
  ⨆ x : S, probTvDist ((P ^ n) x.1) π

/-- Definitional unfolding of `Papers.arxiv_2008_02455.maxVarDistOn`. -/
theorem maxVarDistOn_def (P : Kernel E E) (π : Measure E) (S : Set E) (n : ℕ) :
    maxVarDistOn P π S n = ⨆ x : S, probTvDist ((P ^ n) x.1) π :=
  rfl

/-- Maximal variation distance over any subset `S` is nonnegative. -/
theorem maxVarDistOn_nonneg (P : Kernel E E) (π : Measure E) (S : Set E) (n : ℕ) :
    0 ≤ maxVarDistOn P π S n :=
  Real.iSup_nonneg fun _ ↦ probTvDist_nonneg _ _

private lemma bddAbove_range_probTvDist_on (P : Kernel E E) [IsMarkovKernel P]
    (π : Measure E) [IsProbabilityMeasure π] (S : Set E) (n : ℕ) :
    BddAbove (Set.range fun x : S ↦ probTvDist ((P ^ n) x.1) π) :=
  ⟨1, by rintro _ ⟨_, rfl⟩; exact probTvDist_le_one _ _⟩

/-- For a Markov kernel and a probability measure `π`, `maxVarDistOn P π S n ≤ 1`. -/
theorem maxVarDistOn_le_one (P : Kernel E E) [IsMarkovKernel P] (π : Measure E)
    [IsProbabilityMeasure π] (S : Set E) (n : ℕ) :
    maxVarDistOn P π S n ≤ 1 :=
  Real.iSup_le (fun _ ↦ probTvDist_le_one _ _) zero_le_one

/-- Pointwise total-variation distance at any initial state `x ∈ S` is bounded above by
`maxVarDistOn P π S n`. -/
theorem probTvDist_le_maxVarDistOn {P : Kernel E E} [IsMarkovKernel P] {π : Measure E}
    [IsProbabilityMeasure π] {S : Set E} (n : ℕ) {x : E} (hx : x ∈ S) :
    probTvDist ((P ^ n) x) π ≤ maxVarDistOn P π S n :=
  le_ciSup (bddAbove_range_probTvDist_on P π S n) ⟨x, hx⟩

/-- Characterization of upper bounds `maxVarDistOn P π S n ≤ c` for `0 ≤ c`. -/
theorem maxVarDistOn_le_iff {P : Kernel E E} [IsMarkovKernel P] {π : Measure E}
    [IsProbabilityMeasure π] {S : Set E} {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    maxVarDistOn P π S n ≤ c ↔ ∀ x ∈ S, probTvDist ((P ^ n) x) π ≤ c :=
  ⟨fun h _ hx ↦ (probTvDist_le_maxVarDistOn n hx).trans h,
    fun h ↦ Real.iSup_le (fun x ↦ h x.1 x.2) hc⟩

/-- Characterization of uniform ergodicity in terms of `maxVarDistOn P π Set.univ`. -/
theorem isUniformlyErgodic_iff_maxVarDistOn_univ {P : Kernel E E} [IsMarkovKernel P]
    {π : Measure E} [IsProbabilityMeasure π] :
    IsUniformlyErgodic P π ↔
      ∃ C > (0 : ℝ), ∃ r ∈ Set.Ioo (0 : ℝ) 1,
        ∀ n : ℕ, maxVarDistOn P π Set.univ n ≤ C * r ^ n := by
  refine ⟨fun ⟨C, hC, r, hr, h⟩ ↦ ⟨C, hC, r, hr, fun n ↦ ?_⟩,
    fun ⟨C, hC, r, hr, h⟩ ↦ ⟨C, hC, r, hr, fun n x ↦ ?_⟩⟩
  · exact (maxVarDistOn_le_iff (mul_nonneg hC.le (pow_nonneg hr.1.le n))).mpr fun x _ ↦ h n x
  · exact (probTvDist_le_maxVarDistOn n (mem_univ x)).trans (h n)

section Topological

variable [TopologicalSpace E]

/-- The *maximal variation distance* at step `n` (Definition 3), defined as the supremum over
initial states in the topological support `π.support`:
`maxVarDist P π n = ⨆ x : π.support, probTvDist ((P ^ n) x.1) π`. -/
noncomputable def maxVarDist (P : Kernel E E) (π : Measure E) (n : ℕ) : ℝ :=
  maxVarDistOn P π π.support n

/-- Definitional unfolding of `Papers.arxiv_2008_02455.maxVarDist`. -/
theorem maxVarDist_def (P : Kernel E E) (π : Measure E) (n : ℕ) :
    maxVarDist P π n = ⨆ x : π.support, probTvDist ((P ^ n) x.1) π :=
  rfl

/-- Maximal variation distance is always nonnegative. -/
theorem maxVarDist_nonneg (P : Kernel E E) (π : Measure E) (n : ℕ) :
    0 ≤ maxVarDist P π n :=
  maxVarDistOn_nonneg P π π.support n

/-- For a Markov kernel and a probability measure `π`, the maximal variation distance is at most
`1`. -/
theorem maxVarDist_le_one (P : Kernel E E) [IsMarkovKernel P] (π : Measure E)
    [IsProbabilityMeasure π] (n : ℕ) :
    maxVarDist P π n ≤ 1 :=
  maxVarDistOn_le_one P π π.support n

/-- Pointwise total-variation distance at any initial state `x ∈ π.support` is bounded above by
the maximal variation distance. -/
theorem probTvDist_le_maxVarDist {P : Kernel E E} [IsMarkovKernel P] {π : Measure E}
    [IsProbabilityMeasure π] (n : ℕ) {x : E} (hx : x ∈ π.support) :
    probTvDist ((P ^ n) x) π ≤ maxVarDist P π n :=
  probTvDist_le_maxVarDistOn n hx

/-- Characterization of upper bounds `maxVarDist P π n ≤ c` for `0 ≤ c` by uniform pointwise
total-variation bounds over `π.support`. -/
theorem maxVarDist_le_iff {P : Kernel E E} [IsMarkovKernel P] {π : Measure E}
    [IsProbabilityMeasure π] {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    maxVarDist P π n ≤ c ↔ ∀ x ∈ π.support, probTvDist ((P ^ n) x) π ≤ c :=
  maxVarDistOn_le_iff hc

/-- Uniform ergodicity implies an exponential bound on `maxVarDist P π`. -/
theorem IsUniformlyErgodic.exists_maxVarDist_le {P : Kernel E E} [IsMarkovKernel P]
    {π : Measure E} [IsProbabilityMeasure π] (h : IsUniformlyErgodic P π) :
    ∃ C > (0 : ℝ), ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, maxVarDist P π n ≤ C * r ^ n := by
  obtain ⟨C, hC, r, hr, hbound⟩ := h
  exact ⟨C, hC, r, hr, fun n ↦
    (maxVarDist_le_iff (mul_nonneg hC.le (pow_nonneg hr.1.le n))).mpr fun x _ ↦ hbound n x⟩

/-- Characterization of uniform ergodicity in terms of `Papers.arxiv_2008_02455.maxVarDist` when
`π` has full support (`π.support = Set.univ`). -/
theorem isUniformlyErgodic_iff_maxVarDist {P : Kernel E E} [IsMarkovKernel P] {π : Measure E}
    [IsProbabilityMeasure π] (hsupp : π.support = Set.univ) :
    IsUniformlyErgodic P π ↔
      ∃ C > (0 : ℝ), ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ, maxVarDist P π n ≤ C * r ^ n := by
  refine ⟨IsUniformlyErgodic.exists_maxVarDist_le, fun ⟨C, hC, r, hr, h⟩ ↦
    ⟨C, hC, r, hr, fun n x ↦ ?_⟩⟩
  exact (probTvDist_le_maxVarDist n (hsupp ▸ mem_univ x)).trans (h n)

/-- Uniform ergodicity implies `maxVarDist P π n → 0` as `n → ∞`. -/
theorem IsUniformlyErgodic.tendsto_maxVarDist {P : Kernel E E} [IsMarkovKernel P] {π : Measure E}
    [IsProbabilityMeasure π] (h : IsUniformlyErgodic P π) :
    Tendsto (maxVarDist P π) atTop (𝓝 0) := by
  obtain ⟨C, _, r, hr, hbound⟩ := h.exists_maxVarDist_le
  have hlim : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ maxVarDist_nonneg P π n) hbound

end Topological

end ErgodicityAndMaxVarDist

/-! ### 2. Pointwise convergence rates -/

section ConvergenceRates

variable {E : Type*} [MeasurableSpace E]

/-- Lower asymptotic convergence rate at initial state `x` (Definition 4):
`liminf_{n → ∞} probTvDist ((P ^ n) x) π ^ (1 / n)`. -/
noncomputable def convRateLower (P : Kernel E E) (π : Measure E) (x : E) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ probTvDist ((P ^ n) x) π ^ ((n : ℝ)⁻¹)) Filter.atTop

/-- Definitional unfolding of `Papers.arxiv_2008_02455.convRateLower`. -/
theorem convRateLower_def (P : Kernel E E) (π : Measure E) (x : E) :
    convRateLower P π x =
      Filter.liminf (fun n : ℕ ↦ probTvDist ((P ^ n) x) π ^ ((n : ℝ)⁻¹)) Filter.atTop :=
  rfl

/-- Upper asymptotic convergence rate at initial state `x` (Definition 4):
`limsup_{n → ∞} probTvDist ((P ^ n) x) π ^ (1 / n)`. -/
noncomputable def convRateUpper (P : Kernel E E) (π : Measure E) (x : E) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ probTvDist ((P ^ n) x) π ^ ((n : ℝ)⁻¹)) Filter.atTop

/-- Definitional unfolding of `Papers.arxiv_2008_02455.convRateUpper`. -/
theorem convRateUpper_def (P : Kernel E E) (π : Measure E) (x : E) :
    convRateUpper P π x =
      Filter.limsup (fun n : ℕ ↦ probTvDist ((P ^ n) x) π ^ ((n : ℝ)⁻¹)) Filter.atTop :=
  rfl

/-- Exact asymptotic convergence rate `r : ℝ` at initial state `x` (Definition 4):
`probTvDist ((P ^ n) x) π ^ (1 / n) → r` as `n → ∞`. -/
def HasConvRate (P : Kernel E E) (π : Measure E) (x : E) (r : ℝ) : Prop :=
  Filter.Tendsto (fun n : ℕ ↦ probTvDist ((P ^ n) x) π ^ ((n : ℝ)⁻¹)) Filter.atTop (𝓝 r)

/-- Definitional unfolding of `Papers.arxiv_2008_02455.HasConvRate`. -/
theorem hasConvRate_def (P : Kernel E E) (π : Measure E) (x : E) (r : ℝ) :
    HasConvRate P π x r =
      Filter.Tendsto (fun n : ℕ ↦ probTvDist ((P ^ n) x) π ^ ((n : ℝ)⁻¹)) Filter.atTop (𝓝 r) :=
  rfl

/-- Characterization of `Papers.arxiv_2008_02455.HasConvRate`. -/
@[simp, grind =]
theorem hasConvRate_iff {P : Kernel E E} {π : Measure E} {x : E} {r : ℝ} :
    HasConvRate P π x r ↔
      Filter.Tendsto (fun n : ℕ ↦ probTvDist ((P ^ n) x) π ^ ((n : ℝ)⁻¹)) Filter.atTop (𝓝 r) :=
  Iff.rfl

private lemma isBoundedUnder_ge_rpow_probTvDist (P : Kernel E E) (π : Measure E) (x : E) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n : ℕ ↦ probTvDist ((P ^ n) x) π ^ ((n : ℝ)⁻¹)) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦
    Real.rpow_nonneg (probTvDist_nonneg ((P ^ n) x) π) _)⟩

private lemma isBoundedUnder_le_rpow_probTvDist (P : Kernel E E) [IsMarkovKernel P]
    (π : Measure E) [IsProbabilityMeasure π] (x : E) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ probTvDist ((P ^ n) x) π ^ ((n : ℝ)⁻¹)) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦
    Real.rpow_le_one (probTvDist_nonneg _ _) (probTvDist_le_one _ _)
      (inv_nonneg.mpr (Nat.cast_nonneg n)))⟩

private lemma tendsto_const_rpow_inv {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using ((Real.continuousAt_const_rpow hC.ne').tendsto.comp h0)

private lemma tendsto_mul_pow_rpow_inv {C r : ℝ} (hC : 0 < C) (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ ↦ (C * r ^ n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 r) := by
  have hlim : Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹) * r) atTop (𝓝 (1 * r)) :=
    (tendsto_const_rpow_inv hC).mul tendsto_const_nhds
  rw [one_mul] at hlim
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  dsimp only
  rw [Real.mul_rpow hC.le (pow_nonneg hr n), ← Real.rpow_natCast r n,
    ← Real.rpow_mul hr, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]

/-- For a Markov kernel and probability measure `π`, the lower convergence rate is nonnegative. -/
theorem convRateLower_nonneg (P : Kernel E E) [IsMarkovKernel P] (π : Measure E)
    [IsProbabilityMeasure π] (x : E) : 0 ≤ convRateLower P π x :=
  le_liminf_of_le (isBoundedUnder_le_rpow_probTvDist P π x).isCobounded_ge
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (probTvDist_nonneg _ _) _)

/-- For a Markov kernel and probability measure `π`, the upper convergence rate is at most `1`. -/
theorem convRateUpper_le_one (P : Kernel E E) [IsMarkovKernel P] (π : Measure E)
    [IsProbabilityMeasure π] (x : E) : convRateUpper P π x ≤ 1 :=
  limsup_le_of_le (isBoundedUnder_ge_rpow_probTvDist P π x).isCobounded_le
    (Eventually.of_forall fun _ ↦
      Real.rpow_le_one (probTvDist_nonneg _ _) (probTvDist_le_one _ _) (by positivity))

/-- For a Markov kernel and probability measure `π`, `convRateLower P π x ≤ convRateUpper P π x`.
-/
theorem convRateLower_le_convRateUpper (P : Kernel E E) [IsMarkovKernel P] (π : Measure E)
    [IsProbabilityMeasure π] (x : E) : convRateLower P π x ≤ convRateUpper P π x :=
  liminf_le_limsup (isBoundedUnder_le_rpow_probTvDist P π x)
    (isBoundedUnder_ge_rpow_probTvDist P π x)

/-- If `HasConvRate P π x r`, then `convRateLower P π x = r`. -/
theorem HasConvRate.convRateLower_eq {P : Kernel E E} {π : Measure E} {x : E} {r : ℝ}
    (h : HasConvRate P π x r) : convRateLower P π x = r :=
  h.liminf_eq

/-- If `HasConvRate P π x r`, then `convRateUpper P π x = r`. -/
theorem HasConvRate.convRateUpper_eq {P : Kernel E E} {π : Measure E} {x : E} {r : ℝ}
    (h : HasConvRate P π x r) : convRateUpper P π x = r :=
  h.limsup_eq

/-- If `convRateLower P π x = convRateUpper P π x` for a Markov kernel and probability measure
`π`, then `HasConvRate` holds at their common value. -/
theorem hasConvRate_of_convRateLower_eq_convRateUpper {P : Kernel E E} [IsMarkovKernel P]
    {π : Measure E} [IsProbabilityMeasure π] {x : E}
    (h : convRateLower P π x = convRateUpper P π x) :
    HasConvRate P π x (convRateUpper P π x) :=
  tendsto_of_liminf_eq_limsup h rfl (isBoundedUnder_le_rpow_probTvDist P π x)
    (isBoundedUnder_ge_rpow_probTvDist P π x)

/-- Characterization of `HasConvRate P π x r` via equality of lower and upper rates for a Markov
kernel and probability measure `π`. -/
theorem hasConvRate_iff_convRateLower_eq_and_convRateUpper_eq {P : Kernel E E} [IsMarkovKernel P]
    {π : Measure E} [IsProbabilityMeasure π] {x : E} {r : ℝ} :
    HasConvRate P π x r ↔ convRateLower P π x = r ∧ convRateUpper P π x = r :=
  ⟨fun h ↦ ⟨h.convRateLower_eq, h.convRateUpper_eq⟩, fun ⟨h1, h2⟩ ↦ by
    simpa [h2] using hasConvRate_of_convRateLower_eq_convRateUpper (h1.trans h2.symm)⟩

/-- If `probTvDist ((P ^ n) x) π ≤ C * r ^ n` eventually with `0 ≤ C` and `0 ≤ r`, then
`convRateUpper P π x ≤ r`. -/
theorem convRateUpper_le_of_eventually_le {P : Kernel E E} {π : Measure E} {x : E}
    {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r)
    (h : ∀ᶠ n : ℕ in atTop, probTvDist ((P ^ n) x) π ≤ C * r ^ n) :
    convRateUpper P π x ≤ r := by
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · have hzero : ∀ᶠ n : ℕ in atTop, probTvDist ((P ^ n) x) π ^ ((n : ℝ)⁻¹) = 0 := by
      filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
      have h0 : probTvDist ((P ^ n) x) π = 0 :=
        le_antisymm (by simpa using hn) (probTvDist_nonneg _ _)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      rw [h0, Real.zero_rpow (inv_ne_zero hn_pos.ne')]
    have htend : Tendsto (fun n : ℕ ↦ probTvDist ((P ^ n) x) π ^ ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)
    rw [convRateUpper_def, htend.limsup_eq]
    exact hr
  · have hle : ∀ᶠ n : ℕ in atTop,
        probTvDist ((P ^ n) x) π ^ ((n : ℝ)⁻¹) ≤ (C * r ^ n) ^ ((n : ℝ)⁻¹) :=
      h.mono fun n hn ↦ Real.rpow_le_rpow (probTvDist_nonneg _ _) hn (by positivity)
    have hlim := tendsto_mul_pow_rpow_inv hC_pos hr
    exact (limsup_le_limsup hle (isBoundedUnder_ge_rpow_probTvDist P π x).isCobounded_le
      hlim.isBoundedUnder_le).trans_eq hlim.limsup_eq

/-- If `c * r ^ n ≤ probTvDist ((P ^ n) x) π` eventually with `0 < c` and `0 ≤ r` for a Markov
kernel and probability measure `π`, then `r ≤ convRateLower P π x`. -/
theorem le_convRateLower_of_eventually_le {P : Kernel E E} [IsMarkovKernel P] {π : Measure E}
    [IsProbabilityMeasure π] {x : E} {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (h : ∀ᶠ n : ℕ in atTop, c * r ^ n ≤ probTvDist ((P ^ n) x) π) :
    r ≤ convRateLower P π x := by
  have hle : ∀ᶠ n : ℕ in atTop,
      (c * r ^ n) ^ ((n : ℝ)⁻¹) ≤ probTvDist ((P ^ n) x) π ^ ((n : ℝ)⁻¹) :=
    h.mono fun n hn ↦ Real.rpow_le_rpow (mul_nonneg hc.le (pow_nonneg hr n)) hn (by positivity)
  have hlim := tendsto_mul_pow_rpow_inv hc hr
  exact hlim.liminf_eq.symm.trans_le (liminf_le_liminf hle hlim.isBoundedUnder_ge
    (isBoundedUnder_le_rpow_probTvDist P π x).isCobounded_ge)

/-- Two-sided geometric bounds `c * r ^ n ≤ probTvDist ((P ^ n) x) π ≤ C * r ^ n` eventually
with `0 < c`, `0 ≤ C`, `0 ≤ r` imply `HasConvRate P π x r`. -/
theorem hasConvRate_of_eventually_le_of_le {P : Kernel E E} {π : Measure E} {x : E}
    {c C r : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hlo : ∀ᶠ n : ℕ in atTop, c * r ^ n ≤ probTvDist ((P ^ n) x) π)
    (hhi : ∀ᶠ n : ℕ in atTop, probTvDist ((P ^ n) x) π ≤ C * r ^ n) :
    HasConvRate P π x r := by
  have hC_pos : 0 < max C c := lt_of_lt_of_le hc (le_max_right C c)
  have hhi' : ∀ᶠ n : ℕ in atTop, probTvDist ((P ^ n) x) π ≤ max C c * r ^ n :=
    hhi.mono fun n hn ↦ hn.trans (mul_le_mul_of_nonneg_right (le_max_left C c) (pow_nonneg hr n))
  have _ := hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_mul_pow_rpow_inv hc hr)
    (tendsto_mul_pow_rpow_inv hC_pos hr) ?_ ?_
  · exact hlo.mono fun n hn ↦ Real.rpow_le_rpow (mul_nonneg hc.le (pow_nonneg hr n)) hn
      (by positivity)
  · exact hhi'.mono fun n hn ↦ Real.rpow_le_rpow (probTvDist_nonneg _ _) hn (by positivity)

/-- Uniform ergodicity implies an explicit uniform upper bound `< 1` on `convRateUpper`. -/
theorem IsUniformlyErgodic.exists_convRateUpper_le {P : Kernel E E} {π : Measure E}
    (h : IsUniformlyErgodic P π) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ x : E, convRateUpper P π x ≤ r := by
  obtain ⟨C, hC, r, hr, hbound⟩ := h
  exact ⟨r, hr, fun x ↦ convRateUpper_le_of_eventually_le hC.le hr.1.le
    (Eventually.of_forall fun n ↦ hbound n x)⟩

end ConvergenceRates

end Papers.arxiv_2008_02455
