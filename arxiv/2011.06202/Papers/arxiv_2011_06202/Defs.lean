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

public import PaperLib.InformationTheory.DifferentialPrivacy.ExtensionLemma
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Core Definitions for Private Median Estimation (`arXiv:2011.06202v1`)

Foundational definitions, canonical-carrier bridges, and basic API for *Optimal Private Median
Estimation under Minimal Distributional Assumptions* (Tzamos, Vlatakis-Gkaragkounis, Zadik,
`arXiv:2011.06202v1`):

- Empirical left median `leftMedian` (using 0-based index `(n - 1) / 2`, matching 1-based
  `⌈n / 2⌉` and repairing the paper's 1-based `⌊n / 2⌋` typo at `AppendixPreliminaries.tex:12`)
  and `paperLiteralLeftMedian` (for `Errata.lean`).
- Population median `popMedian μ := μ.quantile (1 / 2)` and the class `IsAdmissibleDist L R r μ`
  of `(L, R, r)`-admissible distributions (`Assumption 1.2`).
- Measurable randomized algorithms `IsRandomizedAlg`, pure `ε`-differentially private algorithms
  `IsPureDPAlg`, estimation risk `estRisk`, minimax risk `minimaxRisk`, and sample complexity
  `sampleComplexity` (`Eqs. (3.1)-(3.2)`).
- Repaired rank-based typical set `repTypicalSet` and literal closed-interval typical set
  `paperTypicalSet`, together with the flattened-Laplace restricted mechanism `restrictedMech` and
  explicit extended density mechanism `explicitExtendedMech`.

## Formalization notes

- `AppendixPreliminaries.tex:12` defines the left empirical median using 1-based index `⌊n / 2⌋`,
  which is `0` (out of bounds) for `n = 1` and equals the minimum rather than the middle element
  for `n = 3`. We use 0-based `(n - 1) / 2` (i.e. 1-based `⌈n / 2⌉`, matching `MainAlgorithm.tex`)
  and preserve `paperLiteralLeftMedian` for `Errata.lean`.
- `MainStatistical.tex:29-39` defines the typical set via closed-interval counts (which fail
  sensitivity under ties) and flattened-Laplace cap `L * r * n` (which exceeds the `ε/2`-DP
  threshold when `d_H > Lrn/(2C)`). We formalize the repaired rank-based `repTypicalSet` and cap
  `L * r * n / (2 * C)`, retaining `paperTypicalSet` for `Errata.lean`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2011_06202

/-! ### Empirical Left Median -/

section LeftMedian

/-- Repaired empirical left median of `x : Fin n → ℝ` (`n ≥ 1`), defined as the
`(n - 1) / 2`-th order statistic (0-based, corresponding to 1-based `⌈n / 2⌉`). This repairs the
1-based `⌊n / 2⌋` index typo in `AppendixPreliminaries.tex:12` and matches `MainAlgorithm.tex:264`.
-/
noncomputable def leftMedian {n : ℕ} [NeZero n] (x : Fin n → ℝ) : ℝ :=
  TauCeti.orderStatistic ⟨(n - 1) / 2, Nat.div_lt_of_lt_mul (by have := NeZero.pos n; omega)⟩ x

/-- Unfolding formula for `leftMedian`. -/
lemma leftMedian_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    leftMedian x =
      TauCeti.orderStatistic ⟨(n - 1) / 2, Nat.div_lt_of_lt_mul (by have := NeZero.pos n; omega)⟩
        x := by
  rw [leftMedian]

/-- `leftMedian : (Fin n → ℝ) → ℝ` is measurable. -/
lemma measurable_leftMedian {n : ℕ} [NeZero n] : Measurable (leftMedian (n := n)) := by
  unfold leftMedian
  exact TauCeti.measurable_orderStatistic _

/-- `leftMedian` is invariant under coordinate permutations. -/
lemma leftMedian_comp_perm {n : ℕ} [NeZero n] (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    leftMedian (x ∘ σ) = leftMedian x := by
  rw [leftMedian_def, leftMedian_def]
  exact TauCeti.orderStatistic_comp_perm _ x σ

/-- `leftMedian` commutes with monotone functions on `ℝ`. -/
lemma leftMedian_comp_of_monotone {n : ℕ} [NeZero n] {f : ℝ → ℝ} (hf : Monotone f)
    (x : Fin n → ℝ) :
    leftMedian (f ∘ x) = f (leftMedian x) := by
  rw [leftMedian_def, leftMedian_def]
  exact TauCeti.orderStatistic_comp_of_monotone f hf _ x

/-- `leftMedian` commutes with maps monotone on a set containing all coordinates of `x`. -/
lemma leftMedian_comp_of_monotoneOn {n : ℕ} [NeZero n] {s : Set ℝ} {f : ℝ → ℝ}
    (hf : MonotoneOn f s) {x : Fin n → ℝ} (hx : ∀ i, x i ∈ s) :
    leftMedian (f ∘ x) = f (leftMedian x) := by
  rw [leftMedian_def, leftMedian_def]
  exact TauCeti.orderStatistic_comp_of_monotoneOn f hf hx _

/-- For a constant sample vector `fun _ ↦ c`, `leftMedian` equals `c`. -/
@[simp]
lemma leftMedian_const {n : ℕ} [NeZero n] (c : ℝ) :
    leftMedian (fun _ : Fin n ↦ c) = c := by
  rw [leftMedian_def]
  simp [TauCeti.orderStatistic_def]

/-- `leftMedian x ≤ t` holds iff strictly more than `(n - 1) / 2` coordinates satisfy `x i ≤ t`.
-/
lemma leftMedian_le_iff {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℝ) :
    leftMedian x ≤ t ↔ (n - 1) / 2 < (Finset.univ.filter fun i : Fin n ↦ x i ≤ t).card := by
  rw [leftMedian_def]
  exact TauCeti.orderStatistic_le_iff _ x t

/-- `leftMedian x < t` holds iff strictly more than `(n - 1) / 2` coordinates satisfy `x i < t`.
-/
lemma leftMedian_lt_iff {n : ℕ} [NeZero n] (x : Fin n → ℝ) (t : ℝ) :
    leftMedian x < t ↔ (n - 1) / 2 < (Finset.univ.filter fun i : Fin n ↦ x i < t).card := by
  rw [leftMedian_def]
  exact TauCeti.orderStatistic_lt_iff _ x t

/-- At least `n / 2` coordinates of `x` satisfy `x i ≤ leftMedian x` (`(m-LS)`). -/
lemma card_le_leftMedian {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    (n : ℝ) / 2 ≤ ((Finset.univ.filter fun i : Fin n ↦ x i ≤ leftMedian x).card : ℝ) := by
  have hlt : (n - 1) / 2 < (Finset.univ.filter fun i : Fin n ↦ x i ≤ leftMedian x).card :=
    (leftMedian_le_iff x (leftMedian x)).mp le_rfl
  have h2 : n ≤ 2 * (Finset.univ.filter fun i : Fin n ↦ x i ≤ leftMedian x).card := by omega
  have h2R : (n : ℝ) ≤
      2 * ((Finset.univ.filter fun i : Fin n ↦ x i ≤ leftMedian x).card : ℝ) := by
    exact_mod_cast h2
  linarith

/-- At least `n / 2` coordinates of `x` satisfy `leftMedian x ≤ x i` (`(m-RS)`). -/
lemma card_leftMedian_le {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    (n : ℝ) / 2 ≤ ((Finset.univ.filter fun i : Fin n ↦ leftMedian x ≤ x i).card : ℝ) := by
  have hnot : ¬ leftMedian x < leftMedian x := lt_irrefl _
  rw [leftMedian_lt_iff, not_lt] at hnot
  have hpart : (Finset.univ.filter fun i : Fin n ↦ x i < leftMedian x).card +
      (Finset.univ.filter fun i : Fin n ↦ leftMedian x ≤ x i).card = n := by
    have hcomp : (Finset.univ.filter fun i : Fin n ↦ leftMedian x ≤ x i) =
        (Finset.univ.filter fun i : Fin n ↦ x i < leftMedian x)ᶜ := by
      ext i; simp [not_lt]
    rw [hcomp, Finset.card_compl, Fintype.card_fin]
    omega
  have h2 : n ≤ 2 * (Finset.univ.filter fun i : Fin n ↦ leftMedian x ≤ x i).card := by omega
  have h2R : (n : ℝ) ≤
      2 * ((Finset.univ.filter fun i : Fin n ↦ leftMedian x ≤ x i).card : ℝ) := by
    exact_mod_cast h2
  linarith

/-- Literal 1-based `⌊n / 2⌋` formula from `AppendixPreliminaries.tex:12` (meaning 0-based index
`n / 2 - 1` when `2 ≤ n`), retained for `Errata.lean`. -/
noncomputable def paperLiteralLeftMedian {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) : ℝ :=
  TauCeti.orderStatistic ⟨n / 2 - 1, by omega⟩ x

/-- Unfolding formula for `paperLiteralLeftMedian`. -/
lemma paperLiteralLeftMedian_def {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    paperLiteralLeftMedian hn x = TauCeti.orderStatistic ⟨n / 2 - 1, by omega⟩ x := by
  rw [paperLiteralLeftMedian]

end LeftMedian

/-! ### Population Median and Admissible Distributions -/

section AdmissibleDistributions

/-- Canonical population median of a measure `μ` on `ℝ`, defined via `TauCeti`'s lower quantile
at `1 / 2`. For admissible distributions, this coincides with the unique point `m` where
`cdf μ m = 1 / 2`. -/
noncomputable def popMedian (μ : Measure ℝ) : ℝ :=
  μ.quantile (1 / 2)

/-- Unfolding formula for `popMedian`. -/
lemma popMedian_def (μ : Measure ℝ) : popMedian μ = μ.quantile (1 / 2) := by
  rw [popMedian]

/-- An `(L, R, r)`-admissible distribution (`Assumption 1.2` of `arXiv:2011.06202v1`):
`L, R, r > 0` with `L * r ≤ 1 / 2`, `μ` is a probability measure on `ℝ` whose median `m = popMedian`
lies in `[-R, R]` with `cdf μ m = 1 / 2`, and on `[m - r, m + r]` the restricted measure agrees
with a Lebesgue density bounded below by `L`. -/
structure IsAdmissibleDist (L R r : ℝ) (μ : Measure ℝ) : Prop where
  /-- Positive density lower bound `L > 0`. -/
  L_pos : 0 < L
  /-- Positive median location bound `R > 0`. -/
  R_pos : 0 < R
  /-- Positive neighborhood radius `r > 0`. -/
  r_pos : 0 < r
  /-- Consistency condition `L * r ≤ 1 / 2`. -/
  Lr_le : L * r ≤ 1 / 2
  /-- `μ` is a probability measure. -/
  prob : IsProbabilityMeasure μ
  /-- The population median lies in `[-R, R]`. -/
  med_mem : popMedian μ ∈ Set.Icc (-R) R
  /-- Half probability mass lies in `(-∞, popMedian μ]`. -/
  cdf_med : ProbabilityTheory.cdf μ (popMedian μ) = 1 / 2
  /-- `μ` has a Lebesgue density bounded below by `L` on `[popMedian μ - r, popMedian μ + r]`. -/
  has_density_on : ∃ f : ℝ → ℝ, Measurable f ∧
    (∀ u ∈ Set.Icc (popMedian μ - r) (popMedian μ + r), L ≤ f u) ∧
    μ.restrict (Set.Icc (popMedian μ - r) (popMedian μ + r)) =
      (volume.restrict (Set.Icc (popMedian μ - r) (popMedian μ + r))).withDensity
        fun u ↦ ENNReal.ofReal (f u)

/-- Every `(L, R, r)`-admissible distribution is a probability measure. -/
lemma IsAdmissibleDist.isProbabilityMeasure {L R r : ℝ} {μ : Measure ℝ}
    (hμ : IsAdmissibleDist L R r μ) : IsProbabilityMeasure μ :=
  hμ.prob

private lemma measure_ge_of_withDensity_ge {L m r : ℝ} {μ : Measure ℝ}
    (hf : ∃ f : ℝ → ℝ, Measurable f ∧ (∀ u ∈ Set.Icc (m - r) (m + r), L ≤ f u) ∧
      μ.restrict (Set.Icc (m - r) (m + r)) =
        (volume.restrict (Set.Icc (m - r) (m + r))).withDensity fun u ↦ ENNReal.ofReal (f u))
    {S : Set ℝ} (hS_sub : S ⊆ Set.Icc (m - r) (m + r)) (hS_meas : MeasurableSet S) :
    ENNReal.ofReal L * volume S ≤ μ S := by
  obtain ⟨f, hf_meas, hf_ge, hrest⟩ := hf
  have hle1 : ∫⁻ _ in S, ENNReal.ofReal L ∂(volume.restrict (Set.Icc (m - r) (m + r))) ≤
      μ.restrict (Set.Icc (m - r) (m + r)) S := by
    rw [hrest, withDensity_apply _ hS_meas]
    refine setLIntegral_mono_ae hf_meas.ennreal_ofReal.aemeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu _
    exact ENNReal.ofReal_le_ofReal (hf_ge u hu)
  have hle2 : μ.restrict (Set.Icc (m - r) (m + r)) S ≤ μ S := by
    rw [Measure.restrict_apply hS_meas]
    exact measure_mono Set.inter_subset_left
  refine le_trans ?_ (le_trans hle1 hle2)
  rw [setLIntegral_const, Measure.restrict_apply hS_meas, Set.inter_eq_left.mpr hS_sub, mul_comm]

private lemma measure_singleton_eq_zero_of_withDensity {L m r : ℝ} {μ : Measure ℝ}
    (hf : ∃ f : ℝ → ℝ, Measurable f ∧ (∀ u ∈ Set.Icc (m - r) (m + r), L ≤ f u) ∧
      μ.restrict (Set.Icc (m - r) (m + r)) =
        (volume.restrict (Set.Icc (m - r) (m + r))).withDensity fun u ↦ ENNReal.ofReal (f u))
    {x : ℝ} (hx : x ∈ Set.Icc (m - r) (m + r)) :
    μ {x} = 0 := by
  obtain ⟨f, _, _, hrest⟩ := hf
  have h1 : μ {x} = μ.restrict (Set.Icc (m - r) (m + r)) {x} := by
    rw [Measure.restrict_apply (measurableSet_singleton x), Set.singleton_inter_of_mem hx]
  have hvol : (volume.restrict (Set.Icc (m - r) (m + r))) {x} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left (by simp)
  rw [h1, hrest, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_eq_zero.mpr hvol, lintegral_zero_measure]

/-- Lower bound on `μ.real (Ioc a b)` for intervals `(a, b] ⊆ [m - r, m + r]` under an
admissible distribution. -/
lemma IsAdmissibleDist.measureReal_Ioc_ge {L R r : ℝ} {μ : Measure ℝ}
    (hμ : IsAdmissibleDist L R r μ) {a b : ℝ} (ha : popMedian μ - r ≤ a)
    (hb : b ≤ popMedian μ + r) (_hab : a ≤ b) :
    L * (b - a) ≤ μ.real (Set.Ioc a b) := by
  have _ := hμ.prob
  have hsub : Set.Ioc a b ⊆ Set.Icc (popMedian μ - r) (popMedian μ + r) := fun x hx ↦
    ⟨ha.trans hx.1.le, hx.2.trans hb⟩
  have henn : ENNReal.ofReal (L * (b - a)) ≤ μ (Set.Ioc a b) := by
    rw [ENNReal.ofReal_mul hμ.L_pos.le, ← Real.volume_Ioc]
    exact measure_ge_of_withDensity_ge hμ.has_density_on hsub measurableSet_Ioc
  rw [measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp henn

/-- Lower bound on CDF increments `cdf μ b - cdf μ a ≥ L * (b - a)` on
`[popMedian μ - r, popMedian μ + r]`. -/
lemma IsAdmissibleDist.cdf_sub_cdf_ge {L R r : ℝ} {μ : Measure ℝ}
    (hμ : IsAdmissibleDist L R r μ) {a b : ℝ} (ha : popMedian μ - r ≤ a)
    (hb : b ≤ popMedian μ + r) (hab : a ≤ b) :
    L * (b - a) ≤ ProbabilityTheory.cdf μ b - ProbabilityTheory.cdf μ a := by
  have _ := hμ.prob
  have hdiff : ProbabilityTheory.cdf μ b - ProbabilityTheory.cdf μ a = μ.real (Set.Ioc a b) := by
    rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
    have hIic : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := Set.Iic_union_Ioc_eq_Iic hab
    have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := Set.disjoint_left.mpr fun x hx1 hx2 ↦
      not_lt.mpr hx1 hx2.1
    rw [← hIic, measureReal_union hdisj measurableSet_Ioc]
    ring
  rw [hdiff]
  exact hμ.measureReal_Ioc_ge ha hb hab

/-- Points in `[popMedian μ - r, popMedian μ + r]` carry zero point mass under `μ`. -/
lemma IsAdmissibleDist.measure_singleton_eq_zero_of_mem {L R r : ℝ} {μ : Measure ℝ}
    (hμ : IsAdmissibleDist L R r μ) {x : ℝ}
    (hx : x ∈ Set.Icc (popMedian μ - r) (popMedian μ + r)) :
    μ {x} = 0 :=
  measure_singleton_eq_zero_of_withDensity hμ.has_density_on hx

/-- Convenience constructor for `IsAdmissibleDist L R r μ` from an explicit witness `m` satisfying
`m ∈ [-R, R]`, `cdf μ m = 1 / 2`, and density `≥ L` on `[m - r, m + r]`, simultaneously proving
that `popMedian μ = m`. -/
lemma isAdmissibleDist_of_median {L R r m : ℝ} (hL : 0 < L) (hR : 0 < R) (hr : 0 < r)
    (hLr : L * r ≤ 1 / 2) {μ : Measure ℝ} [IsProbabilityMeasure μ] (hm_mem : m ∈ Set.Icc (-R) R)
    (hcdf : ProbabilityTheory.cdf μ m = 1 / 2)
    (hf : ∃ f : ℝ → ℝ, Measurable f ∧ (∀ u ∈ Set.Icc (m - r) (m + r), L ≤ f u) ∧
      μ.restrict (Set.Icc (m - r) (m + r)) =
        (volume.restrict (Set.Icc (m - r) (m + r))).withDensity fun u ↦ ENNReal.ofReal (f u)) :
    IsAdmissibleDist L R r μ ∧ popMedian μ = m := by
  have hpop_le : popMedian μ ≤ m := by
    rw [popMedian_def, Measure.quantile_le_iff μ (by norm_num) (by norm_num), hcdf]
  have hlt_cdf : ∀ x < m, ProbabilityTheory.cdf μ x < 1 / 2 := by
    intro x hx
    let x' := max x (m - r)
    have hx'_ge : m - r ≤ x' := le_max_right x (m - r)
    have hx'_lt : x' < m := max_lt hx (sub_lt_self m hr)
    have hsub : Set.Ioc x' m ⊆ Set.Icc (m - r) (m + r) := fun u hu ↦
      ⟨hx'_ge.trans hu.1.le, hu.2.trans (le_add_of_nonneg_right hr.le)⟩
    have henn : ENNReal.ofReal (L * (m - x')) ≤ μ (Set.Ioc x' m) := by
      rw [ENNReal.ofReal_mul hL.le, ← Real.volume_Ioc]
      exact measure_ge_of_withDensity_ge hf hsub measurableSet_Ioc
    have hreal : L * (m - x') ≤ μ.real (Set.Ioc x' m) := by
      rw [measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp henn
    have hdiff : ProbabilityTheory.cdf μ m - ProbabilityTheory.cdf μ x' =
        μ.real (Set.Ioc x' m) := by
      rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
      have hIic : Set.Iic x' ∪ Set.Ioc x' m = Set.Iic m := Set.Iic_union_Ioc_eq_Iic hx'_lt.le
      have hdisj : Disjoint (Set.Iic x') (Set.Ioc x' m) := Set.disjoint_left.mpr fun u hu1 hu2 ↦
        not_lt.mpr hu1 hu2.1
      rw [← hIic, measureReal_union hdisj measurableSet_Ioc]
      ring
    have hpos : 0 < L * (m - x') := mul_pos hL (sub_pos.mpr hx'_lt)
    have hmono : ProbabilityTheory.cdf μ x ≤ ProbabilityTheory.cdf μ x' :=
      ProbabilityTheory.monotone_cdf μ (le_max_left x (m - r))
    linarith
  have hle_pop : m ≤ popMedian μ := by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := hlt_cdf (popMedian μ) hlt
    have h2 : (1 / 2 : ℝ) ≤ ProbabilityTheory.cdf μ (popMedian μ) :=
      Measure.le_cdf_quantile μ (by norm_num)
    linarith
  have hpop : popMedian μ = m := le_antisymm hpop_le hle_pop
  refine ⟨⟨hL, hR, hr, hLr, inferInstance, (hpop ▸ hm_mem), (hpop ▸ hcdf), (hpop ▸ hf)⟩, hpop⟩

/-- Uniqueness of the CDF median under an admissible distribution: `cdf μ x = 1 / 2` iff
`x = popMedian μ`. -/
lemma IsAdmissibleDist.unique_cdf_half {L R r : ℝ} {μ : Measure ℝ}
    (hμ : IsAdmissibleDist L R r μ) {x : ℝ} :
    ProbabilityTheory.cdf μ x = 1 / 2 ↔ x = popMedian μ := by
  constructor
  · intro hx
    rcases lt_trichotomy x (popMedian μ) with hlt | rfl | hgt
    · let x' := max x (popMedian μ - r)
      have hx'_lt : x' < popMedian μ := max_lt hlt (sub_lt_self _ hμ.r_pos)
      have hinc := hμ.cdf_sub_cdf_ge (le_max_right x _) (le_add_of_nonneg_right hμ.r_pos.le)
        hx'_lt.le
      have hmono := ProbabilityTheory.monotone_cdf μ (le_max_left x (popMedian μ - r))
      have hpos : 0 < L * (popMedian μ - x') := mul_pos hμ.L_pos (sub_pos.mpr hx'_lt)
      linarith [hμ.cdf_med]
    · rfl
    · let x' := min x (popMedian μ + r)
      have hlt' : popMedian μ < x' := lt_min hgt (lt_add_of_pos_right _ hμ.r_pos)
      have hinc := hμ.cdf_sub_cdf_ge (sub_le_self _ hμ.r_pos.le) (min_le_right x _) hlt'.le
      have hmono := ProbabilityTheory.monotone_cdf μ (min_le_left x (popMedian μ + r))
      have hpos : 0 < L * (x' - popMedian μ) := mul_pos hμ.L_pos (sub_pos.mpr hlt')
      linarith [hμ.cdf_med]
  · rintro rfl; exact hμ.cdf_med

/-- Uniqueness of the statistical median (`μ.real (Iic x) ≥ 1 / 2 ∧ μ.real (Ici x) ≥ 1 / 2`)
under an admissible distribution. -/
lemma IsAdmissibleDist.unique_median {L R r : ℝ} {μ : Measure ℝ}
    (hμ : IsAdmissibleDist L R r μ) {x : ℝ} :
    ((1 / 2 : ℝ) ≤ μ.real (Set.Iic x) ∧ (1 / 2 : ℝ) ≤ μ.real (Set.Ici x)) ↔ x = popMedian μ := by
  have _ := hμ.prob
  constructor
  · rintro ⟨hL, hR⟩
    rw [← ProbabilityTheory.cdf_eq_real] at hL
    have hIio : μ.real (Set.Iio x) ≤ 1 / 2 := by
      have hc : (Set.Iio x)ᶜ = Set.Ici x := Set.compl_Iio
      have hcomp := probReal_compl_eq_one_sub (μ := μ) (measurableSet_Iio (a := x))
      rw [hc] at hcomp
      linarith
    rcases lt_trichotomy x (popMedian μ) with hlt | rfl | hgt
    · let x' := max x (popMedian μ - r)
      have hx'_lt : x' < popMedian μ := max_lt hlt (sub_lt_self _ hμ.r_pos)
      have hinc := hμ.cdf_sub_cdf_ge (le_max_right x _) (le_add_of_nonneg_right hμ.r_pos.le)
        hx'_lt.le
      have hmono := ProbabilityTheory.monotone_cdf μ (le_max_left x (popMedian μ - r))
      have hpos : 0 < L * (popMedian μ - x') := mul_pos hμ.L_pos (sub_pos.mpr hx'_lt)
      linarith [hμ.cdf_med]
    · rfl
    · let x' := min x (popMedian μ + r)
      have hlt' : popMedian μ < x' := lt_min hgt (lt_add_of_pos_right _ hμ.r_pos)
      have hinc := hμ.cdf_sub_cdf_ge (sub_le_self _ hμ.r_pos.le) (min_le_right x _) hlt'.le
      have hpos : 0 < L * (x' - popMedian μ) := mul_pos hμ.L_pos (sub_pos.mpr hlt')
      have hx'mem : x' ∈ Set.Icc (popMedian μ - r) (popMedian μ + r) :=
        ⟨(sub_le_self _ hμ.r_pos.le).trans hlt'.le, min_le_right _ _⟩
      have hs0 : μ.real {x'} = 0 := by
        rw [measureReal_def, hμ.measure_singleton_eq_zero_of_mem hx'mem, ENNReal.toReal_zero]
      have hIio_x' : μ.real (Set.Iio x') = ProbabilityTheory.cdf μ x' := by
        have huni : Set.Iio x' ∪ {x'} = Set.Iic x' := by
          ext y; simp [le_iff_lt_or_eq]
        have hdisj : Disjoint (Set.Iio x') ({x'} : Set ℝ) := Set.disjoint_left.mpr fun y hy1 hy2 ↦
          by rw [Set.mem_singleton_iff] at hy2; linarith [Set.mem_Iio.mp hy1]
        rw [ProbabilityTheory.cdf_eq_real, ← huni,
          measureReal_union hdisj (measurableSet_singleton x'), hs0, add_zero]
      have hIio_mono : μ.real (Set.Iio x') ≤ μ.real (Set.Iio x) :=
        measureReal_mono (Set.Iio_subset_Iio (min_le_left x (popMedian μ + r)))
      linarith [hμ.cdf_med]
  · rintro rfl
    have hm_mem : popMedian μ ∈ Set.Icc (popMedian μ - r) (popMedian μ + r) :=
      ⟨sub_le_self _ hμ.r_pos.le, le_add_of_nonneg_right hμ.r_pos.le⟩
    have hs0 : μ.real {popMedian μ} = 0 := by
      rw [measureReal_def, hμ.measure_singleton_eq_zero_of_mem hm_mem, ENNReal.toReal_zero]
    have hIic : μ.real (Set.Iic (popMedian μ)) = 1 / 2 := by
      rw [← ProbabilityTheory.cdf_eq_real, hμ.cdf_med]
    have hIio : μ.real (Set.Iio (popMedian μ)) = 1 / 2 := by
      have huni : Set.Iio (popMedian μ) ∪ {popMedian μ} = Set.Iic (popMedian μ) := by
        ext y; simp [le_iff_lt_or_eq]
      have hdisj : Disjoint (Set.Iio (popMedian μ)) ({popMedian μ} : Set ℝ) :=
        Set.disjoint_left.mpr fun y hy1 hy2 ↦
          by rw [Set.mem_singleton_iff] at hy2; linarith [Set.mem_Iio.mp hy1]
      rw [← hIic, ← huni, measureReal_union hdisj (measurableSet_singleton _), hs0, add_zero]
    have hIci : μ.real (Set.Ici (popMedian μ)) = 1 / 2 := by
      have hc : (Set.Iio (popMedian μ))ᶜ = Set.Ici (popMedian μ) := Set.compl_Iio
      have hcomp := probReal_compl_eq_one_sub (μ := μ) (measurableSet_Iio (a := popMedian μ))
      rw [hc] at hcomp
      linarith
    exact ⟨le_of_eq hIic.symm, le_of_eq hIci.symm⟩

/-- Non-vacuity witness: `TauCeti.Probability.uniformMeasure (-r) r` is `(L, R, r)`-admissible
for every `L, R, r > 0` with `L * r ≤ 1 / 2`, with `popMedian = 0`. -/
lemma isAdmissibleDist_uniformMeasure_neg_self {L R r : ℝ} (hL : 0 < L) (hR : 0 < R) (hr : 0 < r)
    (hLr : L * r ≤ 1 / 2) :
    IsAdmissibleDist L R r (TauCeti.Probability.uniformMeasure (-r) r) ∧
      popMedian (TauCeti.Probability.uniformMeasure (-r) r) = 0 := by
  have hlt : -r < r := by linarith
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-r) r) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hlt
  have hcdf0 : ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure (-r) r) 0 = 1 / 2 := by
    rw [TauCeti.Probability.cdf_uniformMeasure hlt 0]
    split_ifs with h1 h2
    · linarith
    · linarith
    · field_simp [hr.ne']; ring
  refine isAdmissibleDist_of_median hL hR hr hLr ⟨neg_nonpos.mpr hR.le, hR.le⟩ hcdf0 ?_
  refine ⟨fun _ ↦ (2 * r)⁻¹, measurable_const, fun _ _ ↦ ?_, ?_⟩
  · have h2r : 0 < 2 * r := by linarith
    rw [← one_div, le_div_iff₀ h2r]
    linarith
  · rw [TauCeti.Probability.uniformMeasure_eq_withDensity, zero_sub, zero_add]
    have hset : Set.Ioc (-r) r =ᵐ[volume] Set.Icc (-r) r := Ioc_ae_eq_Icc
    have h1 : volume.withDensity (fun x ↦ pdf.uniformPDF (Set.Ioc (-r) r) x volume) =
        volume.withDensity
          ((Set.Icc (-r) r).indicator fun _ ↦ ENNReal.ofReal (2 * r)⁻¹) := by
      refine withDensity_congr_ae ?_
      filter_upwards [hset.mem_iff] with x hx
      rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
      by_cases hx_cc : x ∈ Set.Icc (-r) r
      · have hx_oc : x ∈ Set.Ioc (-r) r := hx.mpr hx_cc
        rw [TauCeti.Probability.uniformPDFReal_of_mem hx_oc, Set.indicator_of_mem hx_cc]
        congr 1; ring_nf
      · have hx_noc : x ∉ Set.Ioc (-r) r := fun h ↦ hx_cc (hx.mp h)
        rw [TauCeti.Probability.uniformPDFReal_of_notMem hx_noc, Set.indicator_of_notMem hx_cc,
          ENNReal.ofReal_zero]
    rw [h1, restrict_withDensity measurableSet_Icc]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Set.indicator_of_mem hx]

end AdmissibleDistributions

/-! ### Randomized Algorithms, Minimax Risk, and Sample Complexity -/

section MinimaxRisk

/-- A measurable randomized algorithm on `n`-sample inputs (`A : (Fin n → ℝ) → Measure ℝ`),
taking probability-measure values and measurable in the Giry monad sigma-algebra (preventing
Bochner-integral totalization on non-measurable maps). -/
def IsRandomizedAlg {n : ℕ} (A : (Fin n → ℝ) → Measure ℝ) : Prop :=
  (∀ x, IsProbabilityMeasure (A x)) ∧ Measurable A

/-- Characterization of `IsRandomizedAlg`. -/
lemma isRandomizedAlg_iff {n : ℕ} (A : (Fin n → ℝ) → Measure ℝ) :
    IsRandomizedAlg A ↔ (∀ x, IsProbabilityMeasure (A x)) ∧ Measurable A := by
  rw [IsRandomizedAlg]

/-- View a measurable randomized algorithm as a Markov kernel `(Fin n → ℝ) → ℝ`. -/
noncomputable def IsRandomizedAlg.toKernel {n : ℕ} {A : (Fin n → ℝ) → Measure ℝ}
    (hA : IsRandomizedAlg A) : Kernel (Fin n → ℝ) ℝ where
  toFun := A
  measurable' := hA.2

/-- Pointwise evaluation of `IsRandomizedAlg.toKernel`. -/
@[simp]
lemma IsRandomizedAlg.toKernel_apply {n : ℕ} {A : (Fin n → ℝ) → Measure ℝ}
    (hA : IsRandomizedAlg A) (x : Fin n → ℝ) :
    hA.toKernel x = A x := by
  rfl

/-- `IsRandomizedAlg.toKernel` is a Markov kernel. -/
instance IsRandomizedAlg.isMarkovKernel_toKernel {n : ℕ} {A : (Fin n → ℝ) → Measure ℝ}
    (hA : IsRandomizedAlg A) : IsMarkovKernel hA.toKernel :=
  ⟨fun x ↦ hA.1 x⟩

/-- A pure `ε`-differentially private randomized algorithm (`Definition 1.1` + measurability). -/
def IsPureDPAlg {n : ℕ} (A : (Fin n → ℝ) → Measure ℝ) (ε : ℝ) : Prop :=
  IsRandomizedAlg A ∧ InformationTheory.IsDifferentiallyPrivate A ε 0

/-- Characterization of `IsPureDPAlg`. -/
lemma isPureDPAlg_iff {n : ℕ} (A : (Fin n → ℝ) → Measure ℝ) (ε : ℝ) :
    IsPureDPAlg A ε ↔ IsRandomizedAlg A ∧ InformationTheory.IsDifferentiallyPrivate A ε 0 := by
  rw [IsPureDPAlg]

/-- Error probability `ℙ_{X ~ μ^{⊗ n}}[ |A(X) - popMedian μ| ≥ α ]` via Giry-monad composition.
-/
noncomputable def estRisk {n : ℕ} (μ : Measure ℝ) (A : (Fin n → ℝ) → Measure ℝ)
    (α : ℝ) : ℝ :=
  ((Measure.pi fun _ : Fin n ↦ μ).bind A).real {ω : ℝ | α ≤ |ω - popMedian μ|}

/-- Unfolding formula for `estRisk`. -/
lemma estRisk_def {n : ℕ} (μ : Measure ℝ) (A : (Fin n → ℝ) → Measure ℝ) (α : ℝ) :
    estRisk μ A α =
      ((Measure.pi fun _ : Fin n ↦ μ).bind A).real {ω : ℝ | α ≤ |ω - popMedian μ|} := by
  rw [estRisk]

/-- `estRisk` is always nonnegative. -/
lemma estRisk_nonneg {n : ℕ} (μ : Measure ℝ) (A : (Fin n → ℝ) → Measure ℝ) (α : ℝ) :
    0 ≤ estRisk μ A α :=
  measureReal_nonneg

/-- `estRisk` is at most `1` whenever `μ` is a probability measure and `A` is a randomized
algorithm. -/
lemma estRisk_le_one {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {A : (Fin n → ℝ) → Measure ℝ} (hA : IsRandomizedAlg A) (α : ℝ) :
    estRisk μ A α ≤ 1 := by
  have hcomp : (Measure.pi fun _ : Fin n ↦ μ).bind A =
      hA.toKernel ∘ₘ (Measure.pi fun _ : Fin n ↦ μ) :=
    rfl
  rw [estRisk_def, hcomp]
  exact measureReal_le_one

private lemma measurableSet_abs_sub_ge (m α : ℝ) :
    MeasurableSet {ω : ℝ | α ≤ |ω - m|} :=
  measurableSet_le measurable_const (continuous_abs.measurable.comp (measurable_id.sub_const m))

/-- For a randomized algorithm `A` and probability measure `μ`, `estRisk μ A α` equals the i.i.d.
product expectation `∫ x, (A x).real {ω | α ≤ |ω - popMedian μ|} ∂μ^{⊗ n}`. -/
lemma estRisk_eq_integral {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {A : (Fin n → ℝ) → Measure ℝ} (hA : IsRandomizedAlg A) (α : ℝ) :
    estRisk μ A α =
      ∫ x : Fin n → ℝ, (A x).real {ω : ℝ | α ≤ |ω - popMedian μ|}
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  let S : Set ℝ := {ω : ℝ | α ≤ |ω - popMedian μ|}
  have hS : MeasurableSet S := measurableSet_abs_sub_ge (popMedian μ) α
  have hcomp : P.bind A = hA.toKernel ∘ₘ P := rfl
  have _ : IsProbabilityMeasure (P.bind A) := by rw [hcomp]; infer_instance
  rw [estRisk_def, measureReal_def, Measure.bind_apply hS hA.2.aemeasurable]
  have hf_meas : Measurable fun x : Fin n → ℝ ↦ (A x).real S :=
    ((Measure.measurable_coe hS).comp hA.2).ennreal_toReal
  have hf_int : Integrable (fun x : Fin n → ℝ ↦ (A x).real S) P := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all P fun x ↦ ?_)
    have _ : IsProbabilityMeasure (A x) := hA.1 x
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hlint : ∫⁻ x : Fin n → ℝ, A x S ∂P =
      ∫⁻ x : Fin n → ℝ, ENNReal.ofReal ((A x).real S) ∂P := by
    refine lintegral_congr fun x ↦ ?_
    have _ : IsProbabilityMeasure (A x) := hA.1 x
    exact (ofReal_measureReal).symm
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all P fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

/-- Pure `ε`-private minimax median estimation risk (`Eq. (3.1)`):
`⨅ A (ε-DP), ⨆ μ ((L, R, r)-admissible), estRisk μ A α`. -/
noncomputable def minimaxRisk (n : ℕ) (ε L R r α : ℝ) : ℝ :=
  ⨅ A : {A : (Fin n → ℝ) → Measure ℝ // IsPureDPAlg A ε},
    ⨆ μ : {μ : Measure ℝ // IsAdmissibleDist L R r μ}, estRisk μ.1 A.1 α

/-- Unfolding formula for `minimaxRisk`. -/
lemma minimaxRisk_def (n : ℕ) (ε L R r α : ℝ) :
    minimaxRisk n ε L R r α =
      ⨅ A : {A : (Fin n → ℝ) → Measure ℝ // IsPureDPAlg A ε},
        ⨆ μ : {μ : Measure ℝ // IsAdmissibleDist L R r μ}, estRisk μ.1 A.1 α := by
  rw [minimaxRisk]

/-- Upper-bound helper for `minimaxRisk`: displaying a single `ε`-DP algorithm `A` whose worst-case
risk across all `(L, R, r)`-admissible distributions is at most `β` implies
`minimaxRisk n ε L R r α ≤ β`. -/
lemma minimaxRisk_le_of_exists {n : ℕ} {ε L R r α β : ℝ} (hL : 0 < L) (hR : 0 < R) (hr : 0 < r)
    (hLr : L * r ≤ 1 / 2)
    (hEx : ∃ A : (Fin n → ℝ) → Measure ℝ, IsPureDPAlg A ε ∧
      ∀ μ : Measure ℝ, IsAdmissibleDist L R r μ → estRisk μ A α ≤ β) :
    minimaxRisk n ε L R r α ≤ β := by
  obtain ⟨A, hA_DP, hA_risk⟩ := hEx
  obtain ⟨hAdm₀, _⟩ := isAdmissibleDist_uniformMeasure_neg_self hL hR hr hLr
  have : Nonempty {μ : Measure ℝ // IsAdmissibleDist L R r μ} := ⟨⟨_, hAdm₀⟩⟩
  have hBddSup : ∀ B : {A : (Fin n → ℝ) → Measure ℝ // IsPureDPAlg A ε},
      BddAbove (Set.range fun μ : {μ : Measure ℝ // IsAdmissibleDist L R r μ} ↦
        estRisk μ.1 B.1 α) := by
    rintro ⟨B, hB⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨μ, hμ⟩, rfl⟩
    have _ := hμ.prob
    exact estRisk_le_one hB.1 α
  have hBddInf : BddBelow (Set.range fun B : {A : (Fin n → ℝ) → Measure ℝ // IsPureDPAlg A ε} ↦
      ⨆ μ : {μ : Measure ℝ // IsAdmissibleDist L R r μ}, estRisk μ.1 B.1 α) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨B, rfl⟩
    exact le_ciSup_of_le (hBddSup B) ⟨_, hAdm₀⟩ (estRisk_nonneg _ _ _)
  rw [minimaxRisk_def]
  refine (ciInf_le hBddInf ⟨A, hA_DP⟩).trans ?_
  exact ciSup_le fun ⟨μ, hμ⟩ ↦ hA_risk μ hμ

/-- Lower-bound helper for `minimaxRisk`: if every `ε`-DP algorithm has risk `≥ b` on some
`(L, R, r)`-admissible distribution, then `b ≤ minimaxRisk n ε L R r α`. -/
lemma le_minimaxRisk_of_forall {n : ℕ} {ε L R r α b : ℝ} (hε : 0 ≤ ε)
    (hAll : ∀ A : (Fin n → ℝ) → Measure ℝ, IsPureDPAlg A ε →
      ∃ μ : Measure ℝ, IsAdmissibleDist L R r μ ∧ b ≤ estRisk μ A α) :
    b ≤ minimaxRisk n ε L R r α := by
  have hA₀ : IsPureDPAlg (fun _ : Fin n → ℝ ↦ Measure.dirac (0 : ℝ)) ε :=
    ⟨⟨fun _ ↦ inferInstance, measurable_const⟩,
      (InformationTheory.isDifferentiallyPrivate_const _).mono hε le_rfl⟩
  have : Nonempty {A : (Fin n → ℝ) → Measure ℝ // IsPureDPAlg A ε} := ⟨⟨_, hA₀⟩⟩
  rw [minimaxRisk_def]
  refine le_ciInf fun ⟨A, hA⟩ ↦ ?_
  obtain ⟨μ, hμ, hrisk⟩ := hAll A hA
  have hBddSup : BddAbove (Set.range fun ν : {ν : Measure ℝ // IsAdmissibleDist L R r ν} ↦
      estRisk ν.1 A α) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨⟨ν, hν⟩, rfl⟩
    have _ := hν.prob
    exact estRisk_le_one hA.1 α
  exact hrisk.trans (le_ciSup hBddSup ⟨μ, hμ⟩)

/-- Sample complexity `n_sc(α, β, R, L, r, ε)` (`Eq. (3.2)`). -/
noncomputable def sampleComplexity (α β R L r ε : ℝ) : ℕ :=
  sInf {n : ℕ | minimaxRisk n ε L R r α ≤ β}

/-- Unfolding formula for `sampleComplexity`. -/
lemma sampleComplexity_def (α β R L r ε : ℝ) :
    sampleComplexity α β R L r ε = sInf {n : ℕ | minimaxRisk n ε L R r α ≤ β} := by
  rw [sampleComplexity]

end MinimaxRisk

/-! ### Typical Sets, Flattened-Laplace Mechanism, and Extended Density Mechanism -/

section Mechanisms

/-- Support domain `[-R - 4 * C * r, R + 4 * C * r]` (`I` in `Eq. (3.4)`). -/
def mechDomain (R C r : ℝ) : Set ℝ :=
  Set.Icc (-R - 4 * C * r) (R + 4 * C * r)

/-- Unfolding formula for `mechDomain`. -/
lemma mechDomain_def (R C r : ℝ) :
    mechDomain R C r = Set.Icc (-R - 4 * C * r) (R + 4 * C * r) := by
  rw [mechDomain]

/-- `mechDomain` is measurable. -/
lemma measurableSet_mechDomain (R C r : ℝ) : MeasurableSet (mechDomain R C r) := by
  rw [mechDomain_def]
  exact measurableSet_Icc

/-- Repaired rank-based typical set `H_C ⊆ Fin n → ℝ`: requires `leftMedian X ∈ [-R - r/2, R + r/2]`
and bounded order-statistic spacings `X_{(ℓ + κ)} - X_{(ℓ)} ≤ κ C / (L n)` and
`X_{(ℓ)} - X_{(ℓ - κ)} ≤ κ C / (L n)` for all `1 ≤ κ ≤ L n r / (2 C)`. This repairs the
tie-sensitivity flaw in the closed-interval counts of `MainStatistical.tex:29-35`. -/
noncomputable def repTypicalSet (L R r C : ℝ) (n : ℕ) [NeZero n] : Set (Fin n → ℝ) :=
  let ℓ := (n - 1) / 2
  {X | leftMedian X ∈ Set.Icc (-R - r / 2) (R + r / 2) ∧
    ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L * (n : ℝ) * r / (2 * C) →
      (∀ hR : ℓ + κ < n,
        TauCeti.orderStatistic ⟨ℓ + κ, hR⟩ X - leftMedian X ≤
          (κ : ℝ) * C / (L * (n : ℝ))) ∧
      (∀ _hL : κ ≤ ℓ,
        leftMedian X -
            TauCeti.orderStatistic ⟨ℓ - κ, by have := NeZero.pos n; omega⟩ X ≤
          (κ : ℝ) * C / (L * (n : ℝ)))}

/-- Membership characterization of `repTypicalSet`. -/
lemma mem_repTypicalSet_iff {L R r C : ℝ} {n : ℕ} [NeZero n] {X : Fin n → ℝ} :
    X ∈ repTypicalSet L R r C n ↔
      leftMedian X ∈ Set.Icc (-R - r / 2) (R + r / 2) ∧
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L * (n : ℝ) * r / (2 * C) →
          (∀ hR : (n - 1) / 2 + κ < n,
            TauCeti.orderStatistic ⟨(n - 1) / 2 + κ, hR⟩ X - leftMedian X ≤
              (κ : ℝ) * C / (L * (n : ℝ))) ∧
          (∀ _hL : κ ≤ (n - 1) / 2,
            leftMedian X -
                TauCeti.orderStatistic ⟨(n - 1) / 2 - κ, by have := NeZero.pos n; omega⟩ X ≤
              (κ : ℝ) * C / (L * (n : ℝ))) := by
  rw [repTypicalSet]
  rfl

/-- Constant zero vector lies in `repTypicalSet` whenever `0 < L`, `0 < R`, `0 < r`, `0 < C`. -/
lemma zero_mem_repTypicalSet {L R r C : ℝ} (hL : 0 < L) (hR : 0 < R) (hr : 0 < r)
    (hC : 0 < C) (n : ℕ) [NeZero n] :
    (0 : Fin n → ℝ) ∈ repTypicalSet L R r C n := by
  refine mem_repTypicalSet_iff.mpr ⟨?_, ?_⟩
  · change leftMedian (fun _ : Fin n ↦ (0 : ℝ)) ∈ _
    rw [leftMedian_const]
    exact ⟨by linarith, by linarith⟩
  · intro κ _ _
    have hc : ∀ k : Fin n, TauCeti.orderStatistic k (0 : Fin n → ℝ) = 0 := fun k ↦ by
      change TauCeti.orderStatistic k (fun _ : Fin n ↦ (0 : ℝ)) = 0
      simp [TauCeti.orderStatistic_def]
    have hm : leftMedian (0 : Fin n → ℝ) = 0 := by
      change leftMedian (fun _ : Fin n ↦ (0 : ℝ)) = 0
      exact leftMedian_const 0
    have hnn : 0 ≤ (κ : ℝ) * C / (L * (n : ℝ)) := by positivity
    refine ⟨fun hR ↦ by rw [hc, hm, sub_self]; exact hnn,
      fun _hL ↦ by rw [hc, hm, sub_self]; exact hnn⟩

/-- Literal closed-interval typical set from `MainStatistical.tex:29-35`, retained for `Errata.lean`
counterexamples. -/
noncomputable def paperTypicalSet (L R r C : ℝ) (n : ℕ) [NeZero n] : Set (Fin n → ℝ) :=
  {X | leftMedian X ∈ Set.Icc (-R - r / 2) (R + r / 2) ∧
    ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L * (n : ℝ) * r / (2 * C) →
      (κ + 1 ≤ (Finset.univ.filter fun i : Fin n ↦
        X i - leftMedian X ∈ Set.Icc 0 ((κ : ℝ) * C / (L * (n : ℝ)))).card) ∧
      (κ + 1 ≤ (Finset.univ.filter fun i : Fin n ↦
        leftMedian X - X i ∈ Set.Icc 0 ((κ : ℝ) * C / (L * (n : ℝ)))).card)}

/-- Membership characterization of `paperTypicalSet`. -/
lemma mem_paperTypicalSet_iff {L R r C : ℝ} {n : ℕ} [NeZero n] {X : Fin n → ℝ} :
    X ∈ paperTypicalSet L R r C n ↔
      leftMedian X ∈ Set.Icc (-R - r / 2) (R + r / 2) ∧
        ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L * (n : ℝ) * r / (2 * C) →
          (κ + 1 ≤ (Finset.univ.filter fun i : Fin n ↦
            X i - leftMedian X ∈ Set.Icc 0 ((κ : ℝ) * C / (L * (n : ℝ)))).card) ∧
          (κ + 1 ≤ (Finset.univ.filter fun i : Fin n ↦
            leftMedian X - X i ∈ Set.Icc 0 ((κ : ℝ) * C / (L * (n : ℝ)))).card) := by
  rw [paperTypicalSet]
  rfl

/-- Flattened-Laplace unnormalized kernel `exp(-(ε / 4) * min (slope * |m - ω|) cap)`. -/
noncomputable def flattenedScore (slope cap ε m ω : ℝ) : ℝ :=
  Real.exp (-(ε / 4) * min (slope * |m - ω|) cap)

/-- Unfolding formula for `flattenedScore`. -/
lemma flattenedScore_def (slope cap ε m ω : ℝ) :
    flattenedScore slope cap ε m ω = Real.exp (-(ε / 4) * min (slope * |m - ω|) cap) := by
  rw [flattenedScore]

/-- Unnormalized density of the repaired flattened-Laplace restricted mechanism (`Eq. (3.4)` with
cap `L * r * n / (2 * C)`), supported on `mechDomain R C r`. -/
noncomputable def restrictedScore (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) (ω : ℝ) : ℝ :=
  (mechDomain R C r).indicator
    (flattenedScore (L * (n : ℝ) / (3 * C)) (L * r * (n : ℝ) / (2 * C)) ε (leftMedian X)) ω

/-- Unfolding formula for `restrictedScore`. -/
lemma restrictedScore_def (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) (ω : ℝ) :
    restrictedScore L R r C ε n X ω =
      (mechDomain R C r).indicator
        (flattenedScore (L * (n : ℝ) / (3 * C)) (L * r * (n : ℝ) / (2 * C)) ε (leftMedian X))
        ω := by
  rw [restrictedScore]

/-- Normalizing constant `Z_hat` of `restrictedScore` over `mechDomain R C r`. -/
noncomputable def restrictedNormConst (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) : ℝ :=
  ∫ ω in mechDomain R C r, restrictedScore L R r C ε n X ω

/-- Unfolding formula for `restrictedNormConst`. -/
lemma restrictedNormConst_def (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) :
    restrictedNormConst L R r C ε n X =
      ∫ ω in mechDomain R C r, restrictedScore L R r C ε n X ω := by
  rw [restrictedNormConst]

/-- Restricted flattened-Laplace probability distribution `A_hat(X)` on `ℝ`. -/
noncomputable def restrictedMech (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) : Measure ℝ :=
  (ENNReal.ofReal (restrictedNormConst L R r C ε n X))⁻¹ •
    volume.withDensity fun ω ↦ ENNReal.ofReal (restrictedScore L R r C ε n X ω)

/-- Unfolding formula for `restrictedMech`. -/
lemma restrictedMech_def (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) :
    restrictedMech L R r C ε n X =
      (ENNReal.ofReal (restrictedNormConst L R r C ε n X))⁻¹ •
        volume.withDensity fun ω ↦ ENNReal.ofReal (restrictedScore L R r C ε n X ω) := by
  rw [restrictedMech]

/-- Exponent inside the explicit Extension Lemma density (`Eq. (3.6)` / `Alg. 1`), defined as the
infimum over `X' ∈ repTypicalSet L R r C n`. -/
noncomputable def unnormalizedExponent (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) (ω : ℝ) : ℝ :=
  ⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
    (ε / 2) * (hammingDist X X'.1 : ℝ) -
      (ε / 4) * min ((L * (n : ℝ) / (3 * C)) * |leftMedian X'.1 - ω|)
        (L * r * (n : ℝ) / (2 * C))

/-- Unfolding formula for `unnormalizedExponent`. -/
lemma unnormalizedExponent_def (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) (ω : ℝ) :
    unnormalizedExponent L R r C ε n X ω =
      ⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
        (ε / 2) * (hammingDist X X'.1 : ℝ) -
          (ε / 4) * min ((L * (n : ℝ) / (3 * C)) * |leftMedian X'.1 - ω|)
            (L * r * (n : ℝ) / (2 * C)) := by
  rw [unnormalizedExponent]

/-- Unnormalized density `UnNormalized(X, ω)` of `explicitExtendedMech` (`MainAlgorithm.tex:48`),
supported on `mechDomain R C r`. -/
noncomputable def unnormalizedDensity (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) (ω : ℝ) : ℝ :=
  (mechDomain R C r).indicator (fun ω ↦ Real.exp (unnormalizedExponent L R r C ε n X ω)) ω

/-- Unfolding formula for `unnormalizedDensity`. -/
lemma unnormalizedDensity_def (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) (ω : ℝ) :
    unnormalizedDensity L R r C ε n X ω =
      (mechDomain R C r).indicator (fun ω ↦ Real.exp (unnormalizedExponent L R r C ε n X ω))
        ω := by
  rw [unnormalizedDensity]

/-- Normalizing constant `Z_X` of `unnormalizedDensity` over `mechDomain R C r`. -/
noncomputable def extendedNormConst (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) : ℝ :=
  ∫ ω in mechDomain R C r, unnormalizedDensity L R r C ε n X ω

/-- Unfolding formula for `extendedNormConst`. -/
lemma extendedNormConst_def (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) :
    extendedNormConst L R r C ε n X =
      ∫ ω in mechDomain R C r, unnormalizedDensity L R r C ε n X ω := by
  rw [extendedNormConst]

/-- Explicit extended `ε`-differentially private mechanism `A(X)` (`Eq. (3.6)` / `Eq. (A.6)`). -/
noncomputable def explicitExtendedMech (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) : Measure ℝ :=
  (ENNReal.ofReal (extendedNormConst L R r C ε n X))⁻¹ •
    volume.withDensity fun ω ↦ ENNReal.ofReal (unnormalizedDensity L R r C ε n X ω)

/-- Unfolding formula for `explicitExtendedMech`. -/
lemma explicitExtendedMech_def (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) :
    explicitExtendedMech L R r C ε n X =
      (ENNReal.ofReal (extendedNormConst L R r C ε n X))⁻¹ •
        volume.withDensity fun ω ↦ ENNReal.ofReal (unnormalizedDensity L R r C ε n X ω) := by
  rw [explicitExtendedMech]

end Mechanisms

end Papers.arxiv_2011_06202
