module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. van Waaij, B. J. K. Kleijn, "Uncertainty
   quantification in the stochastic block model with an unknown number of classes",
   arXiv:2005.01362 (arXiv:2005.01362v1), https://arxiv.org/abs/2005.01362. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Inhomogeneous
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2005_01362.LabelPartitions

import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Order.Partition.Finpartition

/-!
# Stochastic Block Model Parameter Collections, Sampling Law, and Recovery Definitions

This module formalizes the level-wise and total partition parameter spaces, class-size assumptions,
planted multi-section stochastic block model sampling law, Erdős–Rényi specializations, and
community recovery definitions from Section 2 of van Waaij and Kleijn (`arXiv:2005.01362v1`) under
standard Lean axioms:

1. **Level-wise and total parameter collections**: `activeLevels` ($\mathcal{L}_n$),
   `thetaAtLevel` ($\Theta_{n,\ell}$), `thetaTotal` ($\Theta_n$), `minClassSize`
   ($m_{n,\ell,\min}$), `maxClassSize` ($m_{n,\ell,\max}$), `IsOrderedBlockSizes`, and
   `IsHalfBalancedBlockSizes`.
2. **SBM edge probabilities, sampling measure, and likelihood**: `sbmEdgeProb`, `sbmMeasure` on
   `SimpleGraph (Fin n)` via `SimpleGraph.inhomogeneousRandomMeasure`, `sbmLikelihood`, and
   reductions to the Erdős–Rényi graph `G(Fin n, p)` when $p = q$ or $\ell = 1$.
3. **Frequentist recovery notions**: `RecoversExactly`, `RecoversCount`, `RecoversAlmostExactly`,
   and `RecoversPartially`.

## Main declarations

- `Papers.arxiv_2005_01362.activeLevels`,
  `Papers.arxiv_2005_01362.thetaAtLevel`,
  `Papers.arxiv_2005_01362.thetaTotal`,
  `Papers.arxiv_2005_01362.minClassSize`,
  `Papers.arxiv_2005_01362.maxClassSize`,
  `Papers.arxiv_2005_01362.IsOrderedBlockSizes`,
  `Papers.arxiv_2005_01362.IsHalfBalancedBlockSizes`.
- `Papers.arxiv_2005_01362.sbmEdgeProb`,
  `Papers.arxiv_2005_01362.sbmMeasure`,
  `Papers.arxiv_2005_01362.sbmLikelihood`,
  `Papers.arxiv_2005_01362.sbmMeasure_eq_binomialRandom_of_eq`,
  `Papers.arxiv_2005_01362.sbmMeasure_top_eq_binomialRandom`.
- `Papers.arxiv_2005_01362.RecoversExactly`,
  `Papers.arxiv_2005_01362.RecoversCount`,
  `Papers.arxiv_2005_01362.RecoversAlmostExactly`,
  `Papers.arxiv_2005_01362.RecoversPartially`.

## Source correspondence

- `hierarchicalprior.tex`: Section 2 (Equations (1)–(2), Assumption 2.1, Definitions 2.2–2.3) and
  Section 4 (Assumption 4.2).
-/

public section

namespace Papers.arxiv_2005_01362

open Finset Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Topology

/-! ### 1. Parameter collections, extremal block sizes, and ordering/balance assumptions -/

section ParameterCollections

/-- Active class-count index set $\mathcal{L}_n = \{\ell \in \{1, \dots, n\} : M_{n,\ell} \neq
\varnothing\}$. -/
noncomputable def activeLevels (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter fun ℓ ↦ (M ℓ).Nonempty

@[simp]
theorem mem_activeLevels_iff {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)} {ℓ : ℕ} :
    ℓ ∈ activeLevels n M ↔ ℓ ∈ Finset.Icc 1 n ∧ (M ℓ).Nonempty := by
  classical
  simp [activeLevels]

/-- Closure of `activeLevels` under `min`. -/
theorem min_mem_activeLevels {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)} {ℓ₁ ℓ₂ : ℕ}
    (h₁ : ℓ₁ ∈ activeLevels n M) (h₂ : ℓ₂ ∈ activeLevels n M) :
    min ℓ₁ ℓ₂ ∈ activeLevels n M := by
  rcases min_choice ℓ₁ ℓ₂ with h | h <;> simp [h, h₁, h₂]

/-- Closure of `activeLevels` under `max`. -/
theorem max_mem_activeLevels {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)} {ℓ₁ ℓ₂ : ℕ}
    (h₁ : ℓ₁ ∈ activeLevels n M) (h₂ : ℓ₂ ∈ activeLevels n M) :
    max ℓ₁ ℓ₂ ∈ activeLevels n M := by
  rcases max_choice ℓ₁ ℓ₂ with h | h <;> simp [h, h₁, h₂]

/-- When `1 ≤ n` and every vector in `M ℓ` is a valid class-size vector, nonemptiness of `M ℓ`
automatically places `ℓ` in `activeLevels n M`. -/
theorem mem_activeLevels_of_nonempty {n : ℕ} (hn : 1 ≤ n)
    {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ : ℕ} (hne : (M ℓ).Nonempty) :
    ℓ ∈ activeLevels n M := by
  obtain ⟨m, hm⟩ := hne
  have hvec := isClassSizeVector_iff.mp (hM ℓ m hm)
  have hℓ_le : ℓ ≤ n := by
    calc ℓ = ∑ _a : Fin ℓ, 1 := by simp
      _ ≤ ∑ a : Fin ℓ, m a := Finset.sum_le_sum fun a _ ↦ hvec.1 a
      _ = n := hvec.2.2
  have hℓ_pos : 1 ≤ ℓ := by
    by_contra h0
    have hzero : ℓ = 0 := by omega
    subst hzero
    have := hvec.2.2
    simp at this
    omega
  exact mem_activeLevels_iff.mpr ⟨Finset.mem_Icc.mpr ⟨hℓ_pos, hℓ_le⟩, ⟨m, hm⟩⟩

/-- Level-$\ell$ partition parameter space $\Theta_{n,\ell} = \bigcup_{\bm m \in M_{n,\ell}}
\Theta_{\bm m}$. -/
noncomputable def thetaAtLevel (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) (ℓ : ℕ) :
    Finset (Finpartition (Finset.univ : Finset (Fin n))) :=
  (M ℓ).biUnion partTheta

@[simp]
theorem mem_thetaAtLevel_iff {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)} {ℓ : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} :
    P ∈ thetaAtLevel n M ℓ ↔ ∃ m ∈ M ℓ, P ∈ partTheta m := by
  simp [thetaAtLevel]

/-- Every partition in `thetaAtLevel n M ℓ` has `ℓ` parts when `M` consists of valid class-size
vectors. -/
theorem card_parts_of_mem_thetaAtLevel {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : P ∈ thetaAtLevel n M ℓ) :
    P.parts.card = ℓ := by
  obtain ⟨m, hm, hPm⟩ := mem_thetaAtLevel_iff.mp hP
  exact card_parts_of_mem_partTheta (isClassSizeVector_iff.mp (hM ℓ m hm)).1 hPm

/-- Level parameter spaces `thetaAtLevel n M ℓ₁` and `thetaAtLevel n M ℓ₂` are disjoint whenever
`ℓ₁ ≠ ℓ₂`. -/
theorem disjoint_thetaAtLevel {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ₁ ℓ₂ : ℕ} (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (thetaAtLevel n M ℓ₁) (thetaAtLevel n M ℓ₂) := by
  rw [Finset.disjoint_left]
  intro P hP1 hP2
  exact hne ((card_parts_of_mem_thetaAtLevel hM hP1).symm.trans
    (card_parts_of_mem_thetaAtLevel hM hP2))

/-- Total parameter space $\Theta_n = \bigcup_{\ell \in \mathcal{L}_n} \Theta_{n,\ell}$. -/
noncomputable def thetaTotal (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) :
    Finset (Finpartition (Finset.univ : Finset (Fin n))) :=
  (activeLevels n M).biUnion (thetaAtLevel n M)

@[simp]
theorem mem_thetaTotal_iff {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    {P : Finpartition (Finset.univ : Finset (Fin n))} :
    P ∈ thetaTotal n M ↔ ∃ ℓ ∈ activeLevels n M, P ∈ thetaAtLevel n M ℓ := by
  simp [thetaTotal]

/-- Inclusion of `thetaAtLevel n M ℓ` in `thetaTotal n M` for active levels `ℓ`. -/
theorem thetaAtLevel_subset_thetaTotal {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)} {ℓ : ℕ}
    (hℓ : ℓ ∈ activeLevels n M) :
    thetaAtLevel n M ℓ ⊆ thetaTotal n M :=
  Finset.subset_biUnion_of_mem (thetaAtLevel n M) hℓ

/-- Nonemptiness of `thetaAtLevel n M ℓ` for every `ℓ ∈ activeLevels n M`. -/
theorem nonempty_thetaAtLevel {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ : ℕ} (hℓ : ℓ ∈ activeLevels n M) :
    (thetaAtLevel n M ℓ).Nonempty := by
  obtain ⟨m, hm⟩ := (mem_activeLevels_iff.mp hℓ).2
  obtain ⟨P, hP⟩ := nonempty_partTheta_of_isClassSizeVector (hM ℓ m hm)
  exact ⟨P, mem_thetaAtLevel_iff.mpr ⟨m, hm, hP⟩⟩

/-- At `ℓ = 1` (with `1 ∈ activeLevels n M`), `thetaAtLevel n M 1` is a singleton `{P₀}` (namely
`{⊤}`). -/
theorem thetaAtLevel_one_eq_singleton {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m)
    {P₀ : Finpartition (Finset.univ : Finset (Fin n))}
    (h₁ : 1 ∈ activeLevels n M) (hP₀ : P₀ ∈ thetaAtLevel n M 1) :
    thetaAtLevel n M 1 = {P₀} := by
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (mem_activeLevels_iff.mp h₁).1).2
  have hne : (Finset.univ : Finset (Fin n)) ≠ ⊥ := by
    rw [Finset.bot_eq_empty, ne_eq, Finset.univ_eq_empty_iff, Fin.isEmpty_iff]; omega
  have hP₀_top : P₀ = ⊤ :=
    (Finpartition.card_parts_eq_one_iff hne).mp (card_parts_of_mem_thetaAtLevel hM hP₀)
  ext P
  simp only [Finset.mem_singleton]
  refine ⟨fun hP ↦ ?_, fun h ↦ h ▸ hP₀⟩
  have hP_top : P = ⊤ :=
    (Finpartition.card_parts_eq_one_iff hne).mp (card_parts_of_mem_thetaAtLevel hM hP)
  exact hP_top.trans hP₀_top.symm

/-- Guarded minimum class size $m_{n,\ell,\min}$ for `ℓ ∈ activeLevels n M`. -/
noncomputable def minClassSize {n : ℕ} (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) (ℓ : ℕ)
    (hℓ : ℓ ∈ activeLevels n M) : ℕ :=
  let hpos : 0 < ℓ := (Finset.mem_Icc.mp (mem_activeLevels_iff.mp hℓ).1).1
  ((M ℓ).image fun m ↦ m ⟨0, hpos⟩).min' ((mem_activeLevels_iff.mp hℓ).2.image _)

/-- Guarded maximum class size $m_{n,\ell,\max}$ for `ℓ ∈ activeLevels n M`. -/
noncomputable def maxClassSize {n : ℕ} (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) (ℓ : ℕ)
    (hℓ : ℓ ∈ activeLevels n M) : ℕ :=
  let hpos : 0 < ℓ := (Finset.mem_Icc.mp (mem_activeLevels_iff.mp hℓ).1).1
  ((M ℓ).image fun m ↦ m ⟨ℓ - 1, Nat.sub_lt hpos zero_lt_one⟩).max'
    ((mem_activeLevels_iff.mp hℓ).2.image _)

/-- Attainment witness for `minClassSize M ℓ hℓ`. -/
theorem exists_mem_eq_minClassSize {n : ℕ} (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) {ℓ : ℕ}
    (hℓ : ℓ ∈ activeLevels n M) :
    ∃ m ∈ M ℓ, m ⟨0, (Finset.mem_Icc.mp (mem_activeLevels_iff.mp hℓ).1).1⟩ =
      minClassSize M ℓ hℓ := by
  have hpos : 0 < ℓ := (Finset.mem_Icc.mp (mem_activeLevels_iff.mp hℓ).1).1
  exact Finset.mem_image.mp (Finset.min'_mem
    ((M ℓ).image fun m ↦ m ⟨0, hpos⟩) ((mem_activeLevels_iff.mp hℓ).2.image _))

/-- Attainment witness for `maxClassSize M ℓ hℓ`. -/
theorem exists_mem_eq_maxClassSize {n : ℕ} (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) {ℓ : ℕ}
    (hℓ : ℓ ∈ activeLevels n M) :
    ∃ m ∈ M ℓ,
      m ⟨ℓ - 1, Nat.sub_lt (Finset.mem_Icc.mp (mem_activeLevels_iff.mp hℓ).1).1 zero_lt_one⟩ =
        maxClassSize M ℓ hℓ := by
  have hpos : 0 < ℓ := (Finset.mem_Icc.mp (mem_activeLevels_iff.mp hℓ).1).1
  exact Finset.mem_image.mp (Finset.max'_mem
    ((M ℓ).image fun m ↦ m ⟨ℓ - 1, Nat.sub_lt hpos zero_lt_one⟩)
    ((mem_activeLevels_iff.mp hℓ).2.image _))

/-- Every coordinate `m a` of `m ∈ M ℓ` lies between `minClassSize M ℓ hℓ` and
`maxClassSize M ℓ hℓ`. -/
theorem minClassSize_le_and_le_maxClassSize {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ : ℕ} (hℓ : ℓ ∈ activeLevels n M)
    {m : Fin ℓ → ℕ} (hm : m ∈ M ℓ) (a : Fin ℓ) :
    minClassSize M ℓ hℓ ≤ m a ∧ m a ≤ maxClassSize M ℓ hℓ := by
  have hpos : 0 < ℓ := (Finset.mem_Icc.mp (mem_activeLevels_iff.mp hℓ).1).1
  have hmono := (isClassSizeVector_iff.mp (hM ℓ m hm)).2.1
  have h0 : (⟨0, hpos⟩ : Fin ℓ) ≤ a := Nat.zero_le a.1
  have hlast : a ≤ ⟨ℓ - 1, Nat.sub_lt hpos zero_lt_one⟩ := by
    change a.1 ≤ ℓ - 1; have := a.isLt; omega
  dsimp only [minClassSize, maxClassSize]
  have hmin : ((M ℓ).image fun m' ↦ m' ⟨0, hpos⟩).min'
      ((mem_activeLevels_iff.mp hℓ).2.image _) ≤ m ⟨0, hpos⟩ :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm)
  have hmax : m ⟨ℓ - 1, Nat.sub_lt hpos zero_lt_one⟩ ≤
      ((M ℓ).image fun m' ↦ m' ⟨ℓ - 1, Nat.sub_lt hpos zero_lt_one⟩).max'
        ((mem_activeLevels_iff.mp hℓ).2.image _) :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem (fun m' ↦ m' ⟨ℓ - 1, Nat.sub_lt hpos zero_lt_one⟩)
      hm)
  exact ⟨hmin.trans (hmono h0), (hmono hlast).trans hmax⟩

/-- Every block of `P ∈ thetaAtLevel n M ℓ` has cardinality in
`[minClassSize M ℓ hℓ, maxClassSize M ℓ hℓ]`. -/
theorem card_part_mem_Icc_of_mem_thetaAtLevel {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ : ℕ} (hℓ : ℓ ∈ activeLevels n M)
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : P ∈ thetaAtLevel n M ℓ)
    {C : Finset (Fin n)} (hC : C ∈ P.parts) :
    minClassSize M ℓ hℓ ≤ C.card ∧ C.card ≤ maxClassSize M ℓ hℓ := by
  obtain ⟨m, hm, hPm⟩ := mem_thetaAtLevel_iff.mp hP
  obtain ⟨a, ha⟩ := card_part_mem_range_of_mem_partTheta hPm hC
  rw [ha]
  exact minClassSize_le_and_le_maxClassSize hM hℓ hm a

/-- `1 ≤ minClassSize M ℓ hℓ` whenever `M` consists of valid class-size vectors. -/
theorem one_le_minClassSize {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ : ℕ} (hℓ : ℓ ∈ activeLevels n M) :
    1 ≤ minClassSize M ℓ hℓ := by
  obtain ⟨m₀, hm₀, hm₀_eq⟩ := exists_mem_eq_minClassSize M hℓ
  rw [← hm₀_eq]
  exact (isClassSizeVector_iff.mp (hM ℓ m₀ hm₀)).1 _

/-- `minClassSize M ℓ hℓ ≤ maxClassSize M ℓ hℓ`. -/
theorem minClassSize_le_maxClassSize {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)}
    (hM : ∀ ℓ, ∀ m ∈ M ℓ, IsClassSizeVector n ℓ m) {ℓ : ℕ} (hℓ : ℓ ∈ activeLevels n M) :
    minClassSize M ℓ hℓ ≤ maxClassSize M ℓ hℓ := by
  obtain ⟨m, hm⟩ := (mem_activeLevels_iff.mp hℓ).2
  have hpos : 0 < ℓ := (Finset.mem_Icc.mp (mem_activeLevels_iff.mp hℓ).1).1
  have hb := minClassSize_le_and_le_maxClassSize hM hℓ hm ⟨0, hpos⟩
  exact hb.1.trans hb.2

/-- Ordering assumption on class sizes across active class counts: for all $\ell_1 < \ell_2$ in
$\mathcal{L}_n$, $m_{n,\ell_1,\min} \ge m_{n,\ell_2,\max}$. -/
def IsOrderedBlockSizes (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) : Prop :=
  ∀ (ℓ₁ : ℕ) (h₁ : ℓ₁ ∈ activeLevels n M) (ℓ₂ : ℕ) (h₂ : ℓ₂ ∈ activeLevels n M),
    ℓ₁ < ℓ₂ → maxClassSize M ℓ₂ h₂ ≤ minClassSize M ℓ₁ h₁

/-- Definitional unfolding of `IsOrderedBlockSizes`. -/
theorem isOrderedBlockSizes_def (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) :
    IsOrderedBlockSizes n M =
      (∀ (ℓ₁ : ℕ) (h₁ : ℓ₁ ∈ activeLevels n M) (ℓ₂ : ℕ) (h₂ : ℓ₂ ∈ activeLevels n M),
        ℓ₁ < ℓ₂ → maxClassSize M ℓ₂ h₂ ≤ minClassSize M ℓ₁ h₁) := by rfl

/-- Half-balance assumption on class sizes: for all $\ell \in \mathcal{L}_n$,
$m_{n,\ell,\min} \ge m_{n,\ell,\max} / 2$. -/
def IsHalfBalancedBlockSizes (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) : Prop :=
  ∀ (ℓ : ℕ) (hℓ : ℓ ∈ activeLevels n M), maxClassSize M ℓ hℓ ≤ 2 * minClassSize M ℓ hℓ

/-- Definitional unfolding of `IsHalfBalancedBlockSizes`. -/
theorem isHalfBalancedBlockSizes_def (n : ℕ) (M : ∀ ℓ, Finset (Fin ℓ → ℕ)) :
    IsHalfBalancedBlockSizes n M =
      (∀ (ℓ : ℕ) (hℓ : ℓ ∈ activeLevels n M), maxClassSize M ℓ hℓ ≤ 2 * minClassSize M ℓ hℓ) := by
  rfl

/-- Real-division characterization of `IsHalfBalancedBlockSizes`. -/
theorem isHalfBalancedBlockSizes_iff_div {n : ℕ} {M : ∀ ℓ, Finset (Fin ℓ → ℕ)} :
    IsHalfBalancedBlockSizes n M ↔
      ∀ (ℓ : ℕ) (hℓ : ℓ ∈ activeLevels n M),
        (maxClassSize M ℓ hℓ : ℝ) / 2 ≤ minClassSize M ℓ hℓ := by
  rw [isHalfBalancedBlockSizes_def]
  refine ⟨fun h ℓ hℓ ↦ ?_, fun h ℓ hℓ ↦ ?_⟩
  · have hle : (maxClassSize M ℓ hℓ : ℝ) ≤ 2 * (minClassSize M ℓ hℓ : ℝ) :=
      by exact_mod_cast h ℓ hℓ
    linarith
  · have hle := h ℓ hℓ
    exact_mod_cast (by linarith : (maxClassSize M ℓ hℓ : ℝ) ≤ 2 * (minClassSize M ℓ hℓ : ℝ))

end ParameterCollections

/-! ### 2. Stochastic block model law, likelihood, and recovery definitions -/

section SBMLaw

/-- Planted multi-section SBM edge probability function assigning `p` to vertex pairs in the same
block of `P` and `q` to vertex pairs in distinct blocks. -/
def sbmEdgeProb {n : ℕ} (p q : unitInterval)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (e : Sym2 (Fin n)) : unitInterval :=
  Sym2.lift ⟨fun u v ↦ if P.part u = P.part v then p else q, fun u v ↦ by simp [eq_comm]⟩ e

@[simp]
theorem sbmEdgeProb_mk {n : ℕ} (p q : unitInterval)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (u v : Fin n) :
    sbmEdgeProb p q P s(u, v) = if P.part u = P.part v then p else q := by rfl

/-- Representation-independence identity evaluating `sbmEdgeProb` on `finpartitionOfLabelVec θ'`. -/
theorem sbmEdgeProb_finpartitionOfLabelVec {n ℓ : ℕ} (p q : unitInterval) (θ' : Fin n → Fin ℓ)
    (u v : Fin n) :
    sbmEdgeProb p q (finpartitionOfLabelVec θ') s(u, v) = if θ' u = θ' v then p else q := by
  simp only [sbmEdgeProb_mk, part_finpartitionOfLabelVec_eq_iff]

/-- Sampling probability measure $P_\theta$ of the planted multi-section stochastic block model on
`SimpleGraph (Fin n)`. -/
noncomputable def sbmMeasure {n : ℕ} (p q : unitInterval)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Measure (SimpleGraph (Fin n)) :=
  SimpleGraph.inhomogeneousRandomMeasure (Fin n) (sbmEdgeProb p q P)

/-- Definitional unfolding of `sbmMeasure`. -/
theorem sbmMeasure_def {n : ℕ} (p q : unitInterval)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    sbmMeasure p q P = SimpleGraph.inhomogeneousRandomMeasure (Fin n) (sbmEdgeProb p q P) := by rfl

/-- `sbmMeasure p q P` is a probability measure on `SimpleGraph (Fin n)`. -/
instance instIsProbabilityMeasureSbmMeasure {n : ℕ} (p q : unitInterval)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    IsProbabilityMeasure (sbmMeasure p q P) :=
  SimpleGraph.instIsProbabilityMeasureInhomogeneousRandomMeasure (Fin n) (sbmEdgeProb p q P)

/-- Likelihood mass function $p_\theta(G)$ of the stochastic block model on `SimpleGraph (Fin n)`.
-/
noncomputable def sbmLikelihood {n : ℕ} (p q : unitInterval)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (G : SimpleGraph (Fin n)) : ℝ :=
  SimpleGraph.inhomogeneousWeight (sbmEdgeProb p q P) G

/-- Definitional unfolding of `sbmLikelihood`. -/
theorem sbmLikelihood_def {n : ℕ} (p q : unitInterval)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (G : SimpleGraph (Fin n)) :
    sbmLikelihood p q P G = SimpleGraph.inhomogeneousWeight (sbmEdgeProb p q P) G := by rfl

/-- Nonnegativity of `sbmLikelihood`. -/
theorem sbmLikelihood_nonneg {n : ℕ} (p q : unitInterval)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (G : SimpleGraph (Fin n)) :
    0 ≤ sbmLikelihood p q P G :=
  SimpleGraph.inhomogeneousWeight_nonneg _ G

/-- Strict positivity of `sbmLikelihood p q P G` when `p, q ∈ (0, 1)`. -/
theorem sbmLikelihood_pos {n : ℕ} {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (G : SimpleGraph (Fin n)) :
    0 < sbmLikelihood p q P G := by
  rw [sbmLikelihood_def, SimpleGraph.inhomogeneousWeight_pos_iff]
  refine ⟨fun e _ ↦ ?_, fun e _ _ ↦ ?_⟩
  · induction e using Sym2.ind with | _ u v =>
    rw [sbmEdgeProb_mk]; split_ifs <;> assumption
  · induction e using Sym2.ind with | _ u v =>
    rw [sbmEdgeProb_mk]; split_ifs <;> assumption

/-- Total mass of `sbmLikelihood p q P` over `SimpleGraph (Fin n)` equals `1`. -/
@[simp]
theorem sum_sbmLikelihood_eq_one {n : ℕ} (p q : unitInterval)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    ∑ G : SimpleGraph (Fin n), sbmLikelihood p q P G = 1 :=
  SimpleGraph.sum_inhomogeneousWeight_eq_one _

/-- Singleton real probability of `G` under `sbmMeasure p q P` equals `sbmLikelihood p q P G`. -/
@[simp]
theorem sbmMeasure_real_singleton {n : ℕ} (p q : unitInterval)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (G : SimpleGraph (Fin n)) :
    (sbmMeasure p q P).real {G} = sbmLikelihood p q P G :=
  SimpleGraph.inhomogeneousRandomMeasure_real_singleton _ G

/-- Bochner integral with respect to `sbmMeasure p q P` as a finite sum weighted by
`sbmLikelihood`. -/
theorem integral_sbmMeasure {n : ℕ} (p q : unitInterval)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G ∂(sbmMeasure p q P) = ∑ G : SimpleGraph (Fin n), sbmLikelihood p q P G * f G :=
  SimpleGraph.integral_inhomogeneousRandomMeasure _ f

/-- Real probability of an event `A` under `sbmMeasure p q P` as an indicator sum. -/
theorem sbmMeasure_real_apply {n : ℕ} (p q : unitInterval)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (A : Set (SimpleGraph (Fin n))) :
    (sbmMeasure p q P).real A =
      ∑ G : SimpleGraph (Fin n), A.indicator (sbmLikelihood p q P) G := by
  classical
  have h := integral_sbmMeasure p q P (A.indicator (1 : SimpleGraph (Fin n) → ℝ))
  rw [integral_indicator_one (Set.toFinite A).measurableSet] at h
  rw [h]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  by_cases hG : G ∈ A <;> simp [hG]

/-- When $p = q$, `sbmMeasure p q P` coincides with the Erdős–Rényi random graph `G(Fin n, p)`. -/
theorem sbmMeasure_eq_binomialRandom_of_eq {n : ℕ} {p q : unitInterval} (hpq : p = q)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    sbmMeasure p q P = G(Fin n, p) := by
  subst hpq
  have hfun : sbmEdgeProb p p P = fun _ ↦ p := funext fun e ↦ by
    induction e using Sym2.ind with | _ u v => simp [sbmEdgeProb_mk]
  rw [sbmMeasure_def, hfun, SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom]

/-- On the single-block partition `⊤` ($\ell = 1$), `sbmMeasure p q ⊤` coincides with the
Erdős–Rényi random graph `G(Fin n, p)`. -/
theorem sbmMeasure_top_eq_binomialRandom {n : ℕ} (p q : unitInterval) :
    sbmMeasure p q (⊤ : Finpartition (Finset.univ : Finset (Fin n))) = G(Fin n, p) := by
  by_cases hn : n = 0
  · subst hn
    have he : sbmEdgeProb p q (⊤ : Finpartition (Finset.univ : Finset (Fin 0))) = fun _ ↦ p :=
      funext fun e ↦ by induction e using Sym2.ind with | _ u _ => exact Fin.elim0 u
    rw [sbmMeasure_def, he, SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom]
  · have hfun : sbmEdgeProb p q (⊤ : Finpartition (Finset.univ : Finset (Fin n))) = fun _ ↦ p := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      have hu : (⊤ : Finpartition (Finset.univ : Finset (Fin n))).part u = Finset.univ := by
        have hp := (⊤ : Finpartition (Finset.univ : Finset (Fin n))).part_mem.2 (Finset.mem_univ u)
        exact Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hp)
      have hv : (⊤ : Finpartition (Finset.univ : Finset (Fin n))).part v = Finset.univ := by
        have hp := (⊤ : Finpartition (Finset.univ : Finset (Fin n))).part_mem.2 (Finset.mem_univ v)
        exact Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hp)
      simp [sbmEdgeProb_mk, hu, hv]
    rw [sbmMeasure_def, hfun, SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom]

/-- Exact community recovery: an estimator sequence `est` recovers the true partition sequence
`P₀` with probability tending to `1` as `n → ∞`. -/
def RecoversExactly (p q : ℕ → unitInterval)
    (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (est : ∀ n, SimpleGraph (Fin n) → Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real {G | est n G = P₀ n}) atTop (𝓝 1)

/-- Definitional unfolding of `RecoversExactly`. -/
theorem recoversExactly_def (p q : ℕ → unitInterval)
    (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (est : ∀ n, SimpleGraph (Fin n) → Finpartition (Finset.univ : Finset (Fin n))) :
    RecoversExactly p q P₀ est =
      Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real {G | est n G = P₀ n}) atTop (𝓝 1) := by
  rfl

/-- Count recovery: there exist surjective labeling representatives of `P₀ n` and `est n G`
agreeing on at least `s n` vertices with probability tending to `1` as `n → ∞`. -/
def RecoversCount (p q : ℕ → unitInterval)
    (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (est : ∀ n, SimpleGraph (Fin n) → Finpartition (Finset.univ : Finset (Fin n)))
    (s : ℕ → ℕ) : Prop :=
  ∃ (ℓ₀ : ℕ → ℕ) (ℓhat : ∀ n, SimpleGraph (Fin n) → ℕ)
    (θ₀' : ∀ n, Fin n → Fin (ℓ₀ n))
    (est' : ∀ n (G : SimpleGraph (Fin n)), Fin n → Fin (ℓhat n G)),
    (∀ n, Function.Surjective (θ₀' n) ∧ finpartitionOfLabelVec (θ₀' n) = P₀ n) ∧
    (∀ n G, Function.Surjective (est' n G) ∧ finpartitionOfLabelVec (est' n G) = est n G) ∧
    Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real
      {G | s n ≤ #{i : Fin n | (est' n G i : ℕ) = (θ₀' n i : ℕ)}}) atTop (𝓝 1)

/-- Definitional unfolding of `RecoversCount`. -/
theorem recoversCount_def (p q : ℕ → unitInterval)
    (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (est : ∀ n, SimpleGraph (Fin n) → Finpartition (Finset.univ : Finset (Fin n)))
    (s : ℕ → ℕ) :
    RecoversCount p q P₀ est s =
      (∃ (ℓ₀ : ℕ → ℕ) (ℓhat : ∀ n, SimpleGraph (Fin n) → ℕ)
        (θ₀' : ∀ n, Fin n → Fin (ℓ₀ n))
        (est' : ∀ n (G : SimpleGraph (Fin n)), Fin n → Fin (ℓhat n G)),
        (∀ n, Function.Surjective (θ₀' n) ∧ finpartitionOfLabelVec (θ₀' n) = P₀ n) ∧
        (∀ n G, Function.Surjective (est' n G) ∧ finpartitionOfLabelVec (est' n G) = est n G) ∧
        Tendsto (fun n ↦ (sbmMeasure (p n) (q n) (P₀ n)).real
          {G | s n ≤ #{i : Fin n | (est' n G i : ℕ) = (θ₀' n i : ℕ)}}) atTop (𝓝 1)) := by rfl

/-- Almost-exact community recovery: `est` recovers at least `s n` vertex labels correctly with
high probability for some sequence `s` satisfying `s n / n → 1`. -/
def RecoversAlmostExactly (p q : ℕ → unitInterval)
    (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (est : ∀ n, SimpleGraph (Fin n) → Finpartition (Finset.univ : Finset (Fin n))) : Prop :=
  ∃ s : ℕ → ℕ, RecoversCount p q P₀ est s ∧ Tendsto (fun n ↦ (s n : ℝ) / n) atTop (𝓝 1)

/-- Definitional unfolding of `RecoversAlmostExactly`. -/
theorem recoversAlmostExactly_def (p q : ℕ → unitInterval)
    (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (est : ∀ n, SimpleGraph (Fin n) → Finpartition (Finset.univ : Finset (Fin n))) :
    RecoversAlmostExactly p q P₀ est =
      (∃ s : ℕ → ℕ, RecoversCount p q P₀ est s ∧ Tendsto (fun n ↦ (s n : ℝ) / n) atTop (𝓝 1)) := by
  rfl

/-- Partial community recovery: `est` recovers at least `s n` vertex labels correctly with high
probability where `s n / n ≥ a n > 1 / L n` for all `n ≥ 1` and a deterministic sequence `a`. -/
def RecoversPartially (p q : ℕ → unitInterval)
    (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (est : ∀ n, SimpleGraph (Fin n) → Finpartition (Finset.univ : Finset (Fin n)))
    (L : ℕ → ℕ) : Prop :=
  ∃ (s : ℕ → ℕ) (a : ℕ → ℝ),
    RecoversCount p q P₀ est s ∧
      ∀ n, 1 ≤ n → 1 / (L n : ℝ) < a n ∧ a n ≤ (s n : ℝ) / n

/-- Definitional unfolding of `RecoversPartially`. -/
theorem recoversPartially_def (p q : ℕ → unitInterval)
    (P₀ : ∀ n, Finpartition (Finset.univ : Finset (Fin n)))
    (est : ∀ n, SimpleGraph (Fin n) → Finpartition (Finset.univ : Finset (Fin n)))
    (L : ℕ → ℕ) :
    RecoversPartially p q P₀ est L =
      (∃ (s : ℕ → ℕ) (a : ℕ → ℝ),
        RecoversCount p q P₀ est s ∧
          ∀ n, 1 ≤ n → 1 / (L n : ℝ) < a n ∧ a n ≤ (s n : ℝ) / n) := by rfl

end SBMLaw

end Papers.arxiv_2005_01362
