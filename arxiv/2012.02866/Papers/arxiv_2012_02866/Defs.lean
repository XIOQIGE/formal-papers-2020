module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Kadets, Dmytro Seliutin,
   "Conglomerated filters, statistical measures, and representations by ultrafilters",
   arXiv:2012.02866v1, https://arxiv.org/abs/2012.02866v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.Basic
public import PaperLib.Order.Filter.Summable
public import Mathlib.MeasureTheory.Measure.AddContent

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Statistical Measures, Conglomerated Filters, and Ultrafilter Representations — Foundations

This module formalizes under standard Lean axioms the foundational objects, filters, densities,
and ultrafilter representation predicates from Vladimir Kadets and Dmytro Seliutin,
*Conglomerated filters, statistical measures, and representations by ultrafilters*
(`arXiv:2012.02866v1`, `main.tex`).

## Main declarations

- **Statistical measures and generated filters**:
  - `StatisticalMeasure`, `instFunLikeStatisticalMeasure`, `StatisticalMeasure.toAddContent`,
    `StatisticalMeasure.ofAddContent`: non-negative finitely additive normalized measures on
    `Set ℕ` vanishing on singletons, with a two-way bridge to
    `MeasureTheory.AddContent ℝ≥0 (Set.univ : Set (Set ℕ))`, finite additivity, monotonicity,
    finite-set vanishing, cofinite-set normalization, and failure of countable additivity
    (`StatisticalMeasure.not_hasSum_singleton`).
  - `statisticalFilter`, `isFree_statisticalFilter`,
    `mem_negligibleIdeal_statisticalFilter_iff`, `isPositiveSet_statisticalFilter_iff`,
    `StatisticalMeasure.apply_biUnion_of_pairwise_inter_negligibleIdeal`: the free filter
    $\mathfrak{F}_\mu = \{A \subseteq \mathbb{N} \mid \mu(A) = 1\}$, its negligible ideal and
    grill characterizations, and finite additivity over pairwise $\mathfrak{F}_\mu$-almost
    disjoint families.
  - `ultrafilterStatisticalMeasure`, `statisticalFilter_ultrafilterStatisticalMeasure`,
    `exists_statisticalMeasure_eq_ultrafilter`, `exists_ultrafilter_of_zero_or_one`:
    characteristic statistical measures $\mathbf{1}_{\mathfrak{U}}$ of free ultrafilters and the
    $\{0, 1\}$-valued statistical measure characterization.
  - `convexSumStatisticalMeasure`, `hasSum_convexSumStatisticalMeasure_apply`,
    `mem_statisticalFilter_convexSum_iff`,
    `statisticalFilter_convexSum_ultrafilterStatisticalMeasure`: countable convex combinations
    $\sum_{n \in \mathbb{N}} a_n \mu_n$ of statistical measures and countable intersections of
    free ultrafilters.
- **Erdős–Ulam density, Erdős–Ulam filters, and natural-density statistical convergence**:
  - `erdosUlamRatio`, `erdosUlamDensity`, `erdosUlamFilter`, `isFree_erdosUlamFilter`: weighted
    prefix ratios, upper weighted densities $d_s(A)$, and free Erdős–Ulam filters $\mathcal{EU}^s$
    for non-negative divergent series $s : \mathbb{N} \to \mathbb{R}$.
  - `statisticalConvFilter`, `isFree_statisticalConvFilter`, `IsStatisticallyConvergentTo`,
    `tendsto_statisticalConvFilter_iff_isStatisticallyConvergentTo`, `not_summable_const_one`,
    `statisticalConvFilter_eq_erdosUlamFilter_const_one`: the asymptotic-density-$1$ filter
    $\mathfrak{F}_{\mathrm{st}}$, its equivalence with `IsStatisticallyConvergentTo`, and
    its identification with the constant-$1$ Erdős–Ulam filter.
- **Filter traces, poor and conglomerated filters, and ultrafilter representations**:
  - `filterTrace`, `mem_filterTrace_iff`, `image_val_mem_filterTrace_iff`,
    `neBot_filterTrace_iff`, `map_val_filterTrace`, `comap_val_inf_principal_eq_filterTrace`,
    `filterTrace_eq_iff_inf_principal_eq`, `exists_ultrafilter_filterTrace_of_mem_ultrafilter`:
    subspace trace filters $\mathfrak{F}|_A$ on `↥A`.
  - `IsFilterAlmostDisjoint`, `IsPoor`, `IsConglomerated`: $\mathfrak{F}$-almost disjointness,
    poor filters, and conglomerated filters.
  - `ultrafilterInter`, `IsUltrafilterRep`, `exists_statisticalMeasure_of_countable_ultrafilterRep`,
    `IsMinimalUltrafilterColl`, `IsMinimalUltrafilterRep`, `IsMinRepresentable`,
    `IsExtremelyNotMinRepresentable`, `IsInavoidable`: intersections of collections of ultrafilters
    and minimal / unavoidable representation predicates.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (Introduction, lines 129–141, 171, 174) and `\label{rem1-count-inters}`:
  `StatisticalMeasure`, `statisticalFilter`, `ultrafilterStatisticalMeasure`,
  `exists_ultrafilter_of_zero_or_one`, `convexSumStatisticalMeasure`,
  `statisticalFilter_convexSum_ultrafilterStatisticalMeasure`,
  `exists_statisticalMeasure_of_countable_ultrafilterRep`, `filterTrace`.
- Section 2 (`\label{section:poorandconglomerated}`, `\label{def-poor}`,
  `\label{def-conglomerated}`, lines 189–216, 260–271, 304): `IsFilterAlmostDisjoint`, `IsPoor`,
  `IsConglomerated`, `erdosUlamRatio`, `erdosUlamDensity`, `erdosUlamFilter`,
  `statisticalConvFilter`, `statisticalConvFilter_eq_erdosUlamFilter_const_one`.
- Section 3 (`\label{section:intersection}`, `\label{repesentation}`, `\label{def-min coll}`,
  `\label{def-extr-indec}`, `\label{def-inavoidable}`): `ultrafilterInter`, `IsUltrafilterRep`,
  `IsMinimalUltrafilterColl`, `IsMinimalUltrafilterRep`, `IsMinRepresentable`,
  `IsExtremelyNotMinRepresentable`, `IsInavoidable`.
-/

@[expose] public section

namespace Papers.arxiv_2012_02866

open scoped NNReal Function

/-! ### 1. Statistical measures and generated filters -/

/-- A *statistical measure* on `ℕ` is a non-negative, finitely additive set function
$\mu : \mathcal{P}(\mathbb{N}) \to \mathbb{R}$ satisfying $\mu(\mathbb{N}) = 1$ and
$\mu(\{k\}) = 0$ for every $k \in \mathbb{N}$. -/
@[ext]
structure StatisticalMeasure where
  /-- The underlying set function $\mathcal{P}(\mathbb{N}) \to \mathbb{R}$. -/
  toFun : Set ℕ → ℝ
  /-- Non-negativity $\mu(A) \ge 0$ for every subset $A \subseteq \mathbb{N}$. -/
  nonneg' : ∀ A : Set ℕ, 0 ≤ toFun A
  /-- Finite additivity $\mu(A \cup B) = \mu(A) + \mu(B)$ on disjoint subsets $A, B$. -/
  add_disjoint' : ∀ ⦃A B : Set ℕ⦄, Disjoint A B → toFun (A ∪ B) = toFun A + toFun B
  /-- Normalization $\mu(\mathbb{N}) = 1$. -/
  univ' : toFun Set.univ = 1
  /-- Diffuse vanishing $\mu(\{k\}) = 0$ on every singleton $\{k\} \subseteq \mathbb{N}$. -/
  singleton' : ∀ k : ℕ, toFun {k} = 0

/-- Function-like coercion from `StatisticalMeasure` to `Set ℕ → ℝ`. -/
instance instFunLikeStatisticalMeasure : FunLike StatisticalMeasure (Set ℕ) ℝ where
  coe μ := μ.toFun
  coe_injective μ ν _ := by
    cases μ
    cases ν
    congr

namespace StatisticalMeasure

/-- Coercion of `StatisticalMeasure.toFun` to function application. -/
@[simp]
theorem toFun_eq_coe (μ : StatisticalMeasure) : μ.toFun = ⇑μ :=
  rfl

/-- Evaluation of a `StatisticalMeasure` constructed via `StatisticalMeasure.mk`. -/
@[simp]
theorem coe_mk (f : Set ℕ → ℝ) (h₁ : ∀ A : Set ℕ, 0 ≤ f A)
    (h₂ : ∀ ⦃A B : Set ℕ⦄, Disjoint A B → f (A ∪ B) = f A + f B)
    (h₃ : f Set.univ = 1) (h₄ : ∀ k : ℕ, f {k} = 0) :
    ⇑(mk f h₁ h₂ h₃ h₄) = f :=
  rfl

/-- Every statistical measure assigns measure $0$ to the empty set $\emptyset$. -/
@[simp]
theorem apply_empty (μ : StatisticalMeasure) : μ ∅ = 0 := by
  have h := μ.add_disjoint' (Set.disjoint_empty ∅)
  rw [Set.empty_union] at h
  change μ ∅ = μ ∅ + μ ∅ at h
  linarith

/-- Every statistical measure takes non-negative values on all subsets of $\mathbb{N}$. -/
theorem apply_nonneg (μ : StatisticalMeasure) (A : Set ℕ) : 0 ≤ μ A :=
  μ.nonneg' A

/-- Every statistical measure assigns measure $1$ to $\mathbb{N}$. -/
@[simp]
theorem apply_univ (μ : StatisticalMeasure) : μ Set.univ = 1 :=
  μ.univ'

/-- Every statistical measure assigns measure $0$ to each singleton $\{k\} \subseteq \mathbb{N}$. -/
@[simp]
theorem apply_singleton (μ : StatisticalMeasure) (k : ℕ) : μ {k} = 0 :=
  μ.singleton' k

/-- Finite additivity of a statistical measure on two disjoint subsets of $\mathbb{N}$. -/
theorem apply_union_disjoint (μ : StatisticalMeasure) {A B : Set ℕ} (h : Disjoint A B) :
    μ (A ∪ B) = μ A + μ B :=
  μ.add_disjoint' h

/-- Finite additivity of a statistical measure across a pairwise disjoint `Finset`-indexed family
of subsets of $\mathbb{N}$. -/
theorem apply_biUnion_disjoint {ι : Type*} (μ : StatisticalMeasure) {I : Finset ι}
    {D : ι → Set ℕ} (h : (I : Set ι).PairwiseDisjoint D) :
    μ (⋃ i ∈ I, D i) = ∑ i ∈ I, μ (D i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hcons : (⋃ i ∈ insert a s, D i) = D a ∪ ⋃ i ∈ s, D i := by
      ext k
      simp
    have hdisj : Disjoint (D a) (⋃ i ∈ s, D i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        h (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          (ne_of_mem_of_not_mem hi ha).symm
    rw [hcons, Finset.sum_insert ha, μ.apply_union_disjoint hdisj,
      ih (h.subset (Finset.subset_insert a s))]

/-- Monotonicity of a statistical measure with respect to set inclusion $A \subseteq B$. -/
theorem mono (μ : StatisticalMeasure) {A B : Set ℕ} (hAB : A ⊆ B) : μ A ≤ μ B := by
  have hdecomp : A ∪ (B \ A) = B := Set.union_sdiff_cancel hAB
  have hadd := μ.apply_union_disjoint (A := A) (B := B \ A) disjoint_sdiff_self_right
  rw [hdecomp] at hadd
  linarith [μ.apply_nonneg (B \ A)]

/-- Every statistical measure is bounded above by $1$ on all subsets of $\mathbb{N}$. -/
theorem apply_le_one (μ : StatisticalMeasure) (A : Set ℕ) : μ A ≤ 1 :=
  (μ.mono (Set.subset_univ A)).trans_eq μ.apply_univ

/-- Complement identity $\mu(A^c) = 1 - \mu(A)$ for a statistical measure $\mu$. -/
theorem apply_compl (μ : StatisticalMeasure) (A : Set ℕ) : μ Aᶜ = 1 - μ A := by
  have hadd := μ.apply_union_disjoint (Disjoint.symm disjoint_compl_left : Disjoint A Aᶜ)
  rw [Set.union_compl_self, μ.apply_univ] at hadd
  linarith

/-- Set-difference identity $\mu(A \setminus B) = \mu(A) - \mu(B)$ when $B \subseteq A$. -/
theorem apply_diff (μ : StatisticalMeasure) {A B : Set ℕ} (hBA : B ⊆ A) :
    μ (A \ B) = μ A - μ B := by
  have hadd := μ.apply_union_disjoint (A := B) (B := A \ B) disjoint_sdiff_self_right
  rw [Set.union_sdiff_cancel hBA] at hadd
  linarith

/-- Binary subadditivity $\mu(A \cup B) \le \mu(A) + \mu(B)$ for a statistical measure $\mu$. -/
theorem apply_union_le (μ : StatisticalMeasure) (A B : Set ℕ) : μ (A ∪ B) ≤ μ A + μ B := by
  have hdecomp : A ∪ B = A ∪ (B \ A) := Set.union_sdiff_self.symm
  rw [hdecomp, μ.apply_union_disjoint disjoint_sdiff_self_right]
  linarith [μ.mono (Set.sdiff_subset : B \ A ⊆ B)]

/-- Finite subadditivity $\mu\bigl(\bigcup_{i \in I} D_i\bigr) \le \sum_{i \in I} \mu(D_i)$ for a
statistical measure $\mu$. -/
theorem apply_biUnion_le {ι : Type*} (μ : StatisticalMeasure) (I : Finset ι) (D : ι → Set ℕ) :
    μ (⋃ i ∈ I, D i) ≤ ∑ i ∈ I, μ (D i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hcons : (⋃ i ∈ insert a s, D i) = D a ∪ ⋃ i ∈ s, D i := by
      ext k
      simp
    rw [hcons, Finset.sum_insert ha]
    exact (μ.apply_union_le (D a) _).trans (add_le_add le_rfl ih)

/-- Every statistical measure vanishes on every finite subset $A \subseteq \mathbb{N}$. -/
theorem apply_of_finite (μ : StatisticalMeasure) {A : Set ℕ} (hA : A.Finite) : μ A = 0 := by
  refine Set.Finite.induction_on A hA μ.apply_empty fun {a s} ha _ ih ↦ ?_
  have hdisj : Disjoint ({a} : Set ℕ) s := Set.disjoint_singleton_left.mpr ha
  rw [← Set.singleton_union, μ.apply_union_disjoint hdisj, μ.apply_singleton, ih, add_zero]

/-- Every statistical measure assigns measure $1$ to every cofinite subset of $\mathbb{N}$. -/
theorem apply_cofinite_eq_one (μ : StatisticalMeasure) {A : Set ℕ} (hA : Aᶜ.Finite) : μ A = 1 := by
  have hc := μ.apply_compl A
  rw [μ.apply_of_finite hA] at hc
  linarith

/-- No statistical measure is countably additive: the series $\sum_{k=0}^\infty \mu(\{k\})$ sums
to $0$, whereas $\mu\bigl(\bigcup_{k \in \mathbb{N}} \{k\}\bigr) = \mu(\mathbb{N}) = 1$. -/
theorem not_hasSum_singleton (μ : StatisticalMeasure) :
    ¬ HasSum (fun k : ℕ ↦ μ {k}) (μ (⋃ k : ℕ, ({k} : Set ℕ))) := by
  have hunion : (⋃ k : ℕ, ({k} : Set ℕ)) = Set.univ := by
    ext k
    simp
  rw [hunion, μ.apply_univ]
  intro hsum
  have hzero : HasSum (fun k : ℕ ↦ μ {k}) 0 := by
    simpa only [μ.apply_singleton] using (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : ℝ)) 0)
  exact zero_ne_one (hzero.unique hsum)

/-- Canonical `ℝ≥0`-valued additive content on the full power-set ring `Set.univ : Set (Set ℕ)`
associated with a statistical measure `μ`. -/
def toAddContent (μ : StatisticalMeasure) :
    MeasureTheory.AddContent ℝ≥0 (Set.univ : Set (Set ℕ)) :=
  MeasureTheory.IsSetRing.addContent_of_union
    (fun A ↦ ⟨μ A, μ.apply_nonneg A⟩)
    ⟨Set.mem_univ _, fun _ _ _ _ ↦ Set.mem_univ _, fun _ _ _ _ ↦ Set.mem_univ _⟩
    (by exact Subtype.ext μ.apply_empty)
    (fun {_ _} _ _ hdisj ↦ by exact Subtype.ext (μ.apply_union_disjoint hdisj))

/-- Coercing `μ.toAddContent A` from `ℝ≥0` to `ℝ` recovers `μ A`. -/
@[simp]
theorem coe_toAddContent_apply (μ : StatisticalMeasure) (A : Set ℕ) :
    (μ.toAddContent A : ℝ) = μ A :=
  rfl

/-- Evaluation of `μ.toAddContent` at `Set.univ` equals `1`. -/
theorem toAddContent_univ (μ : StatisticalMeasure) : μ.toAddContent Set.univ = 1 := by
  ext
  simp

/-- Evaluation of `μ.toAddContent` on any singleton `{k}` equals `0`. -/
theorem toAddContent_singleton (μ : StatisticalMeasure) (k : ℕ) : μ.toAddContent {k} = 0 := by
  ext
  simp

/-- Constructs a `StatisticalMeasure` from an `ℝ≥0`-valued additive content on
`Set.univ : Set (Set ℕ)` normalized at `Set.univ` and vanishing on singletons. -/
def ofAddContent (m : MeasureTheory.AddContent ℝ≥0 (Set.univ : Set (Set ℕ)))
    (huniv : m Set.univ = 1) (hsingleton : ∀ k : ℕ, m {k} = 0) : StatisticalMeasure where
  toFun A := (m A : ℝ)
  nonneg' A := by exact NNReal.coe_nonneg (m A)
  add_disjoint' A B hAB := by
    have h := MeasureTheory.addContent_union' (m := m) (Set.mem_univ A) (Set.mem_univ B)
      (Set.mem_univ (A ∪ B)) hAB
    exact_mod_cast h
  univ' := by exact_mod_cast huniv
  singleton' k := by exact_mod_cast hsingleton k

/-- Pointwise evaluation of `StatisticalMeasure.ofAddContent`. -/
@[simp]
theorem ofAddContent_apply (m : MeasureTheory.AddContent ℝ≥0 (Set.univ : Set (Set ℕ)))
    (huniv : m Set.univ = 1) (hsingleton : ∀ k : ℕ, m {k} = 0) (A : Set ℕ) :
    ofAddContent m huniv hsingleton A = (m A : ℝ) :=
  rfl

/-- Round-trip identity `toAddContent ∘ ofAddContent = id`. -/
@[simp]
theorem toAddContent_ofAddContent (m : MeasureTheory.AddContent ℝ≥0 (Set.univ : Set (Set ℕ)))
    (huniv : m Set.univ = 1) (hsingleton : ∀ k : ℕ, m {k} = 0) :
    (ofAddContent m huniv hsingleton).toAddContent = m := by
  ext A
  rfl

/-- Round-trip identity `ofAddContent ∘ toAddContent = id`. -/
@[simp]
theorem ofAddContent_toAddContent (μ : StatisticalMeasure) :
    ofAddContent μ.toAddContent μ.toAddContent_univ μ.toAddContent_singleton = μ := by
  ext A
  rfl

end StatisticalMeasure

/-- The *filter generated by a statistical measure* `μ`, consisting of all subsets
$A \subseteq \mathbb{N}$ of full statistical measure $\mu(A) = 1$. -/
def statisticalFilter (μ : StatisticalMeasure) : Filter ℕ where
  sets := {A : Set ℕ | μ A = 1}
  univ_sets := by exact μ.apply_univ
  sets_of_superset := by
    intro A B hA hAB
    exact le_antisymm (μ.apply_le_one B) (hA ▸ μ.mono hAB)
  inter_sets := by
    intro A B hA hB
    change μ A = 1 at hA
    change μ B = 1 at hB
    change μ (A ∩ B) = 1
    have hcompl : (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := Set.compl_inter A B
    have hAc : μ Aᶜ = 0 := by linarith [μ.apply_compl A]
    have hBc : μ Bᶜ = 0 := by linarith [μ.apply_compl B]
    have hle : μ (A ∩ B)ᶜ ≤ 0 := by
      rw [hcompl]
      linarith [μ.apply_union_le Aᶜ Bᶜ]
    have hzero : μ (A ∩ B)ᶜ = 0 := le_antisymm hle (μ.apply_nonneg _)
    linarith [μ.apply_compl (A ∩ B)]

/-- Definitional carrier identity for `statisticalFilter`. -/
theorem statisticalFilter_def (μ : StatisticalMeasure) :
    (statisticalFilter μ).sets = {A : Set ℕ | μ A = 1} :=
  rfl

/-- Membership in `statisticalFilter μ` holds if and only if $\mu(A) = 1$. -/
@[simp, grind =]
theorem mem_statisticalFilter_iff {μ : StatisticalMeasure} {A : Set ℕ} :
    A ∈ statisticalFilter μ ↔ μ A = 1 :=
  Iff.rfl

/-- For every statistical measure `μ`, the generated filter `statisticalFilter μ` is free. -/
theorem isFree_statisticalFilter (μ : StatisticalMeasure) : (statisticalFilter μ).IsFree := by
  rw [Filter.isFree_iff]
  refine ⟨Filter.neBot_iff.mpr fun hbot ↦ ?_, fun A hA ↦ ?_⟩
  · have hemp : (∅ : Set ℕ) ∈ statisticalFilter μ := hbot.symm ▸ Filter.empty_mem_iff_bot.mpr rfl
    rw [mem_statisticalFilter_iff, μ.apply_empty] at hemp
    exact zero_ne_one hemp
  · exact mem_statisticalFilter_iff.mpr (μ.apply_cofinite_eq_one (Filter.mem_cofinite.mp hA))

/-- A subset $A \subseteq \mathbb{N}$ lies in the negligible ideal of `statisticalFilter μ` if and
only if $\mu(A) = 0$. -/
@[grind =]
theorem mem_negligibleIdeal_statisticalFilter_iff {μ : StatisticalMeasure} {A : Set ℕ} :
    A ∈ (statisticalFilter μ).negligibleIdeal ↔ μ A = 0 := by
  rw [Filter.mem_negligibleIdeal_iff, mem_statisticalFilter_iff, μ.apply_compl]
  constructor <;> intro h <;> linarith

/-- A subset $A \subseteq \mathbb{N}$ is positive (in the grill) for `statisticalFilter μ` if and
only if $0 < \mu(A)$. -/
@[grind =]
theorem isPositiveSet_statisticalFilter_iff {μ : StatisticalMeasure} {A : Set ℕ} :
    (statisticalFilter μ).IsPositiveSet A ↔ 0 < μ A := by
  rw [Filter.isPositiveSet_iff_notMem_negligibleIdeal, mem_negligibleIdeal_statisticalFilter_iff]
  exact (μ.apply_nonneg A).lt_iff_ne'.symm

namespace StatisticalMeasure

/-- Finite additivity of a statistical measure `μ` on any finite family of subsets whose pairwise
intersections belong to the negligible ideal of `statisticalFilter μ`. -/
theorem apply_biUnion_of_pairwise_inter_negligibleIdeal {ι : Type*} (μ : StatisticalMeasure)
    {I : Finset ι} {D : ι → Set ℕ}
    (h : (I : Set ι).Pairwise (fun i j ↦ D i ∩ D j ∈ (statisticalFilter μ).negligibleIdeal)) :
    μ (⋃ i ∈ I, D i) = ∑ i ∈ I, μ (D i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    let U : Set ℕ := ⋃ i ∈ s, D i
    have hcons : (⋃ i ∈ insert a s, D i) = (D a \ U) ∪ U := by
      ext k
      by_cases hk : k ∈ U <;> simp [U, hk]
    have hdisj_diff : Disjoint (D a \ U) U := disjoint_sdiff_self_left
    have hinter_eq : D a ∩ U = ⋃ i ∈ s, (D a ∩ D i) := by
      ext k
      simp [U, Set.inter_iUnion]
    have hinter_zero : μ (D a ∩ U) = 0 := by
      refine le_antisymm ?_ (μ.apply_nonneg _)
      rw [hinter_eq]
      refine (μ.apply_biUnion_le s (fun i ↦ D a ∩ D i)).trans ?_
      have hsum_zero : ∑ i ∈ s, μ (D a ∩ D i) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne : a ≠ i := ne_of_mem_of_not_mem hi ha |>.symm
        exact mem_negligibleIdeal_statisticalFilter_iff.mp
          (h (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) hne)
      exact hsum_zero.le
    have hDa_split : μ (D a) = μ (D a \ U) := by
      have hsplit := μ.apply_union_disjoint (A := D a ∩ U) (B := D a \ U) disjoint_inf_sdiff
      rw [Set.inter_union_sdiff, hinter_zero, zero_add] at hsplit
      exact hsplit
    rw [hcons, Finset.sum_insert ha, μ.apply_union_disjoint hdisj_diff, ← hDa_split,
      ih (h.mono (Finset.subset_insert a s))]

end StatisticalMeasure

/-- The `{0, 1}`-valued *characteristic statistical measure* $\mathbf{1}_{\mathfrak{U}}$ of a free
ultrafilter `U` on `ℕ`, assigning $1$ to members of `U` and $0$ to non-members. -/
noncomputable def ultrafilterStatisticalMeasure (U : Ultrafilter ℕ) (hU : U.IsFree) :
    StatisticalMeasure where
  toFun A := @ite ℝ (A ∈ U) (Classical.propDecidable (A ∈ U)) 1 0
  nonneg' A := by
    split_ifs <;> norm_num
  add_disjoint' A B hAB := by
    have hnotboth : ¬ (A ∈ U ∧ B ∈ U) := fun ⟨hA, hB⟩ ↦
      U.empty_notMem (hAB.inter_eq ▸ Filter.inter_mem hA hB)
    by_cases hA : A ∈ U <;> by_cases hB : B ∈ U
    · exact (hnotboth ⟨hA, hB⟩).elim
    · simp [Ultrafilter.union_mem_iff, hA, hB]
    · simp [Ultrafilter.union_mem_iff, hA, hB]
    · simp [Ultrafilter.union_mem_iff, hA, hB]
  univ' := by
    classical
    exact ite_eq_left_iff.mpr fun h ↦ (h (Ultrafilter.mem_coe.mp Filter.univ_mem)).elim
  singleton' k := by
    have hk : ({k} : Set ℕ) ∉ U :=
      (Ultrafilter.isFree_iff_notMem_of_finite U).mp hU {k} (Set.finite_singleton k)
    simp [hk]

/-- Conditional `if-then-else` formula for `ultrafilterStatisticalMeasure`. -/
theorem ultrafilterStatisticalMeasure_apply (U : Ultrafilter ℕ) (hU : U.IsFree) (A : Set ℕ)
    [Decidable (A ∈ U)] :
    ultrafilterStatisticalMeasure U hU A = if A ∈ U then 1 else 0 := by
  change @ite ℝ (A ∈ U) (Classical.propDecidable (A ∈ U)) 1 0 = if A ∈ U then 1 else 0
  congr

/-- `ultrafilterStatisticalMeasure U hU` evaluates to `1` on sets belonging to `U`. -/
@[simp]
theorem ultrafilterStatisticalMeasure_apply_of_mem {U : Ultrafilter ℕ} (hU : U.IsFree)
    {A : Set ℕ} (hA : A ∈ U) :
    ultrafilterStatisticalMeasure U hU A = 1 := by
  classical
  rw [ultrafilterStatisticalMeasure_apply, ite_eq_left_iff]
  exact fun hnot ↦ (hnot hA).elim

/-- `ultrafilterStatisticalMeasure U hU` evaluates to `0` on sets outside `U`. -/
@[simp]
theorem ultrafilterStatisticalMeasure_apply_of_notMem {U : Ultrafilter ℕ} (hU : U.IsFree)
    {A : Set ℕ} (hA : A ∉ U) :
    ultrafilterStatisticalMeasure U hU A = 0 := by
  classical
  rw [ultrafilterStatisticalMeasure_apply, ite_eq_right_iff]
  exact fun hmem ↦ (hA hmem).elim

/-- The filter generated by `ultrafilterStatisticalMeasure U hU` is `U` itself. -/
@[simp]
theorem statisticalFilter_ultrafilterStatisticalMeasure (U : Ultrafilter ℕ) (hU : U.IsFree) :
    statisticalFilter (ultrafilterStatisticalMeasure U hU) = (U : Filter ℕ) := by
  ext A
  rw [mem_statisticalFilter_iff, Ultrafilter.mem_coe]
  by_cases hA : A ∈ U
  · simp [hA]
  · simp [hA]

/-- Every free ultrafilter on `ℕ` is generated by a statistical measure. -/
theorem exists_statisticalMeasure_eq_ultrafilter (U : Ultrafilter ℕ) (hU : U.IsFree) :
    ∃ μ : StatisticalMeasure, statisticalFilter μ = (U : Filter ℕ) :=
  ⟨ultrafilterStatisticalMeasure U hU, statisticalFilter_ultrafilterStatisticalMeasure U hU⟩

/-- Every `{0, 1}`-valued statistical measure `μ` is the characteristic statistical measure
$\mathbf{1}_{\mathfrak{U}}$ of the free ultrafilter $\mathfrak{U} = \mathfrak{F}_\mu$. -/
theorem exists_ultrafilter_of_zero_or_one (μ : StatisticalMeasure)
    (h01 : ∀ A : Set ℕ, μ A = 0 ∨ μ A = 1) :
    ∃ (U : Ultrafilter ℕ) (hU : U.IsFree),
      (U : Filter ℕ) = statisticalFilter μ ∧ μ = ultrafilterStatisticalMeasure U hU := by
  have hcompl : ∀ A : Set ℕ, Aᶜ ∉ statisticalFilter μ ↔ A ∈ statisticalFilter μ := by
    intro A
    rw [mem_statisticalFilter_iff, mem_statisticalFilter_iff, μ.apply_compl]
    rcases h01 A with h0 | h1
    · simp [h0]
    · simp [h1]
  let U : Ultrafilter ℕ := Ultrafilter.ofComplNotMemIff (statisticalFilter μ) hcompl
  have hU_coe : (U : Filter ℕ) = statisticalFilter μ := rfl
  have hU : U.IsFree :=
    (Ultrafilter.isFree_iff_coe_isFree U).mpr (hU_coe ▸ isFree_statisticalFilter μ)
  refine ⟨U, hU, hU_coe, ?_⟩
  ext A
  have hmem_iff : A ∈ U ↔ μ A = 1 := by
    rw [← Ultrafilter.mem_coe, hU_coe, mem_statisticalFilter_iff]
  rcases h01 A with h0 | h1
  · have hnot : A ∉ U := by
      rw [hmem_iff, h0]
      exact zero_ne_one
    change μ A = ultrafilterStatisticalMeasure U hU A
    rw [h0, ultrafilterStatisticalMeasure_apply_of_notMem hU hnot]
  · have hmem : A ∈ U := hmem_iff.mpr h1
    change μ A = ultrafilterStatisticalMeasure U hU A
    rw [h1, ultrafilterStatisticalMeasure_apply_of_mem hU hmem]

private lemma summable_mul_statisticalMeasure (μ : ℕ → StatisticalMeasure) {a : ℕ → ℝ}
    (ha_pos : ∀ n : ℕ, 0 < a n) (ha_sum : HasSum a 1) (A : Set ℕ) :
    Summable (fun n : ℕ ↦ a n * μ n A) :=
  Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (ha_pos n).le ((μ n).apply_nonneg A))
    (fun n ↦ mul_le_of_le_one_right (ha_pos n).le ((μ n).apply_le_one A))
    ha_sum.summable

/-- Countable convex combination $\sum_{n \in \mathbb{N}} a_n \mu_n$ of a sequence of statistical
measures `μ : ℕ → StatisticalMeasure` weighted by positive reals `a : ℕ → ℝ` summing to `1`. -/
noncomputable def convexSumStatisticalMeasure (μ : ℕ → StatisticalMeasure) (a : ℕ → ℝ)
    (ha_pos : ∀ n : ℕ, 0 < a n) (ha_sum : HasSum a 1) : StatisticalMeasure where
  toFun A := ∑' n : ℕ, a n * μ n A
  nonneg' A := by
    exact tsum_nonneg fun n ↦ mul_nonneg (ha_pos n).le ((μ n).apply_nonneg A)
  add_disjoint' A B hAB := by
    have hA := summable_mul_statisticalMeasure μ ha_pos ha_sum A
    have hB := summable_mul_statisticalMeasure μ ha_pos ha_sum B
    have hcongr : (fun n : ℕ ↦ a n * μ n (A ∪ B)) =
        fun n : ℕ ↦ a n * μ n A + a n * μ n B := by
      ext n
      rw [(μ n).apply_union_disjoint hAB, mul_add]
    rw [hcongr, hA.tsum_add hB]
  univ' := by
    simpa only [StatisticalMeasure.apply_univ, mul_one] using ha_sum.tsum_eq
  singleton' k := by
    simp

/-- Pointwise evaluation of `convexSumStatisticalMeasure` as a `tsum`. -/
@[simp]
theorem convexSumStatisticalMeasure_apply (μ : ℕ → StatisticalMeasure) (a : ℕ → ℝ)
    (ha_pos : ∀ n : ℕ, 0 < a n) (ha_sum : HasSum a 1) (A : Set ℕ) :
    convexSumStatisticalMeasure μ a ha_pos ha_sum A = ∑' n : ℕ, a n * μ n A :=
  rfl

/-- Unconditional series convergence of $\sum_{n \in \mathbb{N}} a_n \mu_n(A)$ to
`convexSumStatisticalMeasure μ a ha_pos ha_sum A`. -/
theorem hasSum_convexSumStatisticalMeasure_apply (μ : ℕ → StatisticalMeasure) (a : ℕ → ℝ)
    (ha_pos : ∀ n : ℕ, 0 < a n) (ha_sum : HasSum a 1) (A : Set ℕ) :
    HasSum (fun n : ℕ ↦ a n * μ n A) (convexSumStatisticalMeasure μ a ha_pos ha_sum A) :=
  (summable_mul_statisticalMeasure μ ha_pos ha_sum A).hasSum

/-- A subset $A \subseteq \mathbb{N}$ belongs to the filter generated by a countable strictly
positive convex combination $\sum_{n \in \mathbb{N}} a_n \mu_n$ if and only if $A$ belongs to
`statisticalFilter (μ n)` for every $n \in \mathbb{N}$. -/
theorem mem_statisticalFilter_convexSum_iff {μ : ℕ → StatisticalMeasure} {a : ℕ → ℝ}
    (ha_pos : ∀ n : ℕ, 0 < a n) (ha_sum : HasSum a 1) {A : Set ℕ} :
    A ∈ statisticalFilter (convexSumStatisticalMeasure μ a ha_pos ha_sum) ↔
      ∀ n : ℕ, A ∈ statisticalFilter (μ n) := by
  simp only [mem_statisticalFilter_iff, convexSumStatisticalMeasure_apply]
  refine ⟨fun hsum m ↦ ?_, fun hall ↦ ?_⟩
  · have hA : HasSum (fun n : ℕ ↦ a n * μ n A) 1 :=
      hsum ▸ (summable_mul_statisticalMeasure μ ha_pos ha_sum A).hasSum
    have hdiff : HasSum (fun n : ℕ ↦ a n - a n * μ n A) 0 := by
      simpa only [sub_self] using ha_sum.sub hA
    have hnonneg : ∀ n : ℕ, 0 ≤ a n - a n * μ n A := fun n ↦ by
      have hle : a n * μ n A ≤ a n :=
        mul_le_of_le_one_right (ha_pos n).le ((μ n).apply_le_one A)
      linarith
    have hm_le : a m - a m * μ m A ≤ 0 := by
      rw [← hdiff.tsum_eq]
      exact hdiff.summable.le_tsum m fun k _ ↦ hnonneg k
    have hm_zero : a m * (1 - μ m A) = 0 := by
      have h0 : a m - a m * μ m A = 0 := le_antisymm hm_le (hnonneg m)
      linarith
    rcases mul_eq_zero.mp hm_zero with ha0 | h1
    · exact absurd ha0 (ha_pos m).ne'
    · linarith
  · have hcongr : (fun n : ℕ ↦ a n * μ n A) = a := by
      ext n
      rw [hall n, mul_one]
    rw [hcongr, ha_sum.tsum_eq]

/-- For any sequence `U : ℕ → Ultrafilter ℕ` of free ultrafilters and positive weights `a : ℕ → ℝ`
summing to `1`, the filter generated by $\sum_{n \in \mathbb{N}} a_n \mathbf{1}_{\mathfrak{U}_n}$
is the filter-lattice supremum `⨆ n : ℕ, (U n : Filter ℕ)` (whose carrier is
$\bigcap_{n \in \mathbb{N}} \mathfrak{U}_n$). -/
theorem statisticalFilter_convexSum_ultrafilterStatisticalMeasure
    (U : ℕ → Ultrafilter ℕ) (hU : ∀ n : ℕ, (U n).IsFree)
    {a : ℕ → ℝ} (ha_pos : ∀ n : ℕ, 0 < a n) (ha_sum : HasSum a 1) :
    statisticalFilter
      (convexSumStatisticalMeasure
        (fun n ↦ ultrafilterStatisticalMeasure (U n) (hU n)) a ha_pos ha_sum) =
      ⨆ n : ℕ, (U n : Filter ℕ) := by
  ext A
  rw [mem_statisticalFilter_convexSum_iff, Filter.mem_iSup]
  simp only [statisticalFilter_ultrafilterStatisticalMeasure]

/-! ### 2. Erdős–Ulam density, Erdős–Ulam filters, and statistical convergence filter -/

/-- The weighted prefix ratio
$\bigl(\sum_{i=0}^k \mathbf{1}_A(i) s_i\bigr) / \bigl(\sum_{i=0}^k s_i\bigr)$ associated with a
weight sequence `s : ℕ → ℝ` and a subset `A : Set ℕ` at cutoff `k : ℕ`. -/
noncomputable def erdosUlamRatio (s : ℕ → ℝ) (A : Set ℕ) (k : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (k + 1), A.indicator s i) / ∑ i ∈ Finset.range (k + 1), s i

/-- Definitional formula for `erdosUlamRatio`. -/
theorem erdosUlamRatio_def (s : ℕ → ℝ) (A : Set ℕ) (k : ℕ) :
    erdosUlamRatio s A k =
      (∑ i ∈ Finset.range (k + 1), A.indicator s i) / ∑ i ∈ Finset.range (k + 1), s i :=
  rfl

/-- The weighted prefix ratio of the empty set vanishes at every cutoff `k`. -/
@[simp]
theorem erdosUlamRatio_empty (s : ℕ → ℝ) (k : ℕ) : erdosUlamRatio s ∅ k = 0 := by
  simp [erdosUlamRatio_def]

/-- For non-negative weights `s`, every weighted prefix ratio `erdosUlamRatio s A k` is
non-negative. -/
theorem erdosUlamRatio_nonneg {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k) (A : Set ℕ) (k : ℕ) :
    0 ≤ erdosUlamRatio s A k := by
  rw [erdosUlamRatio_def]
  exact div_nonneg
    (Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun j _ ↦ hs j) i)
    (Finset.sum_nonneg fun i _ ↦ hs i)

/-- For non-negative weights `s`, every weighted prefix ratio `erdosUlamRatio s A k` is at most
`1` (including when the denominator vanishes, where `0 / 0 = 0 ≤ 1`). -/
theorem erdosUlamRatio_le_one {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k) (A : Set ℕ) (k : ℕ) :
    erdosUlamRatio s A k ≤ 1 := by
  rw [erdosUlamRatio_def]
  set denom : ℝ := ∑ i ∈ Finset.range (k + 1), s i
  have hdenom_nonneg : 0 ≤ denom := Finset.sum_nonneg fun i _ ↦ hs i
  rcases hdenom_nonneg.eq_or_lt with hzero | hpos
  · rw [← hzero, div_zero]
    exact zero_le_one
  · rw [div_le_one hpos]
    exact Finset.sum_le_sum fun i _ ↦ Set.indicator_le_self' (fun j _ ↦ hs j) i

/-- Monotonicity of `erdosUlamRatio` in the subset `A` for non-negative weights `s`. -/
theorem erdosUlamRatio_mono {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k) {A B : Set ℕ} (hAB : A ⊆ B)
    (k : ℕ) :
    erdosUlamRatio s A k ≤ erdosUlamRatio s B k := by
  rw [erdosUlamRatio_def, erdosUlamRatio_def]
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ ↦ hs i)
  exact Finset.sum_le_sum fun i _ ↦ Set.indicator_le_indicator_of_subset hAB (fun j ↦ hs j) i

/-- Binary subadditivity of `erdosUlamRatio` for non-negative weights `s`. -/
theorem erdosUlamRatio_union_le {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k) (A B : Set ℕ) (k : ℕ) :
    erdosUlamRatio s (A ∪ B) k ≤ erdosUlamRatio s A k + erdosUlamRatio s B k := by
  rw [erdosUlamRatio_def, erdosUlamRatio_def, erdosUlamRatio_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ ↦ hs i)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp [hiA, hiB, hs i]

/-- Explicit upper-boundedness guard for `erdosUlamRatio` along `Filter.atTop` on `ℝ`. -/
theorem isBoundedUnder_erdosUlamRatio {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k) (A : Set ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (erdosUlamRatio s A) :=
  Filter.isBoundedUnder_of ⟨1, erdosUlamRatio_le_one hs A⟩

/-- Explicit coboundedness guard for `erdosUlamRatio` along `Filter.atTop` on `ℝ`. -/
theorem isCoboundedUnder_erdosUlamRatio {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k) (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (erdosUlamRatio s A) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (erdosUlamRatio_nonneg hs A)

/-- The *Erdős–Ulam upper weighted density*
$d_s(A) = \limsup_{k \to \infty} \bigl(\sum_{i=0}^k \mathbf{1}_A(i) s_i\bigr) /
\bigl(\sum_{i=0}^k s_i\bigr)$ of `A ⊆ ℕ` with respect to `s : ℕ → ℝ`. -/
noncomputable def erdosUlamDensity (s : ℕ → ℝ) (A : Set ℕ) : ℝ :=
  Filter.limsup (erdosUlamRatio s A) Filter.atTop

/-- Definitional formula for `erdosUlamDensity`. -/
theorem erdosUlamDensity_def (s : ℕ → ℝ) (A : Set ℕ) :
    erdosUlamDensity s A = Filter.limsup (erdosUlamRatio s A) Filter.atTop :=
  rfl

/-- The Erdős–Ulam density of the empty set is `0`. -/
@[simp]
theorem erdosUlamDensity_empty (s : ℕ → ℝ) : erdosUlamDensity s ∅ = 0 := by
  have heq : erdosUlamRatio s ∅ = fun _ : ℕ ↦ (0 : ℝ) := funext (erdosUlamRatio_empty s)
  rw [erdosUlamDensity_def, heq, Filter.limsup_const]

/-- For non-negative weights `s`, the Erdős–Ulam density $d_s(A)$ is non-negative. -/
theorem erdosUlamDensity_nonneg {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k) (A : Set ℕ) :
    0 ≤ erdosUlamDensity s A :=
  Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall (erdosUlamRatio_nonneg hs A))
    (isBoundedUnder_erdosUlamRatio hs A)

/-- For non-negative weights `s`, the Erdős–Ulam density $d_s(A)$ is at most `1`. -/
theorem erdosUlamDensity_le_one {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k) (A : Set ℕ) :
    erdosUlamDensity s A ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_erdosUlamRatio hs A)
    (Filter.Eventually.of_forall (erdosUlamRatio_le_one hs A))

/-- Monotonicity of `erdosUlamDensity` with respect to set inclusion for non-negative weights. -/
theorem erdosUlamDensity_mono {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k) {A B : Set ℕ} (hAB : A ⊆ B) :
    erdosUlamDensity s A ≤ erdosUlamDensity s B :=
  Filter.limsup_le_limsup (Filter.Eventually.of_forall (erdosUlamRatio_mono hs hAB))
    (isCoboundedUnder_erdosUlamRatio hs A) (isBoundedUnder_erdosUlamRatio hs B)

/-- For non-negative weights `s`, the Erdős–Ulam density $d_s(A)$ vanishes if and only if the
prefix ratios `erdosUlamRatio s A` converge to `0` along `Filter.atTop`. -/
theorem erdosUlamDensity_eq_zero_iff_tendsto {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k) {A : Set ℕ} :
    erdosUlamDensity s A = 0 ↔ Filter.Tendsto (erdosUlamRatio s A) Filter.atTop (nhds 0) := by
  refine ⟨fun hlim ↦ tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩, fun htend ↦ htend.limsup_eq⟩
  · exact Filter.Eventually.of_forall fun k ↦ hb.trans_le (erdosUlamRatio_nonneg hs A k)
  · rw [erdosUlamDensity_def] at hlim
    exact Filter.eventually_lt_of_limsup_lt (hlim.trans_lt hb) (isBoundedUnder_erdosUlamRatio hs A)

/-- For a non-negative non-summable weight sequence `s`, `erdosUlamDensity s Set.univ = 1`. -/
theorem erdosUlamDensity_univ {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k) (hdiv : ¬ Summable s) :
    erdosUlamDensity s Set.univ = 1 := by
  have hex_pos : ∃ K : ℕ, 0 < s K := by
    by_contra! hle
    have hzero : s = 0 := funext fun k ↦ le_antisymm (hle k) (hs k)
    exact hdiv (hzero ▸ summable_zero)
  obtain ⟨K, hK⟩ := hex_pos
  have hev : ∀ᶠ k : ℕ in Filter.atTop, erdosUlamRatio s Set.univ k = 1 := by
    refine (Filter.eventually_ge_atTop K).mono fun k hk ↦ ?_
    rw [erdosUlamRatio_def]
    simp only [Set.indicator_univ]
    have hpos : 0 < ∑ i ∈ Finset.range (k + 1), s i :=
      lt_of_lt_of_le hK
        (Finset.single_le_sum (fun i _ ↦ hs i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    exact div_self hpos.ne'
  rw [erdosUlamDensity_def, Filter.limsup_congr hev, Filter.limsup_const]

/-- For a non-negative non-summable weight sequence `s`, every finite subset
$A \subseteq \mathbb{N}$ has Erdős–Ulam density $d_s(A) = 0$. -/
theorem erdosUlamDensity_of_finite {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k) (hdiv : ¬ Summable s)
    {A : Set ℕ} (hA : A.Finite) :
    erdosUlamDensity s A = 0 := by
  classical
  rw [erdosUlamDensity_eq_zero_iff_tendsto hs]
  let C : ℝ := ∑ i ∈ hA.toFinset, s i
  let S : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range (k + 1), s i
  have hS : Filter.Tendsto S Filter.atTop Filter.atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg hs).mp hdiv).comp
      (Filter.tendsto_add_atTop_nat 1)
  have hnum_le : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), A.indicator s i ≤ C := fun k ↦ by
    have hrew : ∑ i ∈ Finset.range (k + 1), A.indicator s i =
        ∑ i ∈ (Finset.range (k + 1)).filter (· ∈ hA.toFinset), s i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ A <;> simp [hi]
    rw [hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ (Finset.mem_filter.mp hi).2) (fun i _ _ ↦ hs i)
  have hupper : Filter.Tendsto (fun k : ℕ ↦ C / S k) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ C * (S k)⁻¹) Filter.atTop (nhds (C * 0)) :=
      tendsto_const_nhds.mul hS.inv_tendsto_atTop
    simpa only [div_eq_mul_inv, mul_zero] using hinv
  refine squeeze_zero' (Filter.Eventually.of_forall (erdosUlamRatio_nonneg hs A)) ?_ hupper
  refine (hS.eventually_gt_atTop 0).mono fun k hk ↦ ?_
  rw [erdosUlamRatio_def]
  exact div_le_div_of_nonneg_right (hnum_le k) hk.le

/-- Binary subadditivity $d_s(A \cup B) \le d_s(A) + d_s(B)$ of Erdős–Ulam density for
non-negative weights `s`. -/
theorem erdosUlamDensity_union_le {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k) (A B : Set ℕ) :
    erdosUlamDensity s (A ∪ B) ≤ erdosUlamDensity s A + erdosUlamDensity s B := by
  calc erdosUlamDensity s (A ∪ B)
      ≤ Filter.limsup (erdosUlamRatio s A + erdosUlamRatio s B) Filter.atTop :=
        Filter.limsup_le_limsup (Filter.Eventually.of_forall (erdosUlamRatio_union_le hs A B))
          (isCoboundedUnder_erdosUlamRatio hs (A ∪ B))
          (Filter.isBoundedUnder_le_add (isBoundedUnder_erdosUlamRatio hs A)
            (isBoundedUnder_erdosUlamRatio hs B))
    _ ≤ erdosUlamDensity s A + erdosUlamDensity s B :=
        limsup_add_le
          (Filter.isBoundedUnder_of ⟨0, erdosUlamRatio_nonneg hs A⟩)
          (isBoundedUnder_erdosUlamRatio hs A)
          (isCoboundedUnder_erdosUlamRatio hs B)
          (isBoundedUnder_erdosUlamRatio hs B)

/-- The *Erdős–Ulam filter* $\mathcal{EU}^s = \{A \subseteq \mathbb{N} \mid d_s(A^c) = 0\}$
associated with a non-negative non-summable weight sequence `s : ℕ → ℝ`. -/
def erdosUlamFilter (s : ℕ → ℝ) (hs : ∀ k : ℕ, 0 ≤ s k) (hdiv : ¬ Summable s) : Filter ℕ where
  sets := {A : Set ℕ | erdosUlamDensity s Aᶜ = 0}
  univ_sets := by
    exact erdosUlamDensity_of_finite hs hdiv (by simp : (Set.univ : Set ℕ)ᶜ.Finite)
  sets_of_superset := by
    intro A B hA hAB
    change erdosUlamDensity s Aᶜ = 0 at hA
    change erdosUlamDensity s Bᶜ = 0
    exact le_antisymm
      ((erdosUlamDensity_mono hs (Set.compl_subset_compl.mpr hAB)).trans_eq hA)
      (erdosUlamDensity_nonneg hs Bᶜ)
  inter_sets := by
    intro A B hA hB
    change erdosUlamDensity s Aᶜ = 0 at hA
    change erdosUlamDensity s Bᶜ = 0 at hB
    change erdosUlamDensity s (A ∩ B)ᶜ = 0
    refine le_antisymm ?_ (erdosUlamDensity_nonneg hs _)
    rw [Set.compl_inter]
    calc erdosUlamDensity s (Aᶜ ∪ Bᶜ)
        ≤ erdosUlamDensity s Aᶜ + erdosUlamDensity s Bᶜ := erdosUlamDensity_union_le hs Aᶜ Bᶜ
      _ = 0 := by rw [hA, hB, add_zero]

/-- Definitional carrier identity for `erdosUlamFilter`. -/
theorem erdosUlamFilter_def (s : ℕ → ℝ) (hs : ∀ k : ℕ, 0 ≤ s k) (hdiv : ¬ Summable s) :
    (erdosUlamFilter s hs hdiv).sets = {A : Set ℕ | erdosUlamDensity s Aᶜ = 0} :=
  rfl

/-- Membership in `erdosUlamFilter s hs hdiv` holds if and only if $d_s(A^c) = 0$. -/
@[simp, grind =]
theorem mem_erdosUlamFilter_iff {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k) (hdiv : ¬ Summable s)
    {A : Set ℕ} :
    A ∈ erdosUlamFilter s hs hdiv ↔ erdosUlamDensity s Aᶜ = 0 :=
  Iff.rfl

/-- Membership in the negligible ideal of `erdosUlamFilter s hs hdiv` holds if and only if
$d_s(A) = 0$. -/
@[grind =]
theorem mem_negligibleIdeal_erdosUlamFilter_iff {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k)
    (hdiv : ¬ Summable s) {A : Set ℕ} :
    A ∈ (erdosUlamFilter s hs hdiv).negligibleIdeal ↔ erdosUlamDensity s A = 0 := by
  rw [Filter.mem_negligibleIdeal_iff, mem_erdosUlamFilter_iff, compl_compl]

/-- A subset $B \subseteq \mathbb{N}$ is positive modulo `erdosUlamFilter s hs hdiv` if and only
if $0 < d_s(B)$. -/
@[grind =]
theorem isPositiveSet_erdosUlamFilter_iff {s : ℕ → ℝ} (hs : ∀ k : ℕ, 0 ≤ s k)
    (hdiv : ¬ Summable s) {B : Set ℕ} :
    (erdosUlamFilter s hs hdiv).IsPositiveSet B ↔ 0 < erdosUlamDensity s B := by
  rw [Filter.isPositiveSet_iff_notMem_negligibleIdeal, mem_negligibleIdeal_erdosUlamFilter_iff]
  exact (erdosUlamDensity_nonneg hs B).lt_iff_ne'.symm

/-- Every Erdős–Ulam filter `erdosUlamFilter s hs hdiv` is free. -/
theorem isFree_erdosUlamFilter (s : ℕ → ℝ) (hs : ∀ k : ℕ, 0 ≤ s k) (hdiv : ¬ Summable s) :
    (erdosUlamFilter s hs hdiv).IsFree := by
  rw [Filter.isFree_iff]
  refine ⟨Filter.neBot_iff.mpr fun hbot ↦ ?_, fun A hA ↦ ?_⟩
  · have hemp : (∅ : Set ℕ) ∈ erdosUlamFilter s hs hdiv :=
      hbot.symm ▸ Filter.empty_mem_iff_bot.mpr rfl
    rw [mem_erdosUlamFilter_iff, Set.compl_empty, erdosUlamDensity_univ hs hdiv] at hemp
    exact one_ne_zero hemp
  · rw [mem_erdosUlamFilter_iff]
    exact erdosUlamDensity_of_finite hs hdiv (Filter.mem_cofinite.mp hA)

/-- The *statistical convergence filter* $\mathfrak{F}_{\mathrm{st}}$ on `ℕ`, consisting of all
subsets $A \subseteq \mathbb{N}$ of asymptotic natural density $1$. -/
def statisticalConvFilter : Filter ℕ where
  sets := {A : Set ℕ | ProbabilityTheory.HasAsymptoticDensity A 1}
  univ_sets := by exact ProbabilityTheory.hasAsymptoticDensity_univ
  sets_of_superset := by
    intro A B hA hAB
    change ProbabilityTheory.HasAsymptoticDensity A 1 at hA
    change ProbabilityTheory.HasAsymptoticDensity B 1
    rw [ProbabilityTheory.hasAsymptoticDensity_iff] at hA ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hA tendsto_const_nhds
      (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialDensity_def]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      rw [Nat.cast_le, ProbabilityTheory.natInitialCount_def, ProbabilityTheory.natInitialCount_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hiA : i ∈ A
      · simp [hiA, hAB hiA]
      · simp [hiA]
    · rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialCount_def]
      have hcnt : ∑ i ∈ Finset.range n, B.indicator (1 : ℕ → ℕ) i ≤ n := by
        calc ∑ i ∈ Finset.range n, B.indicator (1 : ℕ → ℕ) i
            ≤ ∑ _i ∈ Finset.range n, (1 : ℕ) :=
              Finset.sum_le_sum fun i _ ↦ by by_cases hiB : i ∈ B <;> simp [hiB]
          _ = n := by simp
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hcnt)
  inter_sets := by
    intro A B hA hB
    change ProbabilityTheory.HasAsymptoticDensity A 1 at hA
    change ProbabilityTheory.HasAsymptoticDensity B 1 at hB
    change ProbabilityTheory.HasAsymptoticDensity (A ∩ B) 1
    have hAc : Filter.Tendsto (ProbabilityTheory.natInitialDensity Aᶜ) Filter.atTop (nhds 0) := by
      rw [← ProbabilityTheory.hasAsymptoticDensity_iff]
      simpa only [sub_self] using hA.compl
    have hBc : Filter.Tendsto (ProbabilityTheory.natInitialDensity Bᶜ) Filter.atTop (nhds 0) := by
      rw [← ProbabilityTheory.hasAsymptoticDensity_iff]
      simpa only [sub_self] using hB.compl
    have hsum : Filter.Tendsto
        (fun n : ℕ ↦ ProbabilityTheory.natInitialDensity Aᶜ n +
          ProbabilityTheory.natInitialDensity Bᶜ n)
        Filter.atTop (nhds 0) := by
      simpa only [add_zero] using hAc.add hBc
    have hcompl_zero : ProbabilityTheory.HasAsymptoticDensity (A ∩ B)ᶜ 0 := by
      rw [ProbabilityTheory.hasAsymptoticDensity_iff]
      refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) hsum
      · rw [ProbabilityTheory.natInitialDensity_def]
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · rw [ProbabilityTheory.natInitialDensity_def, ProbabilityTheory.natInitialDensity_def,
          ProbabilityTheory.natInitialDensity_def, ← add_div]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
        rw [← Nat.cast_add, Nat.cast_le, ProbabilityTheory.natInitialCount_def,
          ProbabilityTheory.natInitialCount_def, ProbabilityTheory.natInitialCount_def,
          ← Finset.sum_add_distrib, Set.compl_inter]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hiA : i ∈ Aᶜ <;> by_cases hiB : i ∈ Bᶜ <;> simp [hiA, hiB]
    simpa only [compl_compl, sub_zero] using hcompl_zero.compl

/-- Definitional carrier identity for `statisticalConvFilter`. -/
theorem statisticalConvFilter_def :
    statisticalConvFilter.sets = {A : Set ℕ | ProbabilityTheory.HasAsymptoticDensity A 1} :=
  rfl

/-- Membership in `statisticalConvFilter` holds if and only if `A` has asymptotic natural density
`1`. -/
@[simp, grind =]
theorem mem_statisticalConvFilter_iff {A : Set ℕ} :
    A ∈ statisticalConvFilter ↔ ProbabilityTheory.HasAsymptoticDensity A 1 :=
  Iff.rfl

/-- Membership in `statisticalConvFilter.negligibleIdeal` holds if and only if `A` has asymptotic
natural density `0`. -/
@[grind =]
theorem mem_negligibleIdeal_statisticalConvFilter_iff {A : Set ℕ} :
    A ∈ statisticalConvFilter.negligibleIdeal ↔ ProbabilityTheory.HasAsymptoticDensity A 0 := by
  rw [Filter.mem_negligibleIdeal_iff, mem_statisticalConvFilter_iff]
  refine ⟨fun hAc ↦ ?_, fun hA ↦ ?_⟩
  · simpa only [compl_compl, sub_self] using hAc.compl
  · simpa only [sub_zero] using hA.compl

/-- The statistical convergence filter `statisticalConvFilter` is free. -/
theorem isFree_statisticalConvFilter : statisticalConvFilter.IsFree := by
  rw [Filter.isFree_iff]
  refine ⟨Filter.neBot_iff.mpr fun hbot ↦ ?_, fun A hA ↦ ?_⟩
  · have hemp : (∅ : Set ℕ) ∈ statisticalConvFilter :=
      hbot.symm ▸ Filter.empty_mem_iff_bot.mpr rfl
    rw [mem_statisticalConvFilter_iff] at hemp
    exact zero_ne_one (ProbabilityTheory.hasAsymptoticDensity_empty.unique hemp)
  · rw [mem_statisticalConvFilter_iff]
    simpa only [compl_compl, sub_zero] using
      (Filter.mem_cofinite.mp hA).hasAsymptoticDensity_zero.compl

/-- A sequence `x : ℕ → X` in a pseudo-metric space *statistically converges* to `a : X` if for
every `ε > 0`, the set `{n : ℕ | dist (x n) a < ε}` has asymptotic natural density `1`. -/
def IsStatisticallyConvergentTo {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) (a : X) : Prop :=
  ∀ ε > 0, ProbabilityTheory.HasAsymptoticDensity {n : ℕ | dist (x n) a < ε} 1

/-- In any pseudo-metric space `X`, convergence of `x : ℕ → X` to `a : X` along
`statisticalConvFilter` coincides with classical statistical convergence
`IsStatisticallyConvergentTo x a`. -/
theorem tendsto_statisticalConvFilter_iff_isStatisticallyConvergentTo
    {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} {a : X} :
    Filter.Tendsto x statisticalConvFilter (nhds a) ↔ IsStatisticallyConvergentTo x a := by
  rw [Metric.tendsto_nhds]
  rfl

/-- The constant sequence `fun _ : ℕ ↦ (1 : ℝ)` is not summable. -/
theorem not_summable_const_one : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) :=
  Filter.isFree_summableFilter_iff.mp Filter.isFree_summableFilter_const_one

/-- The statistical convergence filter `statisticalConvFilter` coincides with the Erdős–Ulam
filter associated with the constant sequence $s = (1, 1, 1, \dots)$. -/
theorem statisticalConvFilter_eq_erdosUlamFilter_const_one :
    statisticalConvFilter =
      erdosUlamFilter (fun _ : ℕ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) not_summable_const_one := by
  ext A
  rw [mem_statisticalConvFilter_iff, mem_erdosUlamFilter_iff,
    erdosUlamDensity_eq_zero_iff_tendsto (fun _ ↦ zero_le_one)]
  have hratio : erdosUlamRatio (fun _ : ℕ ↦ (1 : ℝ)) Aᶜ =
      fun k : ℕ ↦ ProbabilityTheory.natInitialDensity Aᶜ (k + 1) := by
    ext k
    rw [erdosUlamRatio_def, ProbabilityTheory.natInitialDensity_def,
      ProbabilityTheory.natInitialCount_def]
    have hnum : (∑ i ∈ Finset.range (k + 1), Aᶜ.indicator (fun _ : ℕ ↦ (1 : ℝ)) i) =
        ((∑ i ∈ Finset.range (k + 1), Aᶜ.indicator (1 : ℕ → ℕ) i : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ Aᶜ <;> simp [hi]
    have hden : (∑ _i ∈ Finset.range (k + 1), (1 : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
      simp
    rw [hnum, hden]
  rw [hratio, Filter.tendsto_add_atTop_iff_nat 1, ← ProbabilityTheory.hasAsymptoticDensity_iff]
  refine ⟨fun hA ↦ ?_, fun hAc ↦ ?_⟩
  · simpa only [sub_self] using hA.compl
  · simpa only [compl_compl, sub_zero] using hAc.compl

/-! ### 3. Filter traces, poor and conglomerated filters, and ultrafilter representations -/

/-- The *trace* $\mathfrak{F}|_A$ of a filter `F : Filter ℕ` on a subset `A : Set ℕ`, defined as
the pullback `Filter.comap Subtype.val F` on the subtype `↥A`. -/
def filterTrace (F : Filter ℕ) (A : Set ℕ) : Filter ↥A :=
  Filter.comap (Subtype.val : ↥A → ℕ) F

/-- Definitional unfolding of `filterTrace`. -/
theorem filterTrace_def (F : Filter ℕ) (A : Set ℕ) :
    filterTrace F A = Filter.comap (Subtype.val : ↥A → ℕ) F :=
  rfl

/-- Exact-preimage characterization of membership in `filterTrace F A`: `S ∈ filterTrace F A` if
and only if `S = Subtype.val ⁻¹' B` for some `B ∈ F`. -/
theorem mem_filterTrace_iff {F : Filter ℕ} {A : Set ℕ} {S : Set ↥A} :
    S ∈ filterTrace F A ↔ ∃ B ∈ F, (Subtype.val : ↥A → ℕ) ⁻¹' B = S := by
  rw [filterTrace_def, Filter.mem_comap]
  refine ⟨fun ⟨B, hBF, hsub⟩ ↦ ⟨B ∪ Subtype.val '' S,
    Filter.mem_of_superset hBF Set.subset_union_left, ?_⟩,
    fun ⟨B, hBF, heq⟩ ↦ ⟨B, hBF, heq.subset⟩⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.coe_inj, exists_eq_right]
  exact ⟨fun h ↦ h.elim (fun hxB ↦ hsub hxB) id, Or.inr⟩

/-- Subset-level membership characterization for `filterTrace F A`: for $C \subseteq A$, the
subtype trace `{x : ↥A | (x : ℕ) ∈ C}` belongs to `filterTrace F A` if and only if $C = A \cap B$
for some $B \in F$. -/
theorem image_val_mem_filterTrace_iff {F : Filter ℕ} {A C : Set ℕ} (hCA : C ⊆ A) :
    {x : ↥A | (x : ℕ) ∈ C} ∈ filterTrace F A ↔ ∃ B ∈ F, A ∩ B = C := by
  rw [mem_filterTrace_iff]
  refine ⟨fun ⟨B, hBF, hpre⟩ ↦ ⟨B, hBF, ?_⟩, fun ⟨B, hBF, hinter⟩ ↦ ⟨B, hBF, ?_⟩⟩
  · ext n
    simp only [Set.mem_inter_iff]
    refine ⟨fun ⟨hnA, hnB⟩ ↦ ?_, fun hnC ↦ ?_⟩
    · have hx : (⟨n, hnA⟩ : ↥A) ∈ (Subtype.val : ↥A → ℕ) ⁻¹' B := hnB
      rw [hpre] at hx
      exact hx
    · have hnA : n ∈ A := hCA hnC
      have hx : (⟨n, hnA⟩ : ↥A) ∈ {x : ↥A | (x : ℕ) ∈ C} := hnC
      rw [← hpre] at hx
      exact ⟨hnA, hx⟩
  · ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← hinter, Set.mem_inter_iff, x.2, true_and]

/-- The trace filter `filterTrace F A` is proper (`Filter.NeBot`) if and only if `A` belongs to
the grill of `F` (`F.IsPositiveSet A`). -/
theorem neBot_filterTrace_iff {F : Filter ℕ} {A : Set ℕ} :
    (filterTrace F A).NeBot ↔ F.IsPositiveSet A := by
  rw [filterTrace_def, Filter.comap_neBot_iff, Filter.isPositiveSet_iff]
  refine ⟨fun h hAc ↦ ?_, fun h B hB ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h Aᶜ hAc
    exact hx x.2
  · by_contra! hemp
    exact h (Filter.mem_of_superset hB fun n hnB hnA ↦ hemp ⟨n, hnA⟩ hnB)

/-- Pushing `filterTrace F A` forward along `Subtype.val : ↥A → ℕ` yields
`F ⊓ Filter.principal A`. -/
theorem map_val_filterTrace (F : Filter ℕ) (A : Set ℕ) :
    Filter.map (Subtype.val : ↥A → ℕ) (filterTrace F A) = F ⊓ Filter.principal A := by
  rw [filterTrace_def, Filter.map_comap, Subtype.range_coe]

/-- Pulling `F ⊓ Filter.principal A` back along `Subtype.val : ↥A → ℕ` recovers
`filterTrace F A`. -/
theorem comap_val_inf_principal_eq_filterTrace (F : Filter ℕ) (A : Set ℕ) :
    Filter.comap (Subtype.val : ↥A → ℕ) (F ⊓ Filter.principal A) = filterTrace F A := by
  rw [Filter.comap_inf, Filter.comap_principal, Subtype.coe_preimage_self, Filter.principal_univ,
    inf_top_eq, filterTrace_def]

/-- Two filters `F` and `G` on `ℕ` induce the same trace on `A` if and only if
`F ⊓ Filter.principal A = G ⊓ Filter.principal A`. -/
theorem filterTrace_eq_iff_inf_principal_eq {F G : Filter ℕ} {A : Set ℕ} :
    filterTrace F A = filterTrace G A ↔ F ⊓ Filter.principal A = G ⊓ Filter.principal A := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← map_val_filterTrace F A, ← map_val_filterTrace G A, h]
  · rw [← comap_val_inf_principal_eq_filterTrace F A,
      ← comap_val_inf_principal_eq_filterTrace G A, h]

/-- Monotonicity of `filterTrace` in the ambient filter `F`. -/
theorem filterTrace_mono {F G : Filter ℕ} (hFG : F ≤ G) (A : Set ℕ) :
    filterTrace F A ≤ filterTrace G A :=
  Filter.comap_mono hFG

/-- If `A` belongs to an ultrafilter `U` on `ℕ`, then the trace `filterTrace (U : Filter ℕ) A` is
itself an ultrafilter on `↥A`. -/
theorem exists_ultrafilter_filterTrace_of_mem_ultrafilter {U : Ultrafilter ℕ} {A : Set ℕ}
    (hA : A ∈ U) :
    ∃ V : Ultrafilter ↥A, (V : Filter ↥A) = filterTrace (U : Filter ℕ) A :=
  ⟨U.comap Subtype.val_injective (by simpa only [Subtype.range_coe] using hA), rfl⟩

/-- Two subsets $A, B \subseteq \mathbb{N}$ are *$\mathfrak{F}$-almost disjoint* if their
intersection $A \cap B$ lies in the negligible ideal `F.negligibleIdeal`. -/
def IsFilterAlmostDisjoint (F : Filter ℕ) (A B : Set ℕ) : Prop :=
  A ∩ B ∈ F.negligibleIdeal

/-- Definitional unfolding of `IsFilterAlmostDisjoint`. -/
theorem isFilterAlmostDisjoint_def (F : Filter ℕ) (A B : Set ℕ) :
    IsFilterAlmostDisjoint F A B = (A ∩ B ∈ F.negligibleIdeal) :=
  rfl

/-- Logical equivalence unfolding `IsFilterAlmostDisjoint`. -/
@[simp, grind =]
theorem isFilterAlmostDisjoint_iff {F : Filter ℕ} {A B : Set ℕ} :
    IsFilterAlmostDisjoint F A B ↔ A ∩ B ∈ F.negligibleIdeal :=
  Iff.rfl

/-- Symmetry of `IsFilterAlmostDisjoint`. -/
theorem IsFilterAlmostDisjoint.symm {F : Filter ℕ} {A B : Set ℕ}
    (h : IsFilterAlmostDisjoint F A B) :
    IsFilterAlmostDisjoint F B A := by
  rwa [isFilterAlmostDisjoint_iff, Set.inter_comm]

/-- Commutativity of `IsFilterAlmostDisjoint` in the two set arguments. -/
theorem isFilterAlmostDisjoint_comm {F : Filter ℕ} {A B : Set ℕ} :
    IsFilterAlmostDisjoint F A B ↔ IsFilterAlmostDisjoint F B A :=
  ⟨IsFilterAlmostDisjoint.symm, IsFilterAlmostDisjoint.symm⟩

/-- Disjoint subsets of `ℕ` are $\mathfrak{F}$-almost disjoint for every filter `F`. -/
theorem isFilterAlmostDisjoint_of_disjoint (F : Filter ℕ) {A B : Set ℕ} (h : Disjoint A B) :
    IsFilterAlmostDisjoint F A B := by
  rw [isFilterAlmostDisjoint_iff, h.inter_eq, Filter.mem_negligibleIdeal_iff, Set.compl_empty]
  exact Filter.univ_mem

/-- If `F` is a free filter on `ℕ`, any two almost disjoint subsets (having finite intersection)
are $\mathfrak{F}$-almost disjoint. -/
theorem isFilterAlmostDisjoint_of_finite_inter {F : Filter ℕ} {A B : Set ℕ} (hF : F.IsFree)
    (hfin : (A ∩ B).Finite) :
    IsFilterAlmostDisjoint F A B := by
  rw [isFilterAlmostDisjoint_iff, Filter.mem_negligibleIdeal_iff]
  exact hF.compl_mem_of_finite hfin

/-- A filter `F` on `ℕ` is *poor* if every collection `𝒜 ⊆ Set ℕ` of $F$-positive subsets that
is pairwise $\mathfrak{F}$-almost disjoint is at most countable. -/
def IsPoor (F : Filter ℕ) : Prop :=
  ∀ 𝒜 : Set (Set ℕ),
    (∀ A ∈ 𝒜, F.IsPositiveSet A) → 𝒜.Pairwise (IsFilterAlmostDisjoint F) → 𝒜.Countable

/-- Definitional unfolding of `IsPoor`. -/
theorem isPoor_def (F : Filter ℕ) :
    IsPoor F = ∀ 𝒜 : Set (Set ℕ),
      (∀ A ∈ 𝒜, F.IsPositiveSet A) → 𝒜.Pairwise (IsFilterAlmostDisjoint F) → 𝒜.Countable :=
  rfl

/-- Logical equivalence unfolding `IsPoor`. -/
@[simp, grind =]
theorem isPoor_iff {F : Filter ℕ} :
    IsPoor F ↔ ∀ 𝒜 : Set (Set ℕ),
      (∀ A ∈ 𝒜, F.IsPositiveSet A) → 𝒜.Pairwise (IsFilterAlmostDisjoint F) → 𝒜.Countable :=
  Iff.rfl

/-- A free filter `F` on `ℕ` is *conglomerated* if there exists a pairwise disjoint sequence
`D : ℕ → Set ℕ` of $F$-negligible sets such that $\bigcup_{n \in M} D_n$ is $F$-positive for
every infinite subset $M \subseteq \mathbb{N}$. -/
def IsConglomerated (F : Filter ℕ) : Prop :=
  F.IsFree ∧ ∃ D : ℕ → Set ℕ, Pairwise (Disjoint on D) ∧
    (∀ n : ℕ, D n ∈ F.negligibleIdeal) ∧
    ∀ M : Set ℕ, M.Infinite → F.IsPositiveSet (⋃ n ∈ M, D n)

/-- Definitional unfolding of `IsConglomerated`. -/
theorem isConglomerated_def (F : Filter ℕ) :
    IsConglomerated F = (F.IsFree ∧ ∃ D : ℕ → Set ℕ, Pairwise (Disjoint on D) ∧
      (∀ n : ℕ, D n ∈ F.negligibleIdeal) ∧
      ∀ M : Set ℕ, M.Infinite → F.IsPositiveSet (⋃ n ∈ M, D n)) :=
  rfl

/-- Logical equivalence unfolding `IsConglomerated`. -/
@[simp, grind =]
theorem isConglomerated_iff {F : Filter ℕ} :
    IsConglomerated F ↔ F.IsFree ∧ ∃ D : ℕ → Set ℕ, Pairwise (Disjoint on D) ∧
      (∀ n : ℕ, D n ∈ F.negligibleIdeal) ∧
      ∀ M : Set ℕ, M.Infinite → F.IsPositiveSet (⋃ n ∈ M, D n) :=
  Iff.rfl

/-- Every conglomerated filter on `ℕ` is free. -/
theorem IsConglomerated.isFree {F : Filter ℕ} (hF : IsConglomerated F) : F.IsFree :=
  hF.1

/-- Set-theoretic intersection $\bigcap \mathcal{W} = \{B \subseteq \mathbb{N} \mid \forall
\mathfrak{U} \in \mathcal{W},\, B \in \mathfrak{U}\}$ of a collection `W` of ultrafilters on `ℕ`,
realized in Mathlib's dual filter order as `sSup ((fun U ↦ (U : Filter ℕ)) '' W)`. -/
def ultrafilterInter (W : Set (Ultrafilter ℕ)) : Filter ℕ :=
  sSup ((fun U : Ultrafilter ℕ ↦ (U : Filter ℕ)) '' W)

/-- Definitional unfolding of `ultrafilterInter`. -/
theorem ultrafilterInter_def (W : Set (Ultrafilter ℕ)) :
    ultrafilterInter W = sSup ((fun U : Ultrafilter ℕ ↦ (U : Filter ℕ)) '' W) :=
  rfl

/-- Membership in `ultrafilterInter W` holds if and only if `B` belongs to every ultrafilter in
`W`. -/
@[simp, grind =]
theorem mem_ultrafilterInter_iff {W : Set (Ultrafilter ℕ)} {B : Set ℕ} :
    B ∈ ultrafilterInter W ↔ ∀ U ∈ W, B ∈ U := by
  simp [ultrafilterInter_def, Filter.mem_sSup]

/-- The intersection of the empty collection of ultrafilters is `⊥ : Filter ℕ` (whose set carrier
is `Set.univ`). -/
@[simp]
theorem ultrafilterInter_empty : ultrafilterInter ∅ = ⊥ := by
  simp [ultrafilterInter_def]

/-- The intersection of a singleton `{U}` is `(U : Filter ℕ)`. -/
@[simp]
theorem ultrafilterInter_singleton (U : Ultrafilter ℕ) :
    ultrafilterInter {U} = (U : Filter ℕ) := by
  simp [ultrafilterInter_def]

/-- Inserting an ultrafilter `U` into `W` takes the filter supremum `(U : Filter ℕ) ⊔ ...`
(set-theoretic intersection of filters). -/
@[simp]
theorem ultrafilterInter_insert (U : Ultrafilter ℕ) (W : Set (Ultrafilter ℕ)) :
    ultrafilterInter (insert U W) = (U : Filter ℕ) ⊔ ultrafilterInter W := by
  rw [ultrafilterInter_def, ultrafilterInter_def, Set.image_insert_eq, sSup_insert]

/-- Binary union law `ultrafilterInter (W₁ ∪ W₂) = ultrafilterInter W₁ ⊔ ultrafilterInter W₂`. -/
theorem ultrafilterInter_union (W₁ W₂ : Set (Ultrafilter ℕ)) :
    ultrafilterInter (W₁ ∪ W₂) = ultrafilterInter W₁ ⊔ ultrafilterInter W₂ := by
  rw [ultrafilterInter_def, ultrafilterInter_def, ultrafilterInter_def, Set.image_union, sSup_union]

/-- Monotonicity of `ultrafilterInter` in Mathlib's refinement order (`≤`): if `W₁ ⊆ W₂`, then
`ultrafilterInter W₁ ≤ ultrafilterInter W₂`. -/
theorem ultrafilterInter_mono {W₁ W₂ : Set (Ultrafilter ℕ)} (h : W₁ ⊆ W₂) :
    ultrafilterInter W₁ ≤ ultrafilterInter W₂ :=
  sSup_le_sSup (Set.image_mono h)

/-- Antitonicity of the set carrier of `ultrafilterInter` under collection inclusion: if
`W₁ ⊆ W₂`, then `(ultrafilterInter W₂).sets ⊆ (ultrafilterInter W₁).sets`. -/
theorem ultrafilterInter_anti {W₁ W₂ : Set (Ultrafilter ℕ)} (h : W₁ ⊆ W₂) :
    (ultrafilterInter W₂).sets ⊆ (ultrafilterInter W₁).sets :=
  ultrafilterInter_mono h

/-- Every member `U ∈ W` refines `ultrafilterInter W` (`(U : Filter ℕ) ≤ ultrafilterInter W`). -/
theorem le_ultrafilterInter {W : Set (Ultrafilter ℕ)} {U : Ultrafilter ℕ} (hU : U ∈ W) :
    (U : Filter ℕ) ≤ ultrafilterInter W :=
  le_sSup (Set.mem_image_of_mem _ hU)

/-- Splitting off a member `U ∈ W` expresses `ultrafilterInter W` as
`(U : Filter ℕ) ⊔ ultrafilterInter (W \ {U})`. -/
theorem ultrafilterInter_sup_of_mem {W : Set (Ultrafilter ℕ)} {U : Ultrafilter ℕ} (hU : U ∈ W) :
    (U : Filter ℕ) ⊔ ultrafilterInter (W \ {U}) = ultrafilterInter W := by
  rw [← ultrafilterInter_insert, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hU]

/-- For any non-empty collection `W` of free ultrafilters on `ℕ`, `ultrafilterInter W` is a free
filter. -/
theorem isFree_ultrafilterInter {W : Set (Ultrafilter ℕ)} (hW : W.Nonempty)
    (hfree : ∀ U ∈ W, U.IsFree) :
    (ultrafilterInter W).IsFree := by
  rw [Filter.isFree_iff]
  obtain ⟨U₀, hU₀⟩ := hW
  refine ⟨Filter.neBot_iff.mpr fun hbot ↦ ?_, ?_⟩
  · have hemp : (∅ : Set ℕ) ∈ ultrafilterInter W :=
      hbot.symm ▸ Filter.empty_mem_iff_bot.mpr rfl
    exact U₀.empty_notMem (mem_ultrafilterInter_iff.mp hemp U₀ hU₀)
  · rw [ultrafilterInter_def, sSup_le_iff]
    rintro _ ⟨U, hUW, rfl⟩
    exact (Ultrafilter.isFree_iff U).mp (hfree U hUW)

/-- A collection `W` of ultrafilters on `ℕ` is a *representation* of a filter `F` if every member
of `W` is free and `ultrafilterInter W = F`. -/
def IsUltrafilterRep (W : Set (Ultrafilter ℕ)) (F : Filter ℕ) : Prop :=
  (∀ U ∈ W, U.IsFree) ∧ ultrafilterInter W = F

/-- Definitional unfolding of `IsUltrafilterRep`. -/
theorem isUltrafilterRep_def (W : Set (Ultrafilter ℕ)) (F : Filter ℕ) :
    IsUltrafilterRep W F = ((∀ U ∈ W, U.IsFree) ∧ ultrafilterInter W = F) :=
  rfl

/-- Logical equivalence unfolding `IsUltrafilterRep`. -/
@[simp, grind =]
theorem isUltrafilterRep_iff {W : Set (Ultrafilter ℕ)} {F : Filter ℕ} :
    IsUltrafilterRep W F ↔ (∀ U ∈ W, U.IsFree) ∧ ultrafilterInter W = F :=
  Iff.rfl

/-- Any filter represented by a non-empty collection of free ultrafilters is free. -/
theorem IsUltrafilterRep.isFree {W : Set (Ultrafilter ℕ)} {F : Filter ℕ}
    (hrep : IsUltrafilterRep W F) (hW : W.Nonempty) :
    F.IsFree :=
  hrep.2 ▸ isFree_ultrafilterInter hW hrep.1

/-- For any non-empty countable collection `W` of free ultrafilters on `ℕ`, the intersection
filter `ultrafilterInter W` is generated by a statistical measure. -/
theorem exists_statisticalMeasure_of_countable_ultrafilterRep {W : Set (Ultrafilter ℕ)}
    (hW_ne : W.Nonempty) (hW_cnt : W.Countable) (hW_free : ∀ U ∈ W, U.IsFree) :
    ∃ μ : StatisticalMeasure, statisticalFilter μ = ultrafilterInter W := by
  obtain ⟨U, rfl⟩ := hW_cnt.exists_eq_range hW_ne
  have hU : ∀ n : ℕ, (U n).IsFree := fun n ↦ hW_free (U n) (Set.mem_range_self n)
  let a : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by positivity
  have ha_sum : HasSum a 1 := by
    have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) ((1 - (1 / 2 : ℝ))⁻¹) :=
      hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hmul : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n)
        ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹) :=
      hgeom.mul_left (1 / 2 : ℝ)
    have heq_fn : (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) = a := by
      ext n
      dsimp [a]
      ring
    have heq_val : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ = 1 := by norm_num
    rwa [heq_fn, heq_val] at hmul
  refine ⟨convexSumStatisticalMeasure
      (fun n ↦ ultrafilterStatisticalMeasure (U n) (hU n)) a ha_pos ha_sum, ?_⟩
  rw [statisticalFilter_convexSum_ultrafilterStatisticalMeasure U hU ha_pos ha_sum]
  ext B
  simp [Filter.mem_iSup]

/-- If `W` is a non-empty countable ultrafilter representation of `F`, then `F` is generated by a
statistical measure. -/
theorem IsUltrafilterRep.exists_statisticalMeasure_of_countable
    {W : Set (Ultrafilter ℕ)} {F : Filter ℕ} (hrep : IsUltrafilterRep W F)
    (hW_ne : W.Nonempty) (hW_cnt : W.Countable) :
    ∃ μ : StatisticalMeasure, statisticalFilter μ = F := by
  rw [← hrep.2]
  exact exists_statisticalMeasure_of_countable_ultrafilterRep hW_ne hW_cnt hrep.1

/-- A collection `W` of free ultrafilters on `ℕ` with at least two elements (`W.Nontrivial`) is
*minimal* if removing any member `U ∈ W` strictly alters `ultrafilterInter W`. -/
def IsMinimalUltrafilterColl (W : Set (Ultrafilter ℕ)) : Prop :=
  (∀ U ∈ W, U.IsFree) ∧ W.Nontrivial ∧
    ∀ U ∈ W, ultrafilterInter W ≠ ultrafilterInter (W \ {U})

/-- Definitional unfolding of `IsMinimalUltrafilterColl`. -/
theorem isMinimalUltrafilterColl_def (W : Set (Ultrafilter ℕ)) :
    IsMinimalUltrafilterColl W = ((∀ U ∈ W, U.IsFree) ∧ W.Nontrivial ∧
      ∀ U ∈ W, ultrafilterInter W ≠ ultrafilterInter (W \ {U})) :=
  rfl

/-- Logical equivalence unfolding `IsMinimalUltrafilterColl`. -/
@[simp, grind =]
theorem isMinimalUltrafilterColl_iff {W : Set (Ultrafilter ℕ)} :
    IsMinimalUltrafilterColl W ↔ (∀ U ∈ W, U.IsFree) ∧ W.Nontrivial ∧
      ∀ U ∈ W, ultrafilterInter W ≠ ultrafilterInter (W \ {U}) :=
  Iff.rfl

/-- `W` is a *minimal representation* of `F` if `W` is a minimal collection of free ultrafilters
and `ultrafilterInter W = F`. -/
def IsMinimalUltrafilterRep (W : Set (Ultrafilter ℕ)) (F : Filter ℕ) : Prop :=
  IsMinimalUltrafilterColl W ∧ ultrafilterInter W = F

/-- Definitional unfolding of `IsMinimalUltrafilterRep`. -/
theorem isMinimalUltrafilterRep_def (W : Set (Ultrafilter ℕ)) (F : Filter ℕ) :
    IsMinimalUltrafilterRep W F = (IsMinimalUltrafilterColl W ∧ ultrafilterInter W = F) :=
  rfl

/-- Logical equivalence unfolding `IsMinimalUltrafilterRep`. -/
@[simp, grind =]
theorem isMinimalUltrafilterRep_iff {W : Set (Ultrafilter ℕ)} {F : Filter ℕ} :
    IsMinimalUltrafilterRep W F ↔ IsMinimalUltrafilterColl W ∧ ultrafilterInter W = F :=
  Iff.rfl

/-- Every minimal ultrafilter representation of `F` is an ultrafilter representation of `F`. -/
theorem IsMinimalUltrafilterRep.isUltrafilterRep {W : Set (Ultrafilter ℕ)} {F : Filter ℕ}
    (h : IsMinimalUltrafilterRep W F) :
    IsUltrafilterRep W F :=
  ⟨h.1.1, h.2⟩

/-- Any filter admitting a minimal ultrafilter representation is free. -/
theorem IsMinimalUltrafilterRep.isFree {W : Set (Ultrafilter ℕ)} {F : Filter ℕ}
    (h : IsMinimalUltrafilterRep W F) :
    F.IsFree :=
  h.isUltrafilterRep.isFree h.1.2.1.nonempty

/-- A filter `F` on `ℕ` is *min-representable* if either `F` is a free ultrafilter or `F`
possesses a minimal ultrafilter representation. -/
def IsMinRepresentable (F : Filter ℕ) : Prop :=
  (∃ U : Ultrafilter ℕ, U.IsFree ∧ (U : Filter ℕ) = F) ∨
    ∃ W : Set (Ultrafilter ℕ), IsMinimalUltrafilterRep W F

/-- Definitional unfolding of `IsMinRepresentable`. -/
theorem isMinRepresentable_def (F : Filter ℕ) :
    IsMinRepresentable F = ((∃ U : Ultrafilter ℕ, U.IsFree ∧ (U : Filter ℕ) = F) ∨
      ∃ W : Set (Ultrafilter ℕ), IsMinimalUltrafilterRep W F) :=
  rfl

/-- Logical equivalence unfolding `IsMinRepresentable`. -/
@[simp, grind =]
theorem isMinRepresentable_iff {F : Filter ℕ} :
    IsMinRepresentable F ↔ (∃ U : Ultrafilter ℕ, U.IsFree ∧ (U : Filter ℕ) = F) ∨
      ∃ W : Set (Ultrafilter ℕ), IsMinimalUltrafilterRep W F :=
  Iff.rfl

/-- Every min-representable filter on `ℕ` is free. -/
theorem IsMinRepresentable.isFree {F : Filter ℕ} (h : IsMinRepresentable F) : F.IsFree := by
  rcases h with ⟨U, hU, rfl⟩ | ⟨W, hW⟩
  · exact (Ultrafilter.isFree_iff_coe_isFree U).mp hU
  · exact hW.isFree

/-- A free filter `F` on `ℕ` is *extremely not min-representable* if for every $F$-positive set
`A`, the trace `filterTrace F A` on `↥A` is not an ultrafilter. -/
def IsExtremelyNotMinRepresentable (F : Filter ℕ) : Prop :=
  F.IsFree ∧ ∀ A : Set ℕ, F.IsPositiveSet A →
    ¬ ∃ V : Ultrafilter ↥A, (V : Filter ↥A) = filterTrace F A

/-- Definitional unfolding of `IsExtremelyNotMinRepresentable`. -/
theorem isExtremelyNotMinRepresentable_def (F : Filter ℕ) :
    IsExtremelyNotMinRepresentable F =
      (F.IsFree ∧ ∀ A : Set ℕ, F.IsPositiveSet A →
        ¬ ∃ V : Ultrafilter ↥A, (V : Filter ↥A) = filterTrace F A) :=
  rfl

/-- Logical equivalence unfolding `IsExtremelyNotMinRepresentable`. -/
@[simp, grind =]
theorem isExtremelyNotMinRepresentable_iff {F : Filter ℕ} :
    IsExtremelyNotMinRepresentable F ↔
      F.IsFree ∧ ∀ A : Set ℕ, F.IsPositiveSet A →
        ¬ ∃ V : Ultrafilter ↥A, (V : Filter ↥A) = filterTrace F A :=
  Iff.rfl

/-- Every extremely not min-representable filter on `ℕ` is free. -/
theorem IsExtremelyNotMinRepresentable.isFree {F : Filter ℕ}
    (h : IsExtremelyNotMinRepresentable F) :
    F.IsFree :=
  h.1

/-- An ultrafilter `U` on `ℕ` is *inavoidable* for a filter `F` if `U ∈ W` for every ultrafilter
representation `W` of `F`. -/
def IsInavoidable (U : Ultrafilter ℕ) (F : Filter ℕ) : Prop :=
  ∀ W : Set (Ultrafilter ℕ), IsUltrafilterRep W F → U ∈ W

/-- Definitional unfolding of `IsInavoidable`. -/
theorem isInavoidable_def (U : Ultrafilter ℕ) (F : Filter ℕ) :
    IsInavoidable U F = ∀ W : Set (Ultrafilter ℕ), IsUltrafilterRep W F → U ∈ W :=
  rfl

/-- Logical equivalence unfolding `IsInavoidable`. -/
@[simp, grind =]
theorem isInavoidable_iff {U : Ultrafilter ℕ} {F : Filter ℕ} :
    IsInavoidable U F ↔ ∀ W : Set (Ultrafilter ℕ), IsUltrafilterRep W F → U ∈ W :=
  Iff.rfl

end Papers.arxiv_2012_02866
