module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Friedrich, Andreas Göbel, Martin S.
   Krejca, Marcus Pappik, "Polymer Dynamics via Cliques: New Conditions for Approximations",
   arXiv:2007.08293, https://arxiv.org/abs/2007.08293, DOI:
   https://doi.org/10.1016/j.tcs.2022.11.035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.Probabilistic
public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2007_08293.TotalVariationAndStopping
public import TauCeti.Probability.Distributions.HardCore
public import TauCeti.Probability.Kernel.PMF

import Mathlib.Analysis.Complex.Exponential

/-!
# Definitions for Polymer Dynamics via Cliques

Core definitions, structures, probability kernels, truncation operators, computational feasibility
predicates, and hard-core expander constructions for *Polymer Dynamics via Cliques: New Conditions
for Approximations* (`arXiv:2007.08293`).

## Main declarations

- `Papers.arxiv_2007_08293.PolymerModel`, `polymerGraph`, `IsPolymerFamily`, `PolymerFamily`,
  `familyWeight`, `partitionFunction`, `gibbsPMF`, `gibbsMeasure`
- `Papers.arxiv_2007_08293.RestrictedFamily`, `restrictedPartitionFunction`,
  `restrictedGibbsPMF`, `restrictedGibbsMeasure`
- `Papers.arxiv_2007_08293.IsPolymerClique`, `CliqueCover`, `zMax`, `zWeight`
- `Papers.arxiv_2007_08293.SatisfiesPMC`, `SatisfiesSPMC`, `SatisfiesFPC`, `SizeFunction`,
  `truncSet`, `truncTailSet`, `truncModel`, `SatisfiesCTC`
- `Papers.arxiv_2007_08293.cliqueStepPMF`, `cliqueDynamicsPMF`, `cliqueDynamicsKernel`,
  `kernelMixingTime`, `IsEpsApproxDist`, `IsRandEpsApprox`
- `Papers.arxiv_2007_08293.selfReducibilityPrefix`, `selfReducibilityRatio`,
  `PolymerOracleAlg`, `IsBipartiteAlphaExpander`, `hcPolymer`, `hcPartitionFunction`,
  `hcPolymerModel`, `hcSidePartition`
- Non-vacuity witnesses: `singletonPolymerModel`, `singletonCliqueCover`, `twoCompatPolymerModel`,
  `exists_nontrivial_polymerModel_witness`

## Source correspondence

- `content/introduction.tex`: polymer model, partition function,
  Gibbs distribution, `def:pmc`, `def:ctc`.
- `content/preliminaries.tex`: approximate sampling, randomized
  `ε`-approximation, restricted models, cliques, clique covers, `mixingTime`.
- `content/polymer_dynamics.tex`: `def:markov_chain`, `z_γ`,
  `def:fpc`.
- `content/algorithmic.tex`: computational feasibility, `eq:spmc`,
  `K_i`, `σ_i`.
- `content/clique_truncation.tex`: `def:size`, `def:truncation`.
- `content/appendix.tex`: bipartite `α`-expander, `P^{(L)}`,
  `P^{(R)}`.

## Formalization Notes

None in definitions; see `README.md` (`## Formalization Notes`) for theorem-statement discrepancies
handled in downstream modules.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2007_08293

/-! ### 1. Polymer Models, Families, Partition Function, and Gibbs Distribution -/

/-- An abstract polymer model `P = (C, w, incompat)`: a nonempty countable polymer space `C`, an
incompatibility simple graph `graph : SimpleGraph C` (yielding the reflexive symmetric relation
`P.incompat γ γ' ↔ γ = γ' ∨ P.graph.Adj γ γ'`), positive real weights `weight`, and a finite
(summable) partition function. -/
@[ext]
structure PolymerModel (C : Type*) where
  /-- Simple graph encoding incompatibility between distinct polymers. -/
  graph : SimpleGraph C
  /-- Positive real weight assigned to each polymer. -/
  weight : C → ℝ
  /-- Positivity of polymer weights. -/
  weight_pos : ∀ γ, 0 < weight γ
  /-- Countability of the polymer space. -/
  countable : Countable C
  /-- Nonemptiness of the polymer space. -/
  nonempty : Nonempty C
  /-- Summability of products of weights over all polymer families (finite partition function). -/
  summable_familyWeight :
    Summable fun Γ : {Γ : Finset C // ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ graph.Adj γ γ'} ↦
      ∏ γ ∈ Γ.1, weight γ

section PolymerCore

variable {C : Type*}

/-- Reflexive symmetric incompatibility relation `γ ≁ γ'` induced by `P.graph`. -/
def PolymerModel.incompat (P : PolymerModel C) (γ γ' : C) : Prop :=
  γ = γ' ∨ P.graph.Adj γ γ'

lemma PolymerModel.incompat_def (P : PolymerModel C) (γ γ' : C) :
    P.incompat γ γ' = (γ = γ' ∨ P.graph.Adj γ γ') := by rfl

lemma PolymerModel.incompat_iff (P : PolymerModel C) (γ γ' : C) :
    P.incompat γ γ' ↔ γ = γ' ∨ P.graph.Adj γ γ' := Iff.rfl

/-- Every polymer is incompatible with itself. -/
lemma PolymerModel.incompat_refl (P : PolymerModel C) (γ : C) : P.incompat γ γ :=
  Or.inl rfl

/-- Incompatibility is symmetric. -/
lemma PolymerModel.incompat_symm (P : PolymerModel C) {γ γ' : C} (h : P.incompat γ γ') :
    P.incompat γ' γ :=
  h.elim (fun heq ↦ Or.inl heq.symm) (fun hadj ↦ Or.inr hadj.symm)

/-- The polymer graph `(C, incompat)` obtained by forgetting reflexivity of `P.incompat`. -/
def polymerGraph (P : PolymerModel C) : SimpleGraph C := P.graph

lemma polymerGraph_def (P : PolymerModel C) : polymerGraph P = P.graph := by rfl

@[simp]
lemma polymerGraph_adj (P : PolymerModel C) (γ γ' : C) :
    (polymerGraph P).Adj γ γ' ↔ γ ≠ γ' ∧ P.incompat γ γ' := by
  rw [polymerGraph_def, PolymerModel.incompat_iff]
  exact ⟨fun h ↦ ⟨P.graph.ne_of_adj h, Or.inr h⟩, fun ⟨hne, h⟩ ↦ h.resolve_left hne⟩

/-- Compatibility predicate on a finite subset `Γ : Finset C`: distinct elements of `Γ` are
pairwise compatible. -/
def IsPolymerFamily (P : PolymerModel C) (Γ : Finset C) : Prop :=
  ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ P.incompat γ γ'

lemma isPolymerFamily_def (P : PolymerModel C) (Γ : Finset C) :
    IsPolymerFamily P Γ = ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ P.incompat γ γ' := by rfl

lemma isPolymerFamily_iff {P : PolymerModel C} {Γ : Finset C} :
    IsPolymerFamily P Γ ↔ ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ P.incompat γ γ' := Iff.rfl

/-- A finite subset is a polymer family if and only if it is an independent set of
`polymerGraph P`. -/
theorem isPolymerFamily_iff_isIndepSet {P : PolymerModel C} {Γ : Finset C} :
    IsPolymerFamily P Γ ↔ (polymerGraph P).IsIndepSet (Γ : Set C) := by
  simp only [isPolymerFamily_iff, SimpleGraph.IsIndepSet, Set.Pairwise, Finset.mem_coe,
    polymerGraph_adj, not_and]
  exact ⟨fun h _ ha _ hb hne _ ↦ h _ ha _ hb hne, fun h _ ha _ hb hne ↦ h ha hb hne hne⟩

@[simp]
theorem isPolymerFamily_empty (P : PolymerModel C) : IsPolymerFamily P ∅ := by
  simp [isPolymerFamily_iff]

@[simp]
theorem isPolymerFamily_singleton (P : PolymerModel C) (γ : C) : IsPolymerFamily P {γ} := by
  intro a ha b hb hne
  simp only [Finset.mem_singleton] at ha hb
  exact (hne (ha.trans hb.symm)).elim

/-- A bundled finite polymer family `Γ ∈ ℱ(P)`. -/
@[ext]
structure PolymerFamily (P : PolymerModel C) where
  /-- Underlying finite set of pairwise compatible polymers. -/
  val : Finset C
  /-- Pairwise compatibility of distinct polymers in `val`. -/
  prop : IsPolymerFamily P val

instance instEmptyCollectionPolymerFamily (P : PolymerModel C) :
    EmptyCollection (PolymerFamily P) :=
  ⟨⟨∅, isPolymerFamily_empty P⟩⟩

@[simp]
lemma empty_polymerFamily_val (P : PolymerModel C) :
    (∅ : PolymerFamily P).val = ∅ := rfl

instance instNonemptyPolymerFamily (P : PolymerModel C) : Nonempty (PolymerFamily P) :=
  ⟨∅⟩

/-- Equivalence between `PolymerFamily P` and the underlying sigma/subtype of compatible finsets.
-/
def polymerFamilyEquivSubtype (P : PolymerModel C) :
    PolymerFamily P ≃ {Γ : Finset C // ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ P.incompat γ γ'} where
  toFun Γ := ⟨Γ.val, Γ.prop⟩
  invFun Γ := ⟨Γ.1, Γ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma polymerFamilyEquivSubtype_apply (P : PolymerModel C) (Γ : PolymerFamily P) :
    (polymerFamilyEquivSubtype P Γ).1 = Γ.val := by rfl

@[simp]
lemma polymerFamilyEquivSubtype_symm_apply (P : PolymerModel C)
    (Γ : {Γ : Finset C // ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ P.incompat γ γ'}) :
    ((polymerFamilyEquivSubtype P).symm Γ).val = Γ.1 := by rfl

instance instCountablePolymerFamily (P : PolymerModel C) : Countable (PolymerFamily P) := by
  let _ : Countable C := P.countable
  exact (polymerFamilyEquivSubtype P).injective.countable

instance instFinitePolymerFamily [Finite C] (P : PolymerModel C) : Finite (PolymerFamily P) :=
  Finite.of_injective PolymerFamily.val fun _ _ h ↦ PolymerFamily.ext h

noncomputable instance instFintypePolymerFamily [Finite C] (P : PolymerModel C) :
    Fintype (PolymerFamily P) :=
  Fintype.ofFinite _

noncomputable instance instDecidableEqPolymerFamily (P : PolymerModel C) :
    DecidableEq (PolymerFamily P) := by
  classical
  exact inferInstance

instance instMeasurableSpacePolymerFamily (P : PolymerModel C) :
    MeasurableSpace (PolymerFamily P) := ⊤

instance instMeasurableSingletonClassPolymerFamily (P : PolymerModel C) :
    MeasurableSingletonClass (PolymerFamily P) := ⟨fun _ ↦ trivial⟩

/-- Weight `∏ γ ∈ Γ, w_γ` of a polymer family `Γ`. -/
noncomputable def familyWeight (P : PolymerModel C) (Γ : PolymerFamily P) : ℝ :=
  ∏ γ ∈ Γ.val, P.weight γ

lemma familyWeight_def (P : PolymerModel C) (Γ : PolymerFamily P) :
    familyWeight P Γ = ∏ γ ∈ Γ.val, P.weight γ := by rfl

@[simp]
lemma familyWeight_empty (P : PolymerModel C) : familyWeight P ∅ = 1 := by
  simp [familyWeight_def]

theorem familyWeight_pos (P : PolymerModel C) (Γ : PolymerFamily P) :
    0 < familyWeight P Γ :=
  Finset.prod_pos fun γ _ ↦ P.weight_pos γ

theorem familyWeight_nonneg (P : PolymerModel C) (Γ : PolymerFamily P) :
    0 ≤ familyWeight P Γ :=
  (familyWeight_pos P Γ).le

theorem summable_familyWeight (P : PolymerModel C) : Summable (familyWeight P) := by
  let φ : PolymerFamily P → {Γ : Finset C // ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ P.graph.Adj γ γ'} :=
    fun Γ ↦ ⟨Γ.val, fun γ hγ γ' hγ' hne hadj ↦ Γ.prop γ hγ γ' hγ' hne (Or.inr hadj)⟩
  have hφ_inj : Function.Injective φ := fun a b h ↦ PolymerFamily.ext (congrArg Subtype.val h)
  have heq : familyWeight P =
      (fun Γ : {Γ : Finset C // ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ P.graph.Adj γ γ'} ↦
        ∏ γ ∈ Γ.1, P.weight γ) ∘ φ := rfl
  rw [heq]
  exact P.summable_familyWeight.comp_injective hφ_inj

/-- Partition function `Z_P = ∑' Γ, familyWeight P Γ` of a polymer model `P`. -/
noncomputable def partitionFunction (P : PolymerModel C) : ℝ :=
  ∑' Γ : PolymerFamily P, familyWeight P Γ

lemma partitionFunction_def (P : PolymerModel C) :
    partitionFunction P = ∑' Γ : PolymerFamily P, familyWeight P Γ := by rfl

theorem one_le_partitionFunction (P : PolymerModel C) : 1 ≤ partitionFunction P := by
  rw [partitionFunction_def]
  have h := (summable_familyWeight P).le_tsum (∅ : PolymerFamily P)
    fun Γ _ ↦ familyWeight_nonneg P Γ
  simpa only [familyWeight_empty] using h

theorem partitionFunction_pos (P : PolymerModel C) : 0 < partitionFunction P :=
  lt_of_lt_of_le zero_lt_one (one_le_partitionFunction P)

/-- Gibbs probability mass function `μ_P` over `PolymerFamily P`. -/
noncomputable def gibbsPMF (P : PolymerModel C) : PMF (PolymerFamily P) :=
  ⟨fun Γ ↦ ENNReal.ofReal (familyWeight P Γ / partitionFunction P), by
    have hsum :
        Summable fun Γ : PolymerFamily P ↦
          ENNReal.ofReal (familyWeight P Γ / partitionFunction P) :=
      CompleteLattice.summable
    have hZ_pos : 0 < partitionFunction P := partitionFunction_pos P
    have hnorm :
        ∑' Γ : PolymerFamily P, ENNReal.ofReal (familyWeight P Γ / partitionFunction P) = 1 := by
      have hs : Summable fun Γ : PolymerFamily P ↦ familyWeight P Γ / partitionFunction P :=
        (summable_familyWeight P).div_const _
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun Γ ↦ div_nonneg (familyWeight_nonneg P Γ) hZ_pos.le) hs]
      rw [tsum_div_const, ← partitionFunction_def P, div_self hZ_pos.ne', ENNReal.ofReal_one]
    exact hnorm ▸ hsum.hasSum⟩

lemma gibbsPMF_def (P : PolymerModel C) :
    (gibbsPMF P : PolymerFamily P → ℝ≥0∞) =
      fun Γ ↦ ENNReal.ofReal (familyWeight P Γ / partitionFunction P) := by rfl

@[simp]
lemma gibbsPMF_apply (P : PolymerModel C) (Γ : PolymerFamily P) :
    gibbsPMF P Γ = ENNReal.ofReal (familyWeight P Γ / partitionFunction P) := by rfl

theorem gibbsPMF_pos (P : PolymerModel C) (Γ : PolymerFamily P) : 0 < gibbsPMF P Γ := by
  rw [gibbsPMF_apply, ENNReal.ofReal_pos]
  exact div_pos (familyWeight_pos P Γ) (partitionFunction_pos P)

/-- Gibbs probability measure on `PolymerFamily P`. -/
noncomputable def gibbsMeasure (P : PolymerModel C) : Measure (PolymerFamily P) :=
  (gibbsPMF P).toMeasure

lemma gibbsMeasure_def (P : PolymerModel C) :
    gibbsMeasure P = (gibbsPMF P).toMeasure := by rfl

noncomputable instance instIsProbabilityMeasureGibbsMeasure (P : PolymerModel C) :
    IsProbabilityMeasure (gibbsMeasure P) := by
  rw [gibbsMeasure_def]
  infer_instance

@[simp]
lemma gibbsMeasure_singleton (P : PolymerModel C) (Γ : PolymerFamily P) :
    gibbsMeasure P {Γ} = ENNReal.ofReal (familyWeight P Γ / partitionFunction P) := by
  rw [gibbsMeasure_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton Γ),
    gibbsPMF_apply]

/-! ### 2. Restricted Polymer Models -/

/-- Polymer families restricted to a subset `B ⊆ C` (`ℱ_B(P)`). -/
@[ext]
structure RestrictedFamily (P : PolymerModel C) (B : Set C) where
  /-- Underlying finite set of polymers. -/
  val : Finset C
  /-- Pairwise compatibility. -/
  isFamily : IsPolymerFamily P val
  /-- Containment in `B`. -/
  subset : (val : Set C) ⊆ B

/-- Forgetful embedding from `RestrictedFamily P B` into `PolymerFamily P`. -/
def RestrictedFamily.toPolymerFamily {P : PolymerModel C} {B : Set C}
    (Γ : RestrictedFamily P B) : PolymerFamily P :=
  ⟨Γ.val, Γ.isFamily⟩

@[simp]
lemma RestrictedFamily.toPolymerFamily_val {P : PolymerModel C} {B : Set C}
    (Γ : RestrictedFamily P B) : Γ.toPolymerFamily.val = Γ.val := by rfl

theorem RestrictedFamily.toPolymerFamily_injective (P : PolymerModel C) (B : Set C) :
    Function.Injective (RestrictedFamily.toPolymerFamily (P := P) (B := B)) := by
  intro Γ₁ Γ₂ h
  ext1
  exact congrArg PolymerFamily.val h

instance instEmptyCollectionRestrictedFamily (P : PolymerModel C) (B : Set C) :
    EmptyCollection (RestrictedFamily P B) :=
  ⟨⟨∅, isPolymerFamily_empty P, by simp⟩⟩

@[simp]
lemma empty_restrictedFamily_val (P : PolymerModel C) (B : Set C) :
    (∅ : RestrictedFamily P B).val = ∅ := rfl

instance instNonemptyRestrictedFamily (P : PolymerModel C) (B : Set C) :
    Nonempty (RestrictedFamily P B) :=
  ⟨∅⟩

instance instCountableRestrictedFamily (P : PolymerModel C) (B : Set C) :
    Countable (RestrictedFamily P B) :=
  (RestrictedFamily.toPolymerFamily_injective P B).countable

instance instFiniteRestrictedFamily [Finite C] (P : PolymerModel C) (B : Set C) :
    Finite (RestrictedFamily P B) :=
  Finite.of_injective RestrictedFamily.val fun _ _ h ↦ RestrictedFamily.ext h

noncomputable instance instFintypeRestrictedFamily [Finite C] (P : PolymerModel C) (B : Set C) :
    Fintype (RestrictedFamily P B) :=
  Fintype.ofFinite _

noncomputable instance instDecidableEqRestrictedFamily (P : PolymerModel C) (B : Set C) :
    DecidableEq (RestrictedFamily P B) := by
  classical
  exact inferInstance

instance instMeasurableSpaceRestrictedFamily (P : PolymerModel C) (B : Set C) :
    MeasurableSpace (RestrictedFamily P B) := ⊤

instance instMeasurableSingletonClassRestrictedFamily (P : PolymerModel C) (B : Set C) :
    MeasurableSingletonClass (RestrictedFamily P B) := ⟨fun _ ↦ trivial⟩

theorem summable_restrictedFamilyWeight (P : PolymerModel C) (B : Set C) :
    Summable fun Γ : RestrictedFamily P B ↦ familyWeight P Γ.toPolymerFamily :=
  (summable_familyWeight P).comp_injective (RestrictedFamily.toPolymerFamily_injective P B)

/-- Restricted partition function `Z_{\mid B}` over `RestrictedFamily P B`. -/
noncomputable def restrictedPartitionFunction (P : PolymerModel C) (B : Set C) : ℝ :=
  ∑' Γ : RestrictedFamily P B, familyWeight P Γ.toPolymerFamily

lemma restrictedPartitionFunction_def (P : PolymerModel C) (B : Set C) :
    restrictedPartitionFunction P B =
      ∑' Γ : RestrictedFamily P B, familyWeight P Γ.toPolymerFamily := by rfl

theorem one_le_restrictedPartitionFunction (P : PolymerModel C) (B : Set C) :
    1 ≤ restrictedPartitionFunction P B := by
  rw [restrictedPartitionFunction_def]
  have h := (summable_restrictedFamilyWeight P B).le_tsum (∅ : RestrictedFamily P B)
    fun Γ _ ↦ familyWeight_nonneg P Γ.toPolymerFamily
  simpa only [RestrictedFamily.toPolymerFamily, empty_restrictedFamily_val, familyWeight_def,
    Finset.prod_empty] using h

theorem restrictedPartitionFunction_pos (P : PolymerModel C) (B : Set C) :
    0 < restrictedPartitionFunction P B :=
  lt_of_lt_of_le zero_lt_one (one_le_restrictedPartitionFunction P B)

@[simp]
theorem restrictedPartitionFunction_empty (P : PolymerModel C) :
    restrictedPartitionFunction P ∅ = 1 := by
  have huniq : ∀ Γ : RestrictedFamily P ∅, Γ = ∅ := by
    intro Γ
    ext1
    have hsub : (Γ.val : Set C) ⊆ ∅ := Γ.subset
    rw [Set.subset_empty_iff, Finset.coe_eq_empty] at hsub
    exact hsub
  rw [restrictedPartitionFunction_def,
    tsum_eq_single (∅ : RestrictedFamily P ∅) fun Γ hΓ ↦ absurd (huniq Γ) hΓ]
  simp [RestrictedFamily.toPolymerFamily, familyWeight_def]

@[simp]
theorem restrictedPartitionFunction_univ (P : PolymerModel C) :
    restrictedPartitionFunction P Set.univ = partitionFunction P := by
  let e : RestrictedFamily P Set.univ ≃ PolymerFamily P :=
    ⟨RestrictedFamily.toPolymerFamily, fun Γ ↦ ⟨Γ.val, Γ.prop, Set.subset_univ _⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [restrictedPartitionFunction_def, partitionFunction_def]
  exact e.tsum_eq (fun Γ ↦ familyWeight P Γ)

private lemma hasSum_ofReal_div_self {α : Type*} {f : α → ℝ} {Z : ℝ}
    (hf_nonneg : ∀ a, 0 ≤ f a) (hZ : 0 < Z) (hf : Summable f) (hsum : ∑' a, f a = Z) :
    HasSum (fun a ↦ ENNReal.ofReal (f a / Z)) 1 := by
  have h1 : Summable fun a ↦ ENNReal.ofReal (f a / Z) := CompleteLattice.summable
  have h2 : ∑' a, ENNReal.ofReal (f a / Z) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ div_nonneg (hf_nonneg a) hZ.le) (hf.div_const Z),
      tsum_div_const, hsum, div_self hZ.ne', ENNReal.ofReal_one]
  exact h2 ▸ h1.hasSum

/-- Restricted Gibbs PMF `μ_{\mid B}` over `RestrictedFamily P B`. -/
noncomputable def restrictedGibbsPMF (P : PolymerModel C) (B : Set C) :
    PMF (RestrictedFamily P B) :=
  ⟨fun Γ ↦ ENNReal.ofReal
      (familyWeight P Γ.toPolymerFamily / restrictedPartitionFunction P B),
    hasSum_ofReal_div_self
      (fun Γ ↦ familyWeight_nonneg P Γ.toPolymerFamily)
      (restrictedPartitionFunction_pos P B)
      (summable_restrictedFamilyWeight P B)
      (restrictedPartitionFunction_def P B).symm⟩

lemma restrictedGibbsPMF_def (P : PolymerModel C) (B : Set C) :
    (restrictedGibbsPMF P B : RestrictedFamily P B → ℝ≥0∞) = fun Γ ↦
      ENNReal.ofReal (familyWeight P Γ.toPolymerFamily / restrictedPartitionFunction P B) := by rfl

@[simp]
lemma restrictedGibbsPMF_apply (P : PolymerModel C) (B : Set C) (Γ : RestrictedFamily P B) :
    restrictedGibbsPMF P B Γ =
      ENNReal.ofReal (familyWeight P Γ.toPolymerFamily / restrictedPartitionFunction P B) := by rfl

/-- Restricted Gibbs measure on `RestrictedFamily P B`. -/
noncomputable def restrictedGibbsMeasure (P : PolymerModel C) (B : Set C) :
    Measure (RestrictedFamily P B) :=
  (restrictedGibbsPMF P B).toMeasure

lemma restrictedGibbsMeasure_def (P : PolymerModel C) (B : Set C) :
    restrictedGibbsMeasure P B = (restrictedGibbsPMF P B).toMeasure := by rfl

noncomputable instance instIsProbabilityMeasureRestrictedGibbsMeasure
    (P : PolymerModel C) (B : Set C) :
    IsProbabilityMeasure (restrictedGibbsMeasure P B) := by
  rw [restrictedGibbsMeasure_def]
  infer_instance

/-! ### 3. Polymer Cliques, Clique Covers, and Weight Sums -/

/-- A subset `Λ ⊆ C` is a polymer clique if all polymers in `Λ` are pairwise incompatible. -/
def IsPolymerClique (P : PolymerModel C) (Λ : Set C) : Prop :=
  ∀ γ ∈ Λ, ∀ γ' ∈ Λ, P.incompat γ γ'

lemma isPolymerClique_def (P : PolymerModel C) (Λ : Set C) :
    IsPolymerClique P Λ = ∀ γ ∈ Λ, ∀ γ' ∈ Λ, P.incompat γ γ' := by rfl

@[simp]
lemma isPolymerClique_iff {P : PolymerModel C} {Λ : Set C} :
    IsPolymerClique P Λ ↔ ∀ γ ∈ Λ, ∀ γ' ∈ Λ, P.incompat γ γ' := Iff.rfl

theorem card_le_one_of_isPolymerClique {P : PolymerModel C} {Λ : Set C}
    (hΛ : IsPolymerClique P Λ) (Γ : RestrictedFamily P Λ) : Γ.val.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  by_contra hne
  exact Γ.isFamily a ha b hb hne (hΛ a (Γ.subset ha) b (Γ.subset hb))

/-- Equivalence between `RestrictedFamily P Λ` and `Option Λ` when `Λ` is a polymer clique. -/
noncomputable def restrictedFamilyCliqueEquiv {P : PolymerModel C} {Λ : Set C}
    (hΛ : IsPolymerClique P Λ) : RestrictedFamily P Λ ≃ Option Λ where
  toFun Γ := by
    classical
    exact if h : Γ.val.Nonempty then
      some ⟨h.choose, Γ.subset h.choose_spec⟩
    else none
  invFun
    | none => ∅
    | some γ => ⟨{γ.1}, isPolymerFamily_singleton P γ.1, by simp [γ.2]⟩
  left_inv Γ := by
    classical
    by_cases h : Γ.val.Nonempty
    · simp only [h, ↓reduceDIte]
      ext1
      have hcard : Γ.val.card ≤ 1 := card_le_one_of_isPolymerClique hΛ Γ
      have hsub : {h.choose} ⊆ Γ.val := Finset.singleton_subset_iff.mpr h.choose_spec
      have hcard1 : Γ.val.card = 1 :=
        le_antisymm hcard (Finset.card_pos.mpr h)
      exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard1])
    · simp only [h, ↓reduceDIte]
      ext1
      exact (Finset.not_nonempty_iff_eq_empty.mp h).symm
  right_inv
    | none => by simp
    | some γ => by
      classical
      have hne : ({γ.1} : Finset C).Nonempty := Finset.singleton_nonempty γ.1
      simp only [hne, ↓reduceDIte]
      have hch : hne.choose = γ.1 := Finset.mem_singleton.mp hne.choose_spec
      exact congrArg some (Subtype.ext hch)

@[simp]
lemma restrictedFamilyCliqueEquiv_empty {P : PolymerModel C} {Λ : Set C}
    (hΛ : IsPolymerClique P Λ) :
    restrictedFamilyCliqueEquiv hΛ ∅ = none := by
  classical
  simp [restrictedFamilyCliqueEquiv]

@[simp]
lemma restrictedFamilyCliqueEquiv_symm_none {P : PolymerModel C} {Λ : Set C}
    (hΛ : IsPolymerClique P Λ) :
    (restrictedFamilyCliqueEquiv hΛ).symm none = ∅ := by rfl

@[simp]
lemma restrictedFamilyCliqueEquiv_symm_some {P : PolymerModel C} {Λ : Set C}
    (hΛ : IsPolymerClique P Λ) (γ : Λ) :
    ((restrictedFamilyCliqueEquiv hΛ).symm (some γ)).val = {γ.1} := by rfl

theorem summable_weight_clique {P : PolymerModel C} {Λ : Set C} (hΛ : IsPolymerClique P Λ) :
    Summable fun γ : Λ ↦ P.weight γ.1 := by
  have hs := summable_restrictedFamilyWeight P Λ
  have hs_opt :
      Summable fun o : Option Λ ↦
        familyWeight P ((restrictedFamilyCliqueEquiv hΛ).symm o).toPolymerFamily :=
    hs.comp_injective (restrictedFamilyCliqueEquiv hΛ).symm.injective
  have hsome := hs_opt.comp_injective (Option.some_injective _)
  refine hsome.congr fun γ ↦ ?_
  simp [familyWeight_def, RestrictedFamily.toPolymerFamily]

private lemma tsum_option_eq {α : Type*} {f : Option α → ℝ} (hf : Summable f) :
    ∑' o : Option α, f o = f none + ∑' a : α, f (some a) := by
  rw [← (Equiv.optionEquivSumPUnit.{0} α).symm.tsum_eq]
  have h1 : Summable (fun a : α ↦ f ((Equiv.optionEquivSumPUnit.{0} α).symm (Sum.inl a))) :=
    hf.comp_injective (Option.some_injective α)
  have h2 :
      Summable (fun u : PUnit ↦ f ((Equiv.optionEquivSumPUnit.{0} α).symm (Sum.inr u))) :=
    Summable.of_finite
  rw [h1.tsum_sum h2,
    (hasSum_unique (f := fun u : PUnit ↦
      f ((Equiv.optionEquivSumPUnit.{0} α).symm (Sum.inr u)))).tsum_eq,
    add_comm]
  rfl

theorem restrictedPartitionFunction_clique {P : PolymerModel C} {Λ : Set C}
    (hΛ : IsPolymerClique P Λ) :
    restrictedPartitionFunction P Λ = 1 + ∑' γ : Λ, P.weight γ.1 := by
  rw [restrictedPartitionFunction_def, ← (restrictedFamilyCliqueEquiv hΛ).symm.tsum_eq]
  have hs_opt :
      Summable fun o : Option Λ ↦
        familyWeight P ((restrictedFamilyCliqueEquiv hΛ).symm o).toPolymerFamily :=
    (summable_restrictedFamilyWeight P Λ).comp_injective
      (restrictedFamilyCliqueEquiv hΛ).symm.injective
  rw [tsum_option_eq hs_opt]
  simp [familyWeight_def, RestrictedFamily.toPolymerFamily]

/-- A finite polymer clique cover `Λ = {Λ_i}_{i ∈ Fin m}` of `P` with `0 < m`. -/
@[ext]
structure CliqueCover (P : PolymerModel C) (m : ℕ) where
  /-- Positivity of the cover size `m`. -/
  pos : 0 < m
  /-- Indexing of polymer cliques. -/
  clique : Fin m → Set C
  /-- Each `clique i` is a polymer clique. -/
  isClique : ∀ i, IsPolymerClique P (clique i)
  /-- Covering property: every polymer belongs to at least one clique. -/
  cover : ∀ γ, ∃ i, γ ∈ clique i

/-- Maximum clique partition function `Z_max = max_{i ∈ Fin m} Z_{\mid Λ_i}`. -/
noncomputable def zMax (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) : ℝ :=
  Finset.univ.sup' ⟨⟨0, Λ.pos⟩, Finset.mem_univ _⟩
    fun i ↦ restrictedPartitionFunction P (Λ.clique i)

lemma zMax_def (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) :
    zMax P Λ = Finset.univ.sup' ⟨⟨0, Λ.pos⟩, Finset.mem_univ _⟩
      fun i ↦ restrictedPartitionFunction P (Λ.clique i) := by rfl

theorem le_zMax (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (i : Fin m) :
    restrictedPartitionFunction P (Λ.clique i) ≤ zMax P Λ := by
  rw [zMax_def]
  exact Finset.le_sup' (fun j ↦ restrictedPartitionFunction P (Λ.clique j)) (Finset.mem_univ i)

theorem one_le_zMax (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) : 1 ≤ zMax P Λ :=
  (one_le_restrictedPartitionFunction P (Λ.clique ⟨0, Λ.pos⟩)).trans
    (le_zMax P Λ ⟨0, Λ.pos⟩)

theorem zMax_pos (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) : 0 < zMax P Λ :=
  lt_of_lt_of_le zero_lt_one (one_le_zMax P Λ)

/-- Clique-cover reciprocal weight `z_γ = ∑_{i : γ ∈ Λ_i} 1 / Z_{\mid Λ_i}`. -/
noncomputable def zWeight (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (γ : C) : ℝ :=
  ∑ i : Fin m, @ite _ (γ ∈ Λ.clique i) (Classical.propDecidable _)
    (1 / restrictedPartitionFunction P (Λ.clique i)) 0

lemma zWeight_def (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (γ : C) :
    zWeight P Λ γ =
      ∑ i : Fin m, @ite _ (γ ∈ Λ.clique i) (Classical.propDecidable _)
        (1 / restrictedPartitionFunction P (Λ.clique i)) 0 := by rfl

lemma zWeight_eq_sum (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (γ : C)
    [∀ i, Decidable (γ ∈ Λ.clique i)] :
    zWeight P Λ γ =
      ∑ i : Fin m,
        if γ ∈ Λ.clique i then 1 / restrictedPartitionFunction P (Λ.clique i) else 0 := by
  rw [zWeight_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : γ ∈ Λ.clique i <;> simp [hi]

theorem one_div_zMax_le_zWeight (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (γ : C) :
    1 / zMax P Λ ≤ zWeight P Λ γ := by
  classical
  obtain ⟨i, hi⟩ := Λ.cover γ
  have h1 : 1 / zMax P Λ ≤ 1 / restrictedPartitionFunction P (Λ.clique i) :=
    one_div_le_one_div_of_le (restrictedPartitionFunction_pos P (Λ.clique i)) (le_zMax P Λ i)
  have h2 :
      (if γ ∈ Λ.clique i then 1 / restrictedPartitionFunction P (Λ.clique i) else 0) ≤
        zWeight P Λ γ := by
    rw [zWeight_eq_sum]
    refine Finset.single_le_sum
      (f := fun j ↦
        if γ ∈ Λ.clique j then 1 / restrictedPartitionFunction P (Λ.clique j) else 0)
      (fun j _ ↦ ?_) (Finset.mem_univ i)
    split_ifs
    · exact div_nonneg zero_le_one (restrictedPartitionFunction_pos P (Λ.clique j)).le
    · exact le_rfl
  simp only [hi, ↓reduceIte] at h2
  exact h1.trans h2

theorem zWeight_pos (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (γ : C) :
    0 < zWeight P Λ γ :=
  lt_of_lt_of_le (one_div_pos.mpr (zMax_pos P Λ)) (one_div_zMax_le_zWeight P Λ γ)

theorem zWeight_le_card (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (γ : C) :
    zWeight P Λ γ ≤ (m : ℝ) := by
  classical
  rw [zWeight_eq_sum]
  calc
    (∑ i : Fin m,
        if γ ∈ Λ.clique i then 1 / restrictedPartitionFunction P (Λ.clique i) else 0) ≤
        ∑ _i : Fin m, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs
      · exact div_le_one_of_le₀ (one_le_restrictedPartitionFunction P (Λ.clique i))
          (restrictedPartitionFunction_pos P (Λ.clique i)).le
      · exact zero_le_one
    _ = (m : ℝ) := by simp

theorem one_add_weight_le_restrictedPartitionFunction {P : PolymerModel C} {Λ : Set C}
    (hΛ : IsPolymerClique P Λ) {γ : C} (hγ : γ ∈ Λ) :
    1 + P.weight γ ≤ restrictedPartitionFunction P Λ := by
  rw [restrictedPartitionFunction_clique hΛ]
  have hle := (summable_weight_clique hΛ).le_tsum ⟨γ, hγ⟩ fun x _ ↦ (P.weight_pos x.1).le
  linarith

theorem one_add_weight_le_zMax (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (γ : C) :
    1 + P.weight γ ≤ zMax P Λ := by
  obtain ⟨i, hi⟩ := Λ.cover γ
  exact (one_add_weight_le_restrictedPartitionFunction (Λ.isClique i) hi).trans (le_zMax P Λ i)

/-! ### 4. Mixing Conditions, Size Functions, and Clique Truncation -/

/-- Clique Dynamics Condition (`def:pmc`): `f > 0` and for all `γ ∈ C`,
`∑' (γ' incompat γ, γ' ≠ γ), f γ' * (w γ' / (1 + w γ')) ≤ f γ`. -/
def SatisfiesPMC (P : PolymerModel C) (f : C → ℝ) : Prop :=
  (∀ γ, 0 < f γ) ∧
    ∀ γ : C,
      Summable (fun γ' : {γ' : C // P.incompat γ' γ ∧ γ' ≠ γ} ↦
        f γ'.1 * (P.weight γ'.1 / (1 + P.weight γ'.1))) ∧
      (∑' γ' : {γ' : C // P.incompat γ' γ ∧ γ' ≠ γ},
        f γ'.1 * (P.weight γ'.1 / (1 + P.weight γ'.1))) ≤ f γ

lemma satisfiesPMC_def (P : PolymerModel C) (f : C → ℝ) :
    SatisfiesPMC P f =
      ((∀ γ, 0 < f γ) ∧
        ∀ γ : C,
          Summable (fun γ' : {γ' : C // P.incompat γ' γ ∧ γ' ≠ γ} ↦
            f γ'.1 * (P.weight γ'.1 / (1 + P.weight γ'.1))) ∧
          (∑' γ' : {γ' : C // P.incompat γ' γ ∧ γ' ≠ γ},
            f γ'.1 * (P.weight γ'.1 / (1 + P.weight γ'.1))) ≤ f γ) := by rfl

@[simp]
lemma satisfiesPMC_iff {P : PolymerModel C} {f : C → ℝ} :
    SatisfiesPMC P f ↔
      (∀ γ, 0 < f γ) ∧
        ∀ γ : C,
          Summable (fun γ' : {γ' : C // P.incompat γ' γ ∧ γ' ≠ γ} ↦
            f γ'.1 * (P.weight γ'.1 / (1 + P.weight γ'.1))) ∧
          (∑' γ' : {γ' : C // P.incompat γ' γ ∧ γ' ≠ γ},
            f γ'.1 * (P.weight γ'.1 / (1 + P.weight γ'.1))) ≤ f γ := Iff.rfl

/-- Strong Clique Dynamics Condition (`eq:spmc`): `f > 0` and for all `γ ∈ C`,
`∑' (γ' incompat γ), f γ' * w γ' ≤ f γ`. -/
def SatisfiesSPMC (P : PolymerModel C) (f : C → ℝ) : Prop :=
  (∀ γ, 0 < f γ) ∧
    ∀ γ : C,
      Summable (fun γ' : {γ' : C // P.incompat γ' γ} ↦ f γ'.1 * P.weight γ'.1) ∧
      (∑' γ' : {γ' : C // P.incompat γ' γ}, f γ'.1 * P.weight γ'.1) ≤ f γ

lemma satisfiesSPMC_def (P : PolymerModel C) (f : C → ℝ) :
    SatisfiesSPMC P f =
      ((∀ γ, 0 < f γ) ∧
        ∀ γ : C,
          Summable (fun γ' : {γ' : C // P.incompat γ' γ} ↦ f γ'.1 * P.weight γ'.1) ∧
          (∑' γ' : {γ' : C // P.incompat γ' γ}, f γ'.1 * P.weight γ'.1) ≤ f γ) := by rfl

@[simp]
lemma satisfiesSPMC_iff {P : PolymerModel C} {f : C → ℝ} :
    SatisfiesSPMC P f ↔
      (∀ γ, 0 < f γ) ∧
        ∀ γ : C,
          Summable (fun γ' : {γ' : C // P.incompat γ' γ} ↦ f γ'.1 * P.weight γ'.1) ∧
          (∑' γ' : {γ' : C // P.incompat γ' γ}, f γ'.1 * P.weight γ'.1) ≤ f γ := Iff.rfl

/-- Fernández–Procacci condition (`def:fpc`): `f > 0` and for all `γ ∈ C`,
`∑' Γ ∈ ℱ_{N[γ]}(P), ∏ γ' ∈ Γ, f γ' * w γ' ≤ f γ`. -/
def SatisfiesFPC (P : PolymerModel C) (f : C → ℝ) : Prop :=
  (∀ γ, 0 < f γ) ∧
    ∀ γ : C,
      Summable (fun Γ : RestrictedFamily P {γ' | P.incompat γ' γ} ↦
        ∏ γ' ∈ Γ.val, f γ' * P.weight γ') ∧
      (∑' Γ : RestrictedFamily P {γ' | P.incompat γ' γ},
        ∏ γ' ∈ Γ.val, f γ' * P.weight γ') ≤ f γ

lemma satisfiesFPC_def (P : PolymerModel C) (f : C → ℝ) :
    SatisfiesFPC P f =
      ((∀ γ, 0 < f γ) ∧
        ∀ γ : C,
          Summable (fun Γ : RestrictedFamily P {γ' | P.incompat γ' γ} ↦
            ∏ γ' ∈ Γ.val, f γ' * P.weight γ') ∧
          (∑' Γ : RestrictedFamily P {γ' | P.incompat γ' γ},
            ∏ γ' ∈ Γ.val, f γ' * P.weight γ') ≤ f γ) := by rfl

@[simp]
lemma satisfiesFPC_iff {P : PolymerModel C} {f : C → ℝ} :
    SatisfiesFPC P f ↔
      (∀ γ, 0 < f γ) ∧
        ∀ γ : C,
          Summable (fun Γ : RestrictedFamily P {γ' | P.incompat γ' γ} ↦
            ∏ γ' ∈ Γ.val, f γ' * P.weight γ') ∧
          (∑' Γ : RestrictedFamily P {γ' | P.incompat γ' γ},
            ∏ γ' ∈ Γ.val, f γ' * P.weight γ') ≤ f γ := Iff.rfl

/-- Polymer size function `|·| : C → ℝ_{>0}` (`def:size`). -/
@[ext]
structure SizeFunction (C : Type*) where
  /-- Size value assigned to each polymer. -/
  toFun : C → ℝ
  /-- Strict positivity of polymer sizes. -/
  pos : ∀ γ, 0 < toFun γ

instance instCoeFunSizeFunction : CoeFun (SizeFunction C) (fun _ ↦ C → ℝ) :=
  ⟨SizeFunction.toFun⟩

/-- Truncation `B^{≤ k} = {γ ∈ B | s γ ≤ k}` (`def:truncation`). -/
def truncSet (s : SizeFunction C) (B : Set C) (k : ℝ) : Set C :=
  {γ ∈ B | s γ ≤ k}

lemma truncSet_def (s : SizeFunction C) (B : Set C) (k : ℝ) :
    truncSet s B k = {γ ∈ B | s γ ≤ k} := by rfl

@[simp]
lemma mem_truncSet_iff {s : SizeFunction C} {B : Set C} {k : ℝ} {γ : C} :
    γ ∈ truncSet s B k ↔ γ ∈ B ∧ s γ ≤ k := Iff.rfl

/-- Tail `B^{> k} = B \ B^{≤ k} = {γ ∈ B | k < s γ}`. -/
def truncTailSet (s : SizeFunction C) (B : Set C) (k : ℝ) : Set C :=
  {γ ∈ B | k < s γ}

lemma truncTailSet_def (s : SizeFunction C) (B : Set C) (k : ℝ) :
    truncTailSet s B k = {γ ∈ B | k < s γ} := by rfl

@[simp]
lemma mem_truncTailSet_iff {s : SizeFunction C} {B : Set C} {k : ℝ} {γ : C} :
    γ ∈ truncTailSet s B k ↔ γ ∈ B ∧ k < s γ := Iff.rfl

theorem truncTailSet_eq_sdiff (s : SizeFunction C) (B : Set C) (k : ℝ) :
    truncTailSet s B k = B \ truncSet s B k := by
  ext γ
  simp only [mem_truncTailSet_iff, Set.mem_sdiff, mem_truncSet_iff, not_and, not_le]
  exact ⟨fun ⟨hB, hk⟩ ↦ ⟨hB, fun _ ↦ hk⟩, fun ⟨hB, hk⟩ ↦ ⟨hB, hk hB⟩⟩

/-- Induced polymer model on `truncSet s Set.univ k` when nonempty. -/
def truncModel (P : PolymerModel C) (s : SizeFunction C) {k : ℝ}
    (hne : (truncSet s Set.univ k).Nonempty) : PolymerModel (truncSet s Set.univ k) where
  graph := P.graph.comap Subtype.val
  weight γ := P.weight γ.1
  weight_pos γ := P.weight_pos γ.1
  countable := let _ : Countable C := P.countable; inferInstance
  nonempty := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  summable_familyWeight := by
    classical
    let φ :
        {Γ : Finset (truncSet s Set.univ k) //
          ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ P.graph.Adj γ.1 γ'.1} →
        {Γ : Finset C // ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ P.graph.Adj γ γ'} :=
      fun Γ ↦ ⟨Γ.1.image Subtype.val, by
        intro γ hγ γ' hγ' hne_val
        rcases Finset.mem_image.mp hγ with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hγ' with ⟨b, hb, rfl⟩
        exact Γ.2 a ha b hb (fun hab ↦ hne_val (congrArg Subtype.val hab))⟩
    have hφ_inj : Function.Injective φ := by
      intro Γ₁ Γ₂ h
      apply Subtype.ext
      have h1 : Γ₁.1.image Subtype.val = Γ₂.1.image Subtype.val := congrArg Subtype.val h
      exact Finset.image_injective Subtype.val_injective h1
    have hcomp := P.summable_familyWeight.comp_injective hφ_inj
    refine hcomp.congr fun Γ ↦ ?_
    simp only [Function.comp_apply, φ]
    exact Finset.prod_image (f := P.weight) fun a _ b _ hab ↦ Subtype.ext hab

/-- Clique Truncation Condition (`def:ctc`) for `Λ ⊆ C` with invertible monotone `g : ℝ → ℝ_{>0}`
and bound `B > 0`. -/
def SatisfiesCTC (P : PolymerModel C) (Λ : Set C) (s : SizeFunction C)
    (g gInv : ℝ → ℝ) (B : ℝ) : Prop :=
  Monotone g ∧ (∀ x, 0 < g x) ∧ (∀ y, 0 < y → g (gInv y) = y) ∧
    (∀ x, gInv (g x) = x) ∧ 0 < B ∧
    Summable (fun γ : Λ ↦ g (s γ.1) * P.weight γ.1) ∧
    (∑' γ : Λ, g (s γ.1) * P.weight γ.1) ≤ B

lemma satisfiesCTC_def (P : PolymerModel C) (Λ : Set C) (s : SizeFunction C)
    (g gInv : ℝ → ℝ) (B : ℝ) :
    SatisfiesCTC P Λ s g gInv B =
      (Monotone g ∧ (∀ x, 0 < g x) ∧ (∀ y, 0 < y → g (gInv y) = y) ∧
        (∀ x, gInv (g x) = x) ∧ 0 < B ∧
        Summable (fun γ : Λ ↦ g (s γ.1) * P.weight γ.1) ∧
        (∑' γ : Λ, g (s γ.1) * P.weight γ.1) ≤ B) := by rfl

@[simp]
lemma satisfiesCTC_iff {P : PolymerModel C} {Λ : Set C} {s : SizeFunction C}
    {g gInv : ℝ → ℝ} {B : ℝ} :
    SatisfiesCTC P Λ s g gInv B ↔
      Monotone g ∧ (∀ x, 0 < g x) ∧ (∀ y, 0 < y → g (gInv y) = y) ∧
        (∀ x, gInv (g x) = x) ∧ 0 < B ∧
        Summable (fun γ : Λ ↦ g (s γ.1) * P.weight γ.1) ∧
        (∑' γ : Λ, g (s γ.1) * P.weight γ.1) ≤ B := Iff.rfl

/-! ### 5. Polymer Clique Dynamics Markov Chain and Mixing Time -/

/-- Remove all polymers of `Λ` from `Γ`. -/
noncomputable def eraseClique (P : PolymerModel C) (Λ : Set C) (Γ : PolymerFamily P) :
    PolymerFamily P := by
  classical
  refine ⟨Γ.val.filter (· ∉ Λ), fun a ha b hb hne ↦ ?_⟩
  rw [Finset.mem_filter] at ha hb
  exact Γ.prop a ha.1 b hb.1 hne

@[simp]
lemma mem_eraseClique {P : PolymerModel C} {Λ : Set C} {Γ : PolymerFamily P} {x : C} :
    x ∈ (eraseClique P Λ Γ).val ↔ x ∈ Γ.val ∧ x ∉ Λ := by
  classical
  simp [eraseClique]

lemma eraseClique_val (P : PolymerModel C) (Λ : Set C) (Γ : PolymerFamily P)
    [DecidablePred (· ∉ Λ)] :
    (eraseClique P Λ Γ).val = Γ.val.filter (· ∉ Λ) := by
  ext x
  simp

/-- Add `γ` to `Γ` if `Γ ∪ {γ}` remains a valid polymer family; otherwise return `Γ`. -/
noncomputable def addIfCompatible (P : PolymerModel C) (Γ : PolymerFamily P) (γ : C) :
    PolymerFamily P := by
  classical
  exact if h : IsPolymerFamily P (insert γ Γ.val) then ⟨insert γ Γ.val, h⟩ else Γ

@[simp]
lemma addIfCompatible_pos [DecidableEq C] {P : PolymerModel C} {Γ : PolymerFamily P} {γ : C}
    (h : IsPolymerFamily P (insert γ Γ.val)) :
    (addIfCompatible P Γ γ).val = insert γ Γ.val := by
  unfold addIfCompatible
  split_ifs with h'
  · ext x; simp
  · exact absurd (by convert h) h'

@[simp]
lemma addIfCompatible_neg [DecidableEq C] {P : PolymerModel C} {Γ : PolymerFamily P} {γ : C}
    (h : ¬ IsPolymerFamily P (insert γ Γ.val)) :
    addIfCompatible P Γ γ = Γ := by
  unfold addIfCompatible
  split_ifs with h'
  · exact absurd (by convert h') h
  · rfl

/-- Transition map of `def:markov_chain` given chosen clique `Λ` and sampled `Γ' ∈ ℱ_{\mid Λ}`. -/
noncomputable def cliqueStepTarget (P : PolymerModel C) (Λ : Set C) (Γ : PolymerFamily P)
    (Γ' : RestrictedFamily P Λ) : PolymerFamily P := by
  classical
  exact if Γ'.val = ∅ then eraseClique P Λ Γ
    else if h : IsPolymerFamily P (Γ.val ∪ Γ'.val) then ⟨Γ.val ∪ Γ'.val, h⟩ else Γ

@[simp]
lemma cliqueStepTarget_empty (P : PolymerModel C) (Λ : Set C) (Γ : PolymerFamily P)
    {Γ' : RestrictedFamily P Λ} (h : Γ'.val = ∅) :
    cliqueStepTarget P Λ Γ Γ' = eraseClique P Λ Γ := by
  classical
  simp [cliqueStepTarget, h]

@[simp]
lemma cliqueStepTarget_singleton_of_compat [DecidableEq C] (P : PolymerModel C) (Λ : Set C)
    (Γ : PolymerFamily P) {Γ' : RestrictedFamily P Λ} (hne : Γ'.val ≠ ∅)
    (hc : IsPolymerFamily P (Γ.val ∪ Γ'.val)) :
    (cliqueStepTarget P Λ Γ Γ').val = Γ.val ∪ Γ'.val := by
  unfold cliqueStepTarget
  split_ifs with h1 h2
  · exact absurd h1 hne
  · ext x; simp
  · exact absurd (by convert hc) h2

@[simp]
lemma cliqueStepTarget_singleton_of_incompat [DecidableEq C] (P : PolymerModel C) (Λ : Set C)
    (Γ : PolymerFamily P) {Γ' : RestrictedFamily P Λ} (hne : Γ'.val ≠ ∅)
    (hc : ¬ IsPolymerFamily P (Γ.val ∪ Γ'.val)) :
    cliqueStepTarget P Λ Γ Γ' = Γ := by
  unfold cliqueStepTarget
  split_ifs with h1 h2
  · exact absurd h1 hne
  · exact absurd (by convert h2) hc
  · rfl

/-- Single-clique step distribution on `PolymerFamily P` (`def:markov_chain`, lines 2–5). -/
noncomputable def cliqueStepPMF (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (i : Fin m)
    (Γ : PolymerFamily P) : PMF (PolymerFamily P) :=
  (restrictedGibbsPMF P (Λ.clique i)).map (cliqueStepTarget P (Λ.clique i) Γ)

lemma cliqueStepPMF_def (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (i : Fin m)
    (Γ : PolymerFamily P) :
    cliqueStepPMF P Λ i Γ =
      (restrictedGibbsPMF P (Λ.clique i)).map (cliqueStepTarget P (Λ.clique i) Γ) := by rfl

@[simp]
lemma cliqueStepPMF_apply (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (i : Fin m)
    (Γ Γ'' : PolymerFamily P) :
    cliqueStepPMF P Λ i Γ Γ'' =
      ∑' Γ' : RestrictedFamily P (Λ.clique i),
        if Γ'' = cliqueStepTarget P (Λ.clique i) Γ Γ' then
          restrictedGibbsPMF P (Λ.clique i) Γ'
        else 0 := by
  rw [cliqueStepPMF_def, PMF.map_apply]

/-- Uniform PMF on `Fin m` for `0 < m`. -/
noncomputable def uniformFinPMF (m : ℕ) (hm : 0 < m) : PMF (Fin m) :=
  PMF.ofFintype (fun _ : Fin m ↦ (m : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm.ne') (ENNReal.natCast_ne_top m)])

@[simp]
lemma uniformFinPMF_apply {m : ℕ} (hm : 0 < m) (i : Fin m) :
    uniformFinPMF m hm i = (m : ℝ≥0∞)⁻¹ := by
  rw [uniformFinPMF, PMF.ofFintype_apply]

/-- One-step transition PMF of polymer clique dynamics `M(P)` (`def:markov_chain`). -/
noncomputable def cliqueDynamicsPMF (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (Γ : PolymerFamily P) : PMF (PolymerFamily P) :=
  (uniformFinPMF m Λ.pos).bind fun i ↦ cliqueStepPMF P Λ i Γ

lemma cliqueDynamicsPMF_def (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (Γ : PolymerFamily P) :
    cliqueDynamicsPMF P Λ Γ =
      (uniformFinPMF m Λ.pos).bind fun i ↦ cliqueStepPMF P Λ i Γ := by rfl

@[simp]
theorem cliqueDynamicsPMF_apply (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (Γ Γ' : PolymerFamily P) :
    cliqueDynamicsPMF P Λ Γ Γ' =
      (∑ i : Fin m, cliqueStepPMF P Λ i Γ Γ') / (m : ℝ≥0∞) := by
  rw [cliqueDynamicsPMF_def, PMF.bind_apply, tsum_fintype]
  simp only [uniformFinPMF_apply]
  rw [← Finset.mul_sum, mul_comm, div_eq_mul_inv]

/-- Polymer clique dynamics Markov kernel `M(P)` on `PolymerFamily P`. -/
noncomputable def cliqueDynamicsKernel (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) :
    Kernel (PolymerFamily P) (PolymerFamily P) :=
  Kernel.ofPMF (cliqueDynamicsPMF P Λ)

lemma cliqueDynamicsKernel_def (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) :
    cliqueDynamicsKernel P Λ = Kernel.ofPMF (cliqueDynamicsPMF P Λ) := by rfl

noncomputable instance instIsMarkovKernelCliqueDynamics (P : PolymerModel C) {m : ℕ}
    (Λ : CliqueCover P m) : IsMarkovKernel (cliqueDynamicsKernel P Λ) := by
  rw [cliqueDynamicsKernel_def]
  infer_instance

@[simp]
lemma cliqueDynamicsKernel_apply_singleton (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (Γ Γ' : PolymerFamily P) :
    cliqueDynamicsKernel P Λ Γ {Γ'} = cliqueDynamicsPMF P Λ Γ Γ' := by
  rw [cliqueDynamicsKernel_def, Kernel.ofPMF_apply_singleton]

/-- Total-variation mixing time `τ_M(ε)` of a Markov kernel `κ` with stationary law `π`:
the least `t ∈ ℕ` such that `probTvDist ((κ ^ t) x) π ≤ ε` for every initial state `x`. -/
noncomputable def kernelMixingTime {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) (π : Measure S) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | ∀ x : S, probTvDist ((κ ^ t : Kernel S S) x) π ≤ ε}

lemma kernelMixingTime_def {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) (π : Measure S) (ε : ℝ) :
    kernelMixingTime κ π ε =
      sInf {t : ℕ | ∀ x : S, probTvDist ((κ ^ t : Kernel S S) x) π ≤ ε} := by rfl

theorem kernelMixingTime_le {S : Type*} [MeasurableSpace S]
    {κ : Kernel S S} {π : Measure S} {ε : ℝ} {t : ℕ}
    (ht : ∀ x : S, probTvDist ((κ ^ t : Kernel S S) x) π ≤ ε) :
    kernelMixingTime κ π ε ≤ t :=
  Nat.sInf_le ht

theorem probTvDist_kernelMixingTime_le {S : Type*} [MeasurableSpace S]
    {κ : Kernel S S} {π : Measure S} {ε : ℝ}
    (h : ∃ t : ℕ, ∀ x : S, probTvDist ((κ ^ t : Kernel S S) x) π ≤ ε) (x : S) :
    probTvDist ((κ ^ kernelMixingTime κ π ε : Kernel S S) x) π ≤ ε :=
  Nat.sInf_mem (s := {t : ℕ | ∀ y : S, probTvDist ((κ ^ t : Kernel S S) y) π ≤ ε}) h x

/-- Distribution `ξ` is an `ε`-approximation of `ν` if `d_TV(ν, ξ) ≤ ε`. -/
def IsEpsApproxDist {S : Type*} [MeasurableSpace S] (ν ξ : Measure S) (ε : ℝ) : Prop :=
  probTvDist ν ξ ≤ ε

lemma isEpsApproxDist_def {S : Type*} [MeasurableSpace S] (ν ξ : Measure S) (ε : ℝ) :
    IsEpsApproxDist ν ξ ε = (probTvDist ν ξ ≤ ε) := by rfl

@[simp]
lemma isEpsApproxDist_iff {S : Type*} [MeasurableSpace S] {ν ξ : Measure S} {ε : ℝ} :
    IsEpsApproxDist ν ξ ε ↔ probTvDist ν ξ ≤ ε := Iff.rfl

/-- Random variable `X` is a randomized `ε`-approximation for `x` if
`Pr[(1 - ε) x ≤ X ≤ (1 + ε) x] ≥ 3/4`. -/
def IsRandEpsApprox {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (x ε : ℝ) : Prop :=
  (3 / 4 : ℝ) ≤ μ.real {ω | (1 - ε) * x ≤ X ω ∧ X ω ≤ (1 + ε) * x}

lemma isRandEpsApprox_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (x ε : ℝ) :
    IsRandEpsApprox μ X x ε =
      ((3 / 4 : ℝ) ≤ μ.real {ω | (1 - ε) * x ≤ X ω ∧ X ω ≤ (1 + ε) * x}) := by rfl

@[simp]
lemma isRandEpsApprox_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {x ε : ℝ} :
    IsRandEpsApprox μ X x ε ↔
      (3 / 4 : ℝ) ≤ μ.real {ω | (1 - ε) * x ≤ X ω ∧ X ω ≤ (1 + ε) * x} := Iff.rfl

/-! ### 6. Self-Reducibility, Computational Model, and Bipartite Expanders -/

/-- Self-reducibility prefix union `K_k = ⋃_{j < k} Λ_j` (`content/algorithmic.tex:124`). -/
def selfReducibilityPrefix {C : Type*} {P : PolymerModel C} {m : ℕ} (Λ : CliqueCover P m)
    (k : ℕ) : Set C :=
  ⋃ j : Fin m, if (j : ℕ) < k then Λ.clique j else ∅

lemma selfReducibilityPrefix_def {C : Type*} {P : PolymerModel C} {m : ℕ}
    (Λ : CliqueCover P m) (k : ℕ) :
    selfReducibilityPrefix Λ k = ⋃ j : Fin m, if (j : ℕ) < k then Λ.clique j else ∅ := by rfl

@[simp]
theorem selfReducibilityPrefix_zero {P : PolymerModel C} {m : ℕ} (Λ : CliqueCover P m) :
    selfReducibilityPrefix Λ 0 = ∅ := by
  simp [selfReducibilityPrefix_def]

@[simp]
theorem selfReducibilityPrefix_univ {P : PolymerModel C} {m : ℕ} (Λ : CliqueCover P m) :
    selfReducibilityPrefix Λ m = Set.univ := by
  ext γ
  simp only [selfReducibilityPrefix_def, Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := Λ.cover γ
  exact ⟨i, by simpa [i.isLt] using hi⟩

theorem selfReducibilityPrefix_succ {P : PolymerModel C} {m : ℕ} (Λ : CliqueCover P m)
    (i : Fin m) :
    selfReducibilityPrefix Λ (i.1 + 1) = selfReducibilityPrefix Λ i.1 ∪ Λ.clique i := by
  ext γ
  simp only [selfReducibilityPrefix_def, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hjeq : j = i
    · subst hjeq
      simp only [Nat.lt_succ_self, ↓reduceIte] at hj
      exact Or.inr hj
    · have hjlt : j.1 < i.1 + 1 := by
        by_contra h
        simp [h] at hj
      have hjlt' : j.1 < i.1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp hjlt)
        (fun heq ↦ hjeq (Fin.ext heq))
      exact Or.inl ⟨j, by simpa [hjlt', hjlt] using hj⟩
  · rintro (⟨j, hj⟩ | hγ)
    · have hjlt : j.1 < i.1 := by
        by_contra h
        simp [h] at hj
      exact ⟨j, by simpa [Nat.lt_succ_of_lt hjlt, hjlt] using hj⟩
    · exact ⟨i, by simpa [Nat.lt_succ_self] using hγ⟩

/-- Self-reducibility telescoping ratio `σ_i = Z_{\mid K_{i-1}} / Z_{\mid K_i}`. -/
noncomputable def selfReducibilityRatio (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (i : Fin m) : ℝ :=
  restrictedPartitionFunction P (selfReducibilityPrefix Λ i.1) /
    restrictedPartitionFunction P (selfReducibilityPrefix Λ (i.1 + 1))

lemma selfReducibilityRatio_def (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m) (i : Fin m) :
    selfReducibilityRatio P Λ i =
      restrictedPartitionFunction P (selfReducibilityPrefix Λ i.1) /
        restrictedPartitionFunction P (selfReducibilityPrefix Λ (i.1 + 1)) := by rfl

/-- Explicit primitive-operation costs and step-noise samplers realizing computational
feasibility (`content/algorithmic.tex:9-23`) for a polymer model `P` and clique cover `Λ` of
size `m`, producing concrete `Computability.ProbAlg` time and law guarantees. -/
structure PolymerOracleAlg (P : PolymerModel C) {m : ℕ} (Λ : CliqueCover P m)
    (ΩStep : Type*) [MeasurableSpace ΩStep] where
  /-- Base probability measure for one elementary randomized step. -/
  stepMeasure : Measure ΩStep
  /-- `stepMeasure` is a probability measure. -/
  stepMeasure_prob : IsProbabilityMeasure stepMeasure
  /-- Uniform index sampler `Fin m` driven by one step seed. -/
  drawClique : ΩStep → Fin m
  /-- `drawClique` has the uniform distribution on `Fin m`. -/
  drawClique_law : Measure.map drawClique stepMeasure = (uniformFinPMF m Λ.pos).toMeasure
  /-- Cost of a uniform clique draw, clique membership test, incompatibility test, weight
  evaluation, and finite family set operation (`Γ \ {γ}`, `Γ ∪ {γ}`, `Γ = ∅`). -/
  primTime : ℕ
  /-- Every primitive operation runs in time `≤ p.eval m` for a polynomial `p`. -/
  primTime_poly : ∃ p : Polynomial ℕ, primTime ≤ p.eval m

/-- Finite neighborhood `N_G(S)` of a vertex subset `S : Finset V` in `G`. -/
def graphNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S.biUnion fun v ↦ G.neighborFinset v

@[simp]
lemma mem_graphNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {w : V} :
    w ∈ graphNeighbors G S ↔ ∃ v ∈ S, G.Adj v w := by
  simp [graphNeighbors]

/-- Bipartite `α`-expander predicate (`content/appendix.tex:732-736`). -/
def IsBipartiteAlphaExpander {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (V_L V_R : Finset V) (α : ℝ) : Prop :=
  0 < α ∧ α < 1 ∧
  G.IsBipartiteWith (V_L : Set V) (V_R : Set V) ∧
  Disjoint V_L V_R ∧
  V_L ∪ V_R = Finset.univ ∧
  (∀ S : Finset V, S ⊆ V_L → (S.card : ℝ) ≤ (V_L.card : ℝ) / 2 →
    (1 + α) * (S.card : ℝ) ≤ ((graphNeighbors G S).card : ℝ)) ∧
  (∀ S : Finset V, S ⊆ V_R → (S.card : ℝ) ≤ (V_R.card : ℝ) / 2 →
    (1 + α) * (S.card : ℝ) ≤ ((graphNeighbors G S).card : ℝ))

lemma isBipartiteAlphaExpander_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (V_L V_R : Finset V) (α : ℝ) :
    IsBipartiteAlphaExpander G V_L V_R α =
      (0 < α ∧ α < 1 ∧ G.IsBipartiteWith (V_L : Set V) (V_R : Set V) ∧
        Disjoint V_L V_R ∧ V_L ∪ V_R = Finset.univ ∧
        (∀ S : Finset V, S ⊆ V_L → (S.card : ℝ) ≤ (V_L.card : ℝ) / 2 →
          (1 + α) * (S.card : ℝ) ≤ ((graphNeighbors G S).card : ℝ)) ∧
        (∀ S : Finset V, S ⊆ V_R → (S.card : ℝ) ≤ (V_R.card : ℝ) / 2 →
          (1 + α) * (S.card : ℝ) ≤ ((graphNeighbors G S).card : ℝ))) := by rfl

/-- Hard-core partition function `Z(G, λ)` via `TauCeti`'s `SimpleGraph.hardCorePartition`. -/
noncomputable def hcPartitionFunction {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  (G.hardCorePartition lam.toNNReal : ℝ)

lemma hcPartitionFunction_def {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    hcPartitionFunction G lam = (G.hardCorePartition lam.toNNReal : ℝ) := by rfl

theorem hcPartitionFunction_eq_tsum {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    hcPartitionFunction G lam =
      ∑' I : {s : Finset V // G.IsIndepSet (s : Set V)}, lam ^ I.val.card := by
  classical
  rw [hcPartitionFunction_def, SimpleGraph.hardCorePartition_def, tsum_fintype]
  push_cast
  simp only [Real.coe_toNNReal lam hlam]

theorem hcPartitionFunction_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype {s : Finset V // G.IsIndepSet (s : Set V)}] {lam : ℝ} (hlam : 0 ≤ lam) :
    hcPartitionFunction G lam =
      ∑ I : {s : Finset V // G.IsIndepSet (s : Set V)}, lam ^ I.val.card := by
  rw [hcPartitionFunction_eq_tsum G hlam, tsum_fintype]

/-- Polymer type `C^{(i)}` for side `side` of a bipartite graph `G` (`appendix.tex:749`):
non-empty small subsets `S ⊆ side` inducing a connected subgraph of `G^2`. -/
@[ext]
structure hcPolymer {V : Type*} [Fintype V] (G : SimpleGraph V) (side : Finset V) where
  /-- Underlying vertex set of the polymer. -/
  val : Finset V
  /-- Polymer is non-empty. -/
  nonempty : val.Nonempty
  /-- Polymer lies inside the prescribed side `side`. -/
  subset : val ⊆ side
  /-- Polymer is small: `|γ| ≤ |side| / 2`. -/
  small : (val.card : ℝ) ≤ (side.card : ℝ) / 2
  /-- Polymer induces a connected subgraph in `G^2`. -/
  connected : ((G.graphPower 2).induce (val : Set V)).Connected

noncomputable instance instDecidableEqHcPolymer {V : Type*} [Fintype V]
    (G : SimpleGraph V) (side : Finset V) : DecidableEq (hcPolymer G side) := by
  classical
  exact inferInstance

noncomputable instance instFintypeHcPolymer {V : Type*} [Fintype V]
    (G : SimpleGraph V) (side : Finset V) : Fintype (hcPolymer G side) := by
  classical
  refine Fintype.ofInjective (fun γ : hcPolymer G side ↦ γ.val) fun a b h ↦ by
    ext1
    exact h

theorem nonempty_hcPolymer_of_two_le_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) {side : Finset V} (hs : 2 ≤ side.card) :
    Nonempty (hcPolymer G side) := by
  have hne : side.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := hne
  have hv_conn : ((G.graphPower 2).induce (({v} : Finset V) : Set V)).Connected := by
    rw [Finset.coe_singleton]
    refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨v, rfl⟩⟩ }
    have ha : a = ⟨v, rfl⟩ := Subtype.ext a.2
    have hb : b = ⟨v, rfl⟩ := Subtype.ext b.2
    subst ha hb
    exact ⟨SimpleGraph.Walk.nil⟩
  refine ⟨⟨{v}, Finset.singleton_nonempty v, Finset.singleton_subset_iff.mpr hv, ?_, hv_conn⟩⟩
  have h2 : (2 : ℝ) ≤ (side.card : ℝ) := by exact_mod_cast hs
  simp only [Finset.card_singleton, Nat.cast_one]
  linarith

/-- Polymer incompatibility in `P^{(i)}`: there exist `v ∈ γ₁, w ∈ γ₂` with
`G^2`-distance `≤ 1` (i.e., `γ₁ ∩ γ₂ ≠ ∅` or an edge in `G^2` between `γ₁` and `γ₂`). -/
def hcIncompat {V : Type*} [Fintype V] (G : SimpleGraph V) {side : Finset V}
    (γ₁ γ₂ : hcPolymer G side) : Prop :=
  ∃ v ∈ γ₁.val, ∃ w ∈ γ₂.val, (G.graphPower 2).edist v w ≤ 1

lemma hcIncompat_refl {V : Type*} [Fintype V] (G : SimpleGraph V) {side : Finset V}
    (γ : hcPolymer G side) : hcIncompat G γ γ := by
  obtain ⟨v, hv⟩ := γ.nonempty
  exact ⟨v, hv, v, hv, by simp⟩

lemma hcIncompat_symm {V : Type*} [Fintype V] (G : SimpleGraph V) {side : Finset V}
    {γ₁ γ₂ : hcPolymer G side} (h : hcIncompat G γ₁ γ₂) : hcIncompat G γ₂ γ₁ := by
  obtain ⟨v, hv, w, hw, hed⟩ := h
  exact ⟨w, hw, v, hv, by rwa [SimpleGraph.edist_comm]⟩

/-- Polymer weight `w^{(i)}_γ = λ^{|γ|} / (1 + λ)^{|N_G(γ)|}` (`appendix.tex:750`). -/
noncomputable def hcWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {side : Finset V}
    (lam : ℝ) (γ : hcPolymer G side) : ℝ :=
  lam ^ γ.val.card / (1 + lam) ^ (graphNeighbors G γ.val).card

lemma hcWeight_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {side : Finset V}
    (lam : ℝ) (γ : hcPolymer G side) :
    hcWeight G lam γ = lam ^ γ.val.card / (1 + lam) ^ (graphNeighbors G γ.val).card := by rfl

theorem hcWeight_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {side : Finset V}
    {lam : ℝ} (hlam : 0 < lam) (γ : hcPolymer G side) : 0 < hcWeight G lam γ := by
  rw [hcWeight_def]
  positivity

/-- Side polymer model `P^{(i)}` for `2 ≤ side.card` (`appendix.tex:747-752`). -/
noncomputable def hcPolymerModel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : Finset V) (hs : 2 ≤ side.card)
    {lam : ℝ} (hlam : 0 < lam) : PolymerModel (hcPolymer G side) where
  graph := SimpleGraph.fromRel (hcIncompat G)
  weight := hcWeight G lam
  weight_pos := hcWeight_pos G hlam
  countable := inferInstance
  nonempty := nonempty_hcPolymer_of_two_le_card G hs
  summable_familyWeight := Summable.of_finite

@[simp]
lemma hcPolymerModel_incompat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : Finset V) (hs : 2 ≤ side.card)
    {lam : ℝ} (hlam : 0 < lam) (γ₁ γ₂ : hcPolymer G side) :
    (hcPolymerModel G side hs hlam).incompat γ₁ γ₂ ↔ hcIncompat G γ₁ γ₂ := by
  rw [PolymerModel.incompat_iff]
  change γ₁ = γ₂ ∨ (SimpleGraph.fromRel (hcIncompat G)).Adj γ₁ γ₂ ↔ hcIncompat G γ₁ γ₂
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro (rfl | ⟨_, h | h⟩)
    · exact hcIncompat_refl G γ₁
    · exact h
    · exact hcIncompat_symm G h
  · intro h
    by_cases heq : γ₁ = γ₂
    · exact Or.inl heq
    · exact Or.inr ⟨heq, Or.inl h⟩

/-- Side partition function `Z^{(i)}` (`1` when `side.card ≤ 1` so `hcPolymer G side` is empty, and
`partitionFunction (hcPolymerModel ...)` otherwise). -/
noncomputable def hcSidePartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (side : Finset V) (lam : ℝ) : ℝ :=
  ∑' Γ : {Γ : Finset (hcPolymer G side) //
      ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ hcIncompat G γ γ'},
    ∏ γ ∈ Γ.1, hcWeight G lam γ

theorem hcSidePartition_eq_one_of_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {side : Finset V} (hs : side.card ≤ 1)
    (lam : ℝ) : hcSidePartition G side lam = 1 := by
  have hemp : IsEmpty (hcPolymer G side) := ⟨fun γ ↦ by
    have h1 : (1 : ℝ) ≤ (γ.val.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr γ.nonempty
    have h2 : (side.card : ℝ) ≤ 1 := by exact_mod_cast hs
    have h3 := γ.small
    linarith⟩
  have huniq :
      ∀ Γ : {Γ : Finset (hcPolymer G side) //
        ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ hcIncompat G γ γ'},
      Γ = ⟨∅, by simp⟩ := fun Γ ↦ Subtype.ext (Finset.eq_empty_of_forall_notMem fun x _ ↦
        (hemp.false x).elim)
  rw [hcSidePartition, tsum_eq_single ⟨∅, by simp⟩ fun Γ hΓ ↦ absurd (huniq Γ) hΓ]
  simp

theorem hcSidePartition_eq_partitionFunction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {side : Finset V} (hs : 2 ≤ side.card)
    {lam : ℝ} (hlam : 0 < lam) :
    hcSidePartition G side lam = partitionFunction (hcPolymerModel G side hs hlam) := by
  rw [hcSidePartition, partitionFunction_def]
  let e : {Γ : Finset (hcPolymer G side) // ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ hcIncompat G γ γ'} ≃
      PolymerFamily (hcPolymerModel G side hs hlam) :=
    (Equiv.subtypeEquivRight fun Γ ↦ by
      simp only [hcPolymerModel_incompat]).trans
      (polymerFamilyEquivSubtype (hcPolymerModel G side hs hlam)).symm
  have heq :
      (fun Γ : {Γ : Finset (hcPolymer G side) //
          ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ≠ γ' → ¬ hcIncompat G γ γ'} ↦
        ∏ γ ∈ Γ.1, hcWeight G lam γ) =
      (fun Γ : PolymerFamily (hcPolymerModel G side hs hlam) ↦
        familyWeight (hcPolymerModel G side hs hlam) Γ) ∘ e := by
    ext Γ
    simp only [Function.comp_apply, familyWeight_def, e]
    rfl
  rw [heq]
  exact e.tsum_eq _

/-! ### 7. Non-Vacuity Witnesses -/

/-- A trivial 1-polymer model with weight `w > 0` (`Z = 1 + w`). -/
noncomputable def singletonPolymerModel {w : ℝ} (hw : 0 < w) : PolymerModel (Fin 1) where
  graph := ⊥
  weight _ := w
  weight_pos _ := hw
  countable := inferInstance
  nonempty := ⟨0⟩
  summable_familyWeight := Summable.of_finite

/-- A size-1 clique cover of `singletonPolymerModel hw`. -/
noncomputable def singletonCliqueCover {w : ℝ} (hw : 0 < w) :
    CliqueCover (singletonPolymerModel hw) 1 where
  pos := Nat.one_pos
  clique _ := Set.univ
  isClique _ a _ b _ := Or.inl (Subsingleton.elim a b)
  cover _ := ⟨0, Set.mem_univ _⟩

/-- A non-degenerate 2-polymer model on `Fin 2` with two compatible polymers of weights `w₁, w₂`
and partition function `(1 + w₁)(1 + w₂)`. -/
noncomputable def twoCompatPolymerModel {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) :
    PolymerModel (Fin 2) where
  graph := ⊥
  weight a := if a = 0 then w₁ else w₂
  weight_pos a := by fin_cases a <;> assumption
  countable := inferInstance
  nonempty := ⟨0⟩
  summable_familyWeight := Summable.of_finite

/-- Non-vacuity: `twoCompatPolymerModel` with `w₁ = w₂ = 1 / 4` satisfies `SatisfiesFPC`,
`SatisfiesSPMC`, and `SatisfiesPMC` with `f ≡ 2`, and admits a 2-clique cover with `zMax > 1`. -/
theorem exists_nontrivial_polymerModel_witness :
    ∃ (P : PolymerModel (Fin 2)) (Λ : CliqueCover P 2) (f : Fin 2 → ℝ),
      SatisfiesFPC P f ∧ SatisfiesSPMC P f ∧ SatisfiesPMC P f ∧
        1 < partitionFunction P ∧ 1 < zMax P Λ := by
  let P := twoCompatPolymerModel (w₁ := (1 / 4 : ℝ)) (w₂ := (1 / 4 : ℝ))
    (by norm_num) (by norm_num)
  let Λ : CliqueCover P 2 :=
    ⟨by norm_num, fun i ↦ {i}, fun i a ha b hb ↦ by
      simp only [Set.mem_singleton_iff] at ha hb
      rw [ha, hb]
      exact P.incompat_refl i,
    fun γ ↦ ⟨γ, rfl⟩⟩
  have hinc_iff : ∀ a b : Fin 2, P.incompat a b ↔ a = b := fun a b ↦ by
    simp [PolymerModel.incompat_iff, P, twoCompatPolymerModel]
  refine ⟨P, Λ, fun _ ↦ 2, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ by norm_num, fun γ ↦ ⟨Summable.of_finite, ?_⟩⟩
    have huniq :
        ∀ Γ : RestrictedFamily P {γ' | P.incompat γ' γ},
          Γ = ∅ ∨ Γ = ⟨{γ}, isPolymerFamily_singleton P γ, fun x hx ↦ by
            simp only [Finset.mem_coe, Finset.mem_singleton] at hx
            subst hx
            exact P.incompat_refl x⟩ := by
      intro Γ
      by_cases h : Γ.val = ∅
      · exact Or.inl (by ext1; exact h)
      · right
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr h
        have hxeq : x = γ := (hinc_iff x γ).mp (Γ.subset hx)
        have hsub : ∀ y ∈ Γ.val, y = γ := fun y hy ↦ (hinc_iff y γ).mp (Γ.subset hy)
        ext1
        exact Finset.Subset.antisymm (fun y hy ↦ by simp [hsub y hy])
          (Finset.singleton_subset_iff.mpr (hxeq ▸ hx))
    rw [tsum_fintype]
    let e0 : RestrictedFamily P {γ' | P.incompat γ' γ} := ∅
    let e1 : RestrictedFamily P {γ' | P.incompat γ' γ} :=
      ⟨{γ}, isPolymerFamily_singleton P γ, fun x hx ↦ by
        simp only [Finset.mem_coe, Finset.mem_singleton] at hx
        subst hx
        exact P.incompat_refl x⟩
    have hene : e0 ≠ e1 := fun h ↦ by
      have h1 : (∅ : Finset (Fin 2)) = {γ} := congrArg RestrictedFamily.val h
      exact Finset.singleton_ne_empty γ h1.symm
    calc ∑ Γ : RestrictedFamily P {γ' | P.incompat γ' γ}, ∏ γ' ∈ Γ.val, 2 * P.weight γ'
        = ∑ Γ ∈ ({e0, e1} : Finset _), ∏ γ' ∈ Γ.val, 2 * P.weight γ' := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun Γ _ hΓ ↦ ?_
          exfalso
          rcases huniq Γ with rfl | h1
          · exact hΓ (Finset.mem_insert_self _ _)
          · exact hΓ (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h1))
      _ = (∏ γ' ∈ e0.val, 2 * P.weight γ') + (∏ γ' ∈ e1.val, 2 * P.weight γ') :=
          Finset.sum_pair hene
      _ = 1 + 2 * P.weight γ := by simp [e0, e1]
      _ = 1 + 2 * (1 / 4 : ℝ) := by fin_cases γ <;> simp [P, twoCompatPolymerModel]
      _ ≤ 2 := by norm_num
  · classical
    refine ⟨fun _ ↦ by norm_num, fun γ ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype]
    let _ : Unique {γ' : Fin 2 // P.incompat γ' γ} :=
      ⟨⟨⟨γ, P.incompat_refl γ⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext ((hinc_iff x γ).mp hx)⟩
    rw [Fintype.sum_unique]
    change (2 : ℝ) * P.weight γ ≤ 2
    fin_cases γ <;> norm_num [P, twoCompatPolymerModel]
  · refine ⟨fun _ ↦ by norm_num, fun γ ↦ ⟨Summable.of_finite, ?_⟩⟩
    have hemp : IsEmpty {γ' : Fin 2 // P.incompat γ' γ ∧ γ' ≠ γ} :=
      ⟨fun ⟨x, h1, h2⟩ ↦ h2 ((hinc_iff x γ).mp h1)⟩
    simp
  · let Γ0 : PolymerFamily P := ⟨{0}, isPolymerFamily_singleton P 0⟩
    have hne : (∅ : PolymerFamily P) ≠ Γ0 := fun h ↦ by
      have h1 : (∅ : Finset (Fin 2)) = {0} := congrArg PolymerFamily.val h
      exact Finset.singleton_ne_empty 0 h1.symm
    have hsum :
        familyWeight P ∅ + familyWeight P Γ0 ≤ partitionFunction P := by
      rw [partitionFunction_def]
      calc familyWeight P ∅ + familyWeight P Γ0
          = ∑ Γ ∈ ({(∅ : PolymerFamily P), Γ0} : Finset _), familyWeight P Γ :=
            (Finset.sum_pair hne).symm
        _ ≤ ∑' Γ : PolymerFamily P, familyWeight P Γ :=
            (summable_familyWeight P).sum_le_tsum _ fun Γ _ ↦ familyWeight_nonneg P Γ
    have hw0 : familyWeight P Γ0 = (1 / 4 : ℝ) := by
      simp [Γ0, familyWeight_def, P, twoCompatPolymerModel]
    linarith [familyWeight_empty P]
  · have hz := one_add_weight_le_zMax P Λ 0
    have hw0 : P.weight 0 = (1 / 4 : ℝ) := by simp [P, twoCompatPolymerModel]
    linarith

end PolymerCore

end Papers.arxiv_2007_08293
