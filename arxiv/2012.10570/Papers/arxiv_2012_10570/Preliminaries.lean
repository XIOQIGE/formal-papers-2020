module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio César Hernández Arzusa,
   "Pseudocompact and precompact subsemigroups of topological groups", arXiv:2012.10570v1,
   https://arxiv.org/abs/2012.10570 (2020-12-18).
   Original paper copyright (c) 2020 Julio César Hernández Arzusa, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Topology.Algebra.Group.RaikovCompletion
public import PaperLib.Topology.Compactness.Pseudocompact
public import PaperLib.Topology.Separation.PSpace
public import TauCeti.Topology.Algebra.Group.Separation

import PaperLib.Topology.Algebra.Group.OmegaBounded

/-!
# Preliminaries: Pseudocompactness, Retracts, Precompact Subsets, and Admissible Subgroups

This module formalizes Section 1 (`Preliminaries`), Definition 2.1, and the auxiliary
topological-algebraic predicates from Section 2 of Julio César Hernández Arzusa,
*Pseudocompact and precompact subsemigroups of topological groups* (`arXiv:2012.10570v1`).

## Main declarations

- **Retracts and pseudocompactness permanence** (`Section 1`):
  - `Papers.«arxiv-2012.10570».IsRetract`, `isRetract_def`, `isRetract_iff`
  - `Papers.«arxiv-2012.10570».IsRetract.exists_continuous_extend`, `IsRetract.isPseudocompact`,
    `IsClopen.isRetract`, `IsPseudocompact.of_dense`, `IsPseudocompact.closure`
  - `Papers.«arxiv-2012.10570».t35Space_subtype`
- **Precompact subsets of topological groups** (Definition 2.1):
  - `Papers.«arxiv-2012.10570».IsPrecompactSet`, `isPrecompactSet_def`, `isPrecompactSet_iff`,
    `.mono`, `isPrecompactSet_empty`, `isPrecompactSet_singleton`, `.union`, `.biUnion_finset`,
    `.mul_singleton`, `.singleton_mul`, `.inv`, `.closure`, `IsCompact.isPrecompactSet`,
    `.image_hom`
  - `Papers.«arxiv-2012.10570».isPrecompactSet_iff_totallyBounded_twoSided`,
    `isPrecompactSet_subgroup_iff_isPrecompact`, `isPrecompactSet_of_isPseudocompact`
- **Admissible subgroups and subgroup recognition**:
  - `Papers.«arxiv-2012.10570».IsAdmissibleSubgroup`, `isAdmissibleSubgroup_def`,
    `isAdmissibleSubgroup_iff`, `IsAdmissibleSubgroup.isClosed`
  - `Papers.«arxiv-2012.10570».Subsemigroup.isSubgroup_iff`,
    `Papers.«arxiv-2012.10570».Submonoid.isSubgroup_iff`
- **Open shifts and continuous division**:
  - `Papers.«arxiv-2012.10570».HasOpenShifts`, `hasOpenShifts_def`, `hasOpenShifts_iff`
  - `Papers.«arxiv-2012.10570».HasContinuousDivision`, `hasContinuousDivision_def`,
    `hasContinuousDivision_iff`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.10570v1`):
- Section 1 (`Preliminaries`, lines 56–75): retracts, pseudocompactness of closures, continuous
  images, and retracts, clopen retracts, closures of subsemigroups
  (`Subsemigroup.topologicalClosure`), and open shifts (`HasOpenShifts`).
- Section 2, Definition 2.1 (lines 81–83): `IsPrecompactSet`.
- Section 2, line 107: `IsAdmissibleSubgroup` and `.isClosed`.
- Section 2, line 132: `HasContinuousDivision`.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace TopologicalGroup
open scoped Pointwise Uniformity

namespace Papers.arxiv_2012_10570

section RetractsAndPseudocompact

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset $A \subseteq X$ is a *retract* of $X$ if there exists a continuous map
$r : C(X, A)$ restricting to the identity on $A$. -/
def IsRetract (A : Set X) : Prop :=
  ∃ r : C(X, A), ∀ x : A, r x = x

/-- Explicit definitional unfolding of `IsRetract`. -/
lemma isRetract_def (A : Set X) :
    IsRetract A = ∃ r : C(X, A), ∀ x : A, r x = x :=
  rfl

/-- Equivalence characterization of `IsRetract`. -/
@[simp, grind =]
theorem isRetract_iff {A : Set X} :
    IsRetract A ↔ ∃ r : C(X, A), ∀ x : A, r x = x :=
  Iff.rfl

/-- Every continuous map on a retract $A \subseteq X$ extends continuously to $X$. -/
theorem IsRetract.exists_continuous_extend {A : Set X} (hA : IsRetract A) (f : C(A, Y)) :
    ∃ g : C(X, Y), ∀ x : A, g x = f x := by
  obtain ⟨r, hr⟩ := isRetract_iff.mp hA
  exact ⟨f.comp r, fun x ↦ by simp [hr x]⟩

/-- Every retract of a pseudocompact space is pseudocompact. -/
theorem IsRetract.isPseudocompact [IsPseudocompact X] {A : Set X} (hA : IsRetract A) :
    IsPseudocompact A := by
  rw [isPseudocompact_iff]
  intro f
  obtain ⟨g, hg⟩ := hA.exists_continuous_extend f
  refine (IsPseudocompact.isBounded_range g).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨(x : X), hg x⟩

/-- Every nonempty clopen subset of a topological space $X$ is a retract of $X$. -/
theorem IsClopen.isRetract {A : Set X} (hA : IsClopen A) (hne : A.Nonempty) :
    IsRetract A := by
  classical
  obtain ⟨a₀, ha₀⟩ := hne
  let rFun : X → A := fun x ↦ if hx : x ∈ A then ⟨x, hx⟩ else ⟨a₀, ha₀⟩
  have hrCont : Continuous rFun := by
    rw [continuous_iff_isClosed]
    intro F hF
    have hpre : rFun ⁻¹' F =
        (A ∩ Subtype.val '' F) ∪ (if (⟨a₀, ha₀⟩ : A) ∈ F then Aᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ A <;> split_ifs with h0
      · simp [rFun, hx]
      · simp [rFun, hx]
      · simp [rFun, hx, h0]
      · simp [rFun, hx, h0]
    rw [hpre]
    refine IsClosed.union ?_ ?_
    · exact hA.isClosed.inter (hA.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hF)
    · split_ifs
      · exact hA.isOpen.isClosed_compl
      · exact isClosed_empty
  refine isRetract_iff.mpr ⟨⟨rFun, hrCont⟩, fun x ↦ ?_⟩
  simp [rFun, x.2]

/-- If a space $X$ contains a dense pseudocompact subspace $S$, then $X$ is pseudocompact. -/
theorem IsPseudocompact.of_dense {S : Set X} (hS : Dense S) [IsPseudocompact S] :
    IsPseudocompact X := by
  rw [isPseudocompact_iff]
  intro f
  let fS : C(S, ℝ) := f.comp ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    (IsPseudocompact.isBounded_range fS)
  refine Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mpr ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx_mem : x ∈ _root_.closure S := hS.closure_eq ▸ mem_univ x
  have hsub : _root_.closure S ⊆ f ⁻¹' Metric.closedBall (0 : ℝ) M :=
    closure_minimal (fun s hs ↦ Metric.mem_closedBall.mp
      (by simpa [fS] using hM ⟨⟨s, hs⟩, rfl⟩))
      (Metric.isClosed_closedBall.preimage f.continuous)
  exact hsub hx_mem

/-- The closure of a pseudocompact subspace is pseudocompact. -/
theorem IsPseudocompact.closure {A : Set X} [IsPseudocompact A] :
    IsPseudocompact (_root_.closure A) := by
  let S : Set (_root_.closure A) := Subtype.val ⁻¹' A
  have hS_dense : Dense S := by
    rw [dense_iff_closure_eq]
    ext ⟨x, hx⟩
    simp only [mem_univ, iff_true]
    have hcl : _root_.closure S =
        Subtype.val ⁻¹' _root_.closure ((Subtype.val : _root_.closure A → X) '' S) :=
      IsInducing.subtypeVal.closure_eq_preimage_closure_image S
    have himg : (Subtype.val : _root_.closure A → X) '' S = A := by
      ext y
      simp only [S, mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨subset_closure hy, hy⟩⟩
    rw [hcl, himg, mem_preimage]
    exact hx
  let e : A ≃ₜ S :=
    { toFun := fun a ↦ ⟨⟨a.1, subset_closure a.2⟩, a.2⟩
      invFun := fun s ↦ ⟨s.1.1, s.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hS_ps : IsPseudocompact S := (Homeomorph.isPseudocompact_iff e).mp inferInstance
  exact @IsPseudocompact.of_dense (_root_.closure A) _ S hS_dense hS_ps

end RetractsAndPseudocompact

/-- Every subspace of a $T_2$ topological group is a Tychonoff ($T_{3\frac{1}{2}}$) space. -/
@[to_additive t35Space_subtype_add
  /-- Every subspace of a $T_2$ topological additive group is a Tychonoff ($T_{3\frac{1}{2}}$)
  space. -/]
scoped instance t35Space_subtype {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (S : Set G) : T35Space S :=
  let _ : CompletelyRegularSpace S := IsInducing.subtypeVal.completelyRegularSpace
  ⟨⟩

section PrecompactSet

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A subset $A$ of a topological group $G$ is *precompact* in $G$ (Definition 2.1) if for
every neighborhood $V$ of $1$ in $G$, there exists a finite subset $K \subseteq G$ such that
$A \subseteq K \cdot V$ and $A \subseteq V \cdot K$. -/
@[to_additive IsPrecompactAddSet
  /-- A subset $A$ of an additive topological group $G$ is *precompact* in $G$ if for every
  neighborhood $V$ of $0$ in $G$, there exists a finite subset $K \subseteq G$ such that
  $A \subseteq K + V$ and $A \subseteq V + K$. -/]
def IsPrecompactSet (A : Set G) : Prop :=
  ∀ V ∈ 𝓝 (1 : G), ∃ K : Finset G, A ⊆ (K : Set G) * V ∧ A ⊆ V * (K : Set G)

/-- Definitional unfolding of `IsPrecompactSet`. -/
@[to_additive isPrecompactAddSet_def
  /-- Definitional unfolding of `IsPrecompactAddSet`. -/]
lemma isPrecompactSet_def (A : Set G) :
    IsPrecompactSet A =
      (∀ V ∈ 𝓝 (1 : G), ∃ K : Finset G, A ⊆ (K : Set G) * V ∧ A ⊆ V * (K : Set G)) :=
  rfl

/-- Equivalence characterization of `IsPrecompactSet`. -/
@[to_additive (attr := simp, grind =) isPrecompactAddSet_iff
  /-- Equivalence characterization of `IsPrecompactAddSet`. -/]
theorem isPrecompactSet_iff {A : Set G} :
    IsPrecompactSet A ↔
      ∀ V ∈ 𝓝 (1 : G), ∃ K : Finset G, A ⊆ (K : Set G) * V ∧ A ⊆ V * (K : Set G) :=
  Iff.rfl

/-- Every subset of a precompact set is precompact. -/
@[to_additive /-- Every subset of a precompact set is precompact. -/]
theorem IsPrecompactSet.mono {A B : Set G} (hB : IsPrecompactSet B) (hAB : A ⊆ B) :
    IsPrecompactSet A := fun V hV ↦ by
  obtain ⟨K, hKL, hKR⟩ := hB V hV
  exact ⟨K, hAB.trans hKL, hAB.trans hKR⟩

/-- The empty set is precompact in any topological group. -/
@[to_additive isPrecompactAddSet_empty
  /-- The empty set is precompact in any topological additive group. -/]
theorem isPrecompactSet_empty : IsPrecompactSet (∅ : Set G) := fun _ _ ↦
  ⟨∅, empty_subset _, empty_subset _⟩

/-- Every singleton subset is precompact in any topological group. -/
@[to_additive isPrecompactAddSet_singleton
  /-- Every singleton subset is precompact in any topological additive group. -/]
theorem isPrecompactSet_singleton (g : G) : IsPrecompactSet ({g} : Set G) := fun V hV ↦ by
  refine ⟨{g}, singleton_subset_iff.mpr ?_, singleton_subset_iff.mpr ?_⟩
  · exact ⟨g, Finset.mem_coe.mpr (Finset.mem_singleton_self g), 1, mem_of_mem_nhds hV, mul_one g⟩
  · exact ⟨1, mem_of_mem_nhds hV, g, Finset.mem_coe.mpr (Finset.mem_singleton_self g), one_mul g⟩

/-- The union of two precompact subsets of a topological group is precompact. -/
@[to_additive /-- The union of two precompact subsets of a topological additive group is
precompact. -/]
theorem IsPrecompactSet.union {A B : Set G} (hA : IsPrecompactSet A) (hB : IsPrecompactSet B) :
    IsPrecompactSet (A ∪ B) := by
  classical
  intro V hV
  obtain ⟨K₁, hL₁, hR₁⟩ := hA V hV
  obtain ⟨K₂, hL₂, hR₂⟩ := hB V hV
  refine ⟨K₁ ∪ K₂, union_subset ?_ ?_, union_subset ?_ ?_⟩
  · exact hL₁.trans (Set.mul_subset_mul_right (by simp))
  · exact hL₂.trans (Set.mul_subset_mul_right (by simp))
  · exact hR₁.trans (Set.mul_subset_mul_left (by simp))
  · exact hR₂.trans (Set.mul_subset_mul_left (by simp))

/-- A finite union of precompact subsets of a topological group is precompact. -/
@[to_additive /-- A finite union of precompact subsets of a topological additive group is
precompact. -/]
theorem IsPrecompactSet.biUnion_finset {ι : Type*} (s : Finset ι) {f : ι → Set G}
    (hf : ∀ i ∈ s, IsPrecompactSet (f i)) : IsPrecompactSet (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf i (Finset.mem_insert_self i s)).union
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

section TopologicalGroupOps

variable [IsTopologicalGroup G]

/-- Right multiplication by a single element preserves precompactness of subsets. -/
@[to_additive /-- Right addition by a single element preserves precompactness of subsets. -/]
theorem IsPrecompactSet.mul_singleton {A : Set G} (hA : IsPrecompactSet A) (g : G) :
    IsPrecompactSet ((· * g) '' A) := by
  classical
  intro V hV
  have hconj : (fun x : G ↦ g⁻¹ * x * g) ⁻¹' V ∈ 𝓝 (1 : G) :=
    (show ContinuousAt (fun x : G ↦ g⁻¹ * x * g) 1 by fun_prop).preimage_mem_nhds
      (by simpa using hV)
  obtain ⟨K, hKL, hKR⟩ := hA (V ∩ (fun x : G ↦ g⁻¹ * x * g) ⁻¹' V) (inter_mem hV hconj)
  refine ⟨K.image (· * g), ?_, ?_⟩
  · rintro _ ⟨a, haA, rfl⟩
    rcases hKL haA with ⟨k, hkK, v, hv, rfl⟩
    refine ⟨k * g, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hkK),
      g⁻¹ * v * g, hv.2, by group⟩
  · rintro _ ⟨a, haA, rfl⟩
    rcases hKR haA with ⟨v, hv, k, hkK, rfl⟩
    exact ⟨v, hv.1, k * g, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hkK), by group⟩

/-- Left multiplication by a single element preserves precompactness of subsets. -/
@[to_additive /-- Left addition by a single element preserves precompactness of subsets. -/]
theorem IsPrecompactSet.singleton_mul {A : Set G} (hA : IsPrecompactSet A) (g : G) :
    IsPrecompactSet ((g * ·) '' A) := by
  classical
  intro V hV
  have hconj : (fun x : G ↦ g * x * g⁻¹) ⁻¹' V ∈ 𝓝 (1 : G) :=
    (show ContinuousAt (fun x : G ↦ g * x * g⁻¹) 1 by fun_prop).preimage_mem_nhds
      (by simpa using hV)
  obtain ⟨K, hKL, hKR⟩ := hA (V ∩ (fun x : G ↦ g * x * g⁻¹) ⁻¹' V) (inter_mem hV hconj)
  refine ⟨K.image (g * ·), ?_, ?_⟩
  · rintro _ ⟨a, haA, rfl⟩
    rcases hKL haA with ⟨k, hkK, v, hv, rfl⟩
    exact ⟨g * k, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hkK), v, hv.1, by group⟩
  · rintro _ ⟨a, haA, rfl⟩
    rcases hKR haA with ⟨v, hv, k, hkK, rfl⟩
    refine ⟨g * v * g⁻¹, hv.2, g * k, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hkK),
      by group⟩

/-- Inversion preserves precompactness of subsets in a topological group. -/
@[to_additive /-- Negation preserves precompactness of subsets in a topological additive
group. -/]
theorem IsPrecompactSet.inv {A : Set G} (hA : IsPrecompactSet A) :
    IsPrecompactSet A⁻¹ := by
  classical
  intro V hV
  obtain ⟨K, hKL, hKR⟩ := hA V⁻¹ (inv_mem_nhds_one G hV)
  refine ⟨K.image Inv.inv, ?_, ?_⟩
  · intro x hx
    rcases hKR (Set.mem_inv.mp hx) with ⟨v, hv, k, hkK, hxk⟩
    have hxk' : v * k = x⁻¹ := hxk
    refine ⟨k⁻¹, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hkK),
      v⁻¹, Set.mem_inv.mp hv, ?_⟩
    rw [← inv_inv x, ← hxk', mul_inv_rev]
  · intro x hx
    rcases hKL (Set.mem_inv.mp hx) with ⟨k, hkK, v, hv, hxk⟩
    have hxk' : k * v = x⁻¹ := hxk
    refine ⟨v⁻¹, Set.mem_inv.mp hv,
      k⁻¹, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hkK), ?_⟩
    rw [← inv_inv x, ← hxk', mul_inv_rev]

/-- The closure of a precompact subset of a topological group is precompact. -/
@[to_additive /-- The closure of a precompact subset of a topological additive group is
precompact. -/]
theorem IsPrecompactSet.closure {A : Set G} (hA : IsPrecompactSet A) :
    IsPrecompactSet (_root_.closure A) := by
  intro V hV
  obtain ⟨W₀, hW₀o, h1W₀, hW₀mul⟩ := exists_open_nhds_one_mul_subset hV
  let W : Set G := W₀ ∩ W₀⁻¹
  have hW_nhds : W ∈ 𝓝 (1 : G) :=
    inter_mem (hW₀o.mem_nhds h1W₀) (inv_mem_nhds_one G (hW₀o.mem_nhds h1W₀))
  have hclW_sub : _root_.closure W ⊆ V := by
    intro x hx
    obtain ⟨w, hwW, hxw⟩ :=
      mem_closure_iff_nhds.mp hx (x • W) ((hW₀o.inter hW₀o.inv).smul x |>.mem_nhds
        ⟨1, ⟨h1W₀, by simpa using h1W₀⟩, mul_one x⟩)
    rcases hwW with ⟨u, huW, hxu⟩
    have hxu' : x * u = w := hxu
    have hx_eq : x = w * u⁻¹ := eq_mul_inv_of_mul_eq hxu'
    exact hx_eq ▸ hW₀mul (Set.mul_mem_mul hxw.1 (by simpa using huW.2))
  obtain ⟨K, hKL, hKR⟩ := hA W hW_nhds
  refine ⟨K, ?_, ?_⟩
  · have hclosedL : IsClosed ((K : Set G) * _root_.closure W) := by
      rw [← Set.iUnion_mul_left_image]
      exact K.finite_toSet.isClosed_biUnion fun k _ ↦
        (Homeomorph.mulLeft k).isClosedMap _ isClosed_closure
    have hsubL : A ⊆ (K : Set G) * _root_.closure W :=
      hKL.trans (Set.mul_subset_mul_left subset_closure)
    exact (closure_minimal hsubL hclosedL).trans (Set.mul_subset_mul_left hclW_sub)
  · have hclosedR : IsClosed (_root_.closure W * (K : Set G)) := by
      rw [← Set.iUnion_mul_right_image]
      exact K.finite_toSet.isClosed_biUnion fun k _ ↦
        (Homeomorph.mulRight k).isClosedMap _ isClosed_closure
    have hsubR : A ⊆ _root_.closure W * (K : Set G) :=
      hKR.trans (Set.mul_subset_mul_right subset_closure)
    exact (closure_minimal hsubR hclosedR).trans (Set.mul_subset_mul_right hclW_sub)

/-- Every compact subset of a topological group is precompact. -/
@[to_additive IsCompact.isPrecompactSet_add
  /-- Every compact subset of a topological additive group is precompact. -/]
theorem IsCompact.isPrecompactSet {A : Set G} (hA : IsCompact A) :
    IsPrecompactSet A := by
  intro V hV
  obtain ⟨W, hWV, hWo, h1W⟩ := mem_nhds_iff.mp hV
  obtain ⟨F₁, hF₁⟩ := hA.elim_finite_subcover (fun g : G ↦ g • W)
    (fun g ↦ hWo.smul g) fun a _ ↦ mem_iUnion.mpr ⟨a, 1, h1W, mul_one a⟩
  obtain ⟨F₂, hF₂⟩ := hA.elim_finite_subcover (fun g : G ↦ (· * g) '' W)
    (fun g ↦ (Homeomorph.mulRight g).isOpenMap _ hWo)
    fun a _ ↦ mem_iUnion.mpr ⟨a, 1, h1W, one_mul a⟩
  classical
  refine ⟨F₁ ∪ F₂, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨g, hg, w, hw, hgw⟩ := mem_iUnion₂.mp (hF₁ ha)
    exact ⟨g, Finset.mem_coe.mpr (Finset.mem_union_left _ hg), w, hWV hw, hgw⟩
  · obtain ⟨g, hg, w, hw, hwg⟩ := mem_iUnion₂.mp (hF₂ ha)
    exact ⟨w, hWV hw, g, Finset.mem_coe.mpr (Finset.mem_union_right _ hg), hwg⟩

omit [IsTopologicalGroup G] in
/-- Continuous group homomorphisms preserve precompact subsets. -/
@[to_additive /-- Continuous additive group homomorphisms preserve precompact subsets. -/]
theorem IsPrecompactSet.image_hom {H : Type*} [Group H] [TopologicalSpace H]
    (f : G →* H) (hf : Continuous f) {A : Set G} (hA : IsPrecompactSet A) :
    IsPrecompactSet (f '' A) := fun V hV ↦ by
  have hpre : f ⁻¹' V ∈ 𝓝 (1 : G) := hf.continuousAt.preimage_mem_nhds (by simpa using hV)
  obtain ⟨K, hKL, hKR⟩ := hA (f ⁻¹' V) hpre
  classical
  refine ⟨K.image f, ?_, ?_⟩
  · rintro _ ⟨a, haA, rfl⟩
    rcases hKL haA with ⟨k, hkK, v, hv, hkv⟩
    exact ⟨f k, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hkK), f v, hv,
      (map_mul f k v).symm.trans (congrArg f hkv)⟩
  · rintro _ ⟨a, haA, rfl⟩
    rcases hKR haA with ⟨v, hv, k, hkK, hvk⟩
    exact ⟨f v, hv, f k, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hkK),
      (map_mul f v k).symm.trans (congrArg f hvk)⟩

/-- A subset $A$ of a topological group $G$ is precompact iff it is totally bounded in the
two-sided uniformity `IsTopologicalGroup.twoSidedUniformSpace G`. -/
@[to_additive isPrecompactAddSet_iff_totallyBounded_twoSided
  /-- A subset $A$ of a topological additive group $G$ is precompact iff it is totally bounded in
  the two-sided uniformity `IsTopologicalAddGroup.twoSidedUniformSpace G`. -/]
theorem isPrecompactSet_iff_totallyBounded_twoSided {A : Set G} :
    IsPrecompactSet A ↔ @TotallyBounded G (IsTopologicalGroup.twoSidedUniformSpace G) A := by
  have hL_tb : ∀ B : Set G, (@TotallyBounded G (IsTopologicalGroup.leftUniformSpace G) B) ↔
      ∀ V ∈ 𝓝 (1 : G), ∃ K : Finset G, B ⊆ (K : Set G) * V := by
    intro B
    let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
    have hbas : (𝓤 G).HasBasis (fun U : Set G ↦ U ∈ 𝓝 1)
        (fun U ↦ { p : G × G | p.1⁻¹ * p.2 ∈ U }) :=
      (𝓝 (1 : G)).basis_sets.comap (fun p : G × G ↦ p.1⁻¹ * p.2)
    rw [hbas.totallyBounded_iff]
    refine ⟨fun h V hV ↦ ?_, fun h V hV ↦ ?_⟩
    · obtain ⟨t, ht_fin, ht_cov⟩ := h V⁻¹ (inv_mem_nhds_one G hV)
      refine ⟨ht_fin.toFinset, fun a ha ↦ ?_⟩
      obtain ⟨k, hk, hka⟩ := mem_iUnion₂.mp (ht_cov ha)
      have hka' : a⁻¹ * k ∈ V⁻¹ := hka
      have hmemV : k⁻¹ * a ∈ V := by simpa [mul_inv_rev] using Set.mem_inv.mp hka'
      exact ⟨k, Finset.mem_coe.mpr (ht_fin.mem_toFinset.mpr hk), k⁻¹ * a, hmemV,
        mul_inv_cancel_left k a⟩
    · obtain ⟨K, hK⟩ := h V⁻¹ (inv_mem_nhds_one G hV)
      refine ⟨(K : Set G), K.finite_toSet, fun a ha ↦ ?_⟩
      rcases hK ha with ⟨k, hk, v, hv, rfl⟩
      refine mem_iUnion₂.mpr ⟨k, hk, ?_⟩
      change (k * v)⁻¹ * k ∈ V
      simpa [mul_inv_rev, mul_assoc] using Set.mem_inv.mp hv
  have hR_tb : (@TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) A) ↔
      ∀ V ∈ 𝓝 (1 : G), ∃ K : Finset G, A ⊆ V * (K : Set G) := by
    have hinv : @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) A ↔
        @TotallyBounded G (IsTopologicalGroup.leftUniformSpace G) A⁻¹ := by
      let e := UniformEquiv.inv G
      have h1 := (@totallyBounded_image_iff G G (IsTopologicalGroup.rightUniformSpace G)
        (IsTopologicalGroup.leftUniformSpace G) e A
        (@UniformEquiv.isUniformInducing G G (IsTopologicalGroup.rightUniformSpace G)
          (IsTopologicalGroup.leftUniformSpace G) e)).symm
      have himg : e '' A = A⁻¹ := by
        have he : ∀ z : G, e z = z⁻¹ := fun _ ↦ rfl
        ext x
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, he]; simpa using hy,
          fun hx ↦ ⟨x⁻¹, Set.mem_inv.mp hx, by rw [he, inv_inv]⟩⟩
      rwa [himg] at h1
    rw [hinv, hL_tb A⁻¹]
    classical
    refine ⟨fun h V hV ↦ ?_, fun h V hV ↦ ?_⟩
    · obtain ⟨K, hK⟩ := h V⁻¹ (inv_mem_nhds_one G hV)
      refine ⟨K.image Inv.inv, fun a ha ↦ ?_⟩
      rcases hK (show a⁻¹ ∈ A⁻¹ by simpa using ha) with ⟨k, hk, v, hv, hakv⟩
      have hakv' : k * v = a⁻¹ := hakv
      refine ⟨v⁻¹, Set.mem_inv.mp hv, k⁻¹, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk), ?_⟩
      rw [← inv_inv a, ← hakv', mul_inv_rev]
    · obtain ⟨K, hK⟩ := h V⁻¹ (inv_mem_nhds_one G hV)
      refine ⟨K.image Inv.inv, fun a ha ↦ ?_⟩
      rcases hK (Set.mem_inv.mp ha) with ⟨v, hv, k, hk, havk⟩
      have havk' : v * k = a⁻¹ := havk
      refine ⟨k⁻¹, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk), v⁻¹, Set.mem_inv.mp hv, ?_⟩
      rw [← inv_inv a, ← havk', mul_inv_rev]
  have hts : @TotallyBounded G (IsTopologicalGroup.twoSidedUniformSpace G) A ↔
      @TotallyBounded G (IsTopologicalGroup.leftUniformSpace G) A ∧
      @TotallyBounded G (IsTopologicalGroup.rightUniformSpace G) A := by
    simp_rw [@totallyBounded_iff_ultrafilter G]
    refine ⟨fun h ↦ ⟨fun f hf ↦ ⟨(h f hf).1, (h f hf).2.trans
        (IsTopologicalGroup.twoSidedUniformSpace_le_leftUniformSpace G)⟩,
      fun f hf ↦ ⟨(h f hf).1, (h f hf).2.trans
        (IsTopologicalGroup.twoSidedUniformSpace_le_rightUniformSpace G)⟩⟩,
      fun ⟨hL, hR⟩ f hf ↦ ⟨(hL f hf).1, ?_⟩⟩
    rw [IsTopologicalGroup.twoSidedUniformSpace_eq_inf]
    exact le_inf (hL f hf).2 (hR f hf).2
  rw [hts, hL_tb A, hR_tb, isPrecompactSet_iff]
  classical
  refine ⟨fun h ↦ ⟨fun V hV ↦ let ⟨K, hL, _⟩ := h V hV; ⟨K, hL⟩,
      fun V hV ↦ let ⟨K, _, hR⟩ := h V hV; ⟨K, hR⟩⟩,
    fun ⟨hL, hR⟩ V hV ↦ ?_⟩
  obtain ⟨K₁, hK₁⟩ := hL V hV
  obtain ⟨K₂, hK₂⟩ := hR V hV
  exact ⟨K₁ ∪ K₂, hK₁.trans (Set.mul_subset_mul_right (by simp)),
    hK₂.trans (Set.mul_subset_mul_left (by simp))⟩

/-- A subgroup $H$ of a topological group $G$ is precompact as a subset of $G$ if and only if it is
a precompact topological group in the subspace topology. -/
@[to_additive isPrecompactAddSet_addSubgroup_iff_isPrecompact
  /-- An additive subgroup $H$ of a topological additive group $G$ is precompact as a subset of
  $G$ if and only if it is a precompact topological additive group in the subspace topology. -/]
theorem isPrecompactSet_subgroup_iff_isPrecompact (H : Subgroup G) :
    IsPrecompactSet (H : Set G) ↔ IsPrecompact H := by
  rw [isPrecompactSet_iff_totallyBounded_twoSided, isPrecompact_iff_totallyBounded_twoSided]
  have hind : @IsUniformInducing H G (IsTopologicalGroup.twoSidedUniformSpace H)
      (IsTopologicalGroup.twoSidedUniformSpace G) H.subtype :=
    IsTopologicalGroup.isUniformInducing_twoSided_of_isInducing IsInducing.subtypeVal
  have htb := @totallyBounded_image_iff H G (IsTopologicalGroup.twoSidedUniformSpace H)
    (IsTopologicalGroup.twoSidedUniformSpace G) H.subtype Set.univ hind
  simpa [Subtype.coe_image_univ] using htb

/-- Every pseudocompact subset $A$ of a topological group $G$ is precompact in $G$. -/
@[to_additive isPrecompactAddSet_of_isPseudocompact
  /-- Every pseudocompact subset $A$ of a topological additive group $G$ is precompact in $G$. -/]
theorem isPrecompactSet_of_isPseudocompact {A : Set G} [TopologicalSpace.IsPseudocompact A] :
    IsPrecompactSet A := by
  intro V hV
  obtain ⟨W, hWV, hWo, h1W⟩ := mem_nhds_iff.mp hV
  obtain ⟨F₁, _, hF₁⟩ :=
    exists_finset_subset_mul_of_isPseudocompact (G := G) (A := A) hWo h1W
  let eInv : A ≃ₜ (A⁻¹ : Set G) :=
    { toFun := fun a ↦ ⟨a.1⁻¹, Set.inv_mem_inv.mpr a.2⟩
      invFun := fun a ↦ ⟨a.1⁻¹, Set.mem_inv.mp a.2⟩
      left_inv := fun _ ↦ Subtype.ext (inv_inv _)
      right_inv := fun _ ↦ Subtype.ext (inv_inv _)
      continuous_toFun := (continuous_inv.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_inv.comp continuous_subtype_val).subtype_mk _ }
  have _ : TopologicalSpace.IsPseudocompact (A⁻¹ : Set G) :=
    (Homeomorph.isPseudocompact_iff eInv).mp inferInstance
  obtain ⟨F₂, _, hF₂⟩ := exists_finset_subset_mul_of_isPseudocompact (G := G) (A := A⁻¹)
    hWo.inv (by simpa using h1W)
  classical
  refine ⟨F₁ ∪ F₂.image Inv.inv, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨g, hg, w, hw, hgw⟩ := mem_iUnion₂.mp (hF₁ ha)
    exact ⟨g, Finset.mem_coe.mpr (Finset.mem_union_left _ hg), w, hWV hw, hgw⟩
  · obtain ⟨g, hg, w, hw, hgw⟩ := mem_iUnion₂.mp (hF₂ (Set.inv_mem_inv.mpr ha))
    have ha_eq : a = w⁻¹ * g⁻¹ := by
      have : g * w = a⁻¹ := hgw
      rw [← inv_inv a, ← this, mul_inv_rev]
    refine ⟨w⁻¹, hWV (Set.mem_inv.mp hw), g⁻¹,
      Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)), ha_eq.symm⟩

end TopologicalGroupOps

end PrecompactSet

section AdmissibleSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A subgroup $H$ of a topological group $G$ is *admissible* if there exists a sequence
$U : \mathbb{N} \to \mathrm{Set}\, G$ of symmetric neighborhoods of $1$ such that
$U_{n+1} \cdot U_{n+1} \subseteq U_n$ for all $n \in \mathbb{N}$ and
$H = \bigcap_{n \in \mathbb{N}} U_n$. -/
@[to_additive
  /-- An additive subgroup $H$ of a topological additive group $G$ is *admissible* if there exists
  a sequence $U : \mathbb{N} \to \mathrm{Set}\, G$ of symmetric neighborhoods of $0$ such that
  $U_{n+1} + U_{n+1} \subseteq U_n$ for all $n \in \mathbb{N}$ and
  $H = \bigcap_{n \in \mathbb{N}} U_n$. -/]
def IsAdmissibleSubgroup (H : Subgroup G) : Prop :=
  ∃ U : ℕ → Set G,
    (∀ n, U n ∈ 𝓝 (1 : G) ∧ (U n)⁻¹ = U n ∧ U (n + 1) * U (n + 1) ⊆ U n) ∧
      (H : Set G) = ⋂ n, U n

/-- Definitional unfolding of `IsAdmissibleSubgroup`. -/
@[to_additive
  /-- Definitional unfolding of `IsAdmissibleAddSubgroup`. -/]
lemma isAdmissibleSubgroup_def (H : Subgroup G) :
    IsAdmissibleSubgroup H =
      (∃ U : ℕ → Set G,
        (∀ n, U n ∈ 𝓝 (1 : G) ∧ (U n)⁻¹ = U n ∧ U (n + 1) * U (n + 1) ⊆ U n) ∧
          (H : Set G) = ⋂ n, U n) :=
  rfl

/-- Equivalence characterization of `IsAdmissibleSubgroup`. -/
@[to_additive (attr := simp, grind =)
  /-- Equivalence characterization of `IsAdmissibleAddSubgroup`. -/]
theorem isAdmissibleSubgroup_iff {H : Subgroup G} :
    IsAdmissibleSubgroup H ↔
      ∃ U : ℕ → Set G,
        (∀ n, U n ∈ 𝓝 (1 : G) ∧ (U n)⁻¹ = U n ∧ U (n + 1) * U (n + 1) ⊆ U n) ∧
          (H : Set G) = ⋂ n, U n :=
  Iff.rfl

/-- Every admissible subgroup of a topological group $G$ is closed in $G$. -/
@[to_additive
  /-- Every admissible additive subgroup of a topological additive group $G$ is closed in $G$. -/]
theorem IsAdmissibleSubgroup.isClosed [ContinuousMul G] {H : Subgroup G}
    (hH : IsAdmissibleSubgroup H) : IsClosed (H : Set G) := by
  obtain ⟨U, hU, hHeq⟩ := isAdmissibleSubgroup_iff.mp hH
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hx_not : x ∉ ⋂ n, U n := hHeq ▸ hx
  obtain ⟨n, hxn⟩ := not_forall.mp (mt mem_iInter.mpr hx_not)
  have hU1_nhds : U (n + 1) ∈ 𝓝 (1 : G) := (hU (n + 1)).1
  have hmul_nhds : (x • U (n + 1)) ∈ 𝓝 x := by
    have heq : (fun y : G ↦ x⁻¹ * y) ⁻¹' U (n + 1) = x • U (n + 1) := by
      ext y
      simp only [mem_preimage, mem_smul_set, smul_eq_mul]
      exact ⟨fun h ↦ ⟨x⁻¹ * y, h, mul_inv_cancel_left x y⟩,
        fun ⟨u, hu, hxu⟩ ↦ by simpa [← hxu] using hu⟩
    rw [← heq]
    exact (continuous_const_mul x⁻¹).continuousAt.preimage_mem_nhds (by simpa using hU1_nhds)
  refine Filter.mem_of_superset hmul_nhds fun y hy hyH ↦ ?_
  rcases hy with ⟨u, hu, rfl⟩
  have hyU : x * u ∈ U (n + 1) := mem_iInter.mp (hHeq ▸ hyH) (n + 1)
  have huinv : u⁻¹ ∈ U (n + 1) := by
    rw [← (hU (n + 1)).2.1, Set.mem_inv, inv_inv]
    exact hu
  have hxU : x ∈ U n := (hU n).2.2 ⟨x * u, hyU, u⁻¹, huinv, by group⟩
  exact hxn hxU

end AdmissibleSubgroup

namespace Subsemigroup

/-- A subsemigroup $S$ of a group $G$ is a subgroup of $G$ if and only if $1 \in S$ and
$S$ is closed under inversion. -/
@[to_additive
  /-- An additive subsemigroup $S$ of an additive group $G$ is an additive subgroup of $G$ if and
  only if $0 \in S$ and $S$ is closed under negation. -/]
theorem isSubgroup_iff {G : Type*} [Group G] (S : Subsemigroup G) :
    (∃ H : Subgroup G, (H : Set G) = S) ↔ (1 : G) ∈ S ∧ ∀ x ∈ S, x⁻¹ ∈ S := by
  refine ⟨fun ⟨H, hH⟩ ↦ ?_, fun ⟨h1, hinv⟩ ↦ ?_⟩
  · refine ⟨?_, fun x hx ↦ ?_⟩
    · change (1 : G) ∈ (S : Set G); rw [← hH]; exact H.one_mem
    · change x⁻¹ ∈ (S : Set G); rw [← hH]
      exact H.inv_mem (show x ∈ (H : Set G) from hH.symm ▸ hx)
  · refine ⟨{
      carrier := S
      mul_mem' := S.mul_mem
      one_mem' := h1
      inv_mem' := fun hx ↦ hinv _ hx }, rfl⟩

end Subsemigroup

namespace Submonoid

/-- A submonoid $S$ of a group $G$ is a subgroup of $G$ if and only if it is closed under
inversion. -/
@[to_additive
  /-- An additive submonoid $S$ of an additive group $G$ is an additive subgroup of $G$ if and
  only if it is closed under negation. -/]
theorem isSubgroup_iff {G : Type*} [Group G] (S : Submonoid G) :
    (∃ H : Subgroup G, (H : Set G) = S) ↔ ∀ x ∈ S, x⁻¹ ∈ S := by
  refine ⟨fun ⟨H, hH⟩ x hx ↦ ?_, fun hinv ↦ ?_⟩
  · change x⁻¹ ∈ (S : Set G); rw [← hH]
    exact H.inv_mem (show x ∈ (H : Set G) from hH.symm ▸ hx)
  · refine ⟨{
      carrier := S
      mul_mem' := S.mul_mem
      one_mem' := S.one_mem
      inv_mem' := fun hx ↦ hinv _ hx }, rfl⟩

end Submonoid

section ShiftsAndDivision

/-- A topological magma/semigroup $S$ has *open shifts* if both left multiplication
$x \mapsto a x$ and right multiplication $x \mapsto x a$ are open maps for every $a \in S$. -/
@[to_additive HasOpenAddShifts
  /-- An additive topological magma/semigroup $S$ has *open shifts* if both left addition
  $x \mapsto a + x$ and right addition $x \mapsto x + a$ are open maps for every $a \in S$. -/]
def HasOpenShifts (S : Type*) [Mul S] [TopologicalSpace S] : Prop :=
  (∀ a : S, IsOpenMap (fun x : S ↦ a * x)) ∧ (∀ a : S, IsOpenMap (fun x : S ↦ x * a))

/-- Definitional unfolding of `HasOpenShifts`. -/
@[to_additive hasOpenAddShifts_def
  /-- Definitional unfolding of `HasOpenAddShifts`. -/]
lemma hasOpenShifts_def (S : Type*) [Mul S] [TopologicalSpace S] :
    HasOpenShifts S =
      ((∀ a : S, IsOpenMap (fun x : S ↦ a * x)) ∧ (∀ a : S, IsOpenMap (fun x : S ↦ x * a))) :=
  rfl

/-- Equivalence characterization of `HasOpenShifts`. -/
@[to_additive (attr := simp, grind =) hasOpenAddShifts_iff
  /-- Equivalence characterization of `HasOpenAddShifts`. -/]
theorem hasOpenShifts_iff {S : Type*} [Mul S] [TopologicalSpace S] :
    HasOpenShifts S ↔
      (∀ a : S, IsOpenMap (fun x : S ↦ a * x)) ∧ (∀ a : S, IsOpenMap (fun x : S ↦ x * a)) :=
  Iff.rfl

/-- A topological semigroup $S$ has *continuous division* if for every $x, y \in S$ and every open
neighborhood $V$ of $y$, there exist open neighborhoods $U$ of $x$ and $W$ of $x y$ (resp. $W'$ of
$y x$) such that $W \subseteq \bigcap_{u \in U} u V$ (resp. $W' \subseteq \bigcap_{u \in U'} V u$).
-/
@[to_additive HasContinuousSub
  /-- An additive topological semigroup $S$ has *continuous division* (continuous subtraction) if
  for every $x, y \in S$ and every open neighborhood $V$ of $y$, there exist open neighborhoods
  $U$ of $x$ and $W$ of $x + y$ (resp. $W'$ of $y + x$) such that
  $W \subseteq \bigcap_{u \in U} (u + V)$ (resp. $W' \subseteq \bigcap_{u \in U'} (V + u)$). -/]
def HasContinuousDivision (S : Type*) [Semigroup S] [TopologicalSpace S] : Prop :=
  ∀ (x y : S) (V : Set S), IsOpen V → y ∈ V →
    (∃ U W : Set S, IsOpen U ∧ x ∈ U ∧ IsOpen W ∧ x * y ∈ W ∧
      ∀ u ∈ U, W ⊆ u • V) ∧
    (∃ U W : Set S, IsOpen U ∧ x ∈ U ∧ IsOpen W ∧ y * x ∈ W ∧
      ∀ u ∈ U, W ⊆ (· * u) '' V)

/-- Definitional unfolding of `HasContinuousDivision`. -/
@[to_additive hasContinuousSub_def
  /-- Definitional unfolding of `HasContinuousSub`. -/]
lemma hasContinuousDivision_def (S : Type*) [Semigroup S] [TopologicalSpace S] :
    HasContinuousDivision S =
      (∀ (x y : S) (V : Set S), IsOpen V → y ∈ V →
        (∃ U W : Set S, IsOpen U ∧ x ∈ U ∧ IsOpen W ∧ x * y ∈ W ∧
          ∀ u ∈ U, W ⊆ u • V) ∧
        (∃ U W : Set S, IsOpen U ∧ x ∈ U ∧ IsOpen W ∧ y * x ∈ W ∧
          ∀ u ∈ U, W ⊆ (· * u) '' V)) :=
  rfl

/-- Equivalence characterization of `HasContinuousDivision`. -/
@[to_additive (attr := simp, grind =) hasContinuousSub_iff
  /-- Equivalence characterization of `HasContinuousSub`. -/]
theorem hasContinuousDivision_iff {S : Type*} [Semigroup S] [TopologicalSpace S] :
    HasContinuousDivision S ↔
      ∀ (x y : S) (V : Set S), IsOpen V → y ∈ V →
        (∃ U W : Set S, IsOpen U ∧ x ∈ U ∧ IsOpen W ∧ x * y ∈ W ∧
          ∀ u ∈ U, W ⊆ u • V) ∧
        (∃ U W : Set S, IsOpen U ∧ x ∈ U ∧ IsOpen W ∧ y * x ∈ W ∧
          ∀ u ∈ U, W ⊆ (· * u) '' V) :=
  Iff.rfl

end ShiftsAndDivision

end Papers.arxiv_2012_10570
