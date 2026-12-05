module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Baptist Gauci, Jean Paul Zerafa, "A
   note on fractional covers of a graph", arXiv:2012.11052, https://arxiv.org/abs/2012.11052,
   DOI: https://doi.org/10.26493/2590-9770.1398.fe9. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Basic.ENNReal.Real

import PaperLib.Combinatorics.FractionalColoring.Duality
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# Fractional Graph Covers, Homomorphism Monotonicity, and Vertex-Transitive Bounds

This module formalizes under standard Lean axioms fractional $\mathbb{F}$-covers of finite simple
graphs, Bosica–Tardif monotonicity inequalities for $k$-colorable and $(k + 1)$-clique-free
fractional covers, functoriality under graph homomorphisms, the automorphism-averaging formula on
vertex-transitive graphs, and upper bounds for $n$-colorable graphs.

## Main declarations

- `InGraphClass`, `indepGraphClass`, `cliqueFreeGraphClass`, `colorableGraphClass`,
  `classSubgraphs`, `classSubgraphsContaining`: universe-polymorphic graph-class membership and
  induced class subgraphs.
- `classVertexWeight`, `classCoverWeight`, `IsFractionalClassCover`,
  `fractionalClassCoverENNReal`, `fractionalClassCoverNum`, `exists_min_fractionalClassCover`,
  `fractionalCliqueFreeCover`, `fractionalColorableCover`: fractional $\mathbb{F}$-covers, minimum
  attainment, and $k = 1$ coincidences with `SimpleGraph.fractionalChromaticNumber`.
- `fractionalClassCoverENNReal_anti`, `fractionalClassCoverNum_anti`,
  `mul_fractionalColorableCover_mono`, `fractionalCliqueFreeCover_le_fractionalColorableCover`,
  `cycleGraph_five_mem_cliqueFree_two_not_colorable_two`, `homPreimageFinset`,
  `fractionalClassCoverENNReal_le_of_hom`, `fractionalClassCoverNum_le_of_hom`,
  `not_fractionalClassCoverNum_le_of_infeasible`, `fractionalCliqueFreeCover_le_of_hom`:
  class-inclusion, scaling, and homomorphism monotonicity bounds.
- `maxCliqueFreeCard`, `div_maxCliqueFreeCard_le_fractionalCliqueFreeCover`,
  `fractionalCliqueFreeCover_eq_div_of_isVertexTransitive`, `fractionalCliqueFreeCover_top`,
  `fractionalCliqueFreeCover_le_div_of_colorable`,
  `fractionalCliqueFreeCover_le_div_of_colorable_le`: maximum clique-free induced subgraph sizes,
  vertex-transitive cover formula, complete-graph evaluations, and $n$-colorable bounds.

## Source correspondence

Corresponds to Sections 1, 2, and the first part of Section 3 of `Manuscript.tex`:
-  and :
  `exists_restricted_isFractionalColoring_eq_fractionalChromaticNumber`,
  `IsFractionalClassCover`, `fractionalClassCoverNum`, `exists_min_fractionalClassCover`,
  `fractionalCliqueFreeCover_one_eq_fractionalChromaticNumber`,
  `fractionalColorableCover_one_eq_fractionalChromaticNumber`.
- : `fractionalColorableCover_anti`, `mul_fractionalColorableCover_mono`,
  `cycleGraph_five_mem_cliqueFree_two_not_colorable_two`,
  `fractionalCliqueFreeCover_le_fractionalColorableCover`, `fractionalCliqueFreeCover_anti`.
-  and :
  `fractionalClassCoverENNReal_le_of_hom`, `fractionalClassCoverNum_le_of_hom`,
  `homPreimageFinset_mem_cliqueFree_of_hom`, `fractionalCliqueFreeCover_le_of_hom`.
- , , and
  : `maxCliqueFreeCard_one`, `maxCliqueFreeCard_cliqueNum`,
  `fractionalCliqueFreeCover_eq_div_of_isVertexTransitive`, `fractionalCliqueFreeCover_top`,
  `fractionalCliqueFreeCover_le_div_of_colorable`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2012_11052

/-! ### 1. Universe-Polymorphic Graph-Class Membership and Induced Class Subgraphs -/

section GraphClasses

/-- Universe-polymorphic membership of a simple graph `H` in a `Type`-level graph class `F`,
defined by existence of a graph isomorphism to a `Type`-level graph in `F`. -/
def InGraphClass (F : SimpleGraph.GraphClass) {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ (W₀ : Type) (H₀ : SimpleGraph W₀), Nonempty (H ≃g H₀) ∧ F H₀
theorem inGraphClass_def (F : SimpleGraph.GraphClass) {W : Type*} (H : SimpleGraph W) :
    InGraphClass F H ↔ ∃ (W₀ : Type) (H₀ : SimpleGraph W₀), Nonempty (H ≃g H₀) ∧ F H₀ := Iff.rfl

/-- `InGraphClass` is preserved along graph isomorphisms across arbitrary universes. -/
theorem InGraphClass.of_iso {F : SimpleGraph.GraphClass} {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) (h : InGraphClass F H₁) :
    InGraphClass F H₂ :=
  let ⟨W₀, H₀, ⟨e₀⟩, h₀⟩ := h; ⟨W₀, H₀, ⟨e.symm.trans e₀⟩, h₀⟩
theorem inGraphClass_iff_of_iso {F : SimpleGraph.GraphClass} {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    InGraphClass F H₁ ↔ InGraphClass F H₂ := ⟨InGraphClass.of_iso e, InGraphClass.of_iso e.symm⟩
@[simp, grind =] theorem inGraphClass_of_type {W : Type} {F : SimpleGraph.GraphClass}
    (hF : SimpleGraph.IsGraphClass F) (H : SimpleGraph W) : InGraphClass F H ↔ F H :=
  ⟨fun ⟨_, _, ⟨e⟩, h₀⟩ ↦ hF e.symm h₀, fun hH ↦ ⟨W, H, ⟨SimpleGraph.Iso.refl⟩, hH⟩⟩
theorem InGraphClass.mono {F₁ F₂ : SimpleGraph.GraphClass} (hsub : F₁.Subset F₂)
    {W : Type*} {H : SimpleGraph W} (h : InGraphClass F₁ H) : InGraphClass F₂ H :=
  let ⟨W₀, H₀, he, h₀⟩ := h; ⟨W₀, H₀, he, hsub H₀ h₀⟩

private noncomputable def isoComapEquivFin {W : Type*} [Finite W] (H : SimpleGraph W) :
    H ≃g H.comap (Finite.equivFin W).symm where
  toEquiv := Finite.equivFin W
  map_rel_iff' := by intro a b; simp

private lemma induce_finset_eq_bot_iff {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    G.induce (S : Set V) = ⊥ ↔ G.IsIndepSet (S : Set V) := by
  rw [SimpleGraph.eq_bot_iff_forall_not_adj]
  exact ⟨fun h x hx y hy _ hadj ↦ h ⟨x, hx⟩ ⟨y, hy⟩ hadj,
    fun h ⟨x, hx⟩ ⟨y, hy⟩ hadj ↦ h hx hy (G.ne_of_adj hadj) hadj⟩

/-- The graph class $\mathbb{I}$ of edgeless graphs (independent vertex sets). -/
def indepGraphClass : SimpleGraph.GraphClass := fun ⦃_⦄ H ↦ H = ⊥
theorem indepGraphClass_def : indepGraphClass = fun ⦃_⦄ H ↦ H = ⊥ := rfl
@[simp, grind =] theorem indepGraphClass_apply {W : Type} (H : SimpleGraph W) :
    indepGraphClass H ↔ H = ⊥ := Iff.rfl
theorem isGraphClass_indepGraphClass : SimpleGraph.IsGraphClass indepGraphClass := by
  intro V W G H e hG; rw [indepGraphClass_apply] at hG ⊢; subst hG
  rw [SimpleGraph.eq_bot_iff_forall_not_adj]
  intro u v hadj; have h := e.symm.map_rel_iff.mpr hadj; simp at h
@[simp, grind =] theorem inGraphClass_indepGraphClass_iff {W : Type*} [Finite W]
    (H : SimpleGraph W) : InGraphClass indepGraphClass H ↔ H = ⊥ := by
  refine ⟨?_, fun h ↦ h ▸ ⟨Fin (Nat.card W), ⊥,
    ⟨{ toEquiv := Finite.equivFin W, map_rel_iff' := by simp }⟩, rfl⟩⟩
  rintro ⟨W₀, H₀, ⟨e⟩, rfl⟩; rw [SimpleGraph.eq_bot_iff_forall_not_adj]
  intro u v hadj; have h := e.map_rel_iff.mpr hadj; simp at h
theorem inGraphClass_indepGraphClass_induce_iff {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    InGraphClass indepGraphClass (G.induce (S : Set V)) ↔ G.IsIndepSet (S : Set V) := by
  rw [inGraphClass_indepGraphClass_iff, induce_finset_eq_bot_iff]

/-- The graph class $\mathbb{K}_k$ of $(k + 1)$-clique-free simple graphs. -/
def cliqueFreeGraphClass (k : ℕ) : SimpleGraph.GraphClass := fun ⦃_⦄ H ↦ H.CliqueFree (k + 1)
theorem cliqueFreeGraphClass_def (k : ℕ) :
    cliqueFreeGraphClass k = fun ⦃_⦄ H ↦ H.CliqueFree (k + 1) := rfl
@[simp, grind =] theorem cliqueFreeGraphClass_apply (k : ℕ) {W : Type} (H : SimpleGraph W) :
    cliqueFreeGraphClass k H ↔ H.CliqueFree (k + 1) := Iff.rfl
theorem isGraphClass_cliqueFreeGraphClass (k : ℕ) :
    SimpleGraph.IsGraphClass (cliqueFreeGraphClass k) :=
  fun _ _ _ _ e hG ↦ hG.comap e.symm.toEmbedding.isContained
@[simp, grind =] theorem inGraphClass_cliqueFreeGraphClass_iff (k : ℕ) {W : Type*} [Finite W]
    (H : SimpleGraph W) : InGraphClass (cliqueFreeGraphClass k) H ↔ H.CliqueFree (k + 1) :=
  ⟨fun ⟨_, _, ⟨e⟩, h₀⟩ ↦ h₀.comap e.toEmbedding.isContained, fun hH ↦
    ⟨Fin (Nat.card W), H.comap (Finite.equivFin W).symm, ⟨isoComapEquivFin H⟩,
      hH.comap (isoComapEquivFin H).symm.toEmbedding.isContained⟩⟩
theorem inGraphClass_cliqueFreeGraphClass_induce_iff (k : ℕ) {V : Type*} (G : SimpleGraph V)
    (S : Finset V) :
    InGraphClass (cliqueFreeGraphClass k) (G.induce (S : Set V)) ↔
      G.CliqueFreeOn (S : Set V) (k + 1) := by
  rw [inGraphClass_cliqueFreeGraphClass_iff, SimpleGraph.cliqueFree_induce_iff]

/-- The graph class $\mathbb{C}_k$ of $k$-colorable simple graphs. -/
def colorableGraphClass (k : ℕ) : SimpleGraph.GraphClass := fun ⦃_⦄ H ↦ H.Colorable k
theorem colorableGraphClass_def (k : ℕ) : colorableGraphClass k = fun ⦃_⦄ H ↦ H.Colorable k := rfl
@[simp, grind =] theorem colorableGraphClass_apply (k : ℕ) {W : Type} (H : SimpleGraph W) :
    colorableGraphClass k H ↔ H.Colorable k := Iff.rfl
theorem isGraphClass_colorableGraphClass (k : ℕ) :
    SimpleGraph.IsGraphClass (colorableGraphClass k) :=
  fun _ _ _ _ e hG ↦ (SimpleGraph.colorable_congr e).mp hG
@[simp, grind =] theorem inGraphClass_colorableGraphClass_iff (k : ℕ) {W : Type*} [Finite W]
    (H : SimpleGraph W) : InGraphClass (colorableGraphClass k) H ↔ H.Colorable k :=
  ⟨fun ⟨_, _, ⟨e⟩, h₀⟩ ↦ (SimpleGraph.colorable_congr e).mpr h₀, fun hH ↦
    ⟨Fin (Nat.card W), H.comap (Finite.equivFin W).symm, ⟨isoComapEquivFin H⟩,
      (SimpleGraph.colorable_congr (isoComapEquivFin H)).mp hH⟩⟩
theorem inGraphClass_colorableGraphClass_induce_iff (k : ℕ) {V : Type*} (G : SimpleGraph V)
    (S : Finset V) :
    InGraphClass (colorableGraphClass k) (G.induce (S : Set V)) ↔
      (G.induce (S : Set V)).Colorable k :=
  inGraphClass_colorableGraphClass_iff k (G.induce (S : Set V))

/-- The finset $\mathbb{F}(G)$ of vertex subsets of `G` whose induced subgraphs belong to `F`. -/
noncomputable def classSubgraphs (F : SimpleGraph.GraphClass) {V : Type*} [Fintype V]
    (G : SimpleGraph V) : Finset (Finset V) :=
  (Set.toFinite {S : Finset V | InGraphClass F (G.induce (S : Set V))}).toFinset
theorem classSubgraphs_def (F : SimpleGraph.GraphClass) {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    classSubgraphs F G =
      (Set.toFinite {S : Finset V | InGraphClass F (G.induce (S : Set V))}).toFinset := rfl
@[simp, grind =] theorem mem_classSubgraphs_iff {F : SimpleGraph.GraphClass} {V : Type*}
    [Fintype V] {G : SimpleGraph V} {S : Finset V} :
    S ∈ classSubgraphs F G ↔ InGraphClass F (G.induce (S : Set V)) := by simp [classSubgraphs]

/-- The finset $\mathbb{F}(G, v)$ of induced `F`-subgraphs of `G` containing vertex `v`. -/
noncomputable def classSubgraphsContaining (F : SimpleGraph.GraphClass) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) : Finset (Finset V) :=
  (Set.toFinite {S : Finset V | InGraphClass F (G.induce (S : Set V)) ∧ v ∈ S}).toFinset
theorem classSubgraphsContaining_def (F : SimpleGraph.GraphClass) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) :
    classSubgraphsContaining F G v =
      (Set.toFinite {S : Finset V | InGraphClass F (G.induce (S : Set V)) ∧ v ∈ S}).toFinset := rfl
@[simp, grind =] theorem mem_classSubgraphsContaining_iff {F : SimpleGraph.GraphClass} {V : Type*}
    [Fintype V] {G : SimpleGraph V} {v : V} {S : Finset V} :
    S ∈ classSubgraphsContaining F G v ↔ InGraphClass F (G.induce (S : Set V)) ∧ v ∈ S := by
  simp [classSubgraphsContaining]
theorem mem_classSubgraphsContaining_iff_mem {F : SimpleGraph.GraphClass} {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v : V} {S : Finset V} :
    S ∈ classSubgraphsContaining F G v ↔ S ∈ classSubgraphs F G ∧ v ∈ S := by simp
theorem classSubgraphsContaining_subset_classSubgraphs (F : SimpleGraph.GraphClass)
    {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    classSubgraphsContaining F G v ⊆ classSubgraphs F G :=
  fun _ hS ↦ mem_classSubgraphs_iff.mpr (mem_classSubgraphsContaining_iff.mp hS).1
theorem empty_notMem_classSubgraphsContaining (F : SimpleGraph.GraphClass) {V : Type*}
    [Fintype V] (G : SimpleGraph V) (v : V) : ∅ ∉ classSubgraphsContaining F G v := by simp
theorem classSubgraphs_mono {F₁ F₂ : SimpleGraph.GraphClass} (hsub : F₁.Subset F₂)
    {V : Type*} [Fintype V] (G : SimpleGraph V) : classSubgraphs F₁ G ⊆ classSubgraphs F₂ G :=
  fun _ hS ↦ mem_classSubgraphs_iff.mpr ((mem_classSubgraphs_iff.mp hS).mono hsub)
theorem classSubgraphsContaining_mono {F₁ F₂ : SimpleGraph.GraphClass} (hsub : F₁.Subset F₂)
    {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    classSubgraphsContaining F₁ G v ⊆ classSubgraphsContaining F₂ G v :=
  fun _ hS ↦ mem_classSubgraphsContaining_iff.mpr
    ⟨(mem_classSubgraphsContaining_iff.mp hS).1.mono hsub,
      (mem_classSubgraphsContaining_iff.mp hS).2⟩

end GraphClasses

/-! ### 2. Fractional $\mathbb{F}$-Covers, Minimum Attainment, and Chromatic Coincidences -/

section FractionalCovers

variable {V : Type*} [Fintype V]

/-- Total weight assigned by `f` to induced `F`-subgraphs of `G` containing vertex `v`. -/
noncomputable def classVertexWeight (F : SimpleGraph.GraphClass) (G : SimpleGraph V)
    (f : Finset V → ℝ) (v : V) : ℝ := ∑ S ∈ classSubgraphsContaining F G v, f S
theorem classVertexWeight_def (F : SimpleGraph.GraphClass) (G : SimpleGraph V)
    (f : Finset V → ℝ) (v : V) :
    classVertexWeight F G f v = ∑ S ∈ classSubgraphsContaining F G v, f S := rfl

/-- Total weight of `f` summed over all induced `F`-subgraphs of `G`. -/
noncomputable def classCoverWeight (F : SimpleGraph.GraphClass) (G : SimpleGraph V)
    (f : Finset V → ℝ) : ℝ := ∑ S ∈ classSubgraphs F G, f S
theorem classCoverWeight_def (F : SimpleGraph.GraphClass) (G : SimpleGraph V)
    (f : Finset V → ℝ) : classCoverWeight F G f = ∑ S ∈ classSubgraphs F G, f S := rfl
theorem classVertexWeight_congr {F : SimpleGraph.GraphClass} {G : SimpleGraph V}
    {f₁ f₂ : Finset V → ℝ} (h : ∀ S ∈ classSubgraphs F G, S.Nonempty → f₁ S = f₂ S) (v : V) :
    classVertexWeight F G f₁ v = classVertexWeight F G f₂ v :=
  Finset.sum_congr rfl fun S hS ↦
    let ⟨hmem, hv⟩ := mem_classSubgraphsContaining_iff_mem.mp hS; h S hmem ⟨v, hv⟩
theorem classCoverWeight_congr {F : SimpleGraph.GraphClass} {G : SimpleGraph V}
    {f₁ f₂ : Finset V → ℝ} (h : ∀ S ∈ classSubgraphs F G, f₁ S = f₂ S) :
    classCoverWeight F G f₁ = classCoverWeight F G f₂ := Finset.sum_congr rfl h
theorem classVertexWeight_nonneg {F : SimpleGraph.GraphClass} {G : SimpleGraph V}
    {f : Finset V → ℝ} (hf : ∀ S ∈ classSubgraphs F G, 0 ≤ f S) (v : V) :
    0 ≤ classVertexWeight F G f v :=
  Finset.sum_nonneg fun S hS ↦ hf S (classSubgraphsContaining_subset_classSubgraphs F G v hS)
theorem classCoverWeight_nonneg {F : SimpleGraph.GraphClass} {G : SimpleGraph V}
    {f : Finset V → ℝ} (hf : ∀ S ∈ classSubgraphs F G, 0 ≤ f S) :
    0 ≤ classCoverWeight F G f := Finset.sum_nonneg hf
theorem classVertexWeight_le_classCoverWeight {F : SimpleGraph.GraphClass} {G : SimpleGraph V}
    {f : Finset V → ℝ} (hf : ∀ S ∈ classSubgraphs F G, 0 ≤ f S) (v : V) :
    classVertexWeight F G f v ≤ classCoverWeight F G f :=
  Finset.sum_le_sum_of_subset_of_nonneg (classSubgraphsContaining_subset_classSubgraphs F G v)
    fun S hS _ ↦ hf S hS
@[simp] theorem classVertexWeight_zero (F : SimpleGraph.GraphClass) (G : SimpleGraph V) (v : V) :
    classVertexWeight F G 0 v = 0 := by simp [classVertexWeight]
@[simp] theorem classCoverWeight_zero (F : SimpleGraph.GraphClass) (G : SimpleGraph V) :
    classCoverWeight F G 0 = 0 := by simp [classCoverWeight]

private lemma classVertexWeight_eq_sum_ite [DecidableEq V] (F : SimpleGraph.GraphClass)
    (G : SimpleGraph V) (f : Finset V → ℝ) (v : V) :
    classVertexWeight F G f v = ∑ S ∈ classSubgraphs F G, if v ∈ S then f S else 0 := by
  rw [classVertexWeight_def, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext S; simp [mem_classSubgraphs_iff]) fun _ _ ↦ rfl

private noncomputable def induceSingletonIso {W : Type*} (G : SimpleGraph W) (v : W) :
    G.induce (({v} : Finset W) : Set W) ≃g (⊤ : SimpleGraph (Fin 1)) where
  toEquiv :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ ⟨v, by simp⟩
      left_inv := fun ⟨w, hw⟩ ↦ Subtype.ext (by simpa using (Finset.mem_singleton.mp hw).symm)
      right_inv := fun i ↦ Subsingleton.elim _ i }
  map_rel_iff' := by
    intro ⟨a, ha⟩ ⟨b, hb⟩; simp [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]

theorem singleton_mem_classSubgraphs_of_singleton {F : SimpleGraph.GraphClass}
    (hF : F (⊤ : SimpleGraph (Fin 1))) (G : SimpleGraph V) (v : V) :
    ({v} : Finset V) ∈ classSubgraphs F G :=
  mem_classSubgraphs_iff.mpr ⟨Fin 1, ⊤, ⟨induceSingletonIso G v⟩, hF⟩

theorem classVertexWeight_singletonWeight {F : SimpleGraph.GraphClass}
    (hF : F (⊤ : SimpleGraph (Fin 1))) (G : SimpleGraph V) (v : V) :
    classVertexWeight F G SimpleGraph.singletonWeight v = 1 := by
  rw [classVertexWeight_def, Finset.sum_eq_single ({v} : Finset V)]
  · exact SimpleGraph.singletonWeight_singleton v
  · intro S hS hne
    have hv : v ∈ S := (mem_classSubgraphsContaining_iff.mp hS).2
    have hcard : S.card ≠ 1 := fun hc ↦ by
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hc
      exact hne (by rw [Finset.mem_singleton.mp hv])
    rw [SimpleGraph.singletonWeight_def]; simp [hcard]
  · intro hnot
    exact False.elim (hnot (mem_classSubgraphsContaining_iff_mem.mpr
      ⟨singleton_mem_classSubgraphs_of_singleton hF G v, by simp⟩))

/-- A fractional `F`-cover of `G` assigns a weight in `[0, 1]` to every induced `F`-subgraph of `G`
such that every vertex receives weight at least `1`. -/
def IsFractionalClassCover (F : SimpleGraph.GraphClass) (G : SimpleGraph V)
    (f : Finset V → ℝ) : Prop :=
  (∀ S ∈ classSubgraphs F G, f S ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ v : V, 1 ≤ classVertexWeight F G f v
theorem isFractionalClassCover_def (F : SimpleGraph.GraphClass) (G : SimpleGraph V)
    (f : Finset V → ℝ) :
    IsFractionalClassCover F G f ↔
      (∀ S ∈ classSubgraphs F G, f S ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ v : V, 1 ≤ classVertexWeight F G f v := Iff.rfl
theorem IsFractionalClassCover.mem_Icc {F : SimpleGraph.GraphClass} {G : SimpleGraph V}
    {f : Finset V → ℝ} (hf : IsFractionalClassCover F G f) {S : Finset V}
    (hS : S ∈ classSubgraphs F G) : f S ∈ Set.Icc (0 : ℝ) 1 := hf.1 S hS
theorem IsFractionalClassCover.nonneg {F : SimpleGraph.GraphClass} {G : SimpleGraph V}
    {f : Finset V → ℝ} (hf : IsFractionalClassCover F G f) {S : Finset V}
    (hS : S ∈ classSubgraphs F G) : 0 ≤ f S := (hf.mem_Icc hS).1
theorem IsFractionalClassCover.le_one {F : SimpleGraph.GraphClass} {G : SimpleGraph V}
    {f : Finset V → ℝ} (hf : IsFractionalClassCover F G f) {S : Finset V}
    (hS : S ∈ classSubgraphs F G) : f S ≤ 1 := (hf.mem_Icc hS).2
theorem IsFractionalClassCover.one_le_vertexWeight {F : SimpleGraph.GraphClass}
    {G : SimpleGraph V} {f : Finset V → ℝ} (hf : IsFractionalClassCover F G f) (v : V) :
    1 ≤ classVertexWeight F G f v := hf.2 v
theorem IsFractionalClassCover.weight_nonneg {F : SimpleGraph.GraphClass} {G : SimpleGraph V}
    {f : Finset V → ℝ} (hf : IsFractionalClassCover F G f) :
    0 ≤ classCoverWeight F G f := classCoverWeight_nonneg fun _ hS ↦ hf.nonneg hS
private lemma isFractionalClassCover_min_one {F : SimpleGraph.GraphClass} {G : SimpleGraph V}
    {raw : Finset V → ℝ} (h0 : ∀ S ∈ classSubgraphs F G, 0 ≤ raw S)
    (hv : ∀ v : V, 1 ≤ classVertexWeight F G raw v) :
    IsFractionalClassCover F G (fun S ↦ min 1 (raw S)) ∧
      classCoverWeight F G (fun S ↦ min 1 (raw S)) ≤ classCoverWeight F G raw := by
  refine ⟨⟨fun S hS ↦ ⟨le_min zero_le_one (h0 S hS), min_le_left 1 (raw S)⟩, fun v ↦ ?_⟩,
    Finset.sum_le_sum fun S _ ↦ min_le_right 1 (raw S)⟩
  by_cases hex : ∃ S ∈ classSubgraphsContaining F G v, 1 ≤ raw S
  · obtain ⟨S₀, hS₀, h1⟩ := hex
    exact (min_eq_left h1).symm.trans_le <| Finset.single_le_sum
      (fun S hS ↦ le_min zero_le_one
        (h0 S (classSubgraphsContaining_subset_classSubgraphs F G v hS))) hS₀
  · push Not at hex
    have heq : classVertexWeight F G (fun S ↦ min 1 (raw S)) v = classVertexWeight F G raw v :=
      Finset.sum_congr rfl fun S hS ↦ min_eq_right (hex S hS).le
    exact heq ▸ hv v
theorem isFractionalClassCover_singletonWeight {F : SimpleGraph.GraphClass}
    (hF : F (⊤ : SimpleGraph (Fin 1))) (G : SimpleGraph V) :
    IsFractionalClassCover F G SimpleGraph.singletonWeight :=
  ⟨fun S _ ↦ ⟨SimpleGraph.singletonWeight_nonneg S, by
      rw [SimpleGraph.singletonWeight_def]; split_ifs <;> norm_num⟩,
    fun v ↦ (classVertexWeight_singletonWeight hF G v).ge⟩
theorem exists_isFractionalClassCover_of_singleton {F : SimpleGraph.GraphClass}
    (hF : F (⊤ : SimpleGraph (Fin 1))) (G : SimpleGraph V) :
    ∃ f, IsFractionalClassCover F G f :=
  ⟨SimpleGraph.singletonWeight, isFractionalClassCover_singletonWeight hF G⟩
theorem isFractionalClassCover_zero_of_isEmpty [IsEmpty V] (F : SimpleGraph.GraphClass)
    (G : SimpleGraph V) : IsFractionalClassCover F G 0 :=
  ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun v ↦ isEmptyElim v⟩

/-- Extended-real fractional `F`-cover number of `G`, valued in `ℝ≥0∞`. -/
noncomputable def fractionalClassCoverENNReal (F : SimpleGraph.GraphClass)
    (G : SimpleGraph V) : ℝ≥0∞ :=
  sInf ((fun f ↦ ENNReal.ofReal (classCoverWeight F G f)) '' {f | IsFractionalClassCover F G f})
theorem fractionalClassCoverENNReal_def (F : SimpleGraph.GraphClass) (G : SimpleGraph V) :
    fractionalClassCoverENNReal F G =
      sInf ((fun f ↦ ENNReal.ofReal (classCoverWeight F G f)) ''
        {f | IsFractionalClassCover F G f}) := rfl

/-- Real fractional `F`-cover number $\mathbb{F}\text{-cover}_f(G)$ of `G`. -/
noncomputable def fractionalClassCoverNum (F : SimpleGraph.GraphClass) (G : SimpleGraph V) : ℝ :=
  sInf {w : ℝ | ∃ f, IsFractionalClassCover F G f ∧ classCoverWeight F G f = w}
theorem fractionalClassCoverNum_def (F : SimpleGraph.GraphClass) (G : SimpleGraph V) :
    fractionalClassCoverNum F G =
      sInf {w : ℝ | ∃ f, IsFractionalClassCover F G f ∧ classCoverWeight F G f = w} := rfl
theorem fractionalClassCoverNum_le_weight {F : SimpleGraph.GraphClass} {G : SimpleGraph V}
    {f : Finset V → ℝ} (hf : IsFractionalClassCover F G f) :
    fractionalClassCoverNum F G ≤ classCoverWeight F G f :=
  csInf_le ⟨0, fun _ ⟨_, hf', h⟩ ↦ h ▸ hf'.weight_nonneg⟩ ⟨f, hf, rfl⟩
theorem le_fractionalClassCoverNum_of_forall {F : SimpleGraph.GraphClass} {G : SimpleGraph V}
    (hcov : ∃ f, IsFractionalClassCover F G f) {c : ℝ}
    (h : ∀ f : Finset V → ℝ, IsFractionalClassCover F G f → c ≤ classCoverWeight F G f) :
    c ≤ fractionalClassCoverNum F G :=
  let ⟨f₀, hf₀⟩ := hcov
  le_csInf ⟨classCoverWeight F G f₀, f₀, hf₀, rfl⟩ fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ h f hf

private lemma fractionalClassCoverNum_eq_zero_of_not_exists {F : SimpleGraph.GraphClass}
    {G : SimpleGraph V} (h : ¬ ∃ f, IsFractionalClassCover F G f) :
    fractionalClassCoverNum F G = 0 := by
  have hem : {w : ℝ | ∃ f, IsFractionalClassCover F G f ∧ classCoverWeight F G f = w} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨f, hf, _⟩ ↦ h ⟨f, hf⟩
  rw [fractionalClassCoverNum_def, hem, Real.sInf_empty]

theorem fractionalClassCoverNum_nonneg (F : SimpleGraph.GraphClass) (G : SimpleGraph V) :
    0 ≤ fractionalClassCoverNum F G :=
  Real.sInf_nonneg fun _ ⟨_, hf, h⟩ ↦ h ▸ hf.weight_nonneg
@[simp] theorem fractionalClassCoverNum_of_isEmpty [IsEmpty V] (F : SimpleGraph.GraphClass)
    (G : SimpleGraph V) : fractionalClassCoverNum F G = 0 :=
  le_antisymm
    ((fractionalClassCoverNum_le_weight (isFractionalClassCover_zero_of_isEmpty F G)).trans_eq
      (classCoverWeight_zero F G))
    (fractionalClassCoverNum_nonneg F G)

private lemma continuous_sum_pi {α : Type*} (s : Finset α)
    (g : α → (α → ℝ) → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x : α → ℝ ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hEq : (fun x : α → ℝ ↦ ∑ i ∈ insert a s, g i x) =
        fun x ↦ g a x + ∑ i ∈ s, g i x := by ext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Attainment of the minimum in `fractionalClassCoverNum F G` via compactness of
`[0, 1]^(classSubgraphs F G)` whenever a fractional `F`-cover exists. -/
theorem exists_min_fractionalClassCover {F : SimpleGraph.GraphClass} {G : SimpleGraph V}
    (hcov : ∃ f, IsFractionalClassCover F G f) :
    ∃ f : Finset V → ℝ, IsFractionalClassCover F G f ∧ f ∅ = 0 ∧
      (∀ S ∉ classSubgraphs F G, f S = 0) ∧
      classCoverWeight F G f = fractionalClassCoverNum F G := by
  classical
  let ℐ := classSubgraphs F G
  let K : Set (ℐ → ℝ) :=
    (Set.univ.pi fun _ : ℐ ↦ Set.Icc (0 : ℝ) 1) ∩
      ⋂ v : V, {x : ℐ → ℝ | 1 ≤ ∑ i : ℐ, if v ∈ i.1 then x i else 0}
  have hK_compact : IsCompact K := by
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right (isClosed_iInter fun v ↦ ?_)
    refine isClosed_le continuous_const
      (continuous_sum_pi Finset.univ (fun (i : ℐ) x ↦ if v ∈ i.1 then x i else 0) fun i _ ↦ ?_)
    by_cases hv : v ∈ i.1 <;> simp only [hv, ↓reduceIte]
    · exact continuous_apply i
    · exact continuous_const
  have hvw_coe (g : Finset V → ℝ) (v : V) :
      classVertexWeight F G g v = ∑ i : ℐ, if v ∈ i.1 then g i.1 else 0 := by
    rw [classVertexWeight_eq_sum_ite, ← Finset.sum_coe_sort ℐ]
  have hmem_K {g : Finset V → ℝ} (hg : IsFractionalClassCover F G g) :
      (fun i : ℐ ↦ g i.1) ∈ K :=
    ⟨fun i _ ↦ hg.mem_Icc i.2, Set.mem_iInter.mpr fun v ↦ by
      change 1 ≤ ∑ i : ℐ, if v ∈ i.1 then g i.1 else 0
      rw [← hvw_coe g v]; exact hg.one_le_vertexWeight v⟩
  obtain ⟨f₀, hf₀⟩ := hcov
  have hobj_cont : Continuous (fun x : ℐ → ℝ ↦ ∑ i : ℐ, x i) :=
    continuous_sum_pi Finset.univ (fun (i : ℐ) x ↦ x i) fun i _ ↦ continuous_apply i
  obtain ⟨xmin, hxmin_mem, hxmin_min⟩ :=
    hK_compact.exists_isMinOn ⟨_, hmem_K hf₀⟩ hobj_cont.continuousOn
  let f : Finset V → ℝ := fun S ↦ if hS : S ∈ ℐ ∧ S ≠ ∅ then xmin ⟨S, hS.1⟩ else 0
  have hf_Icc : ∀ S ∈ ℐ, f S ∈ Set.Icc (0 : ℝ) 1 := fun S hS ↦ by
    by_cases hne : S ≠ ∅
    · simpa [f, hS, hne] using hxmin_mem.1 ⟨S, hS⟩ (Set.mem_univ _)
    · simp [f, hne, zero_le_one]
  have hf_vw : ∀ v : V, 1 ≤ classVertexWeight F G f v := fun v ↦ by
    rw [hvw_coe]
    refine (Set.mem_iInter.mp hxmin_mem.2 v).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    split_ifs with hv
    · simp [f, i.2, Finset.Nonempty.ne_empty ⟨v, hv⟩]
    · rfl
  have hf_cov : IsFractionalClassCover F G f := ⟨hf_Icc, hf_vw⟩
  have hf_le_xmin : classCoverWeight F G f ≤ ∑ i : ℐ, xmin i := by
    rw [classCoverWeight_def, ← Finset.sum_coe_sort ℐ]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hne : i.1 ≠ ∅
    · simp [f, i.2, hne]
    · simp only [f, i.2, hne, and_false, ↓reduceDIte]
      exact (hxmin_mem.1 i (Set.mem_univ _)).1
  have hf_out : ∀ S ∉ ℐ, f S = 0 := fun S hS ↦ by
    dsimp [f]
    split_ifs with h
    · exact False.elim (hS h.1)
    · rfl
  refine ⟨f, hf_cov, by simp [f], hf_out, le_antisymm ?_
    (fractionalClassCoverNum_le_weight hf_cov)⟩
  refine le_fractionalClassCoverNum_of_forall ⟨f, hf_cov⟩ fun g hg ↦ ?_
  have hmin_le : ∑ i : ℐ, xmin i ≤ ∑ i : ℐ, g i.1 := hxmin_min (hmem_K hg)
  rw [Finset.sum_coe_sort ℐ] at hmin_le
  exact hf_le_xmin.trans hmin_le

/-- Whenever a fractional `F`-cover exists, `fractionalClassCoverENNReal F G` equals
`ENNReal.ofReal (fractionalClassCoverNum F G)`. -/
theorem fractionalClassCoverENNReal_eq_ofReal {F : SimpleGraph.GraphClass} {G : SimpleGraph V}
    (hcov : ∃ f, IsFractionalClassCover F G f) :
    fractionalClassCoverENNReal F G = ENNReal.ofReal (fractionalClassCoverNum F G) := by
  obtain ⟨f, hf, _, _, hfeq⟩ := exists_min_fractionalClassCover hcov
  refine le_antisymm (hfeq ▸ sInf_le (Set.mem_image_of_mem _ hf)) (le_sInf ?_)
  rintro _ ⟨g, hg, rfl⟩
  exact ENNReal.ofReal_le_ofReal (fractionalClassCoverNum_le_weight hg)

/-- Restricting fractional `F`-covers to satisfy `f ∅ = 0` leaves `fractionalClassCoverNum F G`
unchanged. -/
theorem fractionalClassCoverNum_eq_sInf_empty_eq_zero (F : SimpleGraph.GraphClass)
    (G : SimpleGraph V) :
    fractionalClassCoverNum F G =
      sInf {w : ℝ | ∃ f, IsFractionalClassCover F G f ∧ f ∅ = 0 ∧ classCoverWeight F G f = w} := by
  by_cases hcov : ∃ f, IsFractionalClassCover F G f
  · obtain ⟨f₀, hf₀, hf₀_empty, _, hf₀_eq⟩ := exists_min_fractionalClassCover hcov
    exact le_antisymm
      (le_csInf ⟨_, f₀, hf₀, hf₀_empty, hf₀_eq⟩ fun _ ⟨_, hf, _, h⟩ ↦
        h ▸ fractionalClassCoverNum_le_weight hf)
      (hf₀_eq ▸ csInf_le ⟨0, fun _ ⟨_, hf, _, h⟩ ↦ h ▸ hf.weight_nonneg⟩ ⟨f₀, hf₀, hf₀_empty, rfl⟩)
  · have h2 : {w : ℝ | ∃ f, IsFractionalClassCover F G f ∧ f ∅ = 0 ∧
        classCoverWeight F G f = w} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨f, hf, _, _⟩ ↦ hcov ⟨f, hf⟩
    rw [fractionalClassCoverNum_eq_zero_of_not_exists hcov, h2, Real.sInf_empty]

/-- The finset of nonempty vertex subsets of `G` whose induced subgraphs belong to `F`. -/
noncomputable def nonemptyClassSubgraphs (F : SimpleGraph.GraphClass) (G : SimpleGraph V) :
    Finset (Finset V) :=
  (Set.toFinite {S : Finset V | InGraphClass F (G.induce (S : Set V)) ∧ S.Nonempty}).toFinset

/-- Membership characterization for `nonemptyClassSubgraphs F G`. -/
@[simp, grind =] theorem mem_nonemptyClassSubgraphs_iff {F : SimpleGraph.GraphClass}
    {G : SimpleGraph V} {S : Finset V} :
    S ∈ nonemptyClassSubgraphs F G ↔
      InGraphClass F (G.induce (S : Set V)) ∧ S.Nonempty := by simp [nonemptyClassSubgraphs]

/-- Restricting `classSubgraphs F G` to nonempty subsets leaves `fractionalClassCoverNum F G`
unchanged. -/
theorem fractionalClassCoverNum_eq_sInf_nonemptyClassSubgraphs (F : SimpleGraph.GraphClass)
    (G : SimpleGraph V) :
    fractionalClassCoverNum F G =
      sInf {w : ℝ | ∃ f : Finset V → ℝ,
        (∀ S ∈ nonemptyClassSubgraphs F G, f S ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ v : V, 1 ≤ classVertexWeight F G f v) ∧
        (∑ S ∈ nonemptyClassSubgraphs F G, f S) = w} := by
  classical
  have hsub : nonemptyClassSubgraphs F G ⊆ classSubgraphs F G := fun S hS ↦
    mem_classSubgraphs_iff.mpr (mem_nonemptyClassSubgraphs_iff.mp hS).1
  have hem_of_not {S : Finset V} (hS : S ∈ classSubgraphs F G)
      (hnot : S ∉ nonemptyClassSubgraphs F G) : S = ∅ := by
    by_contra hne
    exact hnot (mem_nonemptyClassSubgraphs_iff.mpr
      ⟨mem_classSubgraphs_iff.mp hS, Finset.nonempty_iff_ne_empty.mpr hne⟩)
  rw [fractionalClassCoverNum_eq_sInf_empty_eq_zero]
  congr 1; ext w; constructor
  · rintro ⟨f, hf, hf0, rfl⟩
    refine ⟨f, fun S hS ↦ hf.mem_Icc (hsub hS), hf.one_le_vertexWeight, ?_⟩
    exact Finset.sum_subset hsub fun S hS hnot ↦ by rw [hem_of_not hS hnot, hf0]
  · rintro ⟨f, hf_Icc, hf_vw, rfl⟩
    let g : Finset V → ℝ := fun S ↦ if S = ∅ then 0 else f S
    have hg_Icc : ∀ S ∈ classSubgraphs F G, g S ∈ Set.Icc (0 : ℝ) 1 := fun S hS ↦ by
      by_cases h0 : S = ∅
      · simp [g, h0, zero_le_one]
      · simpa [g, h0] using hf_Icc S (mem_nonemptyClassSubgraphs_iff.mpr
          ⟨mem_classSubgraphs_iff.mp hS, Finset.nonempty_iff_ne_empty.mpr h0⟩)
    have hg_vw : ∀ v : V, 1 ≤ classVertexWeight F G g v := fun v ↦
      (classVertexWeight_congr (f₁ := f) (f₂ := g)
        (fun S _ hne ↦ by simp [g, hne.ne_empty]) v) ▸ hf_vw v
    refine ⟨g, ⟨hg_Icc, hg_vw⟩, by simp [g], ?_⟩
    rw [classCoverWeight_def, ← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun S hS ↦ by
        simp [g, (mem_nonemptyClassSubgraphs_iff.mp hS).2.ne_empty]
    · intro S hS hnot; simp [g, hem_of_not hS hnot]

/-- Fractional $(k + 1)$-clique-free cover number $\mathbb{K}_k\text{-cover}_f(G)$ of `G`. -/
noncomputable def fractionalCliqueFreeCover (k : ℕ) (G : SimpleGraph V) : ℝ :=
  fractionalClassCoverNum (cliqueFreeGraphClass k) G
theorem fractionalCliqueFreeCover_def (k : ℕ) (G : SimpleGraph V) :
    fractionalCliqueFreeCover k G = fractionalClassCoverNum (cliqueFreeGraphClass k) G := rfl
theorem cliqueFreeGraphClass_top_fin_one {k : ℕ} (hk : 1 ≤ k) :
    cliqueFreeGraphClass k (⊤ : SimpleGraph (Fin 1)) :=
  SimpleGraph.cliqueFree_of_card_lt (by simp; omega)
theorem exists_isFractionalClassCover_cliqueFree (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    ∃ f, IsFractionalClassCover (cliqueFreeGraphClass k) G f :=
  exists_isFractionalClassCover_of_singleton (cliqueFreeGraphClass_top_fin_one hk) G
theorem exists_min_fractionalCliqueFreeCover (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    ∃ f : Finset V → ℝ, IsFractionalClassCover (cliqueFreeGraphClass k) G f ∧ f ∅ = 0 ∧
      (∀ S ∉ classSubgraphs (cliqueFreeGraphClass k) G, f S = 0) ∧
      classCoverWeight (cliqueFreeGraphClass k) G f = fractionalCliqueFreeCover k G :=
  exists_min_fractionalClassCover (exists_isFractionalClassCover_cliqueFree G hk)
theorem fractionalCliqueFreeCover_le_weight {k : ℕ} {G : SimpleGraph V} {f : Finset V → ℝ}
    (hf : IsFractionalClassCover (cliqueFreeGraphClass k) G f) :
    fractionalCliqueFreeCover k G ≤ classCoverWeight (cliqueFreeGraphClass k) G f :=
  fractionalClassCoverNum_le_weight hf
theorem le_fractionalCliqueFreeCover_of_forall {k : ℕ} {G : SimpleGraph V} (hk : 1 ≤ k) {c : ℝ}
    (h : ∀ f : Finset V → ℝ, IsFractionalClassCover (cliqueFreeGraphClass k) G f →
      c ≤ classCoverWeight (cliqueFreeGraphClass k) G f) :
    c ≤ fractionalCliqueFreeCover k G :=
  le_fractionalClassCoverNum_of_forall (exists_isFractionalClassCover_cliqueFree G hk) h
theorem fractionalCliqueFreeCover_nonneg (k : ℕ) (G : SimpleGraph V) :
    0 ≤ fractionalCliqueFreeCover k G := fractionalClassCoverNum_nonneg (cliqueFreeGraphClass k) G
@[simp] theorem fractionalCliqueFreeCover_of_isEmpty [IsEmpty V] (k : ℕ) (G : SimpleGraph V) :
    fractionalCliqueFreeCover k G = 0 := fractionalClassCoverNum_of_isEmpty _ G

/-- Fractional $k$-colorable cover number $\mathbb{C}_k\text{-cover}_f(G)$ of `G`. -/
noncomputable def fractionalColorableCover (k : ℕ) (G : SimpleGraph V) : ℝ :=
  fractionalClassCoverNum (colorableGraphClass k) G
theorem fractionalColorableCover_def (k : ℕ) (G : SimpleGraph V) :
    fractionalColorableCover k G = fractionalClassCoverNum (colorableGraphClass k) G := rfl
theorem colorableGraphClass_top_fin_one {k : ℕ} (hk : 1 ≤ k) :
    colorableGraphClass k (⊤ : SimpleGraph (Fin 1)) :=
  ((⊤ : SimpleGraph (Fin 1)).colorable_of_fintype).mono (by simpa using hk)
theorem exists_isFractionalClassCover_colorable (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    ∃ f, IsFractionalClassCover (colorableGraphClass k) G f :=
  exists_isFractionalClassCover_of_singleton (colorableGraphClass_top_fin_one hk) G
theorem exists_min_fractionalColorableCover (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    ∃ f : Finset V → ℝ, IsFractionalClassCover (colorableGraphClass k) G f ∧ f ∅ = 0 ∧
      (∀ S ∉ classSubgraphs (colorableGraphClass k) G, f S = 0) ∧
      classCoverWeight (colorableGraphClass k) G f = fractionalColorableCover k G :=
  exists_min_fractionalClassCover (exists_isFractionalClassCover_colorable G hk)
theorem fractionalColorableCover_le_weight {k : ℕ} {G : SimpleGraph V} {f : Finset V → ℝ}
    (hf : IsFractionalClassCover (colorableGraphClass k) G f) :
    fractionalColorableCover k G ≤ classCoverWeight (colorableGraphClass k) G f :=
  fractionalClassCoverNum_le_weight hf
theorem le_fractionalColorableCover_of_forall {k : ℕ} {G : SimpleGraph V} (hk : 1 ≤ k) {c : ℝ}
    (h : ∀ f : Finset V → ℝ, IsFractionalClassCover (colorableGraphClass k) G f →
      c ≤ classCoverWeight (colorableGraphClass k) G f) :
    c ≤ fractionalColorableCover k G :=
  le_fractionalClassCoverNum_of_forall (exists_isFractionalClassCover_colorable G hk) h
theorem fractionalColorableCover_nonneg (k : ℕ) (G : SimpleGraph V) :
    0 ≤ fractionalColorableCover k G := fractionalClassCoverNum_nonneg (colorableGraphClass k) G
@[simp] theorem fractionalColorableCover_of_isEmpty [IsEmpty V] (k : ℕ) (G : SimpleGraph V) :
    fractionalColorableCover k G = 0 := fractionalClassCoverNum_of_isEmpty _ G

/-- `classSubgraphs indepGraphClass G` coincides with `G.indepSets`. -/
theorem classSubgraphs_indep_eq_indepSets (G : SimpleGraph V) :
    classSubgraphs indepGraphClass G = G.indepSets := by
  ext S; rw [mem_classSubgraphs_iff, inGraphClass_indepGraphClass_induce_iff, G.mem_indepSets_iff]

/-- `classSubgraphs (cliqueFreeGraphClass 1) G` coincides with `G.indepSets`. -/
theorem classSubgraphs_cliqueFree_one_eq_indepSets (G : SimpleGraph V) :
    classSubgraphs (cliqueFreeGraphClass 1) G = G.indepSets := by
  ext S
  rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_iff, SimpleGraph.cliqueFree_two,
    induce_finset_eq_bot_iff, G.mem_indepSets_iff]

/-- `classSubgraphs (colorableGraphClass 1) G` coincides with `G.indepSets`. -/
theorem classSubgraphs_colorable_one_eq_indepSets (G : SimpleGraph V) :
    classSubgraphs (colorableGraphClass 1) G = G.indepSets := by
  ext S
  rw [mem_classSubgraphs_iff, inGraphClass_colorableGraphClass_iff, SimpleGraph.colorable_one_iff,
    induce_finset_eq_bot_iff, G.mem_indepSets_iff]

private lemma fractionalClassCoverNum_congr_classSubgraphs {F₁ F₂ : SimpleGraph.GraphClass}
    {G : SimpleGraph V} (h : classSubgraphs F₁ G = classSubgraphs F₂ G) :
    fractionalClassCoverNum F₁ G = fractionalClassCoverNum F₂ G := by
  have hcont (v : V) : classSubgraphsContaining F₁ G v = classSubgraphsContaining F₂ G v := by
    ext S; simp only [mem_classSubgraphsContaining_iff_mem, h]
  have hvw (f : Finset V → ℝ) (v : V) :
      classVertexWeight F₁ G f v = classVertexWeight F₂ G f v := by
    simp [classVertexWeight_def, hcont v]
  have hcw (f : Finset V → ℝ) : classCoverWeight F₁ G f = classCoverWeight F₂ G f := by
    simp [classCoverWeight_def, h]
  have hcov (f : Finset V → ℝ) : IsFractionalClassCover F₁ G f ↔ IsFractionalClassCover F₂ G f := by
    simp [isFractionalClassCover_def, h, hvw]
  simp [fractionalClassCoverNum_def, hcov, hcw]

private lemma classVertexWeight_indep_eq_vertexWeight (G : SimpleGraph V) (f : Finset V → ℝ)
    (v : V) : classVertexWeight indepGraphClass G f v = G.vertexWeight f v := by
  rw [classVertexWeight_def, SimpleGraph.vertexWeight_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  rw [mem_classSubgraphsContaining_iff_mem, classSubgraphs_indep_eq_indepSets, G.mem_indepSets_iff]
  simp

/-- The fractional `indepGraphClass`-cover number equals `G.fractionalChromaticNumber`. -/
theorem fractionalClassCoverNum_indep_eq_fractionalChromaticNumber (G : SimpleGraph V) :
    fractionalClassCoverNum indepGraphClass G = G.fractionalChromaticNumber := by
  have hcw (f : Finset V → ℝ) : classCoverWeight indepGraphClass G f = G.totalWeight f := by
    rw [classCoverWeight_def, SimpleGraph.totalWeight_def, classSubgraphs_indep_eq_indepSets]
  refine le_antisymm ?_ ?_
  · obtain ⟨γ, hγ, hγ_eq⟩ := G.exists_isFractionalColoring_eq_fractionalChromaticNumber
    obtain ⟨hf_cov, hf_le⟩ := isFractionalClassCover_min_one (F := indepGraphClass) (G := G)
      (fun S hS ↦ hγ.nonneg (classSubgraphs_indep_eq_indepSets G ▸ hS))
      (fun v ↦ (classVertexWeight_indep_eq_vertexWeight G γ v).symm ▸ hγ.one_le_vertexWeight v)
    exact (fractionalClassCoverNum_le_weight hf_cov).trans (hf_le.trans_eq ((hcw γ).trans hγ_eq))
  · refine le_fractionalClassCoverNum_of_forall
      (exists_isFractionalClassCover_of_singleton
        (Subsingleton.elim (⊤ : SimpleGraph (Fin 1)) ⊥) G) fun f hf ↦ ?_
    exact (hcw f).symm ▸ SimpleGraph.fractionalChromaticNumber_le_totalWeight
      ⟨fun S hS ↦ hf.nonneg (classSubgraphs_indep_eq_indepSets G ▸ hS),
        fun v ↦ classVertexWeight_indep_eq_vertexWeight G f v ▸ hf.one_le_vertexWeight v⟩

/-- Every finite graph admits an optimal fractional coloring attaining `G.fractionalChromaticNumber`
that vanishes on `∅` and takes values in `[0, 1]` on all independent sets. -/
theorem exists_restricted_isFractionalColoring_eq_fractionalChromaticNumber
    (G : SimpleGraph V) :
    ∃ f : Finset V → ℝ, G.IsFractionalColoring f ∧ f ∅ = 0 ∧
      (∀ S ∈ G.indepSets, f S ∈ Set.Icc (0 : ℝ) 1) ∧
      G.totalWeight f = G.fractionalChromaticNumber := by
  obtain ⟨f, hf, hf0, _, hfeq⟩ := exists_min_fractionalClassCover
    (exists_isFractionalClassCover_of_singleton
      (F := indepGraphClass) (Subsingleton.elim (⊤ : SimpleGraph (Fin 1)) ⊥) G)
  have hcw : G.totalWeight f = classCoverWeight indepGraphClass G f := by
    rw [classCoverWeight_def, SimpleGraph.totalWeight_def, classSubgraphs_indep_eq_indepSets]
  exact ⟨f, ⟨fun S hS ↦ hf.nonneg (classSubgraphs_indep_eq_indepSets G ▸ hS),
      fun v ↦ classVertexWeight_indep_eq_vertexWeight G f v ▸ hf.one_le_vertexWeight v⟩, hf0,
    fun S hS ↦ hf.mem_Icc (classSubgraphs_indep_eq_indepSets G ▸ hS),
    hcw.trans (hfeq.trans (fractionalClassCoverNum_indep_eq_fractionalChromaticNumber G))⟩

/-- Restricting fractional colorings to `f ∅ = 0` and `f S ∈ [0, 1]` leaves
`G.fractionalChromaticNumber` unchanged. -/
theorem fractionalChromaticNumber_eq_sInf_Icc (G : SimpleGraph V) :
    G.fractionalChromaticNumber =
      sInf {w : ℝ | ∃ f : Finset V → ℝ, G.IsFractionalColoring f ∧ f ∅ = 0 ∧
        (∀ S ∈ G.indepSets, f S ∈ Set.Icc (0 : ℝ) 1) ∧ G.totalWeight f = w} := by
  obtain ⟨f₀, hf₀, hf₀_empty, hf₀_Icc, hf₀_eq⟩ :=
    exists_restricted_isFractionalColoring_eq_fractionalChromaticNumber G
  exact le_antisymm
    (le_csInf ⟨_, f₀, hf₀, hf₀_empty, hf₀_Icc, hf₀_eq⟩ fun _ ⟨_, hf, _, _, h⟩ ↦
      h ▸ SimpleGraph.fractionalChromaticNumber_le_totalWeight hf)
    (hf₀_eq ▸ csInf_le ⟨0, fun _ ⟨_, hf, _, _, h⟩ ↦ h ▸ hf.totalWeight_nonneg⟩
      ⟨f₀, hf₀, hf₀_empty, hf₀_Icc, rfl⟩)

/-- The fractional $2$-clique-free cover number equals `G.fractionalChromaticNumber`. -/
theorem fractionalCliqueFreeCover_one_eq_fractionalChromaticNumber (G : SimpleGraph V) :
    fractionalCliqueFreeCover 1 G = G.fractionalChromaticNumber := by
  rw [fractionalCliqueFreeCover_def,
    fractionalClassCoverNum_congr_classSubgraphs
      ((classSubgraphs_cliqueFree_one_eq_indepSets G).trans
        (classSubgraphs_indep_eq_indepSets G).symm),
    fractionalClassCoverNum_indep_eq_fractionalChromaticNumber]

/-- The fractional $1$-colorable cover number equals `G.fractionalChromaticNumber`. -/
theorem fractionalColorableCover_one_eq_fractionalChromaticNumber (G : SimpleGraph V) :
    fractionalColorableCover 1 G = G.fractionalChromaticNumber := by
  rw [fractionalColorableCover_def,
    fractionalClassCoverNum_congr_classSubgraphs
      ((classSubgraphs_colorable_one_eq_indepSets G).trans
        (classSubgraphs_indep_eq_indepSets G).symm),
    fractionalClassCoverNum_indep_eq_fractionalChromaticNumber]

end FractionalCovers

/-! ### 3. Monotonicity Bounds, Homomorphism Lemma, and Clique-Free Functoriality -/

section MonotonicityAndHomomorphism

private lemma exists_cover_eq_weight_of_subset {F₁ F₂ : SimpleGraph.GraphClass}
    (hsub : F₁.Subset F₂) {V : Type*} [Fintype V] {G : SimpleGraph V} {f₁ : Finset V → ℝ}
    (hf₁ : IsFractionalClassCover F₁ G f₁) :
    ∃ f₂, IsFractionalClassCover F₂ G f₂ ∧ classCoverWeight F₂ G f₂ = classCoverWeight F₁ G f₁ := by
  classical
  let f₂ : Finset V → ℝ := fun S ↦ if S ∈ classSubgraphs F₁ G then f₁ S else 0
  have hf₂_Icc : ∀ S ∈ classSubgraphs F₂ G, f₂ S ∈ Set.Icc (0 : ℝ) 1 := fun S _ ↦ by
    by_cases hS₁ : S ∈ classSubgraphs F₁ G
    · simp only [f₂, hS₁, ↓reduceIte]; exact hf₁.mem_Icc hS₁
    · simp only [f₂, hS₁, ↓reduceIte]; exact ⟨le_rfl, zero_le_one⟩
  have hf₂_vw : ∀ v : V, 1 ≤ classVertexWeight F₂ G f₂ v := fun v ↦ by
    have heq : classVertexWeight F₂ G f₂ v = classVertexWeight F₁ G f₁ v := by
      rw [classVertexWeight_def, classVertexWeight_def,
        ← Finset.sum_subset (classSubgraphsContaining_mono hsub G v)]
      · exact Finset.sum_congr rfl fun S hS ↦ by
          simp only [f₂, classSubgraphsContaining_subset_classSubgraphs F₁ G v hS, ↓reduceIte]
      · intro S hS₂ hnot
        have hnot₁ : S ∉ classSubgraphs F₁ G := fun hS₁ ↦
          hnot (mem_classSubgraphsContaining_iff_mem.mpr
            ⟨hS₁, (mem_classSubgraphsContaining_iff.mp hS₂).2⟩)
        simp only [f₂, hnot₁, ↓reduceIte]
    exact heq ▸ hf₁.one_le_vertexWeight v
  have hf₂_cw : classCoverWeight F₂ G f₂ = classCoverWeight F₁ G f₁ := by
    rw [classCoverWeight_def, classCoverWeight_def,
      ← Finset.sum_subset (classSubgraphs_mono hsub G)]
    · exact Finset.sum_congr rfl fun S hS ↦ by simp only [f₂, hS, ↓reduceIte]
    · intro S _ hnot; simp only [f₂, hnot, ↓reduceIte]
  exact ⟨f₂, ⟨hf₂_Icc, hf₂_vw⟩, hf₂_cw⟩
/-- Extended-real fractional cover numbers are antitone with respect to graph-class inclusion. -/
theorem fractionalClassCoverENNReal_anti {F₁ F₂ : SimpleGraph.GraphClass} (hsub : F₁.Subset F₂)
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    fractionalClassCoverENNReal F₂ G ≤ fractionalClassCoverENNReal F₁ G := by
  refine le_sInf ?_; rintro _ ⟨f₁, hf₁, rfl⟩
  obtain ⟨f₂, hf₂, heq⟩ := exists_cover_eq_weight_of_subset hsub hf₁
  dsimp only; rw [← heq]; exact sInf_le (Set.mem_image_of_mem _ hf₂)
/-- Real fractional cover numbers are antitone under class inclusion when `F₁` is feasible. -/
theorem fractionalClassCoverNum_anti {F₁ F₂ : SimpleGraph.GraphClass} (hsub : F₁.Subset F₂)
    {V : Type*} [Fintype V] {G : SimpleGraph V} (hcov : ∃ f, IsFractionalClassCover F₁ G f) :
    fractionalClassCoverNum F₂ G ≤ fractionalClassCoverNum F₁ G := by
  refine le_fractionalClassCoverNum_of_forall hcov fun f₁ hf₁ ↦ ?_
  obtain ⟨f₂, hf₂, heq⟩ := exists_cover_eq_weight_of_subset hsub hf₁
  exact heq ▸ fractionalClassCoverNum_le_weight hf₂
theorem one_le_fractionalClassCoverNum {F : SimpleGraph.GraphClass} {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} (hcov : ∃ f, IsFractionalClassCover F G f) :
    1 ≤ fractionalClassCoverNum F G :=
  let ⟨v₀⟩ := ‹Nonempty V›
  le_fractionalClassCoverNum_of_forall hcov fun _ hf ↦
    (hf.one_le_vertexWeight v₀).trans
      (classVertexWeight_le_classCoverWeight (fun _ hS ↦ hf.nonneg hS) v₀)
/-- If a nonempty finite graph `G` belongs to `InGraphClass F`, its fractional `F`-cover number
equals `1`. -/
theorem fractionalClassCoverNum_eq_one_of_inGraphClass {F : SimpleGraph.GraphClass}
    {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} (hG : InGraphClass F G) :
    fractionalClassCoverNum F G = 1 := by
  classical
  have huniv : (Finset.univ : Finset V) ∈ classSubgraphs F G := by
    rw [mem_classSubgraphs_iff, Finset.coe_univ]; exact hG.of_iso G.induceUnivIso.symm
  let f : Finset V → ℝ := fun S ↦ if S = Finset.univ then 1 else 0
  have hf_cov : IsFractionalClassCover F G f := by
    refine ⟨fun S _ ↦ by dsimp [f]; split_ifs <;> norm_num, fun v ↦ ?_⟩
    rw [classVertexWeight_def, Finset.sum_eq_single Finset.univ]
    · simp [f]
    · intro S _ hne; simp [f, hne]
    · intro hnot
      exact False.elim (hnot (mem_classSubgraphsContaining_iff_mem.mpr ⟨huniv, Finset.mem_univ v⟩))
  have hf_wt : classCoverWeight F G f = 1 := by
    rw [classCoverWeight_def, Finset.sum_eq_single Finset.univ]
    · simp [f]
    · intro S _ hne; simp [f, hne]
    · intro hnot; exact False.elim (hnot huniv)
  exact le_antisymm ((fractionalClassCoverNum_le_weight hf_cov).trans_eq hf_wt)
    (one_le_fractionalClassCoverNum ⟨f, hf_cov⟩)
theorem colorableGraphClass_mono {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    (colorableGraphClass k₁).Subset (colorableGraphClass k₂) := fun _ _ h ↦ h.mono hle

/-- The sequence `k ↦ fractionalColorableCover k G` is non-increasing for `1 ≤ k₁ ≤ k₂`. -/
theorem fractionalColorableCover_anti {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    fractionalColorableCover k₂ G ≤ fractionalColorableCover k₁ G :=
  fractionalClassCoverNum_anti (colorableGraphClass_mono hle)
    (exists_isFractionalClassCover_colorable G hk₁)
theorem fractionalColorableCover_eq_one_of_colorable {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (hc : G.Colorable k) : fractionalColorableCover k G = 1 :=
  fractionalClassCoverNum_eq_one_of_inGraphClass ((inGraphClass_colorableGraphClass_iff k G).mpr hc)
theorem fractionalColorableCover_eq_one_of_chromaticNumber_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (hk : G.chromaticNumber.toNat ≤ k) :
    fractionalColorableCover k G = 1 :=
  fractionalColorableCover_eq_one_of_colorable (G.colorable_chromaticNumber_of_fintype.mono hk)
@[simp] theorem fractionalColorableCover_chromaticNumber {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : fractionalColorableCover G.chromaticNumber.toNat G = 1 :=
  fractionalColorableCover_eq_one_of_chromaticNumber_le le_rfl

/-- Bosica–Tardif scaling monotonicity: for `1 ≤ k`,
`k * fractionalColorableCover k G ≤ (k + 1) * fractionalColorableCover (k + 1) G`. -/
theorem mul_fractionalColorableCover_mono {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * fractionalColorableCover k G ≤
      (k + 1 : ℝ) * fractionalColorableCover (k + 1) G := by
  classical
  obtain ⟨f, hf, _, _, hf_eq⟩ := exists_min_fractionalColorableCover G (by omega : 1 ≤ k + 1)
  let ℐ₁ := classSubgraphs (colorableGraphClass (k + 1)) G
  let ℐ₀ := classSubgraphs (colorableGraphClass k) G
  let cS (S : ℐ₁) : (G.induce (S.1 : Set V)).Coloring (Fin (k + 1)) :=
    ((inGraphClass_colorableGraphClass_induce_iff (k + 1) G S.1).mp
      (mem_classSubgraphs_iff.mp S.2)).some
  let del (S : ℐ₁) (i : Fin (k + 1)) : Finset V :=
    S.1.filter fun v ↦ ∀ hv : v ∈ S.1, cS S ⟨v, hv⟩ ≠ i
  have hdel_mem (S : ℐ₁) (i : Fin (k + 1)) : del S i ∈ ℐ₀ := by
    rw [mem_classSubgraphs_iff, inGraphClass_colorableGraphClass_induce_iff]
    have hcard : Fintype.card {j : Fin (k + 1) // j ≠ i} = Fintype.card (Fin k) := by
      simp [Fintype.card_subtype_compl]
    let ei : {j : Fin (k + 1) // j ≠ i} ≃ Fin k := Fintype.equivOfCardEq hcard
    refine ⟨SimpleGraph.Coloring.mk
      (fun x ↦ ei ⟨cS S ⟨x.1, (Finset.mem_filter.mp x.2).1⟩,
        (Finset.mem_filter.mp x.2).2 (Finset.mem_filter.mp x.2).1⟩) ?_⟩
    intro x y hadj heq
    exact (cS S).valid (G := G.induce (S.1 : Set V))
      (v := ⟨x.1, (Finset.mem_filter.mp x.2).1⟩) (w := ⟨y.1, (Finset.mem_filter.mp y.2).1⟩)
      hadj (congrArg Subtype.val (ei.injective heq))
  let raw (T : Finset V) : ℝ :=
    (1 / (k : ℝ)) * ∑ S : ℐ₁, ∑ i : Fin (k + 1), if del S i = T then f S.1 else 0
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hraw_nonneg : ∀ T ∈ ℐ₀, 0 ≤ raw T := fun _ _ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs
      · exact hf.nonneg S.2
      · exact le_rfl)
  have hraw_vw : ∀ v : V, 1 ≤ classVertexWeight (colorableGraphClass k) G raw v := fun v ↦ by
    let Cv := classSubgraphsContaining (colorableGraphClass k) G v
    have hsum : classVertexWeight (colorableGraphClass k) G raw v =
        (1 / (k : ℝ)) * ∑ S : ℐ₁, ∑ i : Fin (k + 1),
          ∑ T ∈ Cv, if del S i = T then f S.1 else 0 := by
      dsimp only [classVertexWeight, raw]
      rw [← Finset.mul_sum]
      refine congrArg ((1 / (k : ℝ)) * ·) ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have dinner (S : ℐ₁) (i : Fin (k + 1)) :
        (∑ T ∈ Cv, if del S i = T then f S.1 else 0) = if v ∈ del S i then f S.1 else 0 := by
      split_ifs with hv
      · rw [Finset.sum_eq_single (del S i)]
        · simp
        · intro _ _ hne; simp [hne.symm]
        · intro hnot
          exact False.elim (hnot (mem_classSubgraphsContaining_iff_mem.mpr ⟨hdel_mem S i, hv⟩))
      · refine Finset.sum_eq_zero fun T hT ↦ ?_
        split_ifs with hEq
        · exact False.elim (hv (hEq ▸ (mem_classSubgraphsContaining_iff.mp hT).2))
        · rfl
    have dcolor (S : ℐ₁) :
        (∑ i : Fin (k + 1), if v ∈ del S i then f S.1 else 0) =
          if v ∈ S.1 then (k : ℝ) * f S.1 else 0 := by
      split_ifs with hvS
      · have hmem_iff (i : Fin (k + 1)) : v ∈ del S i ↔ i ≠ cS S ⟨v, hvS⟩ := by
          simp [del, hvS, eq_comm]
        simp_rw [hmem_iff, ← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun i : Fin (k + 1) ↦ i ≠ cS S ⟨v, hvS⟩) =
            Finset.univ.erase (cS S ⟨v, hvS⟩) := by ext i; simp
        rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        split_ifs with hm
        · exact False.elim (hvS (Finset.mem_filter.mp hm).1)
        · rfl
    have hpull : (1 / (k : ℝ)) * (∑ S : ℐ₁, if v ∈ S.1 then (k : ℝ) * f S.1 else 0) =
        ∑ S ∈ ℐ₁, if v ∈ S then f S else 0 := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort ℐ₁ (fun S ↦ if v ∈ S then f S else 0)]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      split_ifs
      · field_simp [hk_pos.ne']
      · ring
    rw [hsum]; simp_rw [dinner, dcolor]
    rw [hpull, ← classVertexWeight_eq_sum_ite]
    exact hf.one_le_vertexWeight v
  have hraw_cw : classCoverWeight (colorableGraphClass k) G raw =
      ((k + 1 : ℝ) / (k : ℝ)) * fractionalColorableCover (k + 1) G := by
    have hsum : classCoverWeight (colorableGraphClass k) G raw =
        (1 / (k : ℝ)) * ∑ S : ℐ₁, ∑ i : Fin (k + 1),
          ∑ T ∈ ℐ₀, if del S i = T then f S.1 else 0 := by
      dsimp only [classCoverWeight, raw]
      rw [← Finset.mul_sum]
      refine congrArg ((1 / (k : ℝ)) * ·) ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have dinner (S : ℐ₁) (i : Fin (k + 1)) :
        (∑ T ∈ ℐ₀, if del S i = T then f S.1 else 0) = f S.1 := by
      rw [Finset.sum_eq_single (del S i)]
      · simp
      · intro _ _ hne; simp [hne.symm]
      · intro hnot; exact False.elim (hnot (hdel_mem S i))
    have hinner : (∑ S : ℐ₁, ∑ i : Fin (k + 1), ∑ T ∈ ℐ₀, if del S i = T then f S.1 else 0) =
        (k + 1 : ℝ) * classCoverWeight (colorableGraphClass (k + 1)) G f := by
      calc
        (∑ S : ℐ₁, ∑ i : Fin (k + 1), ∑ T ∈ ℐ₀, if del S i = T then f S.1 else 0)
            = ∑ S : ℐ₁, ∑ _i : Fin (k + 1), f S.1 :=
              Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun i _ ↦ dinner S i
        _ = ∑ S : ℐ₁, (k + 1 : ℝ) * f S.1 :=
              Finset.sum_congr rfl fun _ _ ↦ by simp [nsmul_eq_mul]
        _ = (k + 1 : ℝ) * ∑ S : ℐ₁, f S.1 := (Finset.mul_sum _ _ _).symm
        _ = (k + 1 : ℝ) * classCoverWeight (colorableGraphClass (k + 1)) G f := by
              rw [Finset.sum_coe_sort ℐ₁ f, classCoverWeight_def]
    rw [hsum, hinner, hf_eq]
    ring
  obtain ⟨hg_cov, hg_le⟩ := isFractionalClassCover_min_one hraw_nonneg hraw_vw
  have hmul := mul_le_mul_of_nonneg_left
    ((fractionalColorableCover_le_weight hg_cov).trans (hg_le.trans_eq hraw_cw)) hk_pos.le
  rwa [← mul_assoc, mul_div_cancel₀ _ hk_pos.ne'] at hmul

/-- Non-decreasing inequality for `k * fractionalColorableCover k G` across `1 ≤ k₁ ≤ k₂`. -/
theorem mul_fractionalColorableCover_mono_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    (k₁ : ℝ) * fractionalColorableCover k₁ G ≤ (k₂ : ℝ) * fractionalColorableCover k₂ G := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    exact ih.trans (by
      simpa [Nat.cast_add, Nat.cast_one] using mul_fractionalColorableCover_mono G (hk₁.trans hm))

/-- Lower bound `G.fractionalChromaticNumber ≤ k * fractionalColorableCover k G` for `1 ≤ k`. -/
theorem fractionalChromaticNumber_le_mul_fractionalColorableCover {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    G.fractionalChromaticNumber ≤ (k : ℝ) * fractionalColorableCover k G := by
  simpa [fractionalColorableCover_one_eq_fractionalChromaticNumber] using
    mul_fractionalColorableCover_mono_le G le_rfl hk

/-- Upper bound `k * fractionalColorableCover k G ≤ G.chromaticNumber.toNat` for nonempty `G` and
`1 ≤ k ≤ G.chromaticNumber.toNat`. -/
theorem mul_fractionalColorableCover_le_chromaticNumber {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ G.chromaticNumber.toNat) :
    (k : ℝ) * fractionalColorableCover k G ≤ (G.chromaticNumber.toNat : ℝ) := by
  have h := mul_fractionalColorableCover_mono_le G hk₁ hk₂
  rwa [fractionalColorableCover_chromaticNumber, mul_one] at h

/-- Inclusion $\mathbb{C}_k \subseteq \mathbb{K}_k$: every $k$-colorable graph is
$(k + 1)$-clique-free. -/
theorem colorableGraphClass_subset_cliqueFreeGraphClass (k : ℕ) :
    (colorableGraphClass k).Subset (cliqueFreeGraphClass k) :=
  fun _ _ hc ↦ hc.cliqueFree (Nat.lt_succ_self k)

private lemma cycleGraph_five_not_triangle :
    ∀ a b c : Fin 5, (SimpleGraph.cycleGraph 5).Adj a b →
      (SimpleGraph.cycleGraph 5).Adj b c → ¬ (SimpleGraph.cycleGraph 5).Adj a c := by decide
private lemma fin_two_five_cycle_contra :
    ∀ c0 c1 c2 c3 c4 : Fin 2, c0 ≠ c1 → c1 ≠ c2 → c2 ≠ c3 → c3 ≠ c4 → c4 = c0 := by decide

/-- The 5-cycle `cycleGraph 5` belongs to `cliqueFreeGraphClass 2` and not to
`colorableGraphClass 2`. -/
theorem cycleGraph_five_mem_cliqueFree_two_not_colorable_two :
    cliqueFreeGraphClass 2 (SimpleGraph.cycleGraph 5) ∧
      ¬ colorableGraphClass 2 (SimpleGraph.cycleGraph 5) := by
  refine ⟨fun s hs ↦ ?_, fun ⟨C⟩ ↦ ?_⟩
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs.card_eq
    exact cycleGraph_five_not_triangle a b c
      (hs.isClique (by simp) (by simp) hab)
      (hs.isClique (by simp) (by simp) hbc)
      (hs.isClique (by simp) (by simp) hac)
  · exact C.valid (by decide : (SimpleGraph.cycleGraph 5).Adj 4 0)
      (fin_two_five_cycle_contra (C 0) (C 1) (C 2) (C 3) (C 4)
        (C.valid (by decide)) (C.valid (by decide)) (C.valid (by decide)) (C.valid (by decide)))

/-- For `1 ≤ k`, `fractionalCliqueFreeCover k G ≤ fractionalColorableCover k G`. -/
theorem fractionalCliqueFreeCover_le_fractionalColorableCover {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    fractionalCliqueFreeCover k G ≤ fractionalColorableCover k G :=
  fractionalClassCoverNum_anti (colorableGraphClass_subset_cliqueFreeGraphClass k)
    (exists_isFractionalClassCover_colorable G hk)

theorem cliqueFreeGraphClass_mono {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    (cliqueFreeGraphClass k₁).Subset (cliqueFreeGraphClass k₂) :=
  fun _ _ h ↦ h.mono (Nat.add_le_add_right hle 1)

/-- The sequence `k ↦ fractionalCliqueFreeCover k G` is non-increasing for `1 ≤ k₁ ≤ k₂`. -/
theorem fractionalCliqueFreeCover_anti {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂) :
    fractionalCliqueFreeCover k₂ G ≤ fractionalCliqueFreeCover k₁ G :=
  fractionalClassCoverNum_anti (cliqueFreeGraphClass_mono hle)
    (exists_isFractionalClassCover_cliqueFree G hk₁)

theorem fractionalCliqueFreeCover_eq_one_of_cliqueFree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (hcf : G.CliqueFree (k + 1)) :
    fractionalCliqueFreeCover k G = 1 :=
  fractionalClassCoverNum_eq_one_of_inGraphClass
    ((inGraphClass_cliqueFreeGraphClass_iff k G).mpr hcf)

private lemma cliqueFree_of_cliqueNum_le {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : G.cliqueNum ≤ k) : G.CliqueFree (k + 1) := fun t ht ↦ by
  have hle : t.card ≤ G.cliqueNum := ht.isClique.card_le_cliqueNum
  rw [ht.card_eq] at hle; omega

theorem fractionalCliqueFreeCover_eq_one_of_cliqueNum_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {k : ℕ} (hk : G.cliqueNum ≤ k) :
    fractionalCliqueFreeCover k G = 1 :=
  fractionalCliqueFreeCover_eq_one_of_cliqueFree (cliqueFree_of_cliqueNum_le hk)
@[simp] theorem fractionalCliqueFreeCover_cliqueNum {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : fractionalCliqueFreeCover G.cliqueNum G = 1 :=
  fractionalCliqueFreeCover_eq_one_of_cliqueNum_le le_rfl

/-- First-proof inequality: for `1 ≤ k ≤ G.cliqueNum`,
`k * fractionalCliqueFreeCover k G ≤ G.chromaticNumber.toNat`. -/
theorem mul_fractionalCliqueFreeCover_le_chromaticNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ G.cliqueNum) :
    (k : ℝ) * fractionalCliqueFreeCover k G ≤ (G.chromaticNumber.toNat : ℝ) := by
  by_cases hem : IsEmpty V
  · rw [G.cliqueNum_of_isEmpty] at hk₂; omega
  · have : Nonempty V := not_isEmpty_iff.mp hem
    have hχ_ne : G.chromaticNumber ≠ ⊤ :=
      (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
    have hω_le_χ : G.cliqueNum ≤ G.chromaticNumber.toNat := by
      have hle := G.cliqueNum_le_chromaticNumber
      rwa [← ENat.natCast_toNat hχ_ne, Nat.cast_le] at hle
    exact (mul_le_mul_of_nonneg_left (fractionalCliqueFreeCover_le_fractionalColorableCover G hk₁)
      (Nat.cast_nonneg k)).trans
      (mul_fractionalColorableCover_le_chromaticNumber G hk₁ (hk₂.trans hω_le_χ))

/-- Preimage finset $\theta^{-1}(S)$ of `S` under a graph homomorphism `θ : G₁ →g G₂`. -/
noncomputable def homPreimageFinset {V₁ V₂ : Type*} [Fintype V₁] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (θ : G₁ →g G₂) (S : Finset V₂) : Finset V₁ :=
  (Set.toFinite {u : V₁ | θ u ∈ S}).toFinset
theorem homPreimageFinset_def {V₁ V₂ : Type*} [Fintype V₁] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (θ : G₁ →g G₂) (S : Finset V₂) :
    homPreimageFinset θ S = (Set.toFinite {u : V₁ | θ u ∈ S}).toFinset := rfl
theorem homPreimageFinset_eq_filter {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (θ : G₁ →g G₂) (S : Finset V₂) :
    homPreimageFinset θ S = Finset.univ.filter (fun u ↦ θ u ∈ S) := by
  ext u; simp [homPreimageFinset]
@[simp, grind =] theorem mem_homPreimageFinset_iff {V₁ V₂ : Type*} [Fintype V₁]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {θ : G₁ →g G₂} {S : Finset V₂} {u : V₁} :
    u ∈ homPreimageFinset θ S ↔ θ u ∈ S := by simp [homPreimageFinset]

private lemma exists_cover_le_of_hom {F : SimpleGraph.GraphClass} {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (θ : G₁ →g G₂)
    (hpre : ∀ S ∈ classSubgraphs F G₂, homPreimageFinset θ S ∈ classSubgraphs F G₁)
    {f₂ : Finset V₂ → ℝ} (hf₂ : IsFractionalClassCover F G₂ f₂) :
    ∃ f₁, IsFractionalClassCover F G₁ f₁ ∧
      classCoverWeight F G₁ f₁ ≤ classCoverWeight F G₂ f₂ := by
  classical
  let raw (J : Finset V₁) : ℝ :=
    ∑ S ∈ (classSubgraphs F G₂).filter (fun S ↦ homPreimageFinset θ S = J), f₂ S
  have hraw_nonneg : ∀ J ∈ classSubgraphs F G₁, 0 ≤ raw J := fun _ _ ↦
    Finset.sum_nonneg fun S hS ↦ hf₂.nonneg (Finset.mem_filter.mp hS).1
  have hraw_vw : ∀ u : V₁, 1 ≤ classVertexWeight F G₁ raw u := fun u ↦ by
    have hfilt : ∀ J ∈ classSubgraphsContaining F G₁ u,
        (classSubgraphs F G₂).filter (fun S ↦ homPreimageFinset θ S = J) =
          (classSubgraphsContaining F G₂ (θ u)).filter (fun S ↦ homPreimageFinset θ S = J) := by
      intro J hJ; ext S; simp only [Finset.mem_filter, mem_classSubgraphsContaining_iff_mem]
      refine ⟨fun ⟨hS, hEq⟩ ↦ ⟨⟨hS, ?_⟩, hEq⟩, fun ⟨⟨hS, _⟩, hEq⟩ ↦ ⟨hS, hEq⟩⟩
      rw [← mem_homPreimageFinset_iff, hEq]; exact (mem_classSubgraphsContaining_iff.mp hJ).2
    have heq : classVertexWeight F G₁ raw u = classVertexWeight F G₂ f₂ (θ u) := by
      rw [classVertexWeight_def, classVertexWeight_def]
      exact (Finset.sum_congr rfl fun J hJ ↦ by dsimp [raw]; rw [hfilt J hJ]).trans
        (Finset.sum_fiberwise_of_maps_to
          (fun S hS ↦ mem_classSubgraphsContaining_iff_mem.mpr
            ⟨hpre S (classSubgraphsContaining_subset_classSubgraphs F G₂ (θ u) hS),
              mem_homPreimageFinset_iff.mpr (mem_classSubgraphsContaining_iff.mp hS).2⟩) f₂)
    exact heq ▸ hf₂.one_le_vertexWeight (θ u)
  obtain ⟨hf₁, hle⟩ := isFractionalClassCover_min_one hraw_nonneg hraw_vw
  exact ⟨_, hf₁, hle.trans_eq (Finset.sum_fiberwise_of_maps_to hpre f₂)⟩

/-- Homomorphism monotonicity for extended-real fractional `F`-cover numbers. -/
theorem fractionalClassCoverENNReal_le_of_hom {F : SimpleGraph.GraphClass} {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (θ : G₁ →g G₂)
    (hpre : ∀ S ∈ classSubgraphs F G₂, homPreimageFinset θ S ∈ classSubgraphs F G₁) :
    fractionalClassCoverENNReal F G₁ ≤ fractionalClassCoverENNReal F G₂ := by
  refine le_sInf ?_
  rintro _ ⟨f₂, hf₂, rfl⟩
  obtain ⟨f₁, hf₁, hle⟩ := exists_cover_le_of_hom θ hpre hf₂
  exact (sInf_le (Set.mem_image_of_mem _ hf₁)).trans (ENNReal.ofReal_le_ofReal hle)

/-- Homomorphism monotonicity for real fractional `F`-cover numbers when `G₂` is feasible. -/
theorem fractionalClassCoverNum_le_of_hom {F : SimpleGraph.GraphClass} {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (θ : G₁ →g G₂)
    (hpre : ∀ S ∈ classSubgraphs F G₂, homPreimageFinset θ S ∈ classSubgraphs F G₁)
    (hcov : ∃ f, IsFractionalClassCover F G₂ f) :
    fractionalClassCoverNum F G₁ ≤ fractionalClassCoverNum F G₂ := by
  refine le_fractionalClassCoverNum_of_forall hcov fun f₂ hf₂ ↦ ?_
  obtain ⟨f₁, hf₁, hle⟩ := exists_cover_le_of_hom θ hpre hf₂
  exact (fractionalClassCoverNum_le_weight hf₁).trans hle

theorem fractionalClassCoverNum_le_of_hom_of_singleton {F : SimpleGraph.GraphClass}
    {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (θ : G₁ →g G₂)
    (hpre : ∀ S ∈ classSubgraphs F G₂, homPreimageFinset θ S ∈ classSubgraphs F G₁)
    (hF : F (⊤ : SimpleGraph (Fin 1))) :
    fractionalClassCoverNum F G₁ ≤ fractionalClassCoverNum F G₂ :=
  fractionalClassCoverNum_le_of_hom θ hpre (exists_isFractionalClassCover_of_singleton hF G₂)

/-- Sharpness witness for `fractionalClassCoverNum_le_of_hom` when `G₂` has no fractional cover. -/
theorem not_fractionalClassCoverNum_le_of_infeasible :
    ∃ (F : SimpleGraph.GraphClass), SimpleGraph.IsGraphClass F ∧
      ∃ (G₁ : SimpleGraph (Fin 2)) (G₂ : SimpleGraph (Fin 1)) (θ : G₁ →g G₂),
        (classSubgraphs F G₂).Nonempty ∧
        (∀ S ∈ classSubgraphs F G₂, homPreimageFinset θ S ∈ classSubgraphs F G₁) ∧
        ¬ (fractionalClassCoverNum F G₁ ≤ fractionalClassCoverNum F G₂) := by
  let F : SimpleGraph.GraphClass := fun ⦃W⦄ H ↦ IsEmpty W ∨ (Nonempty (W ≃ Fin 2) ∧ H = ⊥)
  have hF_iso : SimpleGraph.IsGraphClass F := fun _ _ _ _ e hG ↦
    hG.elim (fun hem ↦ Or.inl (@Function.isEmpty _ _ hem e.symm))
      (fun ⟨⟨e₂⟩, hbot⟩ ↦ Or.inr ⟨⟨e.symm.toEquiv.trans e₂⟩, isGraphClass_indepGraphClass e hbot⟩)
  let G₁ : SimpleGraph (Fin 2) := ⊥
  let G₂ : SimpleGraph (Fin 1) := ⊥
  let θ : G₁ →g G₂ := ⟨fun _ ↦ 0, by intro _ _ hadj; simp [G₁] at hadj⟩
  have hempty₂ : (∅ : Finset (Fin 1)) ∈ classSubgraphs F G₂ := by
    rw [mem_classSubgraphs_iff, inGraphClass_of_type hF_iso]; exact Or.inl (by simp)
  have hempty₁ : (∅ : Finset (Fin 2)) ∈ classSubgraphs F G₁ := by
    rw [mem_classSubgraphs_iff, inGraphClass_of_type hF_iso]; exact Or.inl (by simp)
  have hsub₂ : classSubgraphs F G₂ = {∅} := by
    ext S; simp only [Finset.mem_singleton]
    refine ⟨fun hS ↦ ?_, fun hEq ↦ hEq ▸ hempty₂⟩
    rw [mem_classSubgraphs_iff, inGraphClass_of_type hF_iso] at hS
    rcases hS with hem | ⟨⟨e₂⟩, _⟩
    · ext x; simp only [Finset.notMem_empty, iff_false]; exact fun hx ↦ hem.false ⟨x, hx⟩
    · exact False.elim (e₂.symm.injective.ne (by decide : (0 : Fin 2) ≠ 1)
        (Subsingleton.elim (e₂.symm 0) (e₂.symm 1)))
  have hpre : ∀ S ∈ classSubgraphs F G₂, homPreimageFinset θ S ∈ classSubgraphs F G₁ := by
    intro S hS; rw [hsub₂, Finset.mem_singleton] at hS; subst hS
    exact (show homPreimageFinset θ ∅ = ∅ by ext u; simp) ▸ hempty₁
  have hG₁_eq : fractionalClassCoverNum F G₁ = 1 :=
    fractionalClassCoverNum_eq_one_of_inGraphClass
      ((inGraphClass_of_type hF_iso G₁).mpr (Or.inr ⟨⟨Equiv.refl _⟩, rfl⟩))
  have hG₂_eq : fractionalClassCoverNum F G₂ = 0 :=
    fractionalClassCoverNum_eq_zero_of_not_exists fun ⟨f, hf⟩ ↦ by
      have hvw0 : classVertexWeight F G₂ f 0 = 0 := Finset.sum_eq_zero fun S hS ↦ by
        obtain ⟨hSmem, h0⟩ := mem_classSubgraphsContaining_iff_mem.mp hS
        rw [hsub₂, Finset.mem_singleton] at hSmem; subst hSmem
        exact False.elim (Finset.notMem_empty 0 h0)
      linarith [hf.one_le_vertexWeight 0]
  refine ⟨F, hF_iso, G₁, G₂, θ, ⟨∅, hempty₂⟩, hpre, ?_⟩
  rw [hG₁_eq, hG₂_eq]; norm_num

/-- Preimages under any graph homomorphism preserve $(k + 1)$-clique-free induced subgraphs. -/
theorem homPreimageFinset_mem_cliqueFree_of_hom {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (θ : G₁ →g G₂) {k : ℕ} {S : Finset V₂}
    (hS : S ∈ classSubgraphs (cliqueFreeGraphClass k) G₂) :
    homPreimageFinset θ S ∈ classSubgraphs (cliqueFreeGraphClass k) G₁ := by
  classical
  rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff] at hS ⊢
  intro t ht hcl
  have hinj : Set.InjOn θ (t : Set V₁) := fun u hu v hv heq ↦ by
    by_contra hne
    exact (G₂.ne_of_adj (θ.map_adj (hcl.isClique hu hv hne))) heq
  let t' : Finset V₂ := t.image θ
  have ht'_sub : (t' : Set V₂) ⊆ (S : Set V₂) := fun w hw ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    exact Finset.mem_coe.mpr (mem_homPreimageFinset_iff.mp (Finset.mem_coe.mp (ht hu)))
  have ht'_clique : G₂.IsNClique (k + 1) t' := by
    refine ⟨fun w₁ hw₁ w₂ hw₂ hne ↦ ?_, by rw [Finset.card_image_of_injOn hinj, hcl.card_eq]⟩
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw₁)
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw₂)
    exact θ.map_adj (hcl.isClique hu₁ hu₂ fun hEq ↦ hne (congrArg θ hEq))
  exact hS ht'_sub ht'_clique

/-- Homomorphism monotonicity for fractional $(k + 1)$-clique-free cover numbers for `1 ≤ k`. -/
theorem fractionalCliqueFreeCover_le_of_hom {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (θ : G₁ →g G₂) {k : ℕ} (hk : 1 ≤ k) :
    fractionalCliqueFreeCover k G₁ ≤ fractionalCliqueFreeCover k G₂ :=
  fractionalClassCoverNum_le_of_hom_of_singleton θ
    (fun _ hS ↦ homPreimageFinset_mem_cliqueFree_of_hom θ hS)
    (cliqueFreeGraphClass_top_fin_one hk)

private lemma homPreimageFinset_mem_of_iso (F : SimpleGraph.GraphClass) {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {S : Finset V₂} (hS : S ∈ classSubgraphs F G₂) :
    homPreimageFinset e.toHom S ∈ classSubgraphs F G₁ := by
  rw [mem_classSubgraphs_iff] at hS ⊢
  refine hS.of_iso
    { toEquiv :=
        { toFun := fun x ↦ ⟨e.symm x.1, mem_homPreimageFinset_iff.mpr (by simp)⟩
          invFun := fun y ↦ ⟨e y.1, mem_homPreimageFinset_iff.mp y.2⟩
          left_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
          right_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1) }
      map_rel_iff' := by intro a b; exact e.symm.map_rel_iff }

theorem Iso.fractionalClassCoverENNReal_eq (F : SimpleGraph.GraphClass) {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    fractionalClassCoverENNReal F G₁ = fractionalClassCoverENNReal F G₂ :=
  le_antisymm
    (fractionalClassCoverENNReal_le_of_hom e.toHom fun _ hS ↦ homPreimageFinset_mem_of_iso F e hS)
    (fractionalClassCoverENNReal_le_of_hom e.symm.toHom fun _ hS ↦
      homPreimageFinset_mem_of_iso F e.symm hS)

theorem Iso.fractionalClassCoverNum_eq (F : SimpleGraph.GraphClass) {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    fractionalClassCoverNum F G₁ = fractionalClassCoverNum F G₂ := by
  by_cases hcov₂ : ∃ f, IsFractionalClassCover F G₂ f
  · obtain ⟨f₂, hf₂⟩ := hcov₂
    obtain ⟨f₁, hf₁, _⟩ := exists_cover_le_of_hom e.toHom
      (fun _ hS ↦ homPreimageFinset_mem_of_iso F e hS) hf₂
    exact le_antisymm
      (fractionalClassCoverNum_le_of_hom e.toHom
        (fun _ hS ↦ homPreimageFinset_mem_of_iso F e hS) ⟨f₂, hf₂⟩)
      (fractionalClassCoverNum_le_of_hom e.symm.toHom
        (fun _ hS ↦ homPreimageFinset_mem_of_iso F e.symm hS) ⟨f₁, hf₁⟩)
  · have hcov₁ : ¬ ∃ f, IsFractionalClassCover F G₁ f := fun ⟨f₁, hf₁⟩ ↦ by
      obtain ⟨f₂, hf₂, _⟩ := exists_cover_le_of_hom e.symm.toHom
        (fun _ hS ↦ homPreimageFinset_mem_of_iso F e.symm hS) hf₁
      exact hcov₂ ⟨f₂, hf₂⟩
    rw [fractionalClassCoverNum_eq_zero_of_not_exists hcov₁,
      fractionalClassCoverNum_eq_zero_of_not_exists hcov₂]
theorem Iso.fractionalCliqueFreeCover_eq (k : ℕ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    fractionalCliqueFreeCover k G₁ = fractionalCliqueFreeCover k G₂ :=
  Iso.fractionalClassCoverNum_eq (cliqueFreeGraphClass k) e
theorem Iso.fractionalColorableCover_eq (k : ℕ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    fractionalColorableCover k G₁ = fractionalColorableCover k G₂ :=
  Iso.fractionalClassCoverNum_eq (colorableGraphClass k) e

end MonotonicityAndHomomorphism

/-! ### 4. Maximum Clique-Free Subgraphs, Vertex-Transitive Formula, and $n$-Colorable Bound -/

section VertexTransitiveAndColorable

/-- Maximum number of vertices $\beta_k(G)$ in a $(k + 1)$-clique-free induced subgraph of `G`. -/
noncomputable def maxCliqueFreeCard (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  (classSubgraphs (cliqueFreeGraphClass k) G).sup Finset.card
theorem maxCliqueFreeCard_def (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxCliqueFreeCard k G = (classSubgraphs (cliqueFreeGraphClass k) G).sup Finset.card := rfl
theorem card_le_maxCliqueFreeCard {k : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : S ∈ classSubgraphs (cliqueFreeGraphClass k) G) :
    S.card ≤ maxCliqueFreeCard k G := Finset.le_sup hS
theorem empty_mem_classSubgraphs_cliqueFree (k : ℕ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ∅ ∈ classSubgraphs (cliqueFreeGraphClass k) G := by
  rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff, Finset.coe_empty]; simp
theorem exists_mem_card_eq_maxCliqueFreeCard (k : ℕ) {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∃ S ∈ classSubgraphs (cliqueFreeGraphClass k) G, S.card = maxCliqueFreeCard k G := by
  obtain ⟨S, hS, heq⟩ :=
    Finset.exists_mem_eq_sup _ ⟨∅, empty_mem_classSubgraphs_cliqueFree k G⟩ Finset.card
  exact ⟨S, hS, heq.symm⟩
theorem one_le_maxCliqueFreeCard {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) : 1 ≤ maxCliqueFreeCard k G := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  simpa using card_le_maxCliqueFreeCard
    (singleton_mem_classSubgraphs_of_singleton (cliqueFreeGraphClass_top_fin_one hk) G v₀)
theorem maxCliqueFreeCard_pos {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {k : ℕ} (hk : 1 ≤ k) : 0 < maxCliqueFreeCard k G := one_le_maxCliqueFreeCard G hk
theorem maxCliqueFreeCard_le_card (k : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxCliqueFreeCard k G ≤ Fintype.card V := Finset.sup_le fun S _ ↦ S.card_le_univ
theorem maxCliqueFreeCard_mono {V : Type*} [Fintype V] (G : SimpleGraph V) {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) : maxCliqueFreeCard k₁ G ≤ maxCliqueFreeCard k₂ G :=
  Finset.sup_mono (classSubgraphs_mono (cliqueFreeGraphClass_mono hle) G)

private lemma homPreimageFinset_symm_eq_map {V₁ V₂ : Type*} [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂) (S : Finset V₁) :
    homPreimageFinset f.symm.toHom S = S.map f.toEquiv.toEmbedding := by
  ext w; rw [mem_homPreimageFinset_iff, Finset.mem_map]
  change f.symm w ∈ S ↔ _
  exact ⟨fun hw ↦ ⟨f.symm w, hw, f.apply_symm_apply w⟩,
    fun ⟨u, hu, hfu⟩ ↦ by change f u = w at hfu; exact hfu ▸ (f.symm_apply_apply u).symm ▸ hu⟩
private lemma maxCliqueFreeCard_le_of_iso (k : ℕ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (f : G₁ ≃g G₂) :
    maxCliqueFreeCard k G₁ ≤ maxCliqueFreeCard k G₂ := by
  refine Finset.sup_le fun S hS ↦ ?_
  rw [← Finset.card_map f.toEquiv.toEmbedding, ← homPreimageFinset_symm_eq_map f S]
  exact card_le_maxCliqueFreeCard (homPreimageFinset_mem_of_iso (cliqueFreeGraphClass k) f.symm hS)
theorem Iso.maxCliqueFreeCard_eq (k : ℕ) {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    maxCliqueFreeCard k G₁ = maxCliqueFreeCard k G₂ :=
  le_antisymm (maxCliqueFreeCard_le_of_iso k e) (maxCliqueFreeCard_le_of_iso k e.symm)
/-- $\beta_1(G)$ equals the independence number `G.indepNum`. -/
@[simp] theorem maxCliqueFreeCard_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxCliqueFreeCard 1 G = G.indepNum := by
  rw [maxCliqueFreeCard_def, classSubgraphs_cliqueFree_one_eq_indepSets]
  refine le_antisymm (Finset.sup_le fun S hS ↦ (G.mem_indepSets_iff.mp hS).card_le_indepNum) ?_
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  exact hS.card_eq ▸ Finset.le_sup (f := Finset.card) (G.mem_indepSets_iff.mpr hS.isIndepSet)
theorem maxCliqueFreeCard_eq_card_of_cliqueNum_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (hk : G.cliqueNum ≤ k) : maxCliqueFreeCard k G = Fintype.card V := by
  refine le_antisymm (maxCliqueFreeCard_le_card k G) ?_
  have huniv : (Finset.univ : Finset V) ∈ classSubgraphs (cliqueFreeGraphClass k) G := by
    rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff, Finset.coe_univ,
      SimpleGraph.cliqueFreeOn_univ]
    exact cliqueFree_of_cliqueNum_le hk
  simpa using card_le_maxCliqueFreeCard huniv
/-- $\beta_{\omega(G)}(G) = |V|$. -/
@[simp] theorem maxCliqueFreeCard_cliqueNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxCliqueFreeCard G.cliqueNum G = Fintype.card V :=
  maxCliqueFreeCard_eq_card_of_cliqueNum_le le_rfl
/-- Universal lower bound on any nonempty finite simple graph:
`|V| / maxCliqueFreeCard k G ≤ fractionalCliqueFreeCover k G` for `1 ≤ k`. -/
theorem div_maxCliqueFreeCard_le_fractionalCliqueFreeCover {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    (Fintype.card V : ℝ) / (maxCliqueFreeCard k G : ℝ) ≤ fractionalCliqueFreeCover k G := by
  classical
  have hβ_pos : (0 : ℝ) < (maxCliqueFreeCard k G : ℝ) :=
    Nat.cast_pos.mpr (maxCliqueFreeCard_pos G hk)
  refine le_fractionalCliqueFreeCover_of_forall hk fun f hf ↦ ?_
  rw [div_le_iff₀ hβ_pos]
  let ℐ := classSubgraphs (cliqueFreeGraphClass k) G
  calc
    (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
    _ ≤ ∑ v : V, classVertexWeight (cliqueFreeGraphClass k) G f v :=
      Finset.sum_le_sum fun v _ ↦ hf.one_le_vertexWeight v
    _ = ∑ v : V, ∑ S ∈ ℐ, if v ∈ S then f S else 0 :=
      Finset.sum_congr rfl fun v _ ↦ classVertexWeight_eq_sum_ite _ G f v
    _ = ∑ S ∈ ℐ, ∑ v : V, if v ∈ S then f S else 0 := Finset.sum_comm
    _ = ∑ S ∈ ℐ, (S.card : ℝ) * f S :=
      Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_ite_mem, nsmul_eq_mul]
    _ ≤ ∑ S ∈ ℐ, (maxCliqueFreeCard k G : ℝ) * f S :=
      Finset.sum_le_sum fun S hS ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_maxCliqueFreeCard hS)) (hf.nonneg hS)
    _ = classCoverWeight (cliqueFreeGraphClass k) G f * (maxCliqueFreeCard k G : ℝ) := by
      rw [← Finset.mul_sum, mul_comm, classCoverWeight_def]

/-- On a nonempty finite vertex-transitive graph `G`, for every `1 ≤ k`,
`fractionalCliqueFreeCover k G = |V| / maxCliqueFreeCard k G`. -/
theorem fractionalCliqueFreeCover_eq_div_of_isVertexTransitive {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} (hvt : G.IsVertexTransitive) {k : ℕ} (hk : 1 ≤ k) :
    fractionalCliqueFreeCover k G = (Fintype.card V : ℝ) / (maxCliqueFreeCard k G : ℝ) := by
  classical
  refine le_antisymm ?_ (div_maxCliqueFreeCard_le_fractionalCliqueFreeCover G hk)
  let _ : Fintype (G ≃g G) :=
    Fintype.ofInjective (fun φ : G ≃g G ↦ φ.toEquiv) fun _ _ h ↦ RelIso.ext (Equiv.ext_iff.mp h)
  let Aut : Finset (G ≃g G) := Finset.univ
  obtain ⟨S₀, hS₀_mem, hS₀_card⟩ := exists_mem_card_eq_maxCliqueFreeCard k G
  let img (φ : G ≃g G) : Finset V := S₀.map φ.toEquiv.toEmbedding
  have himg_mem (φ : G ≃g G) : img φ ∈ classSubgraphs (cliqueFreeGraphClass k) G := by
    dsimp only [img]; rw [← homPreimageFinset_symm_eq_map φ S₀]
    exact homPreimageFinset_mem_of_iso (cliqueFreeGraphClass k) φ.symm hS₀_mem
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let d : ℕ := (Aut.filter fun φ ↦ v₀ ∈ img φ).card
  have hcard_fiber (v : V) : (Aut.filter fun φ ↦ v ∈ img φ).card = d := by
    obtain ⟨τ, hτ⟩ := hvt v₀ v
    refine Finset.card_bij (fun φ _ ↦ φ.trans τ.symm) ?_ ?_ ?_
    · intro φ hφ; rw [Finset.mem_filter] at hφ ⊢
      obtain ⟨s, hs, hφs⟩ := Finset.mem_map.mp hφ.2; change φ s = v at hφs
      refine ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨s, hs, ?_⟩⟩
      change τ.symm (φ s) = v₀; rw [hφs, ← hτ, τ.symm_apply_apply]
    · intro φ₁ _ φ₂ _ heq; ext x; simpa using congrArg (fun ψ : G ≃g G ↦ τ (ψ x)) heq
    · intro ψ hψ; rw [Finset.mem_filter] at hψ
      obtain ⟨s, hs, hψs⟩ := Finset.mem_map.mp hψ.2; change ψ s = v₀ at hψs
      refine ⟨ψ.trans τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_map.mpr ⟨s, hs, ?_⟩⟩, by ext x; simp⟩
      change τ (ψ s) = v; rw [hψs, hτ]
  have hdouble : Fintype.card V * d = Aut.card * maxCliqueFreeCard k G := by
    calc
      Fintype.card V * d = ∑ _v : V, d := by simp
      _ = ∑ v : V, (Aut.filter fun φ ↦ v ∈ img φ).card :=
        Finset.sum_congr rfl fun v _ ↦ (hcard_fiber v).symm
      _ = ∑ v : V, ∑ φ ∈ Aut, if v ∈ img φ then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
      _ = ∑ φ ∈ Aut, ∑ v : V, if v ∈ img φ then 1 else 0 := Finset.sum_comm
      _ = ∑ φ ∈ Aut, (img φ).card := Finset.sum_congr rfl fun _ _ ↦ by simp [Finset.sum_ite_mem]
      _ = Aut.card * maxCliqueFreeCard k G := by simp [img, hS₀_card]
  have hAut_pos : 0 < Aut.card := Finset.card_pos.mpr ⟨SimpleGraph.Iso.refl, Finset.mem_univ _⟩
  have hβ_pos : 0 < maxCliqueFreeCard k G := maxCliqueFreeCard_pos G hk
  have hd_pos : 0 < d := by
    by_contra hd0; have h0 : d = 0 := Nat.eq_zero_of_not_pos hd0
    rw [h0, mul_zero] at hdouble
    exact (Nat.mul_pos hAut_pos hβ_pos).ne' hdouble.symm
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  let f (S : Finset V) : ℝ := ((Aut.filter fun φ ↦ img φ = S).card : ℝ) * (d : ℝ)⁻¹
  have hf_Icc : ∀ S ∈ classSubgraphs (cliqueFreeGraphClass k) G, f S ∈ Set.Icc (0 : ℝ) 1 := by
    intro S _; refine ⟨mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hdR_pos.le), ?_⟩
    dsimp only [f]; rw [← div_eq_mul_inv, div_le_one hdR_pos, Nat.cast_le]
    by_cases hne : S.Nonempty
    · obtain ⟨u, hu⟩ := hne; rw [← hcard_fiber u]
      exact Finset.card_le_card fun φ hφ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2 ▸ hu⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      have hem : (Aut.filter fun φ ↦ img φ = ∅) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun φ _ hEq ↦ by
          have hc := congrArg Finset.card hEq
          simp only [img, Finset.card_map, hS₀_card, Finset.card_empty] at hc
          exact hβ_pos.ne' hc
      simp [hem]
  have hf_vw : ∀ v : V, 1 ≤ classVertexWeight (cliqueFreeGraphClass k) G f v := fun v ↦ by
    have hfilt : ∀ S ∈ classSubgraphsContaining (cliqueFreeGraphClass k) G v,
        (Aut.filter fun φ ↦ img φ = S) =
          ((Aut.filter fun φ ↦ v ∈ img φ).filter fun φ ↦ img φ = S) := by
      intro S hS; ext φ; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hA, hEq⟩ ↦ ⟨⟨hA, hEq ▸ (mem_classSubgraphsContaining_iff.mp hS).2⟩, hEq⟩,
        fun ⟨⟨hA, _⟩, hEq⟩ ↦ ⟨hA, hEq⟩⟩
    have hsum_card :
        (∑ S ∈ classSubgraphsContaining (cliqueFreeGraphClass k) G v,
          (Aut.filter fun φ ↦ img φ = S).card) = d := by
      rw [← hcard_fiber v]
      exact (Finset.sum_congr rfl fun S hS ↦ congrArg Finset.card (hfilt S hS)).trans
        (Finset.card_eq_sum_card_fiberwise fun φ hφ ↦
          mem_classSubgraphsContaining_iff_mem.mpr ⟨himg_mem φ, (Finset.mem_filter.mp hφ).2⟩).symm
    have hvw_eq : classVertexWeight (cliqueFreeGraphClass k) G f v = 1 := by
      rw [classVertexWeight_def]; dsimp [f]
      rw [← Finset.sum_mul, ← Nat.cast_sum, hsum_card, mul_inv_cancel₀ hdR_pos.ne']
    exact hvw_eq.ge
  have hf_cw : classCoverWeight (cliqueFreeGraphClass k) G f =
      (Fintype.card V : ℝ) / (maxCliqueFreeCard k G : ℝ) := by
    have hsum_all : (∑ S ∈ classSubgraphs (cliqueFreeGraphClass k) G,
        (Aut.filter fun φ ↦ img φ = S).card) = Aut.card :=
      (Finset.card_eq_sum_card_fiberwise fun φ _ ↦ himg_mem φ).symm
    rw [classCoverWeight_def]; dsimp [f]
    rw [← Finset.sum_mul, ← Nat.cast_sum, hsum_all, ← div_eq_mul_inv]
    have hβR_pos : (0 : ℝ) < (maxCliqueFreeCard k G : ℝ) := Nat.cast_pos.mpr hβ_pos
    rw [div_eq_div_iff hdR_pos.ne' hβR_pos.ne']
    have hdoubleR : (Fintype.card V : ℝ) * (d : ℝ) =
        (Aut.card : ℝ) * (maxCliqueFreeCard k G : ℝ) := by exact_mod_cast hdouble
    linarith
  exact (fractionalCliqueFreeCover_le_weight ⟨hf_Icc, hf_vw⟩).trans_eq hf_cw

theorem fractionalCliqueFreeCover_le_div_of_isVertexTransitive_of_le {V : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} (hvt : G.IsVertexTransitive) {k c : ℕ} (hk : 1 ≤ k)
    (hc_pos : 0 < c) (hc_le : c ≤ maxCliqueFreeCard k G) :
    fractionalCliqueFreeCover k G ≤ (Fintype.card V : ℝ) / (c : ℝ) := by
  rw [fractionalCliqueFreeCover_eq_div_of_isVertexTransitive hvt hk]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hc_pos)
    (Nat.cast_le.mpr hc_le)

theorem top_isVertexTransitive {V : Type*} : (⊤ : SimpleGraph V).IsVertexTransitive := by
  classical
  exact fun u v ↦ ⟨SimpleGraph.Iso.completeGraph (Equiv.swap u v), Equiv.swap_apply_left u v⟩

/-- For any `k ≤ |V|`, the maximum `(k + 1)`-clique-free induced subgraph of `K_{|V|}` has size
`k`. -/
theorem maxCliqueFreeCard_top {V : Type*} [Fintype V] {k : ℕ} (hk : k ≤ Fintype.card V) :
    maxCliqueFreeCard k (⊤ : SimpleGraph V) = k := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun S hS ↦ ?_
    rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff] at hS
    by_contra hlt
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (by omega : k + 1 ≤ S.card)
    exact hS (Finset.coe_subset.mpr hts) ⟨SimpleGraph.IsClique.top _, htcard⟩
  · obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset V)) (by simpa using hk)
    have hS : S ∈ classSubgraphs (cliqueFreeGraphClass k) (⊤ : SimpleGraph V) := by
      rw [mem_classSubgraphs_iff, inGraphClass_cliqueFreeGraphClass_induce_iff]
      exact SimpleGraph.cliqueFreeOn_of_card_lt (G := (⊤ : SimpleGraph V))
        (by rw [hScard]; exact Nat.lt_succ_self k)
    exact hScard.symm.trans_le (card_le_maxCliqueFreeCard hS)

/-- Exact evaluation on complete graphs: for `1 ≤ k ≤ |V|`,
`fractionalCliqueFreeCover k (⊤ : SimpleGraph V) = |V| / k`. -/
theorem fractionalCliqueFreeCover_top {V : Type*} [Fintype V] {k : ℕ} (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ Fintype.card V) :
    fractionalCliqueFreeCover k (⊤ : SimpleGraph V) = (Fintype.card V : ℝ) / (k : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [fractionalCliqueFreeCover_eq_div_of_isVertexTransitive top_isVertexTransitive hk₁,
    maxCliqueFreeCard_top hk₂]
theorem mul_fractionalCliqueFreeCover_top {V : Type*} [Fintype V] {k : ℕ} (hk₁ : 1 ≤ k)
    (hk₂ : k ≤ Fintype.card V) :
    (k : ℝ) * fractionalCliqueFreeCover k (⊤ : SimpleGraph V) = (Fintype.card V : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fractionalCliqueFreeCover_top hk₁ hk₂, mul_div_cancel₀ _ hk_ne]

/-- Second-proof generalization: if `G` is `n`-colorable and `1 ≤ k ≤ n`, then
`fractionalCliqueFreeCover k G ≤ n / k` via homomorphism into `K_n`. -/
theorem fractionalCliqueFreeCover_le_div_of_colorable_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n k : ℕ} (hc : G.Colorable n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n) :
    fractionalCliqueFreeCover k G ≤ (n : ℝ) / (k : ℝ) := by
  obtain ⟨θ⟩ := hc
  exact (fractionalCliqueFreeCover_le_of_hom θ hk₁).trans_eq
    (by simpa using fractionalCliqueFreeCover_top (V := Fin n) hk₁ (by simpa using hk₂))

/-- If a finite simple graph `G` is `n`-colorable, then `fractionalCliqueFreeCover k G ≤ n / k`
for `1 ≤ k ≤ G.cliqueNum`. -/
theorem fractionalCliqueFreeCover_le_div_of_colorable {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n k : ℕ} (hc : G.Colorable n) (hk₁ : 1 ≤ k) (hk₂ : k ≤ G.cliqueNum) :
    fractionalCliqueFreeCover k G ≤ (n : ℝ) / (k : ℝ) := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  exact fractionalCliqueFreeCover_le_div_of_colorable_le hc hk₁
    (hk₂.trans (hs.card_eq ▸ hs.isClique.card_le_of_colorable hc))

end VertexTransitiveAndColorable

end Papers.arxiv_2012_11052
