module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Higgins, "Structural Equivalence
   in Graphs and Complete Skeletons", arXiv:2011.11839, https://arxiv.org/abs/2011.11839.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11839.StructuralEquivalence
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Complete Skeletons, True-Twin Partitions, and the Rank of `I + A(Γ)`

This module formalizes Section 4 of Jonathan Higgins, *"Structural Equivalence in Graphs and
Complete Skeletons"* (`arXiv:2011.11839`):

1. **Theorem 4.1**: any structural equivalence class containing an edge induces a complete
   subgraph (`isClique_structuralEquivClass_of_exists_adj`,
   `induce_structuralEquivClass_eq_top_of_exists_adj`), giving the clique/independent-set
   dichotomy.
2. **True twins, clique-modular reconfigurations, and conflation**: `TrueTwin`, `trueTwinSetoid`,
   `trueTwinClass`, `trueTwinPartition`, `IsCliqueModularPartition`, `CanConflate`,
   `conflatePartition`, `skeletonStructure`, `skeletonCliqueSize`, `skeletonStructure_substIso`.
3. **Minimality and Theorem 4.2**: coarseness (`card_quotient_trueTwinSetoid_le`), minimality
   (`IsCliqueModularPartition.not_canConflate_iff`), and `complete_skeleton_vertex_dichotomy`.
4. **Corollary 4.3, Theorem 4.4, and Figure 3**: `not_structurallyEquiv_of_skeletonStructure_adj`,
   `exists_skeletonStructure_iso_iff`, `fig3Graph`, `fig3SkeletonIso : skeletonStructure fig3Graph
   ≃g cycleGraph 4`, and `skeletonCliqueSize_fig3Graph`.
5. **Spectral rank theory (Theorem 4.5, Eq. (4)–(5), Lemma 4.6, Theorem 4.7)**:
   `eigenvalueMultiplicity_neg_one_eq_card_sub_rank`, skeleton rank invariance
   `rank_one_add_adjMatrix_eq_skeletonStructure`, `skeletonDeficit`, `Theorem 4.5`, `Theorem 4.7`,
   repaired `Lemma 4.6`, and a `pathGraph 5` counterexample to the reversed inequality.
-/

@[expose] public section

namespace Papers.arxiv_2011_11839

open SimpleGraph

/-! ### 1. Theorem 4.1: Clique / Independent-Set Dichotomy on Equivalence Classes -/

section Theorem41

variable {V : Type*} (G : SimpleGraph V)

/-- **Theorem 4.1**: if a structural equivalence class of `G`
contains at least one edge, then it is a clique of `G`. -/
theorem isClique_structuralEquivClass_of_exists_adj (v₀ : V)
    (h : ∃ a ∈ structuralEquivClass G v₀, ∃ b ∈ structuralEquivClass G v₀, G.Adj a b) :
    G.IsClique (structuralEquivClass G v₀) := by
  obtain ⟨a, ha, b, hb, hab⟩ := h
  have hstep : ∀ z ∈ structuralEquivClass G v₀, z ≠ a → G.Adj a z := by
    intro z hz hza
    rcases eq_or_ne z b with rfl | hzb; · exact hab
    · have hbz := structurallyEquiv_trans (structurallyEquiv_symm hb) hz
      exact ((structurallyEquiv_iff_forall_ne.mp hbz a hab.ne hza.symm).mp hab.symm).symm
  intro x hx y hy hxy
  rcases eq_or_ne x a with rfl | hxa; · exact hstep y hy hxy.symm
  · have hax := hstep x hx hxa
    rcases eq_or_ne y a with rfl | hya; · exact hax.symm
    · have hay := structurallyEquiv_trans (structurallyEquiv_symm ha) hy
      exact ((structurallyEquiv_iff_forall_ne.mp hay x hxa hxy).mp hax).symm

/-- **Theorem 4.1** (induced subgraph form): if a structural equivalence class of `G` contains an
edge, its induced subgraph is complete (`⊤`). -/
theorem induce_structuralEquivClass_eq_top_of_exists_adj (v₀ : V)
    (h : ∃ a ∈ structuralEquivClass G v₀, ∃ b ∈ structuralEquivClass G v₀, G.Adj a b) :
    G.induce (structuralEquivClass G v₀) = ⊤ :=
  SimpleGraph.induce_eq_top.mpr (isClique_structuralEquivClass_of_exists_adj G v₀ h)

/-- An induced subgraph `G.induce s` is edgeless (`⊥`) iff `s` is an independent set of `G`. -/
theorem induce_eq_bot_iff (s : Set V) : G.induce s = ⊥ ↔ G.IsIndepSet s := by
  rw [SimpleGraph.isIndepSet_iff]
  refine ⟨fun h u hu v hv _ hadj ↦ ?_, fun h ↦ ?_⟩
  · have h' : (G.induce s).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj; rw [h] at h'; exact h'
  · ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [comap_adj, Function.Embedding.coe_subtype, bot_adj, iff_false]
    exact fun hadj ↦ h hu hv hadj.ne hadj

/-- Every structural equivalence class of `G` is either a clique or an independent set. -/
theorem structuralEquivClass_isClique_or_isIndepSet (v₀ : V) :
    G.IsClique (structuralEquivClass G v₀) ∨ G.IsIndepSet (structuralEquivClass G v₀) := by
  by_cases h : ∃ a ∈ structuralEquivClass G v₀, ∃ b ∈ structuralEquivClass G v₀, G.Adj a b
  · exact Or.inl (isClique_structuralEquivClass_of_exists_adj G v₀ h)
  · right; intro a ha b hb _; push Not at h; exact h a ha b hb

/-- A structural equivalence class that is not a clique is an independent set. -/
theorem isIndepSet_structuralEquivClass_of_not_isClique (v₀ : V)
    (hn : ¬ G.IsClique (structuralEquivClass G v₀)) :
    G.IsIndepSet (structuralEquivClass G v₀) :=
  (structuralEquivClass_isClique_or_isIndepSet G v₀).resolve_left hn

end Theorem41

/-! ### 2. True Twins, Clique-Modular Reconfigurations, Conflation, and Complete Skeletons -/

section TrueTwinsAndSkeleton

variable {I V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Two vertices `u` and `v` of `G` are *true twins* (`TrueTwin G u v`) if `u = v` or they are
adjacent and structurally equivalent. -/
def TrueTwin (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ (G.Adj u v ∧ StructurallyEquiv G u v)

theorem trueTwin_def (G : SimpleGraph V) (u v : V) :
    TrueTwin G u v = (u = v ∨ (G.Adj u v ∧ StructurallyEquiv G u v)) := rfl

@[simp, grind =] theorem trueTwin_iff {u v : V} :
    TrueTwin G u v ↔ u = v ∨ (G.Adj u v ∧ StructurallyEquiv G u v) := Iff.rfl

/-- Closed-neighborhood characterization of `TrueTwin`: `u` and `v` are true twins iff they have
the same closed neighborhood `{w | w = u ∨ G.Adj u w} = {w | w = v ∨ G.Adj v w}`. -/
theorem trueTwin_iff_closedNeighbor {u v : V} :
    TrueTwin G u v ↔ ∀ w : V, (w = u ∨ G.Adj u w) ↔ (w = v ∨ G.Adj v w) := by
  constructor
  · rintro (rfl | ⟨huv, heq⟩) w; · rfl
    · by_cases hwu : w = u; · subst hwu; simp [huv.symm]
      · by_cases hwv : w = v; · subst hwv; simp [huv]
        · simp only [hwu, false_or, hwv]; exact structurallyEquiv_iff_forall_ne.mp heq w hwu hwv
  · intro h
    rcases (h v).mpr (Or.inl rfl) with rfl | huv; · exact Or.inl rfl
    · refine Or.inr ⟨huv, structurallyEquiv_iff_forall_ne.mpr fun w hwu hwv ↦ ?_⟩
      simpa only [hwu, false_or, hwv] using h w

/-- Decidability of `TrueTwin G u v` on finite graphs with decidable equality and adjacency. -/
instance instDecidableTrueTwin [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    Decidable (TrueTwin G u v) := decidable_of_iff' _ trueTwin_iff

theorem trueTwin_refl (G : SimpleGraph V) (u : V) : TrueTwin G u u := Or.inl rfl
theorem trueTwin_symm {u v : V} (h : TrueTwin G u v) : TrueTwin G v u :=
  trueTwin_iff_closedNeighbor.mpr fun w ↦ (trueTwin_iff_closedNeighbor.mp h w).symm
theorem trueTwin_trans {u v w : V} (huv : TrueTwin G u v) (hvw : TrueTwin G v w) :
    TrueTwin G u w := trueTwin_iff_closedNeighbor.mpr fun x ↦
  (trueTwin_iff_closedNeighbor.mp huv x).trans (trueTwin_iff_closedNeighbor.mp hvw x)

/-- `TrueTwin G` forms an equivalence relation on `V`. -/
theorem trueTwin_equivalence (G : SimpleGraph V) : Equivalence (TrueTwin G) :=
  ⟨trueTwin_refl G, fun h ↦ trueTwin_symm h, fun h₁ h₂ ↦ trueTwin_trans h₁ h₂⟩

theorem TrueTwin.structurallyEquiv {u v : V} (h : TrueTwin G u v) : StructurallyEquiv G u v :=
  h.elim (fun heq ↦ heq ▸ structurallyEquiv_refl G u) (fun ⟨_, heq⟩ ↦ heq)

/-- The `Setoid` on `V` defined by true-twin equivalence in `G`. -/
def trueTwinSetoid (G : SimpleGraph V) : Setoid V := ⟨TrueTwin G, trueTwin_equivalence G⟩

@[simp] theorem trueTwinSetoid_r {u v : V} : (trueTwinSetoid G).r u v ↔ TrueTwin G u v := Iff.rfl

/-- Decidability of `(trueTwinSetoid G).r` on finite graphs with decidable equality/adjacency. -/
instance instDecidableRelTrueTwinSetoid [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (trueTwinSetoid G).r := fun u v ↦ inferInstanceAs (Decidable (TrueTwin G u v))

/-- The true-twin equivalence class of a vertex `v` in `G`. -/
def trueTwinClass (G : SimpleGraph V) (v : V) : Set V := {w : V | TrueTwin G v w}

theorem trueTwinClass_def (G : SimpleGraph V) (v : V) :
    trueTwinClass G v = {w : V | TrueTwin G v w} := rfl
@[simp, grind =] theorem mem_trueTwinClass_iff {v w : V} :
    w ∈ trueTwinClass G v ↔ TrueTwin G v w := Iff.rfl

/-- The vertex partition of `G` indexed by `Quotient (trueTwinSetoid G)`. -/
def trueTwinPartition (G : SimpleGraph V) (c : Quotient (trueTwinSetoid G)) : Set V :=
  {v : V | Quotient.mk (trueTwinSetoid G) v = c}

theorem trueTwinPartition_def (G : SimpleGraph V) (c : Quotient (trueTwinSetoid G)) :
    trueTwinPartition G c = {v : V | Quotient.mk (trueTwinSetoid G) v = c} := rfl
@[simp, grind =] theorem mem_trueTwinPartition_iff {c : Quotient (trueTwinSetoid G)} {v : V} :
    v ∈ trueTwinPartition G c ↔ Quotient.mk (trueTwinSetoid G) v = c := Iff.rfl

theorem trueTwinPartition_mk (G : SimpleGraph V) (v : V) :
    trueTwinPartition G (Quotient.mk (trueTwinSetoid G) v) = trueTwinClass G v := by
  ext w; simp only [mem_trueTwinPartition_iff, mem_trueTwinClass_iff, Quotient.eq]
  exact ⟨trueTwin_symm, trueTwin_symm⟩

/-- Every part of `trueTwinPartition G` is a clique of `G`. -/
theorem isClique_trueTwinPartition (G : SimpleGraph V) (c : Quotient (trueTwinSetoid G)) :
    G.IsClique (trueTwinPartition G c) := fun _ hu _ hv huv ↦
  (Quotient.exact (hu.trans hv.symm)).elim (fun heq ↦ (huv heq).elim) fun ⟨hadj, _⟩ ↦ hadj

/-- `trueTwinPartition G` is a modular partition of `G`. -/
theorem isModularPartition_trueTwinPartition (G : SimpleGraph V) :
    G.IsModularPartition (trueTwinPartition G) := by
  refine ⟨fun c ↦ Quotient.inductionOn c fun v ↦ ⟨v, rfl⟩,
    fun c d hcd ↦ Set.disjoint_left.mpr fun v hvc hvd ↦ hcd (hvc.symm.trans hvd), ?_,
    fun c x hx u v hu hv ↦ ?_⟩
  · ext v; simp only [Set.mem_iUnion, mem_trueTwinPartition_iff, Set.mem_univ, iff_true]
    exact ⟨Quotient.mk (trueTwinSetoid G) v, rfl⟩
  · have htw : TrueTwin G u v := Quotient.exact (hu.trans hv.symm)
    have hxu : x ≠ u := fun h ↦ hx (h ▸ hu)
    have hxv : x ≠ v := fun h ↦ hx (h ▸ hv)
    simpa only [hxu, hxv, false_or, adj_comm] using trueTwin_iff_closedNeighbor.mp htw x

/-- A *clique-modular partition* (`RΓ`) of `G` is a modular partition `P` whose parts are all
cliques of `G`. -/
def IsCliqueModularPartition {I : Type*} (G : SimpleGraph V) (P : I → Set V) : Prop :=
  G.IsModularPartition P ∧ ∀ i, G.IsClique (P i)

theorem isCliqueModularPartition_def (G : SimpleGraph V) (P : I → Set V) :
    IsCliqueModularPartition G P = (G.IsModularPartition P ∧ ∀ i, G.IsClique (P i)) := rfl
@[grind =] theorem isCliqueModularPartition_iff {G : SimpleGraph V} {P : I → Set V} :
    IsCliqueModularPartition G P ↔ G.IsModularPartition P ∧ ∀ i, G.IsClique (P i) := Iff.rfl
theorem isCliqueModularPartition_trueTwinPartition (G : SimpleGraph V) :
    IsCliqueModularPartition G (trueTwinPartition G) :=
  ⟨isModularPartition_trueTwinPartition G, isClique_trueTwinPartition G⟩

/-- Two vertices `i` and `j` of a reconfiguration quotient `Q` can be *conflated* when they are
distinct, adjacent in `Q`, and structurally equivalent in `Q`. -/
def CanConflate (Q : SimpleGraph I) (i j : I) : Prop :=
  i ≠ j ∧ Q.Adj i j ∧ StructurallyEquiv Q i j

theorem canConflate_def (Q : SimpleGraph I) (i j : I) :
    CanConflate Q i j = (i ≠ j ∧ Q.Adj i j ∧ StructurallyEquiv Q i j) := rfl
@[simp, grind =] theorem canConflate_iff {Q : SimpleGraph I} {i j : I} :
    CanConflate Q i j ↔ i ≠ j ∧ Q.Adj i j ∧ StructurallyEquiv Q i j := Iff.rfl
theorem canConflate_iff_adj_and_structurallyEquiv {Q : SimpleGraph I} {i j : I} :
    CanConflate Q i j ↔ Q.Adj i j ∧ StructurallyEquiv Q i j :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨Q.ne_of_adj h.1, h⟩⟩
theorem canConflate_symm {Q : SimpleGraph I} {i j : I} (h : CanConflate Q i j) :
    CanConflate Q j i := ⟨h.1.symm, h.2.1.symm, structurallyEquiv_symm h.2.2⟩

/-- Merging part `j` into part `i` of `P : I → Set V`, indexed by `{k : I // k ≠ j}`. -/
def conflatePartition (P : I → Set V) (i j : I) (k : {k : I // k ≠ j}) : Set V :=
  {v : V | v ∈ P k.1 ∨ (k.1 = i ∧ v ∈ P j)}

theorem conflatePartition_def (P : I → Set V) (i j : I) (k : {k : I // k ≠ j}) :
    conflatePartition P i j k = {v : V | v ∈ P k.1 ∨ (k.1 = i ∧ v ∈ P j)} := rfl
@[simp, grind =] theorem mem_conflatePartition_iff {P : I → Set V} {i j : I}
    {k : {k : I // k ≠ j}} {v : V} :
    v ∈ conflatePartition P i j k ↔ v ∈ P k.1 ∨ (k.1 = i ∧ v ∈ P j) := Iff.rfl
theorem conflatePartition_apply_eq (P : I → Set V) {i j : I} (hij : i ≠ j) :
    conflatePartition P i j ⟨i, hij⟩ = P i ∪ P j := by ext v; simp
theorem conflatePartition_apply_of_ne (P : I → Set V) {i j : I} {k : {k : I // k ≠ j}}
    (hki : k.1 ≠ i) : conflatePartition P i j k = P k.1 := by ext v; simp [hki]

/-- Conflating two conflatable parts `i, j` in a clique-modular partition produces another
clique-modular partition. -/
theorem isCliqueModularPartition_conflatePartition {P : I → Set V}
    (hP : IsCliqueModularPartition G P) {i j : I}
    (hconfl : CanConflate (G.modularQuotient P) i j) :
    IsCliqueModularPartition G (conflatePartition P i j) := by
  obtain ⟨hij, hadj, heq⟩ := hconfl
  have hadj_all := (hP.1.modularQuotient_adj_iff_forall hij).mp hadj
  refine ⟨⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_, ?_,
    fun k x hx u v hu hv ↦ ?_⟩, fun k u hu v hv huv ↦ ?_⟩
  · obtain ⟨v, hv⟩ := hP.1.nonempty k.1; exact ⟨v, Or.inl hv⟩
  · have hne1 : k₁.1 ≠ k₂.1 := fun h ↦ hne (Subtype.ext h)
    rcases hv₁ with hv₁ | ⟨rfl, hvj₁⟩ <;> rcases hv₂ with hv₂ | ⟨hk₂, hvj₂⟩
    · exact Set.disjoint_left.mp (hP.1.disjoint hne1) hv₁ hv₂
    · exact Set.disjoint_left.mp (hP.1.disjoint k₁.2) hv₁ hvj₂
    · exact Set.disjoint_left.mp (hP.1.disjoint k₂.2.symm) hvj₁ hv₂
    · exact hne1 hk₂.symm
  · ext v; simp only [Set.mem_iUnion, mem_conflatePartition_iff, Set.mem_univ, iff_true]
    obtain ⟨m, hm, -⟩ := hP.1.exists_unique_mem v
    by_cases hmj : m = j; · subst hmj; exact ⟨⟨i, hij⟩, Or.inr ⟨rfl, hm⟩⟩
    · exact ⟨⟨m, hmj⟩, Or.inl hm⟩
  · obtain ⟨m, hxm, -⟩ := hP.1.exists_unique_mem x
    rcases eq_or_ne k.1 i with hki | hki
    · have hxPi : x ∉ P i := fun h ↦ hx (Or.inl (hki ▸ h))
      have hxPj : x ∉ P j := fun h ↦ hx (Or.inr ⟨hki, h⟩)
      have hmi : m ≠ i := fun h ↦ hxPi (h ▸ hxm); have hmj : m ≠ j := fun h ↦ hxPj (h ▸ hxm)
      have hm_eq := structurallyEquiv_iff_forall_ne.mp heq m hmi hmj
      have hexAdj : ∀ {a : I} {y : V}, a ≠ m → y ∈ P a →
          (G.Adj x y ↔ (G.modularQuotient P).Adj a m) := fun {a y} ham hy ↦
        ⟨fun h ↦ ⟨ham, y, hy, x, hxm, h.symm⟩,
          fun h ↦ ((hP.1.modularQuotient_adj_iff_forall ham).mp h y hy x hxm).symm⟩
      rcases hu with hui | ⟨_, huj⟩ <;> rcases hv with hvi | ⟨_, hvj⟩
      · exact hP.1.isModule k.1 (fun h ↦ hx (Or.inl h)) hui hvi
      · rw [hexAdj hmi.symm (hki ▸ hui), hexAdj hmj.symm hvj]; exact hm_eq
      · rw [hexAdj hmj.symm huj, hexAdj hmi.symm (hki ▸ hvi)]; exact hm_eq.symm
      · exact hP.1.isModule j hxPj huj hvj
    · rw [conflatePartition_apply_of_ne P hki] at hx hu hv; exact hP.1.isModule k.1 hx hu hv
  · rcases eq_or_ne k.1 i with hki | hki
    · rcases hu with hui | ⟨_, huj⟩ <;> rcases hv with hvi | ⟨_, hvj⟩
      · exact hP.2 k.1 hui hvi huv
      · rw [hki] at hui; exact hadj_all u hui v hvj
      · rw [hki] at hvi; exact (hadj_all v hvi u huj).symm
      · exact hP.2 j huj hvj huv
    · rw [conflatePartition_apply_of_ne P hki] at hu hv; exact hP.2 k.1 hu hv huv

/-- The quotient graph of a conflated partition drops part `j` while preserving edges at `i`. -/
theorem modularQuotient_conflatePartition_adj {P : I → Set V} {i j : I}
    (hconfl : CanConflate (G.modularQuotient P) i j) (k₁ k₂ : {k : I // k ≠ j}) :
    (G.modularQuotient (conflatePartition P i j)).Adj k₁ k₂ ↔
      (G.modularQuotient P).Adj k₁.1 k₂.1 := by
  obtain ⟨_, _, heq⟩ := hconfl
  rcases eq_or_ne k₁ k₂ with rfl | hne; · simp
  · have hne1 : k₁.1 ≠ k₂.1 := fun h ↦ hne (Subtype.ext h)
    rw [modularQuotient_adj]
    refine ⟨fun ⟨_, u, hu, v, hv, hadj⟩ ↦ ?_, fun ⟨_, u, hu, v, hv, hadj⟩ ↦
      ⟨hne, u, Or.inl hu, v, Or.inl hv, hadj⟩⟩
    rcases hu with hu1 | ⟨h1i, huj⟩ <;> rcases hv with hv1 | ⟨h2i, hvj⟩
    · exact ⟨hne1, u, hu1, v, hv1, hadj⟩
    · have hjk : (G.modularQuotient P).Adj j k₁.1 := ⟨k₁.2.symm, v, hvj, u, hu1, hadj.symm⟩
      rw [h2i]
      exact ((structurallyEquiv_iff_forall_ne.mp heq k₁.1 (h2i ▸ hne1) k₁.2).mpr hjk).symm
    · have hjk : (G.modularQuotient P).Adj j k₂.1 := ⟨k₂.2.symm, u, huj, v, hv1, hadj⟩
      rw [h1i]
      exact (structurallyEquiv_iff_forall_ne.mp heq k₂.1 (h1i ▸ hne1.symm) k₂.2).mpr hjk
    · exact (hne1 (h1i.trans h2i.symm)).elim

/-- Conflation strictly reduces the number of parts when `I` is finite. -/
theorem card_conflateIndex_lt [Finite I] (j : I) :
    Nat.card {k : I // k ≠ j} < Nat.card I := by
  classical
  have := Fintype.ofFinite I
  have hpos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have heq : Fintype.card {k : I // k ≠ j} = ({j} : Finset I)ᶜ.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun k ↦ ⟨k.1, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr k.2)⟩
        invFun := fun k ↦ ⟨k.1, Finset.notMem_singleton.mp (Finset.mem_compl.mp k.2)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [heq, Finset.card_compl, Finset.card_singleton]; exact Nat.sub_lt hpos Nat.one_pos

/-- The *complete skeleton structure* `SΩ(Γ)` of `G : SimpleGraph V`, realized as the modular
quotient of `G` by its true-twin partition. -/
def skeletonStructure (G : SimpleGraph V) : SimpleGraph (Quotient (trueTwinSetoid G)) :=
  G.modularQuotient (trueTwinPartition G)

theorem skeletonStructure_def (G : SimpleGraph V) :
    skeletonStructure G = G.modularQuotient (trueTwinPartition G) := rfl

/-- Adjacency characterization in `skeletonStructure G` on quotient classes `⟦u⟧, ⟦v⟧`. -/
@[simp, grind =] theorem skeletonStructure_adj_mk {u v : V} :
    (skeletonStructure G).Adj (Quotient.mk (trueTwinSetoid G) u)
      (Quotient.mk (trueTwinSetoid G) v) ↔ ¬ TrueTwin G u v ∧ G.Adj u v := by
  rw [skeletonStructure_def]
  by_cases heq : Quotient.mk (trueTwinSetoid G) u = Quotient.mk (trueTwinSetoid G) v
  · have htw : TrueTwin G u v := Quotient.exact heq
    simp only [modularQuotient_adj, heq, ne_eq, not_true_eq_false, false_and, false_iff, not_and]
    exact fun h _ ↦ h htw
  · have hntw : ¬ TrueTwin G u v := fun h ↦ heq (Quotient.sound h)
    rw [(isModularPartition_trueTwinPartition G).modularQuotient_adj_iff_forall heq]
    simp only [hntw, not_false_eq_true, true_and]
    refine ⟨fun hall ↦ hall u rfl v rfl, fun hadj a ha b hb ↦ ?_⟩
    have h1 : G.Adj a v := by
      rcases eq_or_ne u a with rfl | hne; · exact hadj
      · have hua : TrueTwin G u a := Quotient.exact ha.symm
        have ⟨_, hs⟩ := hua.resolve_left hne
        exact (structurallyEquiv_iff_forall_ne.mp hs v hadj.ne.symm
          (fun h ↦ hntw (h ▸ hua))).mp hadj
    rcases eq_or_ne v b with rfl | hne; · exact h1
    · have hvb : TrueTwin G v b := Quotient.exact hb.symm
      have ⟨_, hs⟩ := hvb.resolve_left hne
      have han' : a ≠ b := fun h ↦
        hntw (trueTwin_trans (Quotient.exact ha.symm) (h ▸ trueTwin_symm hvb))
      exact ((structurallyEquiv_iff_forall_ne.mp hs a h1.ne han').mp h1.symm).symm

/-- Alternative adjacency characterization in `skeletonStructure G`: adjacent iff `G.Adj u v` and
`¬ StructurallyEquiv G u v`. -/
theorem skeletonStructure_adj_mk_iff_not_structurallyEquiv {u v : V} :
    (skeletonStructure G).Adj (Quotient.mk (trueTwinSetoid G) u)
      (Quotient.mk (trueTwinSetoid G) v) ↔ G.Adj u v ∧ ¬ StructurallyEquiv G u v := by
  rw [skeletonStructure_adj_mk]
  exact ⟨fun ⟨hntw, hadj⟩ ↦ ⟨hadj, fun heq ↦ hntw (Or.inr ⟨hadj, heq⟩)⟩,
    fun ⟨hadj, hneq⟩ ↦ ⟨fun h ↦ h.elim (fun heq ↦ hadj.ne heq) fun ⟨_, hs⟩ ↦ hneq hs, hadj⟩⟩

/-- Decidability of adjacency in `skeletonStructure G` on finite graphs with decidable equality
and adjacency. -/
instance instDecidableRelSkeletonStructureAdj [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (skeletonStructure G).Adj := fun c d ↦
  Quotient.recOnSubsingleton₂ c d fun _ _ ↦ decidable_of_iff' _ skeletonStructure_adj_mk

/-- The clique size `a` of `K_a` represented by vertex `c` of the complete skeleton `Ω(Γ)`. -/
noncomputable def skeletonCliqueSize (G : SimpleGraph V) (c : Quotient (trueTwinSetoid G)) : ℕ :=
  Nat.card (trueTwinPartition G c)

theorem skeletonCliqueSize_def (G : SimpleGraph V) (c : Quotient (trueTwinSetoid G)) :
    skeletonCliqueSize G c = Nat.card (trueTwinPartition G c) := rfl

/-- On a finite graph, every vertex of `Ω(Γ)` represents a nonempty clique `K_a` (`a > 0`). -/
theorem skeletonCliqueSize_pos [Finite V] (G : SimpleGraph V)
    (c : Quotient (trueTwinSetoid G)) : 0 < skeletonCliqueSize G c := by
  obtain ⟨v, hv⟩ := (isModularPartition_trueTwinPartition G).nonempty c
  exact Nat.card_pos_iff.mpr ⟨⟨v, hv⟩, Subtype.finite⟩

/-- Gallai substitution: substituting `K_a` at each `c` of `SΩ(Γ)` reconstructs `G`. -/
noncomputable def skeletonStructure_substIso (G : SimpleGraph V) :
    (skeletonStructure G).subst (fun c ↦ (⊤ : SimpleGraph (trueTwinPartition G c))) ≃g G :=
  RelIso.trans
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        rintro ⟨c, u⟩ ⟨d, v⟩
        rcases eq_or_ne c d with rfl | hcd
        · simp [SimpleGraph.induce_eq_top.mpr (isClique_trueTwinPartition G c)]
        · simp [subst_adj_mk_of_ne hcd, skeletonStructure_def] }
    (isModularPartition_trueTwinPartition G).substIso

@[simp] theorem skeletonStructure_substIso_apply (G : SimpleGraph V)
    (x : Σ c : Quotient (trueTwinSetoid G), trueTwinPartition G c) :
    skeletonStructure_substIso G x = x.2.1 := rfl

end TrueTwinsAndSkeleton

/-! ### 3. Minimality of Complete Skeletons and Theorem 4.2 -/

section MinimalityAndTheorem42

variable {I V : Type*} {G : SimpleGraph V}

/-- Every pair of vertices in the same part of a clique-modular partition are true twins. -/
theorem IsCliqueModularPartition.trueTwin_of_mem {P : I → Set V}
    (hP : IsCliqueModularPartition G P) {i : I} {u v : V} (hu : u ∈ P i) (hv : v ∈ P i) :
    TrueTwin G u v := by
  rcases eq_or_ne u v with rfl | huv; · exact trueTwin_refl G u
  · refine Or.inr ⟨hP.2 i hu hv huv, structurallyEquiv_iff_forall_ne.mpr fun w hwu hwv ↦ ?_⟩
    by_cases hwi : w ∈ P i
    · exact ⟨fun _ ↦ hP.2 i hv hwi hwv.symm, fun _ ↦ hP.2 i hu hwi hwu.symm⟩
    · exact (hP.1.isModule i).adj_iff_left hwi hu hv

/-- Canonical quotient map sending each part index `i : I` of a clique-modular partition to the
unique true-twin equivalence class containing `P i`. -/
noncomputable def IsCliqueModularPartition.toTrueTwinQuotient {P : I → Set V}
    (hP : IsCliqueModularPartition G P) (i : I) : Quotient (trueTwinSetoid G) :=
  Quotient.mk (trueTwinSetoid G) (hP.1.nonempty i).some

theorem IsCliqueModularPartition.toTrueTwinQuotient_eq_mk_of_mem {P : I → Set V}
    (hP : IsCliqueModularPartition G P) {i : I} {v : V} (hv : v ∈ P i) :
    hP.toTrueTwinQuotient i = Quotient.mk (trueTwinSetoid G) v :=
  Quotient.sound (hP.trueTwin_of_mem (hP.1.nonempty i).some_mem hv)

theorem IsCliqueModularPartition.subset_trueTwinPartition {P : I → Set V}
    (hP : IsCliqueModularPartition G P) (i : I) :
    P i ⊆ trueTwinPartition G (hP.toTrueTwinQuotient i) :=
  fun _ hv ↦ (hP.toTrueTwinQuotient_eq_mk_of_mem hv).symm

theorem IsCliqueModularPartition.toTrueTwinQuotient_surjective {P : I → Set V}
    (hP : IsCliqueModularPartition G P) : Function.Surjective hP.toTrueTwinQuotient := fun c ↦
  Quotient.inductionOn c fun v ↦
    let ⟨i, hi, _⟩ := hP.1.exists_unique_mem v
    ⟨i, hP.toTrueTwinQuotient_eq_mk_of_mem hi⟩

/-- Coarseness / minimality: `trueTwinPartition G` has at most as many parts as any clique-modular
partition `P` of `G` when `I` is finite. -/
theorem IsCliqueModularPartition.card_quotient_trueTwinSetoid_le [Finite I] {P : I → Set V}
    (hP : IsCliqueModularPartition G P) :
    Nat.card (Quotient (trueTwinSetoid G)) ≤ Nat.card I := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofSurjective _ hP.toTrueTwinQuotient_surjective
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective _ hP.toTrueTwinQuotient_surjective

/-- Two parts `P i` and `P j` in a clique-modular partition can be conflated iff `i ≠ j` and they
lie in the same true-twin class. -/
theorem IsCliqueModularPartition.canConflate_iff_ne_and_toTrueTwinQuotient_eq {P : I → Set V}
    (hP : IsCliqueModularPartition G P) (i j : I) :
    CanConflate (G.modularQuotient P) i j ↔
      i ≠ j ∧ hP.toTrueTwinQuotient i = hP.toTrueTwinQuotient j := by
  obtain ⟨u, hu⟩ := hP.1.nonempty i; obtain ⟨v, hv⟩ := hP.1.nonempty j
  have hqAdj : ∀ {a b : I} {x y : V}, a ≠ b → x ∈ P a → y ∈ P b →
      (G.Adj x y ↔ (G.modularQuotient P).Adj a b) := fun {_ _ _ _} hab hx hy ↦
    ⟨fun h ↦ ⟨hab, _, hx, _, hy, h⟩,
      fun h ↦ (hP.1.modularQuotient_adj_iff_forall hab).mp h _ hx _ hy⟩
  constructor
  · rintro ⟨hij, hadj, heq⟩; refine ⟨hij, ?_⟩
    rw [hP.toTrueTwinQuotient_eq_mk_of_mem hu, hP.toTrueTwinQuotient_eq_mk_of_mem hv]
    refine Quotient.sound (Or.inr ⟨(hP.1.modularQuotient_adj_iff_forall hij).mp hadj u hu v hv,
      structurallyEquiv_iff_forall_ne.mpr fun w hwu hwv ↦ ?_⟩)
    obtain ⟨k, hwk, -⟩ := hP.1.exists_unique_mem w
    by_cases hki : k = i
    · subst hki; exact ⟨fun _ ↦ ((hP.1.modularQuotient_adj_iff_forall hij).mp
        hadj w hwk v hv).symm, fun _ ↦ hP.2 k hu hwk hwu.symm⟩
    · by_cases hkj : k = j
      · subst hkj; exact ⟨fun _ ↦ hP.2 k hv hwk hwv.symm,
          fun _ ↦ (hP.1.modularQuotient_adj_iff_forall hij).mp hadj u hu w hwk⟩
      · rw [hqAdj (Ne.symm hki) hu hwk, hqAdj (Ne.symm hkj) hv hwk]
        exact structurallyEquiv_iff_forall_ne.mp heq k hki hkj
  · rintro ⟨hij, hq⟩
    rw [hP.toTrueTwinQuotient_eq_mk_of_mem hu, hP.toTrueTwinQuotient_eq_mk_of_mem hv] at hq
    have htw : TrueTwin G u v := Quotient.exact hq
    rcases htw with h | ⟨hadj, heq⟩
    · exact (hP.1.ne_of_mem_of_ne hij hu hv h).elim
    · refine ⟨hij, ⟨hij, u, hu, v, hv, hadj⟩,
        structurallyEquiv_iff_forall_ne.mpr fun k hki hkj ↦ ?_⟩
      obtain ⟨w, hw⟩ := hP.1.nonempty k
      rw [← hqAdj (Ne.symm hki) hu hw, ← hqAdj (Ne.symm hkj) hv hw]
      exact structurallyEquiv_iff_forall_ne.mp heq w
        (hP.1.ne_of_mem_of_ne hki hw hu) (hP.1.ne_of_mem_of_ne hkj hw hv)

/-- **Corollary 4.3**: no two adjacent
vertices in `skeletonStructure G` are structurally equivalent. -/
theorem not_structurallyEquiv_of_skeletonStructure_adj {c d : Quotient (trueTwinSetoid G)}
    (hadj : (skeletonStructure G).Adj c d) : ¬ StructurallyEquiv (skeletonStructure G) c d := by
  intro heq
  obtain ⟨hne, hq⟩ :=
    ((isCliqueModularPartition_trueTwinPartition G).canConflate_iff_ne_and_toTrueTwinQuotient_eq
      c d).mp ⟨(skeletonStructure G).ne_of_adj hadj, hadj, heq⟩
  have hid : ∀ x, (isCliqueModularPartition_trueTwinPartition G).toTrueTwinQuotient x = x :=
    fun x ↦ Quotient.inductionOn x fun v ↦
      (isCliqueModularPartition_trueTwinPartition G).toTrueTwinQuotient_eq_mk_of_mem (v := v) rfl
  rw [hid c, hid d] at hq; exact hne hq

/-- Minimality: `P` has no conflatable pair iff an isomorphism
`e : G.modularQuotient P ≃g skeletonStructure G` identifies `P i = trueTwinPartition G (e i)`. -/
theorem IsCliqueModularPartition.not_canConflate_iff {P : I → Set V}
    (hP : IsCliqueModularPartition G P) :
    (∀ i j : I, ¬ CanConflate (G.modularQuotient P) i j) ↔
      ∃ e : G.modularQuotient P ≃g skeletonStructure G,
        ∀ i : I, P i = trueTwinPartition G (e i) := by
  constructor
  · intro hnone
    have hinj : Function.Injective hP.toTrueTwinQuotient := fun i j hq ↦ by
      by_contra hij
      exact hnone i j ((hP.canConflate_iff_ne_and_toTrueTwinQuotient_eq i j).mpr ⟨hij, hq⟩)
    let eqv := Equiv.ofBijective hP.toTrueTwinQuotient ⟨hinj, hP.toTrueTwinQuotient_surjective⟩
    have hparts : ∀ i : I, P i = trueTwinPartition G (eqv i) := fun i ↦
      Set.Subset.antisymm (hP.subset_trueTwinPartition i) fun v hv ↦
        let ⟨k, hvk, _⟩ := hP.1.exists_unique_mem v
        hinj ((hP.toTrueTwinQuotient_eq_mk_of_mem hvk).trans hv) ▸ hvk
    exact ⟨{ toEquiv := eqv
             map_rel_iff' := fun {i j} ↦ by
               simp only [skeletonStructure_def, modularQuotient_adj, eqv.injective.ne_iff,
                 hparts i, hparts j] }, hparts⟩
  · rintro ⟨e, -⟩ i j ⟨-, hadj, heq⟩
    exact not_structurallyEquiv_of_skeletonStructure_adj (e.map_rel_iff.mpr hadj)
      ((iso_structurallyEquiv_iff e).mp heq)

/-- **Theorem 4.2** (clique case): when `structuralEquivClass G v` is a clique, the true-twin
part of `v` in `Ω(Γ)` equals the entire structural equivalence class of `v`. -/
theorem trueTwinPartition_eq_structuralEquivClass_of_isClique (v : V)
    (hc : G.IsClique (structuralEquivClass G v)) :
    trueTwinPartition G (Quotient.mk (trueTwinSetoid G) v) = structuralEquivClass G v := by
  rw [trueTwinPartition_mk]; ext w
  simp only [mem_trueTwinClass_iff, mem_structuralEquivClass_iff]
  refine ⟨TrueTwin.structurallyEquiv, fun hw ↦ ?_⟩
  rcases eq_or_ne v w with rfl | hvw
  · exact trueTwin_refl G v
  · exact Or.inr ⟨hc (structurallyEquiv_refl G v) hw hvw, hw⟩

/-- **Theorem 4.2** (independent case): if `structuralEquivClass G v` is not a clique, it is a
nontrivial independent set of singleton `K_1` parts with identical neighbors in `SΩ(Γ)`. -/
theorem trueTwinPartition_eq_singleton_of_not_isClique (v : V)
    (hn : ¬ G.IsClique (structuralEquivClass G v)) :
    trueTwinPartition G (Quotient.mk (trueTwinSetoid G) v) = {v} ∧
      (structuralEquivClass G v).Nontrivial ∧ G.IsIndepSet (structuralEquivClass G v) ∧
      ∀ w ∈ structuralEquivClass G v,
        (skeletonStructure G).neighborSet (Quotient.mk (trueTwinSetoid G) w) =
          (skeletonStructure G).neighborSet (Quotient.mk (trueTwinSetoid G) v) := by
  have hind := isIndepSet_structuralEquivClass_of_not_isClique G v hn
  have hntriv : (structuralEquivClass G v).Nontrivial := by
    by_contra hsub; rw [Set.not_nontrivial_iff] at hsub
    exact hn (SimpleGraph.IsClique.of_subsingleton hsub)
  refine ⟨?_, hntriv, hind, fun w hw ↦ ?_⟩
  · rw [trueTwinPartition_mk]; ext x
    simp only [mem_trueTwinClass_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun hxv ↦ hxv ▸ trueTwin_refl G v⟩
    rcases h with rfl | ⟨hadj, hx⟩; · rfl
    · exact (hind (structurallyEquiv_refl G v) hx hadj.ne hadj).elim
  · ext d; refine Quotient.inductionOn d fun z ↦ ?_
    simp only [mem_neighborSet, skeletonStructure_adj_mk_iff_not_structurallyEquiv]
    by_cases hzv : z = v
    · have hnwv : ¬ G.Adj w v := by
        by_cases hwv : w = v
        · rw [hwv]; exact G.loopless.irrefl v
        · exact fun h ↦ hind hw (structurallyEquiv_refl G v) hwv h
      rw [hzv]; simp [hnwv]
    · by_cases hzw : z = w
      · have hnvw : ¬ G.Adj v w := fun h ↦
          hind (structurallyEquiv_refl G v) hw (fun hvw ↦ hzv (hzw.trans hvw.symm)) h
        rw [hzw]; simp [hnvw]
      · have h1 := structurallyEquiv_iff_forall_ne.mp (structurallyEquiv_symm hw) z hzw hzv
        have h2 : StructurallyEquiv G w z ↔ StructurallyEquiv G v z :=
          ⟨fun h ↦ structurallyEquiv_trans hw h,
            fun h ↦ structurallyEquiv_trans (structurallyEquiv_symm hw) h⟩
        rw [h1, h2]

/-- **Theorem 4.2**: every vertex of `Ω(Γ)` is either a
full structural equivalence class (when the class is a clique) or a singleton `K_1` inside a
nontrivial independent equivalence class whose members share identical neighbors in `SΩ(Γ)`. -/
theorem complete_skeleton_vertex_dichotomy (v : V) :
    (G.IsClique (structuralEquivClass G v) ∧
      trueTwinPartition G (Quotient.mk (trueTwinSetoid G) v) = structuralEquivClass G v) ∨
    (¬ G.IsClique (structuralEquivClass G v) ∧
      trueTwinPartition G (Quotient.mk (trueTwinSetoid G) v) = {v} ∧
      (structuralEquivClass G v).Nontrivial ∧ G.IsIndepSet (structuralEquivClass G v) ∧
      ∀ w ∈ structuralEquivClass G v,
        (skeletonStructure G).neighborSet (Quotient.mk (trueTwinSetoid G) w) =
          (skeletonStructure G).neighborSet (Quotient.mk (trueTwinSetoid G) v)) := by
  by_cases hc : G.IsClique (structuralEquivClass G v)
  · exact Or.inl ⟨hc, trueTwinPartition_eq_structuralEquivClass_of_isClique v hc⟩
  · exact Or.inr ⟨hc, trueTwinPartition_eq_singleton_of_not_isClique v hc⟩

end MinimalityAndTheorem42

/-! ### 4. Theorem 4.4: Characterization of Complete Skeleton Structures -/

section Theorem44

universe u

/-- Self-isomorphism `H ≃g skeletonStructure H` when `H` has no adjacent equivalent vertices. -/
def isoSkeletonStructureSelf {V : Type*} (H : SimpleGraph V)
    (h : ∀ u v : V, H.Adj u v → ¬ StructurallyEquiv H u v) : H ≃g skeletonStructure H where
  toFun := Quotient.mk (trueTwinSetoid H)
  invFun := Quotient.lift id fun u v htw ↦
    htw.elim id fun ⟨hadj, heq⟩ ↦ (h u v hadj heq).elim
  left_inv _ := rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl
  map_rel_iff' {u v} := by
    change (skeletonStructure H).Adj (Quotient.mk (trueTwinSetoid H) u)
      (Quotient.mk (trueTwinSetoid H) v) ↔ H.Adj u v
    rw [skeletonStructure_adj_mk_iff_not_structurallyEquiv]
    exact ⟨fun ⟨hadj, _⟩ ↦ hadj, fun hadj ↦ ⟨hadj, h u v hadj⟩⟩

@[simp] theorem isoSkeletonStructureSelf_apply {V : Type*} (H : SimpleGraph V)
    (h : ∀ u v : V, H.Adj u v → ¬ StructurallyEquiv H u v) (v : V) :
    isoSkeletonStructureSelf H h v = Quotient.mk (trueTwinSetoid H) v := rfl

/-- **Theorem 4.4**: `H` is isomorphic to
`skeletonStructure Γ` for some `Γ` iff `H` has no adjacent structurally equivalent vertices. -/
theorem exists_skeletonStructure_iso_iff {V : Type u} (H : SimpleGraph V) :
    (∃ (W : Type u) (Γ : SimpleGraph W), Nonempty (H ≃g skeletonStructure Γ)) ↔
      ∀ u v : V, H.Adj u v → ¬ StructurallyEquiv H u v := by
  constructor
  · rintro ⟨W, Γ, ⟨e⟩⟩ u v hadj heq
    exact not_structurallyEquiv_of_skeletonStructure_adj (e.map_rel_iff.mpr hadj)
      ((iso_structurallyEquiv_iff e).mp heq)
  · exact fun h ↦ ⟨V, H, ⟨isoSkeletonStructureSelf H h⟩⟩

end Theorem44

/-! ### 5. Figure 3 Witness -/

section Figure3Witness

/-- The 8-vertex graph `Γ` in Figure 3: `{0, 1, 2}` and `{5, 6, 7}` are triangles (`K_3`), and
`{3, 4}` is an independent pair joined completely to `{0, 1, 2, 5, 6, 7}`. -/
def fig3Graph : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧
    ((u.val ≤ 2 ∧ v.val ≤ 2) ∨ (5 ≤ u.val ∧ 5 ≤ v.val) ∨
      ((u = 3 ∨ u = 4) ∧ (v.val ≤ 2 ∨ 5 ≤ v.val)) ∨
      ((v = 3 ∨ v = 4) ∧ (u.val ≤ 2 ∨ 5 ≤ u.val)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidability of adjacency in `fig3Graph`. -/
instance instDecidableRelFig3GraphAdj : DecidableRel fig3Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧
    ((u.val ≤ 2 ∧ v.val ≤ 2) ∨ (5 ≤ u.val ∧ 5 ≤ v.val) ∨
      ((u = 3 ∨ u = 4) ∧ (v.val ≤ 2 ∨ 5 ≤ v.val)) ∨
      ((v = 3 ∨ v = 4) ∧ (u.val ≤ 2 ∨ 5 ≤ u.val)))))

/-- Block projection of `fig3Graph` onto the 4-cycle `Fin 4`. -/
def fig3Block (v : Fin 8) : Fin 4 :=
  if v.val ≤ 2 then 0 else if v = 3 then 1 else if 5 ≤ v.val then 2 else 3

theorem fig3Graph_trueTwin_iff_block_eq :
    ∀ u v : Fin 8, TrueTwin fig3Graph u v ↔ fig3Block u = fig3Block v := by decide

theorem fig3Graph_adj_iff_block_cycle :
    ∀ u v : Fin 8, (fig3Graph.Adj u v ∧ ¬ StructurallyEquiv fig3Graph u v) ↔
      (cycleGraph 4).Adj (fig3Block u) (fig3Block v) := by decide

/-- Explicit isomorphism `skeletonStructure fig3Graph ≃g cycleGraph 4` realizing Figure 3. -/
def fig3SkeletonIso : skeletonStructure fig3Graph ≃g cycleGraph 4 where
  toFun := Quotient.lift fig3Block fun u v h ↦ (fig3Graph_trueTwin_iff_block_eq u v).mp h
  invFun | 0 => ⟦0⟧ | 1 => ⟦3⟧ | 2 => ⟦5⟧ | 3 => ⟦4⟧
  left_inv q := Quotient.inductionOn q fun u ↦ by
    fin_cases u <;> exact Quotient.sound ((fig3Graph_trueTwin_iff_block_eq _ _).mpr rfl)
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {c d} := Quotient.inductionOn₂ c d fun u v ↦ by
    change (cycleGraph 4).Adj (fig3Block u) (fig3Block v) ↔
      (skeletonStructure fig3Graph).Adj ⟦u⟧ ⟦v⟧
    rw [skeletonStructure_adj_mk_iff_not_structurallyEquiv]
    exact (fig3Graph_adj_iff_block_cycle u v).symm

/-- The complete skeleton structure of `fig3Graph` is isomorphic to `cycleGraph 4` (`C_4`). -/
theorem skeletonStructure_fig3Graph_iso_cycleGraph_four :
    Nonempty (skeletonStructure fig3Graph ≃g cycleGraph 4) := ⟨fig3SkeletonIso⟩

private lemma card_trueTwinPartition_fig3Graph (r : Fin 8) (n : ℕ)
    (h : Fintype.card {u : Fin 8 // fig3Block u = fig3Block r} = n) :
    skeletonCliqueSize fig3Graph (Quotient.mk (trueTwinSetoid fig3Graph) r) = n := by
  rw [skeletonCliqueSize_def, trueTwinPartition_mk]
  have heqv : trueTwinClass fig3Graph r ≃ {u : Fin 8 // fig3Block u = fig3Block r} :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨u, ((fig3Graph_trueTwin_iff_block_eq r u).mp hu).symm⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨u, (fig3Graph_trueTwin_iff_block_eq r u).mpr hu.symm⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr heqv, Nat.card_eq_fintype_card, h]

/-- The four complete-skeleton vertices of `fig3Graph` have clique sizes `3, 1, 3, 1`. -/
theorem skeletonCliqueSize_fig3Graph :
    skeletonCliqueSize fig3Graph (fig3SkeletonIso.symm 0) = 3 ∧
      skeletonCliqueSize fig3Graph (fig3SkeletonIso.symm 1) = 1 ∧
      skeletonCliqueSize fig3Graph (fig3SkeletonIso.symm 2) = 3 ∧
      skeletonCliqueSize fig3Graph (fig3SkeletonIso.symm 3) = 1 :=
  ⟨card_trueTwinPartition_fig3Graph 0 3 (by decide),
    card_trueTwinPartition_fig3Graph 3 1 (by decide),
    card_trueTwinPartition_fig3Graph 5 3 (by decide),
    card_trueTwinPartition_fig3Graph 4 1 (by decide)⟩

end Figure3Witness

/-! ### 6. Spectral Rank Bounds, Equations (4)–(5), Lemma 4.6, and Theorem 4.7 -/

section RankAndEigenvalueMultiplicity

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem eigenspace_neg_one_eq_ker (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.eigenspace (-1) = LinearMap.ker (1 + G.adjMatrix ℝ).mulVecLin := by
  rw [G.eigenspace_def (-1)]
  congr 1; ext v a; simp [Matrix.toLin'_apply', sub_eq_add_neg, add_comm]

theorem rank_one_add_adjMatrix_le_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    (1 + G.adjMatrix ℝ).rank ≤ Fintype.card V := Matrix.rank_le_card_width _

/-- Multiplicity of `-1` as an adjacency eigenvalue of `G`:
`G.eigenvalueMultiplicity (-1) = Fintype.card V - (1 + G.adjMatrix ℝ).rank`. -/
theorem eigenvalueMultiplicity_neg_one_eq_card_sub_rank (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.eigenvalueMultiplicity (-1) = Fintype.card V - (1 + G.adjMatrix ℝ).rank := by
  have hfin := LinearMap.finrank_range_add_finrank_ker (1 + G.adjMatrix ℝ).mulVecLin
  rw [← Matrix.rank, ← eigenspace_neg_one_eq_ker, G.finrank_eigenspace_eq_eigenvalueMultiplicity,
    Module.finrank_fintype_fun_eq_card] at hfin
  omega

/-- The matrix `1 + G.adjMatrix ℝ` is the pullback of `1 + (skeletonStructure G).adjMatrix ℝ`
along `Quotient.mk (trueTwinSetoid G)`. -/
theorem one_add_adjMatrix_eq_submatrix_skeletonStructure (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    1 + G.adjMatrix ℝ =
      (1 + (skeletonStructure G).adjMatrix ℝ).submatrix
        (Quotient.mk (trueTwinSetoid G)) (Quotient.mk (trueTwinSetoid G)) := by
  ext u v
  simp only [Matrix.add_apply, Matrix.one_apply, adjMatrix_apply, Matrix.submatrix_apply]
  by_cases hq : Quotient.mk (trueTwinSetoid G) u = Quotient.mk (trueTwinSetoid G) v
  · have htw : TrueTwin G u v := Quotient.exact hq
    have hq_adj : ¬ (skeletonStructure G).Adj (Quotient.mk (trueTwinSetoid G) u)
        (Quotient.mk (trueTwinSetoid G) v) := by
      rw [hq]; exact (skeletonStructure G).loopless.irrefl _
    rw [ite_eq_left_iff.mpr fun h ↦ (h hq).elim,
      ite_eq_right_iff.mpr fun h ↦ (hq_adj h).elim, add_zero]
    rcases eq_or_ne u v with rfl | huv; · simp
    · rcases htw with h | ⟨hadj, _⟩
      · exact (huv h).elim
      · simp [huv, hadj]
  · have huv : u ≠ v := fun h ↦ hq (congrArg _ h)
    have hntw : ¬ TrueTwin G u v := fun h ↦ hq (Quotient.sound h)
    have hadj_iff : (skeletonStructure G).Adj (Quotient.mk (trueTwinSetoid G) u)
        (Quotient.mk (trueTwinSetoid G) v) ↔ G.Adj u v :=
      skeletonStructure_adj_mk.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hntw, h⟩⟩
    simp [huv, hq, hadj_iff]

/-- `1 + (skeletonStructure G).adjMatrix ℝ` is a principal submatrix of `1 + G.adjMatrix ℝ`. -/
theorem one_add_skeletonStructure_adjMatrix_eq_submatrix (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    1 + (skeletonStructure G).adjMatrix ℝ =
      (1 + G.adjMatrix ℝ).submatrix Quotient.out Quotient.out := by
  ext c d
  have h := congrArg (fun M : Matrix V V ℝ ↦ M (Quotient.out c) (Quotient.out d))
    (one_add_adjMatrix_eq_submatrix_skeletonStructure G)
  simpa [Matrix.submatrix_apply, Quotient.out_eq] using h.symm

/-- **Equation (4)**:
`rank(I + A(Γ)) = rank(I + A(SΩ(Γ)))`. -/
theorem rank_one_add_adjMatrix_eq_skeletonStructure (G : SimpleGraph V) [DecidableRel G.Adj] :
    (1 + G.adjMatrix ℝ).rank = (1 + (skeletonStructure G).adjMatrix ℝ).rank := by
  refine le_antisymm ?_ ?_
  · rw [one_add_adjMatrix_eq_submatrix_skeletonStructure G]; exact Matrix.rank_submatrix_le _ _ _
  · rw [one_add_skeletonStructure_adjMatrix_eq_submatrix G]; exact Matrix.rank_submatrix_le _ _ _

theorem card_quotient_trueTwinSetoid_le_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (Quotient (trueTwinSetoid G)) ≤ Fintype.card V :=
  Fintype.card_le_of_surjective (Quotient.mk (trueTwinSetoid G)) Quotient.mk_surjective

theorem rank_one_add_skeletonStructure_adjMatrix_le_card (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (1 + (skeletonStructure G).adjMatrix ℝ).rank ≤ Fintype.card (Quotient (trueTwinSetoid G)) :=
  Matrix.rank_le_card_width _

/-- **Theorem 4.5** (, Eq. (3)):
`rank(I + A(Γ)) ≤ |V(SΩ(Γ))|`. -/
theorem rank_one_add_adjMatrix_le_card_skeletonStructure (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (1 + G.adjMatrix ℝ).rank ≤ Fintype.card (Quotient (trueTwinSetoid G)) := by
  rw [rank_one_add_adjMatrix_eq_skeletonStructure G]
  exact rank_one_add_skeletonStructure_adjMatrix_le_card G

/-- The spectral rank deficit `Λ = |V(SΩ(Γ))| - rank(I + A(SΩ(Γ)))` from Equations (4)–(5). -/
noncomputable def skeletonDeficit (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Fintype.card (Quotient (trueTwinSetoid G)) - (1 + (skeletonStructure G).adjMatrix ℝ).rank

theorem skeletonDeficit_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    skeletonDeficit G = Fintype.card (Quotient (trueTwinSetoid G)) -
      (1 + (skeletonStructure G).adjMatrix ℝ).rank := rfl

theorem skeletonDeficit_eq_card_sub_rank (G : SimpleGraph V) [DecidableRel G.Adj] :
    skeletonDeficit G =
      Fintype.card (Quotient (trueTwinSetoid G)) - (1 + G.adjMatrix ℝ).rank := by
  rw [skeletonDeficit_def, rank_one_add_adjMatrix_eq_skeletonStructure G]

/-- **Equations (4)–(5)**:
`rank(I + A(Γ)) = |V(SΩ(Γ))| - Λ`. -/
theorem rank_one_add_adjMatrix_eq_card_skeletonStructure_sub_skeletonDeficit
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (1 + G.adjMatrix ℝ).rank =
      Fintype.card (Quotient (trueTwinSetoid G)) - skeletonDeficit G := by
  have hle := rank_one_add_skeletonStructure_adjMatrix_le_card G
  rw [rank_one_add_adjMatrix_eq_skeletonStructure G, skeletonDeficit_def]; omega

/-- Exact decomposition of the `-1` eigenvalue multiplicity into `|V(Γ)| - |V(SΩ(Γ))| + Λ`. -/
theorem eigenvalueMultiplicity_neg_one_eq_card_sub_card_skeletonStructure_add_deficit
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.eigenvalueMultiplicity (-1) =
      Fintype.card V - Fintype.card (Quotient (trueTwinSetoid G)) + skeletonDeficit G := by
  have := eigenvalueMultiplicity_neg_one_eq_card_sub_rank G
  have := rank_one_add_adjMatrix_le_card_skeletonStructure G
  have := card_quotient_trueTwinSetoid_le_card G; have := skeletonDeficit_eq_card_sub_rank G
  omega

/-- **Lemma 4.6 (repaired inequality)**: for every finite simple graph `G`, if `-1` has
multiplicity `k`, then `|V(Γ)| - |V(SΩ(Γ))| ≤ k`. -/
theorem card_sub_card_skeletonStructure_le_eigenvalueMultiplicity_neg_one
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V - Fintype.card (Quotient (trueTwinSetoid G)) ≤
      G.eigenvalueMultiplicity (-1) := by
  rw [eigenvalueMultiplicity_neg_one_eq_card_sub_rank G]
  exact Nat.sub_le_sub_left (rank_one_add_adjMatrix_le_card_skeletonStructure G) _

/-- **Theorem 4.7**: `G` has `-1` multiplicity `k`
iff `k = |V(Γ)| - (|V(SΩ(Γ))| - Λ)`. -/
theorem eigenvalueMultiplicity_neg_one_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.eigenvalueMultiplicity (-1) = k ↔
      k = Fintype.card V - (Fintype.card (Quotient (trueTwinSetoid G)) - skeletonDeficit G) := by
  rw [eigenvalueMultiplicity_neg_one_eq_card_sub_rank G,
    rank_one_add_adjMatrix_eq_card_skeletonStructure_sub_skeletonDeficit G]; exact eq_comm

/-- **Theorem 4.7** (skeleton matrix rank form): `G` has `-1` eigenvalue multiplicity `k` iff
`k = |V(Γ)| - rank(I + A(SΩ(Γ)))`. -/
theorem eigenvalueMultiplicity_neg_one_eq_iff_rank_skeleton (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    G.eigenvalueMultiplicity (-1) = k ↔
      k = Fintype.card V - (1 + (skeletonStructure G).adjMatrix ℝ).rank := by
  rw [eigenvalueMultiplicity_neg_one_eq_card_sub_rank G,
    rank_one_add_adjMatrix_eq_skeletonStructure G]; exact eq_comm

/-- **Theorem 4.7** (strictly positive eigenvalue form): `-1` is an eigenvalue of `G` of
multiplicity `k` iff `0 < k` and `k = |V(Γ)| - (|V(SΩ(Γ))| - Λ)`. -/
theorem neg_one_mem_spectrumMultiset_and_eigenvalueMultiplicity_eq_iff (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    ((-1 : ℝ) ∈ G.spectrumMultiset ∧ G.eigenvalueMultiplicity (-1) = k) ↔
      0 < k ∧ k =
        Fintype.card V - (Fintype.card (Quotient (trueTwinSetoid G)) - skeletonDeficit G) := by
  rw [G.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity (-1),
    eigenvalueMultiplicity_neg_one_eq_card_sub_rank G,
    rank_one_add_adjMatrix_eq_card_skeletonStructure_sub_skeletonDeficit G]
  exact ⟨fun ⟨hpos, hk⟩ ↦ hk ▸ ⟨hpos, rfl⟩, fun ⟨hpos, hk⟩ ↦ ⟨hk ▸ hpos, hk.symm⟩⟩

end RankAndEigenvalueMultiplicity

/-! ### 7. Counterexample to the Reversed Inequality in Lemma 4.6 -/

section Lemma46Counterexample

private lemma pathGraph_five_trueTwin_iff :
    ∀ u v : Fin 5, TrueTwin (pathGraph 5) u v ↔ u = v := by decide

/-- Counterexample showing that the reversed inequality `k ≤ |V(Γ)| - |V(SΩ(Γ))|` in the
source statement of Lemma 4.6 fails for the connected 5-vertex path `pathGraph 5`, where `-1` is
an eigenvalue (`v = (1, -1, 0, 1, -1)`) while `|V(P₅)| = |V(SΩ(P₅))| = 5`. -/
theorem pathGraph_five_not_lemma_four_six :
    (pathGraph 5).Connected ∧ (-1 : ℝ) ∈ (pathGraph 5).spectrumMultiset ∧
      Fintype.card (Fin 5) - Fintype.card (Quotient (trueTwinSetoid (pathGraph 5))) <
        (pathGraph 5).eigenvalueMultiplicity (-1) := by
  have hinj : Function.Injective (Quotient.mk (trueTwinSetoid (pathGraph 5))) := fun u v huv ↦
    (pathGraph_five_trueTwin_iff u v).mp (Quotient.exact huv)
  have hcard : Fintype.card (Quotient (trueTwinSetoid (pathGraph 5))) = 5 := le_antisymm
    ((card_quotient_trueTwinSetoid_le_card (pathGraph 5)).trans_eq (Fintype.card_fin 5))
    (by simpa using Fintype.card_le_of_injective _ hinj)
  let v : Fin 5 → ℝ := ![1, -1, 0, 1, -1]
  have hv0 : v ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [v] at h0
  have hveig : v ∈ (pathGraph 5).eigenspace (-1) := by
    rw [SimpleGraph.mem_eigenspace_iff]; ext a
    fin_cases a <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, v, adjMatrix_apply, pathGraph_adj]
  have hmem :=
    ((pathGraph 5).mem_spectrumMultiset_iff_exists_eigenvector (-1)).mpr ⟨v, hv0, hveig⟩
  refine ⟨connected_pathGraph_add_one 4, hmem, ?_⟩
  rw [Fintype.card_fin, hcard, Nat.sub_self]
  exact (pathGraph 5).mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity (-1) |>.mp hmem

end Lemma46Counterexample

end Papers.arxiv_2011_11839
