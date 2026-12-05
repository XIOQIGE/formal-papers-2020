module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Jowhari, "An Estimator for Matching
   Size in Low Arboricity Graphs with Two Applications", arXiv:2011.11706,
   https://arxiv.org/abs/2011.11706. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11706.Arboricity
public import Papers.arxiv_2011_11706.Vorotnikova

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Planar Graph Locally Superior Bound (`obs:Y''` and `lem:planar`)

This module formalizes Section 2.1 of Hossein Jowhari, *An Estimator for Matching Size in Low
Arboricity Graphs with Two Applications* (`arXiv:2011.11706`, `main.tex:429-725`): Observation
`obs:Y''` and Lemma `lem:planar` proving `ℓ(G) ≤ 3.5 * m(G)` for every finite topologically
planar simple graph `G`.

## Main definitions

* `Papers.arxiv_2011_11706.residualMatchingEdges`: the set `M₃` of matching edges having neither
  endpoint in `Y ∪ Y'` (`main.tex:481`).
* `Papers.arxiv_2011_11706.specialY''`: the paper's subset `Y'' ⊆ L ∩ Y'` (`main.tex:500-501`).

## Main results

* `Papers.arxiv_2011_11706.obs_Y''_assignment`: Observation `obs:Y''` (`main.tex:505-510`),
  assigning each vertex `y' ∈ Y''` injectively to an element `e ∈ Y₁ ∪ M₃` having no neighbor in
  `Y' \ {y'}`.
* `Papers.arxiv_2011_11706.locallySuperiorCount_le_planar`: Lemma `lem:planar`
  (`main.tex:430-434`), proving `2 * ℓ(G) ≤ 7 * m(G)` and `(ℓ(G) : ℝ) ≤ 3.5 * m(G)`.
-/

public section

namespace Papers.arxiv_2011_11706

open SimpleGraph

section PlanarLocallySuperior

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Given `D : AssignmentDecomp G M hM 1`, let `Y = Y₁ ∪ Y₂`. Every two distinct vertices
`y₁ ≠ y₂ ∈ Y` have distinct unmatched neighbors `x₁ ≠ x₂ ∈ X₁ ∪ X₂`. -/
private lemma exists_distinct_X_neighbors {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    (D : AssignmentDecomp G M hM 1) {y₁ y₂ : V} (hy₁ : y₁ ∈ D.Y₁ ∪ D.Y₂)
    (hy₂ : y₂ ∈ D.Y₁ ∪ D.Y₂) (hne : y₁ ≠ y₂) :
    ∃ x₁ x₂ : V, x₁ ∉ M.verts ∧ x₂ ∉ M.verts ∧ x₁ ≠ x₂ ∧ G.Adj y₁ x₁ ∧ G.Adj y₂ x₂ := by
  classical
  rcases Finset.mem_union.mp hy₁ with h1 | h1 <;> rcases Finset.mem_union.mp hy₂ with h2 | h2
  · obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (D.fiber_bounds y₁ h1).1
    obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (D.fiber_bounds y₂ h2).1
    obtain ⟨hx₁X, hown₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂X, hown₂⟩ := Finset.mem_filter.mp hx₂
    refine ⟨x₁, x₂, (D.mem_X_of_mem_X₁ hx₁X).2, (D.mem_X_of_mem_X₁ hx₂X).2, ?_,
      hown₁ ▸ (D.owner_mem_adj x₁ hx₁X).2, hown₂ ▸ (D.owner_mem_adj x₂ hx₂X).2⟩
    intro heq
    exact hne (hown₁.symm.trans (heq ▸ hown₂))
  · obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (D.fiber_bounds y₁ h1).1
    obtain ⟨hx₁X, hown₁⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨x₂, hx₂X, hy₂x₂⟩ := (D.mem_Y₂_iff y₂).mp h2
    refine ⟨x₁, x₂, (D.mem_X_of_mem_X₁ hx₁X).2, (D.mem_X_of_mem_X₂ hx₂X).2, ?_,
      hown₁ ▸ (D.owner_mem_adj x₁ hx₁X).2, hy₂x₂⟩
    intro heq
    exact Finset.disjoint_left.mp D.disjoint_X hx₁X (heq ▸ hx₂X)
  · obtain ⟨x₁, hx₁X, hy₁x₁⟩ := (D.mem_Y₂_iff y₁).mp h1
    obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (D.fiber_bounds y₂ h2).1
    obtain ⟨hx₂X, hown₂⟩ := Finset.mem_filter.mp hx₂
    refine ⟨x₁, x₂, (D.mem_X_of_mem_X₂ hx₁X).2, (D.mem_X_of_mem_X₁ hx₂X).2, ?_,
      hy₁x₁, hown₂ ▸ (D.owner_mem_adj x₂ hx₂X).2⟩
    intro heq
    exact Finset.disjoint_left.mp D.disjoint_X hx₂X (heq ▸ hx₁X)
  · obtain ⟨x₁, hx₁X, hy₁x₁⟩ := (D.mem_Y₂_iff y₁).mp h1
    have hcard2 : 2 ≤ (D.X₂.filter fun x ↦ G.Adj y₂ x).card :=
      D.card_filter_adj_ge y₂ ((D.mem_Y₂_iff y₂).mp h2)
    obtain ⟨x₂, hx₂, hx₂ne⟩ :=
      Finset.exists_mem_ne (by omega : 1 < (D.X₂.filter fun x ↦ G.Adj y₂ x).card) x₁
    obtain ⟨hx₂X, hy₂x₂⟩ := Finset.mem_filter.mp hx₂
    exact ⟨x₁, x₂, (D.mem_X_of_mem_X₂ hx₁X).2, (D.mem_X_of_mem_X₂ hx₂X).2, hx₂ne.symm,
      hy₁x₁, hy₂x₂⟩

/-- Every vertex in `Y = Y₁ ∪ Y₂` is matched in `M` and its partner does not lie in `Y`. -/
private lemma Y_properties {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    (hmax : M.edgeSet.ncard = matchingSize G) (D : AssignmentDecomp G M hM 1) :
    (∀ y ∈ D.Y₁ ∪ D.Y₂, y ∈ M.verts) ∧
      (∀ y ∈ D.Y₁ ∪ D.Y₂, matchingPartner hM y ∉ D.Y₁ ∪ D.Y₂) := by
  have hdisj := D.disjoint_Y₁_Y₂
  refine ⟨fun y hy ↦ ?_, fun y hy hp ↦ ?_⟩
  · rcases Finset.mem_union.mp hy with h1 | h2
    · exact D.Y₁_sub_verts y h1
    · exact D.Y₂_sub_verts hmax h2
  · rcases Finset.mem_union.mp hy with h1 | h2
    · rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact D.Y₁_no_partner y h1 hp1
      · exact hdisj.2 y h1 hp2
    · rcases Finset.mem_union.mp hp with hp1 | hp2
      · have hinv := matchingPartner_involutive hM (D.Y₂_sub_verts hmax h2)
        exact hdisj.2 _ hp1 (by rw [hinv]; exact h2)
      · exact obs_pair_not_both_in_Y2 hmax D (Or.inl le_rfl) h2 hp2

/-- `Y' = {M(y) | y ∈ Y₁ ∪ Y₂}` is an independent set in `G`. -/
private lemma Y'_indep {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    (hmax : M.edgeSet.ncard = matchingSize G) (D : AssignmentDecomp G M hM 1) :
    let Y := D.Y₁ ∪ D.Y₂
    let Y' := Y.image (matchingPartner hM)
    ∀ a ∈ Y', ∀ b ∈ Y', ¬G.Adj a b := by
  classical
  intro Y Y' a ha b hb hab
  obtain ⟨y₁, hy₁Y, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y₂, hy₂Y, rfl⟩ := Finset.mem_image.mp hb
  have hYp := Y_properties hmax D
  have hy₁M : y₁ ∈ M.verts := hYp.1 y₁ hy₁Y
  have hy₂M : y₂ ∈ M.verts := hYp.1 y₂ hy₂Y
  have hne : y₁ ≠ y₂ := fun h ↦ hab.ne (congrArg (matchingPartner hM) h)
  obtain ⟨x₁, x₂, hx₁, hx₂, hxne, h1, h2⟩ := exists_distinct_X_neighbors D hy₁Y hy₂Y hne
  have hsep : s(y₁, matchingPartner hM y₁) ≠ s(y₂, matchingPartner hM y₂) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hne h
    · exact hYp.2 y₂ hy₂Y (h ▸ hy₁Y)
  exact not_augmenting_path_5 hM hmax hx₁ hx₂ hxne
    (matchingPartner_adj hM hy₁M) (matchingPartner_adj hM hy₂M) hsep h1.symm hab h2

/-- If `y' ∈ Y'` is adjacent to an unmatched vertex `x ∉ M.verts`, then `M(y') ∈ Y₁` and
`M(y')` has no neighbor in `Y' \ {y'}` (`main.tex:537-541`). -/
private lemma Y'_adj_unmatched_props {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    (hmax : M.edgeSet.ncard = matchingSize G) (D : AssignmentDecomp G M hM 1)
    {y' x : V} (hy' : y' ∈ (D.Y₁ ∪ D.Y₂).image (matchingPartner hM))
    (hx_unm : x ∉ M.verts) (hy'x : G.Adj y' x) :
    matchingPartner hM y' ∈ D.Y₁ ∧
      ∀ w ∈ (D.Y₁ ∪ D.Y₂).image (matchingPartner hM), w ≠ y' →
        ¬G.Adj (matchingPartner hM y') w := by
  classical
  obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hy'
  have hYp := Y_properties hmax D
  have hyM : y ∈ M.verts := hYp.1 y hyY
  have hinv : matchingPartner hM (matchingPartner hM y) = y := matchingPartner_involutive hM hyM
  rw [hinv]
  have hyY₁ : y ∈ D.Y₁ := by
    rcases Finset.mem_union.mp hyY with h1 | h2
    · exact h1
    · exfalso
      have hcard2 : 2 ≤ (D.X₂.filter fun z ↦ G.Adj y z).card :=
        D.card_filter_adj_ge y ((D.mem_Y₂_iff y).mp h2)
      obtain ⟨x₀, hx₀, hx₀ne⟩ :=
        Finset.exists_mem_ne (by omega : 1 < (D.X₂.filter fun z ↦ G.Adj y z).card) x
      obtain ⟨hx₀X₂, hyx₀⟩ := Finset.mem_filter.mp hx₀
      exact not_augmenting_path_3 hM hmax (D.mem_X_of_mem_X₂ hx₀X₂).2 hx_unm hx₀ne
        (matchingPartner_adj hM hyM) hyx₀.symm hy'x
  refine ⟨hyY₁, fun w hw hne hyw ↦ ?_⟩
  obtain ⟨y₂, hy₂Y, rfl⟩ := Finset.mem_image.mp hw
  have hy₂M : y₂ ∈ M.verts := hYp.1 y₂ hy₂Y
  have hy_ne : y ≠ y₂ := fun h ↦ hne (congrArg (matchingPartner hM) h.symm)
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (D.fiber_bounds y hyY₁).1
  obtain ⟨hx₁X₁, hown₁⟩ := Finset.mem_filter.mp hx₁
  have hx_eq : x = x₁ := by
    by_contra hne_x
    exact not_augmenting_path_3 hM hmax (D.mem_X_of_mem_X₁ hx₁X₁).2 hx_unm (Ne.symm hne_x)
      (matchingPartner_adj hM hyM) (hown₁ ▸ (D.owner_mem_adj x₁ hx₁X₁).2).symm hy'x
  subst hx_eq
  obtain ⟨x₂, hx₂_unm, hx₂_ne, hy₂x₂⟩ : ∃ x₂, x₂ ∉ M.verts ∧ x₂ ≠ x ∧ G.Adj y₂ x₂ := by
    rcases Finset.mem_union.mp hy₂Y with h2 | h2
    · obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (D.fiber_bounds y₂ h2).1
      obtain ⟨hx₂X₁, hown₂⟩ := Finset.mem_filter.mp hx₂
      refine ⟨x₂, (D.mem_X_of_mem_X₁ hx₂X₁).2, ?_, hown₂ ▸ (D.owner_mem_adj x₂ hx₂X₁).2⟩
      intro heq
      exact hy_ne (hown₁.symm.trans (heq ▸ hown₂))
    · obtain ⟨x₂, hx₂X₂, hy₂x₂⟩ := (D.mem_Y₂_iff y₂).mp h2
      refine ⟨x₂, (D.mem_X_of_mem_X₂ hx₂X₂).2, ?_, hy₂x₂⟩
      intro heq
      exact Finset.disjoint_left.mp D.disjoint_X hx₁X₁ (heq ▸ hx₂X₂)
  have hsep : s(matchingPartner hM y, y) ≠ s(y₂, matchingPartner hM y₂) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hYp.2 y hyY (h1.symm ▸ hy₂Y)
    · exact hy_ne h2
  exact not_augmenting_path_5 hM hmax hx_unm hx₂_unm hx₂_ne.symm
    (matchingPartner_adj hM hyM).symm (matchingPartner_adj hM hy₂M) hsep hy'x.symm hyw hy₂x₂

/-- Every vertex in `Y₁` has degree at least `2` in `G`, and every vertex in `Y₂` has degree at
least `3` in `G`. -/
private lemma deg_ge_on_Y {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    (hmax : M.edgeSet.ncard = matchingSize G) (D : AssignmentDecomp G M hM 1) :
    (∀ y ∈ D.Y₁, 2 ≤ (G.neighborSet y).ncard) ∧
      (∀ y ∈ D.Y₂, 3 ≤ (G.neighborSet y).ncard) := by
  classical
  constructor
  · intro y hy
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (D.fiber_bounds y hy).1
    obtain ⟨hxX₁, hown⟩ := Finset.mem_filter.mp hx
    have hyM : y ∈ M.verts := D.Y₁_sub_verts y hy
    let y' := matchingPartner hM y
    have hxy' : x ≠ y' := fun h ↦ (D.mem_X_of_mem_X₁ hxX₁).2 (h ▸ matchingPartner_mem hM hyM)
    have hsub : ({x, y'} : Finset V) ⊆ (G.neighborSet y).toFinset := by
      intro z hz
      rw [Set.mem_toFinset, mem_neighborSet]
      rcases Finset.mem_insert.mp hz with hzx | hz'
      · rw [hzx]; exact hown ▸ (D.owner_mem_adj x hxX₁).2
      · rw [Finset.mem_singleton.mp hz']
        exact matchingPartner_adj_G hM hyM
    have hcard_eq : (G.neighborSet y).toFinset.card = (G.neighborSet y).ncard := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [← hcard_eq]
    exact (Finset.card_pair hxy').symm.le.trans (Finset.card_le_card hsub)
  · intro y hy
    have hyM : y ∈ M.verts := D.Y₂_sub_verts hmax hy
    have h2 : 2 ≤ (D.X₂.filter fun x ↦ G.Adj y x).card :=
      D.card_filter_adj_ge y ((D.mem_Y₂_iff y).mp hy)
    let y' := matchingPartner hM y
    have hy'_not : y' ∉ D.X₂.filter fun x ↦ G.Adj y x := fun h ↦
      (D.mem_X_of_mem_X₂ (Finset.mem_filter.mp h).1).2 (matchingPartner_mem hM hyM)
    have hsub : insert y' (D.X₂.filter fun x ↦ G.Adj y x) ⊆ (G.neighborSet y).toFinset := by
      intro z hz
      rw [Set.mem_toFinset, mem_neighborSet]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact matchingPartner_adj_G hM hyM
      · exact (Finset.mem_filter.mp hz').2
    have hcard_eq : (G.neighborSet y).toFinset.card = (G.neighborSet y).ncard := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hy'_not] at hle
    omega

/-- Every locally superior vertex in `Y'` has degree at least `2`. -/
private lemma deg_ge_two_of_mem_Y'_locallySuperior {G : SimpleGraph V} {M : G.Subgraph}
    {hM : M.IsMatching} (hmax : M.edgeSet.ncard = matchingSize G) (D : AssignmentDecomp G M hM 1)
    {y' : V} (hy' : y' ∈ (D.Y₁ ∪ D.Y₂).image (matchingPartner hM))
    (hL : IsLocallySuperior G y') : 2 ≤ (G.neighborSet y').ncard := by
  classical
  obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hy'
  have hYp := Y_properties hmax D
  have hyM : y ∈ M.verts := hYp.1 y hyY
  have hy_deg : 2 ≤ (G.neighborSet y).ncard := by
    have hdeg := deg_ge_on_Y hmax D
    rcases Finset.mem_union.mp hyY with h1 | h2
    · exact hdeg.1 y h1
    · have := hdeg.2 y h2; omega
  obtain ⟨z, hy'z, hdeg_le⟩ := hL.exists_adj_le
  by_contra hlt
  have hpos : 0 < (G.neighborSet (matchingPartner hM y)).ncard := hL.pos_ncard_neighborSet
  have h1 : (G.neighborSet (matchingPartner hM y)).ncard = 1 := by omega
  have hmem_y : y ∈ G.neighborSet (matchingPartner hM y) := (matchingPartner_adj_G hM hyM).symm
  have hz_eq : z = y :=
    (Set.ncard_le_one_iff (Set.toFinite _)).mp h1.le hy'z hmem_y
  subst hz_eq
  omega

/-- The set `M₃` of matching edges having neither endpoint in `Y ∪ Y'` (`main.tex:481`). -/
noncomputable def residualMatchingEdges {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    (D : AssignmentDecomp G M hM 1) : Finset (Sym2 V) := by
  classical
  let Y := D.Y₁ ∪ D.Y₂
  let Y' := Y.image (matchingPartner hM)
  exact M.edgeSet.toFinset.filter fun e ↦ ∀ v ∈ e, v ∉ Y ∧ v ∉ Y'

/-- The paper's special subset `Y'' ⊆ L ∩ Y'` (`main.tex:500-501`): locally superior vertices in
`Y'` of degree `2` or adjacent to both endpoints of some edge in `M₃`. -/
noncomputable def specialY'' {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    (D : AssignmentDecomp G M hM 1) : Finset V := by
  classical
  let Y := D.Y₁ ∪ D.Y₂
  let Y' := Y.image (matchingPartner hM)
  exact Y'.filter fun y' ↦
    IsLocallySuperior G y' ∧
      ((G.neighborSet y').ncard = 2 ∨
        ∃ e ∈ residualMatchingEdges D, ∀ z ∈ e, G.Adj y' z)

/-- The extended subset `Y''_ext ⊆ L ∩ Y'` augmenting `specialY''` with vertices in `L ∩ Y'`
adjacent to an unmatched vertex (all of which assign injectively to their partners in `Y₁`,
closing the proof of Lemma `lem:planar`). -/
private noncomputable def extendedY'' {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    (D : AssignmentDecomp G M hM 1) : Finset V := by
  classical
  let Y := D.Y₁ ∪ D.Y₂
  let Y' := Y.image (matchingPartner hM)
  exact Y'.filter fun y' ↦
    IsLocallySuperior G y' ∧
      ((G.neighborSet y').ncard = 2 ∨
        (∃ e ∈ residualMatchingEdges D, ∀ z ∈ e, G.Adj y' z) ∨
        ∃ x : V, x ∉ M.verts ∧ G.Adj y' x)

/-- Core injective assignment for `extendedY''` into `D.Y₁ ⊕ residualMatchingEdges D` proving
that every assigned target has no neighbor in `Y' \ {y'}`. -/
private theorem obs_Y''_assignment_ext {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    (hmax : M.edgeSet.ncard = matchingSize G) (D : AssignmentDecomp G M hM 1) :
    let Y := D.Y₁ ∪ D.Y₂
    let Y' := Y.image (matchingPartner hM)
    ∃ assign : extendedY'' D → D.Y₁ ⊕ residualMatchingEdges D,
      Function.Injective assign ∧
      ∀ y' : extendedY'' D,
        match assign y' with
        | Sum.inl y => ∀ w ∈ Y', w ≠ y'.1 → ¬G.Adj y.1 w
        | Sum.inr e => ∀ z ∈ e.1, ∀ w ∈ Y', w ≠ y'.1 → ¬G.Adj z w := by
  classical
  intro Y Y'
  have hYp := Y_properties hmax D
  have hdegY := deg_ge_on_Y hmax D
  have hM3_no_other : ∀ {y' : V} (hy' : y' ∈ Y') {e : Sym2 V} (he : e ∈ residualMatchingEdges D)
      {z z' : V} (heq : e = s(z, z')) (hadj : G.Adj y' z),
      ∀ w ∈ Y', w ≠ y' → ¬G.Adj z' w := by
    intro y' hy' e he z z' heq hadj w hw hne hzw
    obtain ⟨y₁, hy₁Y, rfl⟩ := Finset.mem_image.mp hy'
    obtain ⟨y₂, hy₂Y, rfl⟩ := Finset.mem_image.mp hw
    have hy₁M := hYp.1 y₁ hy₁Y
    have hy₂M := hYp.1 y₂ hy₂Y
    have hne_y : y₁ ≠ y₂ := fun h ↦ hne (congrArg (matchingPartner hM) h.symm)
    obtain ⟨x₁, x₂, hx₁, hx₂, hxne, hx1y1, hx2y2⟩ := exists_distinct_X_neighbors D hy₁Y hy₂Y hne_y
    have heM : e ∈ M.edgeSet := Set.mem_toFinset.mp (Finset.mem_filter.mp he).1
    have hzz' : M.Adj z z' := by simpa [heq] using heM
    have hnotY : ∀ u ∈ e, u ∉ Y ∧ u ∉ Y' := (Finset.mem_filter.mp he).2
    have hsep1z : s(y₁, matchingPartner hM y₁) ≠ s(z, z') := fun h ↦
      (hnotY y₁ (heq ▸ h ▸ Sym2.mem_mk_left _ _)).1 hy₁Y
    have hsep2z : s(y₂, matchingPartner hM y₂) ≠ s(z, z') := fun h ↦
      (hnotY y₂ (heq ▸ h ▸ Sym2.mem_mk_left _ _)).1 hy₂Y
    have hsep12 : s(y₁, matchingPartner hM y₁) ≠ s(y₂, matchingPartner hM y₂) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
      · exact hne_y h'
      · exact hYp.2 y₂ hy₂Y (h' ▸ hy₁Y)
    exact not_augmenting_path_7 hM hmax hx₁ hx₂ hxne
      (matchingPartner_adj hM hy₁M) hzz' (matchingPartner_adj hM hy₂M)
      hsep1z hsep2z hsep12 hx1y1.symm hadj hzw hx2y2
  -- For each `y' ∈ extendedY'' D`, prove existence of a valid target `t` (either `Sum.inl M(y')`
  -- or `Sum.inr e` with `y'` adjacent to an endpoint of `e`, and `t` has no neighbor in `Y' \
  -- {y'}`).
  have hex : ∀ y' : extendedY'' D,
      ∃ t : D.Y₁ ⊕ residualMatchingEdges D,
        (match t with
        | Sum.inl y => y.1 = matchingPartner hM y'.1 ∧ ∀ w ∈ Y', w ≠ y'.1 → ¬G.Adj y.1 w
        | Sum.inr e => (∃ z ∈ e.1, G.Adj y'.1 z) ∧
            ∀ z ∈ e.1, ∀ w ∈ Y', w ≠ y'.1 → ¬G.Adj z w) := by
    rintro ⟨y', hy'mem⟩
    obtain ⟨hy'Y', hL, hcases⟩ := Finset.mem_filter.mp hy'mem
    rcases hcases with hdeg2 | ⟨e, heM3, heboth⟩ | ⟨x, hx_unm, hy'x⟩
    · -- Case: `deg(y') = 2`.
      by_cases hunm : ∃ x : V, x ∉ M.verts ∧ G.Adj y' x
      · obtain ⟨x, hx_unm, hy'x⟩ := hunm
        have hprops := Y'_adj_unmatched_props hmax D hy'Y' hx_unm hy'x
        exact ⟨Sum.inl ⟨matchingPartner hM y', hprops.1⟩, rfl, hprops.2⟩
      · push Not at hunm
        obtain ⟨z, hy'z, hdeg_z⟩ := hL.exists_adj_le
        rw [hdeg2] at hdeg_z
        have hzM : z ∈ M.verts := by
          by_contra hnz
          exact hunm z hnz hy'z
        -- `z` cannot lie in `Y'` (independent set) or `Y₂` (degree ≥ 3).
        have hz_not_Y' : z ∉ Y' := fun hzY' ↦ Y'_indep hmax D y' hy'Y' z hzY' hy'z
        have hz_not_Y₂ : z ∉ D.Y₂ := fun hzY₂ ↦ by
          have := hdegY.2 z hzY₂; omega
        by_cases hzY₁ : z ∈ D.Y₁
        · -- `z ∈ Y₁` with `deg(z) ≤ 2`: must be `z = M(y')`, and `z` has only neighbors `{y', x₁}`.
          obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (D.fiber_bounds z hzY₁).1
          obtain ⟨hx₁X₁, hown₁⟩ := Finset.mem_filter.mp hx₁
          have hz_x₁ : G.Adj z x₁ := hown₁ ▸ (D.owner_mem_adj x₁ hx₁X₁).2
          have hz_pz : G.Adj z (matchingPartner hM z) := matchingPartner_adj_G hM hzM
          have hx₁_ne_pz : x₁ ≠ matchingPartner hM z := fun h ↦
            (D.mem_X_of_mem_X₁ hx₁X₁).2 (h ▸ matchingPartner_mem hM hzM)
          have hsub_z : ({x₁, matchingPartner hM z} : Finset V) ⊆ (G.neighborSet z).toFinset := by
            intro u hu
            rw [Set.mem_toFinset, mem_neighborSet]
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hz_x₁
            · rw [Finset.mem_singleton.mp hu']; exact hz_pz
          have heq_z : (G.neighborSet z).toFinset = {x₁, matchingPartner hM z} := by
            refine (Finset.eq_of_subset_of_card_le hsub_z ?_).symm
            rw [Finset.card_pair hx₁_ne_pz]
            have hcard_z : (G.neighborSet z).toFinset.card = (G.neighborSet z).ncard := by
              rw [← Set.ncard_coe_finset, Set.coe_toFinset]
            omega
          have hy'_in : y' ∈ ({x₁, matchingPartner hM z} : Finset V) := by
            rw [← heq_z, Set.mem_toFinset, mem_neighborSet]; exact hy'z.symm
          have hy'_eq_pz : y' = matchingPartner hM z := by
            rcases Finset.mem_insert.mp hy'_in with h1 | h2
            · obtain ⟨y₀, hy₀Y, rfl⟩ := Finset.mem_image.mp hy'Y'
              exact False.elim ((D.mem_X_of_mem_X₁ hx₁X₁).2
                (h1 ▸ matchingPartner_mem hM (hYp.1 y₀ hy₀Y)))
            · exact Finset.mem_singleton.mp h2
          have hz_eq_py' : z = matchingPartner hM y' := by
            rw [hy'_eq_pz, matchingPartner_involutive hM hzM]
          refine ⟨Sum.inl ⟨z, hzY₁⟩, hz_eq_py', fun w hw hne hzw ↦ ?_⟩
          have hw_in : w ∈ ({x₁, matchingPartner hM z} : Finset V) := by
            rw [← heq_z, Set.mem_toFinset, mem_neighborSet]; exact hzw
          rcases Finset.mem_insert.mp hw_in with rfl | hw2
          · obtain ⟨y₀, hy₀Y, rfl⟩ := Finset.mem_image.mp hw
            exact (D.mem_X_of_mem_X₁ hx₁X₁).2 (matchingPartner_mem hM (hYp.1 y₀ hy₀Y))
          · exact hne ((Finset.mem_singleton.mp hw2).trans hy'_eq_pz.symm)
        · -- `z` must be an endpoint of an edge `e = s(z, z') ∈ M₃`.
          let z' := matchingPartner hM z
          have hzz' : M.Adj z z' := matchingPartner_adj hM hzM
          have hz_not_Y : z ∉ Y := fun h ↦
            (Finset.mem_union.mp h).elim hzY₁ hz_not_Y₂
          have hz'_not_Y : z' ∉ Y := fun h ↦
            hz_not_Y' (Finset.mem_image.mpr ⟨z', h, matchingPartner_involutive hM hzM⟩)
          have hz'_not_Y' : z' ∉ Y' := fun h ↦ by
            obtain ⟨u, huY, hu_eq⟩ := Finset.mem_image.mp h
            dsimp only [z'] at hu_eq
            have hzu : z = u := by
              rw [← matchingPartner_involutive hM hzM, ← hu_eq,
                matchingPartner_involutive hM (hYp.1 u huY)]
            exact hz_not_Y (hzu ▸ huY)
          have heM3 : s(z, z') ∈ residualMatchingEdges D := by
            refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hzz', fun u hu ↦ ?_⟩
            rcases Sym2.mem_iff.mp hu with rfl | rfl
            · exact ⟨hz_not_Y, hz_not_Y'⟩
            · exact ⟨hz'_not_Y, hz'_not_Y'⟩
          refine ⟨Sum.inr ⟨s(z, z'), heM3⟩, ⟨z, Sym2.mem_mk_left z z', hy'z⟩,
            fun u hu w hw hne huw ↦ ?_⟩
          rcases Sym2.mem_iff.mp hu with huz | huz'
          · subst u
            have hy'_ne_z' : y' ≠ z' := fun h ↦ hz'_not_Y' (h ▸ hy'Y')
            have hsub_z : ({y', z'} : Finset V) ⊆ (G.neighborSet z).toFinset := by
              intro v hv
              rw [Set.mem_toFinset, mem_neighborSet]
              rcases Finset.mem_insert.mp hv with rfl | hv'
              · exact hy'z.symm
              · rw [Finset.mem_singleton.mp hv']; exact M.adj_sub hzz'
            have heq_z : (G.neighborSet z).toFinset = {y', z'} := by
              refine (Finset.eq_of_subset_of_card_le hsub_z ?_).symm
              rw [Finset.card_pair hy'_ne_z']
              have hcard_z : (G.neighborSet z).toFinset.card = (G.neighborSet z).ncard := by
                rw [← Set.ncard_coe_finset, Set.coe_toFinset]
              omega
            have hw_in : w ∈ ({y', z'} : Finset V) := by
              rw [← heq_z, Set.mem_toFinset, mem_neighborSet]; exact huw
            rcases Finset.mem_insert.mp hw_in with h1 | h2
            · exact hne h1
            · exact hz'_not_Y' (Finset.mem_singleton.mp h2 ▸ hw)
          · subst u
            exact hM3_no_other hy'Y' heM3 rfl hy'z w hw hne huw
    · -- Case: `y'` is adjacent to both endpoints of `e ∈ M₃`.
      have heM : e ∈ M.edgeSet := Set.mem_toFinset.mp (Finset.mem_filter.mp heM3).1
      induction e using Sym2.ind with
      | _ z z' =>
        refine ⟨Sum.inr ⟨s(z, z'), heM3⟩, ⟨z, Sym2.mem_mk_left z z',
          heboth z (Sym2.mem_mk_left z z')⟩,
          fun u hu w hw hne huw ↦ ?_⟩
        rcases Sym2.mem_iff.mp hu with huz | huz'
        · subst u
          exact hM3_no_other hy'Y' heM3 Sym2.eq_swap (heboth z' (Sym2.mem_mk_right z z'))
            w hw hne huw
        · subst u
          exact hM3_no_other hy'Y' heM3 rfl (heboth z (Sym2.mem_mk_left z z'))
            w hw hne huw
    · -- Case: `y'` is adjacent to an unmatched vertex `x`.
      have hprops := Y'_adj_unmatched_props hmax D hy'Y' hx_unm hy'x
      exact ⟨Sum.inl ⟨matchingPartner hM y', hprops.1⟩, rfl, hprops.2⟩
  let assign : extendedY'' D → D.Y₁ ⊕ residualMatchingEdges D := fun y' ↦ Classical.choose (hex y')
  refine ⟨assign, ?_, fun y' ↦ ?_⟩
  · intro y₁' y₂' heq
    have hs1 := Classical.choose_spec (hex y₁')
    have hs2 := Classical.choose_spec (hex y₂')
    dsimp only [assign] at heq
    cases h1 : Classical.choose (hex y₁') with
    | inl y =>
      rw [h1] at hs1 heq
      rw [← heq] at hs2
      have hM1 : y₁'.1 ∈ M.verts := by
        obtain ⟨u, huY, hu_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp y₁'.2).1
        exact hu_eq ▸ matchingPartner_mem hM (hYp.1 u huY)
      have hM2 : y₂'.1 ∈ M.verts := by
        obtain ⟨u, huY, hu_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp y₂'.2).1
        exact hu_eq ▸ matchingPartner_mem hM (hYp.1 u huY)
      have hpeq : matchingPartner hM y₁'.1 = matchingPartner hM y₂'.1 := hs1.1.symm.trans hs2.1
      exact Subtype.ext (matchingPartner_injOn hM hM1 hM2 hpeq)
    | inr e =>
      rw [h1] at hs1 heq
      rw [← heq] at hs2
      by_contra hne
      obtain ⟨z, hze, hadj2⟩ := hs2.1
      exact hs1.2 z hze y₂'.1 (Finset.mem_filter.mp y₂'.2).1 (fun h ↦ hne (Subtype.ext h.symm))
        hadj2.symm
  · have hs := Classical.choose_spec (hex y')
    dsimp only [assign]
    cases h : Classical.choose (hex y') with
    | inl y => rw [h] at hs; exact hs.2
    | inr e => rw [h] at hs; exact hs.2

/-- **Observation `obs:Y''`** (`main.tex:505-510`): we can assign each vertex `y' ∈ Y''` to a
distinct element `e ∈ Y₁ ∪ M₃` such that `e` has no neighbor in `Y' \ {y'}`. -/
theorem obs_Y''_assignment {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    (hmax : M.edgeSet.ncard = matchingSize G) (D : AssignmentDecomp G M hM 1) :
    let Y := D.Y₁ ∪ D.Y₂
    let Y' := Y.image (matchingPartner hM)
    ∃ assign : specialY'' D → D.Y₁ ⊕ residualMatchingEdges D,
      Function.Injective assign ∧
      ∀ y' : specialY'' D,
        match assign y' with
        | Sum.inl y => ∀ w ∈ Y', w ≠ y'.1 → ¬G.Adj y.1 w
        | Sum.inr e => ∀ z ∈ e.1, ∀ w ∈ Y', w ≠ y'.1 → ¬G.Adj z w := by
  classical
  intro Y Y'
  obtain ⟨assign, hinj, hprop⟩ := obs_Y''_assignment_ext hmax D
  have hsub : specialY'' D ⊆ extendedY'' D := by
    intro y' hy'
    obtain ⟨hy'Y', hL, h1 | h2⟩ := Finset.mem_filter.mp hy'
    · exact Finset.mem_filter.mpr ⟨hy'Y', hL, Or.inl h1⟩
    · exact Finset.mem_filter.mpr ⟨hy'Y', hL, Or.inr (Or.inl h2)⟩
  let incl : specialY'' D → extendedY'' D := fun y' ↦ ⟨y'.1, hsub y'.2⟩
  have hincl : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : extendedY'' D ↦ z.1) h)
  exact ⟨assign ∘ incl, hinj.comp hincl, fun y' ↦ hprop (incl y')⟩

end PlanarLocallySuperior

section PlanarMainBound

variable {V : Type*} [Finite V]

/-- **Lemma `lem:planar`** (`main.tex:430-434`): every finite topologically planar simple graph
`G` satisfies `2 * ℓ(G) ≤ 7 * m(G)` (equivalently `ℓ(G) ≤ 3.5 * m(G)`). -/
theorem locallySuperiorCount_le_planar {G : SimpleGraph V} (hP : G.IsTopologicallyPlanar) :
    2 * locallySuperiorCount G ≤ 7 * matchingSize G ∧
      (locallySuperiorCount G : ℝ) ≤ 3.5 * (matchingSize G : ℝ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices hnat : 2 * locallySuperiorCount G ≤ 7 * matchingSize G by
    refine ⟨hnat, ?_⟩
    have hreal : (2 : ℝ) * (locallySuperiorCount G : ℝ) ≤ 7 * (matchingSize G : ℝ) := by
      exact_mod_cast hnat
    linarith
  obtain ⟨M, hM, hmax⟩ := exists_max_matching G
  obtain ⟨D⟩ := exists_assignmentDecomp G M hM hmax 1
  let Y := D.Y₁ ∪ D.Y₂
  let Y' := Y.image (matchingPartner hM)
  let M₃ := residualMatchingEdges D
  have hYp := Y_properties hmax D
  have hY_disj := D.disjoint_Y₁_Y₂
  -- Step 1: Partition `M.edgeSet` into `M₁` (size `|Y₁|`), `M₂` (size `|Y₂|`), and `M₃`.
  have hM_card_sum : D.Y₁.card + D.Y₂.card + M₃.card = matchingSize G := by
    have hMe : M.edgeSet.toFinset.card = M.edgeSet.ncard := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [← hmax, ← hMe]
    let eOf : V → Sym2 V := fun y ↦ s(y, matchingPartner hM y)
    let M₁₂ : Finset (Sym2 V) := Y.image eOf
    have hM₁₂_card : M₁₂.card = D.Y₁.card + D.Y₂.card := by
      rw [← Finset.card_union_of_disjoint hY_disj.1]
      refine Finset.card_image_of_injOn fun y₁ hy₁ y₂ hy₂ heq ↦ ?_
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact False.elim (hYp.2 y₂ hy₂ (h1 ▸ hy₁))
    have hM_part : M₁₂ ∪ M₃ = M.edgeSet.toFinset := by
      ext e
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Set.mem_toFinset,
        M₁₂, M₃, residualMatchingEdges, eOf]
      constructor
      · rintro (⟨y, hyY, rfl⟩ | ⟨heM, _⟩)
        · exact matchingPartner_adj hM (hYp.1 y hyY)
        · exact heM
      · intro heM
        by_cases hall : ∀ v ∈ e, v ∉ Y ∧ v ∉ Y'
        · exact Or.inr ⟨heM, by simpa [Y, Y'] using hall⟩
        · push Not at hall
          obtain ⟨v, hve, hv⟩ := hall
          left
          induction e using Sym2.ind with
          | _ a b =>
            have hab : M.Adj a b := heM
            have hvv : v ∈ Y ∨ v ∈ Y' := by tauto
            rcases hvv with hvY | hvY'
            · refine ⟨v, hvY, ?_⟩
              rcases Sym2.mem_iff.mp hve with rfl | rfl
              · rw [← eq_matchingPartner_of_adj hM hab]
              · rw [← eq_matchingPartner_of_adj hM hab.symm, Sym2.eq_swap]
            · obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp hvY'
              refine ⟨y, hyY, ?_⟩
              have hyM := hYp.1 y hyY
              rcases Sym2.mem_iff.mp hve with h1 | h1
              · have hba : b = y := by
                  have := eq_matchingPartner_of_adj hM hab
                  rw [← h1, matchingPartner_involutive hM hyM] at this
                  exact this
                rw [← h1, hba, Sym2.eq_swap]
              · have hab' : a = y := by
                  have := eq_matchingPartner_of_adj hM hab.symm
                  rw [← h1, matchingPartner_involutive hM hyM] at this
                  exact this
                rw [← h1, hab']
    have hM_disj : Disjoint M₁₂ M₃ := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp he1
      exact ((Finset.mem_filter.mp he2).2 y (Sym2.mem_mk_left _ _)).1 hyY
    rw [← hM_part, Finset.card_union_of_disjoint hM_disj, hM₁₂_card]
  -- Step 2: First upper bound `|X₂| ≤ 2 * |Y₂|` from bipartite planar `G'` on `X₂ ∪ Y₂`.
  have hX₂Y₂_disj : Disjoint D.X₂ D.Y₂ := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (D.mem_X_of_mem_X₂ hx).2 (D.Y₂_sub_verts hmax hy)
  have hX₂_le_two_Y₂ : D.X₂.card ≤ 2 * D.Y₂.card := by
    let U : Finset V := D.X₂ ∪ D.Y₂
    let G' : SimpleGraph U :=
      { Adj := fun u v ↦ G.Adj u.1 v.1 ∧
          ((u.1 ∈ D.X₂ ∧ v.1 ∈ D.Y₂) ∨ (u.1 ∈ D.Y₂ ∧ v.1 ∈ D.X₂))
        symm := ⟨fun _ _ ⟨h, hlr⟩ ↦
          ⟨h.symm, hlr.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h.ne rfl⟩ }
    have hbd : G'.edgeSet.ncard ≤ 2 * (D.X₂.card + D.Y₂.card) :=
      bipartite_planar_edge_bound hP hX₂Y₂_disj
    have hlow : 3 * D.X₂.card ≤ G'.edgeSet.ncard := by
      let _ : DecidableRel G'.Adj := Classical.decRel _
      rw [← G'.coe_edgeFinset, Set.ncard_coe_finset]
      have hsum : ∑ x ∈ D.X₂, (G.neighborSet x).ncard ≤ G'.edgeFinset.card := by
        let f : (Σ x : D.X₂, G.neighborSet x.1) → G'.edgeFinset := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦
          have hyY₂ : y ∈ D.Y₂ := (D.mem_Y₂_iff y).mpr ⟨x, hx, hy.symm⟩
          ⟨s(⟨x, Finset.mem_union_left _ hx⟩, ⟨y, Finset.mem_union_right _ hyY₂⟩),
            mem_edgeFinset.mpr ⟨hy, Or.inl ⟨hx, hyY₂⟩⟩⟩
        have hf : Function.Injective f := by
          rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ heq
          have hval : s((⟨x₁, Finset.mem_union_left _ hx₁⟩ : U),
                ⟨y₁, Finset.mem_union_right _ ((D.mem_Y₂_iff y₁).mpr ⟨x₁, hx₁, hy₁.symm⟩)⟩) =
              s((⟨x₂, Finset.mem_union_left _ hx₂⟩ : U),
                ⟨y₂, Finset.mem_union_right _ ((D.mem_Y₂_iff y₂).mpr ⟨x₂, hx₂, hy₂.symm⟩)⟩) :=
            congrArg Subtype.val heq
          rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, _⟩
          · have hx : x₁ = x₂ := congrArg Subtype.val h1
            have hy : y₁ = y₂ := congrArg Subtype.val h2
            subst hx; subst hy; rfl
          · have hx : x₁ = y₂ := congrArg Subtype.val h1
            have hy₂Y₂ : y₂ ∈ D.Y₂ := (D.mem_Y₂_iff y₂).mpr ⟨x₂, hx₂, hy₂.symm⟩
            exact False.elim (Finset.disjoint_left.mp hX₂Y₂_disj hx₁ (hx ▸ hy₂Y₂))
        have hcard := Fintype.card_le_of_injective f hf
        simp only [Fintype.card_sigma, Fintype.card_coe] at hcard
        rw [← Finset.sum_coe_sort D.X₂ (fun x ↦ (G.neighborSet x).ncard)]
        refine (Finset.sum_le_sum fun x _ ↦ ?_).trans hcard
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      have hdeg : 3 * D.X₂.card ≤ ∑ x ∈ D.X₂, (G.neighborSet x).ncard := by
        calc
          3 * D.X₂.card = ∑ _ ∈ D.X₂, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ D.X₂, (G.neighborSet x).ncard := Finset.sum_le_sum fun x hx ↦
            obs_X2_degree_ge hmax D hx
      exact hdeg.trans hsum
    omega
  -- Step 3: Second upper bound using `obs_Y''_assignment_ext` and bipartite planar `G''`.
  obtain ⟨assign, hassign_inj, hassign_prop⟩ := obs_Y''_assignment_ext hmax D
  let Y'' := extendedY'' D
  let Y''' := (Y'.filter fun v ↦ IsLocallySuperior G v) \ Y''
  let Y₁' : Finset V :=
    D.Y₁.filter fun y ↦ ∃ (hy : y ∈ D.Y₁) (y' : Y''), assign y' = Sum.inl ⟨y, hy⟩
  let M₃' : Finset (Sym2 V) :=
    M₃.filter fun e ↦ ∃ (he : e ∈ M₃) (y' : Y''), assign y' = Sum.inr ⟨e, he⟩
  have hY''_card_eq : Y''.card = Y₁'.card + M₃'.card := by
    let S₁ : Finset Y'' := Finset.univ.filter fun y' ↦ (assign y').isLeft
    let S₂ : Finset Y'' := Finset.univ.filter fun y' ↦ (assign y').isRight
    have hS_disj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro y' h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      cases h : assign y' <;> simp_all
    have hS_univ : S₁ ∪ S₂ = Finset.univ := by
      ext y'
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S₁, S₂]
      cases assign y' <;> simp
    have h1 : S₁.card = Y₁'.card := by
      have h_inl : ∀ x : S₁, ∃ y : D.Y₁, assign x.1 = Sum.inl y := by
        rintro ⟨y', hy'⟩
        have hL := (Finset.mem_filter.mp hy').2
        cases h : assign y' with
        | inl y => exact ⟨y, rfl⟩
        | inr _ => rw [h] at hL; simp at hL
      let f : S₁ → Y₁' := fun x ↦
        ⟨(Classical.choose (h_inl x)).1,
          Finset.mem_filter.mpr ⟨(Classical.choose (h_inl x)).2,
            (Classical.choose (h_inl x)).2, x.1, Classical.choose_spec (h_inl x)⟩⟩
      have hf : Function.Bijective f := by
        refine ⟨fun a b heq ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
        · have hya : (Classical.choose (h_inl a)).1 = (Classical.choose (h_inl b)).1 := by
            simpa [f] using congrArg Subtype.val heq
          have hyab : Classical.choose (h_inl a) = Classical.choose (h_inl b) := Subtype.ext hya
          have ha := Classical.choose_spec (h_inl a)
          have hb := Classical.choose_spec (h_inl b)
          exact Subtype.ext (hassign_inj (ha.trans (hyab ▸ hb.symm)))
        · obtain ⟨_, hyY₁, y', hy'eq⟩ := Finset.mem_filter.mp hy
          let x : S₁ := ⟨y', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hy'eq]; rfl⟩⟩
          refine ⟨x, Subtype.ext ?_⟩
          dsimp only [f]
          have hx := Classical.choose_spec (h_inl x)
          have heq : Sum.inl (Classical.choose (h_inl x)) =
              (Sum.inl ⟨y, hyY₁⟩ : D.Y₁ ⊕ residualMatchingEdges D) := hx.symm.trans hy'eq
          exact congrArg Subtype.val (Sum.inl.inj heq)
      have hcard := Fintype.card_of_bijective hf
      rw [Fintype.card_coe, Fintype.card_coe] at hcard
      exact hcard
    have h2 : S₂.card = M₃'.card := by
      have h_inr : ∀ x : S₂, ∃ e : residualMatchingEdges D, assign x.1 = Sum.inr e := by
        rintro ⟨y', hy'⟩
        have hR := (Finset.mem_filter.mp hy').2
        cases h : assign y' with
        | inr e => exact ⟨e, rfl⟩
        | inl _ => rw [h] at hR; simp at hR
      let f : S₂ → M₃' := fun x ↦
        ⟨(Classical.choose (h_inr x)).1,
          Finset.mem_filter.mpr ⟨(Classical.choose (h_inr x)).2,
            (Classical.choose (h_inr x)).2, x.1, Classical.choose_spec (h_inr x)⟩⟩
      have hf : Function.Bijective f := by
        refine ⟨fun a b heq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
        · have hea : (Classical.choose (h_inr a)).1 = (Classical.choose (h_inr b)).1 := by
            simpa [f] using congrArg Subtype.val heq
          have heab : Classical.choose (h_inr a) = Classical.choose (h_inr b) := Subtype.ext hea
          have ha := Classical.choose_spec (h_inr a)
          have hb := Classical.choose_spec (h_inr b)
          exact Subtype.ext (hassign_inj (ha.trans (heab ▸ hb.symm)))
        · obtain ⟨_, heM3, y', hy'eq⟩ := Finset.mem_filter.mp he
          let x : S₂ := ⟨y', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hy'eq]; rfl⟩⟩
          refine ⟨x, Subtype.ext ?_⟩
          dsimp only [f]
          have hx := Classical.choose_spec (h_inr x)
          have heq : Sum.inr (Classical.choose (h_inr x)) =
              (Sum.inr ⟨e, heM3⟩ : D.Y₁ ⊕ residualMatchingEdges D) := hx.symm.trans hy'eq
          exact congrArg Subtype.val (Sum.inr.inj heq)
      have hcard := Fintype.card_of_bijective hf
      rw [Fintype.card_coe, Fintype.card_coe] at hcard
      exact hcard
    calc
      Y''.card = (Finset.univ : Finset Y'').card := (Fintype.card_coe Y'').symm
      _ = S₁.card + S₂.card := by rw [← hS_univ, Finset.card_union_of_disjoint hS_disj]
      _ = Y₁'.card + M₃'.card := by rw [h1, h2]
  -- Define `Y₃`: endpoints of edges in `M₃ \ M₃'` that have a neighbor in `Y'''`.
  let Y₃ : Finset V := Finset.univ.filter fun z ↦
    (∃ e ∈ M₃ \ M₃', z ∈ e) ∧ ∃ y' ∈ Y''', G.Adj z y'
  -- At most one endpoint of each edge in `M₃ \ M₃'` belongs to `Y₃`.
  have hY₃_card : Y₃.card ≤ (M₃ \ M₃').card := by
    have hexZ : ∀ z : Y₃, ∃ e, e ∈ M₃ \ M₃' ∧ z.1 ∈ e := fun ⟨z, hz⟩ ↦ by
      obtain ⟨_, ⟨e, he, hze⟩, _⟩ := Finset.mem_filter.mp hz
      exact ⟨e, he, hze⟩
    let eOfZ : Y₃ → ↥(M₃ \ M₃') := fun z ↦
      ⟨Classical.choose (hexZ z), (Classical.choose_spec (hexZ z)).1⟩
    have heOfZ_inj : Function.Injective eOfZ := by
      rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ heq
      by_contra hne
      have hne_z : z₁ ≠ z₂ := fun h ↦ hne (Subtype.ext h)
      have he1 := Classical.choose_spec (hexZ ⟨z₁, hz₁⟩)
      have he2 := Classical.choose_spec (hexZ ⟨z₂, hz₂⟩)
      let e := (eOfZ ⟨z₁, hz₁⟩).1
      have hz₁e : z₁ ∈ e := he1.2
      have hz₂e : z₂ ∈ e := by
        dsimp only [e]
        rw [congrArg Subtype.val heq]
        exact he2.2
      have he_eq : e = s(z₁, z₂) := by
        revert hz₁e hz₂e
        refine Sym2.ind (fun a b hz₁e hz₂e ↦ ?_) e
        rcases Sym2.mem_iff.mp hz₁e with rfl | rfl <;> rcases Sym2.mem_iff.mp hz₂e with rfl | rfl
        · exact False.elim (hne_z rfl)
        · rfl
        · exact Sym2.eq_swap
        · exact False.elim (hne_z rfl)
      obtain ⟨_, _, y'₁, hy'₁, hz₁y₁⟩ := Finset.mem_filter.mp hz₁
      obtain ⟨_, _, y'₂, hy'₂, hz₂y₂⟩ := Finset.mem_filter.mp hz₂
      have heM3 : e ∈ M₃ := (Finset.mem_sdiff.mp he1.1).1
      by_cases hy'eq : y'₁ = y'₂
      · subst hy'eq
        have hy'₁_Y' : y'₁ ∈ Y' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy'₁).1).1
        have hy'₁_L : IsLocallySuperior G y'₁ :=
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy'₁).1).2
        have hmemY'' : y'₁ ∈ Y'' := by
          refine Finset.mem_filter.mpr ⟨hy'₁_Y', hy'₁_L, Or.inr (Or.inl ⟨e, heM3, fun z hze ↦ ?_⟩)⟩
          rw [he_eq] at hze
          rcases Sym2.mem_iff.mp hze with rfl | rfl
          · exact hz₁y₁.symm
          · exact hz₂y₂.symm
        exact (Finset.mem_sdiff.mp hy'₁).2 hmemY''
      · obtain ⟨y₁, hy₁Y, rfl⟩ := Finset.mem_image.mp
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy'₁).1).1
        obtain ⟨y₂, hy₂Y, rfl⟩ := Finset.mem_image.mp
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy'₂).1).1
        have hne_y : y₁ ≠ y₂ := fun h ↦ hy'eq (congrArg (matchingPartner hM) h)
        obtain ⟨x₁, x₂, hx₁, hx₂, hxne, hx1y1, hx2y2⟩ :=
          exists_distinct_X_neighbors D hy₁Y hy₂Y hne_y
        have heM : e ∈ M.edgeSet := Set.mem_toFinset.mp (Finset.mem_filter.mp heM3).1
        have hz₁z₂ : M.Adj z₁ z₂ := by simpa [he_eq] using heM
        have hnotY := (Finset.mem_filter.mp heM3).2
        have hsep1z : s(y₁, matchingPartner hM y₁) ≠ s(z₁, z₂) := fun h ↦
          (hnotY y₁ (he_eq ▸ h ▸ Sym2.mem_mk_left _ _)).1 hy₁Y
        have hsep2z : s(y₂, matchingPartner hM y₂) ≠ s(z₁, z₂) := fun h ↦
          (hnotY y₂ (he_eq ▸ h ▸ Sym2.mem_mk_left _ _)).1 hy₂Y
        have hsep12 : s(y₁, matchingPartner hM y₁) ≠ s(y₂, matchingPartner hM y₂) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨h', _⟩
          · exact hne_y h'
          · exact hYp.2 y₂ hy₂Y (h' ▸ hy₁Y)
        exact not_augmenting_path_7 hM hmax hx₁ hx₂ hxne
          (matchingPartner_adj hM (hYp.1 y₁ hy₁Y)) hz₁z₂ (matchingPartner_adj hM (hYp.1 y₂ hy₂Y))
          hsep1z hsep2z hsep12 hx1y1.symm hz₁y₁.symm hz₂y₂ hx2y2
    have hcard := Fintype.card_le_of_injective eOfZ heOfZ_inj
    rw [Fintype.card_coe, Fintype.card_coe] at hcard
    exact hcard
  -- Build bipartite planar graph `G''` between `A'' = X₂ ∪ Y'''` and `B'' = Y₂ ∪ (Y₁ \ Y₁') ∪ Y₃`.
  let A'' : Finset V := D.X₂ ∪ Y'''
  let B'' : Finset V := D.Y₂ ∪ (D.Y₁ \ Y₁') ∪ Y₃
  have hY'''_sub_Y' : Y''' ⊆ Y' := fun u hu ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).1
  have hY_Y'_disj : Disjoint Y Y' := by
    rw [Finset.disjoint_left]
    intro u huY huY'
    obtain ⟨v, hvY, rfl⟩ := Finset.mem_image.mp huY'
    exact hYp.2 v hvY huY
  have hY₃_not_Y : ∀ z ∈ Y₃, z ∉ Y ∧ z ∉ Y' := by
    intro z hz
    obtain ⟨_, ⟨e, he, hze⟩, _⟩ := Finset.mem_filter.mp hz
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2 z hze
  have hX₂_Y'''_disj : Disjoint D.X₂ Y''' := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨u, huY, rfl⟩ := Finset.mem_image.mp (hY'''_sub_Y' hy)
    exact (D.mem_X_of_mem_X₂ hx).2 (matchingPartner_mem hM (hYp.1 u huY))
  have hAB''_disj : Disjoint A'' B'' := by
    rw [Finset.disjoint_left]
    intro u huA huB
    have huB_M : u ∈ M.verts := by
      rcases Finset.mem_union.mp huB with hu12 | hu3
      · rcases Finset.mem_union.mp hu12 with hu2 | hu1
        · exact D.Y₂_sub_verts hmax hu2
        · exact D.Y₁_sub_verts u (Finset.mem_sdiff.mp hu1).1
      · obtain ⟨_, ⟨e, he, hue⟩, _⟩ := Finset.mem_filter.mp hu3
        have heM : e ∈ M.edgeSet :=
          Set.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hue with rfl | rfl
          · exact M.edge_vert heM
          · exact M.edge_vert heM.symm
    rcases Finset.mem_union.mp huA with hx₂ | hy'''
    · exact (D.mem_X_of_mem_X₂ hx₂).2 huB_M
    · have huY' : u ∈ Y' := hY'''_sub_Y' hy'''
      rcases Finset.mem_union.mp huB with hu12 | hu3
      · rcases Finset.mem_union.mp hu12 with hu2 | hu1
        · exact Finset.disjoint_left.mp hY_Y'_disj (Finset.mem_union_right _ hu2) huY'
        · exact Finset.disjoint_left.mp hY_Y'_disj
            (Finset.mem_union_left _ (Finset.mem_sdiff.mp hu1).1) huY'
      · exact (hY₃_not_Y u hu3).2 huY'
  -- Every neighbor of `y' ∈ Y'''` lies in `B''`, and `deg(y') ≥ 3`.
  have hY'''_nbr_in_B'' : ∀ y' ∈ Y''', ∀ w : V, G.Adj y' w → w ∈ B'' := by
    intro y' hy''' w hy'w
    have hy'Y' : y' ∈ Y' := hY'''_sub_Y' hy'''
    have hy'L : IsLocallySuperior G y' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy''').1).2
    have hy'_not_Y'' : y' ∉ Y'' := (Finset.mem_sdiff.mp hy''').2
    have hwM : w ∈ M.verts := by
      by_contra hnw
      exact hy'_not_Y'' (Finset.mem_filter.mpr ⟨hy'Y', hy'L, Or.inr (Or.inr ⟨w, hnw, hy'w⟩)⟩)
    have hw_not_Y' : w ∉ Y' := fun hwY' ↦ Y'_indep hmax D y' hy'Y' w hwY' hy'w
    by_cases hwY₂ : w ∈ D.Y₂
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hwY₂)
    · by_cases hwY₁ : w ∈ D.Y₁
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwY₁, ?_⟩))
        intro hwY₁'
        obtain ⟨_, _, y₀', hy₀'eq⟩ := Finset.mem_filter.mp hwY₁'
        have hprop := hassign_prop y₀'
        rw [hy₀'eq] at hprop
        have hne : y' ≠ y₀'.1 := fun h ↦ hy'_not_Y'' (h ▸ y₀'.2)
        exact hprop y' hy'Y' hne hy'w.symm
      · -- `w` is an endpoint of some `e = s(w, M(w)) ∈ M₃ \ M₃'`.
        let w' := matchingPartner hM w
        have hww' : M.Adj w w' := matchingPartner_adj hM hwM
        have hw_not_Y : w ∉ Y := fun h ↦ (Finset.mem_union.mp h).elim hwY₁ hwY₂
        have hw'_not_Y : w' ∉ Y := fun h ↦
          hw_not_Y' (Finset.mem_image.mpr ⟨w', h, matchingPartner_involutive hM hwM⟩)
        have hw'_not_Y' : w' ∉ Y' := fun h ↦ by
          obtain ⟨u, huY, hu_eq⟩ := Finset.mem_image.mp h
          dsimp only [w'] at hu_eq
          have hwu : w = u := by
            rw [← matchingPartner_involutive hM hwM, ← hu_eq,
              matchingPartner_involutive hM (hYp.1 u huY)]
          exact hw_not_Y (hwu ▸ huY)
        have heM3 : s(w, w') ∈ M₃ := by
          refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hww', fun u hu ↦ ?_⟩
          rcases Sym2.mem_iff.mp hu with rfl | rfl
          · exact ⟨hw_not_Y, hw_not_Y'⟩
          · exact ⟨hw'_not_Y, hw'_not_Y'⟩
        have he_not_M3' : s(w, w') ∉ M₃' := by
          intro hmem
          obtain ⟨_, _, y₀', hy₀'eq⟩ := Finset.mem_filter.mp hmem
          have hprop := hassign_prop y₀'
          rw [hy₀'eq] at hprop
          have hne : y' ≠ y₀'.1 := fun h ↦ hy'_not_Y'' (h ▸ y₀'.2)
          exact hprop w (Sym2.mem_mk_left w w') y' hy'Y' hne hy'w.symm
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨s(w, w'), Finset.mem_sdiff.mpr ⟨heM3, he_not_M3'⟩,
            Sym2.mem_mk_left w w'⟩, y', hy''', hy'w.symm⟩)
  have hA''_deg_ge_3 : ∀ a ∈ A'', 3 ≤ (G.neighborSet a).ncard ∧ ∀ w, G.Adj a w → w ∈ B'' := by
    intro a ha
    rcases Finset.mem_union.mp ha with hx₂ | hy'''
    · exact ⟨obs_X2_degree_ge hmax D hx₂, fun w haw ↦
        Finset.mem_union_left _ (Finset.mem_union_left _ ((D.mem_Y₂_iff w).mpr ⟨a, hx₂, haw.symm⟩))⟩
    · have hy'Y' : a ∈ Y' := hY'''_sub_Y' hy'''
      have hy'L : IsLocallySuperior G a := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy''').1).2
      have h2 := deg_ge_two_of_mem_Y'_locallySuperior hmax D hy'Y' hy'L
      have hne2 : (G.neighborSet a).ncard ≠ 2 := fun h ↦
        (Finset.mem_sdiff.mp hy''').2 (Finset.mem_filter.mpr ⟨hy'Y', hy'L, Or.inl h⟩)
      exact ⟨by omega, hY'''_nbr_in_B'' a hy'''⟩
  -- Apply bipartite planar bound to `A''` and `B''`.
  have hA''_le_two_B'' : A''.card ≤ 2 * B''.card := by
    let U'' : Finset V := A'' ∪ B''
    let G'' : SimpleGraph U'' :=
      { Adj := fun u v ↦ G.Adj u.1 v.1 ∧
          ((u.1 ∈ A'' ∧ v.1 ∈ B'') ∨ (u.1 ∈ B'' ∧ v.1 ∈ A''))
        symm := ⟨fun _ _ ⟨h, hlr⟩ ↦
          ⟨h.symm, hlr.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h.ne rfl⟩ }
    have hbd : G''.edgeSet.ncard ≤ 2 * (A''.card + B''.card) :=
      bipartite_planar_edge_bound hP hAB''_disj
    have hlow : 3 * A''.card ≤ G''.edgeSet.ncard := by
      let _ : DecidableRel G''.Adj := Classical.decRel _
      rw [← G''.coe_edgeFinset, Set.ncard_coe_finset]
      have hsum : ∑ a ∈ A'', (G.neighborSet a).ncard ≤ G''.edgeFinset.card := by
        let f : (Σ a : A'', G.neighborSet a.1) → G''.edgeFinset := fun ⟨⟨a, ha⟩, ⟨w, hw⟩⟩ ↦
          have hwB : w ∈ B'' := (hA''_deg_ge_3 a ha).2 w hw
          ⟨s(⟨a, Finset.mem_union_left _ ha⟩, ⟨w, Finset.mem_union_right _ hwB⟩),
            mem_edgeFinset.mpr ⟨hw, Or.inl ⟨ha, hwB⟩⟩⟩
        have hf : Function.Injective f := by
          rintro ⟨⟨a₁, ha₁⟩, ⟨w₁, hw₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨w₂, hw₂⟩⟩ heq
          have hval : s((⟨a₁, Finset.mem_union_left _ ha₁⟩ : U''),
                ⟨w₁, Finset.mem_union_right _ ((hA''_deg_ge_3 a₁ ha₁).2 w₁ hw₁)⟩) =
              s((⟨a₂, Finset.mem_union_left _ ha₂⟩ : U''),
                ⟨w₂, Finset.mem_union_right _ ((hA''_deg_ge_3 a₂ ha₂).2 w₂ hw₂)⟩) :=
            congrArg Subtype.val heq
          rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, _⟩
          · have ha : a₁ = a₂ := congrArg Subtype.val h1
            have hw : w₁ = w₂ := congrArg Subtype.val h2
            subst ha; subst hw; rfl
          · have ha : a₁ = w₂ := congrArg Subtype.val h1
            exact False.elim (Finset.disjoint_left.mp hAB''_disj ha₁
              (ha ▸ (hA''_deg_ge_3 a₂ ha₂).2 w₂ hw₂))
        have hcard := Fintype.card_le_of_injective f hf
        simp only [Fintype.card_sigma, Fintype.card_coe] at hcard
        rw [← Finset.sum_coe_sort A'' (fun a ↦ (G.neighborSet a).ncard)]
        refine (Finset.sum_le_sum fun a _ ↦ ?_).trans hcard
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      have hdeg : 3 * A''.card ≤ ∑ a ∈ A'', (G.neighborSet a).ncard := by
        calc
          3 * A''.card = ∑ _ ∈ A'', 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ a ∈ A'', (G.neighborSet a).ncard := Finset.sum_le_sum fun a ha ↦
            (hA''_deg_ge_3 a ha).1
      exact hdeg.trans hsum
    omega
  -- Combine into Eq. (679): `|X₂| + |Y'''| + 2 |Y''| ≤ 2 |M|`.
  have hB''_le : B''.card + Y''.card ≤ matchingSize G := by
    have h1 : B''.card ≤ D.Y₂.card + (D.Y₁ \ Y₁').card + Y₃.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hY₁'_sub : Y₁' ⊆ D.Y₁ := Finset.filter_subset _ _
    have hM₃'_sub : M₃' ⊆ M₃ := Finset.filter_subset _ _
    have hs1 := Finset.card_sdiff_add_card_eq_card hY₁'_sub
    have hs2 := Finset.card_sdiff_add_card_eq_card hM₃'_sub
    omega
  have hX₂_Y'''_bound : D.X₂.card + Y'''.card + 2 * Y''.card ≤ 2 * matchingSize G := by
    have hA''_card : A''.card = D.X₂.card + Y'''.card :=
      Finset.card_union_of_disjoint hX₂_Y'''_disj
    omega
  -- Step 4: Count `|L| = |X₁| + |X₂| + |Z|` and bound `|Z|` in two ways.
  let Lf : Finset V := (locallySuperiorSet G).toFinset
  let Z : Finset V := Lf.filter fun u ↦ u ∈ M.verts
  have hL_card : locallySuperiorCount G = Lf.card := by
    rw [locallySuperiorCount_eq_ncard, ← Set.ncard_coe_finset, Set.coe_toFinset]
  have hL_split : Lf.card = D.X₁.card + D.X₂.card + Z.card := by
    have hU : Lf = (D.X₁ ∪ D.X₂) ∪ Z := by
      ext u
      simp only [Finset.mem_union, D.union_eq, mem_unmatchedLocallySuperior_iff, Finset.mem_filter,
        Set.mem_toFinset, mem_locallySuperiorSet_iff, Lf, Z]
      tauto
    have hDZ : Disjoint (D.X₁ ∪ D.X₂) Z := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      rw [D.union_eq, mem_unmatchedLocallySuperior_iff] at hu1
      exact hu1.2 (Finset.mem_filter.mp hu2).2
    rw [hU, Finset.card_union_of_disjoint hDZ, Finset.card_union_of_disjoint D.disjoint_X]
  have hZ_le_two_M : Z.card ≤ 2 * matchingSize G := by
    have hM_card : M.verts.toFinset.card = M.verts.ncard := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [← hmax, ← isMatching_ncard_verts_eq_two_mul_ncard_edgeSet hM, ← hM_card]
    exact Finset.card_le_card fun u hu ↦ Set.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
  -- Second bound on `|Z|`: `|Z| ≤ |Y₁| + |Y₂| + |Y''| + |Y'''| + 2 |M₃|` (Eq. (687) + `|Z₃| ≤
  -- 2|M₃|`).
  have hZ_sharp : Z.card ≤ D.Y₁.card + D.Y₂.card + Y''.card + Y'''.card + 2 * M₃.card := by
    let M₃_verts : Finset V := M.verts.toFinset \ (Y ∪ Y')
    have hM₃_verts_card : M₃_verts.card = 2 * M₃.card := by
      have hY'_card : Y'.card = Y.card :=
        Finset.card_image_of_injOn fun a ha b hb h ↦
          matchingPartner_injOn hM (hYp.1 a ha) (hYp.1 b hb) h
      have hYY'_sub : Y ∪ Y' ⊆ M.verts.toFinset := by
        intro u hu
        rw [Set.mem_toFinset]
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact hYp.1 u h1
        · obtain ⟨v, hvY, rfl⟩ := Finset.mem_image.mp h2
          exact matchingPartner_mem hM (hYp.1 v hvY)
      have hverts_all : M.verts.toFinset.card = 2 * matchingSize G := by
        rw [← hmax, ← isMatching_ncard_verts_eq_two_mul_ncard_edgeSet hM,
          ← Set.ncard_coe_finset, Set.coe_toFinset]
      have hs := Finset.card_sdiff_add_card_eq_card hYY'_sub
      change M₃_verts.card + (Y ∪ Y').card = M.verts.toFinset.card at hs
      rw [Finset.card_union_of_disjoint hY_Y'_disj, hY'_card,
        Finset.card_union_of_disjoint hY_disj.1] at hs
      omega
    have hZ_sub : Z ⊆ Y ∪ (Y'.filter fun v ↦ IsLocallySuperior G v) ∪ M₃_verts := by
      intro u hu
      obtain ⟨huL, huM⟩ := Finset.mem_filter.mp hu
      have huL' : IsLocallySuperior G u :=
        (mem_locallySuperiorSet_iff G u).mp (Set.mem_toFinset.mp huL)
      by_cases huY : u ∈ Y
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ huY)
      · by_cases huY' : u ∈ Y'
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huY', huL'⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr huM,
              fun h ↦ (Finset.mem_union.mp h).elim huY huY'⟩)
    have hY''_sub_LY' : Y'' ⊆ Y'.filter fun v ↦ IsLocallySuperior G v := fun u hu ↦ by
      obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨h1, h2⟩
    have hLY'_card : (Y'.filter fun v ↦ IsLocallySuperior G v).card = Y'''.card + Y''.card :=
      (Finset.card_sdiff_add_card_eq_card hY''_sub_LY').symm
    have h1 := (Finset.card_le_card hZ_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [Finset.card_union_of_disjoint hY_disj.1, hLY'_card, hM₃_verts_card] at h1
    omega
  have hX₁_le : D.X₁.card ≤ D.Y₁.card := by
    have := D.card_X₁_le; omega
  -- Combine both bounds:
  -- Bound 1: `|L| ≤ |Y₁| + 2 |Y₂| + 2 |M| = 3 |M| + |Y₂| - |M₃|`.
  -- Bound 2: `|L| ≤ 2 |Y₁| + |Y₂| + 2 |M| + 2 |M₃| = 3 |M| + |Y₁| + |M₃|`.
  -- Sum: `2 |L| ≤ 6 |M| + |Y₁| + |Y₂| ≤ 7 |M|`.
  rw [hL_card, hL_split]
  omega

end PlanarMainBound

end Papers.arxiv_2011_11706
