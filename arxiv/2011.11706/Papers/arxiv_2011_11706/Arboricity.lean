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

public import Papers.arxiv_2011_11706.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Locally Superior Estimator Bounds for Bounded Arboricity Graphs

This module formalizes the assignment procedure, Observations `obs:Y` and `obs:X2degree`, and
Lemma `lem:locally superior` from Section 2 of Hossein Jowhari, *An Estimator for Matching Size
in Low Arboricity Graphs with Two Applications* (`arXiv:2011.11706`, `main.tex:278-428`).

## Main definitions

* `Papers.arxiv_2011_11706.AssignmentDecomp`: the output of the iterative assignment procedure
  (`main.tex:321-333`, `442-449`) parameterized by a threshold `k : ℕ`, partitioning the unmatched
  locally superior vertices `X` into assigned vertices `X₁` (with owner map `owner : V → V` into
  matched vertices `Y₁`) and unassigned vertices `X₂`.

## Main results

* `Papers.arxiv_2011_11706.exists_assignmentDecomp`: termination and invariant soundness of the
  assignment procedure for any maximum matching `M` and threshold `k : ℕ`.
* `Papers.arxiv_2011_11706.obs_pair_not_both_in_Y2`: Observation `obs:Y` (`main.tex:357-361`)
  showing that `y` and `M(y)` cannot both lie in `Y₂ = N(X₂)` when `1 ≤ k` or `G` is acyclic.
* `Papers.arxiv_2011_11706.obs_X2_degree_ge`: Observation `obs:X2degree` (`main.tex:375-378`)
  showing that every vertex `x ∈ X₂` has degree at least `k + 2` (in particular `α + 1` when
  `k = α - 1` and `1 ≤ α`).
* `Papers.arxiv_2011_11706.locallySuperiorCount_bounds_of_arboricity`: Lemma
  `lem:locally superior` (`main.tex:290-294`), proving `m(G) ≤ ℓ(G) ≤ (α + 2) * m(G)` for every
  finite simple graph `G` with arboricity at most `α`.
-/

public section

namespace Papers.arxiv_2011_11706

open SimpleGraph

section AssignmentProcedure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of unmatched locally superior vertices `X = L \ V(M)` (`main.tex:304-305`). -/
noncomputable def unmatchedLocallySuperior (G : SimpleGraph V) (M : G.Subgraph) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ IsLocallySuperior G u ∧ u ∉ M.verts

omit [DecidableEq V] in
/-- Membership in `unmatchedLocallySuperior G M`. -/
theorem mem_unmatchedLocallySuperior_iff (G : SimpleGraph V) (M : G.Subgraph) (u : V) :
    u ∈ unmatchedLocallySuperior G M ↔ IsLocallySuperior G u ∧ u ∉ M.verts := by
  classical
  simp [unmatchedLocallySuperior]

/-- Output of the iterative assignment procedure (`main.tex:321-333`, `442-449`) for a maximum
matching `M` of `G` and assignment threshold `k : ℕ` (assigning all neighbors in `X_rem` of any
matched vertex `y` having between `1` and `k` remaining neighbors in `X_rem`). -/
structure AssignmentDecomp (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching) (k : ℕ) where
  /-- Assigned unmatched locally superior vertices `X₁ ⊆ X`. -/
  X₁ : Finset V
  /-- Unassigned unmatched locally superior vertices `X₂ = X \ X₁`. -/
  X₂ : Finset V
  /-- Selected matching-edge endpoints `Y₁ ⊆ V(M)` used during the assignment procedure. -/
  Y₁ : Finset V
  /-- Assignment map sending each `x ∈ X₁` to the vertex `y ∈ Y₁` that claimed it. -/
  owner : V → V
  /-- `X₁` and `X₂` partition `X`. -/
  union_eq : X₁ ∪ X₂ = unmatchedLocallySuperior G M
  /-- `X₁` and `X₂` are disjoint. -/
  disjoint_X : Disjoint X₁ X₂
  /-- Every vertex in `Y₁` is matched in `M`. -/
  Y₁_sub_verts : ∀ y ∈ Y₁, y ∈ M.verts
  /-- No matching edge contributes both endpoints to `Y₁`. -/
  Y₁_no_partner : ∀ y ∈ Y₁, matchingPartner hM y ∉ Y₁
  /-- Every `x ∈ X₁` is adjacent to its owner `owner x ∈ Y₁`. -/
  owner_mem_adj : ∀ x ∈ X₁, owner x ∈ Y₁ ∧ G.Adj (owner x) x
  /-- Every `y ∈ Y₁` claims between `1` and `k` vertices in `X₁`. -/
  fiber_bounds : ∀ y ∈ Y₁,
    1 ≤ (X₁.filter fun x ↦ owner x = y).card ∧ (X₁.filter fun x ↦ owner x = y).card ≤ k
  /-- Neither `y ∈ Y₁` nor its partner `M(y)` has any neighbor in `X₂`. -/
  no_Y₁_edge_X₂ : ∀ y ∈ Y₁, ∀ x ∈ X₂, ¬G.Adj y x ∧ ¬G.Adj (matchingPartner hM y) x
  /-- Termination condition: every vertex adjacent to `X₂` has at least `k + 1` neighbors in
  `X₂`. -/
  Y₂_deg_in_X₂ : ∀ y : V, (∃ x ∈ X₂, G.Adj y x) → k + 1 ≤ ({x : V | x ∈ X₂ ∧ G.Adj y x}).ncard

/-- The neighborhood `Y₂ = N(X₂)` of the unassigned locally superior vertices
(`main.tex:359`, `462`). -/
noncomputable def AssignmentDecomp.Y₂ {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    {k : ℕ} (D : AssignmentDecomp G M hM k) : Finset V := by
  classical
  exact Finset.univ.filter fun y ↦ ∃ x ∈ D.X₂, G.Adj y x

/-- Membership in `D.Y₂`. -/
theorem AssignmentDecomp.mem_Y₂_iff {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    {k : ℕ} (D : AssignmentDecomp G M hM k) (y : V) :
    y ∈ D.Y₂ ↔ ∃ x ∈ D.X₂, G.Adj y x := by
  classical
  simp [AssignmentDecomp.Y₂]

/-- `Finset.filter` form of `Y₂_deg_in_X₂`. -/
theorem AssignmentDecomp.card_filter_adj_ge {G : SimpleGraph V} {M : G.Subgraph}
    {hM : M.IsMatching} {k : ℕ} (D : AssignmentDecomp G M hM k) (y : V)
    [DecidablePred (G.Adj y)] (hy : ∃ x ∈ D.X₂, G.Adj y x) :
    k + 1 ≤ (D.X₂.filter fun x ↦ G.Adj y x).card := by
  rw [← Set.ncard_coe_finset]
  convert D.Y₂_deg_in_X₂ y hy using 2
  ext x
  simp

/-- Every vertex in `X₁` belongs to `X`, hence is locally superior and unmatched. -/
theorem AssignmentDecomp.mem_X_of_mem_X₁ {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    {k : ℕ} (D : AssignmentDecomp G M hM k) {x : V} (hx : x ∈ D.X₁) :
    IsLocallySuperior G x ∧ x ∉ M.verts := by
  classical
  have hmem : x ∈ unmatchedLocallySuperior G M := by
    rw [← D.union_eq]
    exact Finset.mem_union_left _ hx
  simpa [unmatchedLocallySuperior] using hmem

/-- Every vertex in `X₂` belongs to `X`, hence is locally superior and unmatched. -/
theorem AssignmentDecomp.mem_X_of_mem_X₂ {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    {k : ℕ} (D : AssignmentDecomp G M hM k) {x : V} (hx : x ∈ D.X₂) :
    IsLocallySuperior G x ∧ x ∉ M.verts := by
  classical
  have hmem : x ∈ unmatchedLocallySuperior G M := by
    rw [← D.union_eq]
    exact Finset.mem_union_right _ hx
  simpa [unmatchedLocallySuperior] using hmem

/-- Every vertex in `Y₂ = N(X₂)` is matched in `M` (`main.tex:311-312`). -/
theorem AssignmentDecomp.Y₂_sub_verts {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    (hmax : M.edgeSet.ncard = matchingSize G) {k : ℕ} (D : AssignmentDecomp G M hM k)
    {y : V} (hy : y ∈ D.Y₂) : y ∈ M.verts := by
  obtain ⟨x, hx, hyx⟩ := (D.mem_Y₂_iff y).mp hy
  by_contra hny
  exact not_adj_of_notMem_max_matching hM hmax hyx hny (D.mem_X_of_mem_X₂ hx).2

/-- `Y₁` and `Y₂` are disjoint, and no vertex of `Y₂` is the matching partner of a vertex in `Y₁`.
-/
theorem AssignmentDecomp.disjoint_Y₁_Y₂ {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    {k : ℕ} (D : AssignmentDecomp G M hM k) :
    Disjoint D.Y₁ D.Y₂ ∧ ∀ y ∈ D.Y₁, matchingPartner hM y ∉ D.Y₂ := by
  constructor
  · rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨x, hx, hyx⟩ := (D.mem_Y₂_iff y).mp hy2
    exact (D.no_Y₁_edge_X₂ y hy1 x hx).1 hyx
  · intro y hy1 hy2
    obtain ⟨x, hx, hyx⟩ := (D.mem_Y₂_iff _).mp hy2
    exact (D.no_Y₁_edge_X₂ y hy1 x hx).2 hyx

/-- Cardinality bound `|X₁| ≤ k * |Y₁|` from the assignment procedure (`main.tex:344`, `456`). -/
theorem AssignmentDecomp.card_X₁_le {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    {k : ℕ} (D : AssignmentDecomp G M hM k) : D.X₁.card ≤ k * D.Y₁.card := by
  classical
  have hpart : D.X₁.card = ∑ y ∈ D.Y₁, (D.X₁.filter fun x ↦ D.owner x = y).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨D.owner x, (D.owner_mem_adj x hx).1, hx, rfl⟩,
        fun ⟨_, _, hx, _⟩ ↦ hx⟩
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  calc
    D.X₁.card = ∑ y ∈ D.Y₁, (D.X₁.filter fun x ↦ D.owner x = y).card := hpart
    _ ≤ ∑ _ ∈ D.Y₁, k := Finset.sum_le_sum fun y hy ↦ (D.fiber_bounds y hy).2
    _ = k * D.Y₁.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Auxiliary recursion implementing the assignment procedure on an arbitrary subset
`R ⊆ unmatchedLocallySuperior G M`. -/
private theorem exists_assignment_aux (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (hmax : M.edgeSet.ncard = matchingSize G) (k : ℕ) :
    ∀ n : ℕ, ∀ R : Finset V, R.card = n → R ⊆ unmatchedLocallySuperior G M →
      ∃ (X₁ X₂ Y₁ : Finset V) (owner : V → V),
        X₁ ∪ X₂ = R ∧ Disjoint X₁ X₂ ∧
        (∀ y ∈ Y₁, y ∈ M.verts) ∧
        (∀ y ∈ Y₁, matchingPartner hM y ∉ Y₁) ∧
        (∀ x ∈ X₁, owner x ∈ Y₁ ∧ G.Adj (owner x) x) ∧
        (∀ y ∈ Y₁, 1 ≤ (X₁.filter fun x ↦ owner x = y).card ∧
          (X₁.filter fun x ↦ owner x = y).card ≤ k) ∧
        (∀ y ∈ Y₁, ∀ x ∈ X₂, ¬G.Adj y x ∧ ¬G.Adj (matchingPartner hM y) x) ∧
        (∀ y : V, (∃ x ∈ X₂, G.Adj y x) → k + 1 ≤ ({x : V | x ∈ X₂ ∧ G.Adj y x}).ncard) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hRcard hRsub
    by_cases hstep : ∃ y : V, (∃ x ∈ R, G.Adj y x) ∧ (R.filter fun x ↦ G.Adj y x).card ≤ k
    · obtain ⟨y, ⟨x₀, hx₀R, hyx₀⟩, hBcard⟩ := hstep
      have hx₀_unm : x₀ ∉ M.verts := by
        have hmem : IsLocallySuperior G x₀ ∧ x₀ ∉ M.verts := by
          simpa [unmatchedLocallySuperior] using hRsub hx₀R
        exact hmem.2
      have hyM : y ∈ M.verts := by
        by_contra hny
        exact not_adj_of_notMem_max_matching hM hmax hyx₀ hny hx₀_unm
      let B : Finset V := R.filter fun x ↦ G.Adj y x
      have hB_ne : B.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀R, hyx₀⟩⟩
      have hB_pos : 1 ≤ B.card := Finset.one_le_card.mpr hB_ne
      let R' : Finset V := R \ B
      have hR'_lt : R'.card < n := by
        dsimp only [R']
        rw [← hRcard]
        have hBsub : B ⊆ R := Finset.filter_subset _ R
        have := Finset.card_sdiff_add_card_eq_card hBsub
        omega
      have hR'_sub : R' ⊆ unmatchedLocallySuperior G M :=
        Finset.sdiff_subset.trans hRsub
      obtain ⟨X₁', X₂', Y₁', owner', hU', hD', hY₁M', hY₁np', hOwn', hFib', hNoE', hY₂'⟩ :=
        ih R'.card hR'_lt R' rfl hR'_sub
      have hy_no_R' : ∀ x ∈ R', ¬G.Adj y x := fun x hx h ↦
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, h⟩)
      have hyp_no_R' : ∀ x ∈ R', ¬G.Adj (matchingPartner hM y) x := by
        intro x hxR' hpx
        have hxR : x ∈ R := (Finset.mem_sdiff.mp hxR').1
        have hx_ne : x ≠ x₀ := fun h ↦
          (Finset.mem_sdiff.mp hxR').2 (h ▸ Finset.mem_filter.mpr ⟨hx₀R, hyx₀⟩)
        have hx_unm : x ∉ M.verts := by
          have hmem : IsLocallySuperior G x ∧ x ∉ M.verts := by
            simpa [unmatchedLocallySuperior] using hRsub hxR
          exact hmem.2
        exact not_augmenting_path_3 hM hmax hx₀_unm hx_unm hx_ne.symm
          (matchingPartner_adj hM hyM) hyx₀.symm hpx
      have hy_not_Y₁' : y ∉ Y₁' := by
        intro hy1
        obtain ⟨hpos, _⟩ := hFib' y hy1
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        have hxX₁' : x ∈ X₁' := (Finset.mem_filter.mp hx).1
        have hxR' : x ∈ R' := hU' ▸ Finset.mem_union_left _ hxX₁'
        have hadj : G.Adj y x := (Finset.mem_filter.mp hx).2 ▸ (hOwn' x hxX₁').2
        exact hy_no_R' x hxR' hadj
      have hyp_not_Y₁' : matchingPartner hM y ∉ Y₁' := by
        intro hyp1
        obtain ⟨hpos, _⟩ := hFib' _ hyp1
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        have hxX₁' : x ∈ X₁' := (Finset.mem_filter.mp hx).1
        have hxR' : x ∈ R' := hU' ▸ Finset.mem_union_left _ hxX₁'
        have hadj : G.Adj (matchingPartner hM y) x :=
          (Finset.mem_filter.mp hx).2 ▸ (hOwn' x hxX₁').2
        exact hyp_no_R' x hxR' hadj
      have hdisj_BR' : Disjoint B R' := disjoint_sdiff_self_right
      have hdisj_BX₁' : Disjoint B X₁' := hdisj_BR'.mono_right (hU' ▸ Finset.subset_union_left)
      have hdisj_BX₂' : Disjoint B X₂' := hdisj_BR'.mono_right (hU' ▸ Finset.subset_union_right)
      let X₁ := X₁' ∪ B
      let Y₁ := insert y Y₁'
      let owner : V → V := fun x ↦ if x ∈ B then y else owner' x
      refine ⟨X₁, X₂', Y₁, owner, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hY₂'⟩
      · have hBsub : B ⊆ R := Finset.filter_subset _ R
        calc
          X₁ ∪ X₂' = (X₁' ∪ X₂') ∪ B := by
            ext x; simp [X₁, or_comm]
          _ = R' ∪ B := by rw [hU']
          _ = R := Finset.sdiff_union_of_subset hBsub
      · exact Finset.disjoint_union_left.mpr ⟨hD', hdisj_BX₂'⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hyM
        · exact hY₁M' z hz'
      · intro z hz hzp
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · rcases Finset.mem_insert.mp hzp with heq | hzp'
          · exact matchingPartner_ne hM hyM heq
          · exact hyp_not_Y₁' hzp'
        · rcases Finset.mem_insert.mp hzp with heq | hzp'
          · have hzeq : z = matchingPartner hM y := by
              rw [← heq, matchingPartner_involutive hM (hY₁M' z hz')]
            exact hyp_not_Y₁' (hzeq ▸ hz')
          · exact hY₁np' z hz' hzp'
      · intro x hx
        rcases Finset.mem_union.mp hx with hx' | hxB
        · have hx_nB : x ∉ B := Finset.disjoint_right.mp hdisj_BX₁' hx'
          have h := hOwn' x hx'
          simp only [owner, ite_eq_right hx_nB, Y₁]
          exact ⟨Finset.mem_insert_of_mem h.1, h.2⟩
        · simp only [owner, ite_eq_left hxB, Y₁]
          exact ⟨Finset.mem_insert_self y Y₁', (Finset.mem_filter.mp hxB).2⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with hzy | hz'
        · subst hzy
          have hfilt : (X₁.filter fun x ↦ owner x = z) = B := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_union, owner, X₁]
            constructor
            · rintro ⟨hx1 | hxB, hown⟩
              · have hx_nB : x ∉ B := Finset.disjoint_right.mp hdisj_BX₁' hx1
                rw [ite_eq_right hx_nB] at hown
                exact False.elim (hy_not_Y₁' (hown ▸ (hOwn' x hx1).1))
              · exact hxB
            · intro hxB
              exact ⟨Or.inr hxB, ite_eq_left hxB⟩
          rw [hfilt]
          exact ⟨hB_pos, hBcard⟩
        · have hne : z ≠ y := fun h ↦ hy_not_Y₁' (h ▸ hz')
          have hfilt : (X₁.filter fun x ↦ owner x = z) = X₁'.filter fun x ↦ owner' x = z := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_union, owner, X₁]
            constructor
            · rintro ⟨hx1 | hxB, hown⟩
              · have hx_nB : x ∉ B := Finset.disjoint_right.mp hdisj_BX₁' hx1
                rw [ite_eq_right hx_nB] at hown
                exact ⟨hx1, hown⟩
              · rw [ite_eq_left hxB] at hown
                exact False.elim (hne hown.symm)
            · rintro ⟨hx1, hown⟩
              have hx_nB : x ∉ B := Finset.disjoint_right.mp hdisj_BX₁' hx1
              exact ⟨Or.inl hx1, by rw [ite_eq_right hx_nB]; exact hown⟩
          rw [hfilt]
          exact hFib' z hz'
      · intro z hz x hx₂
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · have hxR' : x ∈ R' := hU' ▸ Finset.mem_union_right _ hx₂
          exact ⟨hy_no_R' x hxR', hyp_no_R' x hxR'⟩
        · exact hNoE' z hz' x hx₂
    · push Not at hstep
      refine ⟨∅, R, ∅, id, by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
      intro y hy
      have hcard : k + 1 ≤ (R.filter fun x ↦ G.Adj y x).card := hstep y hy
      rw [← Set.ncard_coe_finset] at hcard
      convert hcard using 2
      ext x
      simp

/-- Existence of the assignment decomposition for any maximum matching `M` and threshold `k : ℕ`
(`main.tex:321-345`, `442-457`). -/
theorem exists_assignmentDecomp (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching)
    (hmax : M.edgeSet.ncard = matchingSize G) (k : ℕ) :
    Nonempty (AssignmentDecomp G M hM k) := by
  obtain ⟨X₁, X₂, Y₁, owner, hU, hD, hY₁M, hY₁np, hOwn, hFib, hNoE, hY₂⟩ :=
    exists_assignment_aux G M hM hmax k (unmatchedLocallySuperior G M).card
      (unmatchedLocallySuperior G M) rfl Finset.Subset.rfl
  exact ⟨⟨X₁, X₂, Y₁, owner, hU, hD, hY₁M, hY₁np, hOwn, hFib, hNoE, hY₂⟩⟩

/-- **Observation `obs:Y`** (`main.tex:357-373`): when `1 ≤ k` (or when `G` is acyclic), a
matched vertex `y` and its partner `M(y)` cannot both lie in `Y₂ = N(X₂)`. -/
theorem obs_pair_not_both_in_Y2 {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    (hmax : M.edgeSet.ncard = matchingSize G) {k : ℕ} (D : AssignmentDecomp G M hM k)
    (hk_or_acyc : 1 ≤ k ∨ G.IsAcyclic) {y : V} (hy : y ∈ D.Y₂) :
    matchingPartner hM y ∉ D.Y₂ := by
  classical
  intro hyp
  have hyM : y ∈ M.verts := D.Y₂_sub_verts hmax hy
  let y' := matchingPartner hM y
  have hyy' : M.Adj y y' := matchingPartner_adj hM hyM
  let B := D.X₂.filter fun x ↦ G.Adj y x
  let C := D.X₂.filter fun x ↦ G.Adj y' x
  have hBne : B.Nonempty := by
    obtain ⟨x, hx, hyx⟩ := (D.mem_Y₂_iff y).mp hy
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hyx⟩⟩
  have hCne : C.Nonempty := by
    obtain ⟨x, hx, hyx⟩ := (D.mem_Y₂_iff y').mp hyp
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hyx⟩⟩
  by_cases hgt : 1 < (B ∪ C).card
  · obtain ⟨x₁, hx₁B⟩ := hBne
    obtain ⟨x₂, hx₂BC, hx₂ne⟩ := Finset.exists_mem_ne hgt x₁
    have hx₁X₂ : x₁ ∈ D.X₂ := (Finset.mem_filter.mp hx₁B).1
    have hyx₁ : G.Adj y x₁ := (Finset.mem_filter.mp hx₁B).2
    rcases Finset.mem_union.mp hx₂BC with hx₂B | hx₂C
    · obtain ⟨x₃, hx₃C⟩ := hCne
      have hx₃X₂ : x₃ ∈ D.X₂ := (Finset.mem_filter.mp hx₃C).1
      have hy'x₃ : G.Adj y' x₃ := (Finset.mem_filter.mp hx₃C).2
      by_cases h31 : x₃ = x₁
      · have hx₂X₂ : x₂ ∈ D.X₂ := (Finset.mem_filter.mp hx₂B).1
        have hyx₂ : G.Adj y x₂ := (Finset.mem_filter.mp hx₂B).2
        exact not_augmenting_path_3 hM hmax (D.mem_X_of_mem_X₂ hx₂X₂).2
          (D.mem_X_of_mem_X₂ hx₃X₂).2 (h31 ▸ hx₂ne) hyy' hyx₂.symm hy'x₃
      · exact not_augmenting_path_3 hM hmax (D.mem_X_of_mem_X₂ hx₁X₂).2
          (D.mem_X_of_mem_X₂ hx₃X₂).2 (Ne.symm h31) hyy' hyx₁.symm hy'x₃
    · have hx₂X₂ : x₂ ∈ D.X₂ := (Finset.mem_filter.mp hx₂C).1
      have hy'x₂ : G.Adj y' x₂ := (Finset.mem_filter.mp hx₂C).2
      exact not_augmenting_path_3 hM hmax (D.mem_X_of_mem_X₂ hx₁X₂).2
        (D.mem_X_of_mem_X₂ hx₂X₂).2 hx₂ne.symm hyy' hyx₁.symm hy'x₂
  · rcases hk_or_acyc with hk | hacyc
    · have hBge : k + 1 ≤ B.card := D.card_filter_adj_ge y ((D.mem_Y₂_iff y).mp hy)
      have hBle : B.card ≤ (B ∪ C).card := Finset.card_le_card Finset.subset_union_left
      omega
    · have hcard1 : (B ∪ C).card = 1 := by
        have hpos : 1 ≤ (B ∪ C).card :=
          Finset.one_le_card.mpr (hBne.mono Finset.subset_union_left)
        omega
      obtain ⟨x, hxB⟩ := hBne
      obtain ⟨x', hx'C⟩ := hCne
      have hxx' : x = x' := Finset.card_le_one.mp hcard1.le
        x (Finset.mem_union_left C hxB) x' (Finset.mem_union_right B hx'C)
      subst hxx'
      have hyx : G.Adj y x := (Finset.mem_filter.mp hxB).2
      have hy'x : G.Adj y' x := (Finset.mem_filter.mp hx'C).2
      let p : G.Walk y y :=
        Walk.cons (M.adj_sub hyy') (Walk.cons hy'x (Walk.cons hyx.symm Walk.nil))
      have htri : p.IsCycle := by
        refine ⟨⟨⟨?_⟩, by simp [p]⟩, ?_⟩
        · simp [p, hyy'.ne, hyx.ne, hy'x.ne, hyy'.ne.symm, hyx.ne.symm]
        · simp [p, hy'x.ne, hyy'.ne.symm, hyx.ne.symm]
      exact hacyc p htri

/-- **Observation `obs:X2degree`** (`main.tex:375-391`): every unassigned locally superior vertex
`x ∈ X₂` has degree at least `k + 2` (so at least `α + 1` when `k = α - 1` and `1 ≤ α`). -/
theorem obs_X2_degree_ge {G : SimpleGraph V} {M : G.Subgraph} {hM : M.IsMatching}
    (hmax : M.edgeSet.ncard = matchingSize G) {k : ℕ} (D : AssignmentDecomp G M hM k)
    {x : V} (hx : x ∈ D.X₂) :
    k + 2 ≤ (G.neighborSet x).ncard := by
  classical
  obtain ⟨y, hxy, hdeg_le⟩ := (D.mem_X_of_mem_X₂ hx).1.exists_adj_le
  have hyY₂ : y ∈ D.Y₂ := (D.mem_Y₂_iff y).mpr ⟨x, hx, hxy.symm⟩
  have hyM : y ∈ M.verts := D.Y₂_sub_verts hmax hyY₂
  have hy_X₂ : k + 1 ≤ (D.X₂.filter fun z ↦ G.Adj y z).card :=
    D.card_filter_adj_ge y ⟨x, hx, hxy.symm⟩
  let y' := matchingPartner hM y
  have hyy' : G.Adj y y' := matchingPartner_adj_G hM hyM
  have hy'_not_X₂ : y' ∉ D.X₂ := fun hy'X₂ ↦
    (D.mem_X_of_mem_X₂ hy'X₂).2 (matchingPartner_mem hM hyM)
  have hsub : insert y' (D.X₂.filter fun z ↦ G.Adj y z) ⊆ (G.neighborSet y).toFinset := by
    intro z hz
    rw [Set.mem_toFinset, mem_neighborSet]
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hyy'
    · exact (Finset.mem_filter.mp hz').2
  have hy'_not_filt : y' ∉ D.X₂.filter fun z ↦ G.Adj y z := fun h ↦
    hy'_not_X₂ (Finset.mem_filter.mp h).1
  have hcard_y : k + 2 ≤ (G.neighborSet y).ncard := by
    have hcard_eq : (G.neighborSet y).toFinset.card = (G.neighborSet y).ncard := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hy'_not_filt] at h1
    omega
  exact hcard_y.trans hdeg_le

end AssignmentProcedure

section ArboricityBound

variable {V : Type*} [Finite V]

/-- Helper: map a subset of matched vertices containing at most one endpoint per matching edge
injectively into `M.edgeSet`. -/
theorem card_le_ncard_edgeSet_of_no_partner {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {S : Finset V} (hS : ∀ y ∈ S, y ∈ M.verts)
    (hnp : ∀ y ∈ S, matchingPartner hM y ∉ S) :
    S.card ≤ M.edgeSet.ncard := by
  classical
  let f : S → M.edgeSet := fun y ↦
    ⟨s(y.1, matchingPartner hM y.1), matchingPartner_adj hM (hS y.1 y.2)⟩
  have hf : Function.Injective f := by
    intro y₁ y₂ heq
    have hval : s(y₁.1, matchingPartner hM y₁.1) = s(y₂.1, matchingPartner hM y₂.1) :=
      congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hval with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Subtype.ext h1
    · exact False.elim (hnp y₂.1 y₂.2 (h1 ▸ y₁.2))
  have hle := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq] at hle
  exact hle

/-- **Lemma `lem:locally superior`** (`main.tex:290-294`): if `G` is a finite simple graph with
arboricity at most `α`, then `m(G) ≤ ℓ(G) ≤ (α + 2) * m(G)`. -/
theorem locallySuperiorCount_bounds_of_arboricity (G : SimpleGraph V) {α : ℕ}
    (hα : HasArboricityLE G α) :
    matchingSize G ≤ locallySuperiorCount G ∧
      locallySuperiorCount G ≤ (α + 2) * matchingSize G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine ⟨matchingSize_le_locallySuperiorCount G, ?_⟩
  rcases Nat.eq_zero_or_pos α with rfl | hα_pos
  · have hbot := hα.eq_bot_of_zero
    subst hbot
    simp
  · obtain ⟨M, hM, hmax⟩ := exists_max_matching G
    obtain ⟨D⟩ := exists_assignmentDecomp G M hM hmax (α - 1)
    have hk_or : 1 ≤ α - 1 ∨ G.IsAcyclic := by
      by_cases h1 : α = 1
      · exact Or.inr (h1 ▸ hα |>.isAcyclic_of_one)
      · exact Or.inl (by omega)
    -- Bound `|Y₁| + |Y₂| ≤ |M|` because `Y₁ ∪ Y₂` contains at most one endpoint per matching edge.
    have hY_disj := D.disjoint_Y₁_Y₂
    have hY₁₂_card : D.Y₁.card + D.Y₂.card ≤ matchingSize G := by
      rw [← Finset.card_union_of_disjoint hY_disj.1, ← hmax]
      refine card_le_ncard_edgeSet_of_no_partner hM ?_ ?_
      · intro y hy
        rcases Finset.mem_union.mp hy with hy1 | hy2
        · exact D.Y₁_sub_verts y hy1
        · exact D.Y₂_sub_verts hmax hy2
      · intro y hy hmem
        rcases Finset.mem_union.mp hy with hy1 | hy2
        · rcases Finset.mem_union.mp hmem with hp1 | hp2
          · exact D.Y₁_no_partner y hy1 hp1
          · exact hY_disj.2 y hy1 hp2
        · rcases Finset.mem_union.mp hmem with hp1 | hp2
          · have hyM := D.Y₂_sub_verts hmax hy2
            have hinv := matchingPartner_involutive hM hyM
            exact hY_disj.2 _ hp1 (by rw [hinv]; exact hy2)
          · exact obs_pair_not_both_in_Y2 hmax D hk_or hy2 hp2
    -- Build the bipartite subgraph `G'` on `X₂ ∪ Y₂` with edges between `X₂` and `Y₂`.
    have hX₂Y₂_disj : Disjoint D.X₂ D.Y₂ := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (D.mem_X_of_mem_X₂ hx).2 (D.Y₂_sub_verts hmax hy)
    let U : Finset V := D.X₂ ∪ D.Y₂
    let G' : SimpleGraph U :=
      { Adj := fun u v ↦ G.Adj u.1 v.1 ∧
          ((u.1 ∈ D.X₂ ∧ v.1 ∈ D.Y₂) ∨ (u.1 ∈ D.Y₂ ∧ v.1 ∈ D.X₂))
        symm := ⟨fun _ _ ⟨h, hlr⟩ ↦
          ⟨h.symm, hlr.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ h.ne rfl⟩ }
    have hG'_le : G' ≤ G.induce (U : Set V) := fun _ _ h ↦ h.1
    have hG'_arb : HasArboricityLE G' α := (hα.induce (U : Set V)).mono hG'_le
    have hE'_upper : G'.edgeSet.ncard ≤ α * (D.X₂.card + D.Y₂.card) := by
      have h1 := hG'_arb.ncard_edgeSet_le
      rw [Nat.card_eq_fintype_card, Fintype.card_coe,
        Finset.card_union_of_disjoint hX₂Y₂_disj] at h1
      exact h1
    -- Lower bound `(α + 1) * |X₂| ≤ |E'|` from Observation `obs:X2degree`.
    have hE'_lower : (α + 1) * D.X₂.card ≤ G'.edgeSet.ncard := by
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
      have hdeg_ge : (α + 1) * D.X₂.card ≤ ∑ x ∈ D.X₂, (G.neighborSet x).ncard := by
        calc
          (α + 1) * D.X₂.card = ∑ _ ∈ D.X₂, (α + 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ D.X₂, (G.neighborSet x).ncard := Finset.sum_le_sum fun x hx ↦ by
            have h := obs_X2_degree_ge hmax D hx
            omega
      exact hdeg_ge.trans hsum
    have hX₂_le : D.X₂.card ≤ α * D.Y₂.card := by nlinarith
    have hX₁_le : D.X₁.card ≤ (α - 1) * D.Y₁.card := D.card_X₁_le
    -- Count `|L| = |X₁| + |X₂| + |Z|` where `Z = L ∩ V(M)` has `|Z| ≤ 2 * |M|`.
    let Lf : Finset V := (locallySuperiorSet G).toFinset
    let Z : Finset V := Lf.filter fun u ↦ u ∈ M.verts
    have hL_card : locallySuperiorCount G = Lf.card := by
      rw [locallySuperiorCount_eq_ncard, ← Set.ncard_coe_finset, Set.coe_toFinset]
    have hL_split : Lf.card = D.X₁.card + D.X₂.card + Z.card := by
      have hU : Lf = (D.X₁ ∪ D.X₂) ∪ Z := by
        ext u
        simp only [Finset.mem_union, D.union_eq, unmatchedLocallySuperior, Finset.mem_filter,
          Finset.mem_univ, true_and, Set.mem_toFinset, mem_locallySuperiorSet_iff, Lf, Z]
        tauto
      have hDZ : Disjoint (D.X₁ ∪ D.X₂) Z := by
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        rw [D.union_eq] at hu1
        have h1 : u ∉ M.verts := (Finset.mem_filter.mp hu1).2.2
        have h2 : u ∈ M.verts := (Finset.mem_filter.mp hu2).2
        exact h1 h2
      rw [hU, Finset.card_union_of_disjoint hDZ, Finset.card_union_of_disjoint D.disjoint_X]
    have hZ_le : Z.card ≤ 2 * matchingSize G := by
      have hM_card : M.verts.toFinset.card = M.verts.ncard := by
        rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      rw [← hmax, ← isMatching_ncard_verts_eq_two_mul_ncard_edgeSet hM, ← hM_card]
      refine Finset.card_le_card fun u hu ↦ Set.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
    rw [hL_card, hL_split]
    have hsub_mul : (α - 1) * D.Y₁.card + α * D.Y₂.card ≤ α * (D.Y₁.card + D.Y₂.card) := by
      have h1 : (α - 1) * D.Y₁.card ≤ α * D.Y₁.card := Nat.mul_le_mul_right _ (Nat.sub_le α 1)
      linarith
    have hbound : α * (D.Y₁.card + D.Y₂.card) ≤ α * matchingSize G :=
      Nat.mul_le_mul_left α hY₁₂_card
    linarith

end ArboricityBound

end Papers.arxiv_2011_11706
