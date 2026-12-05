module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adarsh Srinivasan, N S Narayanaswamy, "The
   Connected Domination Number of Grids", arXiv:2011.11328 (v1),
   https://arxiv.org/abs/2011.11328v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11328.Defs

/-!
# Handshake Lemma, Corner-Free Minimum CDS, and Boundary Identity

Combinatorial counting lemmas, grid reflection symmetries, corner-elimination symmetry reductions,
and the boundary-loss identity (with Case 1 errata counterexample and sharp repair) for connected
dominating sets of finite rectangular grid graphs `rectGridGraph n m`.

## Main declarations

- `Papers.arxiv_2011_11328.handshake_tree`,
  `Papers.arxiv_2011_11328.handshake_connected_le`,
  `Papers.arxiv_2011_11328.handshake_induced`: leaf-join handshake equality for spanning
  trees and inequality for connected subgraphs of `inducedGraph S`.
- `Papers.arxiv_2011_11328.rowReflectIso`, `Papers.arxiv_2011_11328.colReflectIso`:
  horizontal and vertical reflection automorphisms of `rectGridGraph n m`.
- `Papers.arxiv_2011_11328.exists_cornerFree_min_cds`: every grid `rectGridGraph n m` with
  `3 ≤ n` and `3 ≤ m` admits a minimum connected dominating set disjoint from `gridCorners n m`.
- `Papers.arxiv_2011_11328.bnd_exact_identity`, `Papers.arxiv_2011_11328.bnd_of_cornerFree`,
  `Papers.arxiv_2011_11328.bnd_le`, `Papers.arxiv_2011_11328.errata_bnd_counterexample`:
  exact vertex-loss-excess-corner identity `nm + c(S) + ℓ(S) + e(S) = 5|S|`, its corner-free
  specialization and general inequality, and the `4 × 4` counterexample to the corner-unaware
  equality.

## Source correspondence

- `paper.tex:139-149`: `handshake_tree`, `handshake_connected_le`,
  `handshake_induced`.
- `paper.tex:151-157`: `exists_cornerFree_min_cds`.
- `paper.tex:158-165`: `bnd_exact_identity`, `bnd_of_cornerFree`, `bnd_le`,
  `errata_bnd_counterexample`.

## Formalization Notes

- `paper.tex:158-160`: states `nm = 5|S| - \ell(S) - e(S)` for arbitrary CDS `S`,
  which omits the corner-count term `c(S)` when `S` contains grid corners (witnessed by
  `errata_bnd_counterexample`). Repaired by `bnd_exact_identity`, `bnd_of_cornerFree`, and
  `bnd_le`.
-/

public section

namespace Papers.arxiv_2011_11328

open Combinatorics.Grid SimpleGraph

/-! ### 1. Handshake Lemma for Grid Subgraphs and Spanning Trees -/

section Handshake

private lemma handshake_degree_sum_relation {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} (hHle : H ≤ inducedGraph S) (hconn : H.Connected)
    (hcard : 2 ≤ S.card) [DecidableRel H.Adj] :
    2 * S.card + degThreeCount H + 2 * degFourCount H = 2 * H.edgeFinset.card + leafCount H := by
  have hsum : ∑ u : S, (H.degree u + if H.degree u = 1 then 1 else 0) =
      ∑ u : S, (2 + (if H.degree u = 3 then 1 else 0) +
        2 * if H.degree u = 4 then 1 else 0) :=
    Finset.sum_congr rfl fun u _ ↦ by
      have := degree_pos_of_connected hconn hcard u
      have := degree_le_four_of_le hHle u; split_ifs <;> omega
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, smul_eq_mul, ← Finset.mul_sum] at hsum
  rw [H.sum_degrees_eq_twice_card_edges, ← leafCount_eq_card_filter_degree H,
    ← degThreeCount_eq_card_filter_degree H, ← degFourCount_eq_card_filter_degree H] at hsum
  omega

/-- Handshake equality for any spanning tree `T ≤ inducedGraph S` on `2 ≤ S.card` vertices:
the number of leaves equals `d₃ + 2d₄ + 2`. -/
theorem handshake_tree {n m : ℕ} {S : Finset (Fin n × Fin m)} (hcard : 2 ≤ S.card)
    {T : SimpleGraph S} (hTle : T ≤ inducedGraph S) (hT : T.IsTree) :
    leafCount T = degThreeCount T + 2 * degFourCount T + 2 := by
  classical
  have := handshake_degree_sum_relation hTle hT.connected hcard
  have := hT.card_edgeFinset; rw [Fintype.card_coe] at this; omega

/-- Handshake inequality for any connected subgraph `H ≤ inducedGraph S`: the number of leaves
satisfies `l ≤ d₃ + 2d₄ + 2`. -/
theorem handshake_connected_le {n m : ℕ} {S : Finset (Fin n × Fin m)}
    {H : SimpleGraph S} (hHle : H ≤ inducedGraph S) (hconn : H.Connected) :
    leafCount H ≤ degThreeCount H + 2 * degFourCount H + 2 := by
  classical
  by_cases hcard : 2 ≤ S.card
  · have := handshake_degree_sum_relation hHle hconn hcard
    have hv := hconn.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_eq_fintype_card,
      ← SimpleGraph.edgeFinset_card] at hv; omega
  · have : Subsingleton S := by
      rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_coe]; omega
    rw [leafCount_eq_card_filter_degree, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
      fun u _ ↦ by have := SimpleGraph.degree_eq_zero_of_subsingleton (G := H) u; omega)]
    omega

/-- Handshake inequality for the induced subgraph `inducedGraph S` of any connected dominating set
`S` of `rectGridGraph n m`. -/
theorem handshake_induced {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m))) :
    inducedLeafCount S ≤ inducedDegThreeCount S + 2 * inducedDegFourCount S + 2 := by
  rw [inducedLeafCount_def, inducedDegThreeCount_def, inducedDegFourCount_def]
  exact handshake_connected_le le_rfl (by rw [inducedGraph_def]; exact hS.1)

end Handshake

/-! ### 2. Grid Symmetries and Isomorphism Invariance -/

section GridSymmetries

/-- Vertical reflection graph automorphism `(i, j) ↦ (n - 1 - i, j)` of `rectGridGraph n m`. -/
def rowReflectIso (n m : ℕ) : rectGridGraph n m ≃g rectGridGraph n m where
  toFun u := (⟨n - 1 - u.1.1, by omega⟩, u.2)
  invFun u := (⟨n - 1 - u.1.1, by omega⟩, u.2)
  left_inv u := Prod.ext (Fin.ext (by have := u.1.2; dsimp only; omega)) rfl
  right_inv u := Prod.ext (Fin.ext (by have := u.1.2; dsimp only; omega)) rfl
  map_rel_iff' {u v} := by
    have hu := u.1.2; have hv := v.1.2
    rw [rectGridGraph_adj, rectGridDist_def, rectGridGraph_adj, rectGridDist_def]
    change (((n - 1 - u.1.1 : ℕ) : ℤ) - ((n - 1 - v.1.1 : ℕ) : ℤ)).natAbs +
        ((u.2.1 : ℤ) - v.2.1).natAbs = 1 ↔
      ((u.1.1 : ℤ) - v.1.1).natAbs + ((u.2.1 : ℤ) - v.2.1).natAbs = 1
    omega

lemma rowReflectIso_apply {n m : ℕ} (u : Fin n × Fin m) :
    rowReflectIso n m u = (⟨n - 1 - u.1.1, by omega⟩, u.2) := by unfold rowReflectIso; rfl

@[simp, grind =] lemma fst_rowReflectIso {n m : ℕ} (u : Fin n × Fin m) :
    ((rowReflectIso n m u).1 : ℕ) = n - 1 - u.1.1 := by rw [rowReflectIso_apply]

@[simp, grind =] lemma snd_rowReflectIso {n m : ℕ} (u : Fin n × Fin m) :
    (rowReflectIso n m u).2 = u.2 := by rw [rowReflectIso_apply]

@[simp, grind =] lemma rowReflectIso_symm_apply {n m : ℕ} (u : Fin n × Fin m) :
    (rowReflectIso n m).symm u = rowReflectIso n m u := by unfold rowReflectIso; rfl

/-- Horizontal reflection graph automorphism `(i, j) ↦ (i, m - 1 - j)` of `rectGridGraph n m`. -/
def colReflectIso (n m : ℕ) : rectGridGraph n m ≃g rectGridGraph n m where
  toFun u := (u.1, ⟨m - 1 - u.2.1, by omega⟩)
  invFun u := (u.1, ⟨m - 1 - u.2.1, by omega⟩)
  left_inv u := Prod.ext rfl (Fin.ext (by have := u.2.2; dsimp only; omega))
  right_inv u := Prod.ext rfl (Fin.ext (by have := u.2.2; dsimp only; omega))
  map_rel_iff' {u v} := by
    have hu := u.2.2; have hv := v.2.2
    rw [rectGridGraph_adj, rectGridDist_def, rectGridGraph_adj, rectGridDist_def]
    change ((u.1.1 : ℤ) - v.1.1).natAbs +
        (((m - 1 - u.2.1 : ℕ) : ℤ) - ((m - 1 - v.2.1 : ℕ) : ℤ)).natAbs = 1 ↔
      ((u.1.1 : ℤ) - v.1.1).natAbs + ((u.2.1 : ℤ) - v.2.1).natAbs = 1
    omega

lemma colReflectIso_apply {n m : ℕ} (u : Fin n × Fin m) :
    colReflectIso n m u = (u.1, ⟨m - 1 - u.2.1, by omega⟩) := by unfold colReflectIso; rfl

@[simp, grind =] lemma fst_colReflectIso {n m : ℕ} (u : Fin n × Fin m) :
    (colReflectIso n m u).1 = u.1 := by rw [colReflectIso_apply]

@[simp, grind =] lemma snd_colReflectIso {n m : ℕ} (u : Fin n × Fin m) :
    ((colReflectIso n m u).2 : ℕ) = m - 1 - u.2.1 := by rw [colReflectIso_apply]

@[simp, grind =] lemma colReflectIso_symm_apply {n m : ℕ} (u : Fin n × Fin m) :
    (colReflectIso n m).symm u = colReflectIso n m u := by unfold colReflectIso; rfl

/-- Graph isomorphisms preserve the connected dominating set predicate on mapped `Finset`s. -/
theorem isConnectedDominatingSet_map_iff {n m n' m' : ℕ}
    (e : rectGridGraph n m ≃g rectGridGraph n' m') (S : Finset (Fin n × Fin m)) :
    (rectGridGraph n' m').IsConnectedDominatingSet
        ((S.map e.toEquiv.toEmbedding : Finset _) : Set _) ↔
      (rectGridGraph n m).IsConnectedDominatingSet (S : Set _) := by
  rw [Finset.coe_map, Equiv.coe_toEmbedding]
  exact e.isConnectedDominatingSet_image_iff (S : Set _)

/-- Graph isomorphisms preserve the grid boundary excess `excess n m S`. -/
theorem excess_map_iso {n m n' m' : ℕ}
    (e : rectGridGraph n m ≃g rectGridGraph n' m') (S : Finset (Fin n × Fin m)) :
    excess n' m' (S.map e.toEquiv.toEmbedding) = excess n m S := by
  rw [excess_def, excess_def]
  refine Finset.card_bij (fun v _ ↦ e.symm v) ?_ (fun _ _ _ _ h ↦ e.symm.injective h) ?_
  · intro v hv; rw [Finset.mem_inter, Finset.mem_map, mem_gridBoundary] at hv
    obtain ⟨⟨u, hu, hu_eq⟩, hdeg⟩ := hv
    rw [Finset.mem_inter, mem_gridBoundary, e.symm.degree_eq]
    exact ⟨(e.symm_apply_eq.mpr hu_eq.symm) ▸ hu, hdeg⟩
  · intro u hu; rw [Finset.mem_inter, mem_gridBoundary] at hu
    refine ⟨e u, Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ hu.1, ?_⟩, e.symm_apply_apply u⟩
    rw [mem_gridBoundary, e.degree_eq]; exact hu.2

/-- Graph isomorphisms preserve the induced leaf count `inducedLeafCount S`. -/
theorem inducedLeafCount_map_iso {n m n' m' : ℕ}
    (e : rectGridGraph n m ≃g rectGridGraph n' m') (S : Finset (Fin n × Fin m)) :
    inducedLeafCount (S.map e.toEquiv.toEmbedding) = inducedLeafCount S := by
  classical
  rw [inducedLeafCount_def, inducedLeafCount_def, leafCount_eq_card_filter_degree,
    leafCount_eq_card_filter_degree]
  let f : inducedGraph S ≃g inducedGraph (S.map e.toEquiv.toEmbedding) :=
    { toFun := fun u ↦ ⟨e u.1, Finset.mem_map_of_mem _ u.2⟩
      invFun := fun v ↦ ⟨e.symm v.1, let ⟨u, hu, hu_eq⟩ := Finset.mem_map.mp v.2
        (e.symm_apply_eq.mpr hu_eq.symm) ▸ hu⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1)
      map_rel_iff' := fun {_ _} ↦ by
        simp only [inducedGraph_adj, Equiv.coe_fn_mk]
        exact e.map_rel_iff }
  refine Finset.card_bij (fun u _ ↦ f.symm u) ?_ (fun _ _ _ _ h ↦ f.symm.injective h) ?_
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rwa [f.symm.degree_eq]
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨f u, by rw [f.degree_eq]; exact hu, f.symm_apply_apply u⟩

private lemma mem_gridCorners_map_iso {n m n' m' : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hn' : 2 ≤ n') (hm' : 2 ≤ m')
    (e : rectGridGraph n m ≃g rectGridGraph n' m') (u : Fin n × Fin m) :
    e u ∈ gridCorners n' m' ↔ u ∈ gridCorners n m := by
  rw [mem_gridCorners_iff_degree_le_two hn' hm', mem_gridCorners_iff_degree_le_two hn hm,
    e.degree_eq]

end GridSymmetries

/-! ### 3. Corner-Free Minimum Connected Dominating Sets -/

section CornerFreeMinCDS

private lemma connected_of_surjective_reachable {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.Connected) (f : V → W) (hf : Function.Surjective f)
    (hadj : ∀ u v : V, G.Adj u v → H.Reachable (f u) (f v)) :
    H.Connected := by
  have hneW : Nonempty W := ⟨f hG.nonempty.some⟩
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hf a; obtain ⟨v, rfl⟩ := hf b; obtain ⟨w⟩ := hG u v
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih => exact (hadj _ _ h).trans ih

private lemma cds_image {n m : ℕ} {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)))
    (f : Fin n × Fin m → Fin n × Fin m)
    (hreach : ∀ {a b : S}, (rectGridGraph n m).Adj a.1 b.1 →
      (inducedGraph (S.image f)).Reachable
        ⟨f a.1, Finset.mem_image_of_mem f a.2⟩ ⟨f b.1, Finset.mem_image_of_mem f b.2⟩)
    (hdom : ∀ v : Fin n × Fin m, v ∉ (S.image f : Set (Fin n × Fin m)) →
      ∃ s ∈ S, (rectGridGraph n m).Adj v (f s)) :
    (rectGridGraph n m).IsConnectedDominatingSet
      ((S.image f : Finset (Fin n × Fin m)) : Set (Fin n × Fin m)) := by
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [← inducedGraph_def]
    have hconnS : (inducedGraph S).Connected := by rw [inducedGraph_def]; exact hS.1
    exact connected_of_surjective_reachable hconnS
      (fun u ↦ ⟨f u.1, Finset.mem_image_of_mem f u.2⟩)
      (fun ⟨_, hw⟩ ↦ let ⟨u, hu, heq⟩ := Finset.mem_image.mp hw; ⟨⟨u, hu⟩, Subtype.ext heq⟩)
      fun _ _ h ↦ hreach (inducedGraph_adj.mp h)
  · obtain ⟨s, hs, hadj⟩ := hdom v hv
    exact ⟨f s, Finset.mem_coe.mpr (Finset.mem_image_of_mem f hs), hadj⟩

private lemma exists_walk_boundary_edge {V : Type*} {G : SimpleGraph V} (A : Set V)
    {u v : V} (hu : u ∈ A) (hv : v ∉ A) (w : G.Walk u v) :
    ∃ a b : V, a ∈ A ∧ b ∉ A ∧ G.Adj a b := by
  classical
  induction w with
  | nil => exact absurd hu hv
  | @cons x y _ hxy _ ih => exact if hy : y ∈ A then ih hy hv else ⟨x, y, hu, hy, hxy⟩

private lemma eliminateTopLeftRow {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)))
    (hc00 : (⟨0, by omega⟩, ⟨0, by omega⟩) ∈ S)
    (h10 : (⟨1, by omega⟩, ⟨0, by omega⟩) ∉ S) :
    ∃ S' : Finset (Fin n × Fin m),
      (rectGridGraph n m).IsConnectedDominatingSet (S' : Set (Fin n × Fin m)) ∧
      S'.card ≤ S.card ∧ (⟨0, by omega⟩, ⟨0, by omega⟩) ∉ S' ∧
      S' ∩ gridCorners n m ⊆ S ∩ gridCorners n m := by
  let c00 : Fin n × Fin m := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let c20 : Fin n × Fin m := (⟨2, by omega⟩, ⟨0, by omega⟩)
  let A : Set S :=
    {u : S | u.1.1.1 = 0 ∧ ∀ t : Fin m, t.1 ≤ u.1.2.1 → (⟨0, by omega⟩, t) ∈ S}
  have hc00A : (⟨c00, hc00⟩ : S) ∈ A :=
    ⟨rfl, fun t ht ↦ (Fin.ext (by dsimp only [c00] at ht ⊢; omega) : t = ⟨0, by omega⟩) ▸ hc00⟩
  obtain ⟨w, hwS, hw1⟩ : ∃ w ∈ S, 1 ≤ w.1.1 := by
    by_cases hw : c20 ∈ S
    · exact ⟨c20, hw, by dsimp only [c20]; omega⟩
    · obtain ⟨w, hwS, hadj⟩ := hS.2 c20 hw
      rw [rectGridGraph_adj, rectGridDist_def] at hadj; dsimp only [c20] at hadj
      exact ⟨w, hwS, by omega⟩
  obtain ⟨p⟩ := hS.1 ⟨c00, hc00⟩ ⟨w, hwS⟩
  obtain ⟨a, b, haA, hbA, hab⟩ :=
    exists_walk_boundary_edge A hc00A (fun hmem ↦ by have : w.1.1 = 0 := hmem.1; omega) p
  have hex_col : ∃ j : Fin m,
      (∀ t : Fin m, t.1 ≤ j.1 → (⟨0, by omega⟩, t) ∈ S) ∧ (⟨1, by omega⟩, j) ∈ S := by
    have ha0 : a.1.1.1 = 0 := haA.1
    change (rectGridGraph n m).Adj a.1 b.1 at hab
    rw [rectGridGraph_adj, rectGridDist_def] at hab
    by_cases hb0 : b.1.1.1 = 0
    · exact absurd ⟨hb0, fun t ht ↦ if hteq : t = b.1.2 then
        hteq ▸ (Prod.ext (Fin.ext hb0) rfl : b.1 = (⟨0, by omega⟩, b.1.2)) ▸ b.2
        else haA.2 t (by have : t.1 ≠ b.1.2.1 := fun h ↦ hteq (Fin.ext h); omega)⟩ hbA
    · exact ⟨a.1.2, haA.2, (Prod.ext (Fin.ext (by dsimp only; omega))
        (Fin.ext (by dsimp only; omega)) : b.1 = (⟨1, by omega⟩, a.1.2)) ▸ b.2⟩
  let P : Fin m → Prop := fun j ↦
    (∀ t : Fin m, t.1 ≤ j.1 → (⟨0, by omega⟩, t) ∈ S) ∧ (⟨1, by omega⟩, j) ∈ S
  classical
  obtain ⟨i, hi_mem, hi_min⟩ := (Finset.univ.filter P).exists_min_image Fin.val
    (let ⟨j, hj⟩ := hex_col; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  have hiP : P i := (Finset.mem_filter.mp hi_mem).2
  have hi_pos : 0 < i.1 := by
    by_contra h0; exact h10 ((Fin.ext (by dsimp only; omega) : i = ⟨0, by omega⟩) ▸ hiP.2)
  have hi_not_lt : ∀ t : Fin m, t.1 < i.1 → (⟨1, by omega⟩, t) ∉ S := fun t ht hmem ↦ by
    have := hi_min t (Finset.mem_filter.mpr
      ⟨Finset.mem_univ t, ⟨fun s hs ↦ hiP.1 s (by omega), hmem⟩⟩); omega
  let f : Fin n × Fin m → Fin n × Fin m :=
    fun u ↦ if u.1.1 = 0 ∧ u.2.1 < i.1 then (⟨1, by omega⟩, u.2) else u
  have hf_pos : ∀ {u}, u.1.1 = 0 → u.2.1 < i.1 → f u = (⟨1, by omega⟩, u.2) :=
    fun h1 h2 ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h
  have hf_neg : ∀ {u}, ¬ (u.1.1 = 0 ∧ u.2.1 < i.1) → f u = u :=
    fun h ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' h
  let S' : Finset (Fin n × Fin m) := S.image f
  have hbridge : ∀ {a b : S}, a.1.1.1 = 0 → a.1.2.1 < i.1 →
      ¬ (b.1.1.1 = 0 ∧ b.1.2.1 < i.1) → (rectGridGraph n m).Adj a.1 b.1 →
      (inducedGraph S').Reachable ⟨f a.1, Finset.mem_image_of_mem f a.2⟩
        ⟨f b.1, Finset.mem_image_of_mem f b.2⟩ := by
    intro a b ha0 hai hb hab'; rw [rectGridGraph_adj, rectGridDist_def] at hab'
    by_cases hb0 : b.1.1.1 = 0
    · have hbi : i.1 ≤ b.1.2.1 := not_lt.mp fun hlt ↦ hb ⟨hb0, hlt⟩
      have hb_eq : b.1 = (⟨0, by omega⟩, i) :=
        Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
      let z : Fin n × Fin m := (⟨1, by omega⟩, i)
      have hzS' : z ∈ S' := Finset.mem_image.mpr ⟨z, hiP.2, hf_neg (by dsimp only [z]; omega)⟩
      exact (SimpleGraph.Adj.reachable (inducedGraph_adj.mpr (by
        dsimp only
        rw [hf_pos ha0 hai, rectGridGraph_adj, rectGridDist_def]; dsimp only [z]; omega)) :
        (inducedGraph S').Reachable _ ⟨z, hzS'⟩).trans (SimpleGraph.Adj.reachable
          (inducedGraph_adj.mpr (by
            dsimp only
            rw [hf_neg hb, hb_eq, rectGridGraph_adj, rectGridDist_def]
            dsimp only [z]; omega)))
    · exact absurd ((Prod.ext (Fin.ext (by dsimp only; omega))
        (Fin.ext (by dsimp only; omega)) : b.1 = (⟨1, by omega⟩, a.1.2)) ▸ b.2)
        (hi_not_lt a.1.2 hai)
  refine ⟨S', cds_image hS f ?_ ?_, Finset.card_image_le, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x.1.1.1 = 0 ∧ x.1.2.1 < i.1 <;> by_cases hy : y.1.1.1 = 0 ∧ y.1.2.1 < i.1
    · refine SimpleGraph.Adj.reachable (inducedGraph_adj.mpr ?_); dsimp only
      rw [hf_pos hx.1 hx.2, hf_pos hy.1 hy.2, rectGridGraph_adj, rectGridDist_def]
      rw [rectGridGraph_adj, rectGridDist_def] at hxy; dsimp only; omega
    · exact hbridge hx.1 hx.2 hy hxy
    · exact (hbridge hy.1 hy.2 hx hxy.symm).symm
    · exact SimpleGraph.Adj.reachable
        (inducedGraph_adj.mpr (by dsimp only; rw [hf_neg hx, hf_neg hy]; exact hxy))
  · intro v hv
    by_cases hv_moved : v.1.1 = 0 ∧ v.2.1 < i.1
    · refine ⟨(⟨0, by omega⟩, v.2), hiP.1 v.2 (by omega), ?_⟩
      rw [@hf_pos (⟨0, by omega⟩, v.2) rfl hv_moved.2, rectGridGraph_adj, rectGridDist_def]
      dsimp only; omega
    · have hvS : v ∉ (S : Set _) := fun hm ↦
        hv (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hm, hf_neg hv_moved⟩))
      obtain ⟨s, hs, hadj⟩ := hS.2 v hvS
      by_cases hs_moved : s.1.1 = 0 ∧ s.2.1 < i.1
      · rw [rectGridGraph_adj_iff] at hadj; simp only [Fin.ext_iff] at hadj
        have hv_ne : v ≠ (⟨1, by omega⟩, s.2) := fun heq ↦ hv (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨s, hs, (hf_pos hs_moved.1 hs_moved.2).trans heq.symm⟩))
        have hv0 : v.1.1 = 0 := by
          by_contra hne
          exact hv_ne (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))
        have hv_ge : i.1 ≤ v.2.1 := not_lt.mp fun hlt ↦ hv_moved ⟨hv0, hlt⟩
        refine ⟨(⟨1, by omega⟩, i), hiP.2, ?_⟩
        rw [@hf_neg (⟨1, by omega⟩, i) (by dsimp only; omega),
          (Prod.ext (Fin.ext (by dsimp only; exact hv0)) (Fin.ext (by dsimp only; omega)) :
            v = (⟨0, by omega⟩, i)), rectGridGraph_adj, rectGridDist_def]; dsimp only; omega
      · exact ⟨s, hs, (hf_neg hs_moved).symm ▸ hadj⟩
  · intro hcS'; obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp hcS'; dsimp only [f] at hu_eq
    split_ifs at hu_eq with hu_cond
    · have := congrArg (fun x : Fin n × Fin m ↦ x.1.1) hu_eq; dsimp only at this; omega
    · rw [hu_eq] at hu_cond; dsimp only at hu_cond; omega
  · intro v hv; rw [Finset.mem_inter] at hv ⊢
    obtain ⟨u, huS, hu_eq⟩ := Finset.mem_image.mp hv.1; dsimp only [f] at hu_eq
    split_ifs at hu_eq
    · exfalso; have hvC := hv.2; rw [← hu_eq, mem_gridCorners] at hvC; dsimp only at hvC; omega
    · exact ⟨hu_eq ▸ huS, hv.2⟩

private lemma eliminateCorner_via_iso {n m n' m' : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hn' : 2 ≤ n') (hm' : 2 ≤ m')
    (e : rectGridGraph n m ≃g rectGridGraph n' m') {S : Finset (Fin n × Fin m)}
    {p : Fin n' × Fin m'} {q : Fin n × Fin m} (hq : e.symm p = q)
    (hstep : ∃ Se' : Finset (Fin n' × Fin m'),
      (rectGridGraph n' m').IsConnectedDominatingSet (Se' : Set _) ∧
      Se'.card ≤ (S.map e.toEquiv.toEmbedding).card ∧ p ∉ Se' ∧
      Se' ∩ gridCorners n' m' ⊆ (S.map e.toEquiv.toEmbedding) ∩ gridCorners n' m') :
    ∃ S' : Finset (Fin n × Fin m),
      (rectGridGraph n m).IsConnectedDominatingSet (S' : Set (Fin n × Fin m)) ∧
      S'.card ≤ S.card ∧ q ∉ S' ∧ S' ∩ gridCorners n m ⊆ S ∩ gridCorners n m := by
  obtain ⟨Se', hSe', hcard', hp_not, hsub⟩ := hstep
  let S' := Se'.map e.symm.toEquiv.toEmbedding
  refine ⟨S', (isConnectedDominatingSet_map_iff e.symm Se').mpr hSe',
    by simpa [S'] using hcard', ?_, ?_⟩
  · intro hmem; obtain ⟨u, huSe', hu_eq⟩ := Finset.mem_map.mp hmem
    exact hp_not (e.symm.injective (hu_eq.trans hq.symm) ▸ huSe')
  · intro v hv; rw [Finset.mem_inter] at hv ⊢
    obtain ⟨u, huSe', hu_eq⟩ := Finset.mem_map.mp hv.1
    rw [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv] at hu_eq
    have huC := (mem_gridCorners_map_iso hn' hm' hn hm e.symm u).mp (hu_eq ▸ hv.2)
    obtain ⟨w, hwS, hw_eq⟩ := Finset.mem_map.mp
      (Finset.mem_inter.mp (hsub (Finset.mem_inter.mpr ⟨huSe', huC⟩))).1
    rw [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv] at hw_eq
    exact ⟨((by rw [← hu_eq, ← hw_eq]; exact (e.symm_apply_apply w).symm : w = v) ▸ hwS), hv.2⟩

private lemma eliminateTopLeftCorner {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m))) :
    ∃ S' : Finset (Fin n × Fin m),
      (rectGridGraph n m).IsConnectedDominatingSet (S' : Set (Fin n × Fin m)) ∧
      S'.card ≤ S.card ∧ (⟨0, by omega⟩, ⟨0, by omega⟩) ∉ S' ∧
      S' ∩ gridCorners n m ⊆ S ∩ gridCorners n m := by
  let c00 : Fin n × Fin m := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let c01 : Fin n × Fin m := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let c10 : Fin n × Fin m := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let c11 : Fin n × Fin m := (⟨1, by omega⟩, ⟨1, by omega⟩)
  have hadj_c00 : ∀ b : Fin n × Fin m, (rectGridGraph n m).Adj c00 b → b = c01 ∨ b = c10 := by
    intro b hb; rw [rectGridGraph_adj, rectGridDist_def] at hb; dsimp only [c00] at hb
    by_cases hb0 : b.1.1 = 0
    · left; ext <;> dsimp only [c01] <;> omega
    · right; ext <;> dsimp only [c10] <;> omega
  by_cases hc00 : c00 ∈ S
  · by_cases h01 : c01 ∈ S
    · by_cases h10 : c10 ∈ S
      · let g : Fin n × Fin m → Fin n × Fin m := fun u ↦ if u = c00 then c11 else u
        have hg_ne : ∀ {u}, u ≠ c00 → g u = u := fun h ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' h
        have hnbr : ∀ {b}, (rectGridGraph n m).Adj c00 b → (rectGridGraph n m).Adj c11 (g b) := by
          intro b hb; rcases hadj_c00 b hb with rfl | rfl
          · rw [hg_ne (by simp [c01, c00, Prod.ext_iff, Fin.ext_iff]),
              rectGridGraph_adj, rectGridDist_def]; dsimp only [c11, c01]; omega
          · rw [hg_ne (by simp [c10, c00, Prod.ext_iff, Fin.ext_iff]),
              rectGridGraph_adj, rectGridDist_def]; dsimp only [c11, c10]; omega
        refine ⟨S.image g, cds_image hS g ?_ ?_, Finset.card_image_le, ?_, ?_⟩
        · intro x y hxy; refine SimpleGraph.Adj.reachable (inducedGraph_adj.mpr ?_); dsimp only
          have hg0 : g c00 = c11 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
          by_cases hx : x.1 = c00 <;> by_cases hy : y.1 = c00
          · exact absurd (hx.trans hy.symm) hxy.ne
          · rw [hx, hg0]; exact hnbr (hx ▸ hxy)
          · rw [hy, hg0]; exact (hnbr (hy ▸ hxy.symm)).symm
          · rw [hg_ne hx, hg_ne hy]; exact hxy
        · intro v hv
          by_cases hv00 : v = c00
          · refine ⟨c01, h01, ?_⟩
            rw [hg_ne (by simp [c01, c00, Prod.ext_iff, Fin.ext_iff]), hv00,
              rectGridGraph_adj, rectGridDist_def]; dsimp only [c00, c01]; omega
          · obtain ⟨s, hs, hadj⟩ := hS.2 v fun hm ↦
              hv (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hm, hg_ne hv00⟩))
            by_cases hs00 : s = c00
            · exfalso; rcases hadj_c00 v (hs00 ▸ hadj).symm with rfl | rfl
              · exact hv (Finset.mem_coe.mpr (Finset.mem_image.mpr
                  ⟨c01, h01, hg_ne (by simp [c01, c00, Prod.ext_iff, Fin.ext_iff])⟩))
              · exact hv (Finset.mem_coe.mpr (Finset.mem_image.mpr
                  ⟨c10, h10, hg_ne (by simp [c10, c00, Prod.ext_iff, Fin.ext_iff])⟩))
            · exact ⟨s, hs, (hg_ne hs00).symm ▸ hadj⟩
        · intro hcS'; obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp hcS'; dsimp only [g] at hu_eq
          split_ifs at hu_eq with hu0
          · have := congrArg (fun x : Fin n × Fin m ↦ x.1.1) hu_eq
            dsimp only [c11, c00] at this; omega
          · exact hu0 (hu_eq ▸ rfl)
        · intro v hv; rw [Finset.mem_inter] at hv ⊢
          obtain ⟨u, huS, hu_eq⟩ := Finset.mem_image.mp hv.1; dsimp only [g] at hu_eq
          split_ifs at hu_eq
          · exfalso; have hvC := hv.2; rw [← hu_eq, mem_gridCorners] at hvC
            dsimp only [c11] at hvC; omega
          · exact ⟨hu_eq ▸ huS, hv.2⟩
      · exact eliminateTopLeftRow hn hm hS hc00 h10
    · have h10 : c10 ∈ S := by
        let c22 : Fin n × Fin m := (⟨2, by omega⟩, ⟨2, by omega⟩)
        obtain ⟨w, hwS, hwpos⟩ : ∃ w ∈ S, 1 ≤ w.1.1 + w.2.1 := by
          by_cases hw : c22 ∈ S
          · exact ⟨c22, hw, by dsimp only [c22]; omega⟩
          · obtain ⟨w, hwS, hadj⟩ := hS.2 c22 hw
            rw [rectGridGraph_adj, rectGridDist_def] at hadj; dsimp only [c22] at hadj
            exact ⟨w, hwS, by omega⟩
        obtain ⟨p⟩ := hS.1 ⟨c00, hc00⟩ ⟨w, hwS⟩
        cases p with
        | nil => dsimp only [c00] at hwpos; omega
        | @cons _ x _ hadj _ =>
          rcases hadj_c00 x.1 hadj with hx | hx
          · exact absurd (hx ▸ x.2) h01
          · exact hx ▸ x.2
      let e := rectGridSwapIso n m; let Ssw := S.map e.toEquiv.toEmbedding
      have hc00_sw : (⟨0, by omega⟩, ⟨0, by omega⟩) ∈ Ssw :=
        Finset.mem_map.mpr ⟨c00, hc00, by ext <;> simp [e, c00]⟩
      have h10_sw : (⟨1, by omega⟩, ⟨0, by omega⟩) ∉ Ssw := fun hmem ↦ by
        obtain ⟨u, huS, hu_eq⟩ := Finset.mem_map.mp hmem
        exact h01
          ((by have := congrArg Prod.swap hu_eq; simpa [e, c01] using this : u = c01) ▸ huS)
      exact eliminateCorner_via_iso (by omega) (by omega) (by omega) (by omega) e
        (by ext <;> simp [e]) (eliminateTopLeftRow hm hn
          ((isConnectedDominatingSet_map_iff e S).mpr hS) hc00_sw h10_sw)
  · exact ⟨S, hS, le_rfl, hc00, Finset.Subset.rfl⟩

private lemma eliminateCorner {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)))
    {c : Fin n × Fin m} (hc : c ∈ gridCorners n m) :
    ∃ S' : Finset (Fin n × Fin m),
      (rectGridGraph n m).IsConnectedDominatingSet (S' : Set (Fin n × Fin m)) ∧
      S'.card ≤ S.card ∧ c ∉ S' ∧ S' ∩ gridCorners n m ⊆ S ∩ gridCorners n m := by
  have via : ∀ e : rectGridGraph n m ≃g rectGridGraph n m,
      e.symm (⟨0, by omega⟩, ⟨0, by omega⟩) = c →
      ∃ S' : Finset (Fin n × Fin m),
        (rectGridGraph n m).IsConnectedDominatingSet (S' : Set (Fin n × Fin m)) ∧
        S'.card ≤ S.card ∧ c ∉ S' ∧ S' ∩ gridCorners n m ⊆ S ∩ gridCorners n m :=
    fun e he ↦ eliminateCorner_via_iso (by omega) (by omega) (by omega) (by omega) e he
      (eliminateTopLeftCorner hn hm ((isConnectedDominatingSet_map_iff e S).mpr hS))
  rw [mem_gridCorners] at hc
  rcases hc with ⟨hr0 | hrn, hc0 | hcm⟩
  · exact (Prod.ext (Fin.ext hr0) (Fin.ext hc0) : c = (⟨0, by omega⟩, ⟨0, by omega⟩)) ▸
      eliminateTopLeftCorner hn hm hS
  · exact via (colReflectIso n m) (by ext <;> simp only [colReflectIso_symm_apply,
      fst_colReflectIso, snd_colReflectIso] <;> omega)
  · exact via (rowReflectIso n m) (by ext <;> simp only [rowReflectIso_symm_apply,
      fst_rowReflectIso, snd_rowReflectIso] <;> omega)
  · exact via ((rowReflectIso n m).trans (colReflectIso n m)) (by
      ext <;> simp only [RelIso.symm_trans_apply, rowReflectIso_symm_apply,
        colReflectIso_symm_apply, fst_rowReflectIso, fst_colReflectIso, snd_rowReflectIso,
        snd_colReflectIso] <;> omega)

/-- For any `3 ≤ n` and `3 ≤ m`, `rectGridGraph n m` admits a minimum connected dominating set
containing no corners. -/
theorem exists_cornerFree_min_cds {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) :
    ∃ S : Finset (Fin n × Fin m),
      (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)) ∧
      S.card = (rectGridGraph n m).connectedDominationNumber.toNat ∧
      cornerCount n m S = 0 := by
  obtain ⟨S₀, hS₀, hcard₀, _⟩ :=
    (connected_rectGridGraph_of_pos (m := n) (n := m)
      (by omega) (by omega)).exists_isConnectedDominatingSet_card_eq
  suffices h : ∀ (k : ℕ) (S : Finset (Fin n × Fin m)),
      (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)) →
      S.card = (rectGridGraph n m).connectedDominationNumber.toNat → cornerCount n m S = k →
      ∃ S' : Finset (Fin n × Fin m),
        (rectGridGraph n m).IsConnectedDominatingSet (S' : Set (Fin n × Fin m)) ∧
        S'.card = (rectGridGraph n m).connectedDominationNumber.toNat ∧ cornerCount n m S' = 0 from
    h (cornerCount n m S₀) S₀ hS₀ hcard₀ rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hS hcard hk; cases k with
    | zero => exact ⟨S, hS, hcard, hk⟩
    | succ k' =>
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [← cornerCount_def, hk]; omega)
      obtain ⟨S', hS', hle', hc_not, hsub⟩ :=
        eliminateCorner hn hm hS (Finset.mem_inter.mp hc).2
      have hmin' := hS'.toNat_connectedDominationNumber_le
      have hssub : S' ∩ gridCorners n m ⊂ S ∩ gridCorners n m :=
        (Finset.ssubset_iff_of_subset hsub).mpr
          ⟨c, hc, fun hmem ↦ hc_not (Finset.mem_inter.mp hmem).1⟩
      exact ih _ (by rw [cornerCount_def, ← hk, cornerCount_def]; exact Finset.card_lt_card hssub)
        S' hS' (by omega) rfl

end CornerFreeMinCDS

/-! ### 4. Boundary-Loss-Excess Identity and Errata Counterexample -/

section BndIdentity

/-- Exact double-counting identity for any dominating set `S` of `rectGridGraph n m` (`2 ≤ n`,
`2 ≤ m`): `n * m + cornerCount n m S + loss n m S + excess n m S = 5 * S.card`. -/
theorem bnd_exact_identity {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsDominatingSet (S : Set (Fin n × Fin m))) :
    n * m + cornerCount n m S + loss n m S + excess n m S = 5 * S.card := by
  classical
  let G' := rectGridGraph (n + 2) (m + 2)
  let A := ambientSet n m S
  let N := G'.finsetClosedNeighborFinset A
  have hL : (∑ s ∈ A, ∑ v ∈ N, if v ∈ G'.closedNeighborFinset s then 1 else 0) = 5 * S.card := by
    have hterm : ∀ s ∈ A, (∑ v ∈ N, if v ∈ G'.closedNeighborFinset s then 1 else 0) = 5 := by
      intro s hs; rw [Finset.sum_boole, Nat.cast_id]
      rw [show N.filter (· ∈ G'.closedNeighborFinset s) = G'.closedNeighborFinset s from
        Finset.ext fun _ ↦ ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr
          ⟨(SimpleGraph.mem_finsetClosedNeighborFinset _ _ _).mpr
            (((SimpleGraph.mem_closedNeighborFinset _ _ _).mp h).elim
              (fun heq ↦ Or.inl (heq ▸ hs)) fun hadj ↦ Or.inr ⟨s, hs, hadj⟩), h⟩⟩]
      obtain ⟨u, _, rfl⟩ := mem_ambientSet.mp hs
      exact card_closedNeighborFinset_gridAmbientEmbed n m u
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_ambientSet, mul_comm]
  have hR :
      (∑ v ∈ N, ∑ s ∈ A, if v ∈ G'.closedNeighborFinset s then 1 else 0) =
        N.card + loss n m S := by
    have hterm : ∀ v ∈ N,
        (∑ s ∈ A, if v ∈ G'.closedNeighborFinset s then 1 else 0) = 1 + vertexLoss n m S v := by
      intro v hv; rw [one_add_vertexLoss_of_mem_finsetClosedNeighborFinset hv, Finset.sum_boole,
        Nat.cast_id]; congr 1; ext s
      simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_closedNeighborFinset,
        G'.adj_comm]
      exact ⟨fun ⟨hs, h⟩ ↦ ⟨h.imp Eq.symm id, hs⟩, fun ⟨h, hs⟩ ↦ ⟨hs, h.imp Eq.symm id⟩⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_one, ← loss_def]
  have hdouble : N.card + loss n m S = 5 * S.card := by rw [← hR, Finset.sum_comm, hL]
  let inSet : Finset (Fin (n + 2) × Fin (m + 2)) :=
    Finset.univ.map (gridAmbientEmbed n m).toEmbedding
  have hin_sub : inSet ⊆ N := fun w hw ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw
    rw [SimpleGraph.mem_finsetClosedNeighborFinset]
    by_cases hu : u ∈ S
    · exact Or.inl (mem_ambientSet.mpr ⟨u, hu, rfl⟩)
    · obtain ⟨s, hs, hadj⟩ := hS u hu
      exact Or.inr ⟨_, mem_ambientSet.mpr ⟨s, hs, rfl⟩, gridAmbientEmbed_adj.mpr hadj.symm⟩
  have hN_split : N.card = n * m + (N \ inSet).card := by
    have hsdiff := (Finset.card_sdiff_add_card_eq_card hin_sub).symm
    have hcard_in : inSet.card = n * m := by
      simp [inSet, Fintype.card_prod, Fintype.card_fin]
    rw [hcard_in] at hsdiff
    omega
  let topB : Finset (Fin (n + 2) × Fin (m + 2)) :=
    (S.filter fun u ↦ u.1.1 = 0).image fun u ↦ (⟨0, by omega⟩, ⟨u.2.1 + 1, by omega⟩)
  let botB : Finset (Fin (n + 2) × Fin (m + 2)) :=
    (S.filter fun u ↦ u.1.1 + 1 = n).image fun u ↦ (⟨n + 1, by omega⟩, ⟨u.2.1 + 1, by omega⟩)
  let leftB : Finset (Fin (n + 2) × Fin (m + 2)) :=
    (S.filter fun u ↦ u.2.1 = 0).image fun u ↦ (⟨u.1.1 + 1, by omega⟩, ⟨0, by omega⟩)
  let rightB : Finset (Fin (n + 2) × Fin (m + 2)) :=
    (S.filter fun u ↦ u.2.1 + 1 = m).image fun u ↦ (⟨u.1.1 + 1, by omega⟩, ⟨m + 1, by omega⟩)
  have hNout_eq : N \ inSet = topB ∪ botB ∪ leftB ∪ rightB := by
    ext w; rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, Finset.mem_union]
    rw [show w ∈ inSet ↔ w ∈ Set.range (gridAmbientEmbed n m) by simp [inSet],
      mem_range_gridAmbientEmbed_iff]
    constructor
    · rintro ⟨hwN, hw_out⟩
      rcases (SimpleGraph.mem_finsetClosedNeighborFinset _ _ _).mp hwN with hwA | ⟨s, hsA, hadj⟩
      · obtain ⟨u, _, rfl⟩ := mem_ambientSet.mp hwA
        exact absurd ((mem_range_gridAmbientEmbed_iff _).mp ⟨u, rfl⟩) hw_out
      · obtain ⟨u, huS, rfl⟩ := mem_ambientSet.mp hsA
        change G'.Adj (gridAmbientEmbed n m u) w at hadj
        rw [rectGridGraph_adj, rectGridDist_def] at hadj
        simp only [fst_gridAmbientEmbed, snd_gridAmbientEmbed] at hadj
        have hu1 := u.1.2; have hu2 := u.2.2; have hw1 := w.1.2; have hw2 := w.2.2
        have mk : ∀ {P : Fin n × Fin m → Prop} [DecidablePred P]
            {g : Fin n × Fin m → Fin (n + 2) × Fin (m + 2)},
            P u → g u = w → w ∈ (S.filter P).image g := fun hP hgu ↦
          Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huS, hP⟩, hgu⟩
        dsimp only [topB, botB, leftB, rightB]
        by_cases h1 : w.1.1 = 0
        · exact Or.inl (Or.inl (Or.inl (mk (by omega) (by ext <;> dsimp only <;> omega))))
        · by_cases h2 : w.1.1 = n + 1
          · exact Or.inl (Or.inl (Or.inr (mk (by omega) (by ext <;> dsimp only <;> omega))))
          · by_cases h3 : w.2.1 = 0
            · exact Or.inl (Or.inr (mk (by omega) (by ext <;> dsimp only <;> omega)))
            · exact Or.inr (mk (by omega) (by ext <;> dsimp only <;> omega))
    · intro hwB; rcases hwB with ((hw | hw) | hw) | hw <;>
        ( obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨huS, hcond⟩ := Finset.mem_filter.mp hu
          refine ⟨(SimpleGraph.mem_finsetClosedNeighborFinset _ _ _).mpr
              (Or.inr ⟨_, mem_ambientSet.mpr ⟨u, huS, rfl⟩, ?_⟩), by dsimp only; omega⟩
          rw [rectGridGraph_adj, rectGridDist_def]
          simp only [fst_gridAmbientEmbed, snd_gridAmbientEmbed]; omega )
  have hd_img : ∀ {P Q : Fin n × Fin m → Prop} [DecidablePred P] [DecidablePred Q]
      {g h : Fin n × Fin m → Fin (n + 2) × Fin (m + 2)},
      (∀ a b, g a ≠ h b) → Disjoint ((S.filter P).image g) ((S.filter Q).image h) :=
    fun hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2; exact hne _ _ heq.symm
  have hdTB : Disjoint topB botB := hd_img fun _ _ h ↦ by
    have := congrArg (fun x : _ × _ ↦ x.1.1) h; dsimp only at this; omega
  have hdTBL : Disjoint (topB ∪ botB) leftB := Finset.disjoint_union_left.mpr
    ⟨hd_img fun _ _ h ↦ by have := congrArg (fun x : _ × _ ↦ x.1.1) h; dsimp only at this; omega,
     hd_img fun _ b h ↦ by
       have := b.1.2; have := congrArg (fun x : _ × _ ↦ x.1.1) h; dsimp only at this; omega⟩
  have hdTBLR : Disjoint (topB ∪ botB ∪ leftB) rightB := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr
      ⟨hd_img fun _ _ h ↦ by have := congrArg (fun x : _ × _ ↦ x.1.1) h; dsimp only at this; omega,
       hd_img fun _ b h ↦ by
         have := b.1.2; have := congrArg (fun x : _ × _ ↦ x.1.1) h; dsimp only at this; omega⟩,
     hd_img fun _ _ h ↦ by have := congrArg (fun x : _ × _ ↦ x.2.1) h; dsimp only at this; omega⟩
  have hcSide : ∀ {P : Fin n × Fin m → Prop} [DecidablePred P]
      {g : Fin n × Fin m → Fin (n + 2) × Fin (m + 2)},
      (∀ a b, P a → P b → g a = g b → a = b) →
      ((S.filter P).image g).card = (S.filter P).card :=
    fun hinj ↦ Finset.card_image_of_injOn fun a ha b hb h ↦
      hinj a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 h
  have hcTop : topB.card = (S.filter fun u ↦ u.1.1 = 0).card := hcSide fun _ _ _ _ h ↦ by
    have := congrArg (fun x : _ × _ ↦ x.2.1) h; dsimp only at this; ext <;> omega
  have hcBot : botB.card = (S.filter fun u ↦ u.1.1 + 1 = n).card := hcSide fun _ _ _ _ h ↦ by
    have := congrArg (fun x : _ × _ ↦ x.2.1) h; dsimp only at this; ext <;> omega
  have hcLeft : leftB.card = (S.filter fun u ↦ u.2.1 = 0).card := hcSide fun _ _ _ _ h ↦ by
    have := congrArg (fun x : _ × _ ↦ x.1.1) h; dsimp only at this; ext <;> omega
  have hcRight : rightB.card = (S.filter fun u ↦ u.2.1 + 1 = m).card :=
      hcSide fun _ _ _ _ h ↦ by
    have := congrArg (fun x : _ × _ ↦ x.1.1) h; dsimp only at this; ext <;> omega
  have hNout_sum : (N \ inSet).card = excess n m S + cornerCount n m S := by
    rw [hNout_eq, Finset.card_union_of_disjoint hdTBLR, Finset.card_union_of_disjoint hdTBL,
      Finset.card_union_of_disjoint hdTB, hcTop, hcBot, hcLeft, hcRight]
    have hsum := Finset.sum_congr (rfl : S = S) fun u _ ↦ (by
      simp only [mem_gridBoundary_iff_coords hn hm u, mem_gridCorners (n := n) (m := m) (v := u)]
      split_ifs <;> omega :
        (if u.1.1 = 0 then 1 else 0) + (if u.1.1 + 1 = n then 1 else 0) +
          (if u.2.1 = 0 then 1 else 0) + (if u.2.1 + 1 = m then 1 else 0) =
        (if u ∈ gridBoundary n m then 1 else 0) + (if u ∈ gridCorners n m then 1 else 0))
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hsum
    rwa [excess_def, ← Finset.filter_mem_eq_inter, cornerCount_def, ← Finset.filter_mem_eq_inter]
  omega

/-- Corner-free specialization of `bnd_exact_identity`. -/
theorem bnd_of_cornerFree {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsDominatingSet (S : Set (Fin n × Fin m)))
    (hc : cornerCount n m S = 0) :
    5 * S.card - loss n m S - excess n m S = n * m := by
  have hid := bnd_exact_identity hn hm hS; omega

/-- General inequality `n * m + loss n m S + excess n m S ≤ 5 * S.card` for any dominating set
`S` of `rectGridGraph n m` (`2 ≤ n`, `2 ≤ m`). -/
theorem bnd_le {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {S : Finset (Fin n × Fin m)}
    (hS : (rectGridGraph n m).IsDominatingSet (S : Set (Fin n × Fin m))) :
    n * m + loss n m S + excess n m S ≤ 5 * S.card := by
  have hid := bnd_exact_identity hn hm hS; omega

/-- Case 1 errata counterexample for : on `rectGridGraph 4 4`, `S = Finset.univ` is
a connected dominating set, yet `4 * 4 ≠ 5 * S.card - loss 4 4 S - excess 4 4 S` (in fact `<`). -/
theorem errata_bnd_counterexample :
    ∃ S : Finset (Fin 4 × Fin 4),
      (rectGridGraph 4 4).IsConnectedDominatingSet (S : Set (Fin 4 × Fin 4)) ∧
      4 * 4 ≠ 5 * S.card - loss 4 4 S - excess 4 4 S ∧
      4 * 4 < 5 * S.card - loss 4 4 S - excess 4 4 S := by
  let S : Finset (Fin 4 × Fin 4) := Finset.univ
  have hS : (rectGridGraph 4 4).IsConnectedDominatingSet (S : Set (Fin 4 × Fin 4)) := by
    simpa [S] using
      (connected_rectGridGraph_of_pos (by omega) (by omega)).isConnectedDominatingSet_univ
  have hc : cornerCount 4 4 S = 4 := by
    rw [cornerCount_def]; simp only [S, Finset.univ_inter]
    exact card_gridCorners (by omega) (by omega)
  have hid := bnd_exact_identity (by omega) (by omega) hS.2
  rw [hc] at hid; exact ⟨S, hS, by omega, by omega⟩

end BndIdentity

end Papers.arxiv_2011_11328
