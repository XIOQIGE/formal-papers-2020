module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Korándi, Alexander Roberts, Alex
   Scott, "Exact stability for Tur\'an's Theorem", arXiv:2004.10685,
   https://arxiv.org/abs/2004.10685, DOI: https://doi.org/10.19086/aic.31079. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_10685.CandidateGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Missing Crossing Edges Outside `Q` (Observation 4.8 and Lemma 4.7)

This module formalizes the lower bound on missing crossing edges with at most one endpoint in
`Q = P ∪ V^B` in Section 4.2 of Korándi, Roberts, and Scott (`arXiv:2004.10685`):

## Main declarations

- `missR` and `missNotBothQ`: missing crossing edges of `completeMultipartiteOn D.VPart` with
  both endpoints in `R`, respectively with at most one endpoint in `Q`.
- `obs_triangle_common_nbrs_bound`: triangle common-neighbor bound showing that if a triangle
  `{v, v', w}` has at least `κ₁ / 4` common neighbors in every `R_j` (`j ≠ i, i'`), then `G[R]`
  misses at least `k κ₁ + k Δ / 2` crossing edges.
- `two_mul_card_sdiff_not_bothQ_ge`, `card_sdiff_completeMultipartiteOn_not_bothQ_ge`: lower bound
  `(a₀ + b₀ + c₀) κ₁ + (k - a₀ - b₀ - c₀) κ₀ + (a₀ + a₁) Δ / 2` on crossing edges missed by `G`
  not induced by `Q`.

## Source correspondence

- Observation 4.8: `obs_triangle_common_nbrs_bound`.
-  (Lemma 4.7): `two_mul_card_sdiff_not_bothQ_ge`,
  `card_sdiff_completeMultipartiteOn_not_bothQ_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2004_10685

open Finset SimpleGraph

section MissingEdges

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}

/-- Missing crossing edges of `completeMultipartiteOn D.VPart` with both endpoints in `allR D`.
-/
def missR (D : PartiteMatchingPartition G r) : Finset (Sym2 V) :=
  ((SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset \ G.edgeFinset).filter
    fun e ↦ ∀ v ∈ e, v ∈ allR D

theorem missR_def (D : PartiteMatchingPartition G r) :
    missR D =
      ((SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset \ G.edgeFinset).filter
        fun e ↦ ∀ v ∈ e, v ∈ allR D := by
  rfl

@[simp]
theorem mem_missR_iff {D : PartiteMatchingPartition G r} {e : Sym2 V} :
    e ∈ missR D ↔
      e ∈ (SimpleGraph.completeMultipartiteOn D.VPart).edgeSet ∧
        e ∉ G.edgeSet ∧ ∀ v ∈ e, v ∈ allR D := by
  simp [missR_def, and_assoc]

/-- Missing crossing edges of `completeMultipartiteOn D.VPart` with at most one endpoint in
`allQ D`. -/
def missNotBothQ (D : PartiteMatchingPartition G r) : Finset (Sym2 V) :=
  ((SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset \ G.edgeFinset).filter
    fun e ↦ ¬ ∀ v ∈ e, v ∈ allQ D

theorem missNotBothQ_def (D : PartiteMatchingPartition G r) :
    missNotBothQ D =
      ((SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset \ G.edgeFinset).filter
        fun e ↦ ¬ ∀ v ∈ e, v ∈ allQ D := by
  rfl

theorem mem_missNotBothQ_iff {D : PartiteMatchingPartition G r} {e : Sym2 V} :
    e ∈ missNotBothQ D ↔
      e ∈ (SimpleGraph.completeMultipartiteOn D.VPart).edgeSet ∧
        e ∉ G.edgeSet ∧ ¬ ∀ v ∈ e, v ∈ allQ D := by
  simp [missNotBothQ_def, and_assoc]

/-! ### 1. Basic Helper Lemmas -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma eq_mk_of_mem_of_ne {a b : V} {e : Sym2 V} (ha : a ∈ e) (hb : b ∈ e)
    (hab : a ≠ b) : e = s(a, b) := by
  induction e using Sym2.ind with | _ x y =>
  rcases Sym2.mem_iff.mp ha with rfl | rfl <;> rcases Sym2.mem_iff.mp hb with rfl | rfl
  · exact (hab rfl).elim
  · rfl
  · exact Sym2.eq_swap
  · exact (hab rfl).elim

private lemma missR_subset_missNotBothQ (D : PartiteMatchingPartition G r) :
    missR D ⊆ missNotBothQ D := by
  intro e he
  rw [mem_missR_iff] at he
  rw [mem_missNotBothQ_iff]
  refine ⟨he.1, he.2.1, fun hQ ↦ ?_⟩
  induction e using Sym2.ind with | _ x y =>
  have hxR : x ∈ allR D := he.2.2 x (Sym2.mem_mk_left x y)
  have hxQ : x ∈ allQ D := hQ x (Sym2.mem_mk_left x y)
  exact Finset.disjoint_left.mp (disjoint_allQ_allR D) hxQ hxR

private lemma not_mem_allR_of_mem_edgeMatchingVerts {D : PartiteMatchingPartition G r} {v : V}
    (hv : v ∈ edgeMatchingVerts D.M) : v ∉ allR D := by
  rw [mem_allR_iff]
  rintro ⟨j, hj⟩
  exact Finset.disjoint_left.mp (disjoint_edgeMatchingVerts_partR D j) hv hj

private lemma not_mem_allQ_of_mem_partA {D : PartiteMatchingPartition G r} {i : Fin r}
    {e : Sym2 V} (he : e ∈ partA D i) {v : V} (hv : v ∈ e) : v ∉ allQ D := by
  have hvA : v ∈ edgeMatchingVerts (partA D i) := mem_edgeMatchingVerts_iff.mpr ⟨e, he, hv⟩
  exact Finset.disjoint_left.mp (disjoint_edgeMatchingVerts_partA_allQ D i) hvA

private lemma mem_missR_of_completeMultipartiteOn_partR (D : PartiteMatchingPartition G r)
    {m : ℕ} {ι : Fin m → Fin r} (hι : Function.Injective ι) :
    (SimpleGraph.completeMultipartiteOn fun a ↦ partR D (ι a)).edgeFinset \ G.edgeFinset ⊆
      missR D := by
  intro f hf
  rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset] at hf
  induction f using Sym2.ind with | _ x y =>
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.completeMultipartiteOn_adj_of_pairwise_disjoint
    (fun a b hab ↦ partR_disjoint D (hι.ne hab))] at hf
  obtain ⟨⟨a, b, hab, hx, hy⟩, hnotG⟩ := hf
  rw [mem_missR_iff, SimpleGraph.mem_edgeSet,
    SimpleGraph.completeMultipartiteOn_adj_of_pairwise_disjoint D.hV_disj]
  refine ⟨⟨ι a, ι b, hι.ne hab, partR_subset_VPart D _ hx, partR_subset_VPart D _ hy⟩,
    hnotG, fun v hv ↦ ?_⟩
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact mem_allR_iff.mpr ⟨ι a, hx⟩
  · exact mem_allR_iff.mpr ⟨ι b, hy⟩

omit [Fintype V] [DecidableEq V] in
private lemma injOn_missingPair_ite {v v' : V} {S : Finset V}
    (hvS : v ∉ S) (hv'S : v' ∉ S) :
    Set.InjOn (fun w ↦ if ¬ G.Adj v w then s(v, w) else s(v', w)) (S : Set V) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hvw₂ : v ≠ w₂ := fun h ↦ hvS (h ▸ Finset.mem_coe.mp hw₂)
  have hv'w₂ : v' ≠ w₂ := fun h ↦ hv'S (h ▸ Finset.mem_coe.mp hw₂)
  dsimp only at heq
  split_ifs at heq <;> rw [Sym2.eq_iff] at heq <;> rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    first
    | exact h2
    | exact absurd h1 hvw₂
    | exact absurd h1 hv'w₂

omit [Fintype V] [DecidableRel G.Adj] in
private lemma isNClique_three_of_adj {v v' w : V}
    (h1 : G.Adj v v') (h2 : G.Adj v w) (h3 : G.Adj v' w) :
    G.IsNClique 3 ({v, v', w} : Finset V) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | exact h1 | exact h1.symm |
        exact h2 | exact h2.symm | exact h3 | exact h3.symm
  · have hvv' : v ≠ v' := G.ne_of_adj h1
    have hvw : v ≠ w := G.ne_of_adj h2
    have hv'w : v' ≠ w := G.ne_of_adj h3
    rw [Finset.card_insert_of_notMem (by simp [hvv', hvw]), Finset.card_pair hv'w]

omit [Fintype V] [DecidableRel G.Adj] in
private lemma isNClique_four_of_adj {v v' w z : V}
    (h1 : G.Adj v v') (h2 : G.Adj v w) (h3 : G.Adj v' w)
    (h4 : G.Adj v z) (h5 : G.Adj v' z) (h6 : G.Adj w z) :
    G.IsNClique 4 ({v, v', w, z} : Finset V) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | exact h1 | exact h1.symm |
        exact h2 | exact h2.symm | exact h3 | exact h3.symm |
        exact h4 | exact h4.symm | exact h5 | exact h5.symm | exact h6 | exact h6.symm
  · have hvv' : v ≠ v' := G.ne_of_adj h1
    have hvw : v ≠ w := G.ne_of_adj h2
    have hv'w : v' ≠ w := G.ne_of_adj h3
    have hvz : v ≠ z := G.ne_of_adj h4
    have hv'z : v' ≠ z := G.ne_of_adj h5
    have hwz : w ≠ z := G.ne_of_adj h6
    rw [Finset.card_insert_of_notMem (by simp [hvv', hvw, hvz]),
      Finset.card_insert_of_notMem (by simp [hv'w, hv'z]), Finset.card_pair hwz]

omit [Fintype V] [DecidableRel G.Adj] in
private lemma isNClique_two_of_adj {v v' : V} (h : G.Adj v v') :
    G.IsNClique 2 ({v, v'} : Finset V) := by
  refine ⟨?_, Finset.card_pair (G.ne_of_adj h)⟩
  intro x hx y hy hxy
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact (hxy rfl).elim | exact h | exact h.symm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma cliqueFree_induce_of_clique_nbrs {t k : ℕ} (hcf : G.CliqueFree (t + k))
    {T U : Finset V} (hT : G.IsNClique t T) (hU : ∀ z ∈ U, ∀ u ∈ T, G.Adj u z) :
    (G.induce (U : Set V)).CliqueFree k := by
  classical
  intro C hC
  have hdisj : Disjoint T (C.image Subtype.val) := by
    rw [Finset.disjoint_left]
    intro u huT huC
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp huC
    exact G.loopless.irrefl z.1 (hU z.1 (Finset.mem_coe.mp z.2) z.1 huT)
  have hbig : G.IsNClique (t + k) (T ∪ C.image Subtype.val) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image] at hx hy
      rcases hx with hxT | ⟨x', hx', rfl⟩ <;> rcases hy with hyT | ⟨y', hy', rfl⟩
      · exact hT.1 hxT hyT hxy
      · exact hU y'.1 (Finset.mem_coe.mp y'.2) x hxT
      · exact (hU x'.1 (Finset.mem_coe.mp x'.2) y hyT).symm
      · exact hC.1 hx' hy' fun h ↦ hxy (congrArg Subtype.val h)
    · rw [Finset.card_union_of_disjoint hdisj, hT.2,
        Finset.card_image_of_injective _ Subtype.val_injective, hC.2]
  exact hcf _ hbig

/-! ### 2. Observation 4.8 (`obs_triangle_common_nbrs_bound`) -/

/-- If some triangle `{v, v', w}` in `G` has at least `κ₁ / 4` common neighbors in `partR D j`
for every `j ≠ i, i'`, then `G` misses at least `k * κ₁ + k * Δ / 2` crossing edges inside
`allR D` (stated in doubled natural-number form). -/
theorem obs_triangle_common_nbrs_bound {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1)) (D : PartiteMatchingPartition G r)
    {i i' : Fin r} (hii' : i ≠ i') {v v' w : V}
    (hvv' : G.Adj v v') (hvw : G.Adj v w) (hv'w : G.Adj v' w)
    (hcommon : ∀ j : Fin r, j ≠ i → j ≠ i' →
      κ D ⟨1, by omega⟩ ≤
        4 * (G.neighborFinset v ∩ G.neighborFinset v' ∩ G.neighborFinset w ∩ partR D j).card) :
    2 * kCard D * κ D ⟨1, by omega⟩ + kCard D * D.Δ ≤ 2 * (missR D).card := by
  rcases lt_trichotomy r 3 with hr2 | rfl | hr4
  · have hr_eq : r = 2 := by omega
    subst hr_eq
    exact (hcf _ (isNClique_three_of_adj hvv' hvw hv'w)).elim
  · have hrest : (Finset.univ.filter fun j : Fin 3 ↦ j ≠ i ∧ j ≠ i').Nonempty := by
      rw [← Finset.card_pos]
      have hsub : (Finset.univ.filter fun j : Fin 3 ↦ j ≠ i ∧ j ≠ i') =
          Finset.univ \ ({i, i'} : Finset (Fin 3)) := by
        ext j; simp
      rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hii',
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j, hj⟩ := hrest
    rw [Finset.mem_filter] at hj
    have hemp : G.neighborFinset v ∩ G.neighborFinset v' ∩ G.neighborFinset w ∩ partR D j =
        ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      simp only [Finset.mem_inter, G.mem_neighborFinset] at hz
      exact hcf _ (isNClique_four_of_adj hvv' hvw hv'w hz.1.1.1 hz.1.1.2 hz.1.2)
    have h0 := hcommon j hj.2.1 hj.2.2
    rw [hemp, Finset.card_empty, mul_zero] at h0
    have h24 := twenty_four_mul_k_le_κ D ⟨1, by omega⟩
    have hk := one_le_kCard D
    omega
  · have hr4' : 4 ≤ r := by omega
    let Rest := {j : Fin r // j ≠ i ∧ j ≠ i'}
    have hcard_rest : Fintype.card Rest = r - 2 := by
      rw [Fintype.card_subtype]
      have hsub : (Finset.univ.filter fun j : Fin r ↦ j ≠ i ∧ j ≠ i') =
          Finset.univ \ ({i, i'} : Finset (Fin r)) := by
        ext j; simp
      rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hii',
        Finset.card_univ, Fintype.card_fin]
    let e : Fin (r - 2) ≃ Rest := (Fintype.equivFinOfCardEq hcard_rest).symm
    let ι : Fin (r - 2) → Fin r := fun a ↦ (e a).1
    have hι : Function.Injective ι := fun a b hab ↦ e.injective (Subtype.ext hab)
    let U' : Fin (r - 2) → Finset V := fun a ↦ partR D (ι a)
    let S' : Fin (r - 2) → Finset V := fun a ↦
      G.neighborFinset v ∩ G.neighborFinset v' ∩ G.neighborFinset w ∩ U' a
    have hdisjU : Pairwise fun a b ↦ Disjoint (U' a) (U' b) :=
      fun a b hab ↦ partR_disjoint D (hι.ne hab)
    have hsubS : ∀ a, S' a ⊆ U' a := fun _ ↦ Finset.inter_subset_right
    have hU_adj : ∀ z ∈ (Finset.univ : Finset (Fin (r - 2))).biUnion S',
        ∀ u ∈ ({v, v', w} : Finset V), G.Adj u z := by
      intro z hz u hu
      obtain ⟨a, _, hza⟩ := Finset.mem_biUnion.mp hz
      simp only [S', Finset.mem_inter, G.mem_neighborFinset] at hza
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hza.1.1.1
      · exact hza.1.1.2
      · exact hza.1.2
    let U_S : Set V := (((Finset.univ : Finset (Fin (r - 2))).biUnion S' : Finset V) : Set V)
    have hcf_sub : (G.induce U_S).CliqueFree (r - 2) := by
      have hcf' : G.CliqueFree (3 + (r - 2)) := by
        have hsum : 3 + (r - 2) = r + 1 := by omega
        rwa [hsum]
      exact cliqueFree_induce_of_clique_nbrs hcf' (isNClique_three_of_adj hvv' hvw hv'w) hU_adj
    let κ₁ := κ D ⟨1, by omega⟩
    let k := kCard D
    let m := (2 * k * κ₁ + k * D.Δ + 1) / 2
    have h24 : 24 * k ≤ κ₁ := twenty_four_mul_k_le_κ D ⟨1, by omega⟩
    have h4 : 4 * D.Δ ≤ κ₁ := four_mul_Δ_le_κ D ⟨1, by omega⟩
    have hk1 : 1 ≤ k := one_le_kCard D
    have hκ₁_sq : 8 * (2 * k * κ₁ + k * D.Δ + 1) ≤ κ₁ ^ 2 := by
      have hκ_ge : 24 ≤ κ₁ := by omega
      nlinarith
    have h16m : 16 * m ≤ κ₁ ^ 2 := by
      have hm2 : 2 * m ≤ 2 * k * κ₁ + k * D.Δ + 1 := by omega
      linarith
    have hm_prod : ∀ a b : Fin (r - 2), a ≠ b → m ≤ (S' a).card * (S' b).card := by
      intro a b _
      have ha : κ₁ ≤ 4 * (S' a).card := hcommon (ι a) (e a).2.1 (e a).2.2
      have hb : κ₁ ≤ 4 * (S' b).card := hcommon (ι b) (e b).2.1 (e b).2.2
      have hprod : 16 * m ≤ 16 * ((S' a).card * (S' b).card) := by
        calc 16 * m ≤ κ₁ ^ 2 := h16m
          _ = κ₁ * κ₁ := by ring
          _ ≤ (4 * (S' a).card) * (4 * (S' b).card) := Nat.mul_le_mul ha hb
          _ = 16 * ((S' a).card * (S' b).card) := by ring
      omega
    have hm_le_sdiff := SimpleGraph.card_sdiff_completeMultipartiteOn_ge_of_cliqueFree G
      (by omega : 2 ≤ r - 2) hdisjU hsubS hcf_sub hm_prod
    have hm_le_missR : m ≤ (missR D).card :=
      hm_le_sdiff.trans (Finset.card_le_card (mem_missR_of_completeMultipartiteOn_partR D hι))
    have hm_two : 2 * k * κ₁ + k * D.Δ ≤ 2 * m := by omega
    exact hm_two.trans (Nat.mul_le_mul_left 2 hm_le_missR)

/-! ### 3. Edge Decomposition and Bounds for Lemma 4.7 (`restmissing`) -/

private def missToR (D : PartiteMatchingPartition G r) (e : Sym2 V) : Finset (Sym2 V) :=
  (missNotBothQ D).filter fun f ↦ (∃ v ∈ e, v ∈ f) ∧ (∃ w ∈ allR D, w ∈ f)

private def missToQR (D : PartiteMatchingPartition G r) (e : Sym2 V) : Finset (Sym2 V) :=
  (missNotBothQ D).filter fun f ↦ (∃ v ∈ e, v ∈ f) ∧ (∃ w ∈ allQ D ∪ allR D, w ∈ f)

private def missToRPart (D : PartiteMatchingPartition G r) (e : Sym2 V) (j : Fin r) :
    Finset (Sym2 V) :=
  (missToR D e).filter fun f ↦ ∃ w ∈ partR D j, w ∈ f

private lemma missToR_subset_missToQR (D : PartiteMatchingPartition G r) (e : Sym2 V) :
    missToR D e ⊆ missToQR D e := by
  intro f hf
  simp only [missToR, missToQR, Finset.mem_filter, Finset.mem_union] at hf ⊢
  exact ⟨hf.1, hf.2.1, let ⟨w, hwR, hwf⟩ := hf.2.2; ⟨w, Or.inr hwR, hwf⟩⟩

private lemma missToR_subset_missNotBothQ (D : PartiteMatchingPartition G r) (e : Sym2 V) :
    missToR D e ⊆ missNotBothQ D :=
  Finset.filter_subset _ _

private lemma missToQR_subset_missNotBothQ (D : PartiteMatchingPartition G r) (e : Sym2 V) :
    missToQR D e ⊆ missNotBothQ D :=
  Finset.filter_subset _ _

private lemma missToR_disjoint_of_ne (D : PartiteMatchingPartition G r) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ D.M) (he₂ : e₂ ∈ D.M) (hne : e₁ ≠ e₂) :
    Disjoint (missToR D e₁) (missToR D e₂) := by
  rw [Finset.disjoint_left]
  intro f hf₁ hf₂
  simp only [missToR, Finset.mem_filter] at hf₁ hf₂
  obtain ⟨_, ⟨v₁, hv₁e, hv₁f⟩, ⟨w₁, hw₁R, hw₁f⟩⟩ := hf₁
  obtain ⟨_, ⟨v₂, hv₂e, hv₂f⟩, _⟩ := hf₂
  have hv₁M : v₁ ∈ edgeMatchingVerts D.M := mem_edgeMatchingVerts_iff.mpr ⟨e₁, he₁, hv₁e⟩
  have hv₂M : v₂ ∈ edgeMatchingVerts D.M := mem_edgeMatchingVerts_iff.mpr ⟨e₂, he₂, hv₂e⟩
  have hv₁w₁ : v₁ ≠ w₁ := fun h ↦ not_mem_allR_of_mem_edgeMatchingVerts hv₁M (h ▸ hw₁R)
  have hf_eq : f = s(v₁, w₁) := eq_mk_of_mem_of_ne hv₁f hw₁f hv₁w₁
  have hv₂_mem : v₂ ∈ s(v₁, w₁) := hf_eq ▸ hv₂f
  rcases Sym2.mem_iff.mp hv₂_mem with rfl | rfl
  · exact hne (D.hM_match.eq_of_mem he₁ he₂ hv₁e hv₂e)
  · exact not_mem_allR_of_mem_edgeMatchingVerts hv₂M hw₁R

private lemma missToQR_disjoint_of_mem_partA (D : PartiteMatchingPartition G r) {i₀ i₁ : Fin r}
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ partA D i₀ ∪ partA D i₁)
    (he₂ : e₂ ∈ partA D i₀ ∪ partA D i₁) (hne : e₁ ≠ e₂) :
    Disjoint (missToQR D e₁) (missToQR D e₂) := by
  rw [Finset.disjoint_left]
  intro f hf₁ hf₂
  simp only [missToQR, Finset.mem_filter, Finset.mem_union] at hf₁ hf₂
  obtain ⟨_, ⟨v₁, hv₁e, hv₁f⟩, ⟨w₁, hw₁QR, hw₁f⟩⟩ := hf₁
  obtain ⟨_, ⟨v₂, hv₂e, hv₂f⟩, _⟩ := hf₂
  have he₁M : e₁ ∈ D.M := by
    rcases Finset.mem_union.mp he₁ with h | h
    · exact partM_subset D i₀ (partA_subset_partM D i₀ h)
    · exact partM_subset D i₁ (partA_subset_partM D i₁ h)
  have he₂M : e₂ ∈ D.M := by
    rcases Finset.mem_union.mp he₂ with h | h
    · exact partM_subset D i₀ (partA_subset_partM D i₀ h)
    · exact partM_subset D i₁ (partA_subset_partM D i₁ h)
  have hv₁_notQR : v₁ ∉ allQ D ∪ allR D := by
    rw [Finset.mem_union]
    rintro (hv₁Q | hv₁R)
    · rcases Finset.mem_union.mp he₁ with h | h
      · exact not_mem_allQ_of_mem_partA h hv₁e hv₁Q
      · exact not_mem_allQ_of_mem_partA h hv₁e hv₁Q
    · exact not_mem_allR_of_mem_edgeMatchingVerts (mem_edgeMatchingVerts_iff.mpr ⟨e₁, he₁M, hv₁e⟩)
        hv₁R
  have hv₂_notQR : v₂ ∉ allQ D ∪ allR D := by
    rw [Finset.mem_union]
    rintro (hv₂Q | hv₂R)
    · rcases Finset.mem_union.mp he₂ with h | h
      · exact not_mem_allQ_of_mem_partA h hv₂e hv₂Q
      · exact not_mem_allQ_of_mem_partA h hv₂e hv₂Q
    · exact not_mem_allR_of_mem_edgeMatchingVerts (mem_edgeMatchingVerts_iff.mpr ⟨e₂, he₂M, hv₂e⟩)
        hv₂R
  have hv₁w₁ : v₁ ≠ w₁ := fun h ↦ hv₁_notQR (h ▸ Finset.mem_union.mpr hw₁QR)
  have hf_eq : f = s(v₁, w₁) := eq_mk_of_mem_of_ne hv₁f hw₁f hv₁w₁
  rcases Sym2.mem_iff.mp (hf_eq ▸ hv₂f) with rfl | rfl
  · exact hne (D.hM_match.eq_of_mem he₁M he₂M hv₁e hv₂e)
  · exact hv₂_notQR (Finset.mem_union.mpr hw₁QR)

private lemma disjoint_missToQR_missToR_of_ne (D : PartiteMatchingPartition G r) {i₀ i₁ : Fin r}
    {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ partA D i₀ ∪ partA D i₁) (he₂ : e₂ ∈ D.M) (hne : e₁ ≠ e₂) :
    Disjoint (missToQR D e₁) (missToR D e₂) := by
  rw [Finset.disjoint_left]
  intro f hf₁ hf₂
  simp only [missToQR, missToR, Finset.mem_filter] at hf₁ hf₂
  obtain ⟨_, ⟨v₁, hv₁e, hv₁f⟩, _⟩ := hf₁
  obtain ⟨_, ⟨v₂, hv₂e, hv₂f⟩, ⟨w₂, hw₂R, hw₂f⟩⟩ := hf₂
  have he₁M : e₁ ∈ D.M := by
    rcases Finset.mem_union.mp he₁ with h | h
    · exact partM_subset D i₀ (partA_subset_partM D i₀ h)
    · exact partM_subset D i₁ (partA_subset_partM D i₁ h)
  have hv₁M : v₁ ∈ edgeMatchingVerts D.M := mem_edgeMatchingVerts_iff.mpr ⟨e₁, he₁M, hv₁e⟩
  have hv₂M : v₂ ∈ edgeMatchingVerts D.M := mem_edgeMatchingVerts_iff.mpr ⟨e₂, he₂, hv₂e⟩
  have hv₂w₂ : v₂ ≠ w₂ := fun h ↦ not_mem_allR_of_mem_edgeMatchingVerts hv₂M (h ▸ hw₂R)
  have hf_eq : f = s(v₂, w₂) := eq_mk_of_mem_of_ne hv₂f hw₂f hv₂w₂
  rcases Sym2.mem_iff.mp (hf_eq ▸ hv₁f) with rfl | rfl
  · exact hne (D.hM_match.eq_of_mem he₁M he₂ hv₁e hv₂e)
  · exact not_mem_allR_of_mem_edgeMatchingVerts hv₁M hw₂R

private lemma missToRPart_disjoint (D : PartiteMatchingPartition G r) {e : Sym2 V} (he : e ∈ D.M)
    {j₁ j₂ : Fin r} (hj : j₁ ≠ j₂) :
    Disjoint (missToRPart D e j₁) (missToRPart D e j₂) := by
  rw [Finset.disjoint_left]
  intro f hf₁ hf₂
  simp only [missToRPart, missToR, Finset.mem_filter] at hf₁ hf₂
  obtain ⟨⟨_, ⟨v, hve, hvf⟩, _⟩, ⟨w₁, hw₁j, hw₁f⟩⟩ := hf₁
  obtain ⟨_, ⟨w₂, hw₂j, hw₂f⟩⟩ := hf₂
  have hvM : v ∈ edgeMatchingVerts D.M := mem_edgeMatchingVerts_iff.mpr ⟨e, he, hve⟩
  have hvw₁ : v ≠ w₁ := fun h ↦
    Finset.disjoint_left.mp (disjoint_edgeMatchingVerts_partR D j₁) hvM (h ▸ hw₁j)
  have hf_eq : f = s(v, w₁) := eq_mk_of_mem_of_ne hvf hw₁f hvw₁
  rcases Sym2.mem_iff.mp (hf_eq ▸ hw₂f) with rfl | rfl
  · exact Finset.disjoint_left.mp (disjoint_edgeMatchingVerts_partR D j₂) hvM hw₂j
  · exact Finset.disjoint_left.mp (partR_disjoint D hj) hw₁j hw₂j

private lemma card_missToRPart_pair_le (D : PartiteMatchingPartition G r) {e : Sym2 V}
    (he : e ∈ D.M) {j₁ j₂ : Fin r} (hj : j₁ ≠ j₂) :
    (missToRPart D e j₁).card + (missToRPart D e j₂).card ≤ (missToR D e).card := by
  rw [← Finset.card_union_of_disjoint (missToRPart_disjoint D he hj)]
  exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _))

private lemma card_partR_le_common_nbrs_add_missToRPart (D : PartiteMatchingPartition G r)
    {e : Sym2 V} (he : e ∈ D.M) {v v' : V} (hev : e = s(v, v')) (hvv' : v ≠ v')
    {j : Fin r} (hj : j ≠ partOf D e) :
    κ D j ≤ (G.neighborFinset v ∩ G.neighborFinset v' ∩ partR D j).card +
      (missToRPart D e j).card := by
  have he_part : e ∈ partM D (partOf D e) := mem_partM_partOf he
  have hvV : v ∈ D.VPart (partOf D e) :=
    (mem_partM_iff.mp he_part).2 v (hev ▸ Sym2.mem_mk_left v v')
  have hv'V : v' ∈ D.VPart (partOf D e) :=
    (mem_partM_iff.mp he_part).2 v' (hev ▸ Sym2.mem_mk_right v v')
  let Ev : Finset (Sym2 V) := (partR D j \ G.neighborFinset v).image (fun w ↦ s(v, w))
  let Ev' : Finset (Sym2 V) := (partR D j \ G.neighborFinset v').image (fun w ↦ s(v', w))
  have hEv_inj : Set.InjOn (fun w ↦ s(v, w))
      ((partR D j \ G.neighborFinset v : Finset V) : Set V) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, Finset.mem_sdiff] at hw₁ hw₂
    have hvw₁ : v ≠ w₁ := fun h ↦
      Finset.disjoint_left.mp (D.hV_disj hj.symm) hvV (partR_subset_VPart D j (h ▸ hw₁.1))
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
    · exact h
    · exact (hvw₁ h2.symm).elim
  have hEv'_inj : Set.InjOn (fun w ↦ s(v', w))
      ((partR D j \ G.neighborFinset v' : Finset V) : Set V) := by
    intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe, Finset.mem_sdiff] at hw₁ hw₂
    have hv'w₁ : v' ≠ w₁ := fun h ↦
      Finset.disjoint_left.mp (D.hV_disj hj.symm) hv'V (partR_subset_VPart D j (h ▸ hw₁.1))
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
    · exact h
    · exact (hv'w₁ h2.symm).elim
  have hEv_disj : Disjoint Ev Ev' := by
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hf₁
    obtain ⟨w₂, hw₂, heq⟩ := Finset.mem_image.mp hf₂
    rw [Finset.mem_sdiff] at hw₁ hw₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h, _⟩ | ⟨h, _⟩
    · exact hvv' h.symm
    · exact Finset.disjoint_left.mp (D.hV_disj hj.symm) hv'V
        (partR_subset_VPart D j (h ▸ hw₁.1))
  have hEv_sub : Ev ⊆ missToRPart D e j := by
    intro f hf
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hf
    rw [Finset.mem_sdiff, G.mem_neighborFinset] at hw
    simp only [missToRPart, missToR, Finset.mem_filter, mem_missNotBothQ_iff]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨v, hev ▸ Sym2.mem_mk_left v v', Sym2.mem_mk_left v w⟩,
      ⟨w, mem_allR_iff.mpr ⟨j, hw.1⟩, Sym2.mem_mk_right v w⟩⟩,
      ⟨w, hw.1, Sym2.mem_mk_right v w⟩⟩
    · rw [SimpleGraph.mem_edgeSet, SimpleGraph.completeMultipartiteOn_adj_of_pairwise_disjoint
        D.hV_disj]
      exact ⟨partOf D e, j, hj.symm, hvV, partR_subset_VPart D j hw.1⟩
    · rw [SimpleGraph.mem_edgeSet]
      exact hw.2
    · intro hQ
      exact Finset.disjoint_left.mp (disjoint_allQ_allR D) (hQ w (Sym2.mem_mk_right v w))
        (mem_allR_iff.mpr ⟨j, hw.1⟩)
  have hEv'_sub : Ev' ⊆ missToRPart D e j := by
    intro f hf
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hf
    rw [Finset.mem_sdiff, G.mem_neighborFinset] at hw
    simp only [missToRPart, missToR, Finset.mem_filter, mem_missNotBothQ_iff]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨v', hev ▸ Sym2.mem_mk_right v v', Sym2.mem_mk_left v' w⟩,
      ⟨w, mem_allR_iff.mpr ⟨j, hw.1⟩, Sym2.mem_mk_right v' w⟩⟩,
      ⟨w, hw.1, Sym2.mem_mk_right v' w⟩⟩
    · rw [SimpleGraph.mem_edgeSet, SimpleGraph.completeMultipartiteOn_adj_of_pairwise_disjoint
        D.hV_disj]
      exact ⟨partOf D e, j, hj.symm, hv'V, partR_subset_VPart D j hw.1⟩
    · rw [SimpleGraph.mem_edgeSet]
      exact hw.2
    · intro hQ
      exact Finset.disjoint_left.mp (disjoint_allQ_allR D) (hQ w (Sym2.mem_mk_right v' w))
        (mem_allR_iff.mpr ⟨j, hw.1⟩)
  have hcov : partR D j ⊆
      (G.neighborFinset v ∩ G.neighborFinset v' ∩ partR D j) ∪
        ((partR D j \ G.neighborFinset v) ∪ (partR D j \ G.neighborFinset v')) := by
    intro w hw
    by_cases hvw : w ∈ G.neighborFinset v
    · by_cases hv'w : w ∈ G.neighborFinset v'
      · exact Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hvw, hv'w⟩, hw⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hv'w⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw, hvw⟩))
  have hcard_R : κ D j ≤ (G.neighborFinset v ∩ G.neighborFinset v' ∩ partR D j).card +
      ((partR D j \ G.neighborFinset v).card + (partR D j \ G.neighborFinset v').card) := by
    rw [κ_def]
    exact (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have hcard_E : (partR D j \ G.neighborFinset v).card + (partR D j \ G.neighborFinset v').card ≤
      (missToRPart D e j).card := by
    rw [← Finset.card_image_of_injOn hEv_inj, ← Finset.card_image_of_injOn hEv'_inj,
      ← Finset.card_union_of_disjoint hEv_disj]
    exact Finset.card_le_card (Finset.union_subset hEv_sub hEv'_sub)
  omega

private lemma card_P_le_common_nbrs_add_missToQR_sdiff (D : PartiteMatchingPartition G r)
    {i : Fin r} {e : Sym2 V} (he : e ∈ partA D i) {v v' : V} (hev : e = s(v, v'))
    {j : Fin r} (hj : j ≠ i) :
    D.Δ ≤ (D.P j ∩ G.neighborFinset v ∩ G.neighborFinset v').card +
      (missToQR D e \ missToR D e).card := by
  have heM : e ∈ partM D i := partA_subset_partM D i he
  have hvV : v ∈ D.VPart i := (mem_partM_iff.mp heM).2 v (hev ▸ Sym2.mem_mk_left v v')
  have hv'V : v' ∈ D.VPart i := (mem_partM_iff.mp heM).2 v' (hev ▸ Sym2.mem_mk_right v v')
  let missP := D.P j \ (G.neighborFinset v ∩ G.neighborFinset v')
  let φ : V → Sym2 V := fun w ↦ if ¬ G.Adj v w then s(v, w) else s(v', w)
  have hv_not_missP : v ∉ missP := fun h ↦
    Finset.disjoint_left.mp (D.hV_disj hj.symm) hvV
      (Finset.mem_inter.mp (D.hP_sub j (Finset.mem_sdiff.mp h).1)).2
  have hv'_not_missP : v' ∉ missP := fun h ↦
    Finset.disjoint_left.mp (D.hV_disj hj.symm) hv'V
      (Finset.mem_inter.mp (D.hP_sub j (Finset.mem_sdiff.mp h).1)).2
  have hφ_inj : Set.InjOn φ (missP : Set V) :=
    injOn_missingPair_ite hv_not_missP hv'_not_missP
  have hφ_mem : ∀ w ∈ missP, φ w ∈ missToQR D e \ missToR D e := by
    intro w hw
    rw [Finset.mem_sdiff, Finset.mem_inter, G.mem_neighborFinset, G.mem_neighborFinset] at hw
    obtain ⟨hwP, hnot⟩ := hw
    have hwV : w ∈ D.VPart j := (Finset.mem_inter.mp (D.hP_sub j hwP)).2
    have hwQ : w ∈ allQ D := mem_allQ_iff.mpr ⟨j, P_subset_partQ D j hwP⟩
    have hnotR : ∀ z ∈ s(v, w), z ∉ allR D := fun z hz hzR ↦ by
      rcases Sym2.mem_iff.mp hz with hzv | hzw
      · exact not_mem_allR_of_mem_edgeMatchingVerts (hzv ▸
          mem_edgeMatchingVerts_iff.mpr ⟨e, partM_subset D i heM, hev ▸ Sym2.mem_mk_left v v'⟩)
          hzR
      · exact Finset.disjoint_left.mp (disjoint_allQ_allR D) hwQ (hzw ▸ hzR)
    have hnotR' : ∀ z ∈ s(v', w), z ∉ allR D := fun z hz hzR ↦ by
      rcases Sym2.mem_iff.mp hz with hzv | hzw
      · exact not_mem_allR_of_mem_edgeMatchingVerts (hzv ▸
          mem_edgeMatchingVerts_iff.mpr ⟨e, partM_subset D i heM, hev ▸ Sym2.mem_mk_right v v'⟩)
          hzR
      · exact Finset.disjoint_left.mp (disjoint_allQ_allR D) hwQ (hzw ▸ hzR)
    rw [Finset.mem_sdiff]
    by_cases hvw : ¬ G.Adj v w
    · refine ⟨?_, ?_⟩
      · dsimp only [φ]
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc hvw).elim]
        simp only [missToQR, Finset.mem_filter, mem_missNotBothQ_iff]
        refine ⟨⟨?_, ?_, ?_⟩, ⟨v, hev ▸ Sym2.mem_mk_left v v', Sym2.mem_mk_left v w⟩,
          ⟨w, Finset.mem_union_left _ hwQ, Sym2.mem_mk_right v w⟩⟩
        · rw [SimpleGraph.mem_edgeSet, SimpleGraph.completeMultipartiteOn_adj_of_pairwise_disjoint
            D.hV_disj]
          exact ⟨i, j, hj.symm, hvV, hwV⟩
        · rw [SimpleGraph.mem_edgeSet]; exact hvw
        · intro hQ
          exact not_mem_allQ_of_mem_partA he (hev ▸ Sym2.mem_mk_left v v')
            (hQ v (Sym2.mem_mk_left v w))
      · dsimp only [φ]
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc hvw).elim]
        simp only [missToR, Finset.mem_filter]
        rintro ⟨_, _, ⟨z, hzR, hzs⟩⟩
        exact hnotR z hzs hzR
    · have hv'w : ¬ G.Adj v' w := fun h' ↦ hnot ⟨not_not.mp hvw, h'⟩
      refine ⟨?_, ?_⟩
      · dsimp only [φ]
        rw [ite_eq_right_iff.mpr fun hc ↦ (hvw hc).elim]
        simp only [missToQR, Finset.mem_filter, mem_missNotBothQ_iff]
        refine ⟨⟨?_, ?_, ?_⟩, ⟨v', hev ▸ Sym2.mem_mk_right v v', Sym2.mem_mk_left v' w⟩,
          ⟨w, Finset.mem_union_left _ hwQ, Sym2.mem_mk_right v' w⟩⟩
        · rw [SimpleGraph.mem_edgeSet, SimpleGraph.completeMultipartiteOn_adj_of_pairwise_disjoint
            D.hV_disj]
          exact ⟨i, j, hj.symm, hv'V, hwV⟩
        · rw [SimpleGraph.mem_edgeSet]; exact hv'w
        · intro hQ
          exact not_mem_allQ_of_mem_partA he (hev ▸ Sym2.mem_mk_right v v')
            (hQ v' (Sym2.mem_mk_left v' w))
      · dsimp only [φ]
        rw [ite_eq_right_iff.mpr fun hc ↦ (hvw hc).elim]
        simp only [missToR, Finset.mem_filter]
        rintro ⟨_, _, ⟨z, hzR, hzs⟩⟩
        exact hnotR' z hzs hzR
  have hmissP_le : missP.card ≤ (missToQR D e \ missToR D e).card :=
    Finset.card_le_card_of_injOn φ (fun w hw ↦ hφ_mem w (Finset.mem_coe.mp hw)) hφ_inj
  have hcov : D.P j ⊆ (D.P j ∩ G.neighborFinset v ∩ G.neighborFinset v') ∪ missP := by
    intro w hw
    by_cases hmem : w ∈ G.neighborFinset v ∩ G.neighborFinset v'
    · exact Finset.mem_union_left _ (by
        rw [Finset.mem_inter] at hmem ⊢
        exact ⟨Finset.mem_inter.mpr ⟨hw, hmem.1⟩, hmem.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hmem⟩)
  have hcardP : D.Δ ≤ (D.P j ∩ G.neighborFinset v ∩ G.neighborFinset v').card + missP.card := by
    rw [← D.hP_card j]
    exact (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  omega

private lemma κ_otherIdx_le (D : PartiteMatchingPartition G r) (hr : 2 ≤ r)
    (j₀ i' : Fin r) (hi' : i' ≠ j₀) :
    κ D (if j₀ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩) ≤ κ D i' := by
  by_cases hj0 : j₀ = ⟨0, by omega⟩
  · subst hj0
    simp only [↓reduceIte]
    have hne : i'.1 ≠ 0 := fun h ↦ hi' (Fin.ext h)
    exact κ_mono D (Fin.mk_le_mk.mpr (by omega))
  · simp only [hj0, ↓reduceIte]
    exact κ_mono D (Fin.mk_le_mk.mpr (Nat.zero_le _))

private lemma κ_otherIdx_add_κ_one_le (D : PartiteMatchingPartition G r) (hr : 2 ≤ r)
    (j₀ i' j : Fin r) (hi' : i' ≠ j₀) (hj : j ≠ j₀) (hi'j : i' ≠ j) :
    κ D (if j₀ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩) + κ D ⟨1, by omega⟩ ≤
      κ D i' + κ D j := by
  by_cases hj0 : j₀ = ⟨0, by omega⟩
  · subst hj0
    simp only [↓reduceIte]
    have hi'_ne0 : i'.1 ≠ 0 := fun h ↦ hi' (Fin.ext h)
    have hj_ne0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    exact Nat.add_le_add (κ_mono D (Fin.mk_le_mk.mpr (by omega)))
      (κ_mono D (Fin.mk_le_mk.mpr (by omega)))
  · simp only [hj0, ↓reduceIte]
    by_cases hi'0 : i' = ⟨0, by omega⟩
    · have hj_ne0 : j.1 ≠ 0 := fun h ↦ hi'j (hi'0.trans (Fin.ext h).symm)
      rw [hi'0]
      exact Nat.add_le_add_left (κ_mono D (Fin.mk_le_mk.mpr (by omega))) _
    · have hi'_ne0 : i'.1 ≠ 0 := fun h ↦ hi'0 (Fin.ext h)
      exact (Nat.add_le_add (κ_mono D (Fin.mk_le_mk.mpr (Nat.zero_le _)))
        (κ_mono D (Fin.mk_le_mk.mpr (by omega)))).trans (Nat.add_comm _ _).le

private lemma kCard_mul_τ_le_missR (D : PartiteMatchingPartition G r) (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1)) :
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨1, by omega⟩
    let τ := D.M.sup fun e ↦ (if e ∈ partM D i₀ then κ D i₁ else κ D i₀) - (missToR D e).card
    kCard D * τ ≤ (missR D).card := by
  intro i₀ i₁ τ
  by_cases hτ : τ = 0
  · rw [hτ, mul_zero]; exact Nat.zero_le _
  have hτ_pos : 0 < τ := Nat.pos_of_ne_zero hτ
  let w₀ : Sym2 V → ℕ := fun e ↦ if e ∈ partM D i₀ then κ D i₁ else κ D i₀
  have hM_ne : D.M.Nonempty := Finset.card_pos.mp D.hk_pos
  obtain ⟨e_star, he_star_M, he_star_eq⟩ := Finset.exists_mem_eq_sup D.M hM_ne
    (fun e ↦ w₀ e - (missToR D e).card)
  change τ = w₀ e_star - (missToR D e_star).card at he_star_eq
  let j₀ := partOf D e_star
  have he_star_part : e_star ∈ partM D j₀ := mem_partM_partOf he_star_M
  let other : Fin r → Fin r := fun i ↦ if i = i₀ then i₁ else i₀
  have hw₀_eq : w₀ e_star = κ D (other j₀) := by
    by_cases hj0 : j₀ = i₀
    · have hmem : e_star ∈ partM D i₀ := hj0 ▸ he_star_part
      simp only [w₀, other, hj0, hmem, ↓reduceIte]
    · have hnmem : e_star ∉ partM D i₀ := fun h ↦
        Finset.disjoint_left.mp (partM_disjoint D hj0) he_star_part h
      simp only [w₀, other, hj0, hnmem, ↓reduceIte]
  have hmiss_eq : (missToR D e_star).card + τ = κ D (other j₀) := by omega
  have hcard2 := card_toFinset_of_mem_M he_star_M
  obtain ⟨v, v', hvv', hev⟩ := Finset.card_eq_two.mp hcard2
  have he_star_eq_mk : e_star = s(v, v') := by
    have hv : v ∈ e_star := Sym2.mem_toFinset.mp (hev ▸ Finset.mem_insert_self v {v'})
    have hv' : v' ∈ e_star :=
      Sym2.mem_toFinset.mp (hev ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))
    exact eq_mk_of_mem_of_ne hv hv' hvv'
  have hadj_vv' : G.Adj v v' := G.mem_edgeSet.mp (D.hM_match.1 (he_star_eq_mk ▸ he_star_M))
  have hr_ne2 : r ≠ 2 := by
    intro hr2
    have hother_ne : other j₀ ≠ j₀ := by
      by_cases hj0 : j₀ = i₀
      · simp only [other, hj0, ↓reduceIte]; exact fun h ↦ by
          have := congrArg Fin.val h; simp [i₀, i₁] at this
      · simp only [other, hj0, ↓reduceIte]; exact fun h ↦ hj0 h.symm
    have hother_val : ∀ z ∈ partR D (other j₀), ¬ G.Adj v z ∨ ¬ G.Adj v' z := by
      intro z _
      by_contra hboth
      push Not at hboth
      have hr3 : r + 1 = 3 := by omega
      exact hcf _ (hr3 ▸ isNClique_three_of_adj hadj_vv' hboth.1 hboth.2)
    let φ : V → Sym2 V := fun z ↦ if ¬ G.Adj v z then s(v, z) else s(v', z)
    have hvV : v ∈ D.VPart j₀ :=
      (mem_partM_iff.mp he_star_part).2 v (he_star_eq_mk ▸ Sym2.mem_mk_left v v')
    have hv'V : v' ∈ D.VPart j₀ :=
      (mem_partM_iff.mp he_star_part).2 v' (he_star_eq_mk ▸ Sym2.mem_mk_right v v')
    have hv_notR : v ∉ partR D (other j₀) := fun h ↦
      Finset.disjoint_left.mp (D.hV_disj hother_ne.symm) hvV (partR_subset_VPart D _ h)
    have hv'_notR : v' ∉ partR D (other j₀) := fun h ↦
      Finset.disjoint_left.mp (D.hV_disj hother_ne.symm) hv'V (partR_subset_VPart D _ h)
    have hφ_inj : Set.InjOn φ (partR D (other j₀) : Set V) :=
      injOn_missingPair_ite hv_notR hv'_notR
    have hφ_mem : ∀ z ∈ partR D (other j₀), φ z ∈ missToR D e_star := by
      intro z hz
      have hzV : z ∈ D.VPart (other j₀) := partR_subset_VPart D _ hz
      have hzQ : z ∉ allQ D := fun hq ↦ Finset.disjoint_left.mp (disjoint_allQ_allR D) hq
        (mem_allR_iff.mpr ⟨other j₀, hz⟩)
      by_cases hvz : ¬ G.Adj v z
      · dsimp only [φ]
        rw [ite_eq_left_iff.mpr fun hc ↦ (hc hvz).elim]
        simp only [missToR, Finset.mem_filter, mem_missNotBothQ_iff]
        refine ⟨⟨?_, ?_, fun hq ↦ hzQ (hq z (Sym2.mem_mk_right v z))⟩,
          ⟨v, he_star_eq_mk ▸ Sym2.mem_mk_left v v', Sym2.mem_mk_left v z⟩,
          ⟨z, mem_allR_iff.mpr ⟨other j₀, hz⟩, Sym2.mem_mk_right v z⟩⟩
        · rw [SimpleGraph.mem_edgeSet, SimpleGraph.completeMultipartiteOn_adj_of_pairwise_disjoint
            D.hV_disj]
          exact ⟨j₀, other j₀, hother_ne.symm, hvV, hzV⟩
        · rw [SimpleGraph.mem_edgeSet]; exact hvz
      · have hv'z : ¬ G.Adj v' z := (hother_val z hz).resolve_left hvz
        dsimp only [φ]
        rw [ite_eq_right_iff.mpr fun hc ↦ (hvz hc).elim]
        simp only [missToR, Finset.mem_filter, mem_missNotBothQ_iff]
        refine ⟨⟨?_, ?_, fun hq ↦ hzQ (hq z (Sym2.mem_mk_right v' z))⟩,
          ⟨v', he_star_eq_mk ▸ Sym2.mem_mk_right v v', Sym2.mem_mk_left v' z⟩,
          ⟨z, mem_allR_iff.mpr ⟨other j₀, hz⟩, Sym2.mem_mk_right v' z⟩⟩
        · rw [SimpleGraph.mem_edgeSet, SimpleGraph.completeMultipartiteOn_adj_of_pairwise_disjoint
            D.hV_disj]
          exact ⟨j₀, other j₀, hother_ne.symm, hv'V, hzV⟩
        · rw [SimpleGraph.mem_edgeSet]; exact hv'z
    have hle := Finset.card_le_card_of_injOn φ (fun z hz ↦ hφ_mem z (Finset.mem_coe.mp hz)) hφ_inj
    rw [← κ_def] at hle
    omega
  have hr3 : 3 ≤ r := by omega
  let S : Fin r → Finset V := fun l ↦ G.neighborFinset v ∩ G.neighborFinset v' ∩ partR D l
  have hne_univ : (Finset.univ.filter fun l : Fin r ↦ l ≠ j₀).Nonempty := by
    refine ⟨other j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    by_cases hj0 : j₀ = i₀
    · simp only [other, hj0, ↓reduceIte]; exact fun h ↦ by
        have := congrArg Fin.val h; simp [i₀, i₁] at this
    · simp only [other, hj0, ↓reduceIte]; exact fun h ↦ hj0 h.symm
  obtain ⟨i', hi'_mem, hi'_min⟩ := Finset.exists_min_image
    (Finset.univ.filter fun l : Fin r ↦ l ≠ j₀) (fun l ↦ (S l).card) hne_univ
  have hi'_ne : i' ≠ j₀ := (Finset.mem_filter.mp hi'_mem).2
  have hSi'_ge : τ ≤ (S i').card := by
    have h1 := card_partR_le_common_nbrs_add_missToRPart D he_star_M he_star_eq_mk hvv' hi'_ne
    have h2 : (missToRPart D e_star i').card ≤ (missToR D e_star).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h3 := κ_otherIdx_le D hr j₀ i' hi'_ne
    dsimp only [S, i₀, i₁, other] at h1 h3 hmiss_eq ⊢
    omega
  have hSj_ge : ∀ j : Fin r, j ≠ j₀ → j ≠ i' → κ D i₁ + τ ≤ 2 * (S j).card := by
    intro j hj_ne hj_i'
    have h1 := card_partR_le_common_nbrs_add_missToRPart D he_star_M he_star_eq_mk hvv' hi'_ne
    have h2 := card_partR_le_common_nbrs_add_missToRPart D he_star_M he_star_eq_mk hvv' hj_ne
    have h3 := card_missToRPart_pair_le D he_star_M hj_i'.symm
    have h4 : (S i').card ≤ (S j).card :=
      hi'_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ne⟩)
    have h5 := κ_otherIdx_add_κ_one_le D hr j₀ i' j hi'_ne hj_ne hj_i'.symm
    dsimp only [S, i₀, i₁, other] at h1 h2 h4 h5 hmiss_eq ⊢
    omega
  let Rest := {l : Fin r // l ≠ j₀}
  have hcard_rest : Fintype.card Rest = r - 1 := by
    rw [Fintype.card_subtype]
    have hsub : (Finset.univ.filter fun l : Fin r ↦ l ≠ j₀) =
        Finset.univ \ ({j₀} : Finset (Fin r)) := by
      ext l; simp
    rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_singleton,
      Finset.card_univ, Fintype.card_fin]
  let e : Fin (r - 1) ≃ Rest := (Fintype.equivFinOfCardEq hcard_rest).symm
  let ι : Fin (r - 1) → Fin r := fun a ↦ (e a).1
  have hι : Function.Injective ι := fun a b hab ↦ e.injective (Subtype.ext hab)
  let U' : Fin (r - 1) → Finset V := fun a ↦ partR D (ι a)
  let S' : Fin (r - 1) → Finset V := fun a ↦ S (ι a)
  have hdisjU : Pairwise fun a b ↦ Disjoint (U' a) (U' b) :=
    fun a b hab ↦ partR_disjoint D (hι.ne hab)
  have hsubS : ∀ a, S' a ⊆ U' a := fun _ ↦ Finset.inter_subset_right
  have hU_adj : ∀ z ∈ (Finset.univ : Finset (Fin (r - 1))).biUnion S',
      ∀ u ∈ ({v, v'} : Finset V), G.Adj u z := by
    intro z hz u hu
    obtain ⟨a, _, hza⟩ := Finset.mem_biUnion.mp hz
    simp only [S', S, Finset.mem_inter, G.mem_neighborFinset] at hza
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hza.1.1
    · exact hza.1.2
  have hcf_sub :
      (G.induce (((Finset.univ : Finset (Fin (r - 1))).biUnion S' : Finset V) : Set V)).CliqueFree
        (r - 1) := by
    have hcf' : G.CliqueFree (2 + (r - 1)) := by
      have hsum : 2 + (r - 1) = r + 1 := by omega
      rwa [hsum]
    exact cliqueFree_induce_of_clique_nbrs hcf' (isNClique_two_of_adj hadj_vv') hU_adj
  have hk24 : 24 * kCard D ≤ κ D i₁ := twenty_four_mul_k_le_κ D i₁
  have hm_prod : ∀ a b : Fin (r - 1), a ≠ b → kCard D * τ ≤ (S' a).card * (S' b).card := by
    intro a b hab
    by_cases ha_i' : ι a = i'
    · have hb_i' : ι b ≠ i' := fun h ↦ hab (hι (ha_i'.trans h.symm))
      have hb_big : kCard D ≤ (S' b).card := by
        have hbig := hSj_ge (ι b) (e b).2 hb_i'
        dsimp only [S'] at hbig ⊢
        omega
      have ha_ge : τ ≤ (S' a).card := by
        dsimp only [S']
        rw [ha_i']
        exact hSi'_ge
      calc kCard D * τ ≤ (S' b).card * (S' a).card := Nat.mul_le_mul hb_big ha_ge
        _ = (S' a).card * (S' b).card := Nat.mul_comm _ _
    · have ha_big : kCard D ≤ (S' a).card := by
        have hbig := hSj_ge (ι a) (e a).2 ha_i'
        dsimp only [S'] at hbig ⊢
        omega
      have hb_ge : τ ≤ (S' b).card := by
        have hmin : (S i').card ≤ (S (ι b)).card :=
          hi'_min (ι b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e b).2⟩)
        exact hSi'_ge.trans hmin
      exact Nat.mul_le_mul ha_big hb_ge
  have hm_le := SimpleGraph.card_sdiff_completeMultipartiteOn_ge_of_cliqueFree G
    (by omega : 2 ≤ r - 1) hdisjU hsubS hcf_sub hm_prod
  exact hm_le.trans (Finset.card_le_card (mem_missR_of_completeMultipartiteOn_partR D hι))

/-! ### 4. Lemma 4.7 (`restmissing`) -/

private lemma ab_mul_Δ_le_two_mul_b2 (D : PartiteMatchingPartition G r) (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1))
    (hnoobs : ¬ ∃ (i i' : Fin r) (v v' w : V), i ≠ i' ∧
      G.Adj v v' ∧ G.Adj v w ∧ G.Adj v' w ∧ ∀ j : Fin r, j ≠ i → j ≠ i' →
        κ D ⟨1, by omega⟩ ≤
          4 * (G.neighborFinset v ∩ G.neighborFinset v' ∩ G.neighborFinset w ∩ partR D j).card) :
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨1, by omega⟩
    let otherIdx : Fin r → Fin r := fun i ↦ if i = i₀ then i₁ else i₀
    let τ := D.M.sup fun e ↦ (if e ∈ partM D i₀ then κ D i₁ else κ D i₀) - (missToR D e).card
    let Ab (i : Fin r) := (partA D i).filter fun e ↦
      2 * (missToQR D e).card < 2 * (κ D (otherIdx i) - τ) + D.Δ
    let B2 := (missNotBothQ D).filter fun f ↦
      (∃ w ∈ allQ D \ edgeMatchingVerts D.M, w ∈ f) ∧ (∃ z ∈ allR D, z ∈ f)
    ((Ab i₀).card + (Ab i₁).card) * D.Δ ≤ 2 * B2.card := by
  intro i₀ i₁ otherIdx τ Ab B2
  by_cases hAb0 : (Ab i₀).card + (Ab i₁).card = 0
  · rw [hAb0, zero_mul]; exact Nat.zero_le _
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have := congrArg Fin.val h; simp [i₀, i₁] at this
  have hAb_le_k : (Ab i₀).card + (Ab i₁).card ≤ kCard D := by
    have hdisj : Disjoint (Ab i₀) (Ab i₁) :=
      (partM_disjoint D hi₀₁).mono ((Finset.filter_subset _ _).trans (partA_subset_partM D i₀))
        ((Finset.filter_subset _ _).trans (partA_subset_partM D i₁))
    rw [← Finset.card_union_of_disjoint hdisj, kCard_def]
    exact Finset.card_le_card (Finset.union_subset
      ((Finset.filter_subset _ _).trans ((partA_subset_partM D i₀).trans (partM_subset D i₀)))
      ((Finset.filter_subset _ _).trans ((partA_subset_partM D i₁).trans (partM_subset D i₁))))
  have hex : ∃ i ∈ ({i₀, i₁} : Finset (Fin r)), ∃ e₀ ∈ Ab i, True := by
    by_cases h0 : (Ab i₀).Nonempty
    · obtain ⟨e₀, he₀⟩ := h0
      exact ⟨i₀, Finset.mem_insert_self _ _, e₀, he₀, trivial⟩
    · have h1 : (Ab i₁).Nonempty := by
        rw [Finset.not_nonempty_iff_eq_empty] at h0
        rw [h0, Finset.card_empty, zero_add] at hAb0
        exact Finset.card_pos.mp (by omega)
      obtain ⟨e₀, he₀⟩ := h1
      exact ⟨i₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), e₀, he₀, trivial⟩
  obtain ⟨i, hi_mem, e₀, he₀_Ab, _⟩ := hex
  have he₀_A : e₀ ∈ partA D i := (Finset.mem_filter.mp he₀_Ab).1
  have he₀_bound : 2 * (missToQR D e₀).card < 2 * (κ D (otherIdx i) - τ) + D.Δ :=
    (Finset.mem_filter.mp he₀_Ab).2
  have he₀_part : e₀ ∈ partM D i := partA_subset_partM D i he₀_A
  have he₀_M : e₀ ∈ D.M := partM_subset D i he₀_part
  have hpartOf : partOf D e₀ = i := partOf_eq_of_mem_partM he₀_part
  have hcard2 := card_toFinset_of_mem_M he₀_M
  obtain ⟨v, v', hvv', hev⟩ := Finset.card_eq_two.mp hcard2
  have he₀_mk : e₀ = s(v, v') := by
    have hv : v ∈ e₀ := Sym2.mem_toFinset.mp (hev ▸ Finset.mem_insert_self v {v'})
    have hv' : v' ∈ e₀ :=
      Sym2.mem_toFinset.mp (hev ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v'))
    exact eq_mk_of_mem_of_ne hv hv' hvv'
  have hadj_vv' : G.Adj v v' := G.mem_edgeSet.mp (D.hM_match.1 (he₀_mk ▸ he₀_M))
  have hτ_le : κ D (otherIdx i) - τ ≤ (missToR D e₀).card := by
    have hsup : (if e₀ ∈ partM D i₀ then κ D i₁ else κ D i₀) - (missToR D e₀).card ≤ τ :=
      Finset.le_sup
        (f := fun e ↦ (if e ∈ partM D i₀ then κ D i₁ else κ D i₀) - (missToR D e).card)
        he₀_M
    have hif : (if e₀ ∈ partM D i₀ then κ D i₁ else κ D i₀) = κ D (otherIdx i) := by
      rcases Finset.mem_insert.mp hi_mem with rfl | hi₁
      · simp only [otherIdx, he₀_part, ↓reduceIte]
      · rw [Finset.mem_singleton] at hi₁; subst hi₁
        have hn : e₀ ∉ partM D i₀ := fun h ↦
          Finset.disjoint_left.mp (partM_disjoint D hi₀₁.symm) he₀_part h
        simp only [otherIdx, hi₀₁.symm, hn, ↓reduceIte]
    rw [hif] at hsup
    omega
  have hmissQR_sdiff : (missToR D e₀).card + (missToQR D e₀ \ missToR D e₀).card =
      (missToQR D e₀).card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card (missToR_subset_missToQR D e₀)
  have hsdiff_lt : 2 * (missToQR D e₀ \ missToR D e₀).card < D.Δ := by omega
  have hmissR_lt : 2 * (missToR D e₀).card < 2 * κ D (otherIdx i) + D.Δ := by
    have h1 : (missToR D e₀).card ≤ (missToQR D e₀).card :=
      Finset.card_le_card (missToR_subset_missToQR D e₀)
    have h2 : κ D (otherIdx i) - τ ≤ κ D (otherIdx i) := Nat.sub_le _ _
    omega
  have hP_large : ∀ j : Fin r, j ≠ i →
      D.Δ < 2 * (D.P j ∩ G.neighborFinset v ∩ G.neighborFinset v').card := by
    intro j hj
    have hP := card_P_le_common_nbrs_add_missToQR_sdiff D he₀_A he₀_mk hj
    omega
  have hr_ne2 : r ≠ 2 := by
    intro hr2
    have hother_ne : otherIdx i ≠ i := by
      rcases Finset.mem_insert.mp hi_mem with rfl | hi₁
      · simp [otherIdx, hi₀₁.symm]
      · rw [Finset.mem_singleton] at hi₁; subst hi₁; simp [otherIdx, hi₀₁, hi₀₁.symm]
    have hPl := hP_large (otherIdx i) hother_ne
    have hpos : 0 < (D.P (otherIdx i) ∩ G.neighborFinset v ∩ G.neighborFinset v').card := by
      have hk1 := one_le_kCard D
      have hΔ6 := six_mul_kCard_le_Δ D
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_inter, G.mem_neighborFinset] at hw
    have hr3 : r + 1 = 3 := by omega
    exact hcf _ (hr3 ▸ isNClique_three_of_adj hadj_vv' hw.1.2 hw.2)
  let S : Fin r → Finset V := fun l ↦ G.neighborFinset v ∩ G.neighborFinset v' ∩ partR D l
  have hne_univ : (Finset.univ.filter fun l : Fin r ↦ l ≠ i).Nonempty := by
    refine ⟨otherIdx i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rcases Finset.mem_insert.mp hi_mem with rfl | hi₁
    · simp [otherIdx, hi₀₁.symm]
    · rw [Finset.mem_singleton] at hi₁; subst hi₁; simp [otherIdx, hi₀₁, hi₀₁.symm]
  obtain ⟨i', hi'_mem, hi'_min⟩ := Finset.exists_min_image
    (Finset.univ.filter fun l : Fin r ↦ l ≠ i) (fun l ↦ (S l).card) hne_univ
  have hi'_ne : i' ≠ i := (Finset.mem_filter.mp hi'_mem).2
  have hSj_large : ∀ j : Fin r, j ≠ i → j ≠ i' → 7 * κ D i₁ < 16 * (S j).card := by
    intro j hj_ne hj_i'
    have h1 := card_partR_le_common_nbrs_add_missToRPart D he₀_M he₀_mk hvv'
      (hpartOf.symm ▸ hi'_ne)
    have h2 := card_partR_le_common_nbrs_add_missToRPart D he₀_M he₀_mk hvv'
      (hpartOf.symm ▸ hj_ne)
    have h3 := card_missToRPart_pair_le D he₀_M hj_i'.symm
    have h4 : (S i').card ≤ (S j).card :=
      hi'_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_ne⟩)
    have h5 := κ_otherIdx_add_κ_one_le D hr i i' j hi'_ne hj_ne hj_i'.symm
    have hΔ4 := four_mul_Δ_le_κ D i₁
    dsimp only [S, i₀, i₁, otherIdx] at h1 h2 h4 h5 hmissR_lt hΔ4 ⊢
    omega
  let Ni' := (D.P i' ∩ G.neighborFinset v ∩ G.neighborFinset v') \ edgeMatchingVerts D.M
  have hNi'_large : D.Δ < 6 * Ni'.card := by
    have hsub : D.P i' ∩ G.neighborFinset v ∩ G.neighborFinset v' ⊆
        Ni' ∪ edgeMatchingVerts D.M := by
      intro x hx
      by_cases hxM : x ∈ edgeMatchingVerts D.M
      · exact Finset.mem_union_right _ hxM
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxM⟩)
    have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [D.hM_match.card_edgeMatchingVerts, ← kCard_def] at hcard_le
    have hPi' := hP_large i' hi'_ne
    have h6k := six_mul_kCard_le_Δ D
    omega
  have hB2_per_w : ∀ w ∈ Ni', 4 * kCard D ≤ (B2.filter fun f ↦ w ∈ f).card := by
    intro w hw
    have hw_sdiff := Finset.mem_sdiff.mp hw
    have hw_inter := hw_sdiff.1
    have hwM : w ∉ edgeMatchingVerts D.M := hw_sdiff.2
    simp only [Finset.mem_inter, G.mem_neighborFinset] at hw_inter
    obtain ⟨⟨hwP, hvw⟩, hv'w⟩ := hw_inter
    have hno_w : ∃ j : Fin r, j ≠ i ∧ j ≠ i' ∧
        4 * (G.neighborFinset v ∩ G.neighborFinset v' ∩ G.neighborFinset w ∩ partR D j).card <
          κ D i₁ := by
      by_contra hcon
      push Not at hcon
      exact hnoobs ⟨i, i', v, v', w, hi'_ne.symm, hadj_vv', hvw, hv'w, hcon⟩
    obtain ⟨j, hj_i, hj_i', hlt⟩ := hno_w
    have hSj := hSj_large j hj_i hj_i'
    have hk24 := twenty_four_mul_k_le_κ D i₁
    let Tw := S j \ G.neighborFinset w
    have hTw_sub : S j ⊆
        (G.neighborFinset v ∩ G.neighborFinset v' ∩ G.neighborFinset w ∩ partR D j) ∪ Tw := by
      intro z hz
      by_cases hzw : z ∈ G.neighborFinset w
      · refine Finset.mem_union_left _ ?_
        simp only [S, Finset.mem_inter] at hz ⊢
        exact ⟨⟨⟨hz.1.1, hz.1.2⟩, hzw⟩, hz.2⟩
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, hzw⟩)
    have hTw_le : (S j).card ≤
        (G.neighborFinset v ∩ G.neighborFinset v' ∩ G.neighborFinset w ∩ partR D j).card +
          Tw.card :=
      (Finset.card_le_card hTw_sub).trans (Finset.card_union_le _ _)
    have hTw_ge : 4 * kCard D ≤ Tw.card := by omega
    have hwQ : w ∈ allQ D := mem_allQ_iff.mpr ⟨i', P_subset_partQ D i' hwP⟩
    have hwV : w ∈ D.VPart i' := (Finset.mem_inter.mp (D.hP_sub i' hwP)).2
    have hinj : Set.InjOn (fun z ↦ s(w, z)) (Tw : Set V) := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hz₁R : z₁ ∈ partR D j :=
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hz₁)).1).2
      have hwz₁ : w ≠ z₁ := fun h ↦
        Finset.disjoint_left.mp (disjoint_allQ_allR D) hwQ (h ▸ mem_allR_iff.mpr ⟨j, hz₁R⟩)
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact (hwz₁ h.symm).elim
    have himg : ∀ z ∈ Tw, s(w, z) ∈ B2.filter fun f ↦ w ∈ f := by
      intro z hz
      have hz' := Finset.mem_sdiff.mp hz
      have hzR : z ∈ partR D j := (Finset.mem_inter.mp hz'.1).2
      have hzV : z ∈ D.VPart j := partR_subset_VPart D j hzR
      have hzw : ¬ G.Adj w z := by
        rw [G.mem_neighborFinset] at hz'
        exact hz'.2
      have hzallR : z ∈ allR D := mem_allR_iff.mpr ⟨j, hzR⟩
      simp only [B2, Finset.mem_filter, mem_missNotBothQ_iff]
      refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨w, Finset.mem_sdiff.mpr ⟨hwQ, hwM⟩, Sym2.mem_mk_left w z⟩,
        ⟨z, hzallR, Sym2.mem_mk_right w z⟩⟩, Sym2.mem_mk_left w z⟩
      · rw [SimpleGraph.mem_edgeSet, SimpleGraph.completeMultipartiteOn_adj_of_pairwise_disjoint
          D.hV_disj]
        exact ⟨i', j, hj_i'.symm, hwV, hzV⟩
      · rw [SimpleGraph.mem_edgeSet]; exact hzw
      · intro hQ
        exact Finset.disjoint_left.mp (disjoint_allQ_allR D) (hQ z (Sym2.mem_mk_right w z))
          hzallR
    exact hTw_ge.trans (Finset.card_le_card_of_injOn (fun z ↦ s(w, z))
      (fun z hz ↦ himg z (Finset.mem_coe.mp hz)) hinj)
  have hB2_disj : (Ni' : Set V).PairwiseDisjoint fun w ↦ B2.filter fun f ↦ w ∈ f := by
    intro w₁ hw₁ w₂ hw₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    have hfB2 := (Finset.mem_filter.mp hf₁).1
    have hfw₁ := (Finset.mem_filter.mp hf₁).2
    have hfw₂ := (Finset.mem_filter.mp hf₂).2
    obtain ⟨_, ⟨w, hwQ, hwf⟩, ⟨z, hzR, hzf⟩⟩ := Finset.mem_filter.mp hfB2
    have hwQ' : w ∈ allQ D := (Finset.mem_sdiff.mp hwQ).1
    have hwz : w ≠ z := fun h ↦ Finset.disjoint_left.mp (disjoint_allQ_allR D) hwQ' (h ▸ hzR)
    have hf_eq : f = s(w, z) := eq_mk_of_mem_of_ne hwf hzf hwz
    have hw₁Q : w₁ ∈ allQ D := by
      have hw₁P : w₁ ∈ D.P i' :=
        (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw₁).1).1).1
      exact mem_allQ_iff.mpr ⟨i', P_subset_partQ D i' hw₁P⟩
    have hw₂Q : w₂ ∈ allQ D := by
      have hw₂P : w₂ ∈ D.P i' :=
        (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hw₂).1).1).1
      exact mem_allQ_iff.mpr ⟨i', P_subset_partQ D i' hw₂P⟩
    have hw₁_eq : w₁ = w := by
      rcases Sym2.mem_iff.mp (hf_eq ▸ hfw₁) with h | h
      · exact h
      · exact False.elim (Finset.disjoint_left.mp (disjoint_allQ_allR D) hw₁Q (h ▸ hzR))
    have hw₂_eq : w₂ = w := by
      rcases Sym2.mem_iff.mp (hf_eq ▸ hfw₂) with h | h
      · exact h
      · exact False.elim (Finset.disjoint_left.mp (disjoint_allQ_allR D) hw₂Q (h ▸ hzR))
    exact hne (hw₁_eq.trans hw₂_eq.symm)
  have hB2_sum : 4 * kCard D * Ni'.card ≤ B2.card := by
    calc 4 * kCard D * Ni'.card
        = ∑ _w ∈ Ni', 4 * kCard D := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ w ∈ Ni', (B2.filter fun f ↦ w ∈ f).card := Finset.sum_le_sum hB2_per_w
      _ = (Ni'.biUnion fun w ↦ B2.filter fun f ↦ w ∈ f).card :=
        (Finset.card_biUnion hB2_disj).symm
      _ ≤ B2.card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
  have h6 : 6 * (kCard D * D.Δ) ≤ 6 * (2 * B2.card) := by
    calc 6 * (kCard D * D.Δ) = kCard D * (6 * D.Δ) := by ring
      _ ≤ kCard D * (6 * (6 * Ni'.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 6 hNi'_large.le)
      _ = 36 * (kCard D * Ni'.card) := by ring
      _ ≤ 48 * (kCard D * Ni'.card) := Nat.mul_le_mul_right _ (by omega)
      _ = 6 * (2 * (4 * kCard D * Ni'.card)) := by ring
      _ ≤ 6 * (2 * B2.card) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left 2 hB2_sum)
  have hkΔ : kCard D * D.Δ ≤ 2 * B2.card := by omega
  exact (Nat.mul_le_mul_right D.Δ hAb_le_k).trans hkΔ

private lemma four_blocks_le_missNotBothQ (D : PartiteMatchingPartition G r) {i₀ i₁ : Fin r}
    (Ag : Fin r → Finset (Sym2 V)) (hAg : ∀ i : Fin r, Ag i ⊆ partA D i) :
    let B1a := (Ag i₀ ∪ Ag i₁).biUnion (missToQR D)
    let B1b := (D.M \ (Ag i₀ ∪ Ag i₁)).biUnion (missToR D)
    let B2 := (missNotBothQ D).filter fun f ↦
      (∃ w ∈ allQ D \ edgeMatchingVerts D.M, w ∈ f) ∧ (∃ z ∈ allR D, z ∈ f)
    B1a.card + B1b.card + B2.card + (missR D).card ≤ (missNotBothQ D).card := by
  intro B1a B1b B2
  have hB1a_sub : B1a ⊆ missNotBothQ D :=
    Finset.biUnion_subset.mpr fun _ _ ↦ missToQR_subset_missNotBothQ D _
  have hB1b_sub : B1b ⊆ missNotBothQ D :=
    Finset.biUnion_subset.mpr fun _ _ ↦ missToR_subset_missNotBothQ D _
  have hB2_sub : B2 ⊆ missNotBothQ D := Finset.filter_subset _ _
  have hB3_sub : missR D ⊆ missNotBothQ D := missR_subset_missNotBothQ D
  have hB1a_B1b : Disjoint B1a B1b := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨e₁, he₁, hf_e₁⟩ := Finset.mem_biUnion.mp hf1
    obtain ⟨e₂, he₂, hf_e₂⟩ := Finset.mem_biUnion.mp hf2
    rw [Finset.mem_sdiff] at he₂
    have he₁A : e₁ ∈ partA D i₀ ∪ partA D i₁ := by
      rcases Finset.mem_union.mp he₁ with h | h
      · exact Finset.mem_union_left _ (hAg i₀ h)
      · exact Finset.mem_union_right _ (hAg i₁ h)
    have hne : e₁ ≠ e₂ := fun h ↦ he₂.2 (h ▸ he₁)
    exact Finset.disjoint_left.mp (disjoint_missToQR_missToR_of_ne D he₁A he₂.1 hne) hf_e₁ hf_e₂
  have hB1_meet_M : ∀ f ∈ B1a ∪ B1b, ∃ v ∈ edgeMatchingVerts D.M, v ∈ f := by
    intro f hf
    rcases Finset.mem_union.mp hf with hf1 | hf2
    · obtain ⟨e, he, hfe⟩ := Finset.mem_biUnion.mp hf1
      have heM : e ∈ D.M := by
        rcases Finset.mem_union.mp he with h | h
        · exact partM_subset D i₀ (partA_subset_partM D i₀ (hAg i₀ h))
        · exact partM_subset D i₁ (partA_subset_partM D i₁ (hAg i₁ h))
      obtain ⟨_, ⟨v, hve, hvf⟩, _⟩ := Finset.mem_filter.mp hfe
      exact ⟨v, mem_edgeMatchingVerts_iff.mpr ⟨e, heM, hve⟩, hvf⟩
    · obtain ⟨e, he, hfe⟩ := Finset.mem_biUnion.mp hf2
      obtain ⟨_, ⟨v, hve, hvf⟩, _⟩ := Finset.mem_filter.mp hfe
      exact ⟨v, mem_edgeMatchingVerts_iff.mpr ⟨e, (Finset.mem_sdiff.mp he).1, hve⟩, hvf⟩
  have hB2_not_M : ∀ f ∈ B2, ∀ v ∈ f, v ∉ edgeMatchingVerts D.M := by
    intro f hf v hvf hvM
    obtain ⟨_, ⟨w, hw, hwf⟩, ⟨z, hzR, hzf⟩⟩ := Finset.mem_filter.mp hf
    rw [Finset.mem_sdiff] at hw
    have hwz : w ≠ z := fun h ↦ Finset.disjoint_left.mp (disjoint_allQ_allR D) hw.1 (h ▸ hzR)
    rcases Sym2.mem_iff.mp ((eq_mk_of_mem_of_ne hwf hzf hwz) ▸ hvf) with hvw | hvz
    · exact hw.2 (hvw ▸ hvM)
    · exact not_mem_allR_of_mem_edgeMatchingVerts hvM (hvz ▸ hzR)
  have hB3_allR : ∀ f ∈ missR D, ∀ v ∈ f, v ∈ allR D := fun f hf ↦ (mem_missR_iff.mp hf).2.2
  have hB1_B2 : Disjoint (B1a ∪ B1b) B2 := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    obtain ⟨v, hvM, hvf⟩ := hB1_meet_M f hf1
    exact hB2_not_M f hf2 v hvf hvM
  have hB12_B3 : Disjoint (B1a ∪ B1b ∪ B2) (missR D) := by
    rw [Finset.disjoint_left]
    intro f hf12 hf3
    rcases Finset.mem_union.mp hf12 with hf1 | hf2
    · obtain ⟨v, hvM, hvf⟩ := hB1_meet_M f hf1
      exact not_mem_allR_of_mem_edgeMatchingVerts hvM (hB3_allR f hf3 v hvf)
    · obtain ⟨_, ⟨w, hw, hwf⟩, _⟩ := Finset.mem_filter.mp hf2
      exact Finset.disjoint_left.mp (disjoint_allQ_allR D) (Finset.mem_sdiff.mp hw).1
        (hB3_allR f hf3 w hwf)
  rw [← Finset.card_union_of_disjoint hB1a_B1b, ← Finset.card_union_of_disjoint hB1_B2,
    ← Finset.card_union_of_disjoint hB12_B3]
  exact Finset.card_le_card (Finset.union_subset
    (Finset.union_subset (Finset.union_subset hB1a_sub hB1b_sub) hB2_sub) hB3_sub)

private lemma two_mul_b1a_add_b1b_ge (D : PartiteMatchingPartition G r) {i₀ i₁ : Fin r}
    (hi₀₁ : i₀ ≠ i₁) (Ag : Fin r → Finset (Sym2 V)) (hAg : ∀ i : Fin r, Ag i ⊆ partA D i)
    (τ : ℕ)
    (hτ : ∀ e ∈ D.M, (if e ∈ partM D i₀ then κ D i₁ else κ D i₀) - (missToR D e).card ≤ τ)
    (hAg_good : ∀ i ∈ ({i₀, i₁} : Finset (Fin r)), ∀ e ∈ Ag i,
      2 * (κ D (if i = i₀ then i₁ else i₀) - τ) + D.Δ ≤ 2 * (missToQR D e).card) :
    let m₁ := (partM D i₀).card
    let B1a := (Ag i₀ ∪ Ag i₁).biUnion (missToQR D)
    let B1b := (D.M \ (Ag i₀ ∪ Ag i₁)).biUnion (missToR D)
    2 * m₁ * (κ D i₁ - τ) + 2 * (kCard D - m₁) * (κ D i₀ - τ) +
      ((Ag i₀).card + (Ag i₁).card) * D.Δ ≤ 2 * (B1a.card + B1b.card) := by
  intro m₁ B1a B1b
  let M₁' := partM D i₀
  let M₂' := D.M \ M₁'
  have hAg₀_sub_M₁' : Ag i₀ ⊆ M₁' := (hAg i₀).trans (partA_subset_partM D i₀)
  have hAg₁_sub_M₂' : Ag i₁ ⊆ M₂' := by
    intro e he
    have heM₁ : e ∈ partM D i₁ := partA_subset_partM D i₁ (hAg i₁ he)
    exact Finset.mem_sdiff.mpr ⟨partM_subset D i₁ heM₁,
      fun h ↦ Finset.disjoint_left.mp (partM_disjoint D hi₀₁.symm) heM₁ h⟩
  have hAg_disj : Disjoint (Ag i₀) (Ag i₁) :=
    (partM_disjoint D hi₀₁).mono hAg₀_sub_M₁' ((hAg i₁).trans (partA_subset_partM D i₁))
  have hB1a_pw : ((Ag i₀ ∪ Ag i₁ : Finset (Sym2 V)) : Set (Sym2 V)).PairwiseDisjoint
      (missToQR D) := by
    intro e₁ he₁ e₂ he₂ hne
    have he₁A : e₁ ∈ partA D i₀ ∪ partA D i₁ := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he₁) with h | h
      · exact Finset.mem_union_left _ (hAg i₀ h)
      · exact Finset.mem_union_right _ (hAg i₁ h)
    have he₂A : e₂ ∈ partA D i₀ ∪ partA D i₁ := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he₂) with h | h
      · exact Finset.mem_union_left _ (hAg i₀ h)
      · exact Finset.mem_union_right _ (hAg i₁ h)
    exact missToQR_disjoint_of_mem_partA D he₁A he₂A hne
  have hB1b_pw : ((D.M \ (Ag i₀ ∪ Ag i₁) : Finset (Sym2 V)) : Set (Sym2 V)).PairwiseDisjoint
      (missToR D) := by
    intro e₁ he₁ e₂ he₂ hne
    exact missToR_disjoint_of_ne D (Finset.mem_sdiff.mp (Finset.mem_coe.mp he₁)).1
      (Finset.mem_sdiff.mp (Finset.mem_coe.mp he₂)).1 hne
  have hB1a_card : B1a.card =
      (∑ e ∈ Ag i₀, (missToQR D e).card) + ∑ e ∈ Ag i₁, (missToQR D e).card := by
    rw [Finset.card_biUnion hB1a_pw, Finset.sum_union hAg_disj]
  have hB1b_split : D.M \ (Ag i₀ ∪ Ag i₁) = (M₁' \ Ag i₀) ∪ (M₂' \ Ag i₁) := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union, M₂']
    constructor
    · rintro ⟨heM, hnot⟩
      by_cases heM₁ : e ∈ M₁'
      · exact Or.inl ⟨heM₁, fun h ↦ hnot (Or.inl h)⟩
      · exact Or.inr ⟨⟨heM, heM₁⟩, fun h ↦ hnot (Or.inr h)⟩
    · rintro (⟨heM₁, hnot₀⟩ | ⟨⟨heM, hnotM₁⟩, hnot₁⟩)
      · refine ⟨partM_subset D i₀ heM₁, ?_⟩
        rintro (h | h)
        · exact hnot₀ h
        · exact (Finset.mem_sdiff.mp (hAg₁_sub_M₂' h)).2 heM₁
      · refine ⟨heM, ?_⟩
        rintro (h | h)
        · exact hnotM₁ (hAg₀_sub_M₁' h)
        · exact hnot₁ h
  have hB1b_disj : Disjoint (M₁' \ Ag i₀) (M₂' \ Ag i₁) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).2 (Finset.mem_sdiff.mp h1).1
  have hB1b_card : B1b.card =
      (∑ e ∈ M₁' \ Ag i₀, (missToR D e).card) + ∑ e ∈ M₂' \ Ag i₁, (missToR D e).card := by
    rw [Finset.card_biUnion hB1b_pw, hB1b_split, Finset.sum_union hB1b_disj]
  have h2_B1a : 2 * (Ag i₀).card * (κ D i₁ - τ) + 2 * (Ag i₁).card * (κ D i₀ - τ) +
      ((Ag i₀).card + (Ag i₁).card) * D.Δ ≤ 2 * B1a.card := by
    have h0 : ∑ _e ∈ Ag i₀, (2 * (κ D i₁ - τ) + D.Δ) ≤
        ∑ e ∈ Ag i₀, 2 * (missToQR D e).card := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      have hlt := hAg_good i₀ (Finset.mem_insert_self _ _) e he
      simpa using hlt
    have h1 : ∑ _e ∈ Ag i₁, (2 * (κ D i₀ - τ) + D.Δ) ≤
        ∑ e ∈ Ag i₁, 2 * (missToQR D e).card := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      have hlt := hAg_good i₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) e he
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi₀₁.symm] at hlt
      exact hlt
    rw [Finset.sum_const, smul_eq_mul] at h0 h1
    rw [hB1a_card, mul_add, Finset.mul_sum, Finset.mul_sum]
    linarith
  have h2_B1b : 2 * (M₁' \ Ag i₀).card * (κ D i₁ - τ) +
      2 * (M₂' \ Ag i₁).card * (κ D i₀ - τ) ≤ 2 * B1b.card := by
    have h0 : ∑ _e ∈ M₁' \ Ag i₀, (κ D i₁ - τ) ≤ ∑ e ∈ M₁' \ Ag i₀, (missToR D e).card := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      have heM₁ := (Finset.mem_sdiff.mp he).1
      have hsup := hτ e (partM_subset D i₀ heM₁)
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc heM₁).elim] at hsup
      omega
    have h1 : ∑ _e ∈ M₂' \ Ag i₁, (κ D i₀ - τ) ≤ ∑ e ∈ M₂' \ Ag i₁, (missToR D e).card := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      have heM₂ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1
      have hsup := hτ e heM₂.1
      rw [ite_eq_right_iff.mpr fun hc ↦ (heM₂.2 hc).elim] at hsup
      omega
    rw [Finset.sum_const, smul_eq_mul] at h0 h1
    rw [hB1b_card]
    linarith
  have hM₂'_card : M₂'.card = kCard D - m₁ := by
    rw [kCard_def]
    exact Finset.card_sdiff_of_subset (partM_subset D i₀)
  have hsdiff₀ : (Ag i₀).card + (M₁' \ Ag i₀).card = m₁ := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hAg₀_sub_M₁']
  have hsdiff₁ : (Ag i₁).card + (M₂' \ Ag i₁).card = kCard D - m₁ := by
    rw [← hM₂'_card, add_comm, Finset.card_sdiff_add_card_eq_card hAg₁_sub_M₂']
  have h_eq : 2 * m₁ * (κ D i₁ - τ) + 2 * (kCard D - m₁) * (κ D i₀ - τ) +
        ((Ag i₀).card + (Ag i₁).card) * D.Δ =
      (2 * (Ag i₀).card * (κ D i₁ - τ) + 2 * (Ag i₁).card * (κ D i₀ - τ) +
          ((Ag i₀).card + (Ag i₁).card) * D.Δ) +
        (2 * (M₁' \ Ag i₀).card * (κ D i₁ - τ) + 2 * (M₂' \ Ag i₁).card * (κ D i₀ - τ)) := by
    rw [← hsdiff₁, ← hsdiff₀]
    ring
  calc 2 * m₁ * (κ D i₁ - τ) + 2 * (kCard D - m₁) * (κ D i₀ - τ) +
        ((Ag i₀).card + (Ag i₁).card) * D.Δ
      = _ := h_eq
    _ ≤ 2 * B1a.card + 2 * B1b.card := Nat.add_le_add h2_B1a h2_B1b
    _ = 2 * (B1a.card + B1b.card) := by ring

/-- Doubled natural-number lower bound: `G` misses at least
`(a₀ + b₀ + c₀) κ₁ + (k - a₀ - b₀ - c₀) κ₀ + (a₀ + a₁) Δ / 2` crossing edges of
`completeMultipartiteOn D.VPart` with at most one endpoint in `allQ D`. -/
theorem two_mul_card_sdiff_not_bothQ_ge {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1)) (D : PartiteMatchingPartition G r) :
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨1, by omega⟩
    let m₁ := aCount D i₀ + bCount D i₀ + cCount D i₀
    2 * m₁ * κ D i₁ + 2 * (kCard D - m₁) * κ D i₀ + (aCount D i₀ + aCount D i₁) * D.Δ ≤
      2 * (((SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset \ G.edgeFinset).filter
        (fun e ↦ ¬ ∀ v ∈ e, v ∈ allQ D)).card := by
  intro i₀ i₁ m₁
  change _ ≤ 2 * (missNotBothQ D).card
  have hm₁_eq : m₁ = (partM D i₀).card := (card_partM_eq D i₀).symm
  have hm₁_le : m₁ ≤ kCard D := by
    rw [hm₁_eq, kCard_def]
    exact Finset.card_le_card (partM_subset D i₀)
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have := congrArg Fin.val h; simp [i₀, i₁] at this
  have ha_le : aCount D i₀ + aCount D i₁ ≤ kCard D := by
    have hdisj : Disjoint (partA D i₀) (partA D i₁) :=
      (partM_disjoint D hi₀₁).mono (partA_subset_partM D i₀) (partA_subset_partM D i₁)
    rw [aCount_def, aCount_def, ← Finset.card_union_of_disjoint hdisj, kCard_def]
    exact Finset.card_le_card (Finset.union_subset
      ((partA_subset_partM D i₀).trans (partM_subset D i₀))
      ((partA_subset_partM D i₁).trans (partM_subset D i₁)))
  by_cases hobs : ∃ (i i' : Fin r) (v v' w : V), i ≠ i' ∧
      G.Adj v v' ∧ G.Adj v w ∧ G.Adj v' w ∧ ∀ j : Fin r, j ≠ i → j ≠ i' →
        κ D i₁ ≤
          4 * (G.neighborFinset v ∩ G.neighborFinset v' ∩ G.neighborFinset w ∩ partR D j).card
  · obtain ⟨i, i', v, v', w, hii', hvv', hvw, hv'w, hcommon⟩ := hobs
    have hbound := obs_triangle_common_nbrs_bound hr hcf D hii' hvv' hvw hv'w hcommon
    change 2 * kCard D * κ D i₁ + kCard D * D.Δ ≤ 2 * (missR D).card at hbound
    have hR_le : (missR D).card ≤ (missNotBothQ D).card :=
      Finset.card_le_card (missR_subset_missNotBothQ D)
    have hκ₀₁ : κ D i₀ ≤ κ D i₁ := κ_mono D (Fin.mk_le_mk.mpr (by omega))
    have h1 : 2 * m₁ * κ D i₁ + 2 * (kCard D - m₁) * κ D i₀ ≤ 2 * kCard D * κ D i₁ := by
      calc 2 * m₁ * κ D i₁ + 2 * (kCard D - m₁) * κ D i₀
          ≤ 2 * m₁ * κ D i₁ + 2 * (kCard D - m₁) * κ D i₁ :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hκ₀₁) _
        _ = 2 * (m₁ + (kCard D - m₁)) * κ D i₁ := by ring
        _ = 2 * kCard D * κ D i₁ := by rw [Nat.add_sub_cancel' hm₁_le]
    have h2 : (aCount D i₀ + aCount D i₁) * D.Δ ≤ kCard D * D.Δ :=
      Nat.mul_le_mul_right D.Δ ha_le
    omega
  · let w₀ : Sym2 V → ℕ := fun e ↦ if e ∈ partM D i₀ then κ D i₁ else κ D i₀
    let τ := D.M.sup fun e ↦ w₀ e - (missToR D e).card
    let otherIdx : Fin r → Fin r := fun i ↦ if i = i₀ then i₁ else i₀
    let Ag (i : Fin r) := (partA D i).filter fun e ↦
      2 * (κ D (otherIdx i) - τ) + D.Δ ≤ 2 * (missToQR D e).card
    let Ab (i : Fin r) := (partA D i).filter fun e ↦
      2 * (missToQR D e).card < 2 * (κ D (otherIdx i) - τ) + D.Δ
    let B1a := (Ag i₀ ∪ Ag i₁).biUnion (missToQR D)
    let B1b := (D.M \ (Ag i₀ ∪ Ag i₁)).biUnion (missToR D)
    let B2 := (missNotBothQ D).filter fun f ↦
      (∃ w ∈ allQ D \ edgeMatchingVerts D.M, w ∈ f) ∧ (∃ z ∈ allR D, z ∈ f)
    have hAg_sub : ∀ i : Fin r, Ag i ⊆ partA D i := fun _ ↦ Finset.filter_subset _ _
    have hfour_card : B1a.card + B1b.card + B2.card + (missR D).card ≤ (missNotBothQ D).card :=
      four_blocks_le_missNotBothQ D Ag hAg_sub
    have hτ_le : ∀ e ∈ D.M,
        (if e ∈ partM D i₀ then κ D i₁ else κ D i₀) - (missToR D e).card ≤ τ :=
      fun e he ↦ Finset.le_sup (f := fun x ↦ w₀ x - (missToR D x).card) he
    have hAg_good : ∀ i ∈ ({i₀, i₁} : Finset (Fin r)), ∀ e ∈ Ag i,
        2 * (κ D (if i = i₀ then i₁ else i₀) - τ) + D.Δ ≤ 2 * (missToQR D e).card :=
      fun _ _ _ he ↦ (Finset.mem_filter.mp he).2
    have hB1_total : 2 * m₁ * (κ D i₁ - τ) + 2 * (kCard D - m₁) * (κ D i₀ - τ) +
        ((Ag i₀).card + (Ag i₁).card) * D.Δ ≤ 2 * (B1a.card + B1b.card) := by
      rw [hm₁_eq]
      exact two_mul_b1a_add_b1b_ge D hi₀₁ Ag hAg_sub τ hτ_le hAg_good
    have hB2_total : ((Ab i₀).card + (Ab i₁).card) * D.Δ ≤ 2 * B2.card :=
      ab_mul_Δ_le_two_mul_b2 D hr hcf hobs
    have hB3_total : kCard D * τ ≤ (missR D).card := kCard_mul_τ_le_missR D hr hcf
    have hsplitA₀ : (Ag i₀).card + (Ab i₀).card = aCount D i₀ := by
      have h := Finset.card_filter_add_card_filter_not (s := partA D i₀)
        (fun e ↦ 2 * (κ D (otherIdx i₀) - τ) + D.Δ ≤ 2 * (missToQR D e).card)
      have hAb_eq : (partA D i₀).filter
          (fun e ↦ ¬ (2 * (κ D (otherIdx i₀) - τ) + D.Δ ≤ 2 * (missToQR D e).card)) = Ab i₀ := by
        ext e; simp [Ab]
      rw [hAb_eq] at h
      simpa [aCount_def, Ag] using h
    have hsplitA₁ : (Ag i₁).card + (Ab i₁).card = aCount D i₁ := by
      have h := Finset.card_filter_add_card_filter_not (s := partA D i₁)
        (fun e ↦ 2 * (κ D (otherIdx i₁) - τ) + D.Δ ≤ 2 * (missToQR D e).card)
      have hAb_eq : (partA D i₁).filter
          (fun e ↦ ¬ (2 * (κ D (otherIdx i₁) - τ) + D.Δ ≤ 2 * (missToQR D e).card)) = Ab i₁ := by
        ext e; simp [Ab]
      rw [hAb_eq] at h
      simpa [aCount_def, Ag] using h
    have hfour_Z : (B1a.card : ℤ) + B1b.card + B2.card + (missR D).card ≤
        (missNotBothQ D).card := by
      exact_mod_cast hfour_card
    have hB1_Z : (2 : ℤ) * m₁ * ((κ D i₁ - τ : ℕ) : ℤ) +
        2 * ((kCard D - m₁ : ℕ) : ℤ) * ((κ D i₀ - τ : ℕ) : ℤ) +
        ((Ag i₀).card + (Ag i₁).card : ℤ) * D.Δ ≤ 2 * ((B1a.card : ℤ) + B1b.card) := by
      exact_mod_cast hB1_total
    have hB2_Z : ((Ab i₀).card + (Ab i₁).card : ℤ) * D.Δ ≤ 2 * (B2.card : ℤ) := by
      exact_mod_cast hB2_total
    have hB3_Z : (kCard D : ℤ) * τ ≤ (missR D).card := by exact_mod_cast hB3_total
    have hsub1_Z : (κ D i₁ : ℤ) - τ ≤ ((κ D i₁ - τ : ℕ) : ℤ) := by omega
    have hsub0_Z : (κ D i₀ : ℤ) - τ ≤ ((κ D i₀ - τ : ℕ) : ℤ) := by omega
    have hm₁_Z : (m₁ : ℤ) + ((kCard D - m₁ : ℕ) : ℤ) = kCard D := by omega
    have hmul1_Z : (2 : ℤ) * m₁ * ((κ D i₁ : ℤ) - τ) ≤
        2 * m₁ * ((κ D i₁ - τ : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left hsub1_Z (by positivity)
    have hmul0_Z : (2 : ℤ) * ((kCard D - m₁ : ℕ) : ℤ) * ((κ D i₀ : ℤ) - τ) ≤
        2 * ((kCard D - m₁ : ℕ) : ℤ) * ((κ D i₀ - τ : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left hsub0_Z (by positivity)
    have ha₀_Z : ((Ag i₀).card : ℤ) + (Ab i₀).card = aCount D i₀ := by exact_mod_cast hsplitA₀
    have ha₁_Z : ((Ag i₁).card : ℤ) + (Ab i₁).card = aCount D i₁ := by exact_mod_cast hsplitA₁
    have h_lin1 : (2 : ℤ) * m₁ * κ D i₁ + 2 * ((kCard D - m₁ : ℕ) : ℤ) * κ D i₀ -
        2 * ((kCard D : ℤ) * τ) =
        (2 : ℤ) * m₁ * ((κ D i₁ : ℤ) - τ) +
          2 * ((kCard D - m₁ : ℕ) : ℤ) * ((κ D i₀ : ℤ) - τ) := by
      rw [← hm₁_Z]
      ring
    have h_lin2 : ((aCount D i₀ : ℤ) + aCount D i₁) * D.Δ =
        ((Ag i₀).card + (Ag i₁).card : ℤ) * D.Δ +
          ((Ab i₀).card + (Ab i₁).card : ℤ) * D.Δ := by
      rw [← ha₀_Z, ← ha₁_Z]
      ring
    have hgoal_Z : (2 : ℤ) * m₁ * κ D i₁ + 2 * ((kCard D - m₁ : ℕ) : ℤ) * κ D i₀ +
        ((aCount D i₀ : ℤ) + aCount D i₁) * D.Δ ≤ 2 * (missNotBothQ D).card := by
      linarith
    exact_mod_cast hgoal_Z

/-- Real-valued lower bound: `G` misses at least
`(a₀ + b₀ + c₀) κ₁ + (k - a₀ - b₀ - c₀) κ₀ + (a₀ + a₁) Δ / 2` crossing edges of
`completeMultipartiteOn D.VPart` with at most one endpoint in `allQ D`. -/
theorem card_sdiff_completeMultipartiteOn_not_bothQ_ge {r : ℕ} (hr : 2 ≤ r)
    (hcf : G.CliqueFree (r + 1)) (D : PartiteMatchingPartition G r) :
    let i₀ : Fin r := ⟨0, by omega⟩
    let i₁ : Fin r := ⟨1, by omega⟩
    let m₁ := aCount D i₀ + bCount D i₀ + cCount D i₀
    (m₁ : ℝ) * (κ D i₁ : ℝ) + ((kCard D : ℝ) - (m₁ : ℝ)) * (κ D i₀ : ℝ) +
        ((aCount D i₀ : ℝ) + (aCount D i₁ : ℝ)) * (D.Δ : ℝ) / 2 ≤
      ((((SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset \ G.edgeFinset).filter
        (fun e ↦ ¬ ∀ v ∈ e, v ∈ allQ D)).card : ℝ) := by
  intro i₀ i₁ m₁
  have hnat := two_mul_card_sdiff_not_bothQ_ge hr hcf D
  dsimp only at hnat
  have hm₁_le : m₁ ≤ kCard D := by
    change aCount D i₀ + bCount D i₀ + cCount D i₀ ≤ kCard D
    rw [← card_partM_eq D i₀, kCard_def]
    exact Finset.card_le_card (partM_subset D i₀)
  have hR : (2 : ℝ) * (m₁ : ℝ) * (κ D i₁ : ℝ) +
      2 * ((kCard D - m₁ : ℕ) : ℝ) * (κ D i₀ : ℝ) +
      ((aCount D i₀ : ℝ) + (aCount D i₁ : ℝ)) * (D.Δ : ℝ) ≤
      2 * ((((SimpleGraph.completeMultipartiteOn D.VPart).edgeFinset \ G.edgeFinset).filter
        (fun e ↦ ¬ ∀ v ∈ e, v ∈ allQ D)).card : ℝ) := by
    exact_mod_cast hnat
  have hcast : ((kCard D - m₁ : ℕ) : ℝ) = (kCard D : ℝ) - (m₁ : ℝ) := by
    rw [Nat.cast_sub hm₁_le]
  rw [hcast] at hR
  linarith

end MissingEdges

end Papers.arxiv_2004_10685
