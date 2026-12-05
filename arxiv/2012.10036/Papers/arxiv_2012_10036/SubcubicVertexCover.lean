module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Dey, Suman Kalyan Maity, Sourav
   Medya, Arlei Silva, "Network Robustness via Global k-cores", arXiv:2012.10036,
   https://arxiv.org/abs/2012.10036. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Complexity.Reduction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Tactic.PolyTime
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Pairing

/-!
# Subcubic Vertex Cover `NP`-Hardness (`Δ ≤ 3`)

Proves unconditionally under standard Lean axioms that `VertexCover` restricted to graphs of
maximum degree at most `3` is `NP`-hard (`subcubicVertexCover_npHard`), via polynomial-time
odd-path vertex splitting (`subcubicVertexCover`). Used as the first stage of Theorem 2
(`MaxDegreeHardness.lean`, `main.tex:493-515`).
-/

public section

namespace Papers.arxiv_2012_10036

open Finset SimpleGraph Cslib.Complexity Turing.MultiTapeTM

section SubcubicVertexCover

/-- Even vertex code `a_{u, t}` on the odd-length path replacing vertex `u`. -/
@[expose] def vcVertA (u t : ℕ) : ℕ := 2 * Nat.pair u t

/-- Odd vertex code `b_{u, t}` on the odd-length path replacing vertex `u`. -/
@[expose] def vcVertB (u t : ℕ) : ℕ := 2 * Nat.pair u t + 1

private lemma vcVertA_inj {u₁ t₁ u₂ t₂ : ℕ} (h : vcVertA u₁ t₁ = vcVertA u₂ t₂) :
    u₁ = u₂ ∧ t₁ = t₂ := by
  simp only [vcVertA] at h
  exact Nat.pair_eq_pair.mp (by omega)

private lemma vcVertB_inj {u₁ t₁ u₂ t₂ : ℕ} (h : vcVertB u₁ t₁ = vcVertB u₂ t₂) :
    u₁ = u₂ ∧ t₁ = t₂ := by
  simp only [vcVertB] at h
  exact Nat.pair_eq_pair.mp (by omega)

private lemma vcVertA_ne_B (u₁ t₁ u₂ t₂ : ℕ) : vcVertA u₁ t₁ ≠ vcVertB u₂ t₂ := by
  simp only [vcVertA, vcVertB]; omega

/-- Number of neighbors of index `u` in `G.distinctVertices` with index `< lim`. -/
def vcPortUpTo (G : Cslib.Complexity.Graph) (u lim : ℕ) : ℕ :=
  let V := G.distinctVertices
  ((List.range lim).filter fun w => G.adjBool (V.getD u 0) (V.getD w 0)).length

/-- Degree of vertex index `u` in `G.distinctVertices`. -/
def vcDeg (G : Cslib.Complexity.Graph) (u : ℕ) : ℕ :=
  vcPortUpTo G u G.distinctVertices.length

/-- Port index of neighbor `v` at vertex `u`: number of neighbors of `u` with index `< v`. -/
def vcPort (G : Cslib.Complexity.Graph) (u v : ℕ) : ℕ :=
  vcPortUpTo G u v

private lemma vcPortUpTo_eq_card (G : Cslib.Complexity.Graph) (u lim : ℕ) :
    vcPortUpTo G u lim =
      ((Finset.range lim).filter fun w =>
        G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD w 0) = true).card := by
  unfold vcPortUpTo
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext w
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
    Finset.mem_range]

private lemma vcPortUpTo_strictMono (G : Cslib.Complexity.Graph) {u v₁ v₂ : ℕ}
    (hlt : v₁ < v₂)
    (hadj : G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD v₁ 0) = true) :
    vcPortUpTo G u v₁ < vcPortUpTo G u v₂ := by
  rw [vcPortUpTo_eq_card, vcPortUpTo_eq_card]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hw1, hwa⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hw1).trans hlt), hwa⟩
  · intro heq
    have hv1_in : v₁ ∈ (Finset.range v₂).filter fun w =>
        G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD w 0) = true :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hadj⟩
    rw [← heq] at hv1_in
    exact Nat.lt_irrefl v₁ (Finset.mem_range.mp (Finset.mem_filter.mp hv1_in).1)

private lemma vcPort_lt_vcDeg (G : Cslib.Complexity.Graph) {u v : ℕ}
    (hv : v < G.distinctVertices.length)
    (hadj : G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0) = true) :
    vcPort G u v < vcDeg G u :=
  vcPortUpTo_strictMono G hv hadj

private lemma vcPort_inj (G : Cslib.Complexity.Graph) {u v₁ v₂ : ℕ}
    (h1 : G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD v₁ 0) = true)
    (h2 : G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD v₂ 0) = true)
    (heq : vcPort G u v₁ = vcPort G u v₂) : v₁ = v₂ := by
  rcases lt_trichotomy v₁ v₂ with hlt | h | hgt
  · exact absurd heq (Nat.ne_of_lt (vcPortUpTo_strictMono G hlt h1))
  · exact h
  · exact absurd heq.symm (Nat.ne_of_lt (vcPortUpTo_strictMono G hgt h2))

/-- Odd-path vertex-splitting graph with maximum degree at most `3`. -/
def subcubicGraph (G : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  let V := G.distinctVertices
  let n := V.length
  let vertsA := (List.range n).flatMap fun u =>
    (List.range (if vcDeg G u == 0 then 1 else vcDeg G u)).map fun t => vcVertA u t
  let vertsB := (List.range n).flatMap fun u =>
    (List.range (vcDeg G u - 1)).map fun t => vcVertB u t
  let edgesP1 := (List.range n).flatMap fun u =>
    (List.range (vcDeg G u - 1)).map fun t => (vcVertA u t, vcVertB u t)
  let edgesP2 := (List.range n).flatMap fun u =>
    (List.range (vcDeg G u - 1)).map fun t => (vcVertB u t, vcVertA u (t + 1))
  let edgesCross := (List.range n).flatMap fun u =>
    ((List.range n).filter fun v =>
      decide (u < v) && G.adjBool (V.getD u 0) (V.getD v 0)).map fun v =>
        (vcVertA u (vcPort G u v), vcVertA v (vcPort G v u))
  ⟨vertsA ++ vertsB, edgesP1 ++ edgesP2 ++ edgesCross⟩

/-- Odd-path shift `∑_{u < n} (d(u) - 1)` equals the number of odd path vertices `vertsB`. -/
def subcubicShift (G : Cslib.Complexity.Graph) : ℕ :=
  ((List.range G.distinctVertices.length).flatMap fun u => List.range (vcDeg G u - 1)).length

/-- Fixed subcubic NO instance of `VertexCover` (`maxDegree = 0 ≤ 3`). -/
@[expose] def fixedNoVC : VertexCoverInstance := ⟨⟨[], []⟩, 1⟩

/-- Polynomial-time reduction from `VertexCover` to subcubic `VertexCover` (`Δ ≤ 3`). -/
def subcubicVertexCover (x : VertexCoverInstance) : VertexCoverInstance :=
  if x.graph.distinctVertices.length < x.k then
    fixedNoVC
  else
    ⟨subcubicGraph x.graph, x.k + subcubicShift x.graph⟩

private lemma max_one_eq_ite (d : ℕ) :
    (if (d == 0) = true then 1 else d) = max 1 d := by
  cases d <;> simp

private lemma sum_map_range_eq (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ u ∈ Finset.range n, f u := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma mem_verts_subcubic_iff (G : Cslib.Complexity.Graph) (w : ℕ) :
    w ∈ (subcubicGraph G).vertices ↔
      (∃ u < G.distinctVertices.length, ∃ t < max 1 (vcDeg G u), w = vcVertA u t) ∨
      (∃ u < G.distinctVertices.length, ∃ t < vcDeg G u - 1, w = vcVertB u t) := by
  simp only [subcubicGraph, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    max_one_eq_ite]
  constructor
  · rintro (⟨u, hu, t, ht, rfl⟩ | ⟨u, hu, t, ht, rfl⟩)
    · exact Or.inl ⟨u, hu, t, ht, rfl⟩
    · exact Or.inr ⟨u, hu, t, ht, rfl⟩
  · rintro (⟨u, hu, t, ht, rfl⟩ | ⟨u, hu, t, ht, rfl⟩)
    · exact Or.inl ⟨u, hu, t, ht, rfl⟩
    · exact Or.inr ⟨u, hu, t, ht, rfl⟩

private lemma vcVertA_mem_subcubic (G : Cslib.Complexity.Graph) {u t : ℕ}
    (hu : u < G.distinctVertices.length) (ht : t < max 1 (vcDeg G u)) :
    vcVertA u t ∈ (subcubicGraph G).vertices :=
  (mem_verts_subcubic_iff G _).mpr (Or.inl ⟨u, hu, t, ht, rfl⟩)

private lemma vcVertB_mem_subcubic (G : Cslib.Complexity.Graph) {u t : ℕ}
    (hu : u < G.distinctVertices.length) (ht : t < vcDeg G u - 1) :
    vcVertB u t ∈ (subcubicGraph G).vertices :=
  (mem_verts_subcubic_iff G _).mpr (Or.inr ⟨u, hu, t, ht, rfl⟩)

private lemma mem_edges_subcubic_iff (G : Cslib.Complexity.Graph) (e : ℕ × ℕ) :
    e ∈ (subcubicGraph G).edges ↔
      (∃ u < G.distinctVertices.length, ∃ t < vcDeg G u - 1,
        e = (vcVertA u t, vcVertB u t)) ∨
      (∃ u < G.distinctVertices.length, ∃ t < vcDeg G u - 1,
        e = (vcVertB u t, vcVertA u (t + 1))) ∨
      (∃ u < G.distinctVertices.length, ∃ v < G.distinctVertices.length,
        u < v ∧ G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0) = true ∧
          e = (vcVertA u (vcPort G u v), vcVertA v (vcPort G v u))) := by
  simp only [subcubicGraph, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((⟨u, hu, t, ht, rfl⟩ | ⟨u, hu, t, ht, rfl⟩) | ⟨u, hu, v, ⟨hv, huv, hadj⟩, rfl⟩)
    · exact Or.inl ⟨u, hu, t, ht, rfl⟩
    · exact Or.inr (Or.inl ⟨u, hu, t, ht, rfl⟩)
    · exact Or.inr (Or.inr ⟨u, hu, v, hv, huv, hadj, rfl⟩)
  · rintro (⟨u, hu, t, ht, rfl⟩ | ⟨u, hu, t, ht, rfl⟩ | ⟨u, hu, v, hv, huv, hadj, rfl⟩)
    · exact Or.inl (Or.inl ⟨u, hu, t, ht, rfl⟩)
    · exact Or.inl (Or.inr ⟨u, hu, t, ht, rfl⟩)
    · exact Or.inr ⟨u, hu, v, ⟨hv, huv, hadj⟩, rfl⟩

private lemma subcubic_not_adj_B_B (G : Cslib.Complexity.Graph) {u₁ t₁ u₂ t₂ : ℕ} :
    ¬ (subcubicGraph G).toSimpleGraph.Adj (vcVertB u₁ t₁) (vcVertB u₂ t₂) := by
  rw [Graph.toSimpleGraph_adj, mem_edges_subcubic_iff, mem_edges_subcubic_iff]
  rintro ⟨_, h | h⟩
  · rcases h with ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, heq⟩ <;>
      simp only [Prod.mk.injEq] at heq
    · exact absurd heq.1.symm (vcVertA_ne_B _ _ _ _)
    · exact absurd heq.2.symm (vcVertA_ne_B _ _ _ _)
    · exact absurd heq.1.symm (vcVertA_ne_B _ _ _ _)
  · rcases h with ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, heq⟩ <;>
      simp only [Prod.mk.injEq] at heq
    · exact absurd heq.1.symm (vcVertA_ne_B _ _ _ _)
    · exact absurd heq.2.symm (vcVertA_ne_B _ _ _ _)
    · exact absurd heq.1.symm (vcVertA_ne_B _ _ _ _)

private lemma subcubic_adj_A_B_iff (G : Cslib.Complexity.Graph) {u t u' s : ℕ} :
    (subcubicGraph G).toSimpleGraph.Adj (vcVertA u t) (vcVertB u' s) ↔
      u = u' ∧ u < G.distinctVertices.length ∧ s < vcDeg G u - 1 ∧ (t = s ∨ t = s + 1) := by
  rw [Graph.toSimpleGraph_adj, mem_edges_subcubic_iff, mem_edges_subcubic_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨u₀, hu₀, s₀, hs₀, heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, heq⟩ <;>
        simp only [Prod.mk.injEq] at heq
      · obtain ⟨rfl, rfl⟩ := vcVertA_inj heq.1
        obtain ⟨rfl, rfl⟩ := vcVertB_inj heq.2
        exact ⟨rfl, hu₀, hs₀, Or.inl rfl⟩
      · exact absurd heq.1 (vcVertA_ne_B _ _ _ _)
      · exact absurd heq.2.symm (vcVertA_ne_B _ _ _ _)
    · rcases h with ⟨_, _, _, _, heq⟩ | ⟨u₀, hu₀, s₀, hs₀, heq⟩ | ⟨_, _, _, _, _, _, heq⟩ <;>
        simp only [Prod.mk.injEq] at heq
      · exact absurd heq.1.symm (vcVertA_ne_B _ _ _ _)
      · obtain ⟨rfl, rfl⟩ := vcVertB_inj heq.1
        obtain ⟨rfl, rfl⟩ := vcVertA_inj heq.2
        exact ⟨rfl, hu₀, hs₀, Or.inr rfl⟩
      · exact absurd heq.1.symm (vcVertA_ne_B _ _ _ _)
  · rintro ⟨rfl, hu, hs, rfl | rfl⟩
    · exact ⟨vcVertA_ne_B _ _ _ _, Or.inl (Or.inl ⟨u, hu, t, hs, rfl⟩)⟩
    · exact ⟨vcVertA_ne_B _ _ _ _, Or.inr (Or.inr (Or.inl ⟨u, hu, s, hs, rfl⟩))⟩

private lemma subcubic_adj_A_A_iff (G : Cslib.Complexity.Graph) {u t v s : ℕ} :
    (subcubicGraph G).toSimpleGraph.Adj (vcVertA u t) (vcVertA v s) ↔
      u < G.distinctVertices.length ∧ v < G.distinctVertices.length ∧ u ≠ v ∧
        G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0) = true ∧
        t = vcPort G u v ∧ s = vcPort G v u := by
  rw [Graph.toSimpleGraph_adj, mem_edges_subcubic_iff, mem_edges_subcubic_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨a, ha, b, hb, hab, hadj, heq⟩ <;>
        simp only [Prod.mk.injEq] at heq
      · exact absurd heq.2 (vcVertA_ne_B _ _ _ _)
      · exact absurd heq.1 (vcVertA_ne_B _ _ _ _)
      · obtain ⟨rfl, rfl⟩ := vcVertA_inj heq.1
        obtain ⟨rfl, rfl⟩ := vcVertA_inj heq.2
        exact ⟨ha, hb, Nat.ne_of_lt hab, hadj, rfl, rfl⟩
    · rcases h with ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ | ⟨a, ha, b, hb, hab, hadj, heq⟩ <;>
        simp only [Prod.mk.injEq] at heq
      · exact absurd heq.2 (vcVertA_ne_B _ _ _ _)
      · exact absurd heq.1 (vcVertA_ne_B _ _ _ _)
      · obtain ⟨rfl, rfl⟩ := vcVertA_inj heq.1
        obtain ⟨rfl, rfl⟩ := vcVertA_inj heq.2
        have hsymm : G.adjBool (G.distinctVertices.getD u 0) (G.distinctVertices.getD v 0) = true :=
          (Graph.adjBool_eq_true_iff G _ _).mpr ((Graph.adjBool_eq_true_iff G _ _).mp hadj).symm
        exact ⟨hb, ha, (Nat.ne_of_lt hab).symm, hsymm, rfl, rfl⟩
  · rintro ⟨hu, hv, huv, hadj, rfl, rfl⟩
    have hne : vcVertA u (vcPort G u v) ≠ vcVertA v (vcPort G v u) :=
      fun heq => huv (vcVertA_inj heq).1
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · exact Or.inl (Or.inr (Or.inr ⟨u, hu, v, hv, hlt, hadj, rfl⟩))
    · have hsymm : G.adjBool (G.distinctVertices.getD v 0) (G.distinctVertices.getD u 0) = true :=
        (Graph.adjBool_eq_true_iff G _ _).mpr ((Graph.adjBool_eq_true_iff G _ _).mp hadj).symm
      exact Or.inr (Or.inr (Or.inr ⟨v, hv, u, hu, hgt, hsymm, rfl⟩))

private lemma subcubicGraph_maxDegree_le_three (G : Cslib.Complexity.Graph) :
    (subcubicGraph G).induced.maxDegree ≤ 3 := by
  refine (subcubicGraph G).induced.maxDegree_le_of_forall_degree_le 3 fun x => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases (mem_verts_subcubic_iff G x.1).mp x.2 with ⟨u, hu, t, _, hx⟩ | ⟨u, hu, s, _, hx⟩
  · let nB := ((subcubicGraph G).induced.neighborFinset x).filter fun y =>
      ∃ s' < vcDeg G u - 1, y.1 = vcVertB u s'
    let nA := ((subcubicGraph G).induced.neighborFinset x).filter fun y =>
      ∃ v < G.distinctVertices.length, ∃ s' < max 1 (vcDeg G v), y.1 = vcVertA v s'
    have hsub : (subcubicGraph G).induced.neighborFinset x ⊆ nB ∪ nA := by
      intro y hy
      have hadj : (subcubicGraph G).toSimpleGraph.Adj x.1 y.1 :=
        Graph.induced_adj.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)
      rw [hx] at hadj
      rw [Finset.mem_union]
      rcases (mem_verts_subcubic_iff G y.1).mp y.2 with ⟨v, hv, s', hs', hy'⟩ | ⟨u', _, s', _, hy'⟩
      · exact Or.inr (Finset.mem_filter.mpr ⟨hy, v, hv, s', hs', hy'⟩)
      · rw [hy', subcubic_adj_A_B_iff] at hadj
        rcases hadj with ⟨rfl, -, hs'', _⟩
        exact Or.inl (Finset.mem_filter.mpr ⟨hy, s', hs'', hy'⟩)
    have hB_le : nB.card ≤ 2 := by
      let cand : Finset ℕ := {t, t - 1}
      have hcand_le : cand.card ≤ 2 := Finset.card_le_two
      refine (Finset.card_le_card_of_injOn (fun y : {w // w ∈ (subcubicGraph G).vertices} =>
          (Nat.unpair (y.1 / 2)).2) ?_ ?_).trans hcand_le
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hny, s', _, hy'⟩
        have hadj : (subcubicGraph G).toSimpleGraph.Adj (vcVertA u t) (vcVertB u s') := by
          rw [← hx, ← hy']
          exact Graph.induced_adj.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hny)
        rcases (subcubic_adj_A_B_iff G).mp hadj with ⟨-, -, -, hts | hts⟩
        · have hval : (Nat.unpair (y.1 / 2)).2 = s' := by
            rw [hy', vcVertB, show (2 * Nat.pair u s' + 1) / 2 = Nat.pair u s' by omega,
              Nat.unpair_pair]
          dsimp only
          rw [hval, ← hts]
          exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
        · have hval : (Nat.unpair (y.1 / 2)).2 = s' := by
            rw [hy', vcVertB, show (2 * Nat.pair u s' + 1) / 2 = Nat.pair u s' by omega,
              Nat.unpair_pair]
          dsimp only
          rw [hval, show s' = t - 1 by omega]
          exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · intro y₁ hy₁ y₂ hy₂ hEq
        rcases (Finset.mem_filter.mp hy₁).2 with ⟨s₁, _, h1⟩
        rcases (Finset.mem_filter.mp hy₂).2 with ⟨s₂, _, h2⟩
        have hv1 : (Nat.unpair (y₁.1 / 2)).2 = s₁ := by
          rw [h1, vcVertB, show (2 * Nat.pair u s₁ + 1) / 2 = Nat.pair u s₁ by omega,
            Nat.unpair_pair]
        have hv2 : (Nat.unpair (y₂.1 / 2)).2 = s₂ := by
          rw [h2, vcVertB, show (2 * Nat.pair u s₂ + 1) / 2 = Nat.pair u s₂ by omega,
            Nat.unpair_pair]
        dsimp only at hEq
        rw [hv1, hv2] at hEq
        exact Subtype.ext (by rw [h1, h2, hEq])
    have hA_le : nA.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_
      rcases Finset.mem_filter.mp hy₁ with ⟨hn1, v₁, _, s₁, _, h1⟩
      rcases Finset.mem_filter.mp hy₂ with ⟨hn2, v₂, _, s₂, _, h2⟩
      have hadj1 : (subcubicGraph G).toSimpleGraph.Adj (vcVertA u t) (vcVertA v₁ s₁) := by
        rw [← hx, ← h1]
        exact Graph.induced_adj.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hn1)
      have hadj2 : (subcubicGraph G).toSimpleGraph.Adj (vcVertA u t) (vcVertA v₂ s₂) := by
        rw [← hx, ← h2]
        exact Graph.induced_adj.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hn2)
      rcases (subcubic_adj_A_A_iff G).mp hadj1 with ⟨-, -, -, ha1, ht1, hs1⟩
      rcases (subcubic_adj_A_A_iff G).mp hadj2 with ⟨-, -, -, ha2, ht2, hs2⟩
      have hv_eq : v₁ = v₂ := vcPort_inj G ha1 ha2 (ht1.symm.trans ht2)
      subst hv_eq
      exact Subtype.ext (by rw [h1, h2, hs1, hs2])
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le nB nA)
    omega
  · have hsub : (subcubicGraph G).induced.neighborFinset x ⊆
        {⟨vcVertA u s, vcVertA_mem_subcubic G hu (by omega)⟩,
         ⟨vcVertA u (s + 1), vcVertA_mem_subcubic G hu (by omega)⟩} := by
      intro y hy
      have hadj : (subcubicGraph G).toSimpleGraph.Adj x.1 y.1 :=
        Graph.induced_adj.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)
      rw [hx] at hadj
      rcases (mem_verts_subcubic_iff G y.1).mp y.2 with ⟨u', _, t', _, hy'⟩ | ⟨_, _, _, _, hy'⟩
      · rw [hy'] at hadj
        rcases (subcubic_adj_A_B_iff G).mp hadj.symm with ⟨rfl, -, -, rfl | rfl⟩
        · have hy'' : y = ⟨vcVertA u' t', vcVertA_mem_subcubic G hu (by omega)⟩ := Subtype.ext hy'
          rw [hy'']; exact Finset.mem_insert_self _ _
        · have hy'' : y = ⟨vcVertA u' (s + 1), vcVertA_mem_subcubic G hu (by omega)⟩ :=
            Subtype.ext hy'
          rw [hy'']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · rw [hy'] at hadj; exact absurd hadj (subcubic_not_adj_B_B G)
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by omega))

/-- Every instance produced by `subcubicVertexCover` has maximum degree at most `3`. -/
theorem subcubicVertexCover_maxDegree_le_three (x : VertexCoverInstance) :
    (subcubicVertexCover x).graph.induced.maxDegree ≤ 3 := by
  by_cases h : x.graph.distinctVertices.length < x.k
  · have heq : subcubicVertexCover x = fixedNoVC := by unfold subcubicVertexCover; simp [h]
    rw [heq]
    refine fixedNoVC.graph.induced.maxDegree_le_of_forall_degree_le 3 fun v => ?_
    exact absurd v.2 (by simp [fixedNoVC])
  · have heq : subcubicVertexCover x = ⟨subcubicGraph x.graph, x.k + subcubicShift x.graph⟩ := by
      unfold subcubicVertexCover; simp [h]
    rw [heq]
    exact subcubicGraph_maxDegree_le_three x.graph

private lemma subcubicShift_eq_sum (G : Cslib.Complexity.Graph) :
    subcubicShift G = ∑ u ∈ Finset.range G.distinctVertices.length, (vcDeg G u - 1) := by
  unfold subcubicShift
  rw [List.length_flatMap]
  simp only [List.length_range]
  exact sum_map_range_eq _ _

private lemma card_verts_subcubic (G : Cslib.Complexity.Graph) :
    (subcubicGraph G).vertices.toFinset.card =
      G.distinctVertices.length + 2 * subcubicShift G := by
  have hndA : ((List.range G.distinctVertices.length).flatMap fun u =>
      (List.range (if vcDeg G u == 0 then 1 else vcDeg G u)).map fun t => vcVertA u t).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => List.nodup_range.map (fun _ _ h => (vcVertA_inj h).2), ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun u₁ _ u₂ _ hne => ?_
    intro w hw1 hw2
    rcases List.mem_map.mp hw1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hw2 with ⟨_, _, heq⟩
    exact hne (vcVertA_inj heq).1.symm
  have hndB : ((List.range G.distinctVertices.length).flatMap fun u =>
      (List.range (vcDeg G u - 1)).map fun t => vcVertB u t).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => List.nodup_range.map (fun _ _ h => (vcVertB_inj h).2), ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun u₁ _ u₂ _ hne => ?_
    intro w hw1 hw2
    rcases List.mem_map.mp hw1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hw2 with ⟨_, _, heq⟩
    exact hne (vcVertB_inj heq).1.symm
  have hnd : (subcubicGraph G).vertices.Nodup := by
    dsimp only [subcubicGraph]
    rw [List.nodup_append]
    refine ⟨hndA, hndB, fun a ha b hb => ?_⟩
    simp only [List.mem_flatMap, List.mem_map] at ha hb
    rcases ha with ⟨_, _, _, _, rfl⟩
    rcases hb with ⟨_, _, _, _, rfl⟩
    exact vcVertA_ne_B _ _ _ _
  rw [List.toFinset_card_of_nodup hnd]
  dsimp only [subcubicGraph]
  rw [List.length_append, List.length_flatMap, List.length_flatMap]
  simp only [List.length_map, List.length_range, max_one_eq_ite]
  have hsumA : ((List.range G.distinctVertices.length).map fun u => max 1 (vcDeg G u)).sum =
      G.distinctVertices.length + subcubicShift G := by
    rw [subcubicShift_eq_sum, sum_map_range_eq]
    have hpt : ∀ u, max 1 (vcDeg G u) = 1 + (vcDeg G u - 1) := fun u => by omega
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hsumB : ((List.range G.distinctVertices.length).map fun u => vcDeg G u - 1).sum =
      subcubicShift G := by
    rw [subcubicShift_eq_sum, sum_map_range_eq]
  omega

/-- Lower bound for a single odd-length path `a_0 - b_0 - a_1 - ... - b_{L-1} - a_L`:
any cover of its edges uses at least `L` vertices, and at least `L + 1` if it contains `a_t`. -/
private lemma oddPath_cover_lower_bound {L : ℕ} {a b : ℕ → ℕ} {S : Finset ℕ}
    (ha_inj : ∀ i j, a i = a j → i = j) (hb_inj : ∀ i j, b i = b j → i = j)
    (hab_ne : ∀ i j, a i ≠ b j)
    (hcov1 : ∀ s < L, a s ∈ S ∨ b s ∈ S)
    (hcov2 : ∀ s < L, b s ∈ S ∨ a (s + 1) ∈ S) :
    let block := ((Finset.range (L + 1)).image a) ∪ ((Finset.range L).image b)
    L ≤ (S ∩ block).card ∧
      ((∃ t < L + 1, a t ∈ S) → L + 1 ≤ (S ∩ block).card) := by
  intro block
  have hbase : L ≤ (S ∩ block).card := by
    let f : ℕ → ℕ := fun s => if a s ∈ S then a s else b s
    have hcard := Finset.card_le_card_of_injOn f (s := Finset.range L) (t := S ∩ block)
      (fun s hs => by
        have hsL := Finset.mem_range.mp hs
        dsimp only [f]
        by_cases ha : a s ∈ S
        · simp only [ha, ↓reduceIte]
          exact Finset.mem_inter.mpr ⟨ha, Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (by omega), rfl⟩)⟩
        · simp only [ha, ↓reduceIte]
          have hb := (hcov1 s hsL).resolve_left ha
          exact Finset.mem_inter.mpr ⟨hb, Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨s, hs, rfl⟩)⟩)
      (fun s₁ _ s₂ _ heq => by
        dsimp only [f] at heq
        split_ifs at heq
        · exact ha_inj _ _ heq
        · exact absurd heq (hab_ne _ _)
        · exact absurd heq.symm (hab_ne _ _)
        · exact hb_inj _ _ heq)
    rwa [Finset.card_range] at hcard
  refine ⟨hbase, fun ⟨t₀, ht₀, hat₀⟩ => ?_⟩
  let g : ℕ → ℕ := fun s =>
    if s < t₀ then (if a s ∈ S then a s else b s)
    else if s = t₀ then a t₀
    else (if b (s - 1) ∈ S then b (s - 1) else a s)
  have hcard := Finset.card_le_card_of_injOn g (s := Finset.range (L + 1)) (t := S ∩ block)
    (fun s hs => by
      have hsL := Finset.mem_range.mp hs
      dsimp only [g]
      by_cases hlt : s < t₀
      · simp only [hlt, ↓reduceIte]
        by_cases ha : a s ∈ S
        · simp only [ha, ↓reduceIte]
          exact Finset.mem_inter.mpr ⟨ha, Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨s, hs, rfl⟩)⟩
        · simp only [ha, ↓reduceIte]
          have hbs := (hcov1 s (by omega)).resolve_left ha
          exact Finset.mem_inter.mpr ⟨hbs, Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (by omega), rfl⟩)⟩
      · simp only [hlt, ↓reduceIte]
        by_cases heq : s = t₀
        · simp only [heq, ↓reduceIte]
          exact Finset.mem_inter.mpr ⟨hat₀, Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨t₀, Finset.mem_range.mpr ht₀, rfl⟩)⟩
        · simp only [heq, ↓reduceIte]
          by_cases hb : b (s - 1) ∈ S
          · simp only [hb, ↓reduceIte]
            exact Finset.mem_inter.mpr ⟨hb, Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨s - 1, Finset.mem_range.mpr (by omega), rfl⟩)⟩
          · simp only [hb, ↓reduceIte]
            have has := (hcov2 (s - 1) (by omega)).resolve_left hb
            rw [Nat.sub_add_cancel (by omega)] at has
            exact Finset.mem_inter.mpr ⟨has, Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨s, hs, rfl⟩)⟩)
    (fun s₁ _ s₂ _ hEq => by
      dsimp only [g] at hEq
      split_ifs at hEq with h1lt h1a h2lt h2a h2eq h2b h2lt' h2a' h2eq' h2b' h1eq h2lt'' h2a''
        h2eq'' h2b'' h1b h2lt3 h2a3 h2eq3 h2b3 h2lt4 h2a4 h2eq4 h2b4
      all_goals
        first
        | exact ha_inj _ _ hEq
        | exact hb_inj _ _ hEq
        | exact absurd hEq (hab_ne _ _)
        | exact absurd hEq.symm (hab_ne _ _)
        | (have := ha_inj _ _ hEq; omega)
        | (have := hb_inj _ _ hEq; omega))
  rwa [Finset.card_range] at hcard

/-- Exact correctness of `subcubicVertexCover`. -/
theorem subcubicVertexCover_mem_iff (x : VertexCoverInstance) :
    x ∈ VertexCover ↔ subcubicVertexCover x ∈ VertexCover := by
  classical
  unfold subcubicVertexCover
  set V := x.graph.distinctVertices
  set n := V.length
  have hncard : x.graph.vertices.toFinset.card = n := x.graph.length_distinctVertices.symm
  rw [mem_VertexCover_iff_exists_card_le, hncard]
  by_cases hnk : n < x.k
  · simp only [hnk, ↓reduceIte, not_le.mpr hnk, false_and, false_iff,
      mem_VertexCover_iff_exists_card_le, fixedNoVC]
    simp
  · simp only [hnk, ↓reduceIte, Nat.le_of_not_lt hnk, true_and, mem_VertexCover_iff_exists_card_le,
      card_verts_subcubic]
    have hkle : x.k + subcubicShift x.graph ≤
        x.graph.distinctVertices.length + 2 * subcubicShift x.graph := by
      change x.k + subcubicShift x.graph ≤ n + 2 * subcubicShift x.graph
      omega
    simp only [hkle, true_and]
    constructor
    · rintro ⟨S, -, hcov, hScard⟩
      let S' : Finset ℕ := (Finset.range n).biUnion fun u =>
        if V.getD u 0 ∈ S then (Finset.range (max 1 (vcDeg x.graph u))).image (vcVertA u)
        else (Finset.range (vcDeg x.graph u - 1)).image (vcVertB u)
      refine ⟨S', fun w hw => ?_, fun w₁ hw₁ w₂ hw₂ hadj => ?_, ?_⟩
      · obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw
        have hu' := Finset.mem_range.mp hu
        split_ifs at hwu
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hwu
          exact vcVertA_mem_subcubic x.graph hu' (Finset.mem_range.mp ht)
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hwu
          exact vcVertB_mem_subcubic x.graph hu' (Finset.mem_range.mp ht)
      · rcases (mem_verts_subcubic_iff x.graph w₁).mp hw₁ with
          ⟨u₁, hu₁, t₁, ht₁, rfl⟩ | ⟨u₁, hu₁, s₁, hs₁, rfl⟩ <;>
        rcases (mem_verts_subcubic_iff x.graph w₂).mp hw₂ with
          ⟨u₂, hu₂, t₂, ht₂, rfl⟩ | ⟨u₂, hu₂, s₂, hs₂, rfl⟩
        · rcases (subcubic_adj_A_A_iff x.graph).mp hadj with ⟨-, -, -, hadj', rfl, rfl⟩
          have hV1 : V.getD u₁ 0 ∈ x.graph.vertices :=
            Graph.mem_distinctVertices.mp
              (by rw [List.getD_eq_getElem _ _ hu₁]; exact List.getElem_mem hu₁)
          have hV2 : V.getD u₂ 0 ∈ x.graph.vertices :=
            Graph.mem_distinctVertices.mp
              (by rw [List.getD_eq_getElem _ _ hu₂]; exact List.getElem_mem hu₂)
          rcases hcov _ hV1 _ hV2 ((Graph.adjBool_eq_true_iff x.graph _ _).mp hadj') with h1 | h2
          · refine Or.inl (Finset.mem_biUnion.mpr ⟨u₁, Finset.mem_range.mpr hu₁, ?_⟩)
            simp only [h1, ↓reduceIte, Finset.mem_image, Finset.mem_range]
            exact ⟨vcPort x.graph u₁ u₂, ht₁, rfl⟩
          · refine Or.inr (Finset.mem_biUnion.mpr ⟨u₂, Finset.mem_range.mpr hu₂, ?_⟩)
            simp only [h2, ↓reduceIte, Finset.mem_image, Finset.mem_range]
            exact ⟨vcPort x.graph u₂ u₁, ht₂, rfl⟩
        · rcases (subcubic_adj_A_B_iff x.graph).mp hadj with ⟨rfl, -, hs, _⟩
          by_cases h1 : V.getD u₁ 0 ∈ S
          · refine Or.inl (Finset.mem_biUnion.mpr ⟨u₁, Finset.mem_range.mpr hu₁, ?_⟩)
            simp only [h1, ↓reduceIte, Finset.mem_image, Finset.mem_range]
            exact ⟨t₁, ht₁, rfl⟩
          · refine Or.inr (Finset.mem_biUnion.mpr ⟨u₁, Finset.mem_range.mpr hu₁, ?_⟩)
            simp only [h1, ↓reduceIte, Finset.mem_image, Finset.mem_range]
            exact ⟨s₂, hs, rfl⟩
        · rcases (subcubic_adj_A_B_iff x.graph).mp hadj.symm with ⟨rfl, -, hs, _⟩
          by_cases h1 : V.getD u₂ 0 ∈ S
          · refine Or.inr (Finset.mem_biUnion.mpr ⟨u₂, Finset.mem_range.mpr hu₂, ?_⟩)
            simp only [h1, ↓reduceIte, Finset.mem_image, Finset.mem_range]
            exact ⟨t₂, ht₂, rfl⟩
          · refine Or.inl (Finset.mem_biUnion.mpr ⟨u₂, Finset.mem_range.mpr hu₂, ?_⟩)
            simp only [h1, ↓reduceIte, Finset.mem_image, Finset.mem_range]
            exact ⟨s₁, hs, rfl⟩
        · exact absurd hadj (subcubic_not_adj_B_B x.graph)
      · have hle : S'.card ≤ ∑ u ∈ Finset.range n,
            ((vcDeg x.graph u - 1) + if V.getD u 0 ∈ S then 1 else 0) := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ => ?_)
          split_ifs
          · refine Finset.card_image_le.trans ?_; rw [Finset.card_range]; omega
          · refine Finset.card_image_le.trans ?_; rw [Finset.card_range]; omega
        rw [Finset.sum_add_distrib, ← subcubicShift_eq_sum] at hle
        have hS_cnt : (∑ u ∈ Finset.range n, if V.getD u 0 ∈ S then 1 else 0) ≤ S.card := by
          rw [Finset.sum_boole, Nat.cast_id]
          refine Finset.card_le_card_of_injOn (fun u => V.getD u 0)
            (fun u hu => (Finset.mem_filter.mp hu).2) fun a ha b hb hab => ?_
          have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
          have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
          dsimp only at hab
          rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at hab
          exact (List.Nodup.getElem_inj_iff x.graph.nodup_distinctVertices).mp hab
        omega
    · rintro ⟨S', -, hcov', hS'card⟩
      let Aset : Finset ℕ := (Finset.range n).filter fun u =>
        ∃ t < max 1 (vcDeg x.graph u), vcVertA u t ∈ S'
      let block : ℕ → Finset ℕ := fun u =>
        ((Finset.range (max 1 (vcDeg x.graph u))).image (vcVertA u)) ∪
        ((Finset.range (vcDeg x.graph u - 1)).image (vcVertB u))
      have hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint fun u => S' ∩ block u := by
        intro u₁ _ u₂ _ hne
        change Disjoint (S' ∩ block u₁) (S' ∩ block u₂)
        rw [Finset.disjoint_left]
        intro w h1 h2
        rcases Finset.mem_union.mp (Finset.mem_inter.mp h1).2 with h1a | h1b <;>
        rcases Finset.mem_union.mp (Finset.mem_inter.mp h2).2 with h2a | h2b
        · obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h1a
          obtain ⟨_, -, heq⟩ := Finset.mem_image.mp h2a
          exact hne (vcVertA_inj heq).1.symm
        · obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h1a
          obtain ⟨_, -, heq⟩ := Finset.mem_image.mp h2b
          exact (vcVertA_ne_B _ _ _ _).symm heq
        · obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h1b
          obtain ⟨_, -, heq⟩ := Finset.mem_image.mp h2a
          exact vcVertA_ne_B _ _ _ _ heq
        · obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h1b
          obtain ⟨_, -, heq⟩ := Finset.mem_image.mp h2b
          exact hne (vcVertB_inj heq).1.symm
      have hsum_le : (∑ u ∈ Finset.range n, (S' ∩ block u).card) ≤ S'.card := by
        rw [← Finset.card_biUnion hdisj]
        refine Finset.card_le_card fun w hw => ?_
        obtain ⟨_, -, hwu⟩ := Finset.mem_biUnion.mp hw
        exact (Finset.mem_inter.mp hwu).1
      have hterm : ∀ u ∈ Finset.range n,
          (vcDeg x.graph u - 1) + (if u ∈ Aset then 1 else 0) ≤ (S' ∩ block u).card := by
        intro u hu
        have hu' := Finset.mem_range.mp hu
        have hmax : max 1 (vcDeg x.graph u) = (vcDeg x.graph u - 1) + 1 := by omega
        have hlb := oddPath_cover_lower_bound (L := vcDeg x.graph u - 1)
          (a := vcVertA u) (b := vcVertB u) (S := S')
          (fun _ _ h => (vcVertA_inj h).2) (fun _ _ h => (vcVertB_inj h).2)
          (fun _ _ => vcVertA_ne_B _ _ _ _)
          (fun s hs => hcov' _ (vcVertA_mem_subcubic x.graph hu' (by omega))
            _ (vcVertB_mem_subcubic x.graph hu' hs)
            ((subcubic_adj_A_B_iff x.graph).mpr ⟨rfl, hu', hs, Or.inl rfl⟩))
          (fun s hs => (hcov' _ (vcVertA_mem_subcubic x.graph hu' (by omega))
            _ (vcVertB_mem_subcubic x.graph hu' hs)
            ((subcubic_adj_A_B_iff x.graph).mpr ⟨rfl, hu', hs, Or.inr rfl⟩)).symm)
        have hbeq : block u = ((Finset.range ((vcDeg x.graph u - 1) + 1)).image (vcVertA u)) ∪
            ((Finset.range (vcDeg x.graph u - 1)).image (vcVertB u)) := by
          simp only [block, hmax]
        rw [hbeq]
        split_ifs with huA
        · rcases (Finset.mem_filter.mp huA).2 with ⟨t, ht, hat⟩
          exact hlb.2 ⟨t, hmax ▸ ht, hat⟩
        · simpa using hlb.1
      have hA_le : Aset.card ≤ x.k := by
        have htot := (Finset.sum_le_sum hterm).trans (hsum_le.trans hS'card)
        rw [Finset.sum_add_distrib, ← subcubicShift_eq_sum] at htot
        have hA_sum : (∑ u ∈ Finset.range n, if u ∈ Aset then 1 else 0) = Aset.card := by
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext u
          simp only [Finset.mem_filter, Aset, and_iff_right_iff_imp]
          exact fun h => h.1
        omega
      let S : Finset ℕ := Aset.image fun u => V.getD u 0
      refine ⟨S, fun v hv => ?_, fun u hu v hv hadj => ?_, Finset.card_image_le.trans hA_le⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        exact Graph.mem_distinctVertices.mp
          (by rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi')
      · obtain ⟨i, hi, hVi⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.mpr hu)
        obtain ⟨j, hj, hVj⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.mpr hv)
        have hij : i ≠ j := fun h => hadj.ne (by subst h; exact hVi.symm.trans hVj)
        have hVi' : V.getD i 0 = u := by rw [List.getD_eq_getElem _ _ hi, hVi]
        have hVj' : V.getD j 0 = v := by rw [List.getD_eq_getElem _ _ hj, hVj]
        have hadjBool : x.graph.adjBool (V.getD i 0) (V.getD j 0) = true :=
          (Graph.adjBool_eq_true_iff x.graph _ _).mpr (by rw [hVi', hVj']; exact hadj)
        have hsymmBool : x.graph.adjBool (V.getD j 0) (V.getD i 0) = true :=
          (Graph.adjBool_eq_true_iff x.graph _ _).mpr (by rw [hVi', hVj']; exact hadj.symm)
        have hpi : vcPort x.graph i j < max 1 (vcDeg x.graph i) :=
          lt_of_lt_of_le (vcPort_lt_vcDeg x.graph hj hadjBool) (le_max_right _ _)
        have hpj : vcPort x.graph j i < max 1 (vcDeg x.graph j) :=
          lt_of_lt_of_le (vcPort_lt_vcDeg x.graph hi hsymmBool) (le_max_right _ _)
        rcases hcov' _ (vcVertA_mem_subcubic x.graph hi hpi)
            _ (vcVertA_mem_subcubic x.graph hj hpj)
            ((subcubic_adj_A_A_iff x.graph).mpr ⟨hi, hj, hij, hadjBool, rfl, rfl⟩) with h1 | h2
        · exact Or.inl (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, _, hpi, h1⟩, hVi'⟩)
        · exact Or.inr (Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, _, hpj, h2⟩, hVj'⟩)

private lemma computableInPolyTime_vcVertA :
    ComputableInPolyTime (fun p : ℕ × ℕ => vcVertA p.1 p.2) (encPair encUnary encUnary) encNat := by
  unfold vcVertA
  have h1 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.fst encUnary encUnary)
  have h2 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd encUnary encUnary)
  exact ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.binary_pair.comp' (h1.prod h2))

private lemma computableInPolyTime_vcVertB :
    ComputableInPolyTime (fun p : ℕ × ℕ => vcVertB p.1 p.2) (encPair encUnary encUnary) encNat := by
  unfold vcVertB
  have h1 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.fst encUnary encUnary)
  have h2 := ComputableInPolyTime.unary_to_binary.comp' (ComputableInPolyTime.snd encUnary encUnary)
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.binary_pair.comp' (h1.prod h2)))
    (ComputableInPolyTime.const 1)

private lemma computableInPolyTime_vcPortUpTo :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => vcPortUpTo p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) encUnary) encUnary := by
  unfold vcPortUpTo
  refine (ComputableInPolyTime.length_list encUnary).comp' ?_
  refine ComputableInPolyTime.filterWithInput
    (ComputableInPolyTime.range.comp' (ComputableInPolyTime.snd _ _)) ?_
  have hG : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ => q.1.1.1)
      (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encGraph :=
    (ComputableInPolyTime.fst encGraph encUnary).comp'
      ((ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary).comp'
        (ComputableInPolyTime.fst (encPair (encPair encGraph encUnary) encUnary) encUnary))
  have hV := Graph.computableInPolyTime_distinctVertices.comp' hG
  have hu : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ => q.1.1.2)
      (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd encGraph encUnary).comp'
      ((ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary).comp'
        (ComputableInPolyTime.fst (encPair (encPair encGraph encUnary) encUnary) encUnary))
  have hw : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ => q.2)
      (encPair (encPair (encPair encGraph encUnary) encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hVu := ComputableInPolyTime.listGetDWithInput hV hu 0
  have hVw := ComputableInPolyTime.listGetDWithInput hV hw 0
  exact Graph.computableInPolyTime_adjBool.comp' ((hG.prod hVu).prod hVw)

private lemma computableInPolyTime_vcDeg :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => vcDeg p.1 p.2)
      (encPair encGraph encUnary) encUnary := by
  have hn : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p.1.distinctVertices.length)
      (encPair encGraph encUnary) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp'
      (Graph.computableInPolyTime_distinctVertices.comp'
        (ComputableInPolyTime.fst encGraph encUnary))
  have hid : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => p)
      (encPair encGraph encUnary) (encPair encGraph encUnary) :=
    ComputableInPolyTime.id'
  exact (computableInPolyTime_vcPortUpTo.comp' (hid.prod hn)).of_enc_eq fun _ => rfl

private lemma computableInPolyTime_vcPort :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => vcPort p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) encUnary) encUnary :=
  computableInPolyTime_vcPortUpTo

private lemma computableInPolyTime_subcubicGraph :
    ComputableInPolyTime subcubicGraph encGraph encGraph := by
  have hV := Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp' hV
  have hrng := ComputableInPolyTime.range.comp' hn
  have hvA : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => (List.range G.distinctVertices.length).flatMap fun u =>
        (List.range (if vcDeg G u == 0 then 1 else vcDeg G u)).map fun t => vcVertA u t)
      encGraph (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hrng ?_
    have hd := computableInPolyTime_vcDeg
    have hmax := ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq hd (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const 1) hd
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hmax) ?_
    exact computableInPolyTime_vcVertA.comp'
      (((ComputableInPolyTime.snd encGraph encUnary).comp'
        (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary)).prod
        (ComputableInPolyTime.snd (encPair encGraph encUnary) encUnary))
  have hvB : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => (List.range G.distinctVertices.length).flatMap fun u =>
        (List.range (vcDeg G u - 1)).map fun t => vcVertB u t)
      encGraph (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hrng ?_
    have hd1 := ComputableInPolyTime.unary_sub' computableInPolyTime_vcDeg
      (ComputableInPolyTime.const 1)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hd1) ?_
    exact computableInPolyTime_vcVertB.comp'
      (((ComputableInPolyTime.snd encGraph encUnary).comp'
        (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary)).prod
        (ComputableInPolyTime.snd (encPair encGraph encUnary) encUnary))
  have heP1 : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => (List.range G.distinctVertices.length).flatMap fun u =>
        (List.range (vcDeg G u - 1)).map fun t => (vcVertA u t, vcVertB u t))
      encGraph (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrng ?_
    have hd1 := ComputableInPolyTime.unary_sub' computableInPolyTime_vcDeg
      (ComputableInPolyTime.const 1)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hd1) ?_
    have hut := ((ComputableInPolyTime.snd encGraph encUnary).comp'
      (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary)).prod
      (ComputableInPolyTime.snd (encPair encGraph encUnary) encUnary)
    exact (computableInPolyTime_vcVertA.comp' hut).prod (computableInPolyTime_vcVertB.comp' hut)
  have heP2 : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => (List.range G.distinctVertices.length).flatMap fun u =>
        (List.range (vcDeg G u - 1)).map fun t => (vcVertB u t, vcVertA u (t + 1)))
      encGraph (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrng ?_
    have hd1 := ComputableInPolyTime.unary_sub' computableInPolyTime_vcDeg
      (ComputableInPolyTime.const 1)
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hd1) ?_
    have hu := (ComputableInPolyTime.snd encGraph encUnary).comp'
      (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary)
    have ht := ComputableInPolyTime.snd (encPair encGraph encUnary) encUnary
    have ht1 := ComputableInPolyTime.unary_add' ht (ComputableInPolyTime.const 1)
    exact (computableInPolyTime_vcVertB.comp' (hu.prod ht)).prod
      (computableInPolyTime_vcVertA.comp' (hu.prod ht1))
  have heCross : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => (List.range G.distinctVertices.length).flatMap fun u =>
        ((List.range G.distinctVertices.length).filter fun v =>
          decide (u < v) && G.adjBool (G.distinctVertices.getD u 0)
            (G.distinctVertices.getD v 0)).map fun v =>
          (vcVertA u (vcPort G u v), vcVertA v (vcPort G v u)))
      encGraph (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput hrng ?_
    have hfilt : ComputableInPolyTime
        (fun p : Cslib.Complexity.Graph × ℕ =>
          (List.range p.1.distinctVertices.length).filter fun v =>
            decide (p.2 < v) && p.1.adjBool (p.1.distinctVertices.getD p.2 0)
              (p.1.distinctVertices.getD v 0))
        (encPair encGraph encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (hrng.comp' (ComputableInPolyTime.fst encGraph encUnary)) ?_
      have hG := (ComputableInPolyTime.fst encGraph encUnary).comp'
        (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary)
      have hV' := hV.comp' hG
      have hu := (ComputableInPolyTime.snd encGraph encUnary).comp'
        (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary)
      have hv := ComputableInPolyTime.snd (encPair encGraph encUnary) encUnary
      have hVu := ComputableInPolyTime.listGetDWithInput hV' hu 0
      have hVv := ComputableInPolyTime.listGetDWithInput hV' hv 0
      exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_lt' hu hv)
        (Graph.computableInPolyTime_adjBool.comp' ((hG.prod hVu).prod hVv))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have hG := (ComputableInPolyTime.fst encGraph encUnary).comp'
      (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary)
    have hu := (ComputableInPolyTime.snd encGraph encUnary).comp'
      (ComputableInPolyTime.fst (encPair encGraph encUnary) encUnary)
    have hv := ComputableInPolyTime.snd (encPair encGraph encUnary) encUnary
    have hpuv := computableInPolyTime_vcPort.comp' ((hG.prod hu).prod hv)
    have hpvu := computableInPolyTime_vcPort.comp' ((hG.prod hv).prod hu)
    exact (computableInPolyTime_vcVertA.comp' (hu.prod hpuv)).prod
      (computableInPolyTime_vcVertA.comp' (hv.prod hpvu))
  have hres := encGraph_mk_polyTime (ComputableInPolyTime.listAppend' hvA hvB)
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' heP1 heP2) heCross)
  exact hres.of_enc_eq fun _ => rfl

private lemma computableInPolyTime_subcubicShift :
    ComputableInPolyTime subcubicShift encGraph encUnary := by
  have hn : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.length)
      encGraph encUnary :=
    (ComputableInPolyTime.length_list encNat).comp' Graph.computableInPolyTime_distinctVertices
  have h1 : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        ((List.range G.distinctVertices.length).flatMap fun u => List.range (vcDeg G u - 1)).length)
      encGraph encUnary := by
    refine (ComputableInPolyTime.length_list encUnary).comp' ?_
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hn) ?_
    exact ComputableInPolyTime.range.comp'
      (ComputableInPolyTime.unary_sub' computableInPolyTime_vcDeg (ComputableInPolyTime.const 1))
  exact h1.of_enc_eq fun _ => rfl

/-- `subcubicVertexCover` is computable in polynomial time. -/
theorem computableInPolyTime_subcubicVertexCover :
    ComputableInPolyTime subcubicVertexCover encVertexCoverInstance encVertexCoverInstance := by
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph)
      encVertexCoverInstance encGraph :=
    encVertexCoverInstance_graph_polyTime ComputableInPolyTime.id'
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat :=
    encVertexCoverInstance_k_polyTime ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp'
      (Graph.computableInPolyTime_distinctVertices.comp' hG)
  have hnk := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp' hn) hk
  have hshift := computableInPolyTime_subcubicShift.comp' hG
  have hmain := encVertexCoverInstance_mk_polyTime
    (computableInPolyTime_subcubicGraph.comp' hG)
    (ComputableInPolyTime.binary_add' hk (ComputableInPolyTime.unary_to_binary.comp' hshift))
  exact (ComputableInPolyTime.ite' hnk (ComputableInPolyTime.const fixedNoVC) hmain).of_enc_eq
    fun x => by simp only [subcubicVertexCover, decide_eq_true_eq]

/-- `VertexCover` restricted to graphs of maximum degree at most `3` is `NP`-hard. -/
theorem subcubicVertexCover_npHard :
    NPHard encVertexCoverInstance (VertexCover ∩ {x | x.graph.induced.maxDegree ≤ 3}) :=
  VertexCover_npHard.trans ⟨subcubicVertexCover, computableInPolyTime_subcubicVertexCover,
    fun x => by
      rw [Set.mem_inter_iff, Set.mem_ofPred_eq, ← subcubicVertexCover_mem_iff x]
      exact ⟨fun h => ⟨h, subcubicVertexCover_maxDegree_le_three x⟩, fun h => h.1⟩⟩

end SubcubicVertexCover

end Papers.arxiv_2012_10036
