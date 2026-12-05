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
public import Papers.arxiv_2012_10036.Defs
public import Papers.arxiv_2012_10036.SetCoverGadget

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Pairing

/-!
# Theorem 2 Max-Degree-6 Gadget (`arXiv:2012.10036`)

Constructs the Theorem 2 reduction `vcToMaxDegTMCV` (`main.tex:495-515`) from subcubic
`VertexCover` (`Δ ≤ 3`) to `TMCV` on graphs with maximum degree `Δ ≤ 6`, proving exact
maximum-degree bound (`vcToMaxDegTMCV_maxDegree_le_six`) and membership equivalence
(`vcToMaxDegTMCV_mem_iff`).
-/

public section

namespace Papers.arxiv_2012_10036

open Finset SimpleGraph Cslib.Complexity

section MaxDegreeGadget

/-- Sorted list of undirected edges `(a, b)` (`a < b < |V|`) of `G.distinctVertices`. -/
@[expose] def undirectedEdges (G : Cslib.Complexity.Graph) : List (ℕ × ℕ) :=
  let V := G.distinctVertices
  let m := V.length
  (List.range m).flatMap fun a =>
    ((List.range m).filter fun b =>
      decide (a < b) && G.adjBool (V.getD a 0) (V.getD b 0)).map fun b => (a, b)

private lemma mem_undirectedEdges_iff (G : Cslib.Complexity.Graph) (p : ℕ × ℕ) :
    p ∈ undirectedEdges G ↔
      p.1 < G.distinctVertices.length ∧ p.2 < G.distinctVertices.length ∧ p.1 < p.2 ∧
        G.adjBool (G.distinctVertices.getD p.1 0) (G.distinctVertices.getD p.2 0) = true := by
  simp only [undirectedEdges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hab, hadj⟩, hEq⟩
    cases hEq; exact ⟨ha, hb, hab, hadj⟩
  · rintro ⟨ha, hb, hab, hadj⟩
    exact ⟨p.1, ha, p.2, ⟨hb, hab, hadj⟩, rfl⟩

private lemma nodup_undirectedEdges (G : Cslib.Complexity.Graph) : (undirectedEdges G).Nodup := by
  unfold undirectedEdges
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => (List.nodup_range.filter _).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun a₁ _ a₂ _ hne => ?_
  intro e he1 he2
  rcases List.mem_map.mp he1 with ⟨_, _, rfl⟩
  rcases List.mem_map.mp he2 with ⟨_, _, hEq⟩
  exact hne (Prod.mk.inj hEq).1.symm

/-- Theorem 2 gadget graph (`main.tex:501-514`): `m` `K_4`-cliques `P_i`, `n` edge pairs
`Q_{j, 0} - Q_{j, 1}`, and `n` `K_4`-anchor cliques `R_j`, with `Δ ≤ 6` whenever `Δ(H) ≤ 3`. -/
@[expose] def maxDegGadgetGraph (H : Cslib.Complexity.Graph) : Cslib.Complexity.Graph :=
  let m := H.distinctVertices.length
  let E := undirectedEdges H
  let n := E.length
  let vertsP := (List.range m).flatMap fun i => (List.range 4).map fun t => scVertP i t
  let vertsQ := (List.range n).flatMap fun j => (List.range 2).map fun s => scVertQ j s
  let vertsR := (List.range n).flatMap fun j => (List.range 4).map fun t => scVertR j t
  let edgesP := (List.range m).flatMap fun i =>
    (List.range 4).flatMap fun s =>
      (List.range 4).flatMap fun t => if s < t then [(scVertP i s, scVertP i t)] else []
  let edgesR := (List.range n).flatMap fun j =>
    (List.range 4).flatMap fun s =>
      (List.range 4).flatMap fun t => if s < t then [(scVertR j s, scVertR j t)] else []
  let edgesQ := (List.range n).flatMap fun j =>
    let e := E.getD j (0, 0)
    [(scVertQ j 0, scVertQ j 1), (scVertQ j 0, scVertP e.1 0), (scVertQ j 1, scVertP e.2 0),
     (scVertQ j 0, scVertR j 0), (scVertQ j 1, scVertR j 0)]
  ⟨vertsP ++ vertsQ ++ vertsR, edgesP ++ edgesR ++ edgesQ⟩

/-- Main Theorem 2 TMCV decision instance for a `VertexCover` instance `(H, r)`. -/
@[expose] def maxDegGadget (H : Cslib.Complexity.Graph) (r : ℕ) : TMCVDecisionInstance :=
  let m := H.distinctVertices.length
  let n := (undirectedEdges H).length
  ⟨⟨maxDegGadgetGraph H, (List.range m).map fun i => scVertP i 0, r⟩, 3 * r + 2 * n⟩

/-- Complete polynomial-time reduction from `VertexCover` (on subcubic graphs) to `TMCV`. -/
@[expose] def vcToMaxDegTMCV (x : VertexCoverInstance) : TMCVDecisionInstance :=
  let m := x.graph.distinctVertices.length
  let n := (undirectedEdges x.graph).length
  if m < x.k then
    fixedNoTMCV 3
  else if n == 0 then
    fixedYesTMCV 3
  else
    maxDegGadget x.graph x.k

private lemma scVertP_inj' {i₁ t₁ i₂ t₂ : ℕ} (h : scVertP i₁ t₁ = scVertP i₂ t₂) :
    i₁ = i₂ ∧ t₁ = t₂ := scVertP_inj h

private lemma scVertQ_inj' {j₁ s₁ j₂ s₂ : ℕ} (h : scVertQ j₁ s₁ = scVertQ j₂ s₂) :
    j₁ = j₂ ∧ s₁ = s₂ := scVertQ_inj h

private lemma scVertR_inj' {j₁ t₁ j₂ t₂ : ℕ} (h : scVertR j₁ t₁ = scVertR j₂ t₂) :
    j₁ = j₂ ∧ t₁ = t₂ := scVertR_inj h

private lemma scVertP_ne_Q' (i t j s : ℕ) : scVertP i t ≠ scVertQ j s := scVertP_ne_Q i t j s

private lemma scVertP_ne_R' (i t j s : ℕ) : scVertP i t ≠ scVertR j s := scVertP_ne_R i t j s

private lemma scVertQ_ne_R' (j s j' t : ℕ) : scVertQ j s ≠ scVertR j' t := scVertQ_ne_R j s j' t

private lemma mem_verts_md_iff (H : Cslib.Complexity.Graph) (w : ℕ) :
    w ∈ (maxDegGadgetGraph H).vertices ↔
      (∃ i < H.distinctVertices.length, ∃ t < 4, w = scVertP i t) ∨
      (∃ j < (undirectedEdges H).length, ∃ s < 2, w = scVertQ j s) ∨
      (∃ j < (undirectedEdges H).length, ∃ t < 4, w = scVertR j t) := by
  simp only [maxDegGadgetGraph, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ((⟨i, hi, t, ht, rfl⟩ | ⟨j, hj, s, hs, rfl⟩) | ⟨j, hj, t, ht, rfl⟩)
    · exact Or.inl ⟨i, hi, t, ht, rfl⟩
    · exact Or.inr (Or.inl ⟨j, hj, s, hs, rfl⟩)
    · exact Or.inr (Or.inr ⟨j, hj, t, ht, rfl⟩)
  · rintro (⟨i, hi, t, ht, rfl⟩ | ⟨j, hj, s, hs, rfl⟩ | ⟨j, hj, t, ht, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, hi, t, ht, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, hj, s, hs, rfl⟩)
    · exact Or.inr ⟨j, hj, t, ht, rfl⟩

private lemma mdVertP_mem (H : Cslib.Complexity.Graph) {i t : ℕ}
    (hi : i < H.distinctVertices.length) (ht : t < 4) :
    scVertP i t ∈ (maxDegGadgetGraph H).vertices :=
  (mem_verts_md_iff H _).mpr (Or.inl ⟨i, hi, t, ht, rfl⟩)

private lemma mdVertQ_mem (H : Cslib.Complexity.Graph) {j s : ℕ}
    (hj : j < (undirectedEdges H).length) (hs : s < 2) :
    scVertQ j s ∈ (maxDegGadgetGraph H).vertices :=
  (mem_verts_md_iff H _).mpr (Or.inr (Or.inl ⟨j, hj, s, hs, rfl⟩))

private lemma mdVertR_mem (H : Cslib.Complexity.Graph) {j t : ℕ}
    (hj : j < (undirectedEdges H).length) (ht : t < 4) :
    scVertR j t ∈ (maxDegGadgetGraph H).vertices :=
  (mem_verts_md_iff H _).mpr (Or.inr (Or.inr ⟨j, hj, t, ht, rfl⟩))

private lemma mem_edges_md_iff (H : Cslib.Complexity.Graph) (e : ℕ × ℕ) :
    e ∈ (maxDegGadgetGraph H).edges ↔
      (∃ i < H.distinctVertices.length, ∃ s < 4, ∃ t < 4, s < t ∧
        e = (scVertP i s, scVertP i t)) ∨
      (∃ j < (undirectedEdges H).length, ∃ s < 4, ∃ t < 4, s < t ∧
        e = (scVertR j s, scVertR j t)) ∨
      (∃ j < (undirectedEdges H).length,
        let p := (undirectedEdges H).getD j (0, 0)
        e = (scVertQ j 0, scVertQ j 1) ∨ e = (scVertQ j 0, scVertP p.1 0) ∨
        e = (scVertQ j 1, scVertP p.2 0) ∨ e = (scVertQ j 0, scVertR j 0) ∨
        e = (scVertQ j 1, scVertR j 0)) := by
  simp only [maxDegGadgetGraph, List.mem_append, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ((⟨i, hi, s, hs, t, ht, h⟩ | ⟨j, hj, s, hs, t, ht, h⟩) | ⟨j, hj, h⟩)
    · split_ifs at h with hst
      · simp only [List.mem_singleton] at h; exact Or.inl ⟨i, hi, s, hs, t, ht, hst, h⟩
      · simp at h
    · split_ifs at h with hst
      · simp only [List.mem_singleton] at h; exact Or.inr (Or.inl ⟨j, hj, s, hs, t, ht, hst, h⟩)
      · simp at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact Or.inr (Or.inr ⟨j, hj, h⟩)
  · rintro (⟨i, hi, s, hs, t, ht, hst, rfl⟩ | ⟨j, hj, s, hs, t, ht, hst, rfl⟩ | ⟨j, hj, h⟩)
    · exact Or.inl (Or.inl ⟨i, hi, s, hs, t, ht, by simp [hst]⟩)
    · exact Or.inl (Or.inr ⟨j, hj, s, hs, t, ht, by simp [hst]⟩)
    · exact Or.inr ⟨j, hj, by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h⟩

private lemma md_adj_P_P {H : Cslib.Complexity.Graph} {i₁ t₁ i₂ t₂ : ℕ}
    (h1 : scVertP i₁ t₁ ∈ (maxDegGadgetGraph H).vertices)
    (h2 : scVertP i₂ t₂ ∈ (maxDegGadgetGraph H).vertices) :
    (maxDegGadgetGraph H).induced.Adj ⟨scVertP i₁ t₁, h1⟩ ⟨scVertP i₂ t₂, h2⟩ ↔
      i₁ = i₂ ∧ t₁ ≠ t₂ := by
  have h1' : i₁ < H.distinctVertices.length ∧ t₁ < 4 := by
    rcases (mem_verts_md_iff H _).mp h1 with ⟨i, hi, t, ht, heq⟩ | ⟨_, _, _, _, heq⟩ |
        ⟨_, _, _, _, heq⟩
    · obtain ⟨rfl, rfl⟩ := scVertP_inj' heq; exact ⟨hi, ht⟩
    · exact absurd heq (scVertP_ne_Q' _ _ _ _)
    · exact absurd heq (scVertP_ne_R' _ _ _ _)
  have h2' : i₂ < H.distinctVertices.length ∧ t₂ < 4 := by
    rcases (mem_verts_md_iff H _).mp h2 with ⟨i, hi, t, ht, heq⟩ | ⟨_, _, _, _, heq⟩ |
        ⟨_, _, _, _, heq⟩
    · obtain ⟨rfl, rfl⟩ := scVertP_inj' heq; exact ⟨hi, ht⟩
    · exact absurd heq (scVertP_ne_Q' _ _ _ _)
    · exact absurd heq (scVertP_ne_R' _ _ _ _)
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj, mem_edges_md_iff, mem_edges_md_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨_, _, _, _, _, _, hst, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, hq⟩
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := scVertP_inj' heq.1; obtain ⟨rfl, rfl⟩ := scVertP_inj' heq.2
        exact ⟨rfl, Nat.ne_of_lt hst⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_R' _ _ _ _)
      · rcases hq with heq | heq | heq | heq | heq <;>
          (simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_Q' _ _ _ _))
    · rcases h with ⟨_, _, _, _, _, _, hst, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, hq⟩
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := scVertP_inj' heq.1; obtain ⟨rfl, rfl⟩ := scVertP_inj' heq.2
        exact ⟨rfl, (Nat.ne_of_lt hst).symm⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_R' _ _ _ _)
      · rcases hq with heq | heq | heq | heq | heq <;>
          (simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_Q' _ _ _ _))
  · rintro ⟨rfl, hne⟩
    refine ⟨fun h => hne (scVertP_inj' h).2, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (Or.inl ⟨i₁, h1'.1, t₁, h1'.2, t₂, h2'.2, hlt, rfl⟩)
    · exact Or.inr (Or.inl ⟨i₁, h1'.1, t₂, h2'.2, t₁, h1'.2, hgt, rfl⟩)

private lemma md_adj_R_R {H : Cslib.Complexity.Graph} {j₁ t₁ j₂ t₂ : ℕ}
    (h1 : scVertR j₁ t₁ ∈ (maxDegGadgetGraph H).vertices)
    (h2 : scVertR j₂ t₂ ∈ (maxDegGadgetGraph H).vertices) :
    (maxDegGadgetGraph H).induced.Adj ⟨scVertR j₁ t₁, h1⟩ ⟨scVertR j₂ t₂, h2⟩ ↔
      j₁ = j₂ ∧ t₁ ≠ t₂ := by
  have h1' : j₁ < (undirectedEdges H).length ∧ t₁ < 4 := by
    rcases (mem_verts_md_iff H _).mp h1 with ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ |
        ⟨j, hj, t, ht, heq⟩
    · exact absurd heq.symm (scVertP_ne_R' _ _ _ _)
    · exact absurd heq.symm (scVertQ_ne_R' _ _ _ _)
    · obtain ⟨rfl, rfl⟩ := scVertR_inj' heq; exact ⟨hj, ht⟩
  have h2' : j₂ < (undirectedEdges H).length ∧ t₂ < 4 := by
    rcases (mem_verts_md_iff H _).mp h2 with ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩ |
        ⟨j, hj, t, ht, heq⟩
    · exact absurd heq.symm (scVertP_ne_R' _ _ _ _)
    · exact absurd heq.symm (scVertQ_ne_R' _ _ _ _)
    · obtain ⟨rfl, rfl⟩ := scVertR_inj' heq; exact ⟨hj, ht⟩
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj, mem_edges_md_iff, mem_edges_md_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, hst, heq⟩ | ⟨_, _, hq⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertP_ne_R' _ _ _ _)
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := scVertR_inj' heq.1; obtain ⟨rfl, rfl⟩ := scVertR_inj' heq.2
        exact ⟨rfl, Nat.ne_of_lt hst⟩
      · rcases hq with heq | heq | heq | heq | heq <;>
          (simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertQ_ne_R' _ _ _ _))
    · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, hst, heq⟩ | ⟨_, _, hq⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertP_ne_R' _ _ _ _)
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := scVertR_inj' heq.1; obtain ⟨rfl, rfl⟩ := scVertR_inj' heq.2
        exact ⟨rfl, (Nat.ne_of_lt hst).symm⟩
      · rcases hq with heq | heq | heq | heq | heq <;>
          (simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertQ_ne_R' _ _ _ _))
  · rintro ⟨rfl, hne⟩
    refine ⟨fun h => hne (scVertR_inj' h).2, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (Or.inr (Or.inl ⟨j₁, h1'.1, t₁, h1'.2, t₂, h2'.2, hlt, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨j₁, h1'.1, t₂, h2'.2, t₁, h1'.2, hgt, rfl⟩))

private lemma md_not_adj_P_R {H : Cslib.Complexity.Graph} {i t j s : ℕ}
    (h1 : scVertP i t ∈ (maxDegGadgetGraph H).vertices)
    (h2 : scVertR j s ∈ (maxDegGadgetGraph H).vertices) :
    ¬ (maxDegGadgetGraph H).induced.Adj ⟨scVertP i t, h1⟩ ⟨scVertR j s, h2⟩ := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj, mem_edges_md_iff, mem_edges_md_iff]
  rintro ⟨_, h | h⟩
  · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, hq⟩
    · simp only [Prod.mk.injEq] at heq; exact absurd heq.2.symm (scVertP_ne_R' _ _ _ _)
    · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_R' _ _ _ _)
    · rcases hq with heq | heq | heq | heq | heq <;>
        (simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_Q' _ _ _ _))
  · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, hq⟩
    · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertP_ne_R' _ _ _ _)
    · simp only [Prod.mk.injEq] at heq; exact absurd heq.2 (scVertP_ne_R' _ _ _ _)
    · rcases hq with heq | heq | heq | heq | heq <;>
        (simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertQ_ne_R' _ _ _ _))

private lemma md_adj_Q_Q {H : Cslib.Complexity.Graph} {j₁ s₁ j₂ s₂ : ℕ}
    (h1 : scVertQ j₁ s₁ ∈ (maxDegGadgetGraph H).vertices)
    (h2 : scVertQ j₂ s₂ ∈ (maxDegGadgetGraph H).vertices) :
    (maxDegGadgetGraph H).induced.Adj ⟨scVertQ j₁ s₁, h1⟩ ⟨scVertQ j₂ s₂, h2⟩ ↔
      j₁ = j₂ ∧ ((s₁ = 0 ∧ s₂ = 1) ∨ (s₁ = 1 ∧ s₂ = 0)) := by
  have h1' : j₁ < (undirectedEdges H).length := by
    rcases (mem_verts_md_iff H _).mp h1 with ⟨_, _, _, _, heq⟩ | ⟨j, hj, _, _, heq⟩ |
        ⟨_, _, _, _, heq⟩
    · exact absurd heq.symm (scVertP_ne_Q' _ _ _ _)
    · obtain ⟨rfl, _⟩ := scVertQ_inj' heq; exact hj
    · exact absurd heq (scVertQ_ne_R' _ _ _ _)
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj, mem_edges_md_iff, mem_edges_md_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, hq⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertP_ne_Q' _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertQ_ne_R' _ _ _ _)
      · rcases hq with heq | heq | heq | heq | heq <;> simp only [Prod.mk.injEq] at heq
        · obtain ⟨rfl, rfl⟩ := scVertQ_inj' heq.1; obtain ⟨rfl, rfl⟩ := scVertQ_inj' heq.2
          exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        · exact absurd heq.2.symm (scVertP_ne_Q' _ _ _ _)
        · exact absurd heq.2.symm (scVertP_ne_Q' _ _ _ _)
        · exact absurd heq.2 (scVertQ_ne_R' _ _ _ _)
        · exact absurd heq.2 (scVertQ_ne_R' _ _ _ _)
    · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, hq⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertP_ne_Q' _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertQ_ne_R' _ _ _ _)
      · rcases hq with heq | heq | heq | heq | heq <;> simp only [Prod.mk.injEq] at heq
        · obtain ⟨rfl, rfl⟩ := scVertQ_inj' heq.1; obtain ⟨rfl, rfl⟩ := scVertQ_inj' heq.2
          exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
        · exact absurd heq.2.symm (scVertP_ne_Q' _ _ _ _)
        · exact absurd heq.2.symm (scVertP_ne_Q' _ _ _ _)
        · exact absurd heq.2 (scVertQ_ne_R' _ _ _ _)
        · exact absurd heq.2 (scVertQ_ne_R' _ _ _ _)
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨fun h => by have := (scVertQ_inj' h).2; omega,
        Or.inl (Or.inr (Or.inr ⟨j₁, h1', Or.inl rfl⟩))⟩
    · exact ⟨fun h => by have := (scVertQ_inj' h).2; omega,
        Or.inr (Or.inr (Or.inr ⟨j₁, h1', Or.inl rfl⟩))⟩

private lemma md_adj_Q_P {H : Cslib.Complexity.Graph} {j s i t : ℕ}
    (h1 : scVertQ j s ∈ (maxDegGadgetGraph H).vertices)
    (h2 : scVertP i t ∈ (maxDegGadgetGraph H).vertices) :
    (maxDegGadgetGraph H).induced.Adj ⟨scVertQ j s, h1⟩ ⟨scVertP i t, h2⟩ ↔
      t = 0 ∧ ((s = 0 ∧ i = ((undirectedEdges H).getD j (0, 0)).1) ∨
        (s = 1 ∧ i = ((undirectedEdges H).getD j (0, 0)).2)) := by
  have h1' : j < (undirectedEdges H).length := by
    rcases (mem_verts_md_iff H _).mp h1 with ⟨_, _, _, _, heq⟩ | ⟨j', hj', _, _, heq⟩ |
        ⟨_, _, _, _, heq⟩
    · exact absurd heq.symm (scVertP_ne_Q' _ _ _ _)
    · obtain ⟨rfl, _⟩ := scVertQ_inj' heq; exact hj'
    · exact absurd heq (scVertQ_ne_R' _ _ _ _)
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj, mem_edges_md_iff, mem_edges_md_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, hq⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertP_ne_Q' _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertQ_ne_R' _ _ _ _)
      · rcases hq with heq | heq | heq | heq | heq <;> simp only [Prod.mk.injEq] at heq
        · exact absurd heq.2 (scVertP_ne_Q' _ _ _ _)
        · obtain ⟨rfl, rfl⟩ := scVertQ_inj' heq.1; obtain ⟨rfl, rfl⟩ := scVertP_inj' heq.2
          exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
        · obtain ⟨rfl, rfl⟩ := scVertQ_inj' heq.1; obtain ⟨rfl, rfl⟩ := scVertP_inj' heq.2
          exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
        · exact absurd heq.2 (scVertP_ne_R' _ _ _ _)
        · exact absurd heq.2 (scVertP_ne_R' _ _ _ _)
    · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, hq⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.2.symm (scVertP_ne_Q' _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_R' _ _ _ _)
      · rcases hq with heq | heq | heq | heq | heq <;>
          (simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_Q' _ _ _ _))
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨(scVertP_ne_Q' _ _ _ _).symm,
        Or.inl (Or.inr (Or.inr ⟨j, h1', Or.inr (Or.inl rfl)⟩))⟩
    · exact ⟨(scVertP_ne_Q' _ _ _ _).symm,
        Or.inl (Or.inr (Or.inr ⟨j, h1', Or.inr (Or.inr (Or.inl rfl))⟩))⟩

private lemma md_adj_Q_R {H : Cslib.Complexity.Graph} {j s j' t : ℕ}
    (h1 : scVertQ j s ∈ (maxDegGadgetGraph H).vertices)
    (h2 : scVertR j' t ∈ (maxDegGadgetGraph H).vertices) :
    (maxDegGadgetGraph H).induced.Adj ⟨scVertQ j s, h1⟩ ⟨scVertR j' t, h2⟩ ↔
      j' = j ∧ t = 0 ∧ (s = 0 ∨ s = 1) := by
  have h1' : j < (undirectedEdges H).length := by
    rcases (mem_verts_md_iff H _).mp h1 with ⟨_, _, _, _, heq⟩ | ⟨j'', hj'', _, _, heq⟩ |
        ⟨_, _, _, _, heq⟩
    · exact absurd heq.symm (scVertP_ne_Q' _ _ _ _)
    · obtain ⟨rfl, _⟩ := scVertQ_inj' heq; exact hj''
    · exact absurd heq (scVertQ_ne_R' _ _ _ _)
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj, mem_edges_md_iff, mem_edges_md_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, hq⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertP_ne_Q' _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertQ_ne_R' _ _ _ _)
      · rcases hq with heq | heq | heq | heq | heq <;> simp only [Prod.mk.injEq] at heq
        · exact absurd heq.2.symm (scVertQ_ne_R' _ _ _ _)
        · exact absurd heq.2.symm (scVertP_ne_R' _ _ _ _)
        · exact absurd heq.2.symm (scVertP_ne_R' _ _ _ _)
        · obtain ⟨rfl, rfl⟩ := scVertQ_inj' heq.1; obtain ⟨rfl, rfl⟩ := scVertR_inj' heq.2
          exact ⟨rfl, rfl, Or.inl rfl⟩
        · obtain ⟨rfl, rfl⟩ := scVertQ_inj' heq.1; obtain ⟨rfl, rfl⟩ := scVertR_inj' heq.2
          exact ⟨rfl, rfl, Or.inr rfl⟩
    · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, hq⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertP_ne_R' _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.2 (scVertQ_ne_R' _ _ _ _)
      · rcases hq with heq | heq | heq | heq | heq <;>
          (simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertQ_ne_R' _ _ _ _))
  · rintro ⟨hj'eq, ht0, rfl | rfl⟩
    · subst hj'eq; subst ht0
      exact ⟨scVertQ_ne_R' _ _ _ _,
        Or.inl (Or.inr (Or.inr ⟨j', h1', Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩))⟩
    · subst hj'eq; subst ht0
      exact ⟨scVertQ_ne_R' _ _ _ _,
        Or.inl (Or.inr (Or.inr ⟨j', h1', Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩))⟩

private lemma undirectedEdges_getD_mem (H : Cslib.Complexity.Graph) {j : ℕ}
    (hj : j < (undirectedEdges H).length) :
    let e := (undirectedEdges H).getD j (0, 0)
    e.1 < H.distinctVertices.length ∧ e.2 < H.distinctVertices.length ∧ e.1 < e.2 ∧
      H.adjBool (H.distinctVertices.getD e.1 0) (H.distinctVertices.getD e.2 0) = true := by
  have hmem : (undirectedEdges H).getD j (0, 0) ∈ undirectedEdges H := by
    rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
  exact (mem_undirectedEdges_iff H _).mp hmem

/-- Every `Q_{j, s}` vertex in `maxDegGadgetGraph H` has exact degree `3`. -/
private lemma md_degree_Q_eq (H : Cslib.Complexity.Graph) {j s : ℕ}
    (hj : j < (undirectedEdges H).length) (hs : s < 2) :
    (maxDegGadgetGraph H).induced.degree ⟨scVertQ j s, mdVertQ_mem H hj hs⟩ = 3 := by
  let G := (maxDegGadgetGraph H).induced
  let q : {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices} := ⟨scVertQ j s, mdVertQ_mem H hj hs⟩
  have he := undirectedEdges_getD_mem H hj
  let e := (undirectedEdges H).getD j (0, 0)
  let qOther : {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices} :=
    ⟨scVertQ j (1 - s), mdVertQ_mem H hj (by omega)⟩
  let pLink : {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices} :=
    ⟨scVertP (if s = 0 then e.1 else e.2) 0,
      mdVertP_mem H (by split_ifs <;> [exact he.1; exact he.2.1]) (by omega)⟩
  let rLink : {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices} :=
    ⟨scVertR j 0, mdVertR_mem H hj (by omega)⟩
  have hN : G.neighborFinset q = {qOther, pLink, rLink} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases (mem_verts_md_iff H w.1).mp w.2 with ⟨i', hi', t', ht', hw⟩ |
      ⟨j', hj', s', hs', hw⟩ | ⟨j', hj', t', ht', hw⟩
    · have hw' : w = ⟨scVertP i' t', mdVertP_mem H hi' ht'⟩ := Subtype.ext hw
      rw [hw', md_adj_Q_P]
      constructor
      · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inr (Or.inl (Subtype.ext (by simp [pLink, e])))
        · exact Or.inr (Or.inl (Subtype.ext (by simp [pLink, e])))
      · rintro (h | h | h)
        · exact absurd (congrArg Subtype.val h) (scVertP_ne_Q' _ _ _ _)
        · obtain ⟨hi_eq, ht_eq⟩ := scVertP_inj' (congrArg Subtype.val h)
          refine ⟨ht_eq, ?_⟩
          by_cases hs0 : s = 0
          · left; exact ⟨hs0, by simp only [hs0, ↓reduceIte] at hi_eq; exact hi_eq⟩
          · have hs1 : s = 1 := by omega
            right; exact ⟨hs1, by simp only [hs0, ↓reduceIte] at hi_eq; exact hi_eq⟩
        · exact absurd (congrArg Subtype.val h) (scVertP_ne_R' _ _ _ _)
    · have hw' : w = ⟨scVertQ j' s', mdVertQ_mem H hj' hs'⟩ := Subtype.ext hw
      rw [hw', md_adj_Q_Q]
      constructor
      · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inl (Subtype.ext (by simp [qOther]))
        · exact Or.inl (Subtype.ext (by simp [qOther]))
      · rintro (h | h | h)
        · obtain ⟨hj_eq, hs_eq⟩ := scVertQ_inj' (congrArg Subtype.val h)
          refine ⟨hj_eq.symm, ?_⟩
          by_cases hs0 : s = 0
          · left; exact ⟨hs0, by omega⟩
          · have hs1 : s = 1 := by omega
            right; exact ⟨hs1, by omega⟩
        · exact absurd (congrArg Subtype.val h).symm (scVertP_ne_Q' _ _ _ _)
        · exact absurd (congrArg Subtype.val h) (scVertQ_ne_R' _ _ _ _)
    · have hw' : w = ⟨scVertR j' t', mdVertR_mem H hj' ht'⟩ := Subtype.ext hw
      rw [hw', md_adj_Q_R]
      constructor
      · rintro ⟨rfl, rfl, _⟩
        exact Or.inr (Or.inr (Subtype.ext rfl))
      · rintro (h | h | h)
        · exact absurd (congrArg Subtype.val h).symm (scVertQ_ne_R' _ _ _ _)
        · exact absurd (congrArg Subtype.val h).symm (scVertP_ne_R' _ _ _ _)
        · obtain ⟨hj_eq, ht_eq⟩ := scVertR_inj' (congrArg Subtype.val h)
          exact ⟨hj_eq, ht_eq, by omega⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hN,
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => (scVertP_ne_Q' _ _ _ _).symm (congrArg Subtype.val h),
        fun h => scVertQ_ne_R' _ _ _ _ (congrArg Subtype.val h)⟩),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_singleton]
      exact fun h => scVertP_ne_R' _ _ _ _ (congrArg Subtype.val h)),
    Finset.card_singleton]

/-- If `Δ(H) ≤ 3`, then `maxDegGadgetGraph H` has maximum degree at most `6`. -/
private lemma maxDegGadgetGraph_maxDegree_le_six {H : Cslib.Complexity.Graph}
    (hΔ : H.induced.maxDegree ≤ 3) : (maxDegGadgetGraph H).induced.maxDegree ≤ 6 := by
  let G := (maxDegGadgetGraph H).induced
  refine G.maxDegree_le_of_forall_degree_le 6 fun v => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases (mem_verts_md_iff H v.1).mp v.2 with ⟨i, hi, t, ht, hv⟩ | ⟨j, hj, s, hs, hv⟩ |
      ⟨j, hj, t, ht, hv⟩
  · have hv' : v = ⟨scVertP i t, mdVertP_mem H hi ht⟩ := Subtype.ext hv
    let nP : Finset {w : ℕ // w ∈ (maxDegGadgetGraph H).vertices} :=
      (G.neighborFinset v).filter fun w => ∃ s' ∈ Finset.range 4, w.1 = scVertP i s'
    let nQ : Finset {w : ℕ // w ∈ (maxDegGadgetGraph H).vertices} :=
      (G.neighborFinset v).filter fun w =>
        ∃ j' ∈ Finset.range (undirectedEdges H).length,
          ∃ s' ∈ Finset.range 2, w.1 = scVertQ j' s'
    have hsub : G.neighborFinset v ⊆ nP ∪ nQ := by
      intro w hw
      have hadj := (SimpleGraph.mem_neighborFinset G v w).mp hw
      rw [hv'] at hadj
      rw [Finset.mem_union]
      rcases (mem_verts_md_iff H w.1).mp w.2 with ⟨i', hi', s', hs', hw'⟩ |
          ⟨j', hj', s', hs', hw'⟩ | ⟨j', hj', s', hs', hw'⟩
      · have hw'' : w = ⟨scVertP i' s', mdVertP_mem H hi' hs'⟩ := Subtype.ext hw'
        rw [hw'', md_adj_P_P] at hadj
        rcases hadj with ⟨rfl, _⟩
        exact Or.inl (Finset.mem_filter.mpr ⟨hw, s', Finset.mem_range.mpr hs', hw'⟩)
      · exact Or.inr (Finset.mem_filter.mpr
          ⟨hw, j', Finset.mem_range.mpr hj', s', Finset.mem_range.mpr hs', hw'⟩)
      · have hw'' : w = ⟨scVertR j' s', mdVertR_mem H hj' hs'⟩ := Subtype.ext hw'
        rw [hw''] at hadj
        exact absurd hadj (md_not_adj_P_R _ _)
    have hP_le : nP.card ≤ 3 := by
      let mates : Finset {w : ℕ // w ∈ (maxDegGadgetGraph H).vertices} :=
        ((Finset.range 4).erase t).attach.image fun s =>
          ⟨scVertP i s.1, mdVertP_mem H hi (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩
      have hPsub : nP ⊆ mates := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwn, s', hs', hw'⟩
        have hs'' := Finset.mem_range.mp hs'
        have hadj := (SimpleGraph.mem_neighborFinset G v w).mp hwn
        have hw'' : w = ⟨scVertP i s', mdVertP_mem H hi hs''⟩ := Subtype.ext hw'
        rw [hv', hw'', md_adj_P_P] at hadj
        exact Finset.mem_image.mpr ⟨⟨s', Finset.mem_erase.mpr
            ⟨hadj.2.symm, hs'⟩⟩, Finset.mem_attach _ _, hw''.symm⟩
      have hmc : mates.card = 3 := by
        rw [Finset.card_image_of_injective]
        · simp [Finset.card_erase_of_mem (Finset.mem_range.mpr ht)]
        · intro a b hab; exact Subtype.ext (scVertP_inj' (congrArg Subtype.val hab)).2
      exact (Finset.card_le_card hPsub).trans hmc.le
    have hQ_le : nQ.card ≤ 3 := by
      let V := H.distinctVertices
      have hVi : V.getD i 0 ∈ H.vertices :=
        Graph.mem_distinctVertices.mp (by
          rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
      let vi : {w : ℕ // w ∈ H.vertices} := ⟨V.getD i 0, hVi⟩
      have hdeg_le : (H.induced.neighborFinset vi).card ≤ 3 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact (H.induced.degree_le_maxDegree vi).trans hΔ
      refine (Finset.card_le_card_of_injOn
        (fun w : {z : ℕ // z ∈ (maxDegGadgetGraph H).vertices} =>
          let j' := (Nat.unpair ((w.1 - 1) / 3)).1
          let s' := (Nat.unpair ((w.1 - 1) / 3)).2
          let e := (undirectedEdges H).getD j' (0, 0)
          if h : j' < (undirectedEdges H).length then
            ⟨V.getD (if s' = 0 then e.2 else e.1) 0,
              Graph.mem_distinctVertices.mp (by
                have he := undirectedEdges_getD_mem H h
                split_ifs
                · rw [List.getD_eq_getElem _ _ he.2.1]; exact List.getElem_mem he.2.1
                · rw [List.getD_eq_getElem _ _ he.1]; exact List.getElem_mem he.1)⟩
          else vi)
        (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ hEq => ?_)).trans hdeg_le
      · rcases Finset.mem_filter.mp hw with ⟨hwn, j', hj'r, s', hs'r, hw'⟩
        have hj' := Finset.mem_range.mp hj'r
        have hs' := Finset.mem_range.mp hs'r
        have hadj := (SimpleGraph.mem_neighborFinset G v w).mp hwn
        have hw'' : w = ⟨scVertQ j' s', mdVertQ_mem H hj' hs'⟩ := Subtype.ext hw'
        rw [hv', hw''] at hadj
        rcases (md_adj_Q_P _ _).mp hadj.symm with ⟨_, ⟨rfl, hi_eq⟩ | ⟨rfl, hi_eq⟩⟩
        · have hunp : Nat.unpair ((w.1 - 1) / 3) = (j', 0) := by
            rw [hw', unpair_scVertQ]
          simp only [hunp, hj', ↓reduceDIte, ↓reduceIte]
          have he := undirectedEdges_getD_mem H hj'
          have hbool :
              H.adjBool (V.getD i 0) (V.getD ((undirectedEdges H).getD j' (0, 0)).2 0) = true := by
            have h := he.2.2.2; rw [hi_eq]; exact h
          exact Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset H.induced vi _).mpr
            (Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff H _ _).mp hbool)))
        · have hunp : Nat.unpair ((w.1 - 1) / 3) = (j', 1) := by
            rw [hw', unpair_scVertQ]
          simp only [hunp, hj', ↓reduceDIte, one_ne_zero, ↓reduceIte]
          have he := undirectedEdges_getD_mem H hj'
          have hbool :
              H.adjBool (V.getD ((undirectedEdges H).getD j' (0, 0)).1 0) (V.getD i 0) = true := by
            have h := he.2.2.2; rw [hi_eq]; exact h
          exact Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset H.induced vi _).mpr
            (Graph.induced_adj.mpr ((Graph.adjBool_eq_true_iff H _ _).mp hbool).symm))
      · rcases Finset.mem_filter.mp hw₁ with ⟨hwn1, j₁, hj₁r, s₁, hs₁r, hw1⟩
        rcases Finset.mem_filter.mp hw₂ with ⟨hwn2, j₂, hj₂r, s₂, hs₂r, hw2⟩
        have hj₁ := Finset.mem_range.mp hj₁r
        have hs₁ := Finset.mem_range.mp hs₁r
        have hj₂ := Finset.mem_range.mp hj₂r
        have hs₂ := Finset.mem_range.mp hs₂r
        have hadj1 := (SimpleGraph.mem_neighborFinset G v w₁).mp hwn1
        have hadj2 := (SimpleGraph.mem_neighborFinset G v w₂).mp hwn2
        have hw1'' : w₁ = ⟨scVertQ j₁ s₁, mdVertQ_mem H hj₁ hs₁⟩ := Subtype.ext hw1
        have hw2'' : w₂ = ⟨scVertQ j₂ s₂, mdVertQ_mem H hj₂ hs₂⟩ := Subtype.ext hw2
        rw [hv', hw1''] at hadj1; rw [hv', hw2''] at hadj2
        have hp1 := (md_adj_Q_P _ _).mp hadj1.symm
        have hp2 := (md_adj_Q_P _ _).mp hadj2.symm
        have hu1 : Nat.unpair ((w₁.1 - 1) / 3) = (j₁, s₁) := by
          rw [hw1, unpair_scVertQ]
        have hu2 : Nat.unpair ((w₂.1 - 1) / 3) = (j₂, s₂) := by
          rw [hw2, unpair_scVertQ]
        have hval := congrArg Subtype.val hEq
        dsimp only at hval
        simp only [hu1, hu2, hj₁, hj₂, ↓reduceDIte] at hval
        have he1 := undirectedEdges_getD_mem H hj₁
        have he2 := undirectedEdges_getD_mem H hj₂
        have hndV := H.nodup_distinctVertices
        have hndE := nodup_undirectedEdges H
        rcases hp1.2 with ⟨rfl, hi1⟩ | ⟨rfl, hi1⟩ <;> rcases hp2.2 with ⟨rfl, hi2⟩ | ⟨rfl, hi2⟩
        · simp only [↓reduceIte] at hval
          rw [List.getD_eq_getElem _ _ he1.2.1, List.getD_eq_getElem _ _ he2.2.1] at hval
          have hv_eq := (List.Nodup.getElem_inj_iff hndV).mp hval
          have hE_eq : (undirectedEdges H)[j₁] = (undirectedEdges H)[j₂] := by
            rw [← List.getD_eq_getElem _ (0, 0) hj₁, ← List.getD_eq_getElem _ (0, 0) hj₂]
            exact Prod.ext (hi1.symm.trans hi2) hv_eq
          have hj_eq := (List.Nodup.getElem_inj_iff hndE).mp hE_eq
          exact Subtype.ext (by rw [hw1, hw2, hj_eq])
        · simp only [↓reduceIte, one_ne_zero] at hval
          rw [List.getD_eq_getElem _ _ he1.2.1, List.getD_eq_getElem _ _ he2.1] at hval
          have hv_eq := (List.Nodup.getElem_inj_iff hndV).mp hval
          omega
        · simp only [↓reduceIte, one_ne_zero] at hval
          rw [List.getD_eq_getElem _ _ he1.1, List.getD_eq_getElem _ _ he2.2.1] at hval
          have hv_eq := (List.Nodup.getElem_inj_iff hndV).mp hval
          omega
        · simp only [one_ne_zero, ↓reduceIte] at hval
          rw [List.getD_eq_getElem _ _ he1.1, List.getD_eq_getElem _ _ he2.1] at hval
          have hv_eq := (List.Nodup.getElem_inj_iff hndV).mp hval
          have hE_eq : (undirectedEdges H)[j₁] = (undirectedEdges H)[j₂] := by
            rw [← List.getD_eq_getElem _ (0, 0) hj₁, ← List.getD_eq_getElem _ (0, 0) hj₂]
            exact Prod.ext hv_eq (hi1.symm.trans hi2)
          have hj_eq := (List.Nodup.getElem_inj_iff hndE).mp hE_eq
          exact Subtype.ext (by rw [hw1, hw2, hj_eq])
    exact ((Finset.card_le_card hsub).trans (Finset.card_union_le nP nQ)).trans (by omega)
  · have hv' : v = ⟨scVertQ j s, mdVertQ_mem H hj hs⟩ := Subtype.ext hv
    rw [SimpleGraph.card_neighborFinset_eq_degree, hv', md_degree_Q_eq H hj hs]; omega
  · have hv' : v = ⟨scVertR j t, mdVertR_mem H hj ht⟩ := Subtype.ext hv
    let mates : Finset {w : ℕ // w ∈ (maxDegGadgetGraph H).vertices} :=
      (((Finset.range 4).erase t).attach.image fun s =>
        ⟨scVertR j s.1, mdVertR_mem H hj (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩) ∪
      {⟨scVertQ j 0, mdVertQ_mem H hj (by omega)⟩, ⟨scVertQ j 1, mdVertQ_mem H hj (by omega)⟩}
    have hsub : G.neighborFinset v ⊆ mates := by
      intro w hw
      have hadj := (SimpleGraph.mem_neighborFinset G v w).mp hw
      rw [hv'] at hadj
      rcases (mem_verts_md_iff H w.1).mp w.2 with ⟨i', hi', s', hs', hw'⟩ |
          ⟨j', hj', s', hs', hw'⟩ | ⟨j', hj', s', hs', hw'⟩
      · have hw'' : w = ⟨scVertP i' s', mdVertP_mem H hi' hs'⟩ := Subtype.ext hw'
        rw [hw''] at hadj; exact absurd hadj.symm (md_not_adj_P_R _ _)
      · have hw'' : w = ⟨scVertQ j' s', mdVertQ_mem H hj' hs'⟩ := Subtype.ext hw'
        rw [hw''] at hadj
        rcases (md_adj_Q_R _ _).mp hadj.symm with ⟨rfl, _, rfl | rfl⟩
        · rw [hw'']; exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · rw [hw'']
          exact Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · have hw'' : w = ⟨scVertR j' s', mdVertR_mem H hj' hs'⟩ := Subtype.ext hw'
        rw [hw'', md_adj_R_R] at hadj
        rcases hadj with ⟨rfl, hne⟩
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨⟨s', Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr hs'⟩⟩,
            Finset.mem_attach _ _, hw''.symm⟩)
    have hcard : mates.card ≤ 5 := by
      refine (Finset.card_union_le _ _).trans ?_
      have h1 : (((Finset.range 4).erase t).attach.image fun s =>
          (⟨scVertR j s.1, mdVertR_mem H hj
            (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩ :
            {w // w ∈ (maxDegGadgetGraph H).vertices})).card ≤ 3 := by
        refine Finset.card_image_le.trans ?_
        simp [Finset.card_erase_of_mem (Finset.mem_range.mpr ht)]
      have h2 : ({⟨scVertQ j 0, mdVertQ_mem H hj (by omega)⟩,
          ⟨scVertQ j 1, mdVertQ_mem H hj (by omega)⟩} :
          Finset {w // w ∈ (maxDegGadgetGraph H).vertices}).card ≤ 2 := Finset.card_le_two
      omega
    exact (Finset.card_le_card hsub).trans (hcard.trans (by omega))

/-- Every vertex in `maxDegGadgetGraph H` has coreness `3`. -/
private lemma md_coreness_eq_three {H : Cslib.Complexity.Graph} :
    ∀ v : {w : ℕ // w ∈ (maxDegGadgetGraph H).vertices},
      coreness (maxDegGadgetGraph H).induced v = 3 := by
  let G := (maxDegGadgetGraph H).induced
  have hdeg_ge : ∀ v : {w : ℕ // w ∈ (maxDegGadgetGraph H).vertices},
      3 ≤ #(Finset.univ.filter (G.Adj v)) := by
    intro v
    rcases (mem_verts_md_iff H v.1).mp v.2 with ⟨i, hi, t, ht, hv⟩ |
        ⟨j, hj, s, hs, hv⟩ | ⟨j, hj, t, ht, hv⟩
    · have hv' : v = ⟨scVertP i t, mdVertP_mem H hi ht⟩ := Subtype.ext hv
      rw [hv']
      let mates : Finset {w : ℕ // w ∈ (maxDegGadgetGraph H).vertices} :=
        ((Finset.range 4).erase t).attach.image fun s =>
          ⟨scVertP i s.1, mdVertP_mem H hi (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩
      have hsub : mates ⊆ Finset.univ.filter (G.Adj ⟨scVertP i t, mdVertP_mem H hi ht⟩) := by
        intro w hw
        obtain ⟨⟨s, hs⟩, -, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (md_adj_P_P _ _).mpr ⟨rfl, (Finset.mem_erase.mp hs).1.symm⟩⟩
      have hcard : mates.card = 3 := by
        rw [Finset.card_image_of_injective]
        · simp [Finset.card_erase_of_mem (Finset.mem_range.mpr ht)]
        · intro a b hab; exact Subtype.ext (scVertP_inj' (congrArg Subtype.val hab)).2
      exact hcard.symm.trans_le (Finset.card_le_card hsub)
    · have hv' : v = ⟨scVertQ j s, mdVertQ_mem H hj hs⟩ := Subtype.ext hv
      rw [hv']
      have hfilt : Finset.univ.filter (G.Adj ⟨scVertQ j s, mdVertQ_mem H hj hs⟩) =
          G.neighborFinset ⟨scVertQ j s, mdVertQ_mem H hj hs⟩ := by
        ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, md_degree_Q_eq H hj hs]
    · have hv' : v = ⟨scVertR j t, mdVertR_mem H hj ht⟩ := Subtype.ext hv
      rw [hv']
      let mates : Finset {w : ℕ // w ∈ (maxDegGadgetGraph H).vertices} :=
        ((Finset.range 4).erase t).attach.image fun s =>
          ⟨scVertR j s.1, mdVertR_mem H hj (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩
      have hsub : mates ⊆ Finset.univ.filter (G.Adj ⟨scVertR j t, mdVertR_mem H hj ht⟩) := by
        intro w hw
        obtain ⟨⟨s, hs⟩, -, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (md_adj_R_R _ _).mpr ⟨rfl, (Finset.mem_erase.mp hs).1.symm⟩⟩
      have hcard : mates.card = 3 := by
        rw [Finset.card_image_of_injective]
        · simp [Finset.card_erase_of_mem (Finset.mem_range.mpr ht)]
        · intro a b hab; exact Subtype.ext (scVertR_inj' (congrArg Subtype.val hab)).2
      exact hcard.symm.trans_le (Finset.card_le_card hsub)
  have hdeg_le : G.degeneracy ≤ 3 := by
    rw [G.degeneracy_le_iff_of_finite, SimpleGraph.isSubgraphDegenerate_iff]
    intro T _ hTne
    by_cases hhasQ : ∃ v ∈ T, ∃ j < (undirectedEdges H).length, ∃ s < 2, v.1 = scVertQ j s
    · obtain ⟨v, hvT, j, hj, s, hs, hv⟩ := hhasQ
      refine ⟨v, hvT, ?_⟩
      have hsub : ({w ∈ T | G.Adj v w} : Set _) ⊆ (G.neighborFinset v : Set _) :=
        fun w hw => Finset.mem_coe.mpr ((G.mem_neighborFinset v w).mpr hw.2)
      have hnc := (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
        (Set.ncard_coe_finset _)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hnc
      have hdv : G.degree v = 3 := by
        have hv' : v = ⟨scVertQ j s, mdVertQ_mem H hj hs⟩ := Subtype.ext hv
        rw [hv']; exact md_degree_Q_eq H hj hs
      rwa [hdv] at hnc
    · obtain ⟨v, hvT⟩ := hTne
      refine ⟨v, hvT, ?_⟩
      rcases (mem_verts_md_iff H v.1).mp v.2 with ⟨i, hi, t, ht, hv⟩ |
          ⟨j, hj, s, hs, hv⟩ | ⟨j, hj, t, ht, hv⟩
      · have hv' : v = ⟨scVertP i t, mdVertP_mem H hi ht⟩ := Subtype.ext hv
        let cliqueP : Finset {w : ℕ // w ∈ (maxDegGadgetGraph H).vertices} :=
          ((Finset.range 4).erase t).attach.image fun s =>
            ⟨scVertP i s.1, mdVertP_mem H hi (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩
        have hsub : ({w ∈ T | G.Adj v w} : Set _) ⊆ (cliqueP : Set _) := by
          intro w ⟨hwT, hadj⟩
          rcases (mem_verts_md_iff H w.1).mp w.2 with ⟨i', hi', s, hs, hw⟩ |
              ⟨j', hj', s, hs, hw⟩ | ⟨j', hj', s, hs, hw⟩
          · have hw' : w = ⟨scVertP i' s, mdVertP_mem H hi' hs⟩ := Subtype.ext hw
            rw [hv', hw', md_adj_P_P] at hadj; rcases hadj with ⟨rfl, hne⟩
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨⟨s, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr hs⟩⟩,
                Finset.mem_attach _ _, hw'.symm⟩)
          · exact absurd ⟨w, hwT, j', hj', s, hs, hw⟩ hhasQ
          · have hw' : w = ⟨scVertR j' s, mdVertR_mem H hj' hs⟩ := Subtype.ext hw
            rw [hv', hw'] at hadj; exact absurd hadj (md_not_adj_P_R _ _)
        have hcard : cliqueP.card = 3 := by
          rw [Finset.card_image_of_injective]
          · simp [Finset.card_erase_of_mem (Finset.mem_range.mpr ht)]
          · intro a b hab; exact Subtype.ext (scVertP_inj' (congrArg Subtype.val hab)).2
        exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
          ((Set.ncard_coe_finset _).trans hcard)
      · exact absurd ⟨v, hvT, j, hj, s, hs, hv⟩ hhasQ
      · have hv' : v = ⟨scVertR j t, mdVertR_mem H hj ht⟩ := Subtype.ext hv
        let cliqueR : Finset {w : ℕ // w ∈ (maxDegGadgetGraph H).vertices} :=
          ((Finset.range 4).erase t).attach.image fun s =>
            ⟨scVertR j s.1, mdVertR_mem H hj (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩
        have hsub : ({w ∈ T | G.Adj v w} : Set _) ⊆ (cliqueR : Set _) := by
          intro w ⟨hwT, hadj⟩
          rcases (mem_verts_md_iff H w.1).mp w.2 with ⟨i', hi', s, hs, hw⟩ |
              ⟨j', hj', s, hs, hw⟩ | ⟨j', hj', s, hs, hw⟩
          · have hw' : w = ⟨scVertP i' s, mdVertP_mem H hi' hs⟩ := Subtype.ext hw
            rw [hv', hw'] at hadj; exact absurd hadj.symm (md_not_adj_P_R _ _)
          · exact absurd ⟨w, hwT, j', hj', s, hs, hw⟩ hhasQ
          · have hw' : w = ⟨scVertR j' s, mdVertR_mem H hj' hs⟩ := Subtype.ext hw
            rw [hv', hw', md_adj_R_R] at hadj; rcases hadj with ⟨rfl, hne⟩
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨⟨s, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr hs⟩⟩,
                Finset.mem_attach _ _, hw'.symm⟩)
        have hcard : cliqueR.card = 3 := by
          rw [Finset.card_image_of_injective]
          · simp [Finset.card_erase_of_mem (Finset.mem_range.mpr ht)]
          · intro a b hab; exact Subtype.ext (scVertR_inj' (congrArg Subtype.val hab)).2
        exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
          ((Set.ncard_coe_finset _).trans hcard)
  intro v
  have hge : 3 ≤ coreness G v :=
    (mem_kCoreVerts_iff_le_coreness G v 3).mp
      (subset_kCoreVerts_of_minDegree (fun u _ => hdeg_ge u) (Finset.mem_univ v))
  have hle : coreness G v ≤ 3 := by
    have hsup : coreness G v ≤ Finset.univ.sup (coreness G) :=
      Finset.le_sup (f := coreness G) (Finset.mem_univ v)
    rw [← degeneracy_eq_sup_coreness] at hsup
    exact hsup.trans hdeg_le
  exact le_antisymm hle hge

/-- Exact objective formula for `maxDegGadget H r`: `tmcvObj G B = 3 * |I| + 2 * |covered(I)|`. -/
private lemma md_tmcvObj_eq (H : Cslib.Complexity.Graph) (r : ℕ)
    {B : Finset {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices}}
    (hB : B ⊆ (maxDegGadget H r).inst.candFinset) :
    let m := H.distinctVertices.length
    let E := undirectedEdges H
    let I : Finset (Fin m) :=
      Finset.univ.filter fun i =>
        (⟨scVertP i.1 0, mdVertP_mem H i.2 (by omega)⟩ :
          {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices}) ∈ B
    let covered : Finset (Fin E.length) :=
      Finset.univ.filter fun j =>
        ∃ i ∈ I, i.1 = (E.getD j.1 (0, 0)).1 ∨ i.1 = (E.getD j.1 (0, 0)).2
    tmcvObj (maxDegGadgetGraph H).induced B = 3 * I.card + 2 * covered.card := by
  intro m E I covered
  let G := (maxDegGadgetGraph H).induced
  have hB_mem : ∀ v ∈ B, ∃ i : Fin m,
      v = ⟨scVertP i.1 0, mdVertP_mem H i.2 (by omega)⟩ ∧ i ∈ I := by
    intro v hvB
    have hcand := (TMCVInstance.mem_candFinset _ _).mp (hB hvB)
    simp only [maxDegGadget, List.mem_map, List.mem_range] at hcand
    obtain ⟨i, hi, hv⟩ := hcand
    have hv' : v = ⟨scVertP i 0, mdVertP_mem H hi (by omega)⟩ := Subtype.ext hv.symm
    exact ⟨⟨i, hi⟩, hv', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv' ▸ hvB⟩⟩
  let Skeep : Finset {v : {w : ℕ // w ∈ (maxDegGadgetGraph H).vertices} // v ∉ B} :=
    Finset.univ.filter fun u =>
      (∃ i : Fin m, ∃ t ∈ Finset.range 4, u.1.1 = scVertP i.1 t ∧ i ∉ I) ∨
      (∃ j : Fin E.length, ∃ s ∈ Finset.range 2, u.1.1 = scVertQ j.1 s ∧ j ∉ covered) ∨
      (∃ j : Fin E.length, ∃ t ∈ Finset.range 4, u.1.1 = scVertR j.1 t)
  have hR_notB : ∀ (j : Fin E.length) (t : ℕ) (ht : t < 4),
      (⟨scVertR j.1 t, mdVertR_mem H j.2 ht⟩ :
        {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices}) ∉ B := by
    intro j t ht hmem; obtain ⟨_, hi, -⟩ := hB_mem _ hmem
    exact absurd (congrArg Subtype.val hi).symm (scVertP_ne_R' _ _ _ _)
  have hQ_notB : ∀ (j : Fin E.length) (s : ℕ) (hs : s < 2),
      (⟨scVertQ j.1 s, mdVertQ_mem H j.2 hs⟩ :
        {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices}) ∉ B := by
    intro j s hs hmem; obtain ⟨_, hi, -⟩ := hB_mem _ hmem
    exact absurd (congrArg Subtype.val hi).symm (scVertP_ne_Q' _ _ _ _)
  have hP_notB_of_notI : ∀ (i : Fin m) (t : ℕ) (ht : t < 4), i ∉ I →
      (⟨scVertP i.1 t, mdVertP_mem H i.2 ht⟩ :
        {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices}) ∉ B := by
    intro i t ht hiI hmem; obtain ⟨i', hi', hi'I⟩ := hB_mem _ hmem
    exact hiI (Fin.ext (scVertP_inj' (congrArg Subtype.val hi')).1 ▸ hi'I)
  have hP_pos_notB : ∀ (i : Fin m) (t : ℕ) (_ : 0 < t) (ht : t < 4),
      (⟨scVertP i.1 t, mdVertP_mem H i.2 ht⟩ :
        {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices}) ∉ B := by
    intro i t ht0 ht hmem; obtain ⟨_, hi', -⟩ := hB_mem _ hmem
    have := (scVertP_inj' (congrArg Subtype.val hi')).2; omega
  have hkeep_sub : Skeep ⊆ kCoreVerts (deleteGraph G B) 3 := by
    refine subset_kCoreVerts_of_minDegree fun u hu => ?_
    rcases (Finset.mem_filter.mp hu).2 with
      ⟨i, t, htr, huP, hiI⟩ | ⟨j, s, hsr, huQ, hjcov⟩ | ⟨j, t, htr, huR⟩
    · have ht := Finset.mem_range.mp htr
      let mates : Finset {v : {w : ℕ // w ∈ (maxDegGadgetGraph H).vertices} // v ∉ B} :=
        ((Finset.range 4).erase t).attach.image fun s =>
          ⟨⟨scVertP i.1 s.1, mdVertP_mem H i.2 (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩,
            hP_notB_of_notI i s.1 (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2) hiI⟩
      have hsub : mates ⊆ Skeep.filter ((deleteGraph G B).Adj u) := by
        intro w hw; obtain ⟨⟨s, hs'⟩, -, rfl⟩ := Finset.mem_image.mp hw
        have hs'' := Finset.mem_erase.mp hs'
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inl ⟨i, s, hs''.2, rfl, hiI⟩⟩, ?_⟩
        change G.Adj u.1 ⟨scVertP i.1 s, _⟩
        have hu' : u.1 = ⟨scVertP i.1 t, mdVertP_mem H i.2 ht⟩ := Subtype.ext huP
        rw [hu', md_adj_P_P]; exact ⟨rfl, hs''.1.symm⟩
      have hcard : mates.card = 3 := by
        rw [Finset.card_image_of_injective]
        · simp [Finset.card_erase_of_mem htr]
        · intro a b hab; exact Subtype.ext (scVertP_inj' (congrArg (fun z => z.1.1) hab)).2
      exact hcard.symm.trans_le (Finset.card_le_card hsub)
    · have hs := Finset.mem_range.mp hsr
      have hu' : u.1 = ⟨scVertQ j.1 s, mdVertQ_mem H j.2 hs⟩ := Subtype.ext huQ
      have hall_in : ∀ w : {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices},
          G.Adj u.1 w → ∃ hwB : w ∉ B, (⟨w, hwB⟩ : {v // v ∉ B}) ∈ Skeep := by
        intro w hadj; rw [hu'] at hadj
        rcases (mem_verts_md_iff H w.1).mp w.2 with
          ⟨i', hi', t', ht', hw⟩ | ⟨j', hj', s', hs', hw⟩ | ⟨j', hj', t', ht', hw⟩
        · have hw' : w = ⟨scVertP i' t', mdVertP_mem H hi' ht'⟩ := Subtype.ext hw
          rw [hw', md_adj_Q_P] at hadj
          rcases hadj with ⟨rfl, ⟨_, hi_eq⟩ | ⟨_, hi_eq⟩⟩
          · have hiI : (⟨i', hi'⟩ : Fin m) ∉ I := fun hI =>
              hjcov (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨i', hi'⟩, hI, Or.inl hi_eq⟩⟩)
            exact ⟨hw' ▸ hP_notB_of_notI ⟨i', hi'⟩ 0 (by omega) hiI,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Or.inl ⟨⟨i', hi'⟩, 0, Finset.mem_range.mpr (by omega), hw, hiI⟩⟩⟩
          · have hiI : (⟨i', hi'⟩ : Fin m) ∉ I := fun hI =>
              hjcov (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨i', hi'⟩, hI, Or.inr hi_eq⟩⟩)
            exact ⟨hw' ▸ hP_notB_of_notI ⟨i', hi'⟩ 0 (by omega) hiI,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Or.inl ⟨⟨i', hi'⟩, 0, Finset.mem_range.mpr (by omega), hw, hiI⟩⟩⟩
        · have hw' : w = ⟨scVertQ j' s', mdVertQ_mem H hj' hs'⟩ := Subtype.ext hw
          rw [hw', md_adj_Q_Q] at hadj; rcases hadj with ⟨rfl, _⟩
          exact ⟨hw' ▸ hQ_notB j s' hs',
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inr (Or.inl ⟨j, s', Finset.mem_range.mpr hs', hw, hjcov⟩)⟩⟩
        · have hw' : w = ⟨scVertR j' t', mdVertR_mem H hj' ht'⟩ := Subtype.ext hw
          rw [hw', md_adj_Q_R] at hadj; rcases hadj with ⟨rfl, _, _⟩
          exact ⟨hw' ▸ hR_notB j t' ht',
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inr (Or.inr ⟨j, t', Finset.mem_range.mpr ht', hw⟩)⟩⟩
      have hcard_le : (G.neighborFinset u.1).card ≤ #(Skeep.filter ((deleteGraph G B).Adj u)) := by
        refine Finset.card_le_card_of_injOn
          (fun w => if h : G.Adj u.1 w then ⟨w, (hall_in w h).1⟩ else u)
          (fun w hw => by
            have hadj := (G.mem_neighborFinset u.1 w).mp hw
            simp only [hadj, ↓reduceDIte]
            exact Finset.mem_filter.mpr ⟨(hall_in w hadj).2, hadj⟩)
          (fun x hx y hy hxy => by
            have hx' := (G.mem_neighborFinset u.1 x).mp hx
            have hy' := (G.mem_neighborFinset u.1 y).mp hy
            simp only [hx', hy', ↓reduceDIte, Subtype.mk.injEq] at hxy; exact hxy)
      rwa [SimpleGraph.card_neighborFinset_eq_degree, hu', md_degree_Q_eq H j.2 hs] at hcard_le
    · have ht := Finset.mem_range.mp htr
      let mates : Finset {v : {w : ℕ // w ∈ (maxDegGadgetGraph H).vertices} // v ∉ B} :=
        ((Finset.range 4).erase t).attach.image fun s =>
          ⟨⟨scVertR j.1 s.1, mdVertR_mem H j.2 (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩,
            hR_notB j s.1 (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩
      have hsub : mates ⊆ Skeep.filter ((deleteGraph G B).Adj u) := by
        intro w hw; obtain ⟨⟨s, hs'⟩, -, rfl⟩ := Finset.mem_image.mp hw
        have hs'' := Finset.mem_erase.mp hs'
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inr (Or.inr ⟨j, s, hs''.2, rfl⟩)⟩, ?_⟩
        change G.Adj u.1 ⟨scVertR j.1 s, _⟩
        have hu' : u.1 = ⟨scVertR j.1 t, mdVertR_mem H j.2 ht⟩ := Subtype.ext huR
        rw [hu', md_adj_R_R]; exact ⟨rfl, hs''.1.symm⟩
      have hcard : mates.card = 3 := by
        rw [Finset.card_image_of_injective]
        · simp [Finset.card_erase_of_mem htr]
        · intro a b hab; exact Subtype.ext (scVertR_inj' (congrArg (fun z => z.1.1) hab)).2
      exact hcard.symm.trans_le (Finset.card_le_card hsub)
  have hkcore_sub : kCoreVerts (deleteGraph G B) 3 ⊆ Skeep := by
    intro u hu
    by_contra hnot
    have hQ_drop_direct : ∀ (j : Fin E.length) (s : ℕ) (hs : s < 2) (iStar : Fin m),
        iStar ∈ I → (if s = 0 then (E.getD j.1 (0, 0)).1 else (E.getD j.1 (0, 0)).2) = iStar.1 →
        (⟨⟨scVertQ j.1 s, mdVertQ_mem H j.2 hs⟩, hQ_notB j s hs⟩ : {v // v ∉ B}) ∉
          kCoreVerts (deleteGraph G B) 3 := by
      intro j s hs iStar hiStar hlink hmem
      have hdeg := le_card_filter_adj_kCoreVerts (deleteGraph G B) 3 _ hmem
      let pVert : {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices} :=
        ⟨scVertP iStar.1 0, mdVertP_mem H iStar.2 (by omega)⟩
      let qVert : {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices} :=
        ⟨scVertQ j.1 s, mdVertQ_mem H j.2 hs⟩
      have hpB : pVert ∈ B := (Finset.mem_filter.mp hiStar).2
      have hp_adj : G.Adj qVert pVert := by
        rw [md_adj_Q_P]; refine ⟨rfl, ?_⟩
        by_cases hs0 : s = 0
        · left; exact ⟨hs0, by simp only [hs0, ↓reduceIte] at hlink; exact hlink.symm⟩
        · have hs1 : s = 1 := by omega
          right; exact ⟨hs1, by simp only [hs0, ↓reduceIte] at hlink; exact hlink.symm⟩
      have hlt : #((kCoreVerts (deleteGraph G B) 3).filter ((deleteGraph G B).Adj
          ⟨qVert, hQ_notB j s hs⟩)) ≤ (G.neighborFinset qVert).card - 1 := by
        have hle := Finset.card_le_card_of_injOn
          (s := (kCoreVerts (deleteGraph G B) 3).filter ((deleteGraph G B).Adj
            ⟨qVert, hQ_notB j s hs⟩))
          (t := (G.neighborFinset qVert).erase pVert) Subtype.val
          (fun w hw => Finset.mem_erase.mpr
            ⟨fun heq => w.2 (heq ▸ hpB),
             (G.mem_neighborFinset qVert w.1).mpr (Finset.mem_filter.mp hw).2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
        rwa [Finset.card_erase_of_mem ((G.mem_neighborFinset qVert pVert).mpr hp_adj)] at hle
      rw [SimpleGraph.card_neighborFinset_eq_degree, md_degree_Q_eq H j.2 hs] at hlt
      dsimp only [qVert] at hlt; omega
    have hQ_drop_other : ∀ (j : Fin E.length) (s : ℕ) (hs : s < 2),
        (⟨⟨scVertQ j.1 (1 - s), mdVertQ_mem H j.2 (by omega)⟩, hQ_notB j (1 - s) (by omega)⟩ :
          {v // v ∉ B}) ∉ kCoreVerts (deleteGraph G B) 3 →
        (⟨⟨scVertQ j.1 s, mdVertQ_mem H j.2 hs⟩, hQ_notB j s hs⟩ : {v // v ∉ B}) ∉
          kCoreVerts (deleteGraph G B) 3 := by
      intro j s hs hoth hmem
      have hdeg := le_card_filter_adj_kCoreVerts (deleteGraph G B) 3 _ hmem
      let qVert : {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices} :=
        ⟨scVertQ j.1 s, mdVertQ_mem H j.2 hs⟩
      let qOth : {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices} :=
        ⟨scVertQ j.1 (1 - s), mdVertQ_mem H j.2 (by omega)⟩
      have hadj : G.Adj qVert qOth := by
        rw [md_adj_Q_Q]; refine ⟨rfl, ?_⟩
        by_cases hs0 : s = 0
        · left; exact ⟨hs0, by omega⟩
        · have hs1 : s = 1 := by omega
          right; exact ⟨hs1, by omega⟩
      have hlt : #((kCoreVerts (deleteGraph G B) 3).filter ((deleteGraph G B).Adj
          ⟨qVert, hQ_notB j s hs⟩)) ≤ (G.neighborFinset qVert).card - 1 := by
        have hle := Finset.card_le_card_of_injOn
          (s := (kCoreVerts (deleteGraph G B) 3).filter ((deleteGraph G B).Adj
            ⟨qVert, hQ_notB j s hs⟩))
          (t := (G.neighborFinset qVert).erase qOth) Subtype.val
          (fun w hw => by
            rcases Finset.mem_filter.mp hw with ⟨hwk, hwa⟩
            refine Finset.mem_erase.mpr ⟨fun heq => ?_, (G.mem_neighborFinset qVert w.1).mpr hwa⟩
            have hweq : w = ⟨qOth, hQ_notB j (1 - s) (by omega)⟩ := Subtype.ext heq
            exact hoth (hweq ▸ hwk))
          (fun _ _ _ _ h => Subtype.ext h)
        rwa [Finset.card_erase_of_mem ((G.mem_neighborFinset qVert qOth).mpr hadj)] at hle
      rw [SimpleGraph.card_neighborFinset_eq_degree, md_degree_Q_eq H j.2 hs] at hlt
      dsimp only [qVert] at hlt; omega
    rcases (mem_verts_md_iff H u.1.1).mp u.1.2 with
      ⟨i, hi, t, ht, huP⟩ | ⟨j, hj, s, hs, huQ⟩ | ⟨j, hj, t, ht, huR⟩
    · have hiI : (⟨i, hi⟩ : Fin m) ∈ I := by
        by_contra hnotI
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inl ⟨⟨i, hi⟩, t, Finset.mem_range.mpr ht, huP, hnotI⟩⟩)
      have ht0 : 0 < t := by
        by_contra h0
        have ht_eq : t = 0 := by omega
        rw [ht_eq] at huP
        have hu1 : u.1 = ⟨scVertP i 0, mdVertP_mem H hi (by omega)⟩ := Subtype.ext huP
        exact u.2 (hu1 ▸ (Finset.mem_filter.mp hiI).2)
      have hdeg := le_card_filter_adj_kCoreVerts (deleteGraph G B) 3 u hu
      let rem : Finset {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices} :=
        (((Finset.range 4).erase t).erase 0).attach.image fun s =>
          ⟨scVertP i s.1, mdVertP_mem H hi
            (Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp s.2).2).2)⟩
      have hle : #((kCoreVerts (deleteGraph G B) 3).filter ((deleteGraph G B).Adj u)) ≤
          rem.card := by
        refine Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_)
          (fun _ _ _ _ h => Subtype.ext h)
        have hadj : G.Adj u.1 w.1 := (Finset.mem_filter.mp hw).2
        have hu' : u.1 = ⟨scVertP i t, mdVertP_mem H hi ht⟩ := Subtype.ext huP
        rw [hu'] at hadj
        rcases (mem_verts_md_iff H w.1.1).mp w.1.2 with
          ⟨i', hi', s', hs', hw'⟩ | ⟨j', hj', s', hs', hw'⟩ | ⟨j', hj', s', hs', hw'⟩
        · have hw'' : w.1 = ⟨scVertP i' s', mdVertP_mem H hi' hs'⟩ := Subtype.ext hw'
          rw [hw'', md_adj_P_P] at hadj; rcases hadj with ⟨rfl, hne⟩
          have hs'0 : s' ≠ 0 := fun hs'0 => by
            subst hs'0; exact w.2 (hw'' ▸ (Finset.mem_filter.mp hiI).2)
          exact Finset.mem_image.mpr ⟨⟨s', Finset.mem_erase.mpr
            ⟨hs'0, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr hs'⟩⟩⟩,
            Finset.mem_attach _ _, hw''.symm⟩
        · have hw'' : w.1 = ⟨scVertQ j' s', mdVertQ_mem H hj' hs'⟩ := Subtype.ext hw'
          rw [hw''] at hadj; have := ((md_adj_Q_P _ _).mp hadj.symm).1; omega
        · have hw'' : w.1 = ⟨scVertR j' s', mdVertR_mem H hj' hs'⟩ := Subtype.ext hw'
          rw [hw''] at hadj; exact absurd hadj (md_not_adj_P_R _ _)
      have hrem_card : rem.card = 2 := by
        rw [Finset.card_image_of_injective]
        · have h0in : 0 ∈ (Finset.range 4).erase t :=
            Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
          simp [Finset.card_erase_of_mem h0in, Finset.card_erase_of_mem (Finset.mem_range.mpr ht)]
        · intro a b hab; exact Subtype.ext (scVertP_inj' (congrArg Subtype.val hab)).2
      omega
    · have hjcov : (⟨j, hj⟩ : Fin E.length) ∈ covered := by
        by_contra hnotc
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inr (Or.inl ⟨⟨j, hj⟩, s, Finset.mem_range.mpr hs, huQ, hnotc⟩)⟩)
      obtain ⟨iStar, hiStar, hcov⟩ := (Finset.mem_filter.mp hjcov).2
      rcases hcov with h1 | h2
      · by_cases hs0 : s = 0
        · rw [hs0] at huQ
          have hu_eq : u = ⟨⟨scVertQ j 0, mdVertQ_mem H hj (by omega)⟩,
              hQ_notB ⟨j, hj⟩ 0 (by omega)⟩ := Subtype.ext (Subtype.ext huQ)
          rw [hu_eq] at hu
          exact hQ_drop_direct ⟨j, hj⟩ 0 (by omega) iStar hiStar
            (by simp only [↓reduceIte]; exact h1.symm) hu
        · have hs1 : s = 1 := by omega
          rw [hs1] at huQ
          have hu_eq : u = ⟨⟨scVertQ j 1, mdVertQ_mem H hj (by omega)⟩,
              hQ_notB ⟨j, hj⟩ 1 (by omega)⟩ := Subtype.ext (Subtype.ext huQ)
          rw [hu_eq] at hu
          exact hQ_drop_other ⟨j, hj⟩ 1 (by omega)
            (hQ_drop_direct ⟨j, hj⟩ 0 (by omega) iStar hiStar
              (by simp only [↓reduceIte]; exact h1.symm)) hu
      · by_cases hs0 : s = 0
        · rw [hs0] at huQ
          have hu_eq : u = ⟨⟨scVertQ j 0, mdVertQ_mem H hj (by omega)⟩,
              hQ_notB ⟨j, hj⟩ 0 (by omega)⟩ := Subtype.ext (Subtype.ext huQ)
          rw [hu_eq] at hu
          exact hQ_drop_other ⟨j, hj⟩ 0 (by omega)
            (hQ_drop_direct ⟨j, hj⟩ 1 (by omega) iStar hiStar
              (by simp only [one_ne_zero, ↓reduceIte]; exact h2.symm)) hu
        · have hs1 : s = 1 := by omega
          rw [hs1] at huQ
          have hu_eq : u = ⟨⟨scVertQ j 1, mdVertQ_mem H hj (by omega)⟩,
              hQ_notB ⟨j, hj⟩ 1 (by omega)⟩ := Subtype.ext (Subtype.ext huQ)
          rw [hu_eq] at hu
          exact hQ_drop_direct ⟨j, hj⟩ 1 (by omega) iStar hiStar
            (by simp only [one_ne_zero, ↓reduceIte]; exact h2.symm) hu
    · exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Or.inr (Or.inr ⟨⟨j, hj⟩, t, Finset.mem_range.mpr ht, huR⟩)⟩)
  have hkcore_eq : kCoreVerts (deleteGraph G B) 3 = Skeep :=
    Finset.Subset.antisymm hkcore_sub hkeep_sub
  let affP : Finset {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices} :=
    (I ×ˢ ((Finset.range 4).erase 0)).attach.image fun p =>
      ⟨scVertP p.1.1.1 p.1.2, mdVertP_mem H p.1.1.2
        (Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_product.mp p.2).2).2)⟩
  let affQ : Finset {v : ℕ // v ∈ (maxDegGadgetGraph H).vertices} :=
    (covered ×ˢ Finset.range 2).attach.image fun p =>
      ⟨scVertQ p.1.1.1 p.1.2, mdVertQ_mem H p.1.1.2
        (Finset.mem_range.mp (Finset.mem_product.mp p.2).2)⟩
  have haff_eq : affectedVertices G B = affP ∪ affQ := by
    ext v
    rw [mem_affectedVertices_iff, Finset.mem_union]
    have hlt_iff : ∀ (hvB : v ∉ B),
        coreness (deleteGraph G B) ⟨v, hvB⟩ < coreness G v ↔
          (⟨v, hvB⟩ : {w // w ∉ B}) ∉ Skeep := by
      intro hvB
      rw [md_coreness_eq_three v, ← not_le, ← mem_kCoreVerts_iff_le_coreness, hkcore_eq]
    constructor
    · rintro ⟨hvB, hlt⟩
      have hnotS := (hlt_iff hvB).mp hlt
      rcases (mem_verts_md_iff H v.1).mp v.2 with
        ⟨i, hi, t, ht, hv⟩ | ⟨j, hj, s, hs, hv⟩ | ⟨j, hj, t, ht, hv⟩
      · have hiI : (⟨i, hi⟩ : Fin m) ∈ I := by
          by_contra hnotI
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inl ⟨⟨i, hi⟩, t, Finset.mem_range.mpr ht, hv, hnotI⟩⟩)
        have ht0 : t ≠ 0 := fun ht0 => by
          subst ht0
          have hv' : v = ⟨scVertP i 0, mdVertP_mem H hi (by omega)⟩ := Subtype.ext hv
          exact hvB (hv' ▸ (Finset.mem_filter.mp hiI).2)
        exact Or.inl (Finset.mem_image.mpr
          ⟨⟨(⟨i, hi⟩, t), Finset.mem_product.mpr ⟨hiI,
            Finset.mem_erase.mpr ⟨ht0, Finset.mem_range.mpr ht⟩⟩⟩,
            Finset.mem_attach _ _, Subtype.ext hv.symm⟩)
      · have hjcov : (⟨j, hj⟩ : Fin E.length) ∈ covered := by
          by_contra hnotc
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inr (Or.inl ⟨⟨j, hj⟩, s, Finset.mem_range.mpr hs, hv, hnotc⟩)⟩)
        exact Or.inr (Finset.mem_image.mpr
          ⟨⟨(⟨j, hj⟩, s), Finset.mem_product.mpr ⟨hjcov, Finset.mem_range.mpr hs⟩⟩,
            Finset.mem_attach _ _, Subtype.ext hv.symm⟩)
      · exact False.elim (hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inr (Or.inr ⟨⟨j, hj⟩, t, Finset.mem_range.mpr ht, hv⟩)⟩))
    · rintro (hP | hQ)
      · obtain ⟨⟨⟨i, t⟩, hmem⟩, -, rfl⟩ := Finset.mem_image.mp hP
        rcases Finset.mem_product.mp hmem with ⟨hiI, ht⟩
        rcases Finset.mem_erase.mp ht with ⟨ht0, htr⟩
        have hvB := hP_pos_notB i t (Nat.pos_of_ne_zero ht0) (Finset.mem_range.mp htr)
        refine ⟨hvB, (hlt_iff hvB).mpr fun hS => ?_⟩
        rcases (Finset.mem_filter.mp hS).2 with
          ⟨i', _, _, heq, hi'I⟩ | ⟨_, _, _, heq, _⟩ | ⟨_, _, _, heq⟩
        · exact hi'I (Fin.ext (scVertP_inj' heq).1 ▸ hiI)
        · exact absurd heq (scVertP_ne_Q' _ _ _ _)
        · exact absurd heq (scVertP_ne_R' _ _ _ _)
      · obtain ⟨⟨⟨j, s⟩, hmem⟩, -, rfl⟩ := Finset.mem_image.mp hQ
        rcases Finset.mem_product.mp hmem with ⟨hjcov, hsr⟩
        have hvB := hQ_notB j s (Finset.mem_range.mp hsr)
        refine ⟨hvB, (hlt_iff hvB).mpr fun hS => ?_⟩
        rcases (Finset.mem_filter.mp hS).2 with
          ⟨_, _, _, heq, _⟩ | ⟨j', _, _, heq, hj'⟩ | ⟨_, _, _, heq⟩
        · exact absurd heq.symm (scVertP_ne_Q' _ _ _ _)
        · exact hj' (Fin.ext (scVertQ_inj' heq).1 ▸ hjcov)
        · exact absurd heq (scVertQ_ne_R' _ _ _ _)
  have hdisj : Disjoint affP affQ := by
    rw [Finset.disjoint_left]
    intro v hP hQ
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨_, -, heq⟩ := Finset.mem_image.mp hQ
    exact absurd (congrArg Subtype.val heq).symm (scVertP_ne_Q' _ _ _ _)
  have hP_card : affP.card = 3 * I.card := by
    rw [Finset.card_image_of_injective]
    · simp only [Finset.card_attach, Finset.card_product,
        Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega : 0 < 4)),
        Finset.card_range, Nat.mul_comm]
    · intro a b hab
      obtain ⟨hi, ht⟩ := scVertP_inj' (congrArg Subtype.val hab)
      exact Subtype.ext (Prod.ext (Fin.ext hi) ht)
  have hQ_card : affQ.card = 2 * covered.card := by
    rw [Finset.card_image_of_injective]
    · simp only [Finset.card_attach, Finset.card_product, Finset.card_range, Nat.mul_comm]
    · intro a b hab
      obtain ⟨hj, hs⟩ := scVertQ_inj' (congrArg Subtype.val hab)
      exact Subtype.ext (Prod.ext (Fin.ext hj) hs)
  rw [tmcvObj_eq_card_affectedVertices, haff_eq, Finset.card_union_of_disjoint hdisj,
    hP_card, hQ_card]

private lemma cliqueGraph_maxDegree_le (k : ℕ) : (cliqueGraph k).induced.maxDegree ≤ k := by
  refine (cliqueGraph k).induced.maxDegree_le_of_forall_degree_le k fun v => ?_
  have hle := SimpleGraph.degree_lt_card_verts (G := (cliqueGraph k).induced) v
  have hcard := cliqueGraph_card_vertices k
  omega

/-- Every instance produced by `vcToMaxDegTMCV` from a graph with `Δ ≤ 3` has `Δ ≤ 6`. -/
theorem vcToMaxDegTMCV_maxDegree_le_six {x : VertexCoverInstance}
    (hΔ : x.graph.induced.maxDegree ≤ 3) : (vcToMaxDegTMCV x).inst.maxDegree ≤ 6 := by
  unfold vcToMaxDegTMCV
  dsimp only
  split_ifs
  · rw [TMCVInstance.maxDegree_eq]; exact (cliqueGraph_maxDegree_le 3).trans (by omega)
  · rw [TMCVInstance.maxDegree_eq]; exact (cliqueGraph_maxDegree_le 3).trans (by omega)
  · rw [TMCVInstance.maxDegree_eq]; exact maxDegGadgetGraph_maxDegree_le_six hΔ

/-- Exact correctness of `vcToMaxDegTMCV` for every `VertexCoverInstance`. -/
theorem vcToMaxDegTMCV_mem_iff (x : VertexCoverInstance) :
    vcToMaxDegTMCV x ∈ TMCV ↔ x ∈ VertexCover := by
  unfold vcToMaxDegTMCV
  dsimp only
  set V := x.graph.distinctVertices
  set m := V.length
  set E := undirectedEdges x.graph
  have hmcard : x.graph.vertices.toFinset.card = m := x.graph.length_distinctVertices.symm
  rw [mem_VertexCover_iff_exists_card_le, hmcard]
  by_cases hmk : m < x.k
  · simp only [hmk, ↓reduceIte, not_le.mpr hmk, false_and, iff_false]
    exact fixedNoTMCV_notMem 3
  · simp only [hmk, ↓reduceIte, Nat.le_of_not_lt hmk, true_and]
    by_cases hE0 : (E.length == 0) = true
    · simp only [hE0, ↓reduceIte]
      have hElen : E.length = 0 := by simpa using hE0
      constructor
      · intro _
        refine ⟨∅, fun _ h => by simp at h, fun u hu v hv hadj => ?_, Nat.zero_le _⟩
        obtain ⟨i, hi, hVi⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.mpr hu)
        obtain ⟨j, hj, hVj⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.mpr hv)
        have hij : i ≠ j := fun h => hadj.ne (by subst h; exact hVi.symm.trans hVj)
        have hVi' : V.getD i 0 = u := by rw [List.getD_eq_getElem _ _ hi, hVi]
        have hVj' : V.getD j 0 = v := by rw [List.getD_eq_getElem _ _ hj, hVj]
        have hmemE : (min i j, max i j) ∈ E := by
          rw [mem_undirectedEdges_iff]
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · rw [min_eq_left hlt.le, max_eq_right hlt.le]
            have hadj' : x.graph.toSimpleGraph.Adj (V.getD i 0) (V.getD j 0) := by
              rw [hVi', hVj']; exact hadj
            exact ⟨hi, hj, hlt, (Graph.adjBool_eq_true_iff x.graph _ _).mpr hadj'⟩
          · rw [min_eq_right hgt.le, max_eq_left hgt.le]
            have hadj' : x.graph.toSimpleGraph.Adj (V.getD j 0) (V.getD i 0) := by
              rw [hVi', hVj']; exact hadj.symm
            exact ⟨hj, hi, hgt, (Graph.adjBool_eq_true_iff x.graph _ _).mpr hadj'⟩
        have hpos := List.length_pos_of_mem hmemE
        omega
      · intro _
        rw [mem_TMCV_iff]
        exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, Nat.zero_le _⟩
    · rw [Bool.eq_false_iff.mpr hE0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hk_le : x.k ≤ m := Nat.le_of_not_lt hmk
      dsimp only [maxDegGadget]
      rw [mem_TMCV_iff]
      constructor
      · rintro ⟨B, hB, hBb, hthr⟩
        have hobj := md_tmcvObj_eq x.graph x.k hB
        dsimp only at hobj
        rw [hobj] at hthr
        set I : Finset (Fin m) :=
          Finset.univ.filter fun i =>
            (⟨scVertP i.1 0, mdVertP_mem x.graph i.2 (by omega)⟩ :
              {v : ℕ // v ∈ (maxDegGadgetGraph x.graph).vertices}) ∈ B
        set covered : Finset (Fin E.length) :=
          Finset.univ.filter fun j =>
            ∃ i ∈ I, i.1 = (E.getD j.1 (0, 0)).1 ∨ i.1 = (E.getD j.1 (0, 0)).2
        have hI_le_B : I.card ≤ B.card :=
          Finset.card_le_card_of_injOn
            (fun i : Fin m => (⟨scVertP i.1 0, mdVertP_mem x.graph i.2 (by omega)⟩ :
              {v : ℕ // v ∈ (maxDegGadgetGraph x.graph).vertices}))
            (fun _ hi => (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h => Fin.ext (scVertP_inj' (congrArg Subtype.val h)).1)
        have hI_le_k : I.card ≤ x.k := hI_le_B.trans hBb
        have hcov_le : covered.card ≤ E.length := by
          have := Finset.card_le_univ covered; rwa [Fintype.card_fin] at this
        have hcov_eq : covered.card = E.length := by
          have hthr' : 3 * x.k + 2 * E.length ≤ 3 * I.card + 2 * covered.card := hthr
          omega
        have hall : ∀ j : Fin E.length, j ∈ covered := by
          have heq := Finset.eq_univ_of_card covered (by rw [Fintype.card_fin]; exact hcov_eq)
          intro j; rw [heq]; exact Finset.mem_univ j
        let S : Finset ℕ := I.image fun i => V.getD i.1 0
        refine ⟨S, fun v hv => ?_, fun u hu v hv hadj => ?_, Finset.card_image_le.trans hI_le_k⟩
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
          exact Graph.mem_distinctVertices.mp
            (by rw [List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem i.2)
        · obtain ⟨a, ha, hVa⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.mpr hu)
          obtain ⟨b, hb, hVb⟩ := List.getElem_of_mem (Graph.mem_distinctVertices.mpr hv)
          have hab : a ≠ b := fun h => hadj.ne (by subst h; exact hVa.symm.trans hVb)
          have hVa' : V.getD a 0 = u := by rw [List.getD_eq_getElem _ _ ha, hVa]
          have hVb' : V.getD b 0 = v := by rw [List.getD_eq_getElem _ _ hb, hVb]
          have hcase : ∀ p q : ℕ, p < m → q < m → p < q →
              x.graph.toSimpleGraph.Adj (V.getD p 0) (V.getD q 0) →
              V.getD p 0 ∈ S ∨ V.getD q 0 ∈ S := by
            intro p q hp hq hpq hadj'
            have hmemE : (p, q) ∈ E := (mem_undirectedEdges_iff x.graph (p, q)).mpr
              ⟨hp, hq, hpq, (Graph.adjBool_eq_true_iff x.graph _ _).mpr hadj'⟩
            obtain ⟨j, hj, hEj⟩ := List.getElem_of_mem hmemE
            obtain ⟨i, hiI, hi_eq⟩ := (Finset.mem_filter.mp (hall ⟨j, hj⟩)).2
            rw [List.getD_eq_getElem _ _ hj, hEj] at hi_eq
            rcases hi_eq with h1 | h2
            · exact Or.inl (Finset.mem_image.mpr ⟨i, hiI, by rw [h1]⟩)
            · exact Or.inr (Finset.mem_image.mpr ⟨i, hiI, by rw [h2]⟩)
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · rw [← hVa', ← hVb'] at hadj ⊢; exact hcase a b ha hb hlt hadj
          · rw [← hVa', ← hVb'] at hadj ⊢; exact (hcase b a hb ha hgt hadj.symm).symm
      · rintro ⟨S, -, hcov, hScard⟩
        let I₀ : Finset (Fin m) := Finset.univ.filter fun i => V.getD i.1 0 ∈ S
        have hI₀_le : I₀.card ≤ x.k := by
          refine (Finset.card_le_card_of_injOn (fun i : Fin m => V.getD i.1 0)
            (fun _ hi => (Finset.mem_filter.mp hi).2) fun a _ b _ hab => ?_).trans hScard
          dsimp only at hab
          rw [List.getD_eq_getElem _ _ a.2, List.getD_eq_getElem _ _ b.2] at hab
          exact Fin.ext ((List.Nodup.getElem_inj_iff x.graph.nodup_distinctVertices).mp hab)
        have hrem : x.k - I₀.card ≤ (Finset.univ \ I₀).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ I₀), Finset.card_univ,
            Fintype.card_fin]
          omega
        obtain ⟨extra, hex_sub, hex_card⟩ := Finset.exists_subset_card_eq hrem
        let I : Finset (Fin m) := I₀ ∪ extra
        have hdisj : Disjoint I₀ extra :=
          Finset.disjoint_left.mpr fun a ha hax => (Finset.mem_sdiff.mp (hex_sub hax)).2 ha
        have hI_card : I.card = x.k := by
          rw [Finset.card_union_of_disjoint hdisj, hex_card]; omega
        let B : Finset {v : ℕ // v ∈ (maxDegGadgetGraph x.graph).vertices} :=
          I.image fun i => ⟨scVertP i.1 0, mdVertP_mem x.graph i.2 (by omega)⟩
        have hB_sub : B ⊆ (maxDegGadget x.graph x.k).inst.candFinset := by
          intro v hv; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
          exact (TMCVInstance.mem_candFinset _ _).mpr
            (List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩)
        have hB_card : B.card ≤ x.k := by
          rw [Finset.card_image_of_injective _ (fun _ _ h =>
            Fin.ext (scVertP_inj' (congrArg Subtype.val h)).1), hI_card]
        refine ⟨B, hB_sub, hB_card, ?_⟩
        have hobj := md_tmcvObj_eq x.graph x.k hB_sub
        dsimp only at hobj
        change 3 * x.k + 2 * E.length ≤ tmcvObj (maxDegGadgetGraph x.graph).induced B
        rw [hobj]
        have hI_eq : (Finset.univ.filter fun i : Fin m =>
            (⟨scVertP i.1 0, mdVertP_mem x.graph i.2 (by omega)⟩ :
              {v : ℕ // v ∈ (maxDegGadgetGraph x.graph).vertices}) ∈ B) = I := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, Finset.mem_image]
          exact ⟨fun ⟨i', hi', heq⟩ => Fin.ext (scVertP_inj' (congrArg Subtype.val heq)).1 ▸ hi',
            fun hi => ⟨i, hi, rfl⟩⟩
        have hcov_eq : (Finset.univ.filter fun j : Fin E.length =>
            ∃ i ∈ I, i.1 = (E.getD j.1 (0, 0)).1 ∨ i.1 = (E.getD j.1 (0, 0)).2) = Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have he := undirectedEdges_getD_mem x.graph j.2
          set e := E.getD j.1 (0, 0)
          have hVe1 : V.getD e.1 0 ∈ x.graph.vertices :=
            Graph.mem_distinctVertices.mp
              (by rw [List.getD_eq_getElem _ _ he.1]; exact List.getElem_mem he.1)
          have hVe2 : V.getD e.2 0 ∈ x.graph.vertices :=
            Graph.mem_distinctVertices.mp
              (by rw [List.getD_eq_getElem _ _ he.2.1]; exact List.getElem_mem he.2.1)
          rcases hcov _ hVe1 _ hVe2
              ((Graph.adjBool_eq_true_iff x.graph _ _).mp he.2.2.2) with h1 | h2
          · exact ⟨⟨e.1, he.1⟩, Finset.mem_union_left extra
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩), Or.inl rfl⟩
          · exact ⟨⟨e.2, he.2.1⟩, Finset.mem_union_left extra
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩), Or.inr rfl⟩
        rw [hI_eq, hI_card, hcov_eq, Finset.card_univ, Fintype.card_fin]

end MaxDegreeGadget

end Papers.arxiv_2012_10036
