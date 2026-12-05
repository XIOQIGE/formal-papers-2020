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

public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import Papers.arxiv_2012_10036.Defs
public import Papers.arxiv_2012_10036.SetCoverGadget

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Pairing

/-!
# Prism-Minus-Edge Inapproximability Gadget for TMCV (`arXiv:2012.10036`)

Constructs the degeneracy-`3` amplification gadget `inapproxGadget L S r` used in the repaired
Theorem 3 (`Inapproximability.lean`): starting from the `3`-core Set Cover gadget (`P_i`, `Q_j`),
all non-membership element-cycle vertices (plus three dedicated dummy vertices per element) attach
to a single anchor vertex `R`, which in turn attaches to the missing rung `(T_{0,0}, T_{0,1})` of
a `3`-regular prism-minus-edge `C_L □ K_2 - {T_{0,0} T_{0,1}}`.
-/

public section

namespace Papers.arxiv_2012_10036

open Finset SimpleGraph Cslib.Complexity

section InapproxGadget

/-- Vertex code for set-clique node `P_{i, t}` (`0 ≤ t < 4`). -/
@[expose] def iaVertP (i t : ℕ) : ℕ := 4 * Nat.pair i t

/-- Vertex code for element-cycle node `Q_{j, i}` (`0 ≤ i < m₀ + 3`). -/
@[expose] def iaVertQ (j i : ℕ) : ℕ := 4 * Nat.pair j i + 1

/-- Vertex code for the single anchor vertex `R`. -/
@[expose] def iaVertR : ℕ := 2

/-- Vertex code for prism-minus-edge node `T_{a, b}` (`0 ≤ a < L`, `b < 2`). -/
@[expose] def iaVertT (a b : ℕ) : ℕ := 4 * Nat.pair a b + 3

private lemma iaVertP_inj {i₁ t₁ i₂ t₂ : ℕ} (h : iaVertP i₁ t₁ = iaVertP i₂ t₂) :
    i₁ = i₂ ∧ t₁ = t₂ := by
  simp only [iaVertP] at h
  exact Nat.pair_eq_pair.mp (by omega)

private lemma iaVertQ_inj {j₁ i₁ j₂ i₂ : ℕ} (h : iaVertQ j₁ i₁ = iaVertQ j₂ i₂) :
    j₁ = j₂ ∧ i₁ = i₂ := by
  simp only [iaVertQ] at h
  exact Nat.pair_eq_pair.mp (by omega)

private lemma iaVertT_inj {a₁ b₁ a₂ b₂ : ℕ} (h : iaVertT a₁ b₁ = iaVertT a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  simp only [iaVertT] at h
  exact Nat.pair_eq_pair.mp (by omega)

private lemma iaVertP_ne_Q (i t j l : ℕ) : iaVertP i t ≠ iaVertQ j l := by
  simp only [iaVertP, iaVertQ]; omega

private lemma iaVertP_ne_R (i t : ℕ) : iaVertP i t ≠ iaVertR := by
  simp only [iaVertP, iaVertR]; omega

private lemma iaVertP_ne_T (i t a b : ℕ) : iaVertP i t ≠ iaVertT a b := by
  simp only [iaVertP, iaVertT]; omega

private lemma iaVertQ_ne_R (j l : ℕ) : iaVertQ j l ≠ iaVertR := by
  simp only [iaVertQ, iaVertR]; omega

private lemma iaVertQ_ne_T (j l a b : ℕ) : iaVertQ j l ≠ iaVertT a b := by
  simp only [iaVertQ, iaVertT]; omega

private lemma iaVertR_ne_T (a b : ℕ) : iaVertR ≠ iaVertT a b := by
  simp only [iaVertR, iaVertT]; omega

private lemma cycSucc_eq_mod {m i : ℕ} (hi : i < m) :
    (if i + 1 == m then 0 else i + 1) = (i + 1) % m := by
  by_cases h : i + 1 = m
  · simp [h]
  · have hlt : i + 1 < m := by omega
    simp [h, Nat.mod_eq_of_lt hlt]

/-- The degeneracy-`3` prism-minus-edge amplification graph for Set Cover system `S` and prism
length `L`. -/
@[expose] def inapproxGadgetGraph (L : ℕ) (S : SetSystem) : Cslib.Complexity.Graph :=
  let U := setSystemGroundDistinct S
  let n := U.length
  let m₀ := S.sets.length
  let m := m₀ + 3
  let vertsP := (List.range m₀).flatMap fun i => (List.range 4).map fun t => iaVertP i t
  let vertsQ := (List.range n).flatMap fun j => (List.range m).map fun i => iaVertQ j i
  let vertsR := [iaVertR]
  let vertsT := (List.range L).flatMap fun a => (List.range 2).map fun b => iaVertT a b
  let edgesP := (List.range m₀).flatMap fun i =>
    (List.range 4).flatMap fun t₁ =>
      ((List.range 4).filter fun t₂ => decide (t₁ < t₂)).map fun t₂ =>
        (iaVertP i t₁, iaVertP i t₂)
  let edgesQ := (List.range n).flatMap fun j =>
    (List.range m).map fun i =>
      (iaVertQ j i, iaVertQ j (if i + 1 == m then 0 else i + 1))
  let edgesLink := (List.range n).flatMap fun j =>
    (List.range m).map fun i =>
      if decide (i < m₀) && decide (U.getD j 0 ∈ S.sets.getD i []) then
        (iaVertQ j i, iaVertP i 0)
      else (iaVertQ j i, iaVertR)
  let edgesTCycle := (List.range L).flatMap fun a =>
    (List.range 2).map fun b =>
      (iaVertT a b, iaVertT (if a + 1 == L then 0 else a + 1) b)
  let edgesTRung := ((List.range L).filter fun a => decide (1 ≤ a)).map fun a =>
    (iaVertT a 0, iaVertT a 1)
  let edgesTAnchor := [(iaVertR, iaVertT 0 0), (iaVertR, iaVertT 0 1)]
  ⟨vertsP ++ vertsQ ++ vertsR ++ vertsT,
    edgesP ++ edgesQ ++ edgesLink ++ edgesTCycle ++ edgesTRung ++ edgesTAnchor⟩

/-- The `TMCV` decision instance produced by the prism-minus-edge gadget with prism length `L`
and threshold `2 * L`. -/
@[expose] def inapproxGadget (L : ℕ) (S : SetSystem) (r : ℕ) : TMCVDecisionInstance :=
  let cands := (List.range S.sets.length).map fun i => iaVertP i 0
  ⟨⟨inapproxGadgetGraph L S, cands, r⟩, 2 * L⟩

/-! #### Vertex Membership and Adjacency Characterizations -/

private lemma mem_verts_ia_iff (L : ℕ) (S : SetSystem) (v : ℕ) :
    v ∈ (inapproxGadgetGraph L S).vertices ↔
      (∃ i < S.sets.length, ∃ t < 4, v = iaVertP i t) ∨
      (∃ j < (setSystemGroundDistinct S).length, ∃ i < S.sets.length + 3, v = iaVertQ j i) ∨
      v = iaVertR ∨
      (∃ a < L, ∃ b < 2, v = iaVertT a b) := by
  simp only [inapproxGadgetGraph, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range, List.mem_singleton, eq_comm, or_assoc]

private lemma iaVertP_mem {L : ℕ} {S : SetSystem} {i t : ℕ}
    (hi : i < S.sets.length) (ht : t < 4) :
    iaVertP i t ∈ (inapproxGadgetGraph L S).vertices :=
  (mem_verts_ia_iff L S _).mpr (Or.inl ⟨i, hi, t, ht, rfl⟩)

private lemma iaVertQ_mem {L : ℕ} {S : SetSystem} {j i : ℕ}
    (hj : j < (setSystemGroundDistinct S).length) (hi : i < S.sets.length + 3) :
    iaVertQ j i ∈ (inapproxGadgetGraph L S).vertices :=
  (mem_verts_ia_iff L S _).mpr (Or.inr (Or.inl ⟨j, hj, i, hi, rfl⟩))

private lemma iaVertR_mem (L : ℕ) (S : SetSystem) :
    iaVertR ∈ (inapproxGadgetGraph L S).vertices :=
  (mem_verts_ia_iff L S _).mpr (Or.inr (Or.inr (Or.inl rfl)))

private lemma iaVertT_mem {L : ℕ} {S : SetSystem} {a b : ℕ} (ha : a < L) (hb : b < 2) :
    iaVertT a b ∈ (inapproxGadgetGraph L S).vertices :=
  (mem_verts_ia_iff L S _).mpr (Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩)))

private lemma mem_edges_ia_iff (L : ℕ) (S : SetSystem) (u v : ℕ) :
    (u, v) ∈ (inapproxGadgetGraph L S).edges ↔
      (∃ i < S.sets.length, ∃ t₁ < 4, ∃ t₂ < 4, t₁ < t₂ ∧
        u = iaVertP i t₁ ∧ v = iaVertP i t₂) ∨
      (∃ j < (setSystemGroundDistinct S).length, ∃ i < S.sets.length + 3,
        u = iaVertQ j i ∧ v = iaVertQ j ((i + 1) % (S.sets.length + 3))) ∨
      (∃ j < (setSystemGroundDistinct S).length, ∃ i < S.sets.length,
        (setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i [] ∧
        u = iaVertQ j i ∧ v = iaVertP i 0) ∨
      (∃ j < (setSystemGroundDistinct S).length, ∃ i < S.sets.length + 3,
        ¬(i < S.sets.length ∧ (setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i []) ∧
        u = iaVertQ j i ∧ v = iaVertR) ∨
      (∃ a < L, ∃ b < 2, u = iaVertT a b ∧ v = iaVertT ((a + 1) % L) b) ∨
      (∃ a < L, 1 ≤ a ∧ u = iaVertT a 0 ∧ v = iaVertT a 1) ∨
      (u = iaVertR ∧ (v = iaVertT 0 0 ∨ v = iaVertT 0 1)) := by
  simp only [inapproxGadgetGraph, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · intro h
    rcases h with (((((hP | hQ) | hL) | hTC) | hTR) | hTA)
    · rcases hP with ⟨i, hi, t₁, ht₁, t₂, ⟨ht₂, hlt⟩, hu, hv⟩
      exact Or.inl ⟨i, hi, t₁, ht₁, t₂, ht₂, hlt, hu.symm, hv.symm⟩
    · rcases hQ with ⟨j, hj, i, hi, hu, hv⟩
      rw [cycSucc_eq_mod hi] at hv
      exact Or.inr (Or.inl ⟨j, hj, i, hi, hu.symm, hv.symm⟩)
    · rcases hL with ⟨j, hj, i, hi, heq⟩
      by_cases hcond :
          i < S.sets.length ∧ (setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i []
      · simp only [hcond.1, hcond.2, decide_true, Bool.and_self, ↓reduceIte, Prod.mk.injEq] at heq
        exact Or.inr (Or.inr (Or.inl ⟨j, hj, i, hcond.1, hcond.2, heq.1.symm, heq.2.symm⟩))
      · have hbf : (decide (i < S.sets.length) &&
            decide ((setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i [])) = false := by
          cases h1 : decide (i < S.sets.length) <;>
            cases h2 : decide ((setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i []) <;>
            simp_all
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, i, hi, hcond, heq.1.symm, heq.2.symm⟩)))
    · rcases hTC with ⟨a, ha, b, hb, hu, hv⟩
      rw [cycSucc_eq_mod ha] at hv
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, hu.symm, hv.symm⟩))))
    · rcases hTR with ⟨a, ⟨ha, ha1⟩, hu, hv⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, ha1, hu.symm, hv.symm⟩)))))
    · rcases hTA with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, Or.inl hv⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hu, Or.inr hv⟩)))))
  · intro h
    rcases h with hP | hQ | hLP | hLR | hTC | hTR | hTA
    · rcases hP with ⟨i, hi, t₁, ht₁, t₂, ht₂, hlt, hu, hv⟩
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        ⟨i, hi, t₁, ht₁, t₂, ⟨ht₂, hlt⟩, hu.symm, hv.symm⟩))))
    · rcases hQ with ⟨j, hj, i, hi, hu, hv⟩
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj, i, hi, hu.symm, ?_⟩))))
      rw [cycSucc_eq_mod hi, hv]
    · rcases hLP with ⟨j, hj, i, hi, hmem, hu, hv⟩
      refine Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj, i, by omega, ?_⟩)))
      simp only [hi, hmem, decide_true, Bool.and_self, ↓reduceIte, hu, hv]
    · rcases hLR with ⟨j, hj, i, hi, hnc, hu, hv⟩
      refine Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj, i, hi, ?_⟩)))
      have hbf : (decide (i < S.sets.length) &&
          decide ((setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i [])) = false := by
        cases h1 : decide (i < S.sets.length) <;>
          cases h2 : decide ((setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i []) <;>
          simp_all
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, hu, hv]
    · rcases hTC with ⟨a, ha, b, hb, hu, hv⟩
      refine Or.inl (Or.inl (Or.inr ⟨a, ha, b, hb, hu.symm, ?_⟩))
      rw [cycSucc_eq_mod ha, hv]
    · rcases hTR with ⟨a, ha, ha1, hu, hv⟩
      exact Or.inl (Or.inr ⟨a, ⟨ha, ha1⟩, hu.symm, hv.symm⟩)
    · rcases hTA with ⟨hu, hv | hv⟩
      · exact Or.inr (Or.inl ⟨hu, hv⟩)
      · exact Or.inr (Or.inr ⟨hu, hv⟩)

private lemma ia_adj_P_P {L : ℕ} {S : SetSystem} {i₁ t₁ i₂ t₂ : ℕ}
    (hi₁ : i₁ < S.sets.length) (ht₁ : t₁ < 4) (hi₂ : i₂ < S.sets.length) (ht₂ : t₂ < 4) :
    (inapproxGadgetGraph L S).induced.Adj
        ⟨iaVertP i₁ t₁, iaVertP_mem hi₁ ht₁⟩ ⟨iaVertP i₂ t₂, iaVertP_mem hi₂ ht₂⟩ ↔
      i₁ = i₂ ∧ t₁ ≠ t₂ := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  simp only [mem_edges_ia_iff, iaVertP_ne_Q, iaVertP_ne_R, iaVertP_ne_T,
    false_and, and_false, exists_false, or_false]
  constructor
  · rintro ⟨_, ⟨i, _, a, _, b, _, hlt, h1, h2⟩ | ⟨i, _, a, _, b, _, hlt, h1, h2⟩⟩
    · rcases iaVertP_inj h1 with ⟨rfl, rfl⟩
      rcases iaVertP_inj h2 with ⟨rfl, rfl⟩
      exact ⟨rfl, Nat.ne_of_lt hlt⟩
    · rcases iaVertP_inj h1 with ⟨rfl, rfl⟩
      rcases iaVertP_inj h2 with ⟨rfl, rfl⟩
      exact ⟨rfl, (Nat.ne_of_lt hlt).symm⟩
  · rintro ⟨rfl, hne⟩
    refine ⟨fun h => hne (iaVertP_inj h).2, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨i₁, hi₁, t₁, ht₁, t₂, ht₂, hlt, rfl, rfl⟩
    · exact Or.inr ⟨i₁, hi₁, t₂, ht₂, t₁, ht₁, hgt, rfl, rfl⟩

private lemma ia_adj_Q_Q {L : ℕ} {S : SetSystem} {j₁ i₁ j₂ i₂ : ℕ}
    (hj₁ : j₁ < (setSystemGroundDistinct S).length) (hi₁ : i₁ < S.sets.length + 3)
    (hj₂ : j₂ < (setSystemGroundDistinct S).length) (hi₂ : i₂ < S.sets.length + 3) :
    (inapproxGadgetGraph L S).induced.Adj
        ⟨iaVertQ j₁ i₁, iaVertQ_mem hj₁ hi₁⟩ ⟨iaVertQ j₂ i₂, iaVertQ_mem hj₂ hi₂⟩ ↔
      j₁ = j₂ ∧ ((i₁ + 1) % (S.sets.length + 3) = i₂ ∨
        (i₂ + 1) % (S.sets.length + 3) = i₁) := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  simp only [mem_edges_ia_iff, iaVertQ_ne_R, iaVertQ_ne_T,
    (iaVertP_ne_Q _ _ _ _).symm, and_false, exists_false, or_false, false_or]
  constructor
  · rintro ⟨_, ⟨j, _, i, _, h1, h2⟩ | ⟨j, _, i, _, h1, h2⟩⟩
    · rcases iaVertQ_inj h1 with ⟨rfl, rfl⟩
      rcases iaVertQ_inj h2 with ⟨rfl, rfl⟩
      exact ⟨rfl, Or.inl rfl⟩
    · rcases iaVertQ_inj h1 with ⟨rfl, rfl⟩
      rcases iaVertQ_inj h2 with ⟨rfl, rfl⟩
      exact ⟨rfl, Or.inr rfl⟩
  · rintro ⟨rfl, h | h⟩
    · refine ⟨fun heq => ?_, Or.inl ⟨j₁, hj₁, i₁, hi₁, rfl, by rw [h]⟩⟩
      have hi12 : i₁ = i₂ := (iaVertQ_inj heq).2
      rw [← hi12] at h
      have : (i₁ + 1) % (S.sets.length + 3) ≠ i₁ := by
        by_cases hlt : i₁ + 1 < S.sets.length + 3
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have heq' : i₁ + 1 = S.sets.length + 3 := by omega
          rw [heq', Nat.mod_self]; omega
      exact this h
    · refine ⟨fun heq => ?_, Or.inr ⟨j₁, hj₁, i₂, hi₂, rfl, by rw [h]⟩⟩
      have hi12 : i₁ = i₂ := (iaVertQ_inj heq).2
      rw [hi12] at h
      have : (i₂ + 1) % (S.sets.length + 3) ≠ i₂ := by
        by_cases hlt : i₂ + 1 < S.sets.length + 3
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have heq' : i₂ + 1 = S.sets.length + 3 := by omega
          rw [heq', Nat.mod_self]; omega
      exact this h

private lemma ia_adj_Q_P {L : ℕ} {S : SetSystem} {j l i t : ℕ}
    (hj : j < (setSystemGroundDistinct S).length) (hl : l < S.sets.length + 3)
    (hi : i < S.sets.length) (ht : t < 4) :
    (inapproxGadgetGraph L S).induced.Adj
        ⟨iaVertQ j l, iaVertQ_mem hj hl⟩ ⟨iaVertP i t, iaVertP_mem hi ht⟩ ↔
      l = i ∧ t = 0 ∧ (setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i [] := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  simp only [mem_edges_ia_iff, iaVertP_ne_Q, iaVertP_ne_R, iaVertP_ne_T, iaVertQ_ne_R, iaVertQ_ne_T,
    (iaVertP_ne_Q _ _ _ _).symm, false_and, and_false, exists_false, or_false, false_or]
  constructor
  · rintro ⟨_, j', _, i', _, hmem, h1, h2⟩
    rcases iaVertQ_inj h1 with ⟨rfl, rfl⟩
    rcases iaVertP_inj h2 with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, hmem⟩
  · rintro ⟨rfl, rfl, hmem⟩
    exact ⟨(iaVertP_ne_Q _ _ _ _).symm, j, hj, l, hi, hmem, rfl, rfl⟩

private lemma ia_adj_Q_R {L : ℕ} {S : SetSystem} {j i : ℕ}
    (hj : j < (setSystemGroundDistinct S).length) (hi : i < S.sets.length + 3) :
    (inapproxGadgetGraph L S).induced.Adj
        ⟨iaVertQ j i, iaVertQ_mem hj hi⟩ ⟨iaVertR, iaVertR_mem L S⟩ ↔
      ¬(i < S.sets.length ∧ (setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i []) := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  simp only [mem_edges_ia_iff, iaVertQ_ne_R, iaVertQ_ne_T, iaVertR_ne_T,
    (iaVertP_ne_Q _ _ _ _).symm, (iaVertP_ne_R _ _).symm, (iaVertQ_ne_R _ _).symm,
    false_and, and_false, exists_false, or_false, false_or]
  constructor
  · rintro ⟨_, j', _, i', _, hnc, h1, _⟩
    rcases iaVertQ_inj h1 with ⟨rfl, rfl⟩
    exact hnc
  · intro hnc
    exact ⟨iaVertQ_ne_R _ _, j, hj, i, hi, hnc, rfl, trivial⟩

private lemma ia_adj_T_T {L : ℕ} {S : SetSystem} (hL : 3 ≤ L) {a₁ b₁ a₂ b₂ : ℕ}
    (ha₁ : a₁ < L) (hb₁ : b₁ < 2) (ha₂ : a₂ < L) (hb₂ : b₂ < 2) :
    (inapproxGadgetGraph L S).induced.Adj
        ⟨iaVertT a₁ b₁, iaVertT_mem ha₁ hb₁⟩ ⟨iaVertT a₂ b₂, iaVertT_mem ha₂ hb₂⟩ ↔
      (b₁ = b₂ ∧ ((a₁ + 1) % L = a₂ ∨ (a₂ + 1) % L = a₁)) ∨
        (a₁ = a₂ ∧ 1 ≤ a₁ ∧ b₁ ≠ b₂) := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  simp only [mem_edges_ia_iff, (iaVertP_ne_T _ _ _ _).symm, (iaVertQ_ne_T _ _ _ _).symm,
    (iaVertR_ne_T _ _).symm, false_and, and_false, exists_false, or_false, false_or]
  constructor
  · rintro ⟨_, (⟨a, _, b, _, h1, h2⟩ | ⟨a, _, ha1, h1, h2⟩) |
        (⟨a, _, b, _, h1, h2⟩ | ⟨a, _, ha1, h1, h2⟩)⟩
    · rcases iaVertT_inj h1 with ⟨rfl, rfl⟩
      rcases iaVertT_inj h2 with ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, Or.inl rfl⟩
    · rcases iaVertT_inj h1 with ⟨rfl, rfl⟩
      rcases iaVertT_inj h2 with ⟨rfl, rfl⟩
      exact Or.inr ⟨rfl, ha1, by omega⟩
    · rcases iaVertT_inj h1 with ⟨rfl, rfl⟩
      rcases iaVertT_inj h2 with ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, Or.inr rfl⟩
    · rcases iaVertT_inj h1 with ⟨rfl, rfl⟩
      rcases iaVertT_inj h2 with ⟨rfl, rfl⟩
      exact Or.inr ⟨rfl, ha1, by omega⟩
  · rintro (⟨rfl, h | h⟩ | ⟨rfl, ha1, hne⟩)
    · refine ⟨fun heq => ?_, Or.inl (Or.inl ⟨a₁, ha₁, b₁, hb₁, rfl, by rw [h]⟩)⟩
      have ha12 : a₁ = a₂ := (iaVertT_inj heq).1
      rw [← ha12] at h
      have : (a₁ + 1) % L ≠ a₁ := by
        by_cases hlt : a₁ + 1 < L
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have heq' : a₁ + 1 = L := by omega
          rw [heq', Nat.mod_self]; omega
      exact this h
    · refine ⟨fun heq => ?_, Or.inr (Or.inl ⟨a₂, ha₂, b₁, hb₁, rfl, by rw [h]⟩)⟩
      have ha12 : a₁ = a₂ := (iaVertT_inj heq).1
      rw [ha12] at h
      have : (a₂ + 1) % L ≠ a₂ := by
        by_cases hlt : a₂ + 1 < L
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have heq' : a₂ + 1 = L := by omega
          rw [heq', Nat.mod_self]; omega
      exact this h
    · refine ⟨fun heq => hne (iaVertT_inj heq).2, ?_⟩
      have h01 : (b₁ = 0 ∧ b₂ = 1) ∨ (b₁ = 1 ∧ b₂ = 0) := by omega
      rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Or.inr ⟨a₁, ha₁, ha1, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨a₁, ha₁, ha1, rfl, rfl⟩)

private lemma ia_adj_T_R {L : ℕ} {S : SetSystem} {a b : ℕ} (ha : a < L) (hb : b < 2) :
    (inapproxGadgetGraph L S).induced.Adj
        ⟨iaVertT a b, iaVertT_mem ha hb⟩ ⟨iaVertR, iaVertR_mem L S⟩ ↔ a = 0 := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  simp only [mem_edges_ia_iff, iaVertR_ne_T, (iaVertP_ne_R _ _).symm, (iaVertP_ne_T _ _ _ _).symm,
    (iaVertQ_ne_R _ _).symm, (iaVertQ_ne_T _ _ _ _).symm, (iaVertR_ne_T _ _).symm,
    false_and, and_false, exists_false, or_false, false_or, true_and]
  constructor
  · rintro ⟨_, h | h⟩
    · exact (iaVertT_inj h).1
    · exact (iaVertT_inj h).1
  · rintro rfl
    refine ⟨(iaVertR_ne_T 0 b).symm, ?_⟩
    have hb' : b = 0 ∨ b = 1 := by omega
    rcases hb' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma ia_not_adj_P_R {L : ℕ} {S : SetSystem} {i t : ℕ}
    (hi : i < S.sets.length) (ht : t < 4) :
    ¬(inapproxGadgetGraph L S).induced.Adj
        ⟨iaVertP i t, iaVertP_mem hi ht⟩ ⟨iaVertR, iaVertR_mem L S⟩ := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  simp [mem_edges_ia_iff, iaVertP_ne_Q, iaVertP_ne_R, iaVertP_ne_T,
    (iaVertP_ne_R _ _).symm, (iaVertQ_ne_R _ _).symm]

private lemma ia_not_adj_P_T {L : ℕ} {S : SetSystem} {i t a b : ℕ}
    (hi : i < S.sets.length) (ht : t < 4) (ha : a < L) (hb : b < 2) :
    ¬(inapproxGadgetGraph L S).induced.Adj
        ⟨iaVertP i t, iaVertP_mem hi ht⟩ ⟨iaVertT a b, iaVertT_mem ha hb⟩ := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  simp [mem_edges_ia_iff, iaVertP_ne_Q, iaVertP_ne_R, iaVertP_ne_T,
    (iaVertP_ne_T _ _ _ _).symm, (iaVertQ_ne_T _ _ _ _).symm, (iaVertR_ne_T _ _).symm]

private lemma ia_not_adj_Q_T {L : ℕ} {S : SetSystem} {j i a b : ℕ}
    (hj : j < (setSystemGroundDistinct S).length) (hi : i < S.sets.length + 3)
    (ha : a < L) (hb : b < 2) :
    ¬(inapproxGadgetGraph L S).induced.Adj
        ⟨iaVertQ j i, iaVertQ_mem hj hi⟩ ⟨iaVertT a b, iaVertT_mem ha hb⟩ := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  simp [mem_edges_ia_iff, iaVertQ_ne_R, iaVertQ_ne_T,
    (iaVertP_ne_Q _ _ _ _).symm, (iaVertP_ne_T _ _ _ _).symm,
    (iaVertQ_ne_T _ _ _ _).symm, (iaVertR_ne_T _ _).symm]

/-! #### Degrees, Coreness, Degeneracy, and Size Bounds -/

private lemma ia_cycle_pred {m i : ℕ} (hm : 3 ≤ m) (hi : i < m) :
    ((i + m - 1) % m + 1) % m = i := by
  by_cases hi0 : i = 0
  · subst hi0
    have h1 : (0 + m - 1) % m = m - 1 := by
      rw [show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show m - 1 + 1 = m by omega, Nat.mod_self]
  · have h1 : (i + m - 1) % m = i - 1 := by
      have : i + m - 1 = (i - 1) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]

private lemma ia_cycle_ne {m i : ℕ} (hm : 3 ≤ m) (hi : i < m) :
    (i + 1) % m ≠ (i + m - 1) % m := by
  intro heq
  have h1 : ((i + 1) % m + 1) % m = ((i + m - 1) % m + 1) % m :=
    congrArg (fun z => (z + 1) % m) heq
  rw [ia_cycle_pred hm hi, Nat.mod_add_mod] at h1
  by_cases hlt : i + 2 < m
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · have h2 : i + 2 - m < m := by omega
    have h3 : (i + 2) % m = i + 2 - m := by
      conv_lhs => rw [show i + 2 = (i + 2 - m) + m by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    rw [h3] at h1; omega

private lemma ia_cycle_unique_pred {m i l : ℕ} (hm : 3 ≤ m) (hi : i < m) (hl : l < m)
    (h : (l + 1) % m = i) : l = (i + m - 1) % m := by
  by_cases hlt : l + 1 < m
  · rw [Nat.mod_eq_of_lt hlt] at h
    subst h
    have : l + 1 + m - 1 = l + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hl]
  · have hl' : l + 1 = m := by omega
    rw [hl', Nat.mod_self] at h
    subst h
    rw [show 0 + m - 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma ia_deg_Q {L : ℕ} {S : SetSystem} {j i : ℕ}
    (hj : j < (setSystemGroundDistinct S).length) (hi : i < S.sets.length + 3) :
    (inapproxGadgetGraph L S).induced.degree ⟨iaVertQ j i, iaVertQ_mem hj hi⟩ = 3 := by
  let G := (inapproxGadgetGraph L S).induced
  let m := S.sets.length + 3
  have hm : 3 ≤ m := by omega
  let qN : {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    ⟨iaVertQ j ((i + 1) % m), iaVertQ_mem hj (Nat.mod_lt _ (by omega))⟩
  let qP : {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    ⟨iaVertQ j ((i + m - 1) % m), iaVertQ_mem hj (Nat.mod_lt _ (by omega))⟩
  let lk : {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    if h : i < S.sets.length ∧ (setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i [] then
      ⟨iaVertP i 0, iaVertP_mem h.1 (by omega)⟩
    else ⟨iaVertR, iaVertR_mem L S⟩
  have hnb : G.neighborFinset ⟨iaVertQ j i, iaVertQ_mem hj hi⟩ = {qN, qP, lk} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      rcases (mem_verts_ia_iff L S w.1).mp w.2 with ⟨i', hi', t', ht', hw⟩ |
          ⟨j', hj', i', hi', hw⟩ | hw | ⟨a', ha', b', hb', hw⟩
      · have hw' : w = ⟨iaVertP i' t', iaVertP_mem hi' ht'⟩ := Subtype.ext hw
        rw [hw'] at hadj
        rcases (ia_adj_Q_P hj hi hi' ht').mp hadj with ⟨rfl, rfl, hmem⟩
        right; right
        have hcond : i < S.sets.length ∧
            (setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i [] := ⟨hi', hmem⟩
        simp only [lk, hcond]
        exact hw'
      · have hw' : w = ⟨iaVertQ j' i', iaVertQ_mem hj' hi'⟩ := Subtype.ext hw
        rw [hw'] at hadj
        rcases (ia_adj_Q_Q hj hi hj' hi').mp hadj with ⟨rfl, h1 | h2⟩
        · left; exact Subtype.ext (by rw [hw, ← h1])
        · right; left
          exact Subtype.ext (by rw [hw, ia_cycle_unique_pred hm hi hi' h2])
      · have hw' : w = ⟨iaVertR, iaVertR_mem L S⟩ := Subtype.ext hw
        rw [hw'] at hadj
        have hnc := (ia_adj_Q_R hj hi).mp hadj
        right; right
        simp only [lk, hnc, ↓reduceDIte]
        exact hw'
      · have hw' : w = ⟨iaVertT a' b', iaVertT_mem ha' hb'⟩ := Subtype.ext hw
        rw [hw'] at hadj
        exact absurd hadj (ia_not_adj_Q_T hj hi ha' hb')
    · rintro (rfl | rfl | rfl)
      · exact (ia_adj_Q_Q hj hi hj (Nat.mod_lt _ (by omega))).mpr ⟨rfl, Or.inl rfl⟩
      · exact (ia_adj_Q_Q hj hi hj (Nat.mod_lt _ (by omega))).mpr
          ⟨rfl, Or.inr (ia_cycle_pred hm hi)⟩
      · by_cases hc : i < S.sets.length ∧ (setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i []
        · simp only [lk, hc]
          exact (ia_adj_Q_P hj hi hc.1 (by omega)).mpr ⟨rfl, rfl, hc.2⟩
        · simp only [lk, hc, ↓reduceDIte]
          exact (ia_adj_Q_R hj hi).mpr hc
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb]
  have h12 : qN ≠ qP := fun h => ia_cycle_ne hm hi (iaVertQ_inj (congrArg Subtype.val h)).2
  have h13 : qN ≠ lk := by
    intro h; have hv := congrArg Subtype.val h
    by_cases hc : i < S.sets.length ∧ (setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i []
    · simp only [lk, hc] at hv; exact (iaVertP_ne_Q _ _ _ _).symm hv
    · simp only [lk, hc, ↓reduceDIte] at hv; exact iaVertQ_ne_R _ _ hv
  have h23 : qP ≠ lk := by
    intro h; have hv := congrArg Subtype.val h
    by_cases hc : i < S.sets.length ∧ (setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i []
    · simp only [lk, hc] at hv; exact (iaVertP_ne_Q _ _ _ _).symm hv
    · simp only [lk, hc, ↓reduceDIte] at hv; exact iaVertQ_ne_R _ _ hv
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

private lemma ia_deg_T {L : ℕ} {S : SetSystem} (hL : 3 ≤ L) {a b : ℕ} (ha : a < L) (hb : b < 2) :
    (inapproxGadgetGraph L S).induced.degree ⟨iaVertT a b, iaVertT_mem ha hb⟩ = 3 := by
  let G := (inapproxGadgetGraph L S).induced
  let tN : {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    ⟨iaVertT ((a + 1) % L) b, iaVertT_mem (Nat.mod_lt _ (by omega)) hb⟩
  let tP : {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    ⟨iaVertT ((a + L - 1) % L) b, iaVertT_mem (Nat.mod_lt _ (by omega)) hb⟩
  let tO : {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    if a = 0 then ⟨iaVertR, iaVertR_mem L S⟩
    else ⟨iaVertT a (1 - b), iaVertT_mem ha (by omega)⟩
  have hnb : G.neighborFinset ⟨iaVertT a b, iaVertT_mem ha hb⟩ = {tN, tP, tO} := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      rcases (mem_verts_ia_iff L S w.1).mp w.2 with ⟨i', hi', t', ht', hw⟩ |
          ⟨j', hj', i', hi', hw⟩ | hw | ⟨a', ha', b', hb', hw⟩
      · have hw' : w = ⟨iaVertP i' t', iaVertP_mem hi' ht'⟩ := Subtype.ext hw
        rw [hw'] at hadj; exact absurd hadj.symm (ia_not_adj_P_T hi' ht' ha hb)
      · have hw' : w = ⟨iaVertQ j' i', iaVertQ_mem hj' hi'⟩ := Subtype.ext hw
        rw [hw'] at hadj; exact absurd hadj.symm (ia_not_adj_Q_T hj' hi' ha hb)
      · have hw' : w = ⟨iaVertR, iaVertR_mem L S⟩ := Subtype.ext hw
        rw [hw'] at hadj
        have ha0 := (ia_adj_T_R ha hb).mp hadj
        right; right; simp [tO, ha0, hw']
      · have hw' : w = ⟨iaVertT a' b', iaVertT_mem ha' hb'⟩ := Subtype.ext hw
        rw [hw'] at hadj
        rcases (ia_adj_T_T hL ha hb ha' hb').mp hadj with ⟨rfl, h1 | h2⟩ | ⟨rfl, ha1, hne⟩
        · left; exact Subtype.ext (by rw [hw, ← h1])
        · right; left; exact Subtype.ext (by rw [hw, ia_cycle_unique_pred hL ha ha' h2])
        · right; right
          have ha0 : a ≠ 0 := by omega
          have hb'eq : b' = 1 - b := by omega
          simp [tO, ha0, hw', hb'eq]
    · rintro (rfl | rfl | rfl)
      · exact (ia_adj_T_T hL ha hb (Nat.mod_lt _ (by omega)) hb).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
      · exact (ia_adj_T_T hL ha hb (Nat.mod_lt _ (by omega)) hb).mpr
          (Or.inl ⟨rfl, Or.inr (ia_cycle_pred hL ha)⟩)
      · by_cases ha0 : a = 0
        · subst ha0
          simp only [tO, ↓reduceIte]
          exact (ia_adj_T_R ha hb).mpr rfl
        · simp only [tO, ha0, ↓reduceIte]
          exact (ia_adj_T_T hL ha hb ha (by omega)).mpr (Or.inr ⟨rfl, by omega, by omega⟩)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb]
  have h12 : tN ≠ tP := fun h => ia_cycle_ne hL ha (iaVertT_inj (congrArg Subtype.val h)).1
  have h13 : tN ≠ tO := by
    intro h; have hv := congrArg Subtype.val h
    by_cases ha0 : a = 0
    · simp only [tO, ha0, ↓reduceIte] at hv; exact (iaVertR_ne_T _ _).symm hv
    · simp only [tO, ha0, ↓reduceIte] at hv
      have := (iaVertT_inj hv).2; omega
  have h23 : tP ≠ tO := by
    intro h; have hv := congrArg Subtype.val h
    by_cases ha0 : a = 0
    · simp only [tO, ha0, ↓reduceIte] at hv; exact (iaVertR_ne_T _ _).symm hv
    · simp only [tO, ha0, ↓reduceIte] at hv
      have := (iaVertT_inj hv).2; omega
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

private lemma ia_three_le_deg_P {L : ℕ} {S : SetSystem} {i t : ℕ}
    (hi : i < S.sets.length) (ht : t < 4) :
    3 ≤ (inapproxGadgetGraph L S).induced.degree ⟨iaVertP i t, iaVertP_mem hi ht⟩ := by
  let G := (inapproxGadgetGraph L S).induced
  let mates : Finset {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    ((Finset.range 4).erase t).attach.image fun s =>
      ⟨iaVertP i s.1, iaVertP_mem hi (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩
  have hsub : mates ⊆ G.neighborFinset ⟨iaVertP i t, iaVertP_mem hi ht⟩ := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨⟨s, hs⟩, -, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact (ia_adj_P_P hi ht hi (Finset.mem_range.mp (Finset.mem_erase.mp hs).2)).mpr
      ⟨rfl, (Finset.mem_erase.mp hs).1.symm⟩
  have hcard : mates.card = 3 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_range.mpr ht),
        Finset.card_range]
    · intro a b h
      exact Subtype.ext (iaVertP_inj (congrArg Subtype.val h)).2
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact hcard ▸ Finset.card_le_card hsub

private lemma ia_three_le_deg_R {L : ℕ} {S : SetSystem}
    (hn : 0 < (setSystemGroundDistinct S).length) :
    3 ≤ (inapproxGadgetGraph L S).induced.degree ⟨iaVertR, iaVertR_mem L S⟩ := by
  let G := (inapproxGadgetGraph L S).induced
  let m₀ := S.sets.length
  let q0 : {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    ⟨iaVertQ 0 m₀, iaVertQ_mem hn (by omega)⟩
  let q1 : {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    ⟨iaVertQ 0 (m₀ + 1), iaVertQ_mem hn (by omega)⟩
  let q2 : {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    ⟨iaVertQ 0 (m₀ + 2), iaVertQ_mem hn (by omega)⟩
  have hsub : ({q0, q1, q2} : Finset _) ⊆ G.neighborFinset ⟨iaVertR, iaVertR_mem L S⟩ := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ((ia_adj_Q_R hn (by omega)).mpr (fun h => by omega)).symm
    · exact ((ia_adj_Q_R hn (by omega)).mpr (fun h => by omega)).symm
    · exact ((ia_adj_Q_R hn (by omega)).mpr (fun h => by omega)).symm
  have h01 : q0 ≠ q1 := fun h => by have := (iaVertQ_inj (congrArg Subtype.val h)).2; omega
  have h02 : q0 ≠ q2 := fun h => by have := (iaVertQ_inj (congrArg Subtype.val h)).2; omega
  have h12 : q1 ≠ q2 := fun h => by have := (iaVertQ_inj (congrArg Subtype.val h)).2; omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard : ({q0, q1, q2} : Finset _).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  exact hcard ▸ Finset.card_le_card hsub

/-- Every vertex of `inapproxGadgetGraph L S` has exact coreness `3` whenever `n > 0` and
`L ≥ 3`. -/
theorem inapproxGadget_coreness {L : ℕ} {S : SetSystem}
    (hn : 0 < (setSystemGroundDistinct S).length) (hL : 3 ≤ L)
    (v : {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices}) :
    coreness (inapproxGadgetGraph L S).induced v = 3 := by
  let G := (inapproxGadgetGraph L S).induced
  have hge3 : 3 ≤ coreness G v := by
    rw [← mem_kCoreVerts_iff_le_coreness]
    have hall : (Finset.univ : Finset _) ⊆ kCoreVerts G 3 := by
      refine subset_kCoreVerts_of_minDegree fun u _ => ?_
      have hfilt : Finset.univ.filter (G.Adj u) = G.neighborFinset u := by
        ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree]
      rcases (mem_verts_ia_iff L S u.1).mp u.2 with ⟨i, hi, t, ht, hu⟩ |
          ⟨j, hj, i, hi, hu⟩ | hu | ⟨a, ha, b, hb, hu⟩
      · have hu' : u = ⟨iaVertP i t, iaVertP_mem hi ht⟩ := Subtype.ext hu
        rw [hu']; exact ia_three_le_deg_P hi ht
      · have hu' : u = ⟨iaVertQ j i, iaVertQ_mem hj hi⟩ := Subtype.ext hu
        rw [hu']; exact (ia_deg_Q hj hi).ge
      · have hu' : u = ⟨iaVertR, iaVertR_mem L S⟩ := Subtype.ext hu
        rw [hu']; exact ia_three_le_deg_R hn
      · have hu' : u = ⟨iaVertT a b, iaVertT_mem ha hb⟩ := Subtype.ext hu
        rw [hu']; exact (ia_deg_T hL ha hb).ge
    exact hall (Finset.mem_univ v)
  have hdeg3 : G.IsSubgraphDegenerate 3 := by
    rw [SimpleGraph.isSubgraphDegenerate_iff_forall_induce]
    intro T hT
    by_cases hQT : ∃ u ∈ T,
        (∃ j < (setSystemGroundDistinct S).length, ∃ i < S.sets.length + 3, u.1 = iaVertQ j i) ∨
        (∃ a < L, ∃ b < 2, u.1 = iaVertT a b)
    · rcases hQT with ⟨u, huT, ⟨j, hj, i, hi, hu⟩ | ⟨a, ha, b, hb, hu⟩⟩
      · refine ⟨⟨u, huT⟩, ?_⟩
        have hu' : u = ⟨iaVertQ j i, iaVertQ_mem hj hi⟩ := Subtype.ext hu
        calc (G.induce (T : Set _)).degree ⟨u, huT⟩ ≤ G.degree u := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree,
                ← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_le_card_of_injOn Subtype.val
                (fun w hw => Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset G u w.1).mpr
                  ((SimpleGraph.mem_neighborFinset _ ⟨u, huT⟩ w).mp hw)))
                (fun _ _ _ _ h => Subtype.ext h)
          _ = 3 := by rw [hu']; exact ia_deg_Q hj hi
      · refine ⟨⟨u, huT⟩, ?_⟩
        have hu' : u = ⟨iaVertT a b, iaVertT_mem ha hb⟩ := Subtype.ext hu
        calc (G.induce (T : Set _)).degree ⟨u, huT⟩ ≤ G.degree u := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree,
                ← SimpleGraph.card_neighborFinset_eq_degree]
              exact Finset.card_le_card_of_injOn Subtype.val
                (fun w hw => Finset.mem_coe.mpr ((SimpleGraph.mem_neighborFinset G u w.1).mpr
                  ((SimpleGraph.mem_neighborFinset _ ⟨u, huT⟩ w).mp hw)))
                (fun _ _ _ _ h => Subtype.ext h)
          _ = 3 := by rw [hu']; exact ia_deg_T hL ha hb
    · push Not at hQT
      by_cases hP : ∃ u ∈ T, ∃ i < S.sets.length, ∃ t < 4, u.1 = iaVertP i t
      · rcases hP with ⟨u, huT, i, hi, t, ht, hu⟩
        refine ⟨⟨u, huT⟩, ?_⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hu' : u = ⟨iaVertP i t, iaVertP_mem hi ht⟩ := Subtype.ext hu
        let mates : Finset {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
          ((Finset.range 4).erase t).attach.image fun s =>
            ⟨iaVertP i s.1, iaVertP_mem hi (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩
        have hcard : mates.card = 3 := by
          rw [Finset.card_image_of_injective]
          · rw [Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_range.mpr ht),
              Finset.card_range]
          · intro a b h; exact Subtype.ext (iaVertP_inj (congrArg Subtype.val h)).2
        refine (Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_)
          (fun _ _ _ _ h => Subtype.ext h)).trans hcard.le
        have hadj : G.Adj u w.1 := (SimpleGraph.mem_neighborFinset _ ⟨u, huT⟩ w).mp hw
        rcases (mem_verts_ia_iff L S w.1.1).mp w.1.2 with ⟨i', hi', t', ht', hw'⟩ |
            ⟨j', hj', i', hi', hw'⟩ | hw' | ⟨a', ha', b', hb', hw'⟩
        · have hw'' : w.1 = ⟨iaVertP i' t', iaVertP_mem hi' ht'⟩ := Subtype.ext hw'
          rw [hu', hw''] at hadj
          rcases (ia_adj_P_P hi ht hi' ht').mp hadj with ⟨rfl, hne⟩
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨⟨t', Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_range.mpr ht'⟩⟩,
              Finset.mem_attach _ _, hw''.symm⟩)
        · exact absurd hw' ((hQT w.1 w.2).1 j' hj' i' hi')
        · have hw'' : w.1 = ⟨iaVertR, iaVertR_mem L S⟩ := Subtype.ext hw'
          rw [hu', hw''] at hadj
          exact absurd hadj (ia_not_adj_P_R hi ht)
        · exact absurd hw' ((hQT w.1 w.2).2 a' ha' b' hb')
      · push Not at hP
        obtain ⟨u, huT⟩ := hT
        have huR : u.1 = iaVertR := by
          rcases (mem_verts_ia_iff L S u.1).mp u.2 with ⟨i, hi, t, ht, hu⟩ |
              ⟨j, hj, i, hi, hu⟩ | hu | ⟨a, ha, b, hb, hu⟩
          · exact absurd hu (hP u huT i hi t ht)
          · exact absurd hu ((hQT u huT).1 j hj i hi)
          · exact hu
          · exact absurd hu ((hQT u huT).2 a ha b hb)
        refine ⟨⟨u, huT⟩, ?_⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hempty : (G.induce (T : Set _)).neighborFinset ⟨u, huT⟩ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          have hadj : G.Adj u w.1 := (SimpleGraph.mem_neighborFinset _ ⟨u, huT⟩ w).mp hw
          have hwR : w.1.1 = iaVertR := by
            rcases (mem_verts_ia_iff L S w.1.1).mp w.1.2 with ⟨i, hi, t, ht, h⟩ |
                ⟨j, hj, i, hi, h⟩ | h | ⟨a, ha, b, hb, h⟩
            · exact absurd h (hP w.1 w.2 i hi t ht)
            · exact absurd h ((hQT w.1 w.2).1 j hj i hi)
            · exact h
            · exact absurd h ((hQT w.1 w.2).2 a ha b hb)
          exact hadj.ne (Subtype.ext (huR.trans hwR.symm))
        rw [hempty, Finset.card_empty]
        omega
  have hle3 : coreness G v ≤ 3 := by
    have hsup : coreness G v ≤ G.degeneracy := by
      rw [degeneracy_eq_sup_coreness]
      exact Finset.le_sup (f := coreness G) (Finset.mem_univ v)
    exact hsup.trans hdeg3.degeneracy_le
  exact le_antisymm hle3 hge3

/-- Threshold of `inapproxGadget L S r` is `2 * L`. -/
theorem inapproxGadget_threshold (L : ℕ) (S : SetSystem) (r : ℕ) :
    (inapproxGadget L S r).threshold = 2 * L := rfl

/-- The prism-minus-edge gadget has exact degeneracy `3` whenever `n > 0` and `L ≥ 3`. -/
theorem inapproxGadget_degeneracy {L : ℕ} {S : SetSystem} (r : ℕ)
    (hn : 0 < (setSystemGroundDistinct S).length) (hL : 3 ≤ L) :
    (inapproxGadget L S r).inst.degeneracy = 3 := by
  dsimp only [inapproxGadget]
  rw [TMCVInstance.degeneracy_eq, degeneracy_eq_sup_coreness]
  have hne : (Finset.univ : Finset {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices}).Nonempty :=
    ⟨⟨iaVertR, iaVertR_mem L S⟩, Finset.mem_univ _⟩
  have hfn : coreness (inapproxGadgetGraph L S).induced = fun _ => 3 :=
    funext (inapproxGadget_coreness hn hL)
  rw [hfn, Finset.sup_const hne]

/-- Exact vertex count of `inapproxGadget L S r`. -/
theorem inapproxGadget_numVertices (L : ℕ) (S : SetSystem) (r : ℕ) :
    (inapproxGadget L S r).inst.numVertices =
      4 * S.sets.length + (S.sets.length + 3) * (setSystemGroundDistinct S).length + 1 + 2 * L := by
  dsimp only [inapproxGadget]
  rw [TMCVInstance.numVertices_eq]
  let m₀ := S.sets.length
  let n := (setSystemGroundDistinct S).length
  let m := m₀ + 3
  let sP : Finset {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    ((Finset.range m₀ ×ˢ Finset.range 4).attach).image fun p =>
      ⟨iaVertP p.1.1 p.1.2,
        iaVertP_mem (Finset.mem_range.mp (Finset.mem_product.mp p.2).1)
          (Finset.mem_range.mp (Finset.mem_product.mp p.2).2)⟩
  let sQ : Finset {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    ((Finset.range n ×ˢ Finset.range m).attach).image fun p =>
      ⟨iaVertQ p.1.1 p.1.2,
        iaVertQ_mem (Finset.mem_range.mp (Finset.mem_product.mp p.2).1)
          (Finset.mem_range.mp (Finset.mem_product.mp p.2).2)⟩
  let sR : Finset {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    {⟨iaVertR, iaVertR_mem L S⟩}
  let sT : Finset {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    ((Finset.range L ×ˢ Finset.range 2).attach).image fun p =>
      ⟨iaVertT p.1.1 p.1.2,
        iaVertT_mem (Finset.mem_range.mp (Finset.mem_product.mp p.2).1)
          (Finset.mem_range.mp (Finset.mem_product.mp p.2).2)⟩
  have huniv : (Finset.univ : Finset _) = ((sP ∪ sQ) ∪ sR) ∪ sT := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    rcases (mem_verts_ia_iff L S v.1).mp v.2 with ⟨i, hi, t, ht, hv⟩ |
        ⟨j, hj, i, hi, hv⟩ | hv | ⟨a, ha, b, hb, hv⟩
    · left; left; left
      exact Finset.mem_image.mpr ⟨⟨(i, t), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr ht⟩⟩,
        Finset.mem_attach _ _, Subtype.ext hv.symm⟩
    · left; left; right
      exact Finset.mem_image.mpr ⟨⟨(j, i), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hi⟩⟩,
        Finset.mem_attach _ _, Subtype.ext hv.symm⟩
    · left; right
      exact Finset.mem_singleton.mpr (Subtype.ext hv)
    · right
      exact Finset.mem_image.mpr ⟨⟨(a, b), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩⟩,
        Finset.mem_attach _ _, Subtype.ext hv.symm⟩
  have hdPQ : Disjoint sP sQ := Finset.disjoint_left.mpr fun v hvP hvQ => by
    rcases Finset.mem_image.mp hvP with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp hvQ with ⟨q, _, hEq⟩
    exact (iaVertP_ne_Q _ _ _ _).symm (congrArg Subtype.val hEq)
  have hdPQR : Disjoint (sP ∪ sQ) sR := Finset.disjoint_left.mpr fun v hvPQ hvR => by
    rw [Finset.mem_singleton] at hvR; subst hvR
    rcases Finset.mem_union.mp hvPQ with hvP | hvQ
    · rcases Finset.mem_image.mp hvP with ⟨p, _, hEq⟩
      exact iaVertP_ne_R _ _ (congrArg Subtype.val hEq)
    · rcases Finset.mem_image.mp hvQ with ⟨q, _, hEq⟩
      exact iaVertQ_ne_R _ _ (congrArg Subtype.val hEq)
  have hdPQRT : Disjoint ((sP ∪ sQ) ∪ sR) sT := Finset.disjoint_left.mpr fun v hv hvT => by
    rcases Finset.mem_image.mp hvT with ⟨q, _, rfl⟩
    rcases Finset.mem_union.mp hv with hvPQ | hvR
    · rcases Finset.mem_union.mp hvPQ with hvP | hvQ
      · rcases Finset.mem_image.mp hvP with ⟨p, _, hEq⟩
        exact iaVertP_ne_T _ _ _ _ (congrArg Subtype.val hEq)
      · rcases Finset.mem_image.mp hvQ with ⟨p, _, hEq⟩
        exact iaVertQ_ne_T _ _ _ _ (congrArg Subtype.val hEq)
    · exact iaVertR_ne_T _ _ (congrArg Subtype.val (Finset.mem_singleton.mp hvR).symm)
  have hcP : sP.card = 4 * m₀ := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_product, Finset.card_range, Finset.card_range]; ring
    · intro a b h
      rcases iaVertP_inj (congrArg Subtype.val h) with ⟨h1, h2⟩
      exact Subtype.ext (Prod.ext h1 h2)
  have hcQ : sQ.card = m * n := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_product, Finset.card_range, Finset.card_range]; ring
    · intro a b h
      rcases iaVertQ_inj (congrArg Subtype.val h) with ⟨h1, h2⟩
      exact Subtype.ext (Prod.ext h1 h2)
  have hcT : sT.card = 2 * L := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_product, Finset.card_range, Finset.card_range]; ring
    · intro a b h
      rcases iaVertT_inj (congrArg Subtype.val h) with ⟨h1, h2⟩
      exact Subtype.ext (Prod.ext h1 h2)
  rw [← Finset.card_univ, huniv, Finset.card_union_of_disjoint hdPQRT,
    Finset.card_union_of_disjoint hdPQR, Finset.card_union_of_disjoint hdPQ,
    hcP, hcQ, Finset.card_singleton, hcT]

/-- Edge count upper bound `|E| ≤ 3 |V|` from degeneracy `3`. -/
theorem inapproxGadget_numEdges_le {L : ℕ} {S : SetSystem} (r : ℕ)
    (hn : 0 < (setSystemGroundDistinct S).length) (hL : 3 ≤ L) :
    (inapproxGadget L S r).inst.numEdges ≤ 3 * (inapproxGadget L S r).inst.numVertices := by
  classical
  dsimp only [inapproxGadget]
  rw [TMCVInstance.numEdges_eq, TMCVInstance.numVertices_eq]
  have hdeg : (inapproxGadgetGraph L S).induced.degeneracy = 3 := by
    simpa [TMCVInstance.degeneracy_eq, inapproxGadget] using inapproxGadget_degeneracy r hn hL
  have his : (inapproxGadgetGraph L S).induced.IsDegenerate 3 :=
    hdeg ▸ SimpleGraph.isDegenerate_degeneracy_of_finite _
  exact his.card_edgeFinset_le

/-! #### YES and NO Objective Bounds -/

/-- YES completeness: if `(S, r) ∈ SetCover`, then `2 * L ≤ (inapproxGadget L S r).inst.opt`. -/
theorem inapproxGadget_yes {L : ℕ} {S : SetSystem} {r : ℕ}
    (hSC : (S, r) ∈ SetCover) (hn : 0 < (setSystemGroundDistinct S).length) (hL : 3 ≤ L) :
    2 * L ≤ (inapproxGadget L S r).inst.opt := by
  dsimp only [inapproxGadget]
  rw [TMCVInstance.opt_eq, le_tmcvOpt_iff]
  rcases mem_SetCover_iff.mp hSC with ⟨I, hcov, hIr⟩
  let G := (inapproxGadgetGraph L S).induced
  let B : Finset {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    I.image fun i => ⟨iaVertP i.1 0, iaVertP_mem i.2 (by omega)⟩
  have hBΓ : B ⊆ (⟨inapproxGadgetGraph L S,
      (List.range S.sets.length).map fun i => iaVertP i 0, r⟩ : TMCVInstance).candFinset := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
    rw [TMCVInstance.mem_candFinset]
    exact List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩
  have hBr : B.card ≤ r := Finset.card_image_le.trans hIr
  refine ⟨B, hBΓ, hBr, ?_⟩
  let K3 := kCoreVerts (deleteGraph G B) 3
  have hP0_mem_B : ∀ i ∈ I, ⟨iaVertP i.1 0, iaVertP_mem i.2 (by omega)⟩ ∈ B :=
    fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have hQ_notMem_B : ∀ {j : ℕ} (hj : j < (setSystemGroundDistinct S).length)
      {i : ℕ} (hi : i < S.sets.length + 3),
      ⟨iaVertQ j i, iaVertQ_mem hj hi⟩ ∉ B := by
    intro j hj i hi hmem
    rcases Finset.mem_image.mp hmem with ⟨i', _, hEq⟩
    exact iaVertP_ne_Q _ _ _ _ (congrArg Subtype.val hEq)
  have hR_notMem_B : ⟨iaVertR, iaVertR_mem L S⟩ ∉ B := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i', _, hEq⟩
    exact iaVertP_ne_R _ _ (congrArg Subtype.val hEq)
  have hT_notMem_B : ∀ {a b : ℕ} (ha : a < L) (hb : b < 2),
      ⟨iaVertT a b, iaVertT_mem ha hb⟩ ∉ B := by
    intro a b ha hb hmem
    rcases Finset.mem_image.mp hmem with ⟨i', _, hEq⟩
    exact iaVertP_ne_T _ _ _ _ (congrArg Subtype.val hEq)
  have hQ_not_K3 : ∀ {j : ℕ} (hj : j < (setSystemGroundDistinct S).length)
      {i : ℕ} (hi : i < S.sets.length + 3),
      (⟨⟨iaVertQ j i, iaVertQ_mem hj hi⟩, hQ_notMem_B hj hi⟩ :
        {w : {z : ℕ // z ∈ (inapproxGadgetGraph L S).vertices} // w ∉ B}) ∉ K3 := by
    intro j hj
    have hu_mem : (setSystemGroundDistinct S).getD j 0 ∈ S.ground := by
      have h1 : (setSystemGroundDistinct S).getD j 0 ∈ setSystemGroundDistinct S := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      exact Graph.mem_distinctVertices.mp h1
    obtain ⟨i₀, hi₀I, hi₀mem⟩ := hcov ((setSystemGroundDistinct S).getD j 0) hu_mem
    have hi₀mem' : (setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i₀.1 [] := by
      rw [List.getD_eq_getElem _ _ i₀.2]; exact hi₀mem
    let m := S.sets.length + 3
    have hstep_Q : ∀ d : ℕ,
        (⟨⟨iaVertQ j ((i₀.1 + d) % m), iaVertQ_mem hj (Nat.mod_lt _ (by omega))⟩,
          hQ_notMem_B hj (Nat.mod_lt _ (by omega))⟩ : {w // w ∉ B}) ∉ K3 := by
      intro d
      induction d with
      | zero =>
        intro hmem
        let vq : {z : ℕ // z ∈ (inapproxGadgetGraph L S).vertices} :=
          ⟨iaVertQ j ((i₀.1 + 0) % m), iaVertQ_mem hj (Nat.mod_lt _ (by omega))⟩
        have hdeg3 : 3 ≤ (K3.filter ((deleteGraph G B).Adj
            ⟨vq, hQ_notMem_B hj (Nat.mod_lt _ (by omega))⟩)).card :=
          le_card_filter_adj_kCoreVerts (deleteGraph G B) 3 _ hmem
        let vp : {z : ℕ // z ∈ (inapproxGadgetGraph L S).vertices} :=
          ⟨iaVertP i₀.1 0, iaVertP_mem i₀.2 (by omega)⟩
        have hadj_qp : G.Adj vq vp := by
          have hvq : vq = ⟨iaVertQ j i₀.1, iaVertQ_mem hj (by omega)⟩ :=
            Subtype.ext (by simp [vq, Nat.mod_eq_of_lt (show i₀.1 < m by omega)])
          rw [hvq]
          exact (ia_adj_Q_P hj (by omega) i₀.2 (by omega)).mpr ⟨rfl, rfl, hi₀mem'⟩
        have hlt : (K3.filter ((deleteGraph G B).Adj
            ⟨vq, hQ_notMem_B hj (Nat.mod_lt _ (by omega))⟩)).card ≤
            (G.neighborFinset vq).card - 1 := by
          have hcard_le : (K3.filter ((deleteGraph G B).Adj
              ⟨vq, hQ_notMem_B hj (Nat.mod_lt _ (by omega))⟩)).card ≤
              ((G.neighborFinset vq).erase vp).card := by
            refine Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_)
              (fun _ _ _ _ h => Subtype.ext h)
            rcases Finset.mem_filter.mp hw with ⟨_, hadj⟩
            refine Finset.mem_coe.mpr (Finset.mem_erase.mpr
              ⟨?_, (SimpleGraph.mem_neighborFinset G vq w.1).mpr hadj⟩)
            intro hEq
            exact w.2 (hEq ▸ hP0_mem_B i₀ hi₀I)
          rw [Finset.card_erase_of_mem
            ((SimpleGraph.mem_neighborFinset G vq vp).mpr hadj_qp)] at hcard_le
          exact hcard_le
        rw [SimpleGraph.card_neighborFinset_eq_degree,
          ia_deg_Q hj (Nat.mod_lt _ (by omega))] at hlt
        omega
      | succ d ih =>
        intro hmem
        let vq : {z : ℕ // z ∈ (inapproxGadgetGraph L S).vertices} :=
          ⟨iaVertQ j ((i₀.1 + (d + 1)) % m), iaVertQ_mem hj (Nat.mod_lt _ (by omega))⟩
        have hdeg3 : 3 ≤ (K3.filter ((deleteGraph G B).Adj
            ⟨vq, hQ_notMem_B hj (Nat.mod_lt _ (by omega))⟩)).card :=
          le_card_filter_adj_kCoreVerts (deleteGraph G B) 3 _ hmem
        let vprev : {z : ℕ // z ∈ (inapproxGadgetGraph L S).vertices} :=
          ⟨iaVertQ j ((i₀.1 + d) % m), iaVertQ_mem hj (Nat.mod_lt _ (by omega))⟩
        have hadj_prev : G.Adj vq vprev := by
          refine (ia_adj_Q_Q hj (Nat.mod_lt _ (by omega)) hj (Nat.mod_lt _ (by omega))).mpr
            ⟨rfl, Or.inr ?_⟩
          rw [Nat.mod_add_mod, show i₀.1 + d + 1 = i₀.1 + (d + 1) by omega]
        have hcard_le : (K3.filter ((deleteGraph G B).Adj
            ⟨vq, hQ_notMem_B hj (Nat.mod_lt _ (by omega))⟩)).card ≤
            ((G.neighborFinset vq).erase vprev).card := by
          refine Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_)
            (fun _ _ _ _ h => Subtype.ext h)
          rcases Finset.mem_filter.mp hw with ⟨hwK3, hadj⟩
          refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_,
            (SimpleGraph.mem_neighborFinset G vq w.1).mpr hadj⟩)
          intro hEq
          have hw_eq : w = ⟨vprev, hQ_notMem_B hj (Nat.mod_lt _ (by omega))⟩ := Subtype.ext hEq
          exact ih (hw_eq ▸ hwK3)
        rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G vq vprev).mpr hadj_prev),
          SimpleGraph.card_neighborFinset_eq_degree,
          ia_deg_Q hj (Nat.mod_lt _ (by omega))] at hcard_le
        omega
    intro i hi
    let d := (i + m - i₀.1) % m
    have hd_eq : (i₀.1 + d) % m = i := by
      have hi₀_lt : i₀.1 < m := by omega
      rw [Nat.add_mod_mod]
      have : i₀.1 + (i + m - i₀.1) = i + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hnd := hstep_Q d
    have hsub_eq : (⟨⟨iaVertQ j ((i₀.1 + d) % m), iaVertQ_mem hj (Nat.mod_lt _ (by omega))⟩,
        hQ_notMem_B hj (Nat.mod_lt _ (by omega))⟩ : {w // w ∉ B}) =
        ⟨⟨iaVertQ j i, iaVertQ_mem hj hi⟩, hQ_notMem_B hj hi⟩ :=
      Subtype.ext (Subtype.ext (by simp [hd_eq]))
    exact hsub_eq ▸ hnd
  have hR_not_K3 : (⟨⟨iaVertR, iaVertR_mem L S⟩, hR_notMem_B⟩ : {w // w ∉ B}) ∉ K3 := by
    intro hmem
    have hdeg3 : 3 ≤ (K3.filter ((deleteGraph G B).Adj
        ⟨⟨iaVertR, iaVertR_mem L S⟩, hR_notMem_B⟩)).card :=
      le_card_filter_adj_kCoreVerts (deleteGraph G B) 3 _ hmem
    let t00 : {z : ℕ // z ∈ (inapproxGadgetGraph L S).vertices} :=
      ⟨iaVertT 0 0, iaVertT_mem (by omega) (by omega)⟩
    let t01 : {z : ℕ // z ∈ (inapproxGadgetGraph L S).vertices} :=
      ⟨iaVertT 0 1, iaVertT_mem (by omega) (by omega)⟩
    have hcard_le : (K3.filter ((deleteGraph G B).Adj
        ⟨⟨iaVertR, iaVertR_mem L S⟩, hR_notMem_B⟩)).card ≤ ({t00, t01} : Finset _).card := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_)
        (fun _ _ _ _ h => Subtype.ext h)
      rcases Finset.mem_filter.mp hw with ⟨hwK3, hadj⟩
      have hadjG : G.Adj ⟨iaVertR, iaVertR_mem L S⟩ w.1 := hadj
      rcases (mem_verts_ia_iff L S w.1.1).mp w.1.2 with ⟨i', hi', t', ht', hw'⟩ |
          ⟨j', hj', i', hi', hw'⟩ | hw' | ⟨a', ha', b', hb', hw'⟩
      · have hw'' : w.1 = ⟨iaVertP i' t', iaVertP_mem hi' ht'⟩ := Subtype.ext hw'
        rw [hw''] at hadjG; exact absurd hadjG.symm (ia_not_adj_P_R hi' ht')
      · have hw'' : w = ⟨⟨iaVertQ j' i', iaVertQ_mem hj' hi'⟩, hQ_notMem_B hj' hi'⟩ :=
          Subtype.ext (Subtype.ext hw')
        exact absurd (hw'' ▸ hwK3) (hQ_not_K3 hj' hi')
      · exact absurd (Subtype.ext hw'.symm) hadjG.ne
      · have hw'' : w.1 = ⟨iaVertT a' b', iaVertT_mem ha' hb'⟩ := Subtype.ext hw'
        rw [hw''] at hadjG
        have ha0 := (ia_adj_T_R ha' hb').mp hadjG.symm
        subst ha0
        have hb'01 : b' = 0 ∨ b' = 1 := by omega
        rcases hb'01 with rfl | rfl
        · rw [hw'']; exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
        · rw [hw'']
          exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hpair : ({t00, t01} : Finset _).card ≤ 2 := Finset.card_le_two
    omega
  have hT_not_K3 : ∀ (a : ℕ) (ha : a < L) (b : ℕ) (hb : b < 2),
      (⟨⟨iaVertT a b, iaVertT_mem ha hb⟩, hT_notMem_B ha hb⟩ : {w // w ∉ B}) ∉ K3 := by
    intro a
    induction a with
    | zero =>
      intro ha b hb hmem
      let vt : {z : ℕ // z ∈ (inapproxGadgetGraph L S).vertices} :=
        ⟨iaVertT 0 b, iaVertT_mem ha hb⟩
      have hdeg3 : 3 ≤ (K3.filter ((deleteGraph G B).Adj ⟨vt, hT_notMem_B ha hb⟩)).card :=
        le_card_filter_adj_kCoreVerts (deleteGraph G B) 3 _ hmem
      let vr : {z : ℕ // z ∈ (inapproxGadgetGraph L S).vertices} :=
        ⟨iaVertR, iaVertR_mem L S⟩
      have hadj_r : G.Adj vt vr := (ia_adj_T_R ha hb).mpr rfl
      have hcard_le : (K3.filter ((deleteGraph G B).Adj ⟨vt, hT_notMem_B ha hb⟩)).card ≤
          ((G.neighborFinset vt).erase vr).card := by
        refine Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_)
          (fun _ _ _ _ h => Subtype.ext h)
        rcases Finset.mem_filter.mp hw with ⟨hwK3, hadj⟩
        refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_,
          (SimpleGraph.mem_neighborFinset G vt w.1).mpr hadj⟩)
        intro hEq
        have hw_eq : w = ⟨vr, hR_notMem_B⟩ := Subtype.ext hEq
        exact hR_not_K3 (hw_eq ▸ hwK3)
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G vt vr).mpr hadj_r),
        SimpleGraph.card_neighborFinset_eq_degree, ia_deg_T hL ha hb] at hcard_le
      omega
    | succ a ih =>
      intro ha b hb hmem
      have ha_prev : a < L := by omega
      let vt : {z : ℕ // z ∈ (inapproxGadgetGraph L S).vertices} :=
        ⟨iaVertT (a + 1) b, iaVertT_mem ha hb⟩
      have hdeg3 : 3 ≤ (K3.filter ((deleteGraph G B).Adj ⟨vt, hT_notMem_B ha hb⟩)).card :=
        le_card_filter_adj_kCoreVerts (deleteGraph G B) 3 _ hmem
      let vprev : {z : ℕ // z ∈ (inapproxGadgetGraph L S).vertices} :=
        ⟨iaVertT a b, iaVertT_mem ha_prev hb⟩
      have hadj_prev : G.Adj vt vprev :=
        (ia_adj_T_T hL ha hb ha_prev hb).mpr (Or.inl ⟨rfl, Or.inr (Nat.mod_eq_of_lt ha)⟩)
      have hcard_le : (K3.filter ((deleteGraph G B).Adj ⟨vt, hT_notMem_B ha hb⟩)).card ≤
          ((G.neighborFinset vt).erase vprev).card := by
        refine Finset.card_le_card_of_injOn Subtype.val (fun w hw => ?_)
          (fun _ _ _ _ h => Subtype.ext h)
        rcases Finset.mem_filter.mp hw with ⟨hwK3, hadj⟩
        refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_,
          (SimpleGraph.mem_neighborFinset G vt w.1).mpr hadj⟩)
        intro hEq
        have hw_eq : w = ⟨vprev, hT_notMem_B ha_prev hb⟩ := Subtype.ext hEq
        exact ih ha_prev b hb (hw_eq ▸ hwK3)
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G vt vprev).mpr hadj_prev),
        SimpleGraph.card_neighborFinset_eq_degree, ia_deg_T hL ha hb] at hcard_le
      omega
  let sT : Finset {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    ((Finset.range L ×ˢ Finset.range 2).attach).image fun p =>
      ⟨iaVertT p.1.1 p.1.2,
        iaVertT_mem (Finset.mem_range.mp (Finset.mem_product.mp p.2).1)
          (Finset.mem_range.mp (Finset.mem_product.mp p.2).2)⟩
  have hsub : sT ⊆ affectedVertices G B := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨⟨⟨a, b⟩, hab⟩, -, rfl⟩
    dsimp only
    have ha : a < L := Finset.mem_range.mp (Finset.mem_product.mp hab).1
    have hb : b < 2 := Finset.mem_range.mp (Finset.mem_product.mp hab).2
    refine (mem_affectedVertices_iff G B _).mpr ⟨hT_notMem_B ha hb, ?_⟩
    rw [inapproxGadget_coreness hn hL]
    by_contra hge
    exact hT_not_K3 a ha b hb ((mem_kCoreVerts_iff_le_coreness _ _ _).mpr (by omega))
  have hcT : sT.card = 2 * L := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_product, Finset.card_range, Finset.card_range]; ring
    · intro x y h
      rcases iaVertT_inj (congrArg Subtype.val h) with ⟨h1, h2⟩
      exact Subtype.ext (Prod.ext h1 h2)
  rw [tmcvObj_eq_card_affectedVertices]
  exact hcT ▸ Finset.card_le_card hsub

/-- NO soundness: if `(S, r) ∉ SetCover`, then at least one element remains uncovered for every
feasible deletion `B` of size `≤ r`, keeping `R` and all `2L` prism vertices in the `3`-core. -/
theorem inapproxGadget_no {L : ℕ} {S : SetSystem} {r : ℕ}
    (hSC : (S, r) ∉ SetCover) (hn : 0 < (setSystemGroundDistinct S).length) (hL : 3 ≤ L) :
    (inapproxGadget L S r).inst.opt ≤
      4 * S.sets.length + (S.sets.length + 3) * (setSystemGroundDistinct S).length := by
  dsimp only [inapproxGadget]
  rw [TMCVInstance.opt_eq]
  obtain ⟨B, hBΓ, hBr, hEq⟩ := exists_tmcvObj_eq_tmcvOpt (inapproxGadgetGraph L S).induced
    (⟨inapproxGadgetGraph L S, (List.range S.sets.length).map fun i => iaVertP i 0, r⟩ :
      TMCVInstance).candFinset r
  rw [← hEq, tmcvObj_eq_card_affectedVertices]
  let G := (inapproxGadgetGraph L S).induced
  let m₀ := S.sets.length
  let n := (setSystemGroundDistinct S).length
  let m := m₀ + 3
  let I : Finset (Fin m₀) :=
    Finset.univ.filter fun i => ⟨iaVertP i.1 0, iaVertP_mem i.2 (by omega)⟩ ∈ B
  have hIr : I.card ≤ r := by
    have hinj : I.card ≤ B.card :=
      Finset.card_le_card_of_injOn (fun i : Fin m₀ => ⟨iaVertP i.1 0, iaVertP_mem i.2 (by omega)⟩)
        (fun i hi => Finset.mem_coe.mpr (Finset.mem_filter.mp hi).2)
        (fun a _ b _ h => Fin.ext (iaVertP_inj (congrArg Subtype.val h)).1)
    exact hinj.trans hBr
  have hB_only_P0 : ∀ v ∈ B, ∃ i : Fin m₀, i ∈ I ∧
      v = ⟨iaVertP i.1 0, iaVertP_mem i.2 (by omega)⟩ := by
    intro v hvB
    have hvΓ := (TMCVInstance.mem_candFinset _ _).mp (hBΓ hvB)
    rcases List.mem_map.mp hvΓ with ⟨i, hi, hEq'⟩
    have hi' : i < m₀ := List.mem_range.mp hi
    have hv_eq : v = ⟨iaVertP i 0, iaVertP_mem hi' (by omega)⟩ := Subtype.ext hEq'.symm
    exact ⟨⟨i, hi'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_eq ▸ hvB⟩, hv_eq⟩
  have hnotCov : ¬S.IsCover I := fun hc => hSC (mem_SetCover_iff.mpr ⟨I, hc, hIr⟩)
  have hexUncov : ∃ j₀ < n,
      ∀ i ∈ I, (setSystemGroundDistinct S).getD j₀ 0 ∉ S.sets.getD i.1 [] := by
    by_contra hall
    push Not at hall
    apply hnotCov
    intro u hu
    have hu' : u ∈ setSystemGroundDistinct S := Graph.mem_distinctVertices.mpr hu
    obtain ⟨j₀, hj₀, hget⟩ := List.getElem_of_mem hu'
    obtain ⟨i, hiI, hmem⟩ := hall j₀ hj₀
    rw [List.getD_eq_getElem _ _ hj₀, List.getD_eq_getElem _ _ i.2, hget] at hmem
    exact ⟨i, hiI, hmem⟩
  obtain ⟨j₀, hj₀, hj₀_uncov⟩ := hexUncov
  let Skeep : Finset {w : {z : ℕ // z ∈ (inapproxGadgetGraph L S).vertices} // w ∉ B} :=
    Finset.univ.filter fun w =>
      (∃ i : Fin m₀, i ∉ I ∧ ∃ t ∈ Finset.range 4, w.1.1 = iaVertP i.1 t) ∨
      (∃ i ∈ Finset.range m, w.1.1 = iaVertQ j₀ i) ∨
      w.1.1 = iaVertR ∨
      (∃ a ∈ Finset.range L, ∃ b ∈ Finset.range 2, w.1.1 = iaVertT a b)
  have hQ_notB : ∀ i (hi : i < m), ⟨iaVertQ j₀ i, iaVertQ_mem hj₀ hi⟩ ∉ B := by
    intro i hi hmem
    obtain ⟨i', _, hEq'⟩ := hB_only_P0 _ hmem
    exact (iaVertP_ne_Q _ _ _ _).symm (congrArg Subtype.val hEq')
  have hR_notB : ⟨iaVertR, iaVertR_mem L S⟩ ∉ B := by
    intro hmem
    obtain ⟨i', _, hEq'⟩ := hB_only_P0 _ hmem
    exact (iaVertP_ne_R _ _).symm (congrArg Subtype.val hEq')
  have hT_notB : ∀ a b (ha : a < L) (hb : b < 2), ⟨iaVertT a b, iaVertT_mem ha hb⟩ ∉ B := by
    intro a b ha hb hmem
    obtain ⟨i', _, hEq'⟩ := hB_only_P0 _ hmem
    exact (iaVertP_ne_T _ _ _ _).symm (congrArg Subtype.val hEq')
  have hP_notB : ∀ i (hi : i < m₀) t (ht : t < 4),
      ⟨iaVertP i 0, iaVertP_mem hi (by omega)⟩ ∉ B →
      ⟨iaVertP i t, iaVertP_mem hi ht⟩ ∉ B := by
    intro i hi t ht h0 hmem
    obtain ⟨i', _, hEq'⟩ := hB_only_P0 _ hmem
    rcases iaVertP_inj (congrArg Subtype.val hEq') with ⟨rfl, rfl⟩
    exact h0 hmem
  have hSkeep_sub : Skeep ⊆ kCoreVerts (deleteGraph G B) 3 := by
    refine subset_kCoreVerts_of_minDegree fun w hw => ?_
    have hpred := (Finset.mem_filter.mp hw).2
    rcases hpred with ⟨i, hiI, t, htr, hw'⟩ | ⟨i, hir, hw'⟩ | hw' | ⟨a, har, b, hbr, hw'⟩
    · have hi := i.2
      have h0 : ⟨iaVertP i.1 0, iaVertP_mem hi (by omega)⟩ ∉ B := fun hB0 =>
        hiI (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hB0⟩)
      have ht := Finset.mem_range.mp htr
      have hw'' : w.1 = ⟨iaVertP i.1 t, iaVertP_mem hi ht⟩ := Subtype.ext hw'
      let mates : Finset {z : {u : ℕ // u ∈ (inapproxGadgetGraph L S).vertices} // z ∉ B} :=
        ((Finset.range 4).erase t).attach.image fun s =>
          let hs := Finset.mem_range.mp (Finset.mem_erase.mp s.2).2
          ⟨⟨iaVertP i.1 s.1, iaVertP_mem hi hs⟩, hP_notB i.1 hi s.1 hs h0⟩
      have hsub : mates ⊆ Skeep.filter ((deleteGraph G B).Adj w) := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨⟨s, hs⟩, -, rfl⟩
        have hs' := Finset.mem_range.mp (Finset.mem_erase.mp hs).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inl ⟨i, hiI, s, Finset.mem_range.mpr hs', rfl⟩⟩, ?_⟩
        change G.Adj w.1 ⟨iaVertP i.1 s, iaVertP_mem hi hs'⟩
        rw [hw'']
        exact (ia_adj_P_P hi ht hi hs').mpr ⟨rfl, (Finset.mem_erase.mp hs).1.symm⟩
      have hcard : mates.card = 3 := by
        rw [Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_erase_of_mem (Finset.mem_range.mpr ht),
            Finset.card_range]
        · intro x y h
          exact Subtype.ext (iaVertP_inj (congrArg (fun z => z.1.1) h)).2
      exact hcard ▸ Finset.card_le_card hsub
    · have hi := Finset.mem_range.mp hir
      have hw'' : w.1 = ⟨iaVertQ j₀ i, iaVertQ_mem hj₀ hi⟩ := Subtype.ext hw'
      have hm3 : 3 ≤ m := by omega
      let qN : {z // z ∉ B} :=
        ⟨⟨iaVertQ j₀ ((i + 1) % m), iaVertQ_mem hj₀ (Nat.mod_lt _ (by omega))⟩,
          hQ_notB _ (Nat.mod_lt _ (by omega))⟩
      let qP : {z // z ∉ B} :=
        ⟨⟨iaVertQ j₀ ((i + m - 1) % m), iaVertQ_mem hj₀ (Nat.mod_lt _ (by omega))⟩,
          hQ_notB _ (Nat.mod_lt _ (by omega))⟩
      let lk : {z // z ∉ B} :=
        if h : i < m₀ ∧ (setSystemGroundDistinct S).getD j₀ 0 ∈ S.sets.getD i [] then
          ⟨⟨iaVertP i 0, iaVertP_mem h.1 (by omega)⟩, fun hB0 =>
            hj₀_uncov ⟨i, h.1⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB0⟩) h.2⟩
        else ⟨⟨iaVertR, iaVertR_mem L S⟩, hR_notB⟩
      have hsub : ({qN, qP, lk} : Finset _) ⊆ Skeep.filter ((deleteGraph G B).Adj w) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inr (Or.inl ⟨(i + 1) % m, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩)⟩,
            ?_⟩
          change G.Adj w.1 _; rw [hw'']
          exact (ia_adj_Q_Q hj₀ hi hj₀ (Nat.mod_lt _ (by omega))).mpr ⟨rfl, Or.inl rfl⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inr (Or.inl ⟨(i + m - 1) % m, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
              rfl⟩)⟩, ?_⟩
          change G.Adj w.1 _; rw [hw'']
          exact (ia_adj_Q_Q hj₀ hi hj₀ (Nat.mod_lt _ (by omega))).mpr
            ⟨rfl, Or.inr (ia_cycle_pred hm3 hi)⟩
        · by_cases hc : i < m₀ ∧ (setSystemGroundDistinct S).getD j₀ 0 ∈ S.sets.getD i []
          · simp only [lk, hc]
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inl ⟨⟨i, hc.1⟩, fun hiI => hj₀_uncov ⟨i, hc.1⟩ hiI hc.2,
                0, Finset.mem_range.mpr (by omega), rfl⟩⟩, ?_⟩
            change G.Adj w.1 _; rw [hw'']
            exact (ia_adj_Q_P hj₀ hi hc.1 (by omega)).mpr ⟨rfl, rfl, hc.2⟩
          · simp only [lk, hc, ↓reduceDIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inr (Or.inr (Or.inl rfl))⟩, ?_⟩
            change G.Adj w.1 _; rw [hw'']
            exact (ia_adj_Q_R hj₀ hi).mpr hc
      have h12 : qN ≠ qP :=
        fun h => ia_cycle_ne hm3 hi (iaVertQ_inj (congrArg (fun z => z.1.1) h)).2
      have h13 : qN ≠ lk := by
        intro h; have hv := congrArg (fun z => z.1.1) h
        by_cases hc : i < m₀ ∧ (setSystemGroundDistinct S).getD j₀ 0 ∈ S.sets.getD i []
        · simp only [lk, hc] at hv; exact (iaVertP_ne_Q _ _ _ _).symm hv
        · simp only [lk, hc, ↓reduceDIte] at hv; exact iaVertQ_ne_R _ _ hv
      have h23 : qP ≠ lk := by
        intro h; have hv := congrArg (fun z => z.1.1) h
        by_cases hc : i < m₀ ∧ (setSystemGroundDistinct S).getD j₀ 0 ∈ S.sets.getD i []
        · simp only [lk, hc] at hv; exact (iaVertP_ne_Q _ _ _ _).symm hv
        · simp only [lk, hc, ↓reduceDIte] at hv; exact iaVertQ_ne_R _ _ hv
      have hcard : ({qN, qP, lk} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      exact hcard ▸ Finset.card_le_card hsub
    · have hw'' : w.1 = ⟨iaVertR, iaVertR_mem L S⟩ := Subtype.ext hw'
      let q0 : {z // z ∉ B} := ⟨⟨iaVertQ j₀ m₀, iaVertQ_mem hj₀ (by omega)⟩, hQ_notB _ (by omega)⟩
      let q1 : {z // z ∉ B} :=
        ⟨⟨iaVertQ j₀ (m₀ + 1), iaVertQ_mem hj₀ (by omega)⟩, hQ_notB _ (by omega)⟩
      let q2 : {z // z ∉ B} :=
        ⟨⟨iaVertQ j₀ (m₀ + 2), iaVertQ_mem hj₀ (by omega)⟩, hQ_notB _ (by omega)⟩
      have hsub : ({q0, q1, q2} : Finset _) ⊆ Skeep.filter ((deleteGraph G B).Adj w) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inr (Or.inl ⟨m₀, Finset.mem_range.mpr (by omega), rfl⟩)⟩, ?_⟩
          change G.Adj w.1 _; rw [hw'']
          exact ((ia_adj_Q_R hj₀ (by omega)).mpr (fun h => by omega)).symm
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inr (Or.inl ⟨m₀ + 1, Finset.mem_range.mpr (by omega), rfl⟩)⟩, ?_⟩
          change G.Adj w.1 _; rw [hw'']
          exact ((ia_adj_Q_R hj₀ (by omega)).mpr (fun h => by omega)).symm
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inr (Or.inl ⟨m₀ + 2, Finset.mem_range.mpr (by omega), rfl⟩)⟩, ?_⟩
          change G.Adj w.1 _; rw [hw'']
          exact ((ia_adj_Q_R hj₀ (by omega)).mpr (fun h => by omega)).symm
      have h01 : q0 ≠ q1 :=
        fun h => by have := (iaVertQ_inj (congrArg (fun z => z.1.1) h)).2; omega
      have h02 : q0 ≠ q2 :=
        fun h => by have := (iaVertQ_inj (congrArg (fun z => z.1.1) h)).2; omega
      have h12 : q1 ≠ q2 :=
        fun h => by have := (iaVertQ_inj (congrArg (fun z => z.1.1) h)).2; omega
      have hcard : ({q0, q1, q2} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
      exact hcard ▸ Finset.card_le_card hsub
    · have ha := Finset.mem_range.mp har
      have hb := Finset.mem_range.mp hbr
      have hw'' : w.1 = ⟨iaVertT a b, iaVertT_mem ha hb⟩ := Subtype.ext hw'
      let tN : {z // z ∉ B} :=
        ⟨⟨iaVertT ((a + 1) % L) b, iaVertT_mem (Nat.mod_lt _ (by omega)) hb⟩,
          hT_notB _ _ (Nat.mod_lt _ (by omega)) hb⟩
      let tP : {z // z ∉ B} :=
        ⟨⟨iaVertT ((a + L - 1) % L) b, iaVertT_mem (Nat.mod_lt _ (by omega)) hb⟩,
          hT_notB _ _ (Nat.mod_lt _ (by omega)) hb⟩
      let tO : {z // z ∉ B} :=
        if a = 0 then ⟨⟨iaVertR, iaVertR_mem L S⟩, hR_notB⟩
        else ⟨⟨iaVertT a (1 - b), iaVertT_mem ha (by omega)⟩, hT_notB a (1 - b) ha (by omega)⟩
      have hsub : ({tN, tP, tO} : Finset _) ⊆ Skeep.filter ((deleteGraph G B).Adj w) := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inr (Or.inr (Or.inr ⟨(a + 1) % L, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
              b, Finset.mem_range.mpr hb, rfl⟩))⟩, ?_⟩
          change G.Adj w.1 _; rw [hw'']
          exact (ia_adj_T_T hL ha hb (Nat.mod_lt _ (by omega)) hb).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inr (Or.inr (Or.inr ⟨(a + L - 1) % L, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
              b, Finset.mem_range.mpr hb, rfl⟩))⟩, ?_⟩
          change G.Adj w.1 _; rw [hw'']
          exact (ia_adj_T_T hL ha hb (Nat.mod_lt _ (by omega)) hb).mpr
            (Or.inl ⟨rfl, Or.inr (ia_cycle_pred hL ha)⟩)
        · by_cases ha0 : a = 0
          · simp only [tO, ha0, ↓reduceIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inr (Or.inr (Or.inl rfl))⟩, ?_⟩
            change G.Adj w.1 _; rw [hw'']
            exact (ia_adj_T_R ha hb).mpr ha0
          · simp only [tO, ha0, ↓reduceIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inr (Or.inr (Or.inr ⟨a, Finset.mem_range.mpr ha, 1 - b,
                Finset.mem_range.mpr (by omega), rfl⟩))⟩, ?_⟩
            change G.Adj w.1 _; rw [hw'']
            exact (ia_adj_T_T hL ha hb ha (by omega)).mpr (Or.inr ⟨rfl, by omega, by omega⟩)
      have h12 : tN ≠ tP :=
        fun h => ia_cycle_ne hL ha (iaVertT_inj (congrArg (fun z => z.1.1) h)).1
      have h13 : tN ≠ tO := by
        intro h; have hv := congrArg (fun z => z.1.1) h
        by_cases ha0 : a = 0
        · simp only [tO, ha0, ↓reduceIte] at hv; exact (iaVertR_ne_T _ _).symm hv
        · simp only [tO, ha0, ↓reduceIte] at hv
          have := (iaVertT_inj hv).2; omega
      have h23 : tP ≠ tO := by
        intro h; have hv := congrArg (fun z => z.1.1) h
        by_cases ha0 : a = 0
        · simp only [tO, ha0, ↓reduceIte] at hv; exact (iaVertR_ne_T _ _).symm hv
        · simp only [tO, ha0, ↓reduceIte] at hv
          have := (iaVertT_inj hv).2; omega
      have hcard : ({tN, tP, tO} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
      exact hcard ▸ Finset.card_le_card hsub
  let sP : Finset {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    ((Finset.range m₀ ×ˢ Finset.range 4).attach).image fun p =>
      ⟨iaVertP p.1.1 p.1.2,
        iaVertP_mem (Finset.mem_range.mp (Finset.mem_product.mp p.2).1)
          (Finset.mem_range.mp (Finset.mem_product.mp p.2).2)⟩
  let sQ : Finset {w : ℕ // w ∈ (inapproxGadgetGraph L S).vertices} :=
    ((Finset.range n ×ˢ Finset.range m).attach).image fun p =>
      ⟨iaVertQ p.1.1 p.1.2,
        iaVertQ_mem (Finset.mem_range.mp (Finset.mem_product.mp p.2).1)
          (Finset.mem_range.mp (Finset.mem_product.mp p.2).2)⟩
  have haff_sub : affectedVertices G B ⊆ sP ∪ sQ := by
    intro v hv
    obtain ⟨hvB, hlt⟩ := (mem_affectedVertices_iff G B v).mp hv
    rw [inapproxGadget_coreness hn hL v] at hlt
    rcases (mem_verts_ia_iff L S v.1).mp v.2 with ⟨i, hi, t, ht, hv'⟩ |
        ⟨j, hj, i, hi, hv'⟩ | hv' | ⟨a, ha, b, hb, hv'⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨(i, t), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr ht⟩⟩,
          Finset.mem_attach _ _, Subtype.ext hv'.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨⟨(j, i), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hi⟩⟩,
          Finset.mem_attach _ _, Subtype.ext hv'.symm⟩)
    · exfalso
      have hmem : (⟨v, hvB⟩ : {z // z ∉ B}) ∈ Skeep :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inl hv'))⟩
      have h3 : 3 ≤ coreness (deleteGraph G B) ⟨v, hvB⟩ :=
        (mem_kCoreVerts_iff_le_coreness _ _ _).mp (hSkeep_sub hmem)
      omega
    · exfalso
      have hmem : (⟨v, hvB⟩ : {z // z ∉ B}) ∈ Skeep :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inr (Or.inr (Or.inr ⟨a, Finset.mem_range.mpr ha, b, Finset.mem_range.mpr hb, hv'⟩))⟩
      have h3 : 3 ≤ coreness (deleteGraph G B) ⟨v, hvB⟩ :=
        (mem_kCoreVerts_iff_le_coreness _ _ _).mp (hSkeep_sub hmem)
      omega
  have hcP : sP.card = 4 * m₀ := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_product, Finset.card_range, Finset.card_range]; ring
    · intro x y h
      rcases iaVertP_inj (congrArg Subtype.val h) with ⟨h1, h2⟩
      exact Subtype.ext (Prod.ext h1 h2)
  have hcQ : sQ.card = m * n := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_product, Finset.card_range, Finset.card_range]; ring
    · intro x y h
      rcases iaVertQ_inj (congrArg Subtype.val h) with ⟨h1, h2⟩
      exact Subtype.ext (Prod.ext h1 h2)
  exact (Finset.card_le_card haff_sub).trans ((Finset.card_union_le _ _).trans (by rw [hcP, hcQ]))

end InapproxGadget

end Papers.arxiv_2012_10036
