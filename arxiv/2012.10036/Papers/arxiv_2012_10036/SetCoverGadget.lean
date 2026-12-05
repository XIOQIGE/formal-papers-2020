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

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Pairing

/-!
# Set Cover to Fixed-Degeneracy TMCV Reduction Gadget (`arXiv:2012.10036`)

Constructs the reduction `setCoverToTMCV k` (`k ≥ 3`) from unweighted `SetCover` to fixed-degeneracy
`TMCV` (Theorem 1 & Corollary 1 of `arXiv:2012.10036`, `main.tex:427-471`) and proves exact
degeneracy (`setCoverToTMCV_degeneracy`) and membership equivalence (`setCoverToTMCV_mem_iff`).
-/

public section

namespace Papers.arxiv_2012_10036

open Finset SimpleGraph Cslib.Complexity

/-! ### Reduction from `SetCover` to Fixed-Degeneracy `TMCV` (`k ≥ 3`) -/

section Theorem1AndCorollary1

/-- Vertex code for set-clique node `P_{i, t}` (`0 ≤ t ≤ k`). -/
@[expose] def scVertP (i t : ℕ) : ℕ := 3 * Nat.pair i t

/-- Vertex code for element-cycle node `Q_{j, i}` (`0 ≤ i < m`). -/
@[expose] def scVertQ (j i : ℕ) : ℕ := 3 * Nat.pair j i + 1

/-- Vertex code for anchor-clique node `R_{j, t}` (`0 ≤ t ≤ k`). -/
@[expose] def scVertR (j t : ℕ) : ℕ := 3 * Nat.pair j t + 2

/-- Injectivity of `scVertP`. -/
theorem scVertP_inj {i₁ t₁ i₂ t₂ : ℕ} (h : scVertP i₁ t₁ = scVertP i₂ t₂) :
    i₁ = i₂ ∧ t₁ = t₂ := by
  simp only [scVertP] at h
  exact Nat.pair_eq_pair.mp (by omega)

/-- Injectivity of `scVertQ`. -/
theorem scVertQ_inj {j₁ i₁ j₂ i₂ : ℕ} (h : scVertQ j₁ i₁ = scVertQ j₂ i₂) :
    j₁ = j₂ ∧ i₁ = i₂ := by
  simp only [scVertQ] at h
  exact Nat.pair_eq_pair.mp (by omega)

/-- Injectivity of `scVertR`. -/
theorem scVertR_inj {j₁ t₁ j₂ t₂ : ℕ} (h : scVertR j₁ t₁ = scVertR j₂ t₂) :
    j₁ = j₂ ∧ t₁ = t₂ := by
  simp only [scVertR] at h
  exact Nat.pair_eq_pair.mp (by omega)

/-- Disjointness of `scVertP` and `scVertQ` vertex tags. -/
theorem scVertP_ne_Q (i t j l : ℕ) : scVertP i t ≠ scVertQ j l := by
  simp only [scVertP, scVertQ]; omega

/-- Disjointness of `scVertP` and `scVertR` vertex tags. -/
theorem scVertP_ne_R (i t j s : ℕ) : scVertP i t ≠ scVertR j s := by
  simp only [scVertP, scVertR]; omega

/-- Disjointness of `scVertQ` and `scVertR` vertex tags. -/
theorem scVertQ_ne_R (j l j' s : ℕ) : scVertQ j l ≠ scVertR j' s := by
  simp only [scVertQ, scVertR]; omega

/-- Decoding a `scVertQ` tag back to its `(j, i)` coordinates. -/
theorem unpair_scVertQ (j i : ℕ) : Nat.unpair ((scVertQ j i - 1) / 3) = (j, i) := by
  rw [scVertQ, show (3 * Nat.pair j i + 1 - 1) / 3 = Nat.pair j i by omega, Nat.unpair_pair]

/-- Fixed complete graph `K_{k+1}` with exact degeneracy `k`. -/
@[expose] def cliqueGraph (k : ℕ) : Cslib.Complexity.Graph :=
  ⟨List.range (k + 1),
    (List.range (k + 1)).flatMap fun a =>
      (List.range (k + 1)).flatMap fun b => if a < b then [(a, b)] else []⟩

/-- Fixed YES instance of TMCV with degeneracy `k` and budget `0`. -/
@[expose] def fixedYesTMCV (k : ℕ) : TMCVDecisionInstance :=
  ⟨⟨cliqueGraph k, [], 0⟩, 0⟩

/-- Fixed NO instance of TMCV with degeneracy `k` and budget `0`. -/
@[expose] def fixedNoTMCV (k : ℕ) : TMCVDecisionInstance :=
  ⟨⟨cliqueGraph k, [], 0⟩, 1⟩

/-- Vertex count of `cliqueGraph k` is `k + 1`. -/
theorem cliqueGraph_card_vertices (k : ℕ) :
    Fintype.card {w : ℕ // w ∈ (cliqueGraph k).vertices} = k + 1 := by
  rw [Graph.card_vertexSubtype, cliqueGraph, List.toFinset_card_of_nodup List.nodup_range,
    List.length_range]

/-- Distinct vertices of `cliqueGraph k` are adjacent in its induced graph. -/
theorem cliqueGraph_adj_of_ne {k : ℕ} {u v : {w : ℕ // w ∈ (cliqueGraph k).vertices}}
    (hne : u ≠ v) : (cliqueGraph k).induced.Adj u v := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
  have hu : u.1 < k + 1 := List.mem_range.mp u.2
  have hv : v.1 < k + 1 := List.mem_range.mp v.2
  have hne' : u.1 ≠ v.1 := fun h => hne (Subtype.ext h)
  refine ⟨hne', ?_⟩
  simp only [cliqueGraph, List.mem_flatMap, List.mem_range]
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact Or.inl ⟨u.1, hu, v.1, hv, by simp [hlt]⟩
  · exact Or.inr ⟨v.1, hv, u.1, hu, by simp [hgt]⟩

/-- Degeneracy of `cliqueGraph k` equals `k`. -/
theorem cliqueGraph_degeneracy (k : ℕ) : (cliqueGraph k).induced.degeneracy = k := by
  let e : (cliqueGraph k).induced ≃g (⊤ : SimpleGraph (Fin (k + 1))) :=
    { toFun := fun v => ⟨v.1, List.mem_range.mp v.2⟩
      invFun := fun i => ⟨i.1, List.mem_range.mpr i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by
        intro u v
        change (⟨u.1, List.mem_range.mp u.2⟩ : Fin (k + 1)) ≠
            ⟨v.1, List.mem_range.mp v.2⟩ ↔ (cliqueGraph k).induced.Adj u v
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
        simp only [ne_eq, Fin.ext_iff, cliqueGraph, List.mem_flatMap, List.mem_range]
        have hu : u.1 < k + 1 := List.mem_range.mp u.2
        have hv : v.1 < k + 1 := List.mem_range.mp v.2
        constructor
        · intro hne
          refine ⟨hne, ?_⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨u.1, hu, v.1, hv, by simp [hlt]⟩
          · exact Or.inr ⟨v.1, hv, u.1, hu, by simp [hgt]⟩
        · exact fun h => h.1 }
  rw [e.degeneracy_eq, SimpleGraph.degeneracy_top_of_finite, Nat.card_fin]
  omega

private lemma fixedYesTMCV_degeneracy (k : ℕ) : (fixedYesTMCV k).inst.degeneracy = k := by
  rw [TMCVInstance.degeneracy_eq]
  exact cliqueGraph_degeneracy k

private lemma fixedNoTMCV_degeneracy (k : ℕ) : (fixedNoTMCV k).inst.degeneracy = k := by
  rw [TMCVInstance.degeneracy_eq]
  exact cliqueGraph_degeneracy k

private lemma fixedYesTMCV_mem (k : ℕ) : fixedYesTMCV k ∈ TMCV := by
  rw [mem_TMCV_iff]
  exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, Nat.zero_le _⟩

/-- `fixedNoTMCV k` is never a YES instance of `TMCV`. -/
theorem fixedNoTMCV_notMem (k : ℕ) : fixedNoTMCV k ∉ TMCV := by
  rw [mem_TMCV_iff]
  rintro ⟨B, hB, -, hthr⟩
  have hB0 : B = ∅ := by
    ext v
    simp only [Finset.notMem_empty, iff_false]
    intro hv
    have := (TMCVInstance.mem_candFinset _ _).mp (hB hv)
    simp [fixedNoTMCV] at this
  rw [hB0, tmcvObj_empty] at hthr
  dsimp only [fixedNoTMCV] at hthr
  omega

/-- Distinct ground elements of a `SetSystem`, reusing `Graph.distinctVertices`. -/
@[expose] def setSystemGroundDistinct (S : SetSystem) : List ℕ :=
  (⟨S.ground, []⟩ : Cslib.Complexity.Graph).distinctVertices

private lemma nodup_setSystemGroundDistinct (S : SetSystem) :
    (setSystemGroundDistinct S).Nodup :=
  Graph.nodup_distinctVertices _

private lemma mem_setSystemGroundDistinct (S : SetSystem) (u : ℕ) :
    u ∈ setSystemGroundDistinct S ↔ u ∈ S.ground :=
  Graph.mem_distinctVertices

/-- Main gadget graph for Theorem 1 (`k ≥ 3`): `m₀` cliques `P_i` of size `k + 1`, `n` cycles
`Q_{j, 0..m-1}` of length `m = m₀ + 3`, and `n` cliques `R_j` of size `k + 1`. -/
@[expose] def setCoverGadgetGraph (k : ℕ) (S : SetSystem) : Cslib.Complexity.Graph :=
  let U := setSystemGroundDistinct S
  let n := U.length
  let m₀ := S.sets.length
  let m := m₀ + 3
  let vertsP := (List.range m₀).flatMap fun i => (List.range (k + 1)).map fun t => scVertP i t
  let vertsQ := (List.range n).flatMap fun j => (List.range m).map fun i => scVertQ j i
  let vertsR := (List.range n).flatMap fun j => (List.range (k + 1)).map fun t => scVertR j t
  let edgesP := (List.range m₀).flatMap fun i =>
    (List.range (k + 1)).flatMap fun s =>
      (List.range (k + 1)).flatMap fun t => if s < t then [(scVertP i s, scVertP i t)] else []
  let edgesR := (List.range n).flatMap fun j =>
    (List.range (k + 1)).flatMap fun s =>
      (List.range (k + 1)).flatMap fun t => if s < t then [(scVertR j s, scVertR j t)] else []
  let edgesQCyc := (List.range n).flatMap fun j =>
    (List.range m).map fun i =>
      (scVertQ j i, scVertQ j (if i + 1 == m then 0 else i + 1))
  let edgesQExt := (List.range n).flatMap fun j =>
    (List.range m).flatMap fun i =>
      (List.range (k - 3)).map fun t => (scVertQ j i, scVertR j (t + 1))
  let edgesQLink := (List.range n).flatMap fun j =>
    (List.range m).map fun i =>
      if decide (i < m₀) && decide (U.getD j 0 ∈ S.sets.getD i []) then
        (scVertQ j i, scVertP i 0)
      else
        (scVertQ j i, scVertR j 0)
  ⟨vertsP ++ vertsQ ++ vertsR, edgesP ++ edgesR ++ edgesQCyc ++ edgesQExt ++ edgesQLink⟩

/-- Main gadget TMCV decision instance for Theorem 1 (`k ≥ 3`). -/
@[expose] def setCoverGadget (k : ℕ) (S : SetSystem) (r : ℕ) : TMCVDecisionInstance :=
  let U := setSystemGroundDistinct S
  let n := U.length
  let m₀ := S.sets.length
  let m := m₀ + 3
  let cands := (List.range m₀).map fun i => scVertP i 0
  ⟨⟨setCoverGadgetGraph k S, cands, r⟩, k * r + m * n⟩

/-- Complete polynomial-time and fpt-reduction from `SetCover` to fixed-degeneracy `TMCV`
(`D(G) = k`, `k ≥ 3`) for Theorem 1 and Corollary 1. -/
@[expose] def setCoverToTMCV (k : ℕ) (x : SetSystem × ℕ) : TMCVDecisionInstance :=
  let U := setSystemGroundDistinct x.1
  if U.isEmpty then fixedYesTMCV k
  else if x.2 == 0 then fixedNoTMCV k
  else if x.1.sets.length ≤ x.2 then
    if x.1.coverableBool then fixedYesTMCV k else fixedNoTMCV k
  else
    setCoverGadget k x.1 x.2

/-! #### Graph structure, exact degeneracy `k`, and exact TMCV objective on `setCoverGadgetGraph` -/

private lemma mem_verts_gadget_iff (k : ℕ) (S : SetSystem) (v : ℕ) :
    v ∈ (setCoverGadgetGraph k S).vertices ↔
      (∃ i < S.sets.length, ∃ t < k + 1, v = scVertP i t) ∨
      (∃ j < (setSystemGroundDistinct S).length, ∃ i < S.sets.length + 3, v = scVertQ j i) ∨
      (∃ j < (setSystemGroundDistinct S).length, ∃ t < k + 1, v = scVertR j t) := by
  simp only [setCoverGadgetGraph, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ((⟨i, hi, t, ht, rfl⟩ | ⟨j, hj, i, hi, rfl⟩) | ⟨j, hj, t, ht, rfl⟩)
    · exact Or.inl ⟨i, hi, t, ht, rfl⟩
    · exact Or.inr (Or.inl ⟨j, hj, i, hi, rfl⟩)
    · exact Or.inr (Or.inr ⟨j, hj, t, ht, rfl⟩)
  · rintro (⟨i, hi, t, ht, rfl⟩ | ⟨j, hj, i, hi, rfl⟩ | ⟨j, hj, t, ht, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, hi, t, ht, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, hj, i, hi, rfl⟩)
    · exact Or.inr ⟨j, hj, t, ht, rfl⟩

private lemma scVertP_mem_gadget (k : ℕ) (S : SetSystem) {i t : ℕ}
    (hi : i < S.sets.length) (ht : t < k + 1) :
    scVertP i t ∈ (setCoverGadgetGraph k S).vertices :=
  (mem_verts_gadget_iff k S _).mpr (Or.inl ⟨i, hi, t, ht, rfl⟩)

private lemma scVertQ_mem_gadget (k : ℕ) (S : SetSystem) {j i : ℕ}
    (hj : j < (setSystemGroundDistinct S).length) (hi : i < S.sets.length + 3) :
    scVertQ j i ∈ (setCoverGadgetGraph k S).vertices :=
  (mem_verts_gadget_iff k S _).mpr (Or.inr (Or.inl ⟨j, hj, i, hi, rfl⟩))

private lemma scVertR_mem_gadget (k : ℕ) (S : SetSystem) {j t : ℕ}
    (hj : j < (setSystemGroundDistinct S).length) (ht : t < k + 1) :
    scVertR j t ∈ (setCoverGadgetGraph k S).vertices :=
  (mem_verts_gadget_iff k S _).mpr (Or.inr (Or.inr ⟨j, hj, t, ht, rfl⟩))

private def cycNext (m i : ℕ) : ℕ := if i + 1 == m then 0 else i + 1

private lemma cycNext_eq_mod {m i : ℕ} (hi : i < m) : cycNext m i = (i + 1) % m := by
  unfold cycNext
  by_cases h : i + 1 = m
  · simp [h]
  · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]
    exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma cycNext_lt {m i : ℕ} (hi : i < m) : cycNext m i < m := by
  rw [cycNext_eq_mod hi]; exact Nat.mod_lt _ (by omega)

private lemma cycNext_ne_self {m i : ℕ} (hm : 3 ≤ m) (hi : i < m) : cycNext m i ≠ i := by
  rw [cycNext_eq_mod hi]
  by_cases h : i + 1 = m
  · rw [h, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma mem_edges_gadget_iff (k : ℕ) (S : SetSystem) (e : ℕ × ℕ) :
    e ∈ (setCoverGadgetGraph k S).edges ↔
      (∃ i < S.sets.length, ∃ s < k + 1, ∃ t < k + 1, s < t ∧ e = (scVertP i s, scVertP i t)) ∨
      (∃ j < (setSystemGroundDistinct S).length, ∃ s < k + 1, ∃ t < k + 1,
        s < t ∧ e = (scVertR j s, scVertR j t)) ∨
      (∃ j < (setSystemGroundDistinct S).length, ∃ i < S.sets.length + 3,
        e = (scVertQ j i, scVertQ j (cycNext (S.sets.length + 3) i))) ∨
      (∃ j < (setSystemGroundDistinct S).length, ∃ i < S.sets.length + 3, ∃ t < k - 3,
        e = (scVertQ j i, scVertR j (t + 1))) ∨
      (∃ j < (setSystemGroundDistinct S).length, ∃ i < S.sets.length + 3,
        e = if i < S.sets.length ∧ (setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i []
            then (scVertQ j i, scVertP i 0) else (scVertQ j i, scVertR j 0)) := by
  simp only [setCoverGadgetGraph, cycNext, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range]
  constructor
  · rintro ((((⟨i, hi, s, hs, t, ht, h⟩ | ⟨j, hj, s, hs, t, ht, h⟩) | ⟨j, hj, i, hi, h⟩) |
        ⟨j, hj, i, hi, t, ht, h⟩) | ⟨j, hj, i, hi, h⟩)
    · split_ifs at h with hst
      · simp only [List.mem_singleton] at h
        exact Or.inl ⟨i, hi, s, hs, t, ht, hst, h⟩
      · simp at h
    · split_ifs at h with hst
      · simp only [List.mem_singleton] at h
        exact Or.inr (Or.inl ⟨j, hj, s, hs, t, ht, hst, h⟩)
      · simp at h
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, i, hi, h.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, i, hi, t, ht, h.symm⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, i, hi, ?_⟩)))
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using h.symm
  · rintro (⟨i, hi, s, hs, t, ht, hst, rfl⟩ | ⟨j, hj, s, hs, t, ht, hst, rfl⟩ |
      ⟨j, hj, i, hi, rfl⟩ | ⟨j, hj, i, hi, t, ht, rfl⟩ | ⟨j, hj, i, hi, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i, hi, s, hs, t, ht, by simp [hst]⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, hj, s, hs, t, ht, by simp [hst]⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨j, hj, i, hi, rfl⟩))
    · exact Or.inl (Or.inr ⟨j, hj, i, hi, t, ht, rfl⟩)
    · refine Or.inr ⟨j, hj, i, hi, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]

private lemma gadget_adj_P_P {k : ℕ} {S : SetSystem} {i₁ t₁ i₂ t₂ : ℕ}
    (h1 : scVertP i₁ t₁ ∈ (setCoverGadgetGraph k S).vertices)
    (h2 : scVertP i₂ t₂ ∈ (setCoverGadgetGraph k S).vertices) :
    (setCoverGadgetGraph k S).induced.Adj ⟨scVertP i₁ t₁, h1⟩ ⟨scVertP i₂ t₂, h2⟩ ↔
      i₁ = i₂ ∧ t₁ ≠ t₂ := by
  have h1' : i₁ < S.sets.length ∧ t₁ < k + 1 := by
    rcases (mem_verts_gadget_iff k S _).mp h1 with ⟨i, hi, t, ht, heq⟩ |
      ⟨j, _, i, _, heq⟩ | ⟨j, _, t, _, heq⟩
    · obtain ⟨rfl, rfl⟩ := scVertP_inj heq; exact ⟨hi, ht⟩
    · exact absurd heq (scVertP_ne_Q _ _ _ _)
    · exact absurd heq (scVertP_ne_R _ _ _ _)
  have h2' : i₂ < S.sets.length ∧ t₂ < k + 1 := by
    rcases (mem_verts_gadget_iff k S _).mp h2 with ⟨i, hi, t, ht, heq⟩ |
      ⟨j, _, i, _, heq⟩ | ⟨j, _, t, _, heq⟩
    · obtain ⟨rfl, rfl⟩ := scVertP_inj heq; exact ⟨hi, ht⟩
    · exact absurd heq (scVertP_ne_Q _ _ _ _)
    · exact absurd heq (scVertP_ne_R _ _ _ _)
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj, mem_edges_gadget_iff, mem_edges_gadget_iff]
  constructor
  · rintro ⟨hne, h | h⟩
    · rcases h with ⟨i, _, s, _, t, _, hst, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ |
        ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := scVertP_inj heq.1
        obtain ⟨rfl, rfl⟩ := scVertP_inj heq.2
        exact ⟨rfl, Nat.ne_of_lt hst⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_R _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_Q _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_Q _ _ _ _)
      · split_ifs at heq <;>
          (simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_Q _ _ _ _))
    · rcases h with ⟨i, _, s, _, t, _, hst, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ |
        ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := scVertP_inj heq.1
        obtain ⟨rfl, rfl⟩ := scVertP_inj heq.2
        exact ⟨rfl, Nat.ne_of_gt hst⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_R _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_Q _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_Q _ _ _ _)
      · split_ifs at heq <;>
          (simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_Q _ _ _ _))
  · rintro ⟨rfl, hne⟩
    refine ⟨fun h => hne (scVertP_inj h).2, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (Or.inl ⟨i₁, h1'.1, t₁, h1'.2, t₂, h2'.2, hlt, rfl⟩)
    · exact Or.inr (Or.inl ⟨i₁, h1'.1, t₂, h2'.2, t₁, h1'.2, hgt, rfl⟩)

private lemma gadget_adj_R_R {k : ℕ} {S : SetSystem} {j₁ t₁ j₂ t₂ : ℕ}
    (h1 : scVertR j₁ t₁ ∈ (setCoverGadgetGraph k S).vertices)
    (h2 : scVertR j₂ t₂ ∈ (setCoverGadgetGraph k S).vertices) :
    (setCoverGadgetGraph k S).induced.Adj ⟨scVertR j₁ t₁, h1⟩ ⟨scVertR j₂ t₂, h2⟩ ↔
      j₁ = j₂ ∧ t₁ ≠ t₂ := by
  have h1' : j₁ < (setSystemGroundDistinct S).length ∧ t₁ < k + 1 := by
    rcases (mem_verts_gadget_iff k S _).mp h1 with ⟨_, _, _, _, heq⟩ |
      ⟨_, _, _, _, heq⟩ | ⟨j, hj, t, ht, heq⟩
    · exact absurd heq.symm (scVertP_ne_R _ _ _ _)
    · exact absurd heq.symm (scVertQ_ne_R _ _ _ _)
    · obtain ⟨rfl, rfl⟩ := scVertR_inj heq; exact ⟨hj, ht⟩
  have h2' : j₂ < (setSystemGroundDistinct S).length ∧ t₂ < k + 1 := by
    rcases (mem_verts_gadget_iff k S _).mp h2 with ⟨_, _, _, _, heq⟩ |
      ⟨_, _, _, _, heq⟩ | ⟨j, hj, t, ht, heq⟩
    · exact absurd heq.symm (scVertP_ne_R _ _ _ _)
    · exact absurd heq.symm (scVertQ_ne_R _ _ _ _)
    · obtain ⟨rfl, rfl⟩ := scVertR_inj heq; exact ⟨hj, ht⟩
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj, mem_edges_gadget_iff, mem_edges_gadget_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨j, _, s, _, t, _, hst, heq⟩ |
        ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertP_ne_R _ _ _ _)
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := scVertR_inj heq.1
        obtain ⟨rfl, rfl⟩ := scVertR_inj heq.2
        exact ⟨rfl, Nat.ne_of_lt hst⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertQ_ne_R _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertQ_ne_R _ _ _ _)
      · split_ifs at heq <;>
          (simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertQ_ne_R _ _ _ _))
    · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨j, _, s, _, t, _, hst, heq⟩ |
        ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertP_ne_R _ _ _ _)
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := scVertR_inj heq.1
        obtain ⟨rfl, rfl⟩ := scVertR_inj heq.2
        exact ⟨rfl, Nat.ne_of_gt hst⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertQ_ne_R _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertQ_ne_R _ _ _ _)
      · split_ifs at heq <;>
          (simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertQ_ne_R _ _ _ _))
  · rintro ⟨rfl, hne⟩
    refine ⟨fun h => hne (scVertR_inj h).2, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (Or.inr (Or.inl ⟨j₁, h1'.1, t₁, h1'.2, t₂, h2'.2, hlt, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨j₁, h1'.1, t₂, h2'.2, t₁, h1'.2, hgt, rfl⟩))

private lemma gadget_not_adj_P_R {k : ℕ} {S : SetSystem} {i t j s : ℕ}
    (h1 : scVertP i t ∈ (setCoverGadgetGraph k S).vertices)
    (h2 : scVertR j s ∈ (setCoverGadgetGraph k S).vertices) :
    ¬ (setCoverGadgetGraph k S).induced.Adj ⟨scVertP i t, h1⟩ ⟨scVertR j s, h2⟩ := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj, mem_edges_gadget_iff, mem_edges_gadget_iff]
  rintro ⟨_, h | h⟩
  · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ |
      ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩
    · simp only [Prod.mk.injEq] at heq; exact absurd heq.2.symm (scVertP_ne_R _ _ _ _)
    · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_R _ _ _ _)
    · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_Q _ _ _ _)
    · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_Q _ _ _ _)
    · split_ifs at heq <;>
        (simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_Q _ _ _ _))
  · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ |
      ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩
    · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertP_ne_R _ _ _ _)
    · simp only [Prod.mk.injEq] at heq; exact absurd heq.2 (scVertP_ne_R _ _ _ _)
    · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertQ_ne_R _ _ _ _)
    · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertQ_ne_R _ _ _ _)
    · split_ifs at heq <;>
        (simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertQ_ne_R _ _ _ _))

private lemma gadget_adj_Q_Q {k : ℕ} {S : SetSystem} {j₁ i₁ j₂ i₂ : ℕ}
    (h1 : scVertQ j₁ i₁ ∈ (setCoverGadgetGraph k S).vertices)
    (h2 : scVertQ j₂ i₂ ∈ (setCoverGadgetGraph k S).vertices) :
    (setCoverGadgetGraph k S).induced.Adj ⟨scVertQ j₁ i₁, h1⟩ ⟨scVertQ j₂ i₂, h2⟩ ↔
      j₁ = j₂ ∧ (cycNext (S.sets.length + 3) i₁ = i₂ ∨ cycNext (S.sets.length + 3) i₂ = i₁) := by
  have h1' : j₁ < (setSystemGroundDistinct S).length ∧ i₁ < S.sets.length + 3 := by
    rcases (mem_verts_gadget_iff k S _).mp h1 with ⟨_, _, _, _, heq⟩ |
      ⟨j, hj, i, hi, heq⟩ | ⟨_, _, _, _, heq⟩
    · exact absurd heq.symm (scVertP_ne_Q _ _ _ _)
    · obtain ⟨rfl, rfl⟩ := scVertQ_inj heq; exact ⟨hj, hi⟩
    · exact absurd heq (scVertQ_ne_R _ _ _ _)
  have h2' : j₂ < (setSystemGroundDistinct S).length ∧ i₂ < S.sets.length + 3 := by
    rcases (mem_verts_gadget_iff k S _).mp h2 with ⟨_, _, _, _, heq⟩ |
      ⟨j, hj, i, hi, heq⟩ | ⟨_, _, _, _, heq⟩
    · exact absurd heq.symm (scVertP_ne_Q _ _ _ _)
    · obtain ⟨rfl, rfl⟩ := scVertQ_inj heq; exact ⟨hj, hi⟩
    · exact absurd heq (scVertQ_ne_R _ _ _ _)
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj, mem_edges_gadget_iff, mem_edges_gadget_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ |
        ⟨j, _, i, _, heq⟩ | ⟨_, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertP_ne_Q _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertQ_ne_R _ _ _ _)
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := scVertQ_inj heq.1
        obtain ⟨rfl, rfl⟩ := scVertQ_inj heq.2
        exact ⟨rfl, Or.inl rfl⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.2 (scVertQ_ne_R _ _ _ _)
      · split_ifs at heq
        · simp only [Prod.mk.injEq] at heq; exact absurd heq.2.symm (scVertP_ne_Q _ _ _ _)
        · simp only [Prod.mk.injEq] at heq; exact absurd heq.2 (scVertQ_ne_R _ _ _ _)
    · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ |
        ⟨j, _, i, _, heq⟩ | ⟨_, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertP_ne_Q _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertQ_ne_R _ _ _ _)
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := scVertQ_inj heq.1
        obtain ⟨rfl, rfl⟩ := scVertQ_inj heq.2
        exact ⟨rfl, Or.inr rfl⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.2 (scVertQ_ne_R _ _ _ _)
      · split_ifs at heq
        · simp only [Prod.mk.injEq] at heq; exact absurd heq.2.symm (scVertP_ne_Q _ _ _ _)
        · simp only [Prod.mk.injEq] at heq; exact absurd heq.2 (scVertQ_ne_R _ _ _ _)
  · rintro ⟨rfl, h | h⟩
    · refine ⟨fun heq => cycNext_ne_self (by omega) h1'.2 (h.trans (scVertQ_inj heq).2.symm),
        Or.inl (Or.inr (Or.inr (Or.inl ⟨j₁, h1'.1, i₁, h1'.2, by rw [h]⟩)))⟩
    · refine ⟨fun heq => cycNext_ne_self (by omega) h2'.2 (h.trans (scVertQ_inj heq).2),
        Or.inr (Or.inr (Or.inr (Or.inl ⟨j₁, h2'.1, i₂, h2'.2, by rw [h]⟩)))⟩

private lemma gadget_adj_Q_P {k : ℕ} {S : SetSystem} {j i i' t : ℕ}
    (h1 : scVertQ j i ∈ (setCoverGadgetGraph k S).vertices)
    (h2 : scVertP i' t ∈ (setCoverGadgetGraph k S).vertices) :
    (setCoverGadgetGraph k S).induced.Adj ⟨scVertQ j i, h1⟩ ⟨scVertP i' t, h2⟩ ↔
      i' = i ∧ t = 0 ∧ i < S.sets.length ∧
        (setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i [] := by
  have h1' : j < (setSystemGroundDistinct S).length ∧ i < S.sets.length + 3 := by
    rcases (mem_verts_gadget_iff k S _).mp h1 with ⟨_, _, _, _, heq⟩ |
      ⟨j', hj', i'', hi'', heq⟩ | ⟨_, _, _, _, heq⟩
    · exact absurd heq.symm (scVertP_ne_Q _ _ _ _)
    · obtain ⟨rfl, rfl⟩ := scVertQ_inj heq; exact ⟨hj', hi''⟩
    · exact absurd heq (scVertQ_ne_R _ _ _ _)
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj, mem_edges_gadget_iff, mem_edges_gadget_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ |
        ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, heq⟩ | ⟨j', _, i'', _, heq⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertP_ne_Q _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertQ_ne_R _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.2 (scVertP_ne_Q _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.2 (scVertP_ne_R _ _ _ _)
      · split_ifs at heq with hcond
        · simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := scVertQ_inj heq.1
          obtain ⟨rfl, rfl⟩ := scVertP_inj heq.2
          exact ⟨rfl, rfl, hcond.1, hcond.2⟩
        · simp only [Prod.mk.injEq] at heq; exact absurd heq.2 (scVertP_ne_R _ _ _ _)
    · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ |
        ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.2.symm (scVertP_ne_Q _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_R _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_Q _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_Q _ _ _ _)
      · split_ifs at heq <;>
          (simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertP_ne_Q _ _ _ _))
  · rintro ⟨hi'eq, ht'eq, hi0, hmem⟩
    subst hi'eq; subst ht'eq
    refine ⟨(scVertP_ne_Q _ _ _ _).symm,
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, h1'.1, i', h1'.2, ?_⟩))))⟩
    simp only [hi0, hmem, and_self, ↓reduceIte]

private lemma gadget_adj_Q_R {k : ℕ} {S : SetSystem} {j i j' t : ℕ}
    (h1 : scVertQ j i ∈ (setCoverGadgetGraph k S).vertices)
    (h2 : scVertR j' t ∈ (setCoverGadgetGraph k S).vertices) :
    (setCoverGadgetGraph k S).induced.Adj ⟨scVertQ j i, h1⟩ ⟨scVertR j' t, h2⟩ ↔
      j' = j ∧ ((1 ≤ t ∧ t ≤ k - 3) ∨
        (t = 0 ∧ ¬ (i < S.sets.length ∧
          (setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i []))) := by
  have h1' : j < (setSystemGroundDistinct S).length ∧ i < S.sets.length + 3 := by
    rcases (mem_verts_gadget_iff k S _).mp h1 with ⟨_, _, _, _, heq⟩ |
      ⟨j'', hj'', i'', hi'', heq⟩ | ⟨_, _, _, _, heq⟩
    · exact absurd heq.symm (scVertP_ne_Q _ _ _ _)
    · obtain ⟨rfl, rfl⟩ := scVertQ_inj heq; exact ⟨hj'', hi''⟩
    · exact absurd heq (scVertQ_ne_R _ _ _ _)
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj, mem_edges_gadget_iff, mem_edges_gadget_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ |
        ⟨_, _, _, _, heq⟩ | ⟨j'', _, i'', _, s, hs, heq⟩ | ⟨j'', _, i'', _, heq⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertP_ne_Q _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1 (scVertQ_ne_R _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.2.symm (scVertQ_ne_R _ _ _ _)
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := scVertQ_inj heq.1
        obtain ⟨rfl, rfl⟩ := scVertR_inj heq.2
        exact ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩
      · split_ifs at heq with hcond
        · simp only [Prod.mk.injEq] at heq; exact absurd heq.2.symm (scVertP_ne_R _ _ _ _)
        · simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := scVertQ_inj heq.1
          obtain ⟨rfl, rfl⟩ := scVertR_inj heq.2
          exact ⟨rfl, Or.inr ⟨rfl, hcond⟩⟩
    · rcases h with ⟨_, _, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, _, heq⟩ |
        ⟨_, _, _, _, heq⟩ | ⟨_, _, _, _, _, _, heq⟩ | ⟨_, _, _, _, heq⟩
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertP_ne_R _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.2 (scVertQ_ne_R _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertQ_ne_R _ _ _ _)
      · simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertQ_ne_R _ _ _ _)
      · split_ifs at heq <;>
          (simp only [Prod.mk.injEq] at heq; exact absurd heq.1.symm (scVertQ_ne_R _ _ _ _))
  · rintro ⟨hj'eq, ⟨ht1, ht2⟩ | ⟨ht0, hnot⟩⟩
    · subst hj'eq
      refine ⟨scVertQ_ne_R _ _ _ _,
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨j', h1'.1, i, h1'.2, t - 1, by omega, ?_⟩))))⟩
      rw [Nat.sub_add_cancel ht1]
    · subst hj'eq; subst ht0
      refine ⟨scVertQ_ne_R _ _ _ _,
        Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨j', h1'.1, i, h1'.2, ?_⟩))))⟩
      simp only [hnot, ↓reduceIte]

/-- Every `Q_{j, i}` vertex in `setCoverGadgetGraph k S` (`k ≥ 3`) has exact degree `k`. -/
private lemma degree_scVertQ_eq {k : ℕ} (hk : 3 ≤ k) (S : SetSystem) {j i : ℕ}
    (hj : j < (setSystemGroundDistinct S).length) (hi : i < S.sets.length + 3) :
    (setCoverGadgetGraph k S).induced.degree ⟨scVertQ j i, scVertQ_mem_gadget k S hj hi⟩ = k := by
  let G := (setCoverGadgetGraph k S).induced
  let q : {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices} :=
    ⟨scVertQ j i, scVertQ_mem_gadget k S hj hi⟩
  let m := S.sets.length + 3
  have hm3 : 3 ≤ m := by omega
  let iNext := cycNext m i
  let iPrev := if i = 0 then m - 1 else i - 1
  have hiNext_lt : iNext < m := cycNext_lt hi
  have hiPrev_lt : iPrev < m := by dsimp only [iPrev]; split_ifs <;> omega
  have hprev_next : cycNext m iPrev = i := by
    rw [cycNext_eq_mod hiPrev_lt]
    dsimp only [iPrev]
    split_ifs with h0
    · subst h0; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
  have hnext_ne_prev : iNext ≠ iPrev := by
    rw [show iNext = (i + 1) % m from cycNext_eq_mod hi]
    dsimp only [iPrev]
    split_ifs with h0
    · subst h0; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · by_cases htop : i + 1 = m
      · rw [htop, Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
  let qNext : {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices} :=
    ⟨scVertQ j iNext, scVertQ_mem_gadget k S hj hiNext_lt⟩
  let qPrev : {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices} :=
    ⟨scVertQ j iPrev, scVertQ_mem_gadget k S hj hiPrev_lt⟩
  let linkVert : {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices} :=
    if hc : i < S.sets.length ∧ (setSystemGroundDistinct S).getD j 0 ∈ S.sets.getD i [] then
      ⟨scVertP i 0, scVertP_mem_gadget k S hc.1 (by omega)⟩
    else
      ⟨scVertR j 0, scVertR_mem_gadget k S hj (by omega)⟩
  let extraSet : Finset {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices} :=
    (Finset.range (k - 3)).attach.image fun t =>
      ⟨scVertR j (t.1 + 1), scVertR_mem_gadget k S hj (by have := Finset.mem_range.mp t.2; omega)⟩
  let Nset : Finset {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices} :=
    insert qNext (insert qPrev (insert linkVert extraSet))
  have hN_eq : G.neighborFinset q = Nset := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Nset, Finset.mem_insert, extraSet, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists]
    rcases (mem_verts_gadget_iff k S w.1).mp w.2 with
      ⟨i', hi', t, ht, hw⟩ | ⟨j', hj', i', hi', hw⟩ | ⟨j', hj', t, ht, hw⟩
    · have hw' : w = ⟨scVertP i' t, scVertP_mem_gadget k S hi' ht⟩ := Subtype.ext hw
      rw [hw', gadget_adj_Q_P]
      constructor
      · rintro ⟨rfl, rfl, hi0, hmem⟩
        right; right; left
        simp only [linkVert, hi0, hmem, and_self, ↓reduceDIte]
      · rintro (heq | heq | heq | ⟨s, hs, heq⟩)
        · exact absurd (congrArg Subtype.val heq) (scVertP_ne_Q _ _ _ _)
        · exact absurd (congrArg Subtype.val heq) (scVertP_ne_Q _ _ _ _)
        · dsimp only [linkVert] at heq
          split_ifs at heq with hc
          · obtain ⟨rfl, rfl⟩ := scVertP_inj (congrArg Subtype.val heq)
            exact ⟨rfl, rfl, hc.1, hc.2⟩
          · exact absurd (congrArg Subtype.val heq) (scVertP_ne_R _ _ _ _)
        · exact absurd (congrArg Subtype.val heq).symm (scVertP_ne_R _ _ _ _)
    · have hw' : w = ⟨scVertQ j' i', scVertQ_mem_gadget k S hj' hi'⟩ := Subtype.ext hw
      rw [hw', gadget_adj_Q_Q]
      constructor
      · rintro ⟨rfl, h | h⟩
        · left; exact Subtype.ext (by simp [qNext, iNext, m, h])
        · right; left
          have hi'_eq : i' = iPrev := by
            rw [cycNext_eq_mod hi'] at h
            dsimp only [iPrev]
            split_ifs with h0
            · subst h0
              by_cases htop : i' + 1 = m
              · omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
            · by_cases htop : i' + 1 = m
              · rw [htop, Nat.mod_self] at h; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
          exact Subtype.ext (by simp [qPrev, hi'_eq])
      · rintro (heq | heq | heq | ⟨s, hs, heq⟩)
        · obtain ⟨rfl, rfl⟩ := scVertQ_inj (congrArg Subtype.val heq)
          exact ⟨rfl, Or.inl rfl⟩
        · obtain ⟨rfl, rfl⟩ := scVertQ_inj (congrArg Subtype.val heq)
          exact ⟨rfl, Or.inr hprev_next⟩
        · dsimp only [linkVert] at heq
          split_ifs at heq
          · exact absurd (congrArg Subtype.val heq).symm (scVertP_ne_Q _ _ _ _)
          · exact absurd (congrArg Subtype.val heq) (scVertQ_ne_R _ _ _ _)
        · exact absurd (congrArg Subtype.val heq).symm (scVertQ_ne_R _ _ _ _)
    · have hw' : w = ⟨scVertR j' t, scVertR_mem_gadget k S hj' ht⟩ := Subtype.ext hw
      rw [hw', gadget_adj_Q_R]
      constructor
      · rintro ⟨rfl, ⟨ht1, ht2⟩ | ⟨rfl, hnot⟩⟩
        · right; right; right
          refine ⟨t - 1, Finset.mem_range.mpr (by omega), Subtype.ext ?_⟩
          dsimp only; rw [Nat.sub_add_cancel ht1]
        · right; right; left
          simp only [linkVert, hnot, ↓reduceDIte]
      · rintro (heq | heq | heq | ⟨s, hs, heq⟩)
        · exact absurd (congrArg Subtype.val heq).symm (scVertQ_ne_R _ _ _ _)
        · exact absurd (congrArg Subtype.val heq).symm (scVertQ_ne_R _ _ _ _)
        · dsimp only [linkVert] at heq
          split_ifs at heq with hc
          · exact absurd (congrArg Subtype.val heq).symm (scVertP_ne_R _ _ _ _)
          · obtain ⟨rfl, rfl⟩ := scVertR_inj (congrArg Subtype.val heq)
            exact ⟨rfl, Or.inr ⟨rfl, hc⟩⟩
        · obtain ⟨rfl, rfl⟩ := scVertR_inj (congrArg Subtype.val heq)
          have hs' := Finset.mem_range.mp hs
          exact ⟨rfl, Or.inl ⟨by omega, by omega⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hN_eq]
  have hex_card : extraSet.card = k - 3 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (by have := (scVertR_inj (congrArg Subtype.val hab)).2; omega)
  have hlink_not_ex : linkVert ∉ extraSet := by
    simp only [extraSet, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, not_exists]
    intro s _ heq
    dsimp only [linkVert] at heq
    split_ifs at heq
    · exact absurd (congrArg Subtype.val heq).symm (scVertP_ne_R _ _ _ _)
    · have := (scVertR_inj (congrArg Subtype.val heq)).2; omega
  have hprev_not : qPrev ∉ insert linkVert extraSet := by
    simp only [Finset.mem_insert, extraSet, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, not_or, not_exists]
    refine ⟨fun heq => ?_, fun s _ heq =>
      absurd (congrArg Subtype.val heq).symm (scVertQ_ne_R _ _ _ _)⟩
    dsimp only [linkVert] at heq
    split_ifs at heq
    · exact absurd (congrArg Subtype.val heq).symm (scVertP_ne_Q _ _ _ _)
    · exact absurd (congrArg Subtype.val heq) (scVertQ_ne_R _ _ _ _)
  have hnext_not : qNext ∉ insert qPrev (insert linkVert extraSet) := by
    simp only [Finset.mem_insert, extraSet, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, not_or, not_exists]
    refine ⟨fun heq => hnext_ne_prev (scVertQ_inj (congrArg Subtype.val heq)).2,
      fun heq => ?_, fun s _ heq => absurd (congrArg Subtype.val heq).symm (scVertQ_ne_R _ _ _ _)⟩
    dsimp only [linkVert] at heq
    split_ifs at heq
    · exact absurd (congrArg Subtype.val heq).symm (scVertP_ne_Q _ _ _ _)
    · exact absurd (congrArg Subtype.val heq) (scVertQ_ne_R _ _ _ _)
  rw [Finset.card_insert_of_notMem hnext_not, Finset.card_insert_of_notMem hprev_not,
    Finset.card_insert_of_notMem hlink_not_ex, hex_card]
  omega

/-- Every vertex of `setCoverGadgetGraph k S` (`k ≥ 3`, `n ≥ 1`) has exact coreness `k`, and the
graph has exact degeneracy `k`. -/
private lemma gadget_coreness_and_degeneracy {k : ℕ} (hk : 3 ≤ k) {S : SetSystem}
    (hn : 0 < (setSystemGroundDistinct S).length) :
    (setCoverGadgetGraph k S).induced.degeneracy = k ∧
      ∀ v : {w : ℕ // w ∈ (setCoverGadgetGraph k S).vertices},
        coreness (setCoverGadgetGraph k S).induced v = k := by
  let G := (setCoverGadgetGraph k S).induced
  -- Step 1: every vertex has degree ≥ k, so kCoreVerts G k = Finset.univ.
  have hdeg_ge : ∀ v : {w : ℕ // w ∈ (setCoverGadgetGraph k S).vertices},
      k ≤ #(Finset.univ.filter (G.Adj v)) := by
    intro v
    rcases (mem_verts_gadget_iff k S v.1).mp v.2 with
      ⟨i, hi, t, ht, hv⟩ | ⟨j, hj, i, hi, hv⟩ | ⟨j, hj, t, ht, hv⟩
    · have hv' : v = ⟨scVertP i t, scVertP_mem_gadget k S hi ht⟩ := Subtype.ext hv
      rw [hv']
      let mates : Finset {w : ℕ // w ∈ (setCoverGadgetGraph k S).vertices} :=
        ((Finset.range (k + 1)).erase t).attach.image fun s =>
          ⟨scVertP i s.1, scVertP_mem_gadget k S hi
            (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩
      have hsub : mates ⊆
          Finset.univ.filter (G.Adj ⟨scVertP i t, scVertP_mem_gadget k S hi ht⟩) := by
        intro w hw
        obtain ⟨⟨s, hs⟩, -, rfl⟩ := Finset.mem_image.mp hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (gadget_adj_P_P _ _).mpr ⟨rfl, (Finset.mem_erase.mp hs).1.symm⟩
      have hcard : mates.card = k := by
        rw [Finset.card_image_of_injective]
        · simp [Finset.card_erase_of_mem (Finset.mem_range.mpr ht)]
        · intro a b hab; exact Subtype.ext (scVertP_inj (congrArg Subtype.val hab)).2
      exact hcard.symm.trans_le (Finset.card_le_card hsub)
    · have hv' : v = ⟨scVertQ j i, scVertQ_mem_gadget k S hj hi⟩ := Subtype.ext hv
      rw [hv']
      have hfilt : Finset.univ.filter (G.Adj ⟨scVertQ j i, scVertQ_mem_gadget k S hj hi⟩) =
          G.neighborFinset ⟨scVertQ j i, scVertQ_mem_gadget k S hj hi⟩ := by
        ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree, degree_scVertQ_eq hk S hj hi]
    · have hv' : v = ⟨scVertR j t, scVertR_mem_gadget k S hj ht⟩ := Subtype.ext hv
      rw [hv']
      let mates : Finset {w : ℕ // w ∈ (setCoverGadgetGraph k S).vertices} :=
        ((Finset.range (k + 1)).erase t).attach.image fun s =>
          ⟨scVertR j s.1, scVertR_mem_gadget k S hj
            (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩
      have hsub : mates ⊆
          Finset.univ.filter (G.Adj ⟨scVertR j t, scVertR_mem_gadget k S hj ht⟩) := by
        intro w hw
        obtain ⟨⟨s, hs⟩, -, rfl⟩ := Finset.mem_image.mp hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (gadget_adj_R_R _ _).mpr ⟨rfl, (Finset.mem_erase.mp hs).1.symm⟩
      have hcard : mates.card = k := by
        rw [Finset.card_image_of_injective]
        · simp [Finset.card_erase_of_mem (Finset.mem_range.mpr ht)]
        · intro a b hab; exact Subtype.ext (scVertR_inj (congrArg Subtype.val hab)).2
      exact hcard.symm.trans_le (Finset.card_le_card hsub)
  have hall_k : ∀ v : {w : ℕ // w ∈ (setCoverGadgetGraph k S).vertices}, k ≤ coreness G v := by
    intro v
    exact (mem_kCoreVerts_iff_le_coreness G v k).mp
      (subset_kCoreVerts_of_minDegree (fun u _ => hdeg_ge u) (Finset.mem_univ v))
  -- Step 2: `G.degeneracy ≤ k` via `IsSubgraphDegenerate k`.
  have hdeg_le : G.degeneracy ≤ k := by
    rw [G.degeneracy_le_iff_of_finite, SimpleGraph.isSubgraphDegenerate_iff]
    intro T _ hTne
    by_cases hhasQ : ∃ v ∈ T, ∃ j < (setSystemGroundDistinct S).length,
        ∃ i < S.sets.length + 3, v.1 = scVertQ j i
    · obtain ⟨v, hvT, j, hj, i, hi, hv⟩ := hhasQ
      refine ⟨v, hvT, ?_⟩
      have hsub : ({w ∈ T | G.Adj v w} : Set _) ⊆ (G.neighborFinset v : Set _) := by
        intro w hw; exact Finset.mem_coe.mpr ((G.mem_neighborFinset v w).mpr hw.2)
      have hnc := (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
        (Set.ncard_coe_finset _)
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hnc
      have hdegv : G.degree v = k := by
        have hv' : v = ⟨scVertQ j i, scVertQ_mem_gadget k S hj hi⟩ := Subtype.ext hv
        rw [hv']
        exact degree_scVertQ_eq hk S hj hi
      rw [hdegv] at hnc
      exact hnc
    · obtain ⟨v, hvT⟩ := hTne
      refine ⟨v, hvT, ?_⟩
      rcases (mem_verts_gadget_iff k S v.1).mp v.2 with
        ⟨i, hi, t, ht, hv⟩ | ⟨j, hj, i, hi, hv⟩ | ⟨j, hj, t, ht, hv⟩
      · have hv' : v = ⟨scVertP i t, scVertP_mem_gadget k S hi ht⟩ := Subtype.ext hv
        let cliqueP : Finset {w : ℕ // w ∈ (setCoverGadgetGraph k S).vertices} :=
          ((Finset.range (k + 1)).erase t).attach.image fun s =>
            ⟨scVertP i s.1, scVertP_mem_gadget k S hi
              (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩
        have hsub : ({w ∈ T | G.Adj v w} : Set _) ⊆ (cliqueP : Set _) := by
          intro w ⟨hwT, hadj⟩
          rcases (mem_verts_gadget_iff k S w.1).mp w.2 with
            ⟨i', hi', s, hs, hw⟩ | ⟨j', hj', i', hi', hw⟩ | ⟨j', hj', s, hs, hw⟩
          · have hw' : w = ⟨scVertP i' s, scVertP_mem_gadget k S hi' hs⟩ := Subtype.ext hw
            rw [hv', hw', gadget_adj_P_P] at hadj
            rcases hadj with ⟨rfl, hts⟩
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨⟨s, Finset.mem_erase.mpr ⟨hts.symm, Finset.mem_range.mpr hs⟩⟩,
                Finset.mem_attach _ _, hw'.symm⟩)
          · exact absurd ⟨w, hwT, j', hj', i', hi', hw⟩ hhasQ
          · have hw' : w = ⟨scVertR j' s, scVertR_mem_gadget k S hj' hs⟩ := Subtype.ext hw
            rw [hv', hw'] at hadj
            exact absurd hadj (gadget_not_adj_P_R _ _)
        have hcard : cliqueP.card = k := by
          rw [Finset.card_image_of_injective]
          · simp [Finset.card_erase_of_mem (Finset.mem_range.mpr ht)]
          · intro a b hab; exact Subtype.ext (scVertP_inj (congrArg Subtype.val hab)).2
        exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
          ((Set.ncard_coe_finset _).trans hcard)
      · exact absurd ⟨v, hvT, j, hj, i, hi, hv⟩ hhasQ
      · have hv' : v = ⟨scVertR j t, scVertR_mem_gadget k S hj ht⟩ := Subtype.ext hv
        let cliqueR : Finset {w : ℕ // w ∈ (setCoverGadgetGraph k S).vertices} :=
          ((Finset.range (k + 1)).erase t).attach.image fun s =>
            ⟨scVertR j s.1, scVertR_mem_gadget k S hj
              (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩
        have hsub : ({w ∈ T | G.Adj v w} : Set _) ⊆ (cliqueR : Set _) := by
          intro w ⟨hwT, hadj⟩
          rcases (mem_verts_gadget_iff k S w.1).mp w.2 with
            ⟨i', hi', s, hs, hw⟩ | ⟨j', hj', i', hi', hw⟩ | ⟨j', hj', s, hs, hw⟩
          · have hw' : w = ⟨scVertP i' s, scVertP_mem_gadget k S hi' hs⟩ := Subtype.ext hw
            rw [hv', hw'] at hadj
            exact absurd hadj.symm (gadget_not_adj_P_R _ _)
          · exact absurd ⟨w, hwT, j', hj', i', hi', hw⟩ hhasQ
          · have hw' : w = ⟨scVertR j' s, scVertR_mem_gadget k S hj' hs⟩ := Subtype.ext hw
            rw [hv', hw', gadget_adj_R_R] at hadj
            rcases hadj with ⟨rfl, hts⟩
            exact Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨⟨s, Finset.mem_erase.mpr ⟨hts.symm, Finset.mem_range.mpr hs⟩⟩,
                Finset.mem_attach _ _, hw'.symm⟩)
        have hcard : cliqueR.card = k := by
          rw [Finset.card_image_of_injective]
          · simp [Finset.card_erase_of_mem (Finset.mem_range.mpr ht)]
          · intro a b hab; exact Subtype.ext (scVertR_inj (congrArg Subtype.val hab)).2
        exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
          ((Set.ncard_coe_finset _).trans hcard)
  have hcore_eq : ∀ v, coreness G v = k := by
    intro v
    have hle : coreness G v ≤ k := by
      have hsup : coreness G v ≤ Finset.univ.sup (coreness G) :=
        Finset.le_sup (f := coreness G) (Finset.mem_univ v)
      rw [← degeneracy_eq_sup_coreness] at hsup
      exact hsup.trans hdeg_le
    exact le_antisymm hle (hall_k v)
  have hne : (Finset.univ : Finset {w : ℕ // w ∈ (setCoverGadgetGraph k S).vertices}).Nonempty :=
    ⟨⟨scVertR 0 0, scVertR_mem_gadget k S hn (by omega)⟩, Finset.mem_univ _⟩
  refine ⟨?_, hcore_eq⟩
  rw [degeneracy_eq_sup_coreness, show coreness G = fun _ => k from funext hcore_eq,
    Finset.sup_const hne]

/-- Exact formula for `tmcvObj` on `setCoverGadget k S r` for any candidate deletion set
`B ⊆ candFinset`: `tmcvObj G B = k * |I| + (m₀ + 3) * |covered(I)|`, where `I` is the set of
indices `i < m₀` with `P_{i, 0} ∈ B`. -/
private lemma gadget_tmcvObj_eq {k : ℕ} (hk : 3 ≤ k) {S : SetSystem}
    (hn : 0 < (setSystemGroundDistinct S).length) (r : ℕ)
    {B : Finset {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices}}
    (hB : B ⊆ (setCoverGadget k S r).inst.candFinset) :
    let U := setSystemGroundDistinct S
    let I : Finset (Fin S.sets.length) :=
      Finset.univ.filter fun i =>
        (⟨scVertP i.1 0, scVertP_mem_gadget k S i.2 (by omega)⟩ :
          {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices}) ∈ B
    let covered : Finset (Fin U.length) :=
      Finset.univ.filter fun j => ∃ i ∈ I, U.getD j.1 0 ∈ S.sets.getD i.1 []
    tmcvObj (setCoverGadgetGraph k S).induced B =
      k * I.card + (S.sets.length + 3) * covered.card := by
  intro U I covered
  let G := (setCoverGadgetGraph k S).induced
  let m := S.sets.length + 3
  have hcore_all : ∀ v, coreness G v = k := (gadget_coreness_and_degeneracy hk hn).2
  -- Every vertex in `B` is `P_{i, 0}` for some `i ∈ I`.
  have hB_mem : ∀ v ∈ B, ∃ i : Fin S.sets.length,
      v = ⟨scVertP i.1 0, scVertP_mem_gadget k S i.2 (by omega)⟩ ∧ i ∈ I := by
    intro v hvB
    have hcand := (TMCVInstance.mem_candFinset _ _).mp (hB hvB)
    simp only [setCoverGadget, List.mem_map, List.mem_range] at hcand
    obtain ⟨i, hi, hv⟩ := hcand
    have hv' : v = ⟨scVertP i 0, scVertP_mem_gadget k S hi (by omega)⟩ := Subtype.ext hv.symm
    exact ⟨⟨i, hi⟩, hv', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv' ▸ hvB⟩⟩
  -- Define the exact surviving `k`-core `Skeep` in `deleteGraph G B`.
  let Skeep : Finset {v : {w : ℕ // w ∈ (setCoverGadgetGraph k S).vertices} // v ∉ B} :=
    Finset.univ.filter fun u =>
      (∃ i : Fin S.sets.length, ∃ t < k + 1, u.1.1 = scVertP i.1 t ∧ i ∉ I) ∨
      (∃ j : Fin U.length, ∃ i < m, u.1.1 = scVertQ j.1 i ∧ j ∉ covered) ∨
      (∃ j : Fin U.length, ∃ t < k + 1, u.1.1 = scVertR j.1 t)
  -- Helper: vertices of `R` and `Q`, and `P_{i, t}` (`i ∉ I`), are never in `B`.
  have hR_notB : ∀ (j : Fin U.length) (t : ℕ) (ht : t < k + 1),
      (⟨scVertR j.1 t, scVertR_mem_gadget k S j.2 ht⟩ :
        {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices}) ∉ B := by
    intro j t ht hmem
    obtain ⟨i, hi, -⟩ := hB_mem _ hmem
    exact absurd (congrArg Subtype.val hi).symm (scVertP_ne_R _ _ _ _)
  have hQ_notB : ∀ (j : Fin U.length) (i : ℕ) (hi : i < m),
      (⟨scVertQ j.1 i, scVertQ_mem_gadget k S j.2 hi⟩ :
        {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices}) ∉ B := by
    intro j i hi hmem
    obtain ⟨i', hi', -⟩ := hB_mem _ hmem
    exact absurd (congrArg Subtype.val hi').symm (scVertP_ne_Q _ _ _ _)
  have hP_notB_of_notI : ∀ (i : Fin S.sets.length) (t : ℕ) (ht : t < k + 1), i ∉ I →
      (⟨scVertP i.1 t, scVertP_mem_gadget k S i.2 ht⟩ :
        {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices}) ∉ B := by
    intro i t ht hiI hmem
    obtain ⟨i', hi', hi'I⟩ := hB_mem _ hmem
    obtain ⟨hii, _⟩ := scVertP_inj (congrArg Subtype.val hi')
    exact hiI (Fin.ext hii ▸ hi'I)
  have hP_pos_notB : ∀ (i : Fin S.sets.length) (t : ℕ) (ht0 : 0 < t) (ht : t < k + 1),
      (⟨scVertP i.1 t, scVertP_mem_gadget k S i.2 ht⟩ :
        {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices}) ∉ B := by
    intro i t ht0 ht hmem
    obtain ⟨i', hi', -⟩ := hB_mem _ hmem
    have := (scVertP_inj (congrArg Subtype.val hi')).2; omega
  -- Part A: `Skeep ⊆ kCoreVerts (deleteGraph G B) k`.
  have hkeep_sub : Skeep ⊆ kCoreVerts (deleteGraph G B) k := by
    refine subset_kCoreVerts_of_minDegree fun u hu => ?_
    rcases (Finset.mem_filter.mp hu).2 with
      ⟨i, t, ht, huP, hiI⟩ | ⟨j, l, hl, huQ, hjcov⟩ | ⟨j, t, ht, huR⟩
    · -- `u = P_{i, t}` with `i ∉ I`: all `k` clique mates `P_{i, s}` (`s ≠ t`) lie in `Skeep`.
      let mates : Finset {v : {w : ℕ // w ∈ (setCoverGadgetGraph k S).vertices} // v ∉ B} :=
        ((Finset.range (k + 1)).erase t).attach.image fun s =>
          ⟨⟨scVertP i.1 s.1, scVertP_mem_gadget k S i.2
            (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩,
            hP_notB_of_notI i s.1 (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2) hiI⟩
      have hsub : mates ⊆ Skeep.filter ((deleteGraph G B).Adj u) := by
        intro w hw
        obtain ⟨⟨s, hs⟩, -, rfl⟩ := Finset.mem_image.mp hw
        have hs' := Finset.mem_erase.mp hs
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inl ⟨i, s, Finset.mem_range.mp hs'.2, rfl, hiI⟩⟩, ?_⟩
        change G.Adj u.1 ⟨scVertP i.1 s, _⟩
        have hu' : u.1 = ⟨scVertP i.1 t, scVertP_mem_gadget k S i.2 ht⟩ := Subtype.ext huP
        rw [hu', gadget_adj_P_P]
        exact ⟨rfl, hs'.1.symm⟩
      have hcard : mates.card = k := by
        rw [Finset.card_image_of_injective]
        · simp [Finset.card_erase_of_mem (Finset.mem_range.mpr ht)]
        · intro a b hab
          exact Subtype.ext (scVertP_inj (congrArg (fun z => z.1.1) hab)).2
      exact hcard.symm.trans_le (Finset.card_le_card hsub)
    · -- `u = Q_{j, l}` with `j ∉ covered`: all `k` neighbors of `u` in `G` lie in `Skeep`.
      have hu' : u.1 = ⟨scVertQ j.1 l, scVertQ_mem_gadget k S j.2 hl⟩ := Subtype.ext huQ
      have hall_in : ∀ w : {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices},
          G.Adj u.1 w → ∃ hwB : w ∉ B, (⟨w, hwB⟩ : {v // v ∉ B}) ∈ Skeep := by
        intro w hadj
        rw [hu'] at hadj
        rcases (mem_verts_gadget_iff k S w.1).mp w.2 with
          ⟨i', hi', t, ht, hw⟩ | ⟨j', hj', l', hl', hw⟩ | ⟨j', hj', t, ht, hw⟩
        · have hw' : w = ⟨scVertP i' t, scVertP_mem_gadget k S hi' ht⟩ := Subtype.ext hw
          rw [hw', gadget_adj_Q_P] at hadj
          rcases hadj with ⟨hi'l, rfl, hl0, hmem⟩
          subst hi'l
          have hiI : (⟨i', hl0⟩ : Fin S.sets.length) ∉ I := fun hI =>
            hjcov (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨i', hl0⟩, hI, hmem⟩⟩)
          have hwB : w ∉ B := hw' ▸ hP_notB_of_notI ⟨i', hl0⟩ 0 (by omega) hiI
          exact ⟨hwB, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inl ⟨⟨i', hl0⟩, 0, by omega, hw, hiI⟩⟩⟩
        · have hw' : w = ⟨scVertQ j' l', scVertQ_mem_gadget k S hj' hl'⟩ := Subtype.ext hw
          rw [hw', gadget_adj_Q_Q] at hadj
          rcases hadj with ⟨rfl, _⟩
          have hwB : w ∉ B := hw' ▸ hQ_notB j l' hl'
          exact ⟨hwB, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inr (Or.inl ⟨j, l', hl', hw, hjcov⟩)⟩⟩
        · have hw' : w = ⟨scVertR j' t, scVertR_mem_gadget k S hj' ht⟩ := Subtype.ext hw
          rw [hw', gadget_adj_Q_R] at hadj
          rcases hadj with ⟨rfl, _⟩
          have hwB : w ∉ B := hw' ▸ hR_notB j t ht
          exact ⟨hwB, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inr (Or.inr ⟨j, t, ht, hw⟩)⟩⟩
      have hcard_le : (G.neighborFinset u.1).card ≤ #(Skeep.filter ((deleteGraph G B).Adj u)) := by
        refine Finset.card_le_card_of_injOn
          (fun w => if h : G.Adj u.1 w then ⟨w, (hall_in w h).1⟩ else u)
          (fun w hw => ?_) (fun x hx y hy hxy => ?_)
        · have hadj : G.Adj u.1 w := (G.mem_neighborFinset u.1 w).mp hw
          simp only [hadj, ↓reduceDIte]
          exact Finset.mem_filter.mpr ⟨(hall_in w hadj).2, hadj⟩
        · have hx' : G.Adj u.1 x := (G.mem_neighborFinset u.1 x).mp hx
          have hy' : G.Adj u.1 y := (G.mem_neighborFinset u.1 y).mp hy
          simp only [hx', hy', ↓reduceDIte, Subtype.mk.injEq] at hxy
          exact hxy
      rw [SimpleGraph.card_neighborFinset_eq_degree, hu', degree_scVertQ_eq hk S j.2 hl] at hcard_le
      exact hcard_le
    · -- `u = R_{j, t}`: all `k` clique mates `R_{j, s}` (`s ≠ t`) lie in `Skeep`.
      let mates : Finset {v : {w : ℕ // w ∈ (setCoverGadgetGraph k S).vertices} // v ∉ B} :=
        ((Finset.range (k + 1)).erase t).attach.image fun s =>
          ⟨⟨scVertR j.1 s.1, scVertR_mem_gadget k S j.2
            (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩,
            hR_notB j s.1 (Finset.mem_range.mp (Finset.mem_erase.mp s.2).2)⟩
      have hsub : mates ⊆ Skeep.filter ((deleteGraph G B).Adj u) := by
        intro w hw
        obtain ⟨⟨s, hs⟩, -, rfl⟩ := Finset.mem_image.mp hw
        have hs' := Finset.mem_erase.mp hs
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inr (Or.inr ⟨j, s, Finset.mem_range.mp hs'.2, rfl⟩)⟩, ?_⟩
        change G.Adj u.1 ⟨scVertR j.1 s, _⟩
        have hu' : u.1 = ⟨scVertR j.1 t, scVertR_mem_gadget k S j.2 ht⟩ := Subtype.ext huR
        rw [hu', gadget_adj_R_R]
        exact ⟨rfl, hs'.1.symm⟩
      have hcard : mates.card = k := by
        rw [Finset.card_image_of_injective]
        · simp [Finset.card_erase_of_mem (Finset.mem_range.mpr ht)]
        · intro a b hab
          exact Subtype.ext (scVertR_inj (congrArg (fun z => z.1.1) hab)).2
      exact hcard.symm.trans_le (Finset.card_le_card hsub)
  -- Part B: `kCoreVerts (deleteGraph G B) k ⊆ Skeep`.
  have hkcore_sub : kCoreVerts (deleteGraph G B) k ⊆ Skeep := by
    intro u hu
    by_contra hnot
    -- Helper: `Q_{j, l} ∉ kCoreVerts` cascades around the cycle when `j ∈ covered`.
    have hQ_not_kcore : ∀ (j : Fin U.length) (iStar : Fin S.sets.length),
        iStar ∈ I → U.getD j.1 0 ∈ S.sets.getD iStar.1 [] →
        ∀ (d : ℕ),
          (⟨⟨scVertQ j.1 ((iStar.1 + d) % m),
            scVertQ_mem_gadget k S j.2 (Nat.mod_lt _ (by omega))⟩,
            hQ_notB j ((iStar.1 + d) % m) (Nat.mod_lt _ (by omega))⟩ :
            {v // v ∉ B}) ∉ kCoreVerts (deleteGraph G B) k := by
      intro j iStar hiStar hcov d
      induction d with
      | zero =>
        intro hmem
        have hmod : (iStar.1 + 0) % m = iStar.1 := Nat.mod_eq_of_lt (by omega)
        have hdeg := le_card_filter_adj_kCoreVerts (deleteGraph G B) k _ hmem
        let pVert : {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices} :=
          ⟨scVertP iStar.1 0, scVertP_mem_gadget k S iStar.2 (by omega)⟩
        let qVert : {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices} :=
          ⟨scVertQ j.1 ((iStar.1 + 0) % m),
            scVertQ_mem_gadget k S j.2 (Nat.mod_lt _ (by omega))⟩
        have hpB : pVert ∈ B := (Finset.mem_filter.mp hiStar).2
        have hp_adj : G.Adj qVert pVert := by
          have hqeq : qVert = ⟨scVertQ j.1 iStar.1, scVertQ_mem_gadget k S j.2 (by omega)⟩ :=
            Subtype.ext (by dsimp only [qVert]; rw [hmod])
          rw [hqeq, gadget_adj_Q_P]
          exact ⟨rfl, rfl, iStar.2, hcov⟩
        have hlt : #((kCoreVerts (deleteGraph G B) k).filter ((deleteGraph G B).Adj
            ⟨qVert, hQ_notB j _ (Nat.mod_lt _ (by omega))⟩)) ≤
              (G.neighborFinset qVert).card - 1 := by
          have hle := Finset.card_le_card_of_injOn
            (s := (kCoreVerts (deleteGraph G B) k).filter ((deleteGraph G B).Adj
              ⟨qVert, hQ_notB j _ (Nat.mod_lt _ (by omega))⟩))
            (t := (G.neighborFinset qVert).erase pVert)
            Subtype.val (fun w hw => ?_) (fun _ _ _ _ h => Subtype.ext h)
          · rwa [Finset.card_erase_of_mem ((G.mem_neighborFinset qVert pVert).mpr hp_adj)] at hle
          · rcases Finset.mem_filter.mp hw with ⟨_, hadj⟩
            refine Finset.mem_erase.mpr ⟨fun heq => w.2 (heq ▸ hpB),
              (G.mem_neighborFinset qVert w.1).mpr hadj⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree,
          degree_scVertQ_eq hk S j.2 (Nat.mod_lt _ (by omega))] at hlt
        dsimp only [qVert] at hlt
        omega
      | succ d ih =>
        intro hmem
        have hdeg := le_card_filter_adj_kCoreVerts (deleteGraph G B) k _ hmem
        let qPrevVert : {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices} :=
          ⟨scVertQ j.1 ((iStar.1 + d) % m),
            scVertQ_mem_gadget k S j.2 (Nat.mod_lt _ (by omega))⟩
        let qCurVert : {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices} :=
          ⟨scVertQ j.1 ((iStar.1 + (d + 1)) % m),
            scVertQ_mem_gadget k S j.2 (Nat.mod_lt _ (by omega))⟩
        have hadj_prev : G.Adj qCurVert qPrevVert := by
          rw [gadget_adj_Q_Q]
          refine ⟨rfl, Or.inr ?_⟩
          rw [cycNext_eq_mod (Nat.mod_lt _ (by omega)), Nat.mod_add_mod, Nat.add_assoc]
        have hlt : #((kCoreVerts (deleteGraph G B) k).filter ((deleteGraph G B).Adj
            ⟨qCurVert, hQ_notB j _ (Nat.mod_lt _ (by omega))⟩)) ≤
              (G.neighborFinset qCurVert).card - 1 := by
          have hle := Finset.card_le_card_of_injOn
            (s := (kCoreVerts (deleteGraph G B) k).filter ((deleteGraph G B).Adj
              ⟨qCurVert, hQ_notB j _ (Nat.mod_lt _ (by omega))⟩))
            (t := (G.neighborFinset qCurVert).erase qPrevVert)
            Subtype.val (fun w hw => ?_) (fun _ _ _ _ h => Subtype.ext h)
          · rwa [Finset.card_erase_of_mem ((G.mem_neighborFinset qCurVert qPrevVert).mpr
              hadj_prev)] at hle
          · rcases Finset.mem_filter.mp hw with ⟨hwk, hadj⟩
            refine Finset.mem_erase.mpr ⟨fun heq => ?_,
              (G.mem_neighborFinset qCurVert w.1).mpr hadj⟩
            have hw_eq : w = ⟨qPrevVert, hQ_notB j _ (Nat.mod_lt _ (by omega))⟩ := Subtype.ext heq
            exact ih (hw_eq ▸ hwk)
        rw [SimpleGraph.card_neighborFinset_eq_degree,
          degree_scVertQ_eq hk S j.2 (Nat.mod_lt _ (by omega))] at hlt
        dsimp only [qCurVert] at hlt
        omega
    rcases (mem_verts_gadget_iff k S u.1.1).mp u.1.2 with
      ⟨i, hi, t, ht, huP⟩ | ⟨j, hj, l, hl, huQ⟩ | ⟨j, hj, t, ht, huR⟩
    · have hiI : (⟨i, hi⟩ : Fin S.sets.length) ∈ I := by
        by_contra hnotI
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨⟨i, hi⟩, t, ht, huP, hnotI⟩⟩)
      have ht0 : 0 < t := by
        by_contra h0
        have ht_eq : t = 0 := by omega
        subst ht_eq
        have huB : u.1 ∈ B := by
          have : u.1 = ⟨scVertP i 0, scVertP_mem_gadget k S hi (by omega)⟩ := Subtype.ext huP
          rw [this]; exact (Finset.mem_filter.mp hiI).2
        exact u.2 huB
      -- `u = P_{i, t}` with `i ∈ I`, `1 ≤ t ≤ k`: has at most `k - 1` neighbors in `G \ B`.
      have hdeg := le_card_filter_adj_kCoreVerts (deleteGraph G B) k u hu
      let mates : Finset ℕ := ((Finset.range (k + 1)).erase 0).erase t
      have hle : #((kCoreVerts (deleteGraph G B) k).filter ((deleteGraph G B).Adj u)) ≤
          mates.card := by
        refine Finset.card_le_card_of_injOn (fun w =>
            if h : ∃ s < k + 1, w.1.1 = scVertP i s then h.choose else 0)
          (fun w hw => ?_) (fun x hx y hy hxy => ?_)
        · have hadj : G.Adj u.1 w.1 := (Finset.mem_filter.mp hw).2
          have hu' : u.1 = ⟨scVertP i t, scVertP_mem_gadget k S hi ht⟩ := Subtype.ext huP
          rcases (mem_verts_gadget_iff k S w.1.1).mp w.1.2 with
            ⟨i', hi', s, hs, hwP⟩ | ⟨j', hj', l', hl', hwQ⟩ | ⟨j', hj', s, hs, hwR⟩
          · have hw' : w.1 = ⟨scVertP i' s, scVertP_mem_gadget k S hi' hs⟩ := Subtype.ext hwP
            rw [hu', hw', gadget_adj_P_P] at hadj
            rcases hadj with ⟨rfl, hts⟩
            have hex : ∃ s' < k + 1, w.1.1 = scVertP i s' := ⟨s, hs, hwP⟩
            have hseq : hex.choose = s := (scVertP_inj (hex.choose_spec.2.symm.trans hwP)).2
            simp only [hex, ↓reduceDIte, hseq]
            have hs0 : s ≠ 0 := fun hs0 => by
              subst hs0; exact w.2 (hw' ▸ (Finset.mem_filter.mp hiI).2)
            exact Finset.mem_erase.mpr ⟨hts.symm, Finset.mem_erase.mpr
              ⟨hs0, Finset.mem_range.mpr hs⟩⟩
          · have hw' : w.1 = ⟨scVertQ j' l', scVertQ_mem_gadget k S hj' hl'⟩ := Subtype.ext hwQ
            rw [hu', hw'] at hadj
            have := (gadget_adj_Q_P _ _).mp hadj.symm
            omega
          · have hw' : w.1 = ⟨scVertR j' s, scVertR_mem_gadget k S hj' hs⟩ := Subtype.ext hwR
            rw [hu', hw'] at hadj
            exact absurd hadj (gadget_not_adj_P_R _ _)
        · have hadj_x : G.Adj u.1 x.1 := (Finset.mem_filter.mp hx).2
          have hadj_y : G.Adj u.1 y.1 := (Finset.mem_filter.mp hy).2
          have hu' : u.1 = ⟨scVertP i t, scVertP_mem_gadget k S hi ht⟩ := Subtype.ext huP
          have hP_of_adj : ∀ z : {v // v ∉ B}, G.Adj u.1 z.1 →
              ∃ s < k + 1, z.1.1 = scVertP i s := by
            intro z hadj
            rcases (mem_verts_gadget_iff k S z.1.1).mp z.1.2 with
              ⟨i', hi', s, hs, hzP⟩ | ⟨j', hj', l', hl', hzQ⟩ | ⟨j', hj', s, hs, hzR⟩
            · have hz' : z.1 = ⟨scVertP i' s, scVertP_mem_gadget k S hi' hs⟩ := Subtype.ext hzP
              rw [hu', hz', gadget_adj_P_P] at hadj
              exact ⟨s, hs, hadj.1 ▸ hzP⟩
            · have hz' : z.1 = ⟨scVertQ j' l', scVertQ_mem_gadget k S hj' hl'⟩ := Subtype.ext hzQ
              rw [hu', hz'] at hadj
              have := (gadget_adj_Q_P _ _).mp hadj.symm; omega
            · have hz' : z.1 = ⟨scVertR j' s, scVertR_mem_gadget k S hj' hs⟩ := Subtype.ext hzR
              rw [hu', hz'] at hadj; exact absurd hadj (gadget_not_adj_P_R _ _)
          have hex_x := hP_of_adj x hadj_x
          have hex_y := hP_of_adj y hadj_y
          simp only [hex_x, hex_y, ↓reduceDIte] at hxy
          exact Subtype.ext (Subtype.ext
            (hex_x.choose_spec.2.trans (hxy ▸ hex_y.choose_spec.2.symm)))
      have hmcard : mates.card = k - 1 := by
        dsimp only [mates]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr ht⟩),
          Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
        omega
      omega
    · have hjcov : (⟨j, hj⟩ : Fin U.length) ∈ covered := by
        by_contra hnotc
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inr (Or.inl ⟨⟨j, hj⟩, l, hl, huQ, hnotc⟩)⟩)
      obtain ⟨iStar, hiStar, hmem_cov⟩ := (Finset.mem_filter.mp hjcov).2
      let d := (l + m - iStar.1) % m
      have hmod : (iStar.1 + d) % m = l := by
        dsimp only [d]
        rw [Nat.add_mod_mod, show iStar.1 + (l + m - iStar.1) = l + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hl]
      have hu_eq : u = ⟨⟨scVertQ j ((iStar.1 + d) % m),
          scVertQ_mem_gadget k S hj (Nat.mod_lt _ (by omega))⟩,
          hQ_notB ⟨j, hj⟩ ((iStar.1 + d) % m) (Nat.mod_lt _ (by omega))⟩ :=
        Subtype.ext (Subtype.ext (by dsimp only; rw [hmod, huQ]))
      exact hQ_not_kcore ⟨j, hj⟩ iStar hiStar hmem_cov d (hu_eq ▸ hu)
    · exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨⟨j, hj⟩, t, ht, huR⟩)⟩)
  -- Part C: count `affectedVertices G B`.
  have hkcore_eq : kCoreVerts (deleteGraph G B) k = Skeep :=
    Finset.Subset.antisymm hkcore_sub hkeep_sub
  let affP : Finset {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices} :=
    (I ×ˢ ((Finset.range (k + 1)).erase 0)).attach.image fun p =>
      ⟨scVertP p.1.1.1 p.1.2, scVertP_mem_gadget k S p.1.1.2
        (Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_product.mp p.2).2).2)⟩
  let affQ : Finset {v : ℕ // v ∈ (setCoverGadgetGraph k S).vertices} :=
    (covered ×ˢ Finset.range m).attach.image fun p =>
      ⟨scVertQ p.1.1.1 p.1.2, scVertQ_mem_gadget k S p.1.1.2
        (Finset.mem_range.mp (Finset.mem_product.mp p.2).2)⟩
  have haff_eq : affectedVertices G B = affP ∪ affQ := by
    ext v
    rw [mem_affectedVertices_iff, Finset.mem_union]
    have hlt_iff : ∀ (hvB : v ∉ B),
        coreness (deleteGraph G B) ⟨v, hvB⟩ < coreness G v ↔
          (⟨v, hvB⟩ : {w // w ∉ B}) ∉ Skeep := by
      intro hvB
      rw [hcore_all v, ← not_le, ← mem_kCoreVerts_iff_le_coreness, hkcore_eq]
    constructor
    · rintro ⟨hvB, hlt⟩
      have hnotS := (hlt_iff hvB).mp hlt
      rcases (mem_verts_gadget_iff k S v.1).mp v.2 with
        ⟨i, hi, t, ht, hv⟩ | ⟨j, hj, l, hl, hv⟩ | ⟨j, hj, t, ht, hv⟩
      · have hiI : (⟨i, hi⟩ : Fin S.sets.length) ∈ I := by
          by_contra hnotI
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inl ⟨⟨i, hi⟩, t, ht, hv, hnotI⟩⟩)
        have ht0 : t ≠ 0 := fun ht0 => by
          subst ht0
          have hv' : v = ⟨scVertP i 0, scVertP_mem_gadget k S hi (by omega)⟩ := Subtype.ext hv
          exact hvB (hv' ▸ (Finset.mem_filter.mp hiI).2)
        left
        refine Finset.mem_image.mpr
          ⟨⟨(⟨i, hi⟩, t), Finset.mem_product.mpr ⟨hiI,
            Finset.mem_erase.mpr ⟨ht0, Finset.mem_range.mpr ht⟩⟩⟩,
            Finset.mem_attach _ _, Subtype.ext hv.symm⟩
      · have hjcov : (⟨j, hj⟩ : Fin U.length) ∈ covered := by
          by_contra hnotc
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inr (Or.inl ⟨⟨j, hj⟩, l, hl, hv, hnotc⟩)⟩)
        right
        refine Finset.mem_image.mpr
          ⟨⟨(⟨j, hj⟩, l), Finset.mem_product.mpr ⟨hjcov, Finset.mem_range.mpr hl⟩⟩,
            Finset.mem_attach _ _, Subtype.ext hv.symm⟩
      · exact False.elim (hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Or.inr (Or.inr ⟨⟨j, hj⟩, t, ht, hv⟩)⟩))
    · rintro (hP | hQ)
      · obtain ⟨⟨⟨i, t⟩, hmem⟩, -, rfl⟩ := Finset.mem_image.mp hP
        rcases Finset.mem_product.mp hmem with ⟨hiI, ht⟩
        rcases Finset.mem_erase.mp ht with ⟨ht0, htr⟩
        have hvB : (⟨scVertP i.1 t, scVertP_mem_gadget k S i.2 (Finset.mem_range.mp htr)⟩ :
            {w // w ∈ (setCoverGadgetGraph k S).vertices}) ∉ B :=
          hP_pos_notB i t (Nat.pos_of_ne_zero ht0) (Finset.mem_range.mp htr)
        refine ⟨hvB, (hlt_iff hvB).mpr fun hS => ?_⟩
        rcases (Finset.mem_filter.mp hS).2 with
          ⟨i', _, _, heq, hi'I⟩ | ⟨_, _, _, heq, _⟩ | ⟨_, _, _, heq⟩
        · exact hi'I (Fin.ext (scVertP_inj heq).1 ▸ hiI)
        · exact absurd heq (scVertP_ne_Q _ _ _ _)
        · exact absurd heq (scVertP_ne_R _ _ _ _)
      · obtain ⟨⟨⟨j, l⟩, hmem⟩, -, rfl⟩ := Finset.mem_image.mp hQ
        rcases Finset.mem_product.mp hmem with ⟨hjcov, hlr⟩
        have hvB : (⟨scVertQ j.1 l, scVertQ_mem_gadget k S j.2 (Finset.mem_range.mp hlr)⟩ :
            {w // w ∈ (setCoverGadgetGraph k S).vertices}) ∉ B :=
          hQ_notB j l (Finset.mem_range.mp hlr)
        refine ⟨hvB, (hlt_iff hvB).mpr fun hS => ?_⟩
        rcases (Finset.mem_filter.mp hS).2 with
          ⟨_, _, _, heq, _⟩ | ⟨j', _, _, heq, hj'⟩ | ⟨_, _, _, heq⟩
        · exact absurd heq.symm (scVertP_ne_Q _ _ _ _)
        · exact hj' (Fin.ext (scVertQ_inj heq).1 ▸ hjcov)
        · exact absurd heq (scVertQ_ne_R _ _ _ _)
  have hdisj : Disjoint affP affQ := by
    rw [Finset.disjoint_left]
    intro v hP hQ
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨_, -, heq⟩ := Finset.mem_image.mp hQ
    exact absurd (congrArg Subtype.val heq).symm (scVertP_ne_Q _ _ _ _)
  have hP_card : affP.card = k * I.card := by
    rw [Finset.card_image_of_injective]
    · simp only [Finset.card_attach, Finset.card_product,
        Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega : 0 < k + 1)),
        Finset.card_range, Nat.add_sub_cancel, Nat.mul_comm]
    · intro a b hab
      obtain ⟨hi, ht⟩ := scVertP_inj (congrArg Subtype.val hab)
      exact Subtype.ext (Prod.ext (Fin.ext hi) ht)
  have hQ_card : affQ.card = m * covered.card := by
    rw [Finset.card_image_of_injective]
    · simp only [Finset.card_attach, Finset.card_product, Finset.card_range, Nat.mul_comm]
    · intro a b hab
      obtain ⟨hj, hl⟩ := scVertQ_inj (congrArg Subtype.val hab)
      exact Subtype.ext (Prod.ext (Fin.ext hj) hl)
  rw [tmcvObj_eq_card_affectedVertices, haff_eq, Finset.card_union_of_disjoint hdisj,
    hP_card, hQ_card]

/-- Every instance produced by `setCoverToTMCV k` (`k ≥ 3`) has exact degeneracy `k`. -/
theorem setCoverToTMCV_degeneracy {k : ℕ} (hk : 3 ≤ k) (x : SetSystem × ℕ) :
    (setCoverToTMCV k x).inst.degeneracy = k := by
  unfold setCoverToTMCV
  dsimp only
  by_cases hU : (setSystemGroundDistinct x.1).isEmpty = true
  · simp only [hU, ↓reduceIte]; exact fixedYesTMCV_degeneracy k
  · rw [Bool.eq_false_iff.mpr hU]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hr : (x.2 == 0) = true
    · simp only [hr, ↓reduceIte]; exact fixedNoTMCV_degeneracy k
    · rw [Bool.eq_false_iff.mpr hr]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlen : x.1.sets.length ≤ x.2
      · simp only [hlen, ↓reduceIte]
        by_cases hcov : x.1.coverableBool = true
        · simp only [hcov, ↓reduceIte]; exact fixedYesTMCV_degeneracy k
        · rw [Bool.eq_false_iff.mpr hcov]; simp only [Bool.false_eq_true, ↓reduceIte]
          exact fixedNoTMCV_degeneracy k
      · simp only [hlen, ↓reduceIte]
        have hn : 0 < (setSystemGroundDistinct x.1).length := by
          cases h : setSystemGroundDistinct x.1 with
          | nil => simp [h] at hU
          | cons _ _ => simp
        rw [TMCVInstance.degeneracy_eq]
        exact (gadget_coreness_and_degeneracy hk hn).1

/-- Exact correctness of `setCoverToTMCV k` (`k ≥ 3`): `setCoverToTMCV k x ∈ TMCV` iff
`x ∈ SetCover`. -/
theorem setCoverToTMCV_mem_iff {k : ℕ} (hk : 3 ≤ k) (x : SetSystem × ℕ) :
    setCoverToTMCV k x ∈ TMCV ↔ x ∈ SetCover := by
  unfold setCoverToTMCV
  dsimp only
  set U := setSystemGroundDistinct x.1
  by_cases hU : U.isEmpty = true
  · simp only [hU, ↓reduceIte]
    have hground : x.1.ground = [] := by
      cases hg : x.1.ground with
      | nil => rfl
      | cons a l =>
        have hmem : a ∈ U := (mem_setSystemGroundDistinct x.1 a).mpr (by simp [hg])
        cases hUe : U with
        | nil => simp [hUe] at hmem
        | cons _ _ => simp [hUe] at hU
    exact ⟨fun _ => ⟨∅, fun u hu => by simp [hground] at hu, Nat.zero_le _⟩,
      fun _ => fixedYesTMCV_mem k⟩
  · rw [Bool.eq_false_iff.mpr hU]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hn : 0 < U.length := by
      cases hUe : U with
      | nil => simp [hUe] at hU
      | cons _ _ => simp
    by_cases hr0 : x.2 = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte]
      constructor
      · intro h; exact absurd h (fixedNoTMCV_notMem k)
      · rintro ⟨C, hC, hC0⟩
        have hCemp : C = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by simpa [hr0] using hC0))
        have hu0 : U[0] ∈ x.1.ground := (mem_setSystemGroundDistinct x.1 _).mp (List.getElem_mem hn)
        obtain ⟨i, hiC, _⟩ := hC U[0] hu0
        simp [hCemp] at hiC
    · simp only [beq_eq_false_iff_ne.mpr hr0, Bool.false_eq_true, ↓reduceIte]
      by_cases hlen : x.1.sets.length ≤ x.2
      · simp only [hlen, ↓reduceIte]
        by_cases hcov : x.1.coverableBool = true
        · simp only [hcov, ↓reduceIte]
          constructor
          · intro _
            have hC : x.1.Coverable := (SetSystem.coverableBool_eq_true_iff x.1).mp hcov
            obtain ⟨C, hCis⟩ := hC
            refine ⟨C, hCis, ?_⟩
            have hle : C.card ≤ Fintype.card (Fin x.1.sets.length) := Finset.card_le_univ C
            rw [Fintype.card_fin] at hle
            exact hle.trans hlen
          · intro _; exact fixedYesTMCV_mem k
        · rw [Bool.eq_false_iff.mpr hcov]
          simp only [Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro h; exact absurd h (fixedNoTMCV_notMem k)
          · rintro ⟨C, hCis, _⟩
            exact (hcov ((SetSystem.coverableBool_eq_true_iff x.1).mpr ⟨C, hCis⟩)).elim
      · simp only [hlen, ↓reduceIte]
        have hr_le : x.2 ≤ x.1.sets.length := Nat.le_of_lt (Nat.lt_of_not_ge hlen)
        dsimp only [setCoverGadget]
        rw [mem_TMCV_iff]
        constructor
        · rintro ⟨B, hB, hBb, hthr⟩
          have hobj := gadget_tmcvObj_eq hk hn x.2 hB
          dsimp only at hobj
          rw [hobj] at hthr
          set I : Finset (Fin x.1.sets.length) :=
            Finset.univ.filter fun i =>
              (⟨scVertP i.1 0, scVertP_mem_gadget k x.1 i.2 (by omega)⟩ :
                {v : ℕ // v ∈ (setCoverGadgetGraph k x.1).vertices}) ∈ B
          set covered : Finset (Fin U.length) :=
            Finset.univ.filter fun j => ∃ i ∈ I, U.getD j.1 0 ∈ x.1.sets.getD i.1 []
          have hI_le_B : I.card ≤ B.card := by
            refine Finset.card_le_card_of_injOn
              (fun i : Fin x.1.sets.length =>
                (⟨scVertP i.1 0, scVertP_mem_gadget k x.1 i.2 (by omega)⟩ :
                  {v : ℕ // v ∈ (setCoverGadgetGraph k x.1).vertices}))
              (fun i hi => (Finset.mem_filter.mp hi).2)
              (fun _ _ _ _ h => Fin.ext (scVertP_inj (congrArg Subtype.val h)).1)
          have hI_le_r : I.card ≤ x.2 := hI_le_B.trans hBb
          have hcov_le_n : covered.card ≤ U.length := by
            have := Finset.card_le_univ covered; rwa [Fintype.card_fin] at this
          have hcov_eq_n : covered.card = U.length := by
            by_contra hne
            have hlt : covered.card + 1 ≤ U.length := by omega
            have h1 : (x.1.sets.length + 3) * covered.card + (x.1.sets.length + 3) ≤
                (x.1.sets.length + 3) * U.length := by
              have := Nat.mul_le_mul_left (x.1.sets.length + 3) hlt
              simpa [Nat.mul_add] using this
            have h2 : k * I.card ≤ k * x.2 := Nat.mul_le_mul_left k hI_le_r
            have hthr' : k * x.2 + (x.1.sets.length + 3) * U.length ≤
                k * I.card + (x.1.sets.length + 3) * covered.card := hthr
            omega
          have hall_cov : ∀ j : Fin U.length, j ∈ covered := by
            have heq : covered = Finset.univ :=
              Finset.eq_univ_of_card covered (by rw [Fintype.card_fin]; exact hcov_eq_n)
            intro j; rw [heq]; exact Finset.mem_univ j
          refine ⟨I, fun u hu => ?_, hI_le_r⟩
          have huU : u ∈ U := (mem_setSystemGroundDistinct x.1 u).mpr hu
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem huU
          obtain ⟨i, hiI, hmem⟩ := (Finset.mem_filter.mp (hall_cov ⟨j, hj⟩)).2
          refine ⟨i, hiI, ?_⟩
          simpa [List.getD_eq_getElem, hj, i.2] using hmem
        · rintro ⟨I₀, hI₀cov, hI₀card⟩
          -- Extend `I₀` to a cover `I` of exact size `x.2` (since `|I₀| ≤ x.2 ≤ m₀`).
          have hrem : x.2 - I₀.card ≤ (Finset.univ \ I₀).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ I₀), Finset.card_univ,
              Fintype.card_fin]
            omega
          obtain ⟨extra, hex_sub, hex_card⟩ := Finset.exists_subset_card_eq hrem
          let I : Finset (Fin x.1.sets.length) := I₀ ∪ extra
          have hdisj : Disjoint I₀ extra :=
            Finset.disjoint_left.mpr fun a ha hax => (Finset.mem_sdiff.mp (hex_sub hax)).2 ha
          have hI_card : I.card = x.2 := by
            rw [Finset.card_union_of_disjoint hdisj, hex_card]; omega
          let B : Finset {v : ℕ // v ∈ (setCoverGadgetGraph k x.1).vertices} :=
            I.image fun i => ⟨scVertP i.1 0, scVertP_mem_gadget k x.1 i.2 (by omega)⟩
          have hB_sub : B ⊆ (setCoverGadget k x.1 x.2).inst.candFinset := by
            intro v hv
            obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
            exact (TMCVInstance.mem_candFinset _ _).mpr
              (List.mem_map.mpr ⟨i.1, List.mem_range.mpr i.2, rfl⟩)
          have hB_card : B.card ≤ x.2 := by
            rw [Finset.card_image_of_injective _ (fun _ _ h =>
              Fin.ext (scVertP_inj (congrArg Subtype.val h)).1), hI_card]
          refine ⟨B, hB_sub, hB_card, ?_⟩
          have hobj := gadget_tmcvObj_eq hk hn x.2 hB_sub
          dsimp only at hobj
          change k * x.2 + (x.1.sets.length + 3) * U.length ≤
            tmcvObj (setCoverGadgetGraph k x.1).induced B
          rw [hobj]
          have hI_eq : (Finset.univ.filter fun i : Fin x.1.sets.length =>
              (⟨scVertP i.1 0, scVertP_mem_gadget k x.1 i.2 (by omega)⟩ :
                {v : ℕ // v ∈ (setCoverGadgetGraph k x.1).vertices}) ∈ B) = I := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, Finset.mem_image]
            exact ⟨fun ⟨i', hi', heq⟩ => Fin.ext (scVertP_inj (congrArg Subtype.val heq)).1 ▸ hi',
              fun hi => ⟨i, hi, rfl⟩⟩
          have hcov_eq : (Finset.univ.filter fun j : Fin U.length =>
              ∃ i ∈ I, U.getD j.1 0 ∈ x.1.sets.getD i.1 []) = Finset.univ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            have hu : U[j.1] ∈ x.1.ground :=
              (mem_setSystemGroundDistinct x.1 _).mp (List.getElem_mem j.2)
            obtain ⟨i, hiI₀, hmem⟩ := hI₀cov U[j.1] hu
            refine ⟨i, Finset.mem_union_left extra hiI₀, ?_⟩
            simpa [List.getD_eq_getElem, j.2, i.2] using hmem
          rw [hI_eq, hI_card, hcov_eq, Finset.card_univ, Fintype.card_fin]

/-- Budget monotonicity of `setCoverToTMCV k`: the output budget never exceeds the input budget. -/
theorem setCoverToTMCV_budget_le (k : ℕ) (x : SetSystem × ℕ) :
    (setCoverToTMCV k x).inst.budget ≤ x.2 := by
  unfold setCoverToTMCV
  dsimp only
  split_ifs <;> simp [fixedYesTMCV, fixedNoTMCV, setCoverGadget]

end Theorem1AndCorollary1

end Papers.arxiv_2012_10036
