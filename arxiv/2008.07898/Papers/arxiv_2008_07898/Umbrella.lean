module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kučera, Ondřej Suchý, "Minimum
   Eccentricity Shortest Path Problem with Respect to Structural Parameters", arXiv:2008.07898,
   https://arxiv.org/abs/2008.07898, DOI: https://doi.org/10.1007/978-3-030-79987-8_31. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_07898.Complexity
public import Papers.arxiv_2008_07898.ConstrainedSetCover
public import Papers.arxiv_2008_07898.Defs
public import Papers.arxiv_2008_07898.DistanceToCluster
public import Papers.arxiv_2008_07898.DistanceToClusterCheck
public import Papers.arxiv_2008_07898.DistanceToClusterComplete
public import Papers.arxiv_2008_07898.DistanceToClusterFPT
public import Papers.arxiv_2008_07898.DistanceToClusterMod
public import Papers.arxiv_2008_07898.DistanceToDisjointPaths
public import Papers.arxiv_2008_07898.DistanceToDisjointPathsCheck
public import Papers.arxiv_2008_07898.DistanceToDisjointPathsComplete
public import Papers.arxiv_2008_07898.DistanceToDisjointPathsFPT
public import Papers.arxiv_2008_07898.DistanceToDisjointPathsMod
public import Papers.arxiv_2008_07898.DistanceToDisjointPathsModFPT
public import Papers.arxiv_2008_07898.DistanceToDisjointPathsSeg
public import Papers.arxiv_2008_07898.MaxLeafNumber
public import Papers.arxiv_2008_07898.MaxLeafNumberFPT
public import Papers.arxiv_2008_07898.ModularWidth
public import Papers.arxiv_2008_07898.ModularWidthFPT
public import Papers.arxiv_2008_07898.Treewidth
public import Papers.arxiv_2008_07898.TreewidthMSOL

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card

/-!
# Minimum Eccentricity Shortest Path Problem with Respect to Structural Parameters

Top-level umbrella module for the Lean 4 formalization of Martin Kučera and Ondřej Suchý,
*Minimum Eccentricity Shortest Path Problem with Respect to Structural Parameters*
(`arXiv:2008.07898`, DOI `10.1007/978-3-030-79987-8_31`, licensed under CC BY 4.0).

All definitions and theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry` and zero megatheorem axioms. See `Papers/arxiv_2008_07898/README.md`
for the complete claim-by-claim fidelity table, attribution, and formalization notes.

This module also provides non-degenerate `Fin 4` joint-hypothesis witness theorems confirming
non-vacuity of the main definitions and structural predicates (`mesp_star_nondegenerate_witness`,
`cluster_modulator_nondegenerate_witness`, `disjoint_paths_modulator_nondegenerate_witness`,
`csc_nondegenerate_witness`).
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph

/-! ### Non-Degenerate Joint-Hypothesis Witnesses (`Fin 4`) -/

/-- Non-degenerate 4-vertex path graph `P₄` (`0 - 1 - 2 - 3`) on `Fin 4`. -/
def pathFourGraph : SimpleGraph (Fin 4) where
  Adj u v := (u.1 + 1 = v.1) ∨ (v.1 + 1 = u.1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

private instance : DecidableRel pathFourGraph.Adj := fun u v =>
  inferInstanceAs (Decidable ((u.1 + 1 = v.1) ∨ (v.1 + 1 = u.1)))

/-- Non-degenerate 4-vertex star graph `K₁,₃` (`0` adjacent to `1, 2, 3`) on `Fin 4`. -/
def starThreeGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

private instance : DecidableRel starThreeGraph.Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

/-- Non-degenerate MESP witness on `K₁,₃`: connected, `HasMESP starThreeGraph 1` (shortest path
`0` of eccentricity `1`), and `¬HasMESP starThreeGraph 0` (since every shortest path has length
`≤ 2` and therefore visits at most `3 < 4` vertices). -/
theorem mesp_star_nondegenerate_witness :
    starThreeGraph.Connected ∧ HasMESP starThreeGraph 1 ∧ ¬HasMESP starThreeGraph 0 := by
  have h01 : starThreeGraph.Adj 0 1 := Or.inl ⟨rfl, by decide⟩
  have h02 : starThreeGraph.Adj 0 2 := Or.inl ⟨rfl, by decide⟩
  have h03 : starThreeGraph.Adj 0 3 := Or.inl ⟨rfl, by decide⟩
  have hconn : starThreeGraph.Connected := by
    refine ⟨fun u v => ?_⟩
    have h0 : ∀ x : Fin 4, starThreeGraph.Reachable 0 x := fun x => by
      fin_cases x
      · exact Reachable.rfl
      · exact h01.reachable
      · exact h02.reachable
      · exact h03.reachable
    exact (h0 u).symm.trans (h0 v)
  have hmesp1 : HasMESP starThreeGraph 1 := by
    rw [hasMESP_iff]
    refine ⟨0, 0, Walk.nil, isShortestPath_iff.mpr (by simp), hasEccentricityLe_iff.mpr fun u => ?_⟩
    refine ⟨0, by simp, ?_⟩
    fin_cases u
    · simp
    · simpa using starThreeGraph.edist_le (Walk.cons h01.symm Walk.nil)
    · simpa using starThreeGraph.edist_le (Walk.cons h02.symm Walk.nil)
    · simpa using starThreeGraph.edist_le (Walk.cons h03.symm Walk.nil)
  have hnot0 : ¬HasMESP starThreeGraph 0 := by
    intro h0
    obtain ⟨s, t, p, hp, hecc⟩ := hasMESP_iff.mp h0
    have hall : ∀ u : Fin 4, u ∈ p.support := fun u => by
      obtain ⟨w, hw, hdw⟩ := hasEccentricityLe_iff.mp hecc u
      have h0' : starThreeGraph.edist u w = 0 := le_antisymm hdw zero_le
      exact SimpleGraph.edist_eq_zero_iff.mp h0' ▸ hw
    have hlen : 4 ≤ p.support.length := by
      have hsub : (Finset.univ : Finset (Fin 4)) ⊆ p.support.toFinset := fun u _ =>
        List.mem_toFinset.mpr (hall u)
      have hc := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hp.isPath.support_nodup, Finset.card_fin] at hc; exact hc
    have hdist_le2 : starThreeGraph.dist s t ≤ 2 := by
      have h0 : ∀ x : Fin 4, starThreeGraph.dist 0 x ≤ 1 := fun x => by
        fin_cases x
        · simp
        · exact starThreeGraph.dist_le (Walk.cons h01 Walk.nil)
        · exact starThreeGraph.dist_le (Walk.cons h02 Walk.nil)
        · exact starThreeGraph.dist_le (Walk.cons h03 Walk.nil)
      have htri := SimpleGraph.Reachable.dist_triangle_left (hconn s 0) t
      rw [SimpleGraph.dist_comm (u := s) (v := 0)] at htri
      have hs0 := h0 s; have h0t := h0 t; omega
    have hplen : p.length ≤ 2 := (isShortestPath_iff.mp hp).trans_le hdist_le2
    rw [Walk.length_support] at hlen; omega
  exact ⟨hconn, hmesp1, hnot0⟩

/-- Non-degenerate cluster-modulator witness on `P₄`: `P₄` is not a cluster graph
(`¬IsClusterGraph`), and `{1}` is a nonempty cluster modulator
(`IsModulator IsClusterGraph pathFourGraph {1}`). -/
theorem cluster_modulator_nondegenerate_witness :
    ¬IsClusterGraph pathFourGraph ∧
      IsModulator IsClusterGraph pathFourGraph ({1} : Set (Fin 4)) := by
  refine ⟨?_, ?_⟩
  · intro hc
    have h01 : pathFourGraph.Adj 0 1 := Or.inl rfl
    have h12 : pathFourGraph.Adj 1 2 := Or.inl rfl
    rcases (isClusterGraph_iff_adj_trans.mp hc) h01 h12 with h | h
    · exact (by decide : (0 : Fin 4) ≠ 2) h
    · rcases h with h' | h' <;> simp at h'
  · rw [isModulator_iff, isClusterGraph_iff_adj_trans]
    intro a b c hab hbc
    by_cases hac : a = c
    · exact Or.inl hac
    · exact Or.inr (by
        fin_cases a <;> fin_cases b <;> fin_cases c <;>
          simp [pathFourGraph] at hab hbc hac ⊢)

/-- Non-degenerate disjoint-paths modulator witness on `K₁,₃`: `K₁,₃` is connected and not a
collection of disjoint paths (`¬IsDisjointPaths`), while `{0}` is a nonempty modulator
(`IsModulator IsDisjointPaths starThreeGraph {0}`). -/
theorem disjoint_paths_modulator_nondegenerate_witness :
    starThreeGraph.Connected ∧ ¬IsDisjointPaths starThreeGraph ∧
      IsModulator IsDisjointPaths starThreeGraph ({0} : Set (Fin 4)) := by
  have h01 : starThreeGraph.Adj 0 1 := Or.inl ⟨rfl, by decide⟩
  have h02 : starThreeGraph.Adj 0 2 := Or.inl ⟨rfl, by decide⟩
  have h03 : starThreeGraph.Adj 0 3 := Or.inl ⟨rfl, by decide⟩
  refine ⟨⟨fun u v => ?_⟩, ?_, ?_⟩
  · have h0 : ∀ x : Fin 4, starThreeGraph.Reachable 0 x := fun x => by
      fin_cases x
      · exact Reachable.rfl
      · exact h01.reachable
      · exact h02.reachable
      · exact h03.reachable
    exact (h0 u).symm.trans (h0 v)
  · intro hdp
    have hdeg := (isDisjointPaths_iff_finite.mp hdp).2 0
    have hsub : ({1, 2, 3} : Finset (Fin 4)) ⊆ starThreeGraph.neighborFinset 0 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]; rcases hx with rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree] at hc
    have h3 : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
    omega
  · rw [isModulator_iff, isDisjointPaths_iff_finite]
    refine ⟨fun u c hc => ?_, fun u => ?_⟩
    · cases c with
      | nil => exact hc.ne_nil rfl
      | @cons _ v _ h _ =>
        rcases h with ⟨h0, _⟩ | ⟨h0, _⟩
        · exact u.2 h0
        · exact v.2 h0
    · have hne : (starThreeGraph.induce ({0} : Set (Fin 4))ᶜ).neighborFinset u = ∅ := by
        ext ⟨b, hb⟩
        simp only [mem_neighborFinset, comap_adj, Function.Embedding.coe_subtype,
          Finset.notMem_empty, iff_false]
        intro h; rcases h with ⟨h0, _⟩ | ⟨h0, _⟩
        · exact u.2 h0
        · exact hb h0
      rw [← card_neighborFinset_eq_degree, hne, Finset.card_empty]
      exact Nat.zero_le 2

/-- Non-degenerate Constrained Set Cover witness: one satisfiable and one unsatisfiable
2-requirement, 2-group `CSCInstance`. -/
theorem csc_nondegenerate_witness :
    (⟨[0, 1], [[[0], [1]], [[1], [0, 1]]]⟩ : CSCInstance) ∈ ConstrainedSetCover ∧
      (⟨[0, 1], [[[0]], [[0]]]⟩ : CSCInstance) ∉ ConstrainedSetCover := by
  constructor
  · rw [mem_ConstrainedSetCover_iff]
    refine ⟨[[0], [1]], ?_, fun r hr => ?_⟩
    · exact List.Forall₂.cons (by simp) (List.Forall₂.cons (by simp) List.Forall₂.nil)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨[0], by simp, by simp⟩
      · exact ⟨[1], by simp, by simp⟩
  · rw [mem_ConstrainedSetCover_iff]
    rintro ⟨chosen, hfor, hcov⟩
    obtain ⟨s, hs, h1s⟩ := hcov 1 (by simp)
    cases hfor with
    | cons h1 htl =>
      cases htl with
      | cons h2 hnil =>
        cases hnil
        simp only [List.mem_singleton] at h1 h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · rw [h1] at h1s; simp at h1s
        · rw [h2] at h1s; simp at h1s

end Papers.arxiv_2008_07898
