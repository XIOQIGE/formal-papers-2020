module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarsho Sannyasi, "Improved Approximation
   Algorithms for Weighted Edge Coloring of Graphs", arXiv:2012.15056,
   https://arxiv.org/abs/2012.15056. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15056.OnlineColoring
public import Papers.arxiv_2012_15056.OfflineMultigraphTreeCore
import Papers.arxiv_2012_15056.OfflineSimple
import Papers.arxiv_2012_15056.OfflineMultigraphTree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-!
# Non-Vacuity Witnesses for Main Theorems (`arXiv:2012.15056`)

This module constructs unconditional, non-degenerate intended-domain witnesses demonstrating that
the joint hypotheses of all headline theorems in `Papers.arxiv_2012_15056` are simultaneously
satisfiable on genuine graphs (with parallel edges for multigraph theorems, genuine cycles for
cycle-bounded simple-graph theorems, and non-trivial weights strictly in `(0, 1)`):

- `witness_theorem1_online`: 3-vertex loopless multigraph with parallel edges (`m = 2`, `t = 2`)
  satisfying all hypotheses of Theorem 1 (`theorem_onlineNextFit_palette`,
  `theorem_onlineHarmonic12_palette`).
- `witness_theorem2_edgeDisjointCycles`: 5-vertex bowtie simple graph (two triangles sharing a cut
  vertex, `m = 2`, not acyclic) satisfying all hypotheses of Theorem 2
  (`theorem_offline_simple_edgeDisjointCycles`).
- `witness_section41_twoCyclesPerEdge`: 4-vertex diamond simple graph `K₄ - e` (`y = 2`, `m = 2`,
  failing edge-disjoint cycles) satisfying all hypotheses of the Section 4.1 generalization
  (`theorem_offline_simple_cycles_per_edge`).
- `witness_theorem3_multigraphTree`: 3-vertex path multigraph tree with parallel edges (`m = 2`)
  satisfying all hypotheses of Theorem 3 (`theorem_offline_multigraphTree_nextFit`,
  `theorem_offline_multigraphTree_harmonic12_repaired`).
-/

public section

namespace Papers.arxiv_2012_15056

open scoped BigOperators

/-! ### 1. Non-vacuity witness for Theorem 1 (Online Weighted Edge Coloring) -/

private def witOnlineGraph : Combinatorics.Multigraph (Fin 3) (Fin 4) where
  ends
    | 0 => s(0, 1)
    | 1 => s(0, 1)
    | 2 => s(1, 2)
    | 3 => s(0, 2)

private noncomputable def witOnlineWeight : Fin 4 → ℝ
  | 0 => 2 / 3
  | 1 => 2 / 3
  | 2 => 1 / 6
  | 3 => 1 / 6

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 1** (`\label{main1}`,
`main.tex:259-282`): a 3-vertex loopless multigraph with genuine parallel edges, weights strictly
in `(0, 1)`, sharp vertex bin bound `m = 2`, max simple degree `t = 2`, and a complete `Nodup`
edge arrival stream on which both Algorithm 1 (NEXT-FIT) and Algorithm 2 (HARMONIC₁₂) apply. -/
theorem witness_theorem1_online :
    ∃ (G : Combinatorics.Multigraph (Fin 3) (Fin 4)) (w : Fin 4 → ℝ) (arr : List (Fin 4)),
      G.IsLoopless ∧
      (∃ e₁ e₂ : Fin 4, e₁ ≠ e₂ ∧ G.ends e₁ = G.ends e₂) ∧
      IsUnitEdgeWeight w ∧ (∀ e, 0 < w e ∧ w e < 1) ∧
      HasVertexBinBound G w 2 ∧
      HasMaxSimpleDegree G 2 ∧
      arr.Nodup ∧ (∀ e : Fin 4, e ∈ arr) ∧
      (IsProperWeightedColoring G w (onlineNextFitColoring G w arr) ∧
        ∀ e : Fin 4, onlineNextFitColoring G w arr e < 4 * 2 + 2 * 2) ∧
      (IsProperWeightedColoring G w (onlineHarmonic12Coloring G w arr) ∧
        ∀ e : Fin 4,
          ((onlineHarmonic12Coloring G w arr e : ℝ) + 1) ≤
            (1693 : ℝ) / 1000 * (2 * (2 : ℝ)) + 24 * (2 : ℝ)) := by
  classical
  have hloop : witOnlineGraph.IsLoopless := by
    rw [Combinatorics.Multigraph.isLoopless_iff]
    intro e
    fin_cases e <;> simp [witOnlineGraph]
  have hw : IsUnitEdgeWeight witOnlineWeight := IsUnitEdgeWeight.of_forall fun e ↦ by
    fin_cases e <;> exact IsUnitWeight.of_bounds (by norm_num [witOnlineWeight])
      (by norm_num [witOnlineWeight])
  have hw_strict : ∀ e : Fin 4, 0 < witOnlineWeight e ∧ witOnlineWeight e < 1 := fun e ↦ by
    fin_cases e <;> constructor <;> norm_num [witOnlineWeight]
  have hm : HasVertexBinBound witOnlineGraph witOnlineWeight 2 :=
    HasVertexBinBound.of_forall fun v ↦ by
      rw [canPackInBins_iff]
      let b : Fin 4 → ℕ := fun e ↦ if e = 1 then 1 else 0
      refine ⟨b, fun e _ ↦ by dsimp only [b]; split_ifs <;> omega, fun k _ ↦ ?_⟩
      have hsub : (incidentEdges witOnlineGraph v).filter (fun e ↦ b e = k) ⊆
          (Finset.univ.filter fun e : Fin 4 ↦ b e = k) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun e _ _ ↦ (hw.apply e).nonneg)
      refine hle.trans ?_
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl
      · have hf : (Finset.univ.filter fun e : Fin 4 ↦ b e = 0) = {0, 2, 3} := by decide
        rw [hf]
        norm_num [witOnlineWeight]
      · have hf : (Finset.univ.filter fun e : Fin 4 ↦ b e = 1) = {1} := by decide
        rw [hf]
        norm_num [witOnlineWeight]
  have ht : HasMaxSimpleDegree witOnlineGraph 2 := by
    rw [hasMaxSimpleDegree_iff]
    intro v
    have hsub : (Finset.univ.filter fun u ↦ witOnlineGraph.Adj v u) ⊆ Finset.univ.erase v := by
      intro u hu
      rw [Finset.mem_filter] at hu
      exact Finset.mem_erase.2 ⟨hu.2.ne.symm, Finset.mem_univ _⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hnd : (List.finRange 4).Nodup := List.nodup_finRange 4
  have hfull : ∀ e : Fin 4, e ∈ List.finRange 4 := List.mem_finRange
  exact ⟨witOnlineGraph, witOnlineWeight, List.finRange 4, hloop, ⟨0, 1, by decide, rfl⟩,
    hw, hw_strict, hm, ht, hnd, hfull,
    theorem_onlineNextFit_palette hloop hw hm ht hnd hfull,
    theorem_onlineHarmonic12_palette hloop hw hm ht hnd hfull⟩

/-! ### 2. Non-vacuity witness for Theorem 2 (Simple Graph with Edge-Disjoint Cycles) -/

private def bowtieAdj (u v : Fin 5) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
  (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
  (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
  (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0)

private def bowtieGraph : SimpleGraph (Fin 5) where
  Adj := bowtieAdj
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [bowtieAdj]⟩
  loopless := ⟨fun u h ↦ by
    fin_cases u <;> simp [bowtieAdj] at h⟩

private instance : DecidableRel bowtieGraph.Adj := fun u v ↦ by
  unfold bowtieGraph bowtieAdj; infer_instance

private def bowtieTri1 : Finset (Sym2 (Fin 5)) := {s(0, 1), s(1, 2), s(0, 2)}
private def bowtieTri2 : Finset (Sym2 (Fin 5)) := {s(0, 3), s(3, 4), s(0, 4)}

private theorem bowtieGraph_cycle_mem_two {S : Finset (Sym2 (Fin 5))}
    (hS : S ∈ simpleCycleEdgeSets bowtieGraph) :
    S = bowtieTri1 ∨ S = bowtieTri2 := by
  rw [mem_simpleCycleEdgeSets_iff] at hS
  rcases hS with ⟨u, c, hc, rfl⟩
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hcard_edges : c.edges.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges]
  have hsub_tri : ∀ (T : Finset (Sym2 (Fin 5))),
      T.card = 3 → (∀ e ∈ c.edges, e ∈ T) → c.edges.toFinset = T := fun T hT hmem ↦ by
    have hsub : c.edges.toFinset ⊆ T := fun e he ↦ hmem e (List.mem_toFinset.1 he)
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hT, hcard_edges]; exact hlen3)
  have hside : (∀ x ∈ c.support, x = 0 ∨ x = 1 ∨ x = 2) ∨
      (∀ x ∈ c.support, x = 0 ∨ x = 3 ∨ x = 4) := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨⟨a, ha_supp, ha0, ha1, ha2⟩, ⟨b, hb_supp, hb0, hb3, hb4⟩⟩
    have ha_hi : a = 3 ∨ a = 4 := by fin_cases a <;> simp_all
    have hb_lo : b = 1 ∨ b = 2 := by fin_cases b <;> simp_all
    have h0_mem : ∀ {x y : Fin 5} (p : bowtieGraph.Walk x y),
        (x = 1 ∨ x = 2) → (y = 3 ∨ y = 4) → (0 : Fin 5) ∈ p.support := by
      intro x y p
      induction p with
      | nil => intro hx hy; rcases hx with rfl | rfl <;> rcases hy with h | h <;> cases h
      | @cons x z y hxz q ih =>
        intro hx hy
        by_cases hz0 : z = 0
        · subst hz0
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ q.start_mem_support
        · have hz_lo : z = 1 ∨ z = 2 := by
            rcases hx with rfl | rfl <;>
              (fin_cases z <;> simp [bowtieGraph, bowtieAdj] at hxz hz0 ⊢)
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (ih hz_lo hy)
    have hrot := hc.rotate hb_supp
    set r := c.rotate b hb_supp
    have ha_r : a ∈ r.support := by
      rw [SimpleGraph.Walk.mem_support_rotate_iff]; exact ha_supp
    have hp1 : (0 : Fin 5) ∈ (r.takeUntil a ha_r).support := h0_mem _ hb_lo ha_hi
    have hp2 : (0 : Fin 5) ∈ (r.dropUntil a ha_r).reverse.support := h0_mem _ hb_lo ha_hi
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hp2
    have hsupp_append : ∀ {x y z : Fin 5} (p : bowtieGraph.Walk x y) (q : bowtieGraph.Walk y z),
        (p.append q).support = p.support ++ q.support.tail := by
      intro x y z p q
      induction p with
      | nil => cases q <;> rfl
      | cons _ _ ih => simp [ih]
    have hsupp_cons : ∀ {x y : Fin 5} (p : bowtieGraph.Walk x y),
        p.support = x :: p.support.tail := fun p ↦ by cases p <;> rfl
    have hsplit :
        r.support = (r.takeUntil a ha_r).support ++ (r.dropUntil a ha_r).support.tail := by
      have := congrArg SimpleGraph.Walk.support (SimpleGraph.Walk.take_spec r ha_r)
      rw [hsupp_append] at this
      exact this.symm
    have h0_ne_b : (0 : Fin 5) ≠ b := Ne.symm hb0
    have h0_ne_a : (0 : Fin 5) ≠ a := Ne.symm ha0
    have hp1_tail : (0 : Fin 5) ∈ (r.takeUntil a ha_r).support.tail := by
      rw [hsupp_cons (r.takeUntil a ha_r), List.mem_cons] at hp1
      exact hp1.resolve_left h0_ne_b
    have hp2_tail : (0 : Fin 5) ∈ (r.dropUntil a ha_r).support.tail := by
      rw [hsupp_cons (r.dropUntil a ha_r), List.mem_cons] at hp2
      exact hp2.resolve_left h0_ne_a
    have htail : r.support.tail =
        (r.takeUntil a ha_r).support.tail ++ (r.dropUntil a ha_r).support.tail := by
      rw [hsplit]
      conv_lhs => rw [hsupp_cons (r.takeUntil a ha_r)]
      rfl
    have hnd := hrot.support_nodup
    rw [htail, List.nodup_append] at hnd
    exact hnd.2.2 0 hp1_tail 0 hp2_tail rfl
  rcases hside with hlo | hhi
  · left
    refine hsub_tri bowtieTri1 (by decide) fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : bowtieGraph.Adj x y := c.adj_of_mem_edges he
      have hx : x = 0 ∨ x = 1 ∨ x = 2 :=
        hlo x (c.fst_mem_support_of_mem_edges he)
      have hy : y = 0 ∨ y = 1 ∨ y = 2 :=
        hlo y (c.snd_mem_support_of_mem_edges he)
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp [bowtieGraph, bowtieAdj, bowtieTri1] at hadj ⊢
  · right
    refine hsub_tri bowtieTri2 (by decide) fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : bowtieGraph.Adj x y := c.adj_of_mem_edges he
      have hx : x = 0 ∨ x = 3 ∨ x = 4 :=
        hhi x (c.fst_mem_support_of_mem_edges he)
      have hy : y = 0 ∨ y = 3 ∨ y = 4 :=
        hhi y (c.snd_mem_support_of_mem_edges he)
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp [bowtieGraph, bowtieAdj, bowtieTri2] at hadj ⊢

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 2** (`main.tex:320-322`):
the 5-vertex bowtie simple graph (two triangles sharing vertex `0`, hence non-acyclic) with
weights `2/5` strictly in `(0, 1)` and vertex bin bound `m = 2`. -/
theorem witness_theorem2_edgeDisjointCycles :
    ∃ (G : SimpleGraph (Fin 5)) (w : Sym2 (Fin 5) → ℝ),
      ¬ G.IsAcyclic ∧
      HasEdgeDisjointCycles G ∧
      (∀ e ∈ G.edgeSet, IsUnitWeight (w e) ∧ 0 < w e ∧ w e < 1) ∧
      HasSimpleVertexBinBound G w 2 ∧
      (∃ col : Sym2 (Fin 5) → ℕ,
        IsProperSimpleWeightedColoring G w col ∧
        ∀ e ∈ G.edgeSet, col e < 2 + 1) := by
  let w : Sym2 (Fin 5) → ℝ := fun _ ↦ 2 / 5
  have hnot_acyc : ¬ bowtieGraph.IsAcyclic := by
    intro hacyc
    have h01 : bowtieGraph.Adj 0 1 := by simp [bowtieGraph, bowtieAdj]
    have h12 : bowtieGraph.Adj 1 2 := by simp [bowtieGraph, bowtieAdj]
    have h20 : bowtieGraph.Adj 2 0 := by simp [bowtieGraph, bowtieAdj]
    let c : bowtieGraph.Walk 0 0 :=
      SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h20 .nil))
    have hc : c.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨⟨by simp [c]⟩, by simp [c], by simp [c]⟩
    exact hacyc c hc
  have hedc : HasEdgeDisjointCycles bowtieGraph := by
    rw [hasEdgeDisjointCycles_iff_pairwise_disjoint]
    intro S₁ hS₁ S₂ hS₂ hne
    rcases bowtieGraph_cycle_mem_two hS₁ with rfl | rfl <;>
      rcases bowtieGraph_cycle_mem_two hS₂ with rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  have hw_strict : ∀ e ∈ bowtieGraph.edgeSet, IsUnitWeight (w e) ∧ 0 < w e ∧ w e < 1 :=
    fun _ _ ↦ ⟨IsUnitWeight.of_bounds (by norm_num [w]) (by norm_num [w]),
      by norm_num [w], by norm_num [w]⟩
  have hw : ∀ e ∈ bowtieGraph.edgeSet, IsUnitWeight (w e) := fun e he ↦ (hw_strict e he).1
  have hm : HasSimpleVertexBinBound bowtieGraph w 2 := by
    rw [hasSimpleVertexBinBound_iff]
    intro v
    rw [canPackInBins_iff]
    let b : Sym2 (Fin 5) → ℕ := fun e ↦ if e = s(0, 3) ∨ e = s(0, 4) then 1 else 0
    refine ⟨b, fun e _ ↦ by dsimp only [b]; split_ifs <;> omega, fun k hk ↦ ?_⟩
    have hcard_le : ((bowtieGraph.incidenceFinset v).filter fun e ↦ b e = k).card ≤ 2 := by
      have hcases : k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl <;> fin_cases v <;> decide
    calc ∑ e ∈ (bowtieGraph.incidenceFinset v).filter (fun e ↦ b e = k), w e
        = (((bowtieGraph.incidenceFinset v).filter fun e ↦ b e = k).card : ℝ) * (2 / 5) := by
          simp [w]
      _ ≤ (2 : ℝ) * (2 / 5) := by
          have : (((bowtieGraph.incidenceFinset v).filter fun e ↦ b e = k).card : ℝ) ≤ 2 :=
            Nat.cast_le.2 hcard_le
          linarith
      _ ≤ 1 := by norm_num
  exact ⟨bowtieGraph, w, hnot_acyc, hedc, hw_strict, hm,
    theorem_offline_simple_edgeDisjointCycles hw hm hedc⟩

/-! ### 3. Non-vacuity witness for Section 4.1 (`y = 2`, diamond graph `K₄ - e`) -/

private def diamondAdj (u v : Fin 4) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
  (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
  (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
  (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
  (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)

private def diamondGraph : SimpleGraph (Fin 4) where
  Adj := diamondAdj
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [diamondAdj]⟩
  loopless := ⟨fun u h ↦ by
    fin_cases u <;> simp [diamondAdj] at h⟩

private instance : DecidableRel diamondGraph.Adj := fun u v ↦ by
  unfold diamondGraph diamondAdj; infer_instance

private def diamC1 : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(0, 2)}
private def diamC2 : Finset (Sym2 (Fin 4)) := {s(0, 2), s(2, 3), s(0, 3)}
private def diamC3 : Finset (Sym2 (Fin 4)) := {s(0, 1), s(1, 2), s(2, 3), s(0, 3)}

private theorem diamondGraph_cycle_mem_three {S : Finset (Sym2 (Fin 4))}
    (hS : S ∈ simpleCycleEdgeSets diamondGraph) :
    S = diamC1 ∨ S = diamC2 ∨ S = diamC3 := by
  rw [mem_simpleCycleEdgeSets_iff] at hS
  rcases hS with ⟨u, c, hc, rfl⟩
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hcard_edges : c.edges.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges]
  have hlen4 : c.length ≤ 4 := by
    have hnd := hc.support_nodup
    have hle : c.support.tail.length ≤ Fintype.card (Fin 4) := hnd.length_le_card
    simpa [SimpleGraph.Walk.length_support] using hle
  by_cases h1 : (1 : Fin 4) ∈ c.support
  · by_cases h3 : (3 : Fin 4) ∈ c.support
    · right; right
      have hdeg2 : ∀ v : Fin 4, v ∈ c.support →
          (∀ w : Fin 4, diamondGraph.Adj v w → w = 0 ∨ w = 2) →
          s(v, 0) ∈ c.edges.toFinset ∧ s(v, 2) ∈ c.edges.toFinset := by
        intro v hv hnb
        have hrot := hc.rotate hv
        have hrot_mem : ∀ e, e ∈ (c.rotate v hv).edges ↔ e ∈ c.edges :=
          fun e ↦ (SimpleGraph.Walk.rotate_edges c v hv).mem_iff
        generalize hr_eq : c.rotate v hv = r at hrot hrot_mem
        have hr_len : 3 ≤ r.length := hrot.three_le_length
        cases r with
        | nil => simp at hr_len
        | @cons _ w _ hvw q =>
          cases hrev_eq : q.reverse with
          | nil =>
            have hqnil : q = .nil := by
              have := congrArg SimpleGraph.Walk.reverse hrev_eq
              simpa using this
            subst hqnil
            simp at hr_len
          | @cons _ z _ hvz q' =>
            have hne_wz : w ≠ z := by
              intro heq
              subst heq
              have he2 : s(v, w) ∈ q.edges := by
                have : s(v, w) ∈ q.reverse.edges := by rw [hrev_eq]; simp
                rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at this
              have hnd := hrot.edges_nodup
              rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
              exact hnd.1 he2
            have he_w : s(v, w) ∈ c.edges.toFinset := by
              rw [List.mem_toFinset, ← hrot_mem]
              simp
            have he_z : s(v, z) ∈ c.edges.toFinset := by
              rw [List.mem_toFinset, ← hrot_mem]
              have hz_q : s(v, z) ∈ q.edges := by
                have : s(v, z) ∈ q.reverse.edges := by rw [hrev_eq]; simp
                rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at this
              simp [hz_q]
            rcases hnb w hvw with rfl | rfl <;> rcases hnb z hvz with rfl | rfl
            · exact absurd rfl hne_wz
            · exact ⟨he_w, he_z⟩
            · exact ⟨he_z, he_w⟩
            · exact absurd rfl hne_wz
      have h1e := hdeg2 1 h1 (fun w hw ↦ by fin_cases w <;> simp [diamondGraph, diamondAdj] at hw ⊢)
      have h3e := hdeg2 3 h3 (fun w hw ↦ by fin_cases w <;> simp [diamondGraph, diamondAdj] at hw ⊢)
      have hsup : diamC3 ⊆ c.edges.toFinset := by
        intro e he
        simp only [diamC3, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · simpa [Sym2.eq_swap] using h1e.1
        · exact h1e.2
        · simpa [Sym2.eq_swap] using h3e.2
        · simpa [Sym2.eq_swap] using h3e.1
      have h4 : diamC3.card = 4 := by decide
      exact (Finset.eq_of_subset_of_card_le hsup (by rw [hcard_edges, h4]; exact hlen4)).symm
    · left
      have hsub : c.edges.toFinset ⊆ diamC1 := by
        intro e he
        rw [List.mem_toFinset] at he
        induction e using Sym2.ind with
        | _ x y =>
          have hadj := c.adj_of_mem_edges he
          have hx3 : x ≠ 3 := fun h ↦ h3 (h ▸ c.fst_mem_support_of_mem_edges he)
          have hy3 : y ≠ 3 := fun h ↦ h3 (h ▸ c.snd_mem_support_of_mem_edges he)
          fin_cases x <;> fin_cases y <;>
            simp [diamondGraph, diamondAdj, diamC1] at hadj hx3 hy3 ⊢
      have h3c : diamC1.card = 3 := by decide
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_edges, h3c]; exact hlen3)
  · right; left
    have hsub : c.edges.toFinset ⊆ diamC2 := by
      intro e he
      rw [List.mem_toFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        have hadj := c.adj_of_mem_edges he
        have hx1 : x ≠ 1 := fun h ↦ h1 (h ▸ c.fst_mem_support_of_mem_edges he)
        have hy1 : y ≠ 1 := fun h ↦ h1 (h ▸ c.snd_mem_support_of_mem_edges he)
        fin_cases x <;> fin_cases y <;>
          simp [diamondGraph, diamondAdj, diamC2] at hadj hx1 hy1 ⊢
    have h3c : diamC2.card = 3 := by decide
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_edges, h3c]; exact hlen3)

/-- Unconditional non-degenerate joint-hypothesis witness for the **Section 4.1 generalization**
(`main.tex:332`, `y = 2`): the 4-vertex diamond graph `K₄ - e`, where every edge lies in at most
`2` cycles (and the chord `s(0, 2)` lies in `2` distinct triangles, so `¬ HasEdgeDisjointCycles`),
with weights `1/2` strictly in `(0, 1)` and vertex bin bound `m = 2`. -/
theorem witness_section41_twoCyclesPerEdge :
    ∃ (G : SimpleGraph (Fin 4)) (w : Sym2 (Fin 4) → ℝ),
      ¬ HasEdgeDisjointCycles G ∧
      HasMaxCyclesPerEdge G 2 ∧
      (∀ e ∈ G.edgeSet, IsUnitWeight (w e) ∧ 0 < w e ∧ w e < 1) ∧
      HasSimpleVertexBinBound G w 2 ∧
      (∃ col : Sym2 (Fin 4) → ℕ,
        IsProperSimpleWeightedColoring G w col ∧
        ∀ e ∈ G.edgeSet, col e < 2 + 2) := by
  let w : Sym2 (Fin 4) → ℝ := fun _ ↦ 1 / 2
  have hC1_mem : diamC1 ∈ simpleCycleEdgeSets diamondGraph := by
    rw [mem_simpleCycleEdgeSets_iff]
    have h01 : diamondGraph.Adj 0 1 := by simp [diamondGraph, diamondAdj]
    have h12 : diamondGraph.Adj 1 2 := by simp [diamondGraph, diamondAdj]
    have h20 : diamondGraph.Adj 2 0 := by simp [diamondGraph, diamondAdj]
    let c : diamondGraph.Walk 0 0 :=
      SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12 (SimpleGraph.Walk.cons h20 .nil))
    refine ⟨0, c, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨⟨by simp [c]⟩, by simp [c], by simp [c]⟩
    · simp only [c, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.toFinset_cons,
        List.toFinset_nil, diamC1]
      decide
  have hC2_mem : diamC2 ∈ simpleCycleEdgeSets diamondGraph := by
    rw [mem_simpleCycleEdgeSets_iff]
    have h02 : diamondGraph.Adj 0 2 := by simp [diamondGraph, diamondAdj]
    have h23 : diamondGraph.Adj 2 3 := by simp [diamondGraph, diamondAdj]
    have h30 : diamondGraph.Adj 3 0 := by simp [diamondGraph, diamondAdj]
    let c : diamondGraph.Walk 0 0 :=
      SimpleGraph.Walk.cons h02 (SimpleGraph.Walk.cons h23 (SimpleGraph.Walk.cons h30 .nil))
    refine ⟨0, c, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isCycle_def]
      refine ⟨⟨by simp [c]⟩, by simp [c], by simp [c]⟩
    · simp only [c, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.toFinset_cons,
        List.toFinset_nil, diamC2]
      decide
  have hnot_edc : ¬ HasEdgeDisjointCycles diamondGraph := by
    rw [hasEdgeDisjointCycles_iff_pairwise_disjoint]
    intro hdisj
    have hd := hdisj diamC1 hC1_mem diamC2 hC2_mem (by decide)
    have hmem : s((0 : Fin 4), 2) ∈ diamC1 ∩ diamC2 := by decide
    rw [Finset.disjoint_iff_inter_eq_empty.1 hd] at hmem
    exact Finset.notMem_empty _ hmem
  have hy2 : HasMaxCyclesPerEdge diamondGraph 2 := HasMaxCyclesPerEdge.of_forall fun e he ↦ by
    have hsub : cyclesContaining diamondGraph e ⊆
        (({diamC1, diamC2, diamC3} : Finset (Finset (Sym2 (Fin 4)))).filter (fun S ↦ e ∈ S) :
          Set (Finset (Sym2 (Fin 4)))) := by
      intro S hS
      rw [mem_cyclesContaining_iff] at hS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨diamondGraph_cycle_mem_three hS.1, hS.2⟩
    have hcard_le : (cyclesContaining diamondGraph e).ncard ≤
        (({diamC1, diamC2, diamC3} : Finset (Finset (Sym2 (Fin 4)))).filter
          (fun S ↦ e ∈ S)).card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    refine hcard_le.trans ?_
    induction e using Sym2.ind with
    | _ x y =>
      fin_cases x <;> fin_cases y <;>
        simp [diamondGraph, diamondAdj] at he <;> decide
  have hw_strict : ∀ e ∈ diamondGraph.edgeSet, IsUnitWeight (w e) ∧ 0 < w e ∧ w e < 1 :=
    fun _ _ ↦ ⟨IsUnitWeight.of_bounds (by norm_num [w]) (by norm_num [w]),
      by norm_num [w], by norm_num [w]⟩
  have hw : ∀ e ∈ diamondGraph.edgeSet, IsUnitWeight (w e) := fun e he ↦ (hw_strict e he).1
  have hm : HasSimpleVertexBinBound diamondGraph w 2 := by
    rw [hasSimpleVertexBinBound_iff]
    intro v
    rw [canPackInBins_iff]
    let b : Sym2 (Fin 4) → ℕ := fun e ↦ if e = s(0, 2) then 1 else 0
    refine ⟨b, fun e _ ↦ by dsimp only [b]; split_ifs <;> omega, fun k hk ↦ ?_⟩
    have hcard_le : ((diamondGraph.incidenceFinset v).filter fun e ↦ b e = k).card ≤ 2 := by
      have hcases : k = 0 ∨ k = 1 := by omega
      rcases hcases with rfl | rfl <;> fin_cases v <;> decide
    calc ∑ e ∈ (diamondGraph.incidenceFinset v).filter (fun e ↦ b e = k), w e
        = (((diamondGraph.incidenceFinset v).filter fun e ↦ b e = k).card : ℝ) * (1 / 2) := by
          simp [w]
      _ ≤ (2 : ℝ) * (1 / 2) := by
          have : (((diamondGraph.incidenceFinset v).filter fun e ↦ b e = k).card : ℝ) ≤ 2 :=
            Nat.cast_le.2 hcard_le
          linarith
      _ ≤ 1 := by norm_num
  exact ⟨diamondGraph, w, hnot_edc, hy2, hw_strict, hm,
    theorem_offline_simple_cycles_per_edge hw hm hy2⟩

/-! ### 4. Non-vacuity witness for Theorem 3 (Offline Multi-Graph Tree) -/

private def witTreeGraph : Combinatorics.Multigraph (Fin 3) (Fin 4) where
  ends
    | 0 => s(0, 1)
    | 1 => s(0, 1)
    | 2 => s(1, 2)
    | 3 => s(1, 2)

private noncomputable def witTreeWeight : Fin 4 → ℝ
  | 0 => 3 / 5
  | 1 => 3 / 5
  | 2 => 2 / 5
  | 3 => 2 / 5

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem 3** (`main.tex:338-340`):
a 3-vertex path multigraph tree with genuine parallel edges on both tree edges, weights strictly
in `(0, 1)`, and sharp vertex bin bound `m = 2`, on which both NEXT-FIT (`2m = 4` colors) and
HARMONIC₁₂ (`⌊(391 / 231) * m⌋ + 23 = 26` colors) apply. -/
theorem witness_theorem3_multigraphTree :
    ∃ (G : Combinatorics.Multigraph (Fin 3) (Fin 4)) (w : Fin 4 → ℝ),
      IsMultigraphTree G ∧
      (∃ e₁ e₂ : Fin 4, e₁ ≠ e₂ ∧ G.ends e₁ = G.ends e₂) ∧
      IsUnitEdgeWeight w ∧ (∀ e, 0 < w e ∧ w e < 1) ∧
      HasVertexBinBound G w 2 ∧
      (∃ col : Fin 4 → ℕ, IsProperWeightedColoring G w col ∧ ∀ e : Fin 4, col e < 2 * 2) ∧
      (∃ col : Fin 4 → ℕ, IsProperWeightedColoring G w col ∧
        ∀ e : Fin 4, col e < Nat.floor ((391 : ℝ) / 231 * (2 : ℝ)) + 23) := by
  have hloop : witTreeGraph.IsLoopless := by
    rw [Combinatorics.Multigraph.isLoopless_iff]
    intro e; fin_cases e <;> simp [witTreeGraph]
  have htoSimple : witTreeGraph.toSimpleGraph = SimpleGraph.pathGraph 3 := by
    ext u v
    rw [Combinatorics.Multigraph.toSimpleGraph_adj, Combinatorics.Multigraph.adj_iff,
      SimpleGraph.pathGraph_adj]
    constructor
    · rintro ⟨_, e, he⟩
      fin_cases e <;> simp only [witTreeGraph, Sym2.eq_iff] at he <;>
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · intro h
      fin_cases u <;> fin_cases v <;> simp at h
      · exact ⟨by decide, 0, rfl⟩
      · exact ⟨by decide, 0, Sym2.eq_swap⟩
      · exact ⟨by decide, 2, rfl⟩
      · exact ⟨by decide, 2, Sym2.eq_swap⟩
  have htree : IsMultigraphTree witTreeGraph :=
    isMultigraphTree_iff.2 ⟨hloop, htoSimple ▸ SimpleGraph.isTree_pathGraph_add_one 2⟩
  have hw : IsUnitEdgeWeight witTreeWeight := IsUnitEdgeWeight.of_forall fun e ↦ by
    fin_cases e <;> exact IsUnitWeight.of_bounds (by norm_num [witTreeWeight])
      (by norm_num [witTreeWeight])
  have hw_strict : ∀ e : Fin 4, 0 < witTreeWeight e ∧ witTreeWeight e < 1 := fun e ↦ by
    fin_cases e <;> constructor <;> norm_num [witTreeWeight]
  have hm : HasVertexBinBound witTreeGraph witTreeWeight 2 :=
    HasVertexBinBound.of_forall fun v ↦ by
      rw [canPackInBins_iff]
      let b : Fin 4 → ℕ := fun e ↦ if e = 1 ∨ e = 3 then 1 else 0
      refine ⟨b, fun e _ ↦ by dsimp only [b]; split_ifs <;> omega, fun k hk ↦ ?_⟩
      have hsub : (incidentEdges witTreeGraph v).filter (fun e ↦ b e = k) ⊆
          (Finset.univ.filter fun e : Fin 4 ↦ b e = k) :=
        Finset.filter_subset_filter _ (Finset.subset_univ _)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun e _ _ ↦ (hw.apply e).nonneg)
      refine hle.trans ?_
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · have hf : (Finset.univ.filter fun e : Fin 4 ↦ b e = 0) = {0, 2} := by decide
        rw [hf]; norm_num [witTreeWeight]
      · have hf : (Finset.univ.filter fun e : Fin 4 ↦ b e = 1) = {1, 3} := by decide
        rw [hf]; norm_num [witTreeWeight]
  exact ⟨witTreeGraph, witTreeWeight, htree, ⟨0, 1, by decide, rfl⟩, hw, hw_strict, hm,
    theorem_offline_multigraphTree_nextFit htree.isMultigraphForest hw hm,
    theorem_offline_multigraphTree_harmonic12_repaired htree.isMultigraphForest hw hm⟩

end Papers.arxiv_2012_15056
