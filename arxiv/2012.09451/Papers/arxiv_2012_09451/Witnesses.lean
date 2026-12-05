module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Guo, Mingyu Xiao, Yi Zhou, Dongxiang
   Zhang, Kian-Lee Tan, "Enhancing Balanced Graph Edge Partition with Effective Local Search",
   arXiv:2012.09451, https://arxiv.org/abs/2012.09451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_09451.Approximation
public import Papers.arxiv_2012_09451.GreedySearch
public import Papers.arxiv_2012_09451.MaxFlowSearch

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Vacuity Witnesses (`arXiv:2012.09451`)

This module provides unconditional, concrete, non-degenerate joint-hypothesis witnesses for all
headline structures and theorems formalized from Zhenyu Guo, Mingyu Xiao, Yi Zhou, Dongxiang Zhang,
and Kian-Lee Tan, *Enhancing Balanced Graph Edge Partition with Effective Local Search*
(`arXiv:2012.09451`).

## Main results

* `witness_localSearch_and_maxFlow`: on an 8-vertex, 8-edge, 2-part symmetric graph
  (`mfWitnessGraph` on `Fin 2 × Fin 4`), simultaneously witnesses:
  - the repaired Lemma 4.1 (`lem_one_of_disjoint_verts` and `lem_one_of_reachable`) on genuine
    non-vertex blocks,
  - strict replication-factor reduction under `blockMove_rf_decrease` and Algorithm 1
    (`greedyBlockAdjust` / `RA(C)`),
  - balance preservation and monotonicity of Algorithm 2 (`lsG`),
  - an independent block set `Cset` of cardinality `2` from distinct parts (`edist ≥ 2`),
  - constructive Edmonds–Karp optimality (`lsfEdmondsKarpFlow_isMaxFlow`) with strictly positive
    maximum flow (`value = 2`) accepting both blocks,
  - simultaneous balance preservation (`mfAdjust_isAlphaBalanced`) and strict replication-factor
    reduction (`mfAdjust_rf_decrease`, reducing `RF` from `3/2` by at least `1/4`), and
  - balance preservation and monotonicity of Algorithm `LS-F` (`lsF`).
* `witness_lemma61_and_tight_cliques`: instantiates Lemma 6.1 (`d_average_approxRatio`) and the
  first tightness construction (`disjointCliques_tight_d_average`) at `p = 3, k = 3` (Figure 2,
  `main.tex:546`), with exact `RF = 2 = d̃` and `OPT = 1`.
* `witness_lemma62_star`: instantiates Lemma 6.2 (`noAE_approxRatio` and
  `noAE_approxRatio_indepNum`) on the 4-vertex star `K_{1,3}` with `k = 3`, where both `V_t = {0}`
  and `I_t = {0}` are nonempty and `t * (|I_t| / |V| + 1) = 5/2 < 3 = k`.
* `witness_tight_completeBipartite`: instantiates the second tightness construction
  (`disjointCompleteBipartite_tight_k`) at `k = 2` (Figure 3, `main.tex:573`), with exact
  `RF = OPT * (5/3) = 5/3`.
-/

public section

namespace Papers.arxiv_2012_09451

open SimpleGraph Cslib.Algorithms.Lean.MaxFlow

section SymmetricWitness

/-- Adjacency predicate on `Fin 2 × Fin 4`: two disjoint copies of the 4-vertex graph with edges
`0-1`, `1-2`, `1-3`, `2-3`. -/
@[expose] def mfWitnessAdj (u v : Fin 2 × Fin 4) : Prop :=
  u.1 = v.1 ∧
    ((u.2 = 0 ∧ v.2 = 1) ∨ (u.2 = 1 ∧ v.2 = 0) ∨
     (u.2 = 1 ∧ v.2 = 2) ∨ (u.2 = 2 ∧ v.2 = 1) ∨
     (u.2 = 1 ∧ v.2 = 3) ∨ (u.2 = 3 ∧ v.2 = 1) ∨
     (u.2 = 2 ∧ v.2 = 3) ∨ (u.2 = 3 ∧ v.2 = 2))

instance : DecidableRel mfWitnessAdj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Concrete 8-vertex, 8-edge symmetric graph consisting of two disjoint 4-vertex gadgets. -/
@[expose] def mfWitnessGraph : SimpleGraph (Fin 2 × Fin 4) where
  Adj := mfWitnessAdj
  symm := ⟨fun u v ⟨h1, h2⟩ ↦ ⟨h1.symm, by tauto⟩⟩
  loopless := ⟨fun u ⟨_, h2⟩ ↦ by rcases u with ⟨_, x⟩; fin_cases x <;> simp at h2⟩

instance : DecidableRel mfWitnessGraph.Adj := inferInstanceAs (DecidableRel mfWitnessAdj)

/-- Symmetric 2-part edge partition of `mfWitnessGraph`: in copy `0`, `{0,1}` and `{1,2}` belong to
part `0` while `{1,3}` and `{2,3}` belong to part `1`; in copy `1`, the roles of parts `0` and `1`
are swapped. -/
def mfWitnessPart : EdgePartition mfWitnessGraph 2 :=
  ⟨fun e ↦
    if e.1 = s((0, 0), (0, 1)) ∨ e.1 = s((0, 1), (0, 2)) ∨
        e.1 = s((1, 1), (1, 3)) ∨ e.1 = s((1, 2), (1, 3)) then
      0
    else
      1⟩

private theorem mfWitnessPart_assign_eq_zero_of {e : mfWitnessGraph.edgeSet}
    (h : e.1 = s((0, 0), (0, 1)) ∨ e.1 = s((0, 1), (0, 2)) ∨
      e.1 = s((1, 1), (1, 3)) ∨ e.1 = s((1, 2), (1, 3))) :
    mfWitnessPart.assign e = 0 := by
  unfold mfWitnessPart
  simp only [h, ↓reduceIte]

private theorem mfWitness_edist_top {c₁ c₂ : Fin 2} (hc : c₁ ≠ c₂) (a b : Fin 4) :
    mfWitnessGraph.edist (c₁, a) (c₂, b) = ⊤ := by
  apply SimpleGraph.edist_eq_top_of_not_reachable
  intro hreach
  obtain ⟨w⟩ := hreach
  have hfst : ∀ {x y : Fin 2 × Fin 4}, mfWitnessGraph.Walk x y → x.1 = y.1 := by
    intro x y p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact hadj.1.trans ih
  exact hc (hfst w)

private theorem mfWitness_part0_edges :
    s(((0 : Fin 2), (0 : Fin 4)), (0, 1)) ∈ mfWitnessPart.part 0 ∧
    s(((0 : Fin 2), (1 : Fin 4)), (0, 2)) ∈ mfWitnessPart.part 0 ∧
    s(((1 : Fin 2), (1 : Fin 4)), (1, 3)) ∈ mfWitnessPart.part 0 ∧
    s(((1 : Fin 2), (2 : Fin 4)), (1, 3)) ∈ mfWitnessPart.part 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact (mfWitnessPart.mem_part_iff).mpr ⟨by simp [mfWitnessGraph, mfWitnessAdj], by
      simp [mfWitnessPart]⟩

private theorem mfWitness_part1_edges :
    s(((0 : Fin 2), (1 : Fin 4)), (0, 3)) ∈ mfWitnessPart.part 1 ∧
    s(((0 : Fin 2), (2 : Fin 4)), (0, 3)) ∈ mfWitnessPart.part 1 ∧
    s(((1 : Fin 2), (0 : Fin 4)), (1, 1)) ∈ mfWitnessPart.part 1 ∧
    s(((1 : Fin 2), (1 : Fin 4)), (1, 2)) ∈ mfWitnessPart.part 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact (mfWitnessPart.mem_part_iff).mpr ⟨by simp [mfWitnessGraph, mfWitnessAdj], by
      simp [mfWitnessPart]⟩

private theorem mfWitness_partVerts0 (v : Fin 2 × Fin 4) :
    v ∈ mfWitnessPart.partVerts 0 ↔
      v ≠ (0, 3) ∧ v ≠ (1, 0) := by
  obtain ⟨he00, he01, he11, he12⟩ := mfWitness_part0_edges
  constructor
  · intro hv
    obtain ⟨e, he, hve⟩ := (mfWitnessPart.mem_partVerts_iff).mp hv
    obtain ⟨heG, ha⟩ := (mfWitnessPart.mem_part_iff).mp he
    have hdisj : e = s((0, 0), (0, 1)) ∨ e = s((0, 1), (0, 2)) ∨
        e = s((1, 1), (1, 3)) ∨ e = s((1, 2), (1, 3)) := by
      by_contra hnot
      simp [mfWitnessPart, hnot] at ha
    rcases hdisj with rfl | rfl | rfl | rfl <;>
      · rw [Sym2.mem_iff] at hve
        rcases hve with rfl | rfl <;> decide
  · rintro ⟨h1, h2⟩
    rcases v with ⟨c, x⟩
    fin_cases c <;> fin_cases x
    · exact (mfWitnessPart.mem_partVerts_iff).mpr ⟨_, he00, Sym2.mem_mk_left _ _⟩
    · exact (mfWitnessPart.mem_partVerts_iff).mpr ⟨_, he00, Sym2.mem_mk_right _ _⟩
    · exact (mfWitnessPart.mem_partVerts_iff).mpr ⟨_, he01, Sym2.mem_mk_right _ _⟩
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact (mfWitnessPart.mem_partVerts_iff).mpr ⟨_, he11, Sym2.mem_mk_left _ _⟩
    · exact (mfWitnessPart.mem_partVerts_iff).mpr ⟨_, he12, Sym2.mem_mk_left _ _⟩
    · exact (mfWitnessPart.mem_partVerts_iff).mpr ⟨_, he11, Sym2.mem_mk_right _ _⟩

private theorem mfWitness_partVerts1 (v : Fin 2 × Fin 4) :
    v ∈ mfWitnessPart.partVerts 1 ↔
      v ≠ (0, 0) ∧ v ≠ (1, 3) := by
  obtain ⟨he01, he02, he10, he11⟩ := mfWitness_part1_edges
  constructor
  · intro hv
    obtain ⟨e, he, hve⟩ := (mfWitnessPart.mem_partVerts_iff).mp hv
    obtain ⟨heG, ha⟩ := (mfWitnessPart.mem_part_iff).mp he
    rcases e with ⟨⟨c₁, x₁⟩, ⟨c₂, x₂⟩⟩
    rw [SimpleGraph.mem_edgeSet] at heG
    have hnot : ¬ (s((c₁, x₁), (c₂, x₂)) = s((0, 0), (0, 1)) ∨
        s((c₁, x₁), (c₂, x₂)) = s((0, 1), (0, 2)) ∨
        s((c₁, x₁), (c₂, x₂)) = s((1, 1), (1, 3)) ∨
        s((c₁, x₁), (c₂, x₂)) = s((1, 2), (1, 3))) := by
      intro h
      have h0 := mfWitnessPart_assign_eq_zero_of (e := ⟨s((c₁, x₁), (c₂, x₂)), heG⟩) h
      rw [h0] at ha
      exact absurd ha (by decide)
    rw [Sym2.mem_iff] at hve
    fin_cases c₁ <;> fin_cases c₂ <;> fin_cases x₁ <;> fin_cases x₂ <;>
      simp [mfWitnessGraph, mfWitnessAdj] at heG hnot <;>
      rcases hve with rfl | rfl <;> decide
  · rintro ⟨h1, h2⟩
    rcases v with ⟨c, x⟩
    fin_cases c <;> fin_cases x
    · exact absurd rfl h1
    · exact (mfWitnessPart.mem_partVerts_iff).mpr ⟨_, he01, Sym2.mem_mk_left _ _⟩
    · exact (mfWitnessPart.mem_partVerts_iff).mpr ⟨_, he02, Sym2.mem_mk_left _ _⟩
    · exact (mfWitnessPart.mem_partVerts_iff).mpr ⟨_, he01, Sym2.mem_mk_right _ _⟩
    · exact (mfWitnessPart.mem_partVerts_iff).mpr ⟨_, he10, Sym2.mem_mk_left _ _⟩
    · exact (mfWitnessPart.mem_partVerts_iff).mpr ⟨_, he10, Sym2.mem_mk_right _ _⟩
    · exact (mfWitnessPart.mem_partVerts_iff).mpr ⟨_, he11, Sym2.mem_mk_right _ _⟩
    · exact absurd rfl h2

private theorem mfWitness_adj_characterization :
    mfWitnessPart.IsAdjustable s(((0 : Fin 2), (1 : Fin 4)), (0, 2)) ∧
    mfWitnessPart.IsAdjustable s(((1 : Fin 2), (1 : Fin 4)), (1, 2)) ∧
    ¬ mfWitnessPart.IsAdjustable s(((0 : Fin 2), (0 : Fin 4)), (0, 1)) ∧
    ¬ mfWitnessPart.IsAdjustable s(((1 : Fin 2), (1 : Fin 4)), (1, 3)) ∧
    ¬ mfWitnessPart.IsAdjustable s(((1 : Fin 2), (2 : Fin 4)), (1, 3)) ∧
    ¬ mfWitnessPart.IsAdjustable s(((1 : Fin 2), (0 : Fin 4)), (1, 1)) := by
  obtain ⟨he00, he01, he11, he12⟩ := mfWitness_part0_edges
  obtain ⟨_, _, hf10, hf11⟩ := mfWitness_part1_edges
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mfWitnessPart.isAdjustable_iff he01]
    exact ⟨1, by decide, (mfWitnessPart.reachable_iff).mpr
      ⟨(mfWitness_partVerts1 _).mpr ⟨by decide, by decide⟩,
       (mfWitness_partVerts1 _).mpr ⟨by decide, by decide⟩⟩⟩
  · rw [mfWitnessPart.isAdjustable_iff hf11]
    exact ⟨0, by decide, (mfWitnessPart.reachable_iff).mpr
      ⟨(mfWitness_partVerts0 _).mpr ⟨by decide, by decide⟩,
       (mfWitness_partVerts0 _).mpr ⟨by decide, by decide⟩⟩⟩
  · intro hadj
    obtain ⟨j, hne, hreach⟩ := (mfWitnessPart.isAdjustable_iff he00).mp hadj
    have hj : j = 1 := by fin_cases j <;> simp_all
    subst hj
    have h0 := ((mfWitnessPart.reachable_iff).mp hreach).1
    exact ((mfWitness_partVerts1 _).mp h0).1 rfl
  · intro hadj
    obtain ⟨j, hne, hreach⟩ := (mfWitnessPart.isAdjustable_iff he11).mp hadj
    have hj : j = 1 := by fin_cases j <;> simp_all
    subst hj
    have h3 := ((mfWitnessPart.reachable_iff).mp hreach).2
    exact ((mfWitness_partVerts1 _).mp h3).2 rfl
  · intro hadj
    obtain ⟨j, hne, hreach⟩ := (mfWitnessPart.isAdjustable_iff he12).mp hadj
    have hj : j = 1 := by fin_cases j <;> simp_all
    subst hj
    have h3 := ((mfWitnessPart.reachable_iff).mp hreach).2
    exact ((mfWitness_partVerts1 _).mp h3).2 rfl
  · intro hadj
    obtain ⟨j, hne, hreach⟩ := (mfWitnessPart.isAdjustable_iff hf10).mp hadj
    have hj : j = 0 := by fin_cases j <;> simp_all
    subst hj
    have h0 := ((mfWitnessPart.reachable_iff).mp hreach).1
    exact ((mfWitness_partVerts0 _).mp h0).2 rfl

/-- Non-vertex block `B₀` in part `0`: vertices `{(0,0), (0,1)}` and edge `{(0,0), (0,1)}`. -/
def mfWitnessSub0 : mfWitnessGraph.Subgraph where
  verts := {(0, 0), (0, 1)}
  Adj u v := (u = (0, 0) ∧ v = (0, 1)) ∨ (u = (0, 1) ∧ v = (0, 0))
  adj_sub := by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [mfWitnessGraph, mfWitnessAdj]
  edge_vert := by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  symm := ⟨fun _ _ h ↦ by tauto⟩

/-- Non-vertex block `B₁` in part `1`: vertices `{(1,0), (1,1)}` and edge `{(1,0), (1,1)}`. -/
def mfWitnessSub1 : mfWitnessGraph.Subgraph where
  verts := {(1, 0), (1, 1)}
  Adj u v := (u = (1, 0) ∧ v = (1, 1)) ∨ (u = (1, 1) ∧ v = (1, 0))
  adj_sub := by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [mfWitnessGraph, mfWitnessAdj]
  edge_vert := by rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  symm := ⟨fun _ _ h ↦ by tauto⟩

/-- Non-vertex block `D₀` in part `0` (in copy `1`, disjoint from copy `0`): vertices
`{(1,1), (1,2), (1,3)}` and edges `{(1,1),(1,3)}`, `{(1,2),(1,3)}`. -/
def mfWitnessSubD0 : mfWitnessGraph.Subgraph where
  verts := {(1, 1), (1, 2), (1, 3)}
  Adj u v :=
    (u = (1, 1) ∧ v = (1, 3)) ∨ (u = (1, 3) ∧ v = (1, 1)) ∨
    (u = (1, 2) ∧ v = (1, 3)) ∨ (u = (1, 3) ∧ v = (1, 2))
  adj_sub := by
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [mfWitnessGraph, mfWitnessAdj]
  edge_vert := by
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  symm := ⟨fun _ _ h ↦ by tauto⟩

private theorem mfWitness_part0_edge_cases {e : Sym2 (Fin 2 × Fin 4)}
    (he : e ∈ mfWitnessPart.part 0) :
    e = s((0, 0), (0, 1)) ∨ e = s((0, 1), (0, 2)) ∨
      e = s((1, 1), (1, 3)) ∨ e = s((1, 2), (1, 3)) := by
  have ha := mfWitnessPart.assign_eq_of_mem_part he
  by_contra hnot
  have h1 : mfWitnessPart.assign ⟨e, mfWitnessPart.mem_edgeSet_of_mem_part he⟩ = 1 := by
    unfold mfWitnessPart; simp [hnot]
  rw [h1] at ha
  exact absurd ha (by decide)

theorem mfWitness_isBlock_sub0 : mfWitnessPart.IsBlock 0 mfWitnessSub0 := by
  obtain ⟨he00, _, _, _⟩ := mfWitness_part0_edges
  obtain ⟨hadj01, _, hnadj00, _, _, _⟩ := mfWitness_adj_characterization
  have hle : mfWitnessSub0 ≤ mfWitnessPart.blockSubgraph 0 := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [EdgePartition.blockSubgraph_verts]
      rcases hx with rfl | rfl <;> exact (mfWitness_partVerts0 _).mpr ⟨by decide, by decide⟩
    · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (mfWitnessPart.blockSubgraph_adj 0 _ _).mpr ⟨he00, hnadj00⟩
      · rw [EdgePartition.blockSubgraph_adj, Sym2.eq_swap]
        exact ⟨he00, hnadj00⟩
  have hconn : mfWitnessSub0.Connected :=
    ⟨{ preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
         rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
         · exact ⟨SimpleGraph.Walk.nil⟩
         · exact ⟨SimpleGraph.Walk.cons (Or.inl ⟨rfl, rfl⟩) SimpleGraph.Walk.nil⟩
         · exact ⟨SimpleGraph.Walk.cons (Or.inr ⟨rfl, rfl⟩) SimpleGraph.Walk.nil⟩
         · exact ⟨SimpleGraph.Walk.nil⟩
       nonempty := ⟨⟨(0, 0), by simp [mfWitnessSub0]⟩⟩ }⟩
  rw [EdgePartition.isBlock_iff]
  refine ⟨⟨hle, hconn⟩, fun K ⟨hKsub, hKconn⟩ hCK ↦ ?_⟩
  have hKv : K.verts ⊆ mfWitnessSub0.verts := by
    intro w hw
    obtain ⟨p⟩ := hKconn.coe ⟨w, hw⟩ ⟨(0, 0), hCK.1 (by simp [mfWitnessSub0])⟩
    have hwalk : ∀ {a b : K.verts}, K.coe.Walk a b →
        b.1 ∈ mfWitnessSub0.verts → a.1 ∈ mfWitnessSub0.verts := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hz
        have hy := ih hz
        have hbl := (mfWitnessPart.blockSubgraph_adj 0 x.1 y.1).mp (hKsub.2 hxy)
        rcases mfWitness_part0_edge_cases hbl.1 with heq | heq | heq | heq
        · have hxmem : x.1 ∈ s((0, 0), (0, 1)) := heq ▸ Sym2.mem_mk_left x.1 y.1
          rw [Sym2.mem_iff] at hxmem
          exact hxmem
        · exact absurd (heq ▸ hadj01) hbl.2
        · exfalso
          have hymem : y.1 ∈ s((1, 1), (1, 3)) := heq ▸ Sym2.mem_mk_right x.1 y.1
          rw [Sym2.mem_iff] at hymem
          rcases hy with h | h <;> rw [h] at hymem <;> rcases hymem with h' | h' <;> simp at h'
        · exfalso
          have hymem : y.1 ∈ s((1, 2), (1, 3)) := heq ▸ Sym2.mem_mk_right x.1 y.1
          rw [Sym2.mem_iff] at hymem
          rcases hy with h | h <;> rw [h] at hymem <;> rcases hymem with h' | h' <;> simp at h'
    exact hwalk p (Or.inl rfl)
  refine ⟨hKv, fun {a b} hab ↦ ?_⟩
  have ha := hKv (K.edge_vert hab)
  have hb := hKv (K.edge_vert hab.symm)
  have hne := mfWitnessGraph.ne_of_adj (K.adj_sub hab)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hne
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hne

theorem mfWitness_isBlock_sub1 : mfWitnessPart.IsBlock 1 mfWitnessSub1 := by
  obtain ⟨_, _, hf10, _⟩ := mfWitness_part1_edges
  obtain ⟨_, hadj11, _, _, _, hnadj10⟩ := mfWitness_adj_characterization
  have hle : mfWitnessSub1 ≤ mfWitnessPart.blockSubgraph 1 := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [EdgePartition.blockSubgraph_verts]
      rcases hx with rfl | rfl <;> exact (mfWitness_partVerts1 _).mpr ⟨by decide, by decide⟩
    · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (mfWitnessPart.blockSubgraph_adj 1 _ _).mpr ⟨hf10, hnadj10⟩
      · rw [EdgePartition.blockSubgraph_adj, Sym2.eq_swap]
        exact ⟨hf10, hnadj10⟩
  have hconn : mfWitnessSub1.Connected :=
    ⟨{ preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
         rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
         · exact ⟨SimpleGraph.Walk.nil⟩
         · exact ⟨SimpleGraph.Walk.cons (Or.inl ⟨rfl, rfl⟩) SimpleGraph.Walk.nil⟩
         · exact ⟨SimpleGraph.Walk.cons (Or.inr ⟨rfl, rfl⟩) SimpleGraph.Walk.nil⟩
         · exact ⟨SimpleGraph.Walk.nil⟩
       nonempty := ⟨⟨(1, 0), by simp [mfWitnessSub1]⟩⟩ }⟩
  rw [EdgePartition.isBlock_iff]
  refine ⟨⟨hle, hconn⟩, fun K ⟨hKsub, hKconn⟩ hCK ↦ ?_⟩
  have hKv : K.verts ⊆ mfWitnessSub1.verts := by
    intro w hw
    obtain ⟨p⟩ := hKconn.coe ⟨w, hw⟩ ⟨(1, 0), hCK.1 (by simp [mfWitnessSub1])⟩
    have hwalk : ∀ {a b : K.verts}, K.coe.Walk a b →
        b.1 ∈ mfWitnessSub1.verts → a.1 ∈ mfWitnessSub1.verts := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hz
        have hy := ih hz
        have hbl := (mfWitnessPart.blockSubgraph_adj 1 x.1 y.1).mp (hKsub.2 hxy)
        have hadjG := K.adj_sub hxy
        rcases x with ⟨⟨cx, xx⟩, _⟩
        rcases y with ⟨⟨cy, xy⟩, _⟩
        have hcy : cy = 1 ∧ (xy = 0 ∨ xy = 1) := by
          rcases hy with h | h <;> simp [Prod.ext_iff] at h <;> simp [h]
        have hcx : cx = 1 := hadjG.1.trans hcy.1
        subst hcx
        rcases hcy with ⟨rfl, rfl | rfl⟩
        · have : xx = 1 := by
            fin_cases xx <;> simp [mfWitnessGraph, mfWitnessAdj] at hadjG ⊢
          subst this
          exact Or.inr rfl
        · have hxx : xx = 0 ∨ xx = 1 ∨ xx = 2 ∨ xx = 3 := by fin_cases xx <;> simp
          rcases hxx with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · simp [mfWitnessGraph] at hadjG
          · exfalso
            exact hbl.2 (by simpa [Sym2.eq_swap] using hadj11)
          · exfalso
            have ha := mfWitnessPart.assign_eq_of_mem_part hbl.1
            have h0 := mfWitnessPart_assign_eq_zero_of (e := ⟨s((1, 3), (1, 1)), K.adj_sub hxy⟩)
              (Or.inr (Or.inr (Or.inl Sym2.eq_swap)))
            rw [h0] at ha
            exact absurd ha (by decide)
    exact hwalk p (Or.inl rfl)
  refine ⟨hKv, fun {a b} hab ↦ ?_⟩
  have ha := hKv (K.edge_vert hab)
  have hb := hKv (K.edge_vert hab.symm)
  have hne := mfWitnessGraph.ne_of_adj (K.adj_sub hab)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hne
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hne

theorem mfWitness_isBlock_subD0 : mfWitnessPart.IsBlock 0 mfWitnessSubD0 := by
  obtain ⟨_, _, he11, he12⟩ := mfWitness_part0_edges
  obtain ⟨_, _, _, hnadj11, hnadj12, _⟩ := mfWitness_adj_characterization
  have hle : mfWitnessSubD0 ≤ mfWitnessPart.blockSubgraph 0 := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [EdgePartition.blockSubgraph_verts]
      rcases hx with rfl | rfl | rfl <;> exact (mfWitness_partVerts0 _).mpr ⟨by decide, by decide⟩
    · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (mfWitnessPart.blockSubgraph_adj 0 _ _).mpr ⟨he11, hnadj11⟩
      · rw [EdgePartition.blockSubgraph_adj, Sym2.eq_swap]; exact ⟨he11, hnadj11⟩
      · exact (mfWitnessPart.blockSubgraph_adj 0 _ _).mpr ⟨he12, hnadj12⟩
      · rw [EdgePartition.blockSubgraph_adj, Sym2.eq_swap]; exact ⟨he12, hnadj12⟩
  have hconn : mfWitnessSubD0.Connected :=
    ⟨{ preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
         have hto : ∀ w : mfWitnessSubD0.verts,
             mfWitnessSubD0.coe.Reachable w ⟨(1, 3), by simp [mfWitnessSubD0]⟩ := by
           rintro ⟨w, hw⟩
           rcases hw with rfl | rfl | rfl
           · exact ⟨SimpleGraph.Walk.cons (Or.inl ⟨rfl, rfl⟩) SimpleGraph.Walk.nil⟩
           · exact ⟨SimpleGraph.Walk.cons (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
               SimpleGraph.Walk.nil⟩
           · exact ⟨SimpleGraph.Walk.nil⟩
         exact (hto ⟨u, hu⟩).trans (hto ⟨v, hv⟩).symm
       nonempty := ⟨⟨(1, 3), by simp [mfWitnessSubD0]⟩⟩ }⟩
  rw [EdgePartition.isBlock_iff]
  refine ⟨⟨hle, hconn⟩, fun K ⟨hKsub, hKconn⟩ hCK ↦ ?_⟩
  have hKv : K.verts ⊆ mfWitnessSubD0.verts := by
    intro w hw
    obtain ⟨p⟩ := hKconn.coe ⟨w, hw⟩ ⟨(1, 3), hCK.1 (by simp [mfWitnessSubD0])⟩
    have hwalk : ∀ {a b : K.verts}, K.coe.Walk a b →
        b.1 ∈ mfWitnessSubD0.verts → a.1 ∈ mfWitnessSubD0.verts := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons x y z hxy _ ih =>
        intro hz
        have hy := ih hz
        have hbl := (mfWitnessPart.blockSubgraph_adj 0 x.1 y.1).mp (hKsub.2 hxy)
        rcases mfWitness_part0_edge_cases hbl.1 with heq | heq | heq | heq
        · exfalso
          have hymem : y.1 ∈ s((0, 0), (0, 1)) := heq ▸ Sym2.mem_mk_right x.1 y.1
          rw [Sym2.mem_iff] at hymem
          rcases hy with h | h | h <;> rw [h] at hymem <;>
            rcases hymem with h' | h' <;> simp at h'
        · exfalso
          have hymem : y.1 ∈ s((0, 1), (0, 2)) := heq ▸ Sym2.mem_mk_right x.1 y.1
          rw [Sym2.mem_iff] at hymem
          rcases hy with h | h | h <;> rw [h] at hymem <;>
            rcases hymem with h' | h' <;> simp at h'
        · have hxmem : x.1 ∈ s((1, 1), (1, 3)) := heq ▸ Sym2.mem_mk_left x.1 y.1
          rw [Sym2.mem_iff] at hxmem
          rcases hxmem with h | h <;> simp [mfWitnessSubD0, h]
        · have hxmem : x.1 ∈ s((1, 2), (1, 3)) := heq ▸ Sym2.mem_mk_left x.1 y.1
          rw [Sym2.mem_iff] at hxmem
          rcases hxmem with h | h <;> simp [mfWitnessSubD0, h]
    exact hwalk p (by simp [mfWitnessSubD0])
  refine ⟨hKv, fun {a b} hab ↦ ?_⟩
  have hbl := (mfWitnessPart.blockSubgraph_adj 0 a b).mp (hKsub.2 hab)
  have haV := hKv (K.edge_vert hab)
  rcases mfWitness_part0_edge_cases hbl.1 with h | h | h | h <;> rw [Sym2.eq_iff] at h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases haV with h1 | h1 | h1 <;> simp at h1
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases haV with h1 | h1 | h1 <;> simp at h1
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [mfWitnessSubD0]
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [mfWitnessSubD0]

private theorem mfWitness_total_edges : mfWitnessGraph.edgeFinset.card = 8 := by
  decide

private theorem mfWitness_part_card (i : Fin 2) : (mfWitnessPart.partFinset i).card = 4 := by
  have hsub : ∀ j : Fin 2, mfWitnessPart.partFinset j =
      if j = 0 then
        {s((0, 0), (0, 1)), s((0, 1), (0, 2)), s((1, 1), (1, 3)), s((1, 2), (1, 3))}
      else
        {s((0, 1), (0, 3)), s((0, 2), (0, 3)), s((1, 0), (1, 1)), s((1, 1), (1, 2))} := by
    intro j
    ext e
    rw [EdgePartition.mem_partFinset, EdgePartition.mem_part_iff]
    rcases e with ⟨⟨c₁, x₁⟩, ⟨c₂, x₂⟩⟩
    fin_cases j <;> fin_cases c₁ <;> fin_cases c₂ <;> fin_cases x₁ <;> fin_cases x₂ <;>
      simp [mfWitnessGraph, mfWitnessAdj, mfWitnessPart]
  fin_cases i <;> rw [hsub] <;> decide

private theorem mfWitness_threshold_32 :
    EdgePartition.balanceThreshold mfWitnessGraph 2 ((3 : ℝ) / 2) = 6 := by
  rw [EdgePartition.balanceThreshold_eq_ceil, mfWitness_total_edges]
  have hval : ((3 : ℝ) / 2) * (8 : ℕ) / (2 : ℕ) = (6 : ℕ) := by norm_num
  rw [hval, Nat.ceil_natCast]

private theorem mfWitness_isBalanced_32 : mfWitnessPart.IsAlphaBalanced ((3 : ℝ) / 2) := by
  rw [EdgePartition.isAlphaBalanced_iff]
  intro i
  rw [mfWitness_part_card i, mfWitness_threshold_32]
  omega

private theorem mfWitness_totalVertexCopies : mfWitnessPart.totalVertexCopies = 12 := by
  rw [EdgePartition.totalVertexCopies_eq_sum]
  have hc0 : (mfWitnessPart.partVertsFinset 0).card = 6 := by
    have hset : mfWitnessPart.partVertsFinset 0 =
        {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (1, 3)} := by
      ext ⟨c, x⟩
      rw [EdgePartition.mem_partVertsFinset, mfWitness_partVerts0]
      fin_cases c <;> fin_cases x <;> decide
    rw [hset]; decide
  have hc1 : (mfWitnessPart.partVertsFinset 1).card = 6 := by
    have hset : mfWitnessPart.partVertsFinset 1 =
        {(0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2)} := by
      ext ⟨c, x⟩
      rw [EdgePartition.mem_partVertsFinset, mfWitness_partVerts1]
      fin_cases c <;> fin_cases x <;> decide
    rw [hset]; decide
  rw [Fin.sum_univ_two, hc0, hc1]

/-- Joint concrete non-vacuity witness on the 8-vertex, 8-edge, 2-part graph `mfWitnessGraph`
simultaneously instantiating:
1. Repaired Lemma 4.1 (`lem_one_of_disjoint_verts` and `lem_one_of_reachable`) on non-vertex blocks;
2. Strict replication-factor reduction under `blockMove_rf_decrease` and Algorithm 1 (`RA(C)`,
   `greedyBlockAdjust`) with `3/2`-balance preservation;
3. Algorithm 2 (`lsG`) balance preservation and monotonicity;
4. A 2-element independent block set `Cset = {B₀, B₁}` from distinct parts (`edist = ⊤ ≥ 2`);
5. Constructive Edmonds–Karp optimality (`lsfEdmondsKarpFlow_isMaxFlow`) with strictly positive
   maximum flow saturating both adjustable edges (`acceptedBlocks = Cset`);
6. Simultaneous `MF(C)` balance preservation (`mfAdjust_isAlphaBalanced`) and strict RF decrease
   (`mfAdjust_rf_decrease`, `RF` strictly drops from `3/2` by at least `1/4`);
7. Algorithm `LS-F` (`lsF`) balance preservation and monotonicity. -/
theorem witness_localSearch_and_maxFlow :
    let P := mfWitnessPart
    let B₀ : EdgePartition.LocatedBlock P := ⟨0, mfWitnessSub0, mfWitness_isBlock_sub0⟩
    let B₁ : EdgePartition.LocatedBlock P := ⟨1, mfWitnessSub1, mfWitness_isBlock_sub1⟩
    let Cset : Finset (EdgePartition.LocatedBlock P) :=
      Finset.cons B₀ {B₁} (Finset.notMem_singleton.mpr fun h ↦
        (by decide : (0 : Fin 2) ≠ 1) (congrArg EdgePartition.LocatedBlock.partIdx h))
    let dest : EdgePartition.LocatedBlock P → Fin 2 := fun B ↦ if B.partIdx = 0 then 1 else 0
    let Δ : Fin 2 → ℕ := fun _ ↦ 1
    let f := lsfEdmondsKarpFlow P Cset Δ
    let e₀ : mfWitnessGraph.edgeSet :=
      ⟨s((0, 1), (0, 2)), (mfWitnessGraph.mem_edgeSet).mpr (by simp [mfWitnessGraph, mfWitnessAdj])⟩
    -- (0) Initial partition has exact RF = 3/2 and is 3/2-balanced
    (P.IsAlphaBalanced ((3 : ℝ) / 2) ∧ P.replicationFactor = (3 : ℝ) / 2) ∧
    -- (1) Lemma 4.1 repaired (both disjoint-vertex and reachable forms) on non-vertex blocks
    (P.IsBlock 0 mfWitnessSubD0 ∧ (P.moveEdge e₀ 1).IsBlock 0 mfWitnessSubD0) ∧
    (P.IsBlock 0 mfWitnessSub0 ∧ (P.moveEdge e₀ 1).IsBlock 0 mfWitnessSub0) ∧
    -- (2) Algorithm 1 (`RA(C)`) succeeds with strict RF drop and balance preservation
    (∃ P_ra : EdgePartition mfWitnessGraph 2,
      greedyBlockAdjust P ((3 : ℝ) / 2) 0 mfWitnessSub0 = some P_ra ∧
      P_ra.IsAlphaBalanced ((3 : ℝ) / 2) ∧
      P_ra.replicationFactor < P.replicationFactor) ∧
    -- (3) Algorithm 2 (`LS-G`) preserves balance and never increases RF
    ((lsG P ((3 : ℝ) / 2)).IsAlphaBalanced ((3 : ℝ) / 2) ∧
      (lsG P ((3 : ℝ) / 2)).replicationFactor ≤ P.replicationFactor) ∧
    -- (4) Independent block set of size 2 from distinct parts
    (Cset.card = 2 ∧ P.IsIndepBlockSet (Cset : Set (EdgePartition.LocatedBlock P))) ∧
    -- (5)-(6) Constructive Edmonds–Karp max-flow accepts both blocks and strictly reduces RF
    (f.IsMaxFlow ∧ acceptedBlocks f = Cset ∧
      (mfAdjust f dest).IsAlphaBalanced ((3 : ℝ) / 2) ∧
      (mfAdjust f dest).replicationFactor + (1 : ℝ) / 4 ≤ P.replicationFactor ∧
      (mfAdjust f dest).replicationFactor < P.replicationFactor) ∧
    -- (7) Algorithm `LS-F` preserves balance and never increases RF
    ((lsF 2 P ((3 : ℝ) / 2)).IsAlphaBalanced ((3 : ℝ) / 2) ∧
      (lsF 2 P ((3 : ℝ) / 2)).replicationFactor ≤ P.replicationFactor) := by
  classical
  intro P B₀ B₁ Cset dest Δ f e₀
  obtain ⟨he00, he01, he11, he12⟩ := mfWitness_part0_edges
  obtain ⟨hf01, hf02, hf10, hf11⟩ := mfWitness_part1_edges
  obtain ⟨hadj01, hadj11, hnadj00, _, _, hnadj10⟩ := mfWitness_adj_characterization
  have hbal := mfWitness_isBalanced_32
  have hrf_init : P.replicationFactor = (3 : ℝ) / 2 := by
    rw [EdgePartition.replicationFactor_eq_div, mfWitness_totalVertexCopies]
    norm_num
  have he₀_reach : P.Reachable 1 e₀ := (P.reachable_iff).mpr
    ⟨(mfWitness_partVerts1 _).mpr ⟨by decide, by decide⟩,
     (mfWitness_partVerts1 _).mpr ⟨by decide, by decide⟩⟩
  -- (1) Lemma 4.1 repaired
  have hlem_disj : (P.moveEdge e₀ 1).IsBlock 0 mfWitnessSubD0 := by
    refine P.lem_one_of_disjoint_verts (by decide) mfWitness_isBlock_subD0 e₀ he01 ?_
    intro v hv hvD
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> rcases hvD with h | h | h <;> simp at h
  have hlem_reach : (P.moveEdge e₀ 1).IsBlock 0 mfWitnessSub0 := by
    refine P.lem_one_of_reachable (by decide) mfWitness_isBlock_sub0 e₀ he01 ?_ he₀_reach ?_
    · intro hmem
      have : s(((0 : Fin 2), (1 : Fin 4)), (0, 2)) ∈ mfWitnessSub0.edgeSet := hmem
      simp [mfWitnessSub0] at this
    · left
      exact ⟨s((0, 0), (0, 1)), Or.inl ⟨rfl, rfl⟩⟩
  -- (2) Algorithm 1 (`RA(C)`) on `B₀`
  have hA0 : ∀ e : mfWitnessGraph.edgeSet,
      (e : Sym2 (Fin 2 × Fin 4)) ∈ P.adjEdgesIncident 0 mfWitnessSub0 ↔ e = e₀ := by
    intro e
    constructor
    · intro he
      obtain ⟨heP, heAdj, v, hvB, hve⟩ := (P.mem_adjEdgesIncident_iff).mp he
      rcases mfWitness_part0_edge_cases heP with heq | heq | heq | heq
      · exact absurd (heq ▸ heAdj) hnadj00
      · exact Subtype.ext heq
      · exfalso
        rw [heq, Sym2.mem_iff] at hve
        rcases hvB with rfl | rfl <;> rcases hve with h | h <;> simp at h
      · exfalso
        rw [heq, Sym2.mem_iff] at hve
        rcases hvB with rfl | rfl <;> rcases hve with h | h <;> simp at h
    · rintro rfl
      exact (P.mem_adjEdgesIncident_iff).mpr
        ⟨he01, hadj01, (0, 1), Or.inr rfl, Sym2.mem_mk_left _ _⟩
  have hRA : ∃ P_ra : EdgePartition mfWitnessGraph 2,
      greedyBlockAdjust P ((3 : ℝ) / 2) 0 mfWitnessSub0 = some P_ra ∧
      P_ra.IsAlphaBalanced ((3 : ℝ) / 2) ∧
      P_ra.replicationFactor < P.replicationFactor := by
    have hA_fin : P.adjEdgesIncidentFinset 0 mfWitnessSub0 = {e₀} := by
      ext e
      simp [EdgePartition.mem_adjEdgesIncidentFinset, hA0 e]
    let e00 : mfWitnessGraph.edgeSet :=
      ⟨s((0, 0), (0, 1)), (mfWitnessGraph.mem_edgeSet).mpr (by simp [mfWitnessGraph, mfWitnessAdj])⟩
    have hE0_fin : EdgePartition.subgraphEdgesFinset mfWitnessSub0 = {e00} := by
      ext ⟨e, heG⟩
      simp only [EdgePartition.mem_subgraphEdgesFinset, Finset.mem_singleton,
        Subtype.mk.injEq, e00]
      rcases e with ⟨a, b⟩
      simp only [Subgraph.mem_edgeSet, mfWitnessSub0, Sym2.eq_iff]
    have hE0_card : (EdgePartition.subgraphEdgesFinset mfWitnessSub0).card = 1 := by
      rw [hE0_fin, Finset.card_singleton]
    have hA_card : (P.adjEdgesIncidentFinset 0 mfWitnessSub0).card = 1 := by
      rw [hA_fin, Finset.card_singleton]
    have hsome : (greedyBlockAdjust P ((3 : ℝ) / 2) 0 mfWitnessSub0).isSome := by
      refine greedyBlockAdjust_isSome_of_slack mfWitness_isBlock_sub0
        ⟨s((0, 0), (0, 1)), Or.inl ⟨rfl, rfl⟩⟩ ?_ ?_
      · refine ⟨1, by decide, ?_, ⟨(0, 1), Finset.mem_inter.mpr
          ⟨(P.mem_partVertsFinset).mpr ((mfWitness_partVerts1 _).mpr ⟨by decide, by decide⟩),
           (EdgePartition.mem_subgraphVertsFinset).mpr (Or.inr rfl)⟩⟩⟩
        rw [mfWitness_part_card 1, hE0_card, mfWitness_threshold_32]
        omega
      · intro e he
        obtain rfl := (hA0 e).mp he
        refine ⟨1, by decide, he₀_reach, ?_⟩
        rw [mfWitness_part_card 1, hE0_card, hA_card, mfWitness_threshold_32]
    obtain ⟨P_ra, hP_ra⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨P_ra, hP_ra, greedyBlockAdjust_isAlphaBalanced mfWitness_isBlock_sub0 hbal hP_ra,
      greedyBlockAdjust_rf_lt mfWitness_isBlock_sub0 hP_ra⟩
  -- (4) Independent block set `Cset = {B₀, B₁}` of cardinality `2`
  have hCset_card : Cset.card = 2 := by
    dsimp only [Cset]
    rw [Finset.card_cons, Finset.card_singleton]
  have hind : P.IsIndepBlockSet (Cset : Set (EdgePartition.LocatedBlock P)) := by
    rw [EdgePartition.isIndepBlockSet_iff]
    intro X hX Y hY hXY
    rw [Finset.mem_coe, Finset.mem_cons, Finset.mem_singleton] at hX hY
    rw [EdgePartition.areIndepBlocks_iff]
    rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact absurd rfl hXY
    · right
      rintro u (rfl | rfl) v (rfl | rfl) <;>
        rw [mfWitness_edist_top (by decide)] <;> exact le_top
    · right
      rintro u (rfl | rfl) v (rfl | rfl) <;>
        rw [mfWitness_edist_top (by decide)] <;> exact le_top
    · exact absurd rfl hXY
  -- (5)-(6) Constructive Edmonds–Karp flow accepts BOTH `B₀` and `B₁` and reduces RF
  let e₁ : mfWitnessGraph.edgeSet :=
    ⟨s((1, 1), (1, 2)), (mfWitnessGraph.mem_edgeSet).mpr (by simp [mfWitnessGraph, mfWitnessAdj])⟩
  have hA1 : ∀ e : mfWitnessGraph.edgeSet,
      (e : Sym2 (Fin 2 × Fin 4)) ∈ P.adjEdgesIncident 1 mfWitnessSub1 ↔ e = e₁ := by
    intro e
    constructor
    · intro he
      obtain ⟨heP, heAdj, v, hvB, hve⟩ := (P.mem_adjEdgesIncident_iff).mp he
      obtain ⟨heG, ha⟩ := (P.mem_part_iff).mp heP
      rcases e with ⟨⟨⟨c₁, x₁⟩, ⟨c₂, x₂⟩⟩, heG'⟩
      have hnot : ¬ (s((c₁, x₁), (c₂, x₂)) = s((0, 0), (0, 1)) ∨
          s((c₁, x₁), (c₂, x₂)) = s((0, 1), (0, 2)) ∨
          s((c₁, x₁), (c₂, x₂)) = s((1, 1), (1, 3)) ∨
          s((c₁, x₁), (c₂, x₂)) = s((1, 2), (1, 3))) := by
        intro h
        have h0 := mfWitnessPart_assign_eq_zero_of (e := ⟨s((c₁, x₁), (c₂, x₂)), heG⟩) h
        rw [h0] at ha
        exact absurd ha (by decide)
      rw [SimpleGraph.mem_edgeSet] at heG'
      rw [Sym2.mem_iff] at hve
      fin_cases c₁ <;> fin_cases c₂ <;> fin_cases x₁ <;> fin_cases x₂ <;>
        simp [mfWitnessGraph, mfWitnessAdj] at heG' hnot
      · rcases hvB with rfl | rfl <;> rcases hve with h | h <;> simp at h
      · rcases hvB with rfl | rfl <;> rcases hve with h | h <;> simp at h
      · rcases hvB with rfl | rfl <;> rcases hve with h | h <;> simp at h
      · rcases hvB with rfl | rfl <;> rcases hve with h | h <;> simp at h
      · exact absurd heAdj hnadj10
      · exact absurd (Sym2.eq_swap ▸ heAdj) hnadj10
      · exact Subtype.ext rfl
      · exact Subtype.ext (by simp [e₁, Sym2.eq_swap])
    · rintro rfl
      exact (P.mem_adjEdgesIncident_iff).mpr
        ⟨hf11, hadj11, (1, 1), Or.inr rfl, Sym2.mem_mk_left _ _⟩
  have hunion : ∀ e : mfWitnessGraph.edgeSet,
      (e : Sym2 (Fin 2 × Fin 4)) ∈ unionAdjEdges P Cset ↔ e = e₀ ∨ e = e₁ := by
    intro e
    rw [mem_unionAdjEdges_iff]
    constructor
    · rintro ⟨B, hB, heB⟩
      rcases Finset.mem_cons.mp hB with rfl | hB
      · exact Or.inl ((hA0 e).mp heB)
      · rw [Finset.mem_singleton.mp hB] at heB
        exact Or.inr ((hA1 e).mp heB)
    · rintro (rfl | rfl)
      · exact ⟨B₀, Finset.mem_cons_self _ _, (hA0 e₀).mpr rfl⟩
      · exact ⟨B₁, Finset.mem_cons.mpr (Or.inr (Finset.mem_singleton_self _)), (hA1 e₁).mpr rfl⟩
  have he₀_ne_e₁ : e₀ ≠ e₁ := fun h ↦ by
    have := congrArg Subtype.val h
    simp [e₀, e₁] at this
  -- Build an explicit feasible flow of value 2 to certify that max flow value ≥ 2.
  let f_wit : (lsfNetwork P Cset Δ).Flow :=
    { toFun := fun u v ↦
        if (u = .source ∧ (v = .edge e₀ ∨ v = .edge e₁)) ∨
           (u = .edge e₀ ∧ v = .part 1) ∨
           (u = .edge e₁ ∧ v = .part 0) ∨
           (u = .part 0 ∧ v = .sink) ∨
           (u = .part 1 ∧ v = .sink) then 1 else 0
      le_cap := fun u v ↦ by
        cases u <;> cases v <;> simp only [reduceCtorEq, false_and, and_false, or_false, false_or,
          true_and, and_true, LSFVertex.edge.injEq, LSFVertex.part.injEq]
        all_goals
          first
          | exact Nat.zero_le _
          | (rename_i e
             split_ifs with h1
             · rcases h1 with rfl | rfl
               · rw [lsfNetwork_cap_source_edge_of_mem P Cset Δ ((hunion e₀).mpr (Or.inl rfl))]
               · rw [lsfNetwork_cap_source_edge_of_mem P Cset Δ ((hunion e₁).mpr (Or.inr rfl))]
             · exact Nat.zero_le _)
          | (rename_i e j
             split_ifs with h1
             · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
               · rw [lsfNetwork_cap_edge_part_of_mem P Cset Δ ((hunion e₀).mpr (Or.inl rfl))
                   (by
                     have h0 := P.assign_eq_of_mem_part he01
                     change (1 : Fin 2) ≠ P.assign e₀
                     rw [h0]; decide)
                   he₀_reach]
               · rw [lsfNetwork_cap_edge_part_of_mem P Cset Δ ((hunion e₁).mpr (Or.inr rfl))
                   (by
                     have h1' := P.assign_eq_of_mem_part hf11
                     change (0 : Fin 2) ≠ P.assign e₁
                     rw [h1']; decide)
                   ((P.reachable_iff).mpr
                     ⟨(mfWitness_partVerts0 _).mpr ⟨by decide, by decide⟩,
                      (mfWitness_partVerts0 _).mpr ⟨by decide, by decide⟩⟩)]
             · exact Nat.zero_le _)
          | (rw [lsfNetwork_cap_part_sink]
             rename_i j
             fin_cases j <;> simp [Δ])
      conserve := fun v hvs hvt ↦ by
        rw [lsfNetwork_s] at hvs
        rw [lsfNetwork_t] at hvt
        cases v with
        | source => exact absurd rfl hvs
        | sink => exact absurd rfl hvt
        | edge e =>
          have hsum_in : ∑ u : LSFVertex mfWitnessGraph 2,
              (if (u = .source ∧
                    ((LSFVertex.edge e : LSFVertex mfWitnessGraph 2) = .edge e₀ ∨
                      (LSFVertex.edge e : LSFVertex mfWitnessGraph 2) = .edge e₁)) ∨
                  (u = .edge e₀ ∧ (LSFVertex.edge e : LSFVertex mfWitnessGraph 2) = .part 1) ∨
                  (u = .edge e₁ ∧ (LSFVertex.edge e : LSFVertex mfWitnessGraph 2) = .part 0) ∨
                  (u = .part 0 ∧ (LSFVertex.edge e : LSFVertex mfWitnessGraph 2) = .sink) ∨
                  (u = .part 1 ∧ (LSFVertex.edge e : LSFVertex mfWitnessGraph 2) = .sink) then
                (1 : ℕ) else 0) =
              if e = e₀ ∨ e = e₁ then 1 else 0 := by
            rw [Finset.sum_eq_single LSFVertex.source]
            · simp
            · intro u _ hu; simp [hu]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hsum_out : ∑ w : LSFVertex mfWitnessGraph 2,
              (if ((LSFVertex.edge e : LSFVertex mfWitnessGraph 2) = .source ∧
                    (w = .edge e₀ ∨ w = .edge e₁)) ∨
                  ((LSFVertex.edge e : LSFVertex mfWitnessGraph 2) = .edge e₀ ∧ w = .part 1) ∨
                  ((LSFVertex.edge e : LSFVertex mfWitnessGraph 2) = .edge e₁ ∧ w = .part 0) ∨
                  ((LSFVertex.edge e : LSFVertex mfWitnessGraph 2) = .part 0 ∧ w = .sink) ∨
                  ((LSFVertex.edge e : LSFVertex mfWitnessGraph 2) = .part 1 ∧ w = .sink) then
                (1 : ℕ) else 0) =
              if e = e₀ ∨ e = e₁ then 1 else 0 := by
            by_cases h0 : e = e₀
            · subst h0
              rw [Finset.sum_eq_single (LSFVertex.part 1)]
              · simp
              · intro w _ hw; simp [hw, he₀_ne_e₁]
              · intro h; exact absurd (Finset.mem_univ _) h
            · by_cases h1 : e = e₁
              · subst h1
                rw [Finset.sum_eq_single (LSFVertex.part 0)]
                · simp [h0]
                · intro w _ hw; simp [hw, h0]
                · intro h; exact absurd (Finset.mem_univ _) h
              · simp [h0, h1]
          exact hsum_in.trans hsum_out.symm
        | part j =>
          have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
          rcases hj with rfl | rfl
          · let p0 : LSFVertex mfWitnessGraph 2 := .part 0
            have hsum_in : ∑ u : LSFVertex mfWitnessGraph 2,
                (if (u = .source ∧ (p0 = .edge e₀ ∨ p0 = .edge e₁)) ∨
                    (u = .edge e₀ ∧ p0 = .part 1) ∨
                    (u = .edge e₁ ∧ p0 = .part 0) ∨
                    (u = .part 0 ∧ p0 = .sink) ∨
                    (u = .part 1 ∧ p0 = .sink) then (1 : ℕ) else 0) = 1 := by
              rw [Finset.sum_eq_single (LSFVertex.edge e₁)]
              · simp [p0]
              · intro u _ hu; simp [p0, hu]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hsum_out : ∑ w : LSFVertex mfWitnessGraph 2,
                (if (p0 = .source ∧ (w = .edge e₀ ∨ w = .edge e₁)) ∨
                    (p0 = .edge e₀ ∧ w = .part 1) ∨
                    (p0 = .edge e₁ ∧ w = .part 0) ∨
                    (p0 = .part 0 ∧ w = .sink) ∨
                    (p0 = .part 1 ∧ w = .sink) then (1 : ℕ) else 0) = 1 := by
              rw [Finset.sum_eq_single LSFVertex.sink]
              · simp [p0]
              · intro w _ hw; simp [p0, hw]
              · intro h; exact absurd (Finset.mem_univ _) h
            exact hsum_in.trans hsum_out.symm
          · let p1 : LSFVertex mfWitnessGraph 2 := .part 1
            have hsum_in : ∑ u : LSFVertex mfWitnessGraph 2,
                (if (u = .source ∧ (p1 = .edge e₀ ∨ p1 = .edge e₁)) ∨
                    (u = .edge e₀ ∧ p1 = .part 1) ∨
                    (u = .edge e₁ ∧ p1 = .part 0) ∨
                    (u = .part 0 ∧ p1 = .sink) ∨
                    (u = .part 1 ∧ p1 = .sink) then (1 : ℕ) else 0) = 1 := by
              rw [Finset.sum_eq_single (LSFVertex.edge e₀)]
              · simp [p1]
              · intro u _ hu; simp [p1, hu]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hsum_out : ∑ w : LSFVertex mfWitnessGraph 2,
                (if (p1 = .source ∧ (w = .edge e₀ ∨ w = .edge e₁)) ∨
                    (p1 = .edge e₀ ∧ w = .part 1) ∨
                    (p1 = .edge e₁ ∧ w = .part 0) ∨
                    (p1 = .part 0 ∧ w = .sink) ∨
                    (p1 = .part 1 ∧ w = .sink) then (1 : ℕ) else 0) = 1 := by
              rw [Finset.sum_eq_single LSFVertex.sink]
              · simp [p1]
              · intro w _ hw; simp [p1, hw]
              · intro h; exact absurd (Finset.mem_univ _) h
            exact hsum_in.trans hsum_out.symm }
  have hfwit_val : f_wit.value = 2 := by
    unfold Network.Flow.value Network.Flow.netOut
    simp only [lsfNetwork_s]
    have hout : ∑ v : LSFVertex mfWitnessGraph 2, f_wit .source v = 2 := by
      have hsub : (Finset.univ : Finset (LSFVertex mfWitnessGraph 2)) =
          {LSFVertex.edge e₀, LSFVertex.edge e₁} ∪
            (Finset.univ \ {LSFVertex.edge e₀, LSFVertex.edge e₁}) :=
        (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
      rw [hsub, Finset.sum_union disjoint_sdiff_self_right,
        Finset.sum_pair (fun h ↦ he₀_ne_e₁ (by injection h))]
      have hrest : ∑ v ∈ Finset.univ \ {LSFVertex.edge e₀, LSFVertex.edge e₁},
          f_wit .source v = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hnot : v ≠ .edge e₀ ∧ v ≠ .edge e₁ := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hv
          exact hv
        change (if _ then 1 else 0) = 0
        simp [hnot.1, hnot.2]
      rw [hrest, add_zero]
      have h0 : f_wit .source (.edge e₀) = 1 := by change (if _ then 1 else 0) = 1; simp
      have h1 : f_wit .source (.edge e₁) = 1 := by change (if _ then 1 else 0) = 1; simp
      rw [h0, h1]
    have hin : ∑ v : LSFVertex mfWitnessGraph 2, f_wit v .source = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      change (if _ then 1 else 0) = 0
      simp
    rw [← Nat.cast_sum, ← Nat.cast_sum, hout, hin]
    norm_num
  have hf_max : f.IsMaxFlow := lsfEdmondsKarpFlow_isMaxFlow P Cset Δ
  have hf_val_ge : (2 : ℤ) ≤ f.value := by
    rw [← hfwit_val]
    exact hf_max f_wit
  have hf_sat : f .source (.edge e₀) = 1 ∧ f .source (.edge e₁) = 1 := by
    have hout_eq : ∑ v : LSFVertex mfWitnessGraph 2, f .source v =
        f .source (.edge e₀) + f .source (.edge e₁) := by
      have hsub : (Finset.univ : Finset (LSFVertex mfWitnessGraph 2)) =
          {LSFVertex.edge e₀, LSFVertex.edge e₁} ∪
            (Finset.univ \ {LSFVertex.edge e₀, LSFVertex.edge e₁}) :=
        (Finset.union_sdiff_of_subset (Finset.subset_univ _)).symm
      rw [hsub, Finset.sum_union disjoint_sdiff_self_right,
        Finset.sum_pair (fun h ↦ he₀_ne_e₁ (by injection h))]
      have hrest : ∑ v ∈ Finset.univ \ {LSFVertex.edge e₀, LSFVertex.edge e₁},
          f .source v = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hnot : v ≠ .edge e₀ ∧ v ≠ .edge e₁ := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hv
          exact hv
        have hcap0 : (lsfNetwork P Cset Δ).cap .source v = 0 := by
          cases v with
          | source => exact lsfNetwork_cap_source_not_edge_zero P Cset Δ fun _ ↦ by rintro ⟨⟩
          | sink => exact lsfNetwork_cap_source_not_edge_zero P Cset Δ fun _ ↦ by rintro ⟨⟩
          | part _ => exact lsfNetwork_cap_source_not_edge_zero P Cset Δ fun _ ↦ by rintro ⟨⟩
          | edge e =>
            have hne : ¬ (e = e₀ ∨ e = e₁) := by
              rintro (rfl | rfl)
              · exact hnot.1 rfl
              · exact hnot.2 rfl
            have hnm : (e : Sym2 (Fin 2 × Fin 4)) ∉ unionAdjEdges P Cset :=
              fun hm ↦ hne ((hunion e).mp hm)
            exact lsfNetwork_cap_source_edge_of_notMem P Cset Δ hnm
        exact Nat.eq_zero_of_le_zero ((f.le_cap .source v).trans_eq hcap0)
      rw [hrest, add_zero]
    have hle0 : f .source (.edge e₀) ≤ 1 := by
      have hcap := f.le_cap .source (.edge e₀)
      have : (lsfNetwork P Cset Δ).cap .source (.edge e₀) = 1 :=
        lsfNetwork_cap_source_edge_of_mem P Cset Δ ((hunion e₀).mpr (Or.inl rfl))
      omega
    have hle1 : f .source (.edge e₁) ≤ 1 := by
      have hcap := f.le_cap .source (.edge e₁)
      have : (lsfNetwork P Cset Δ).cap .source (.edge e₁) = 1 :=
        lsfNetwork_cap_source_edge_of_mem P Cset Δ ((hunion e₁).mpr (Or.inr rfl))
      omega
    have hval_le : f.value ≤ ((f .source (.edge e₀) + f .source (.edge e₁) : ℕ) : ℤ) := by
      unfold Network.Flow.value Network.Flow.netOut
      rw [lsfNetwork_s, ← Nat.cast_sum, ← Nat.cast_sum, hout_eq]
      omega
    omega
  have hacc : acceptedBlocks f = Cset := by
    ext B
    rw [mem_acceptedBlocks_iff, blockFlowIndicator_iff]
    constructor
    · exact And.left
    · intro hB
      refine ⟨hB, fun e he ↦ ?_⟩
      rcases Finset.mem_cons.mp hB with rfl | hB
      · rw [(hA0 e).mp he]; exact hf_sat.1
      · rw [Finset.mem_singleton.mp hB] at he
        rw [(hA1 e).mp he]; exact hf_sat.2
  have hslack : ∀ i : Fin 2,
      reservedEdgeCount P Cset dest i + Δ i ≤
        EdgePartition.balanceThreshold mfWitnessGraph 2 ((3 : ℝ) / 2) := by
    intro i
    rw [mfWitness_threshold_32, reservedEdgeCount_eq, mfWitness_part_card i]
    match i with
    | ⟨0, _⟩ =>
      have hfil : Cset.filter (fun B ↦ dest B = 0) = {B₁} := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_cons, Finset.mem_singleton, Cset, dest, B₀, B₁]
        constructor
        · rintro ⟨rfl | rfl, h⟩ <;> simp at h ⊢
        · rintro rfl; simp
      change 4 + ∑ B ∈ Cset.filter (fun B ↦ dest B = 0), _ + Δ 0 ≤ 6
      rw [hfil, Finset.sum_singleton]
      have hcard1 : (EdgePartition.subgraphEdgesFinset B₁.subgraph).card = 1 := by
        have hset : EdgePartition.subgraphEdgesFinset B₁.subgraph =
            {⟨s((1, 0), (1, 1)), (mfWitnessGraph.mem_edgeSet).mpr
              (by simp [mfWitnessGraph, mfWitnessAdj])⟩} := by
          ext ⟨e, heG⟩
          simp only [EdgePartition.mem_subgraphEdgesFinset, Finset.mem_singleton,
            Subtype.mk.injEq]
          rcases e with ⟨a, b⟩
          simp only [Subgraph.mem_edgeSet, B₁, mfWitnessSub1, Sym2.eq_iff]
        rw [hset, Finset.card_singleton]
      rw [hcard1]; simp [Δ]
    | ⟨1, _⟩ =>
      have hfil : Cset.filter (fun B ↦ dest B = 1) = {B₀} := by
        ext B
        simp only [Finset.mem_filter, Finset.mem_cons, Finset.mem_singleton, Cset, dest, B₀, B₁]
        constructor
        · rintro ⟨rfl | rfl, h⟩ <;> simp at h ⊢
        · rintro rfl; simp
      change 4 + ∑ B ∈ Cset.filter (fun B ↦ dest B = 1), _ + Δ 1 ≤ 6
      rw [hfil, Finset.sum_singleton]
      have hcard0 : (EdgePartition.subgraphEdgesFinset B₀.subgraph).card = 1 := by
        have hset : EdgePartition.subgraphEdgesFinset B₀.subgraph =
            {⟨s((0, 0), (0, 1)), (mfWitnessGraph.mem_edgeSet).mpr
              (by simp [mfWitnessGraph, mfWitnessAdj])⟩} := by
          ext ⟨e, heG⟩
          simp only [EdgePartition.mem_subgraphEdgesFinset, Finset.mem_singleton,
            Subtype.mk.injEq]
          rcases e with ⟨a, b⟩
          simp only [Subgraph.mem_edgeSet, B₀, mfWitnessSub0, Sym2.eq_iff]
        rw [hset, Finset.card_singleton]
      rw [hcard0]; simp [Δ]
  have hdest_ne : ∀ B ∈ Cset, dest B ≠ B.partIdx := by
    intro B hB
    rcases Finset.mem_cons.mp hB with rfl | hB
    · simp [dest, B₀]
    · rw [Finset.mem_singleton.mp hB]; simp [dest, B₁]
  have hmf_bal : (mfAdjust f dest).IsAlphaBalanced ((3 : ℝ) / 2) :=
    mfAdjust_isAlphaBalanced f dest hslack
  have hmf_dec := mfAdjust_rf_decrease hind f dest hdest_ne
  have hgain_ge : 2 ≤ ∑ B ∈ acceptedBlocks f,
      (EdgePartition.subgraphVertsFinset B.subgraph ∩ P.partVertsFinset (dest B)).card := by
    rw [hacc]
    dsimp only [Cset]
    rw [Finset.sum_cons, Finset.sum_singleton]
    have hg0 : 1 ≤ (EdgePartition.subgraphVertsFinset B₀.subgraph ∩
        P.partVertsFinset (dest B₀)).card := Finset.card_pos.mpr ⟨(0, 1), Finset.mem_inter.mpr
      ⟨(EdgePartition.mem_subgraphVertsFinset).mpr (Or.inr rfl),
       (P.mem_partVertsFinset).mpr ((mfWitness_partVerts1 _).mpr ⟨by decide, by decide⟩)⟩⟩
    have hg1 : 1 ≤ (EdgePartition.subgraphVertsFinset B₁.subgraph ∩
        P.partVertsFinset (dest B₁)).card := Finset.card_pos.mpr ⟨(1, 1), Finset.mem_inter.mpr
      ⟨(EdgePartition.mem_subgraphVertsFinset).mpr (Or.inr rfl),
       (P.mem_partVertsFinset).mpr ((mfWitness_partVerts0 _).mpr ⟨by decide, by decide⟩)⟩⟩
    omega
  have hmf_quarter : (mfAdjust f dest).replicationFactor + (1 : ℝ) / 4 ≤ P.replicationFactor := by
    have hcardV : (Fintype.card (Fin 2 × Fin 4) : ℝ) = 8 := by norm_num
    have hgainR : (2 : ℝ) ≤ ((∑ B ∈ acceptedBlocks f,
        (EdgePartition.subgraphVertsFinset B.subgraph ∩
          P.partVertsFinset (dest B)).card : ℕ) : ℝ) := by exact_mod_cast hgain_ge
    rw [hcardV] at hmf_dec
    linarith
  exact ⟨⟨hbal, hrf_init⟩, ⟨mfWitness_isBlock_subD0, hlem_disj⟩,
    ⟨mfWitness_isBlock_sub0, hlem_reach⟩, hRA,
    ⟨lsG_isAlphaBalanced hbal, lsG_rf_le P ((3 : ℝ) / 2)⟩, ⟨hCset_card, hind⟩,
    ⟨hf_max, hacc, hmf_bal, hmf_quarter, by linarith⟩,
    ⟨lsF_isAlphaBalanced 2 hbal, lsF_rf_le 2 hbal⟩⟩

end SymmetricWitness

section ApproximationWitnesses

/-- Concrete instantiation of Lemma 6.1 (`d_average_approxRatio`) and Tightness Construction 1
(`disjointCliques_tight_d_average`) at `p = 3, k = 3` (Figure 2, `main.tex:546`): three disjoint
triangles with `1`-balanced partition having no adjustable edges, `OPT = 1`, and exact
`RF = 2 = d̃` (disproving the typo `(p - 1) / 2 = 1` at `main.tex:545`). -/
theorem witness_lemma61_and_tight_cliques :
    let G := disjointCliques 3
    ∃ P : EdgePartition G 3,
      P.IsAlphaBalanced 1 ∧
      (∀ e ∈ G.edgeSet, ¬ P.IsAdjustable e) ∧
      EdgePartition.optimalRF G 3 1 = 1 ∧
      EdgePartition.averageDegree G = 2 ∧
      P.replicationFactor = 2 ∧
      P.replicationFactor / EdgePartition.optimalRF G 3 1 = 2 ∧
      P.replicationFactor / EdgePartition.optimalRF G 3 1 ≤
        min (3 : ℝ) (EdgePartition.averageDegree G) := by
  intro G
  obtain ⟨hiso, hdeg, hopt, P, hbal, hno, _, hrf, hrat⟩ :=
    disjointCliques_tight_d_average (p := 3) (by omega)
  have hdeg2 : EdgePartition.averageDegree G = 2 := by
    rw [show EdgePartition.averageDegree G = ((3 : ℕ) : ℝ) - 1 from hdeg]
    norm_num
  have hrf2 : P.replicationFactor = 2 := hrf.trans hdeg2
  have hrat2 : P.replicationFactor / EdgePartition.optimalRF G 3 1 = 2 := hrat.trans hdeg2
  refine ⟨P, hbal, hno, hopt, hdeg2, hrf2, hrat2, ?_⟩
  exact P.d_average_approxRatio hbal hiso

/-- The 4-vertex star graph `K_{1,3}` on `Fin 4` centered at vertex `0`. -/
@[expose] def star3Graph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩

instance : DecidableRel star3Graph.Adj := fun _ _ ↦ inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

/-- Balanced 3-part partition of `K_{1,3}` sending `{0,1} ↦ 0`, `{0,2} ↦ 1`, `{0,3} ↦ 2`. -/
def star3Part : EdgePartition star3Graph 3 :=
  ⟨fun e ↦
    if e.1 = s(0, 1) then 0 else if e.1 = s(0, 2) then 1 else 2⟩

/-- Concrete instantiation of Lemma 6.2 (`noAE_approxRatio`, `noAE_approxRatio_indepNum`, and
`card_eq_indepNum_of_isMaxIndepSet`) on the 4-vertex star `K_{1,3}` with `k = 3`, witnessing:
* no isolated vertices and no adjustable edges,
* nonempty high-degree set `V_t = {0}` and nonempty maximum independent set `I_t = {0}` in `G[V_t]`
  with `|I_t| = α(G[V_t]) = 1`,
* strict improvement of the Lemma 6.2 factor over `k`: `t * (|I_t| / |V| + 1) = 5/2 < 3 = k`,
* both `noAE_approxRatio` and `noAE_approxRatio_indepNum` apply with non-vacuous hypotheses. -/
theorem witness_lemma62_star :
    let t : ℝ := ((3 : ℕ) + 1) / 2
    let Vt : Set (Fin 4) := EdgePartition.highDegVerts star3Graph 3
    let It : Finset (Fin 4) := {0}
    star3Part.IsAlphaBalanced 1 ∧
    (∀ e ∈ star3Graph.edgeSet, ¬ star3Part.IsAdjustable e) ∧
    Vt = {0} ∧
    It.Nonempty ∧
    star3Graph.IsIndepSet (It : Set (Fin 4)) ∧
    It.card = (star3Graph.induce Vt).indepNum ∧
    t * ((It.card : ℝ) / (Fintype.card (Fin 4) : ℝ) + 1) = 5 / 2 ∧
    t * ((It.card : ℝ) / (Fintype.card (Fin 4) : ℝ) + 1) < 3 ∧
    star3Part.replicationFactor / EdgePartition.optimalRF star3Graph 3 1 ≤
      min (EdgePartition.averageDegree star3Graph)
        (t * ((It.card : ℝ) / (Fintype.card (Fin 4) : ℝ) + 1)) := by
  intro t Vt It
  have hiso : ∀ v : Fin 4, ∃ w, star3Graph.Adj v w := by
    intro v
    fin_cases v
    · exact ⟨1, Or.inl ⟨rfl, by decide⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, by decide⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, by decide⟩⟩
    · exact ⟨0, Or.inr ⟨rfl, by decide⟩⟩
  have hedge : star3Graph.edgeFinset.card = 3 := by decide
  have hpart : ∀ i : Fin 3, (star3Part.partFinset i).card = 1 := by
    have hset : ∀ i : Fin 3, star3Part.partFinset i =
        if i = 0 then {s((0 : Fin 4), 1)}
        else if i = 1 then {s((0 : Fin 4), 2)}
        else {s((0 : Fin 4), 3)} := by
      intro i
      ext e
      rw [EdgePartition.mem_partFinset, EdgePartition.mem_part_iff]
      rcases e with ⟨a, b⟩
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [star3Graph, star3Part]
    intro i
    fin_cases i <;> rw [hset] <;> decide
  have hbal : star3Part.IsAlphaBalanced 1 := by
    rw [EdgePartition.isAlphaBalanced_iff]
    intro i
    rw [hpart i, EdgePartition.balanceThreshold_eq_ceil, hedge]
    have h1 : (1 : ℝ) * (3 : ℕ) / (3 : ℕ) = (1 : ℕ) := by norm_num
    rw [h1, Nat.ceil_natCast]
  have hno : ∀ e ∈ star3Graph.edgeSet, ¬ star3Part.IsAdjustable e := by
    rintro ⟨a, b⟩ he hadj
    have he' : s(a, b) ∈ star3Graph.edgeSet := he
    have hmem : s(a, b) ∈ star3Part.part (star3Part.assign ⟨s(a, b), he'⟩) :=
      (star3Part.mem_part_iff).mpr ⟨he', rfl⟩
    obtain ⟨j, hjne, hreach⟩ := (star3Part.isAdjustable_iff hmem).mp hadj
    obtain ⟨haV, hbV⟩ := (star3Part.reachable_iff).mp hreach
    have hparts_eq : ∀ u : Fin 4, u ≠ 0 → ∀ l : Fin 3, u ∈ star3Part.partVerts l →
        (u = 1 ∧ l = 0) ∨ (u = 2 ∧ l = 1) ∨ (u = 3 ∧ l = 2) := by
      intro u hu l hl
      obtain ⟨e', he', hue'⟩ := (star3Part.mem_partVerts_iff).mp hl
      obtain ⟨he'G, he'a⟩ := (star3Part.mem_part_iff).mp he'
      rcases e' with ⟨x, y⟩
      rw [SimpleGraph.mem_edgeSet] at he'G
      rw [Sym2.mem_iff] at hue'
      fin_cases u <;> fin_cases l <;> fin_cases x <;> fin_cases y <;>
        simp [star3Graph, star3Part] at hu he'G he'a hue' ⊢
    rw [SimpleGraph.mem_edgeSet] at he
    have hcase : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
        (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 0) := by
      fin_cases a <;> fin_cases b <;> simp [star3Graph] at he ⊢
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := hparts_eq 1 (by decide) j hbV
      have h0 : star3Part.assign ⟨s(0, 1), he'⟩ = 0 := by simp [star3Part]
      rw [h0] at hjne
      rcases h1 with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hjne rfl
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · have h2 := hparts_eq 2 (by decide) j hbV
      have h1 : star3Part.assign ⟨s(0, 2), he'⟩ = 1 := by simp [star3Part]
      rw [h1] at hjne
      rcases h2 with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
      · exact absurd h (by decide)
      · exact hjne rfl
      · exact absurd h (by decide)
    · have h3 := hparts_eq 3 (by decide) j hbV
      have h2 : star3Part.assign ⟨s(0, 3), he'⟩ = 2 := by simp [star3Part]
      rw [h2] at hjne
      rcases h3 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact hjne rfl
    · have h1 := hparts_eq 1 (by decide) j haV
      have h0 : star3Part.assign ⟨s(1, 0), he'⟩ = 0 := by simp [star3Part, Sym2.eq_swap]
      rw [h0] at hjne
      rcases h1 with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hjne rfl
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · have h2 := hparts_eq 2 (by decide) j haV
      have h1 : star3Part.assign ⟨s(2, 0), he'⟩ = 1 := by simp [star3Part, Sym2.eq_swap]
      rw [h1] at hjne
      rcases h2 with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
      · exact absurd h (by decide)
      · exact hjne rfl
      · exact absurd h (by decide)
    · have h3 := hparts_eq 3 (by decide) j haV
      have h2 : star3Part.assign ⟨s(3, 0), he'⟩ = 2 := by simp [star3Part, Sym2.eq_swap]
      rw [h2] at hjne
      rcases h3 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact hjne rfl
  have hVt : Vt = {0} := by
    ext v
    rw [EdgePartition.mem_highDegVerts_iff, Set.mem_singleton_iff]
    have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by fin_cases v <;> simp
    rcases hv with rfl | rfl | rfl | rfl
    · have hd : star3Graph.degree (0 : Fin 4) = 3 := by decide
      rw [hd]; norm_num
    · have hd : star3Graph.degree (1 : Fin 4) = 1 := by decide
      rw [hd]; norm_num
    · have hd : star3Graph.degree (2 : Fin 4) = 1 := by decide
      rw [hd]; norm_num
    · have hd : star3Graph.degree (3 : Fin 4) = 1 := by decide
      rw [hd]; norm_num
  have hIt_ne : It.Nonempty := Finset.singleton_nonempty 0
  have hIt_sub : (It : Set (Fin 4)) ⊆ Vt := by
    rw [hVt]; simp [It]
  have hIt_ind : star3Graph.IsIndepSet (It : Set (Fin 4)) := by
    intro u hu v hv hne
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
    exact absurd (hu.trans hv.symm) hne
  have hIt_max : ∀ S : Finset (Fin 4), (S : Set (Fin 4)) ⊆ Vt →
      star3Graph.IsIndepSet (S : Set (Fin 4)) → S.card ≤ It.card := by
    intro S hS _
    have hsub : S ⊆ {0} := by
      intro x hx
      have hx' : x ∈ Vt := hS hx
      rw [hVt, Set.mem_singleton_iff] at hx'
      exact Finset.mem_singleton.mpr hx'
    exact Finset.card_le_card hsub
  have hIt_indepNum : It.card = (star3Graph.induce Vt).indepNum :=
    EdgePartition.card_eq_indepNum_of_isMaxIndepSet star3Graph 3 It hIt_sub hIt_ind hIt_max
  have hval : t * ((It.card : ℝ) / (Fintype.card (Fin 4) : ℝ) + 1) = 5 / 2 := by
    dsimp [t, It]
    norm_num
  have hratio := star3Part.noAE_approxRatio hbal hiso hno It hIt_max
  exact ⟨hbal, hno, hVt, hIt_ne, hIt_ind, hIt_indepNum, hval, by linarith, hratio⟩

/-- Concrete instantiation of Tightness Construction 2 (`disjointCompleteBipartite_tight_k`) at
`k = 2` (Figure 3, `main.tex:573`): two disjoint copies of `K_{4,2}` with a `1`-balanced partition
having no adjustable edges, `OPT = 1`, and exact `RF = 5/3`. -/
theorem witness_tight_completeBipartite :
    let G := disjointCompleteBipartite 2
    ∃ P : EdgePartition G 2,
      P.IsAlphaBalanced 1 ∧
      (∀ e ∈ G.edgeSet, ¬ P.IsAdjustable e) ∧
      EdgePartition.optimalRF G 2 1 = 1 ∧
      P.replicationFactor = 5 / 3 ∧
      P.replicationFactor / EdgePartition.optimalRF G 2 1 = 5 / 3 := by
  intro G
  obtain ⟨_, hopt, P, hbal, hno, _, _, hrf, hrat, _⟩ :=
    disjointCompleteBipartite_tight_k (k := 2) (by omega)
  have h53 : (((2 : ℕ) : ℝ) ^ 2 + 1) / ((2 : ℕ) + 1) = 5 / 3 := by norm_num
  rw [h53] at hrf hrat
  exact ⟨P, hbal, hno, hopt, hrf, hrat⟩

end ApproximationWitnesses

end Papers.arxiv_2012_09451

end
