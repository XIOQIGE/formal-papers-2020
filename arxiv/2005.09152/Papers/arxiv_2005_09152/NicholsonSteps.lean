module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anqi Dong, Amirhossein Taghvaei, Tryphon T.
   Georgiou, "Lasso formulation of the shortest path problem", arXiv:2005.09152v1 (2020-05-18),
   https://arxiv.org/abs/2005.09152. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_09152.NicholsonGraph

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nicholson's 9-Vertex Graph: LARS Steps 1–3 (Section 4.3, Figure 1)

This module formalizes the intermediate pre-connection LARS breakpoints `λ₂ = 1/3`, `λ₃ = 1/5`,
and `λ₄ = 7/47` (where the `s`- and `t`-trees connect along edge `(2, 5)`) on Nicholson's 9-vertex
graph from Dong, Taghvaei, and Georgiou (*Lasso formulation of the shortest path problem*,
`arXiv:2005.09152v1`, Section 4.3 and Figure 1), proved under standard Lean axioms.

## Source correspondence

* Section 4.3 and Figure 1(b)–(d) (`main-ArXiv.tex:142-244`, `903-908`):
  `nicholson_larsNextBreak_step1`, `nicholson_larsNextBreak_step2`, and
  `nicholson_larsNextBreak_step3`.
-/

public section

namespace Papers.arxiv_2005_09152

open Matrix SimpleGraph

section NicholsonSteps

private lemma nTwo_ts_omega {Ts Tt : Finset (Fin 9)} {As At A : Finset nicholsonGraph.edgeSet}
    (hs : IsShortestPathTree nicholsonGraph nicholsonWeight 0 Ts As)
    (ht : IsShortestPathTree nicholsonGraph nicholsonWeight 8 Tt At)
    (hdisj : Disjoint Ts Tt) (hA : A = As ∪ At) (lamPrev : WithTop ℝ)
    (e : nicholsonGraph.edgeSet) {u v : Fin 9} (he : e.1 = s(u, v))
    (hu : u ∈ Ts) (hvs : v ∉ Ts) (hvt : v ∉ Tt) {sumS b : ℝ}
    (hsumS : ∑ x ∈ Ts, nicholsonGraph.weightedDist nicholsonWeight 0 x = sumS)
    (h1 : let c := 1 / ((Ts.card : ℝ) *
        (nicholsonGraph.weightedDist nicholsonWeight 0 u + nicholsonWeight u v) - sumS)
      (if 0 < c ∧ (c : WithTop ℝ) < lamPrev then c else 0) ≤ b)
    (h2 : let c := 1 / ((Ts.card : ℝ) *
        (nicholsonGraph.weightedDist nicholsonWeight 0 u - nicholsonWeight u v) - sumS)
      (if 0 < c ∧ (c : WithTop ℝ) < lamPrev then c else 0) ≤ b) :
    larsJoinTime nicholsonOrientation nicholsonWeight 0 8 A
      (twoTreesSign nicholsonOrientation Ts Tt As At A hs.isTree ht.isTree 0 8
        hs.root_mem ht.root_mem) lamPrev e ≤ b := by
  have c1 := twoTrees_larsJoinCandidate_ts_omega nicholsonOrientation nicholsonWeight_isPos Ts Tt
    hdisj As At A hA (hs.src_dst_mem _) (ht.src_dst_mem _) hs.isTree ht.isTree 0 8
    hs.root_mem ht.root_mem e he hu hvs hvt
  have c2 := twoTrees_larsJoinCandidate_ts_omega_neg nicholsonOrientation nicholsonWeight_isPos
    Ts Tt hdisj As At A hA (hs.src_dst_mem _) (ht.src_dst_mem _) hs.isTree ht.isTree 0 8
    hs.root_mem ht.root_mem e he hu hvs hvt
  dsimp only at c1 c2
  rw [treeDist_eq_wDist hs u hu, Finset.sum_congr rfl fun x hx ↦ treeDist_eq_wDist hs x hx, hsumS,
    edgeWeight_eq_of_eq_mk nicholsonOrientation nicholsonWeight_symm he] at c1 c2
  rw [larsJoinTime_eq_of_cand_pair nicholsonOrientation nicholsonWeight 0 8 A _ _ e
    (by split_ifs <;> simp) c1 c2]
  exact max_le h1 h2

private lemma nTwo_tt_omega {Ts Tt : Finset (Fin 9)} {As At A : Finset nicholsonGraph.edgeSet}
    (hs : IsShortestPathTree nicholsonGraph nicholsonWeight 0 Ts As)
    (ht : IsShortestPathTree nicholsonGraph nicholsonWeight 8 Tt At)
    (hdisj : Disjoint Ts Tt) (hA : A = As ∪ At) (lamPrev : WithTop ℝ)
    (e : nicholsonGraph.edgeSet) {u v : Fin 9} (he : e.1 = s(u, v))
    (hu : u ∈ Tt) (hvs : v ∉ Ts) (hvt : v ∉ Tt) {sumT b : ℝ}
    (hsumT : ∑ x ∈ Tt, nicholsonGraph.weightedDist nicholsonWeight 8 x = sumT)
    (h1 : let c := 1 / ((Tt.card : ℝ) *
        (nicholsonGraph.weightedDist nicholsonWeight 8 u + nicholsonWeight u v) - sumT)
      (if 0 < c ∧ (c : WithTop ℝ) < lamPrev then c else 0) ≤ b)
    (h2 : let c := 1 / ((Tt.card : ℝ) *
        (nicholsonGraph.weightedDist nicholsonWeight 8 u - nicholsonWeight u v) - sumT)
      (if 0 < c ∧ (c : WithTop ℝ) < lamPrev then c else 0) ≤ b) :
    larsJoinTime nicholsonOrientation nicholsonWeight 0 8 A
      (twoTreesSign nicholsonOrientation Ts Tt As At A hs.isTree ht.isTree 0 8
        hs.root_mem ht.root_mem) lamPrev e ≤ b := by
  have c1 := twoTrees_larsJoinCandidate_tt_omega nicholsonOrientation nicholsonWeight_isPos Ts Tt
    hdisj As At A hA (hs.src_dst_mem _) (ht.src_dst_mem _) hs.isTree ht.isTree 0 8
    hs.root_mem ht.root_mem e he hu hvs hvt
  have c2 := twoTrees_larsJoinCandidate_tt_omega_neg nicholsonOrientation nicholsonWeight_isPos
    Ts Tt hdisj As At A hA (hs.src_dst_mem _) (ht.src_dst_mem _) hs.isTree ht.isTree 0 8
    hs.root_mem ht.root_mem e he hu hvs hvt
  dsimp only at c1 c2
  rw [treeDist_eq_wDist ht u hu, Finset.sum_congr rfl fun x hx ↦ treeDist_eq_wDist ht x hx, hsumT,
    edgeWeight_eq_of_eq_mk nicholsonOrientation nicholsonWeight_symm he] at c1 c2
  rw [larsJoinTime_eq_of_cand_pair nicholsonOrientation nicholsonWeight 0 8 A _ _ e
    (by split_ifs <;> simp) c1 c2]
  exact max_le h1 h2

private lemma nTwo_ts_tt {Ts Tt : Finset (Fin 9)} {As At A : Finset nicholsonGraph.edgeSet}
    (hs : IsShortestPathTree nicholsonGraph nicholsonWeight 0 Ts As)
    (ht : IsShortestPathTree nicholsonGraph nicholsonWeight 8 Tt At)
    (hdisj : Disjoint Ts Tt) (hA : A = As ∪ At) (lamPrev : WithTop ℝ)
    (e : nicholsonGraph.edgeSet) {u v : Fin 9} (he : e.1 = s(u, v))
    (hu : u ∈ Ts) (hv : v ∈ Tt) {sumS sumT b : ℝ}
    (hsumS : ∑ x ∈ Ts, nicholsonGraph.weightedDist nicholsonWeight 0 x = sumS)
    (hsumT : ∑ x ∈ Tt, nicholsonGraph.weightedDist nicholsonWeight 8 x = sumT)
    (h1 : let c := ((Ts.card : ℝ) + (Tt.card : ℝ)) / ((Ts.card : ℝ) * (Tt.card : ℝ) *
          (nicholsonGraph.weightedDist nicholsonWeight 0 u + nicholsonWeight u v +
            nicholsonGraph.weightedDist nicholsonWeight 8 v) -
        (Tt.card : ℝ) * sumS - (Ts.card : ℝ) * sumT)
      (if 0 < c ∧ (c : WithTop ℝ) < lamPrev then c else 0) ≤ b)
    (h2 : let c := ((Ts.card : ℝ) + (Tt.card : ℝ)) / ((Ts.card : ℝ) * (Tt.card : ℝ) *
          (nicholsonGraph.weightedDist nicholsonWeight 0 u - nicholsonWeight u v +
            nicholsonGraph.weightedDist nicholsonWeight 8 v) -
        (Tt.card : ℝ) * sumS - (Ts.card : ℝ) * sumT)
      (if 0 < c ∧ (c : WithTop ℝ) < lamPrev then c else 0) ≤ b) :
    larsJoinTime nicholsonOrientation nicholsonWeight 0 8 A
      (twoTreesSign nicholsonOrientation Ts Tt As At A hs.isTree ht.isTree 0 8
        hs.root_mem ht.root_mem) lamPrev e ≤ b := by
  have c1 := twoTrees_larsJoinCandidate_ts_tt nicholsonOrientation nicholsonWeight_isPos Ts Tt
    hdisj As At A hA (hs.src_dst_mem _) (ht.src_dst_mem _) hs.isTree ht.isTree 0 8
    hs.root_mem ht.root_mem e he hu hv
  have c2 := twoTrees_larsJoinCandidate_ts_tt_neg nicholsonOrientation nicholsonWeight_isPos Ts Tt
    hdisj As At A hA (hs.src_dst_mem _) (ht.src_dst_mem _) hs.isTree ht.isTree 0 8
    hs.root_mem ht.root_mem e he hu hv
  dsimp only at c1 c2
  rw [treeDist_eq_wDist hs u hu, treeDist_eq_wDist ht v hv,
    Finset.sum_congr rfl fun x hx ↦ treeDist_eq_wDist hs x hx, hsumS,
    Finset.sum_congr rfl fun x hx ↦ treeDist_eq_wDist ht x hx, hsumT,
    edgeWeight_eq_of_eq_mk nicholsonOrientation nicholsonWeight_symm he] at c1 c2
  rw [larsJoinTime_eq_of_cand_pair nicholsonOrientation nicholsonWeight 0 8 A _ _ e
    (by split_ifs <;> simp) c1 c2]
  exact max_le h1 h2

private lemma nTwo_join_zero_oo {Ts Tt : Finset (Fin 9)} {As At A : Finset nicholsonGraph.edgeSet}
    (hs : IsShortestPathTree nicholsonGraph nicholsonWeight 0 Ts As)
    (ht : IsShortestPathTree nicholsonGraph nicholsonWeight 8 Tt At)
    (hdisj : Disjoint Ts Tt) (hA : A = As ∪ At) (lamPrev : WithTop ℝ)
    (e : nicholsonGraph.edgeSet) (h1 : nicholsonOrientation.src e ∉ Ts)
    (h2 : nicholsonOrientation.src e ∉ Tt) (h3 : nicholsonOrientation.dst e ∉ Ts)
    (h4 : nicholsonOrientation.dst e ∉ Tt) :
    larsJoinTime nicholsonOrientation nicholsonWeight 0 8 A
      (twoTreesSign nicholsonOrientation Ts Tt As At A hs.isTree ht.isTree 0 8
        hs.root_mem ht.root_mem) lamPrev e = 0 := by
  have c := twoTrees_larsJoinCandidate_omega_omega nicholsonOrientation nicholsonWeight_isPos
    Ts Tt hdisj As At A hA (hs.src_dst_mem _) (ht.src_dst_mem _) hs.isTree ht.isTree 0 8
    hs.root_mem ht.root_mem e h1 h2 h3 h4
  rw [larsJoinTime_def, c 1, c (-1)]; simp

private lemma nTwo_join_zero_ss {Ts Tt : Finset (Fin 9)} {As At A : Finset nicholsonGraph.edgeSet}
    (hs : IsShortestPathTree nicholsonGraph nicholsonWeight 0 Ts As)
    (ht : IsShortestPathTree nicholsonGraph nicholsonWeight 8 Tt At)
    (hdisj : Disjoint Ts Tt) (hA : A = As ∪ At) (lamPrev : WithTop ℝ)
    (e : nicholsonGraph.edgeSet) (h1 : nicholsonOrientation.src e ∈ Ts)
    (h2 : nicholsonOrientation.dst e ∈ Ts) :
    larsJoinTime nicholsonOrientation nicholsonWeight 0 8 A
      (twoTreesSign nicholsonOrientation Ts Tt As At A hs.isTree ht.isTree 0 8
        hs.root_mem ht.root_mem) lamPrev e = 0 := by
  have c := twoTrees_larsJoinCandidate_same_tree_s nicholsonOrientation nicholsonWeight_isPos
    Ts Tt hdisj As At A hA (hs.src_dst_mem _) (ht.src_dst_mem _) hs.isTree ht.isTree 0 8
    hs.root_mem ht.root_mem e h1 h2
  rw [larsJoinTime_def, c 1, c (-1)]; simp

private lemma nTwo_join_zero_tt {Ts Tt : Finset (Fin 9)} {As At A : Finset nicholsonGraph.edgeSet}
    (hs : IsShortestPathTree nicholsonGraph nicholsonWeight 0 Ts As)
    (ht : IsShortestPathTree nicholsonGraph nicholsonWeight 8 Tt At)
    (hdisj : Disjoint Ts Tt) (hA : A = As ∪ At) (lamPrev : WithTop ℝ)
    (e : nicholsonGraph.edgeSet) (h1 : nicholsonOrientation.src e ∈ Tt)
    (h2 : nicholsonOrientation.dst e ∈ Tt) :
    larsJoinTime nicholsonOrientation nicholsonWeight 0 8 A
      (twoTreesSign nicholsonOrientation Ts Tt As At A hs.isTree ht.isTree 0 8
        hs.root_mem ht.root_mem) lamPrev e = 0 := by
  have c := twoTrees_larsJoinCandidate_same_tree_t nicholsonOrientation nicholsonWeight_isPos
    Ts Tt hdisj As At A hA (hs.src_dst_mem _) (ht.src_dst_mem _) hs.isTree ht.isTree 0 8
    hs.root_mem ht.root_mem e h1 h2
  rw [larsJoinTime_def, c 1, c (-1)]; simp

private lemma nTwo_cross_zero_s {Ts Tt : Finset (Fin 9)} {As At A : Finset nicholsonGraph.edgeSet}
    (hs : IsShortestPathTree nicholsonGraph nicholsonWeight 0 Ts As)
    (ht : IsShortestPathTree nicholsonGraph nicholsonWeight 8 Tt At)
    (hdisj : Disjoint Ts Tt) (hA : A = As ∪ At) (lamPrev : WithTop ℝ)
    (e : A) (hes : e.1 ∈ As) {R : Finset (Fin 9)}
    (hR : treeSubtree nicholsonOrientation Ts As hs.isTree 0 hs.root_mem ⟨e.1, hes⟩ = R)
    (hnot : ¬ (0 < 1 / ((Ts.card : ℝ) / (R.card : ℝ) *
        (∑ v ∈ R, nicholsonGraph.weightedDist nicholsonWeight 0 v) -
        ∑ v ∈ Ts, nicholsonGraph.weightedDist nicholsonWeight 0 v) ∧
      ((1 / ((Ts.card : ℝ) / (R.card : ℝ) *
        (∑ v ∈ R, nicholsonGraph.weightedDist nicholsonWeight 0 v) -
        ∑ v ∈ Ts, nicholsonGraph.weightedDist nicholsonWeight 0 v) : ℝ) : WithTop ℝ) <
        lamPrev)) :
    larsCrossTime nicholsonOrientation nicholsonWeight 0 8 A
      (twoTreesSign nicholsonOrientation Ts Tt As At A hs.isTree ht.isTree 0 8
        hs.root_mem ht.root_mem) lamPrev e = 0 := by
  refine larsCrossTime_eq_zero_of_eq _ _ _ _ _ _ _ e ?_ hnot
  rw [twoTrees_larsA_div_larsB_s nicholsonOrientation nicholsonWeight_isPos Ts Tt hdisj As At A hA
    (hs.src_dst_mem _) (ht.src_dst_mem _) hs.isTree ht.isTree 0 8 hs.root_mem ht.root_mem e
    hes, hR]
  have hRs : R ⊆ Ts := hR ▸ treeSubtree_subset _ _ _ _ _ _ _
  rw [Finset.sum_congr rfl fun v hv ↦ treeDist_eq_wDist hs v (hRs hv),
    Finset.sum_congr rfl fun v hv ↦ treeDist_eq_wDist hs v hv]

private lemma nTwo_cross_zero_t {Ts Tt : Finset (Fin 9)} {As At A : Finset nicholsonGraph.edgeSet}
    (hs : IsShortestPathTree nicholsonGraph nicholsonWeight 0 Ts As)
    (ht : IsShortestPathTree nicholsonGraph nicholsonWeight 8 Tt At)
    (hdisj : Disjoint Ts Tt) (hA : A = As ∪ At) (lamPrev : WithTop ℝ)
    (e : A) (het : e.1 ∈ At) {R : Finset (Fin 9)}
    (hR : treeSubtree nicholsonOrientation Tt At ht.isTree 8 ht.root_mem ⟨e.1, het⟩ = R)
    (hnot : ¬ (0 < 1 / ((Tt.card : ℝ) / (R.card : ℝ) *
        (∑ v ∈ R, nicholsonGraph.weightedDist nicholsonWeight 8 v) -
        ∑ v ∈ Tt, nicholsonGraph.weightedDist nicholsonWeight 8 v) ∧
      ((1 / ((Tt.card : ℝ) / (R.card : ℝ) *
        (∑ v ∈ R, nicholsonGraph.weightedDist nicholsonWeight 8 v) -
        ∑ v ∈ Tt, nicholsonGraph.weightedDist nicholsonWeight 8 v) : ℝ) : WithTop ℝ) <
        lamPrev)) :
    larsCrossTime nicholsonOrientation nicholsonWeight 0 8 A
      (twoTreesSign nicholsonOrientation Ts Tt As At A hs.isTree ht.isTree 0 8
        hs.root_mem ht.root_mem) lamPrev e = 0 := by
  refine larsCrossTime_eq_zero_of_eq _ _ _ _ _ _ _ e ?_ hnot
  rw [twoTrees_larsA_div_larsB_t nicholsonOrientation nicholsonWeight_isPos Ts Tt hdisj As At A hA
    (hs.src_dst_mem _) (ht.src_dst_mem _) hs.isTree ht.isTree 0 8 hs.root_mem ht.root_mem e
    het, hR]
  have hRt : R ⊆ Tt := hR ▸ treeSubtree_subset _ _ _ _ _ _ _
  rw [Finset.sum_congr rfl fun v hv ↦ treeDist_eq_wDist ht v (hRt hv),
    Finset.sum_congr rfl fun v hv ↦ treeDist_eq_wDist ht v hv]

private lemma fin9_cases (v : Fin 9) :
    v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 := by
  fin_cases v <;> decide

private lemma nicholson_subtree_t1_58 :
    treeSubtree nicholsonOrientation {5, 7, 8}
      {nicholsonEdge 5 8 (by decide), nicholsonEdge 7 8 (by decide)}
      nicholson_spt_t1.isTree 8 nicholson_spt_t1.root_mem
      ⟨nicholsonEdge 5 8 (by decide), by simp⟩ = {5} := by
  let S : Finset (Fin 9) := {5, 7, 8}
  let A : Finset nicholsonGraph.edgeSet :=
    {nicholsonEdge 5 8 (by decide), nicholsonEdge 7 8 (by decide)}
  let p5 : ((activeEdgeGraph nicholsonGraph A).induce (S : Set (Fin 9))).Walk
      ⟨5, by decide⟩ ⟨8, nicholson_spt_t1.root_mem⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 5 8 (by decide)) (by simp [A])
      (nicholsonEdge_coe 5 8 (by decide))) Walk.nil
  let p7 : ((activeEdgeGraph nicholsonGraph A).induce (S : Set (Fin 9))).Walk
      ⟨7, by decide⟩ ⟨8, nicholson_spt_t1.root_mem⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 7 8 (by decide)) (by simp [A])
      (nicholsonEdge_coe 7 8 (by decide))) Walk.nil
  ext v; rcases fin9_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact iff_of_false (fun h ↦ absurd (treeSubtree_subset _ _ _ _ _ _ _ h) (by decide))
        (by decide)
    | exact iff_of_false (root_notMem_treeSubtree _ _ _ _ _ _ _) (by decide)
    | (rw [mem_treeSubtree_iff, subsetPathMatrix_of_isPath nicholsonOrientation
        nicholson_spt_t1.endpoints_mem nicholson_spt_t1.isTree (by decide)
        nicholson_spt_t1.root_mem (by decide) (p := p5) (by rw [Walk.isPath_def]; decide)]
       dsimp only [p5, S, A]; rw [walkLiftIncidence_cons, walkLiftIncidence_nil]
       simp [stepIndicator_apply])
    | (rw [mem_treeSubtree_iff, subsetPathMatrix_of_isPath nicholsonOrientation
        nicholson_spt_t1.endpoints_mem nicholson_spt_t1.isTree (by decide)
        nicholson_spt_t1.root_mem (by decide) (p := p7) (by rw [Walk.isPath_def]; decide)]
       dsimp only [p7, S, A]; rw [walkLiftIncidence_cons, walkLiftIncidence_nil]
       simp [stepIndicator_apply])

private lemma nicholson_subtree_t1_78 :
    treeSubtree nicholsonOrientation {5, 7, 8}
      {nicholsonEdge 5 8 (by decide), nicholsonEdge 7 8 (by decide)}
      nicholson_spt_t1.isTree 8 nicholson_spt_t1.root_mem
      ⟨nicholsonEdge 7 8 (by decide), by simp⟩ = {7} := by
  let S : Finset (Fin 9) := {5, 7, 8}
  let A : Finset nicholsonGraph.edgeSet :=
    {nicholsonEdge 5 8 (by decide), nicholsonEdge 7 8 (by decide)}
  let p5 : ((activeEdgeGraph nicholsonGraph A).induce (S : Set (Fin 9))).Walk
      ⟨5, by decide⟩ ⟨8, nicholson_spt_t1.root_mem⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 5 8 (by decide)) (by simp [A])
      (nicholsonEdge_coe 5 8 (by decide))) Walk.nil
  let p7 : ((activeEdgeGraph nicholsonGraph A).induce (S : Set (Fin 9))).Walk
      ⟨7, by decide⟩ ⟨8, nicholson_spt_t1.root_mem⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 7 8 (by decide)) (by simp [A])
      (nicholsonEdge_coe 7 8 (by decide))) Walk.nil
  ext v; rcases fin9_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact iff_of_false (fun h ↦ absurd (treeSubtree_subset _ _ _ _ _ _ _ h) (by decide))
        (by decide)
    | exact iff_of_false (root_notMem_treeSubtree _ _ _ _ _ _ _) (by decide)
    | (rw [mem_treeSubtree_iff, subsetPathMatrix_of_isPath nicholsonOrientation
        nicholson_spt_t1.endpoints_mem nicholson_spt_t1.isTree (by decide)
        nicholson_spt_t1.root_mem (by decide) (p := p5) (by rw [Walk.isPath_def]; decide)]
       dsimp only [p5, S, A]; rw [walkLiftIncidence_cons, walkLiftIncidence_nil]
       simp [stepIndicator_apply])
    | (rw [mem_treeSubtree_iff, subsetPathMatrix_of_isPath nicholsonOrientation
        nicholson_spt_t1.endpoints_mem nicholson_spt_t1.isTree (by decide)
        nicholson_spt_t1.root_mem (by decide) (p := p7) (by rw [Walk.isPath_def]; decide)]
       dsimp only [p7, S, A]; rw [walkLiftIncidence_cons, walkLiftIncidence_nil]
       simp [stepIndicator_apply])

private lemma nicholson_subtree_s2_01 :
    treeSubtree nicholsonOrientation {0, 1} {nicholsonEdge 0 1 (by decide)}
      nicholson_spt_s2.isTree 0 nicholson_spt_s2.root_mem
      ⟨nicholsonEdge 0 1 (by decide), by simp⟩ = {1} := by
  have hsub := treeSubtree_subset nicholsonOrientation {0, 1} {nicholsonEdge 0 1 (by decide)}
    nicholson_spt_s2.isTree 0 nicholson_spt_s2.root_mem ⟨nicholsonEdge 0 1 (by decide), by simp⟩
  have h0 := root_notMem_treeSubtree nicholsonOrientation {0, 1} {nicholsonEdge 0 1 (by decide)}
    nicholson_spt_s2.isTree 0 nicholson_spt_s2.root_mem ⟨nicholsonEdge 0 1 (by decide), by simp⟩
  obtain ⟨v, hv⟩ := treeSubtree_nonempty nicholsonOrientation {0, 1}
    {nicholsonEdge 0 1 (by decide)} (nicholson_spt_s2.src_dst_mem nicholsonOrientation)
    nicholson_spt_s2.isTree 0 nicholson_spt_s2.root_mem ⟨nicholsonEdge 0 1 (by decide), by simp⟩
  have hv1 : v = 1 := by
    have := hsub hv; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.resolve_left fun h ↦ h0 (h ▸ hv)
  have h1 : (1 : Fin 9) ∈ treeSubtree nicholsonOrientation {0, 1} {nicholsonEdge 0 1 (by decide)}
      nicholson_spt_s2.isTree 0 nicholson_spt_s2.root_mem
      ⟨nicholsonEdge 0 1 (by decide), by simp⟩ :=
    hv1 ▸ hv
  ext x; rcases fin9_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false h0 (by decide)
  · exact iff_of_true h1 (by decide)
  all_goals exact iff_of_false (fun h ↦ absurd (hsub h) (by decide)) (by decide)

private lemma nicholson_subtree_s3
    (e : ({nicholsonEdge 0 1 (by decide), nicholsonEdge 1 2 (by decide)} :
      Finset nicholsonGraph.edgeSet)) :
    treeSubtree nicholsonOrientation {0, 1, 2}
      {nicholsonEdge 0 1 (by decide), nicholsonEdge 1 2 (by decide)}
      nicholson_spt_s3.isTree 0 nicholson_spt_s3.root_mem e =
      if e.1 = nicholsonEdge 0 1 (by decide) then {1, 2} else {2} := by
  let S : Finset (Fin 9) := {0, 1, 2}
  let A : Finset nicholsonGraph.edgeSet :=
    {nicholsonEdge 0 1 (by decide), nicholsonEdge 1 2 (by decide)}
  let p1 : ((activeEdgeGraph nicholsonGraph A).induce (S : Set (Fin 9))).Walk
      ⟨1, by decide⟩ ⟨0, nicholson_spt_s3.root_mem⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 0 1 (by decide)) (by simp [A])
      (by rw [nicholsonEdge_coe, Sym2.eq_swap])) Walk.nil
  let p2 : ((activeEdgeGraph nicholsonGraph A).induce (S : Set (Fin 9))).Walk
      ⟨2, by decide⟩ ⟨0, nicholson_spt_s3.root_mem⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 1 2 (by decide)) (by simp [A])
      (by rw [nicholsonEdge_coe, Sym2.eq_swap])) p1
  rcases e with ⟨e, he⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl <;>
  · ext v; rcases fin9_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact iff_of_false (fun h ↦ absurd (treeSubtree_subset _ _ _ _ _ _ _ h) (by decide))
          (by split_ifs <;> decide)
      | exact iff_of_false (root_notMem_treeSubtree _ _ _ _ _ _ _) (by split_ifs <;> decide)
      | (rw [mem_treeSubtree_iff, subsetPathMatrix_of_isPath nicholsonOrientation
          nicholson_spt_s3.endpoints_mem nicholson_spt_s3.isTree (by decide)
          nicholson_spt_s3.root_mem (by decide) (p := p1) (by rw [Walk.isPath_def]; decide)]
         dsimp only [p1, S, A]; rw [walkLiftIncidence_cons, walkLiftIncidence_nil]
         simp [stepIndicator_apply, nicholsonEdge_eq_iff])
      | (rw [mem_treeSubtree_iff, subsetPathMatrix_of_isPath nicholsonOrientation
          nicholson_spt_s3.endpoints_mem nicholson_spt_s3.isTree (by decide)
          nicholson_spt_s3.root_mem (by decide) (p := p2) (by rw [Walk.isPath_def]; decide)]
         dsimp only [p2, p1, S, A]
         rw [walkLiftIncidence_cons, walkLiftIncidence_cons, walkLiftIncidence_nil]
         simp [stepIndicator_apply, nicholsonEdge_eq_iff])

private lemma nicholson_subtree_t3
    (e : ({nicholsonEdge 4 7 (by decide), nicholsonEdge 5 8 (by decide),
      nicholsonEdge 7 8 (by decide)} : Finset nicholsonGraph.edgeSet)) :
    treeSubtree nicholsonOrientation {4, 5, 7, 8}
      {nicholsonEdge 4 7 (by decide), nicholsonEdge 5 8 (by decide),
        nicholsonEdge 7 8 (by decide)}
      nicholson_spt_t3.isTree 8 nicholson_spt_t3.root_mem e =
      if e.1 = nicholsonEdge 4 7 (by decide) then {4}
      else if e.1 = nicholsonEdge 5 8 (by decide) then {5} else {4, 7} := by
  let S : Finset (Fin 9) := {4, 5, 7, 8}
  let A : Finset nicholsonGraph.edgeSet :=
    {nicholsonEdge 4 7 (by decide), nicholsonEdge 5 8 (by decide), nicholsonEdge 7 8 (by decide)}
  let p5 : ((activeEdgeGraph nicholsonGraph A).induce (S : Set (Fin 9))).Walk
      ⟨5, by decide⟩ ⟨8, nicholson_spt_t3.root_mem⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 5 8 (by decide)) (by simp [A])
      (nicholsonEdge_coe 5 8 (by decide))) Walk.nil
  let p7 : ((activeEdgeGraph nicholsonGraph A).induce (S : Set (Fin 9))).Walk
      ⟨7, by decide⟩ ⟨8, nicholson_spt_t3.root_mem⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 7 8 (by decide)) (by simp [A])
      (nicholsonEdge_coe 7 8 (by decide))) Walk.nil
  let p4 : ((activeEdgeGraph nicholsonGraph A).induce (S : Set (Fin 9))).Walk
      ⟨4, by decide⟩ ⟨8, nicholson_spt_t3.root_mem⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 4 7 (by decide)) (by simp [A])
      (nicholsonEdge_coe 4 7 (by decide))) p7
  rcases e with ⟨e, he⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;>
  · ext v; rcases fin9_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact iff_of_false (fun h ↦ absurd (treeSubtree_subset _ _ _ _ _ _ _ h) (by decide))
          (by split_ifs <;> decide)
      | exact iff_of_false (root_notMem_treeSubtree _ _ _ _ _ _ _) (by split_ifs <;> decide)
      | (rw [mem_treeSubtree_iff, subsetPathMatrix_of_isPath nicholsonOrientation
          nicholson_spt_t3.endpoints_mem nicholson_spt_t3.isTree (by decide)
          nicholson_spt_t3.root_mem (by decide) (p := p4) (by rw [Walk.isPath_def]; decide)]
         dsimp only [p4, p7, S, A]
         rw [walkLiftIncidence_cons, walkLiftIncidence_cons, walkLiftIncidence_nil]
         simp [stepIndicator_apply, nicholsonEdge_eq_iff])
      | (rw [mem_treeSubtree_iff, subsetPathMatrix_of_isPath nicholsonOrientation
          nicholson_spt_t3.endpoints_mem nicholson_spt_t3.isTree (by decide)
          nicholson_spt_t3.root_mem (by decide) (p := p5) (by rw [Walk.isPath_def]; decide)]
         dsimp only [p5, S, A]; rw [walkLiftIncidence_cons, walkLiftIncidence_nil]
         simp [stepIndicator_apply, nicholsonEdge_eq_iff])
      | (rw [mem_treeSubtree_iff, subsetPathMatrix_of_isPath nicholsonOrientation
          nicholson_spt_t3.endpoints_mem nicholson_spt_t3.isTree (by decide)
          nicholson_spt_t3.root_mem (by decide) (p := p7) (by rw [Walk.isPath_def]; decide)]
         dsimp only [p7, S, A]; rw [walkLiftIncidence_cons, walkLiftIncidence_nil]
         simp [stepIndicator_apply, nicholsonEdge_eq_iff])

/-- Step 1 LARS breakpoint on Nicholson's graph (`λ₂ = 1 / 3`), attained by `(0, 1)`. -/
theorem nicholson_larsNextBreak_step1 :
    let Ts : Finset (Fin 9) := {0}
    let Tt : Finset (Fin 9) := {5, 7, 8}
    let At : Finset nicholsonGraph.edgeSet :=
      {nicholsonEdge 5 8 (by decide), nicholsonEdge 7 8 (by decide)}
    let sgn := twoTreesSign nicholsonOrientation Ts Tt ∅ At At
      nicholson_spt_s1.isTree nicholson_spt_t1.isTree 0 8
      nicholson_spt_s1.root_mem nicholson_spt_t1.root_mem
    larsNextBreak nicholsonOrientation nicholsonWeight 0 8 At sgn ((1 / 2 : ℝ) : WithTop ℝ) =
        1 / 3 ∧
      larsJoinTime nicholsonOrientation nicholsonWeight 0 8 At sgn ((1 / 2 : ℝ) : WithTop ℝ)
        (nicholsonEdge 0 1 (by decide)) = 1 / 3 := by
  intro Ts Tt At sgn
  have hsumS : ∑ x ∈ Ts, nicholsonGraph.weightedDist nicholsonWeight 0 x = 0 := by
    simp [Ts, nicholson_weightedDist_zero]
  have hsumT : ∑ x ∈ Tt, nicholsonGraph.weightedDist nicholsonWeight 8 x = 4 := by
    simp [Tt, nicholson_weightedDist_eight]; norm_num
  have hA : At = (∅ : Finset nicholsonGraph.edgeSet) ∪ At := by simp
  have hj01 : larsJoinTime nicholsonOrientation nicholsonWeight 0 8 At sgn
      ((1 / 2 : ℝ) : WithTop ℝ) (nicholsonEdge 0 1 (by decide)) = 1 / 3 := by
    refine le_antisymm ?_ ?_
    · refine nTwo_ts_omega nicholson_spt_s1 nicholson_spt_t1 (by decide) hA _ _ (u := 0) (v := 1)
        (nicholsonEdge_coe 0 1 (by decide)) (by decide) (by decide) (by decide) hsumS ?_ ?_ <;>
        simp [nicholson_weightedDist_zero, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · have c1 := twoTrees_larsJoinCandidate_ts_omega nicholsonOrientation nicholsonWeight_isPos
        Ts Tt (by decide) ∅ At At hA (nicholson_spt_s1.src_dst_mem _)
        (nicholson_spt_t1.src_dst_mem _) nicholson_spt_s1.isTree nicholson_spt_t1.isTree 0 8
        nicholson_spt_s1.root_mem nicholson_spt_t1.root_mem (nicholsonEdge 0 1 (by decide))
        (u := 0) (v := 1) (nicholsonEdge_coe 0 1 (by decide)) (by decide) (by decide) (by decide)
      dsimp only at c1
      rw [treeDist_eq_wDist nicholson_spt_s1 0 (by decide),
        Finset.sum_congr rfl fun x hx ↦ treeDist_eq_wDist nicholson_spt_s1 x hx, hsumS,
        edgeWeight_eq_of_eq_mk nicholsonOrientation nicholsonWeight_symm
          (nicholsonEdge_coe 0 1 (by decide))] at c1
      have hval : larsJoinCandidate nicholsonOrientation nicholsonWeight 0 8 At sgn
          (nicholsonEdge 0 1 (by decide)) 1 = 1 / 3 := by
        dsimp only [sgn]; rw [ite_eq_left (by simp)] at c1
        rw [c1]; dsimp only [Ts]; simp [nicholson_weightedDist_zero, nicholsonWeight_def]
      rw [larsJoinTime_def]; apply le_max_of_le_left
      simp [hval, WithTop.coe_lt_coe]; norm_num
  have hge : 1 / 3 ≤ larsNextBreak nicholsonOrientation nicholsonWeight 0 8 At sgn
      ((1 / 2 : ℝ) : WithTop ℝ) := by
    rw [larsNextBreak_def]
    exact le_max_of_le_left
      (hj01 ▸ le_larsNextJoin nicholsonOrientation nicholsonWeight 0 8 At sgn _
        (by simp [At, nicholsonEdge_eq_iff]))
  refine ⟨le_antisymm ?_ hge, hj01⟩
  rw [larsNextBreak_def]
  refine max_le ((larsNextJoin_le_iff _ _ _ _ _ _ _).mpr ⟨by norm_num, fun e he ↦ ?_⟩)
    ((larsNextCross_le_iff _ _ _ _ _ _ _).mpr ⟨by norm_num, fun ⟨e, he⟩ ↦ ?_⟩)
  · rcases nicholson_edge_eq_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact hj01.le
    · refine nTwo_ts_omega nicholson_spt_s1 nicholson_spt_t1 (by decide) hA _ _ (u := 0) (v := 2)
        (nicholsonEdge_coe 0 2 (by decide)) (by decide) (by decide) (by decide) hsumS ?_ ?_ <;>
        simp [nicholson_weightedDist_zero, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · refine nTwo_ts_omega nicholson_spt_s1 nicholson_spt_t1 (by decide) hA _ _ (u := 0) (v := 3)
        (nicholsonEdge_coe 0 3 (by decide)) (by decide) (by decide) (by decide) hsumS ?_ ?_ <;>
        simp [nicholson_weightedDist_zero, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · rw [nTwo_join_zero_oo nicholson_spt_s1 nicholson_spt_t1 (by decide) hA _ _
        (by simp) (by simp) (by simp) (by simp)]; norm_num
    · rw [nTwo_join_zero_oo nicholson_spt_s1 nicholson_spt_t1 (by decide) hA _ _
        (by simp) (by simp) (by simp) (by simp)]; norm_num
    · refine nTwo_tt_omega nicholson_spt_s1 nicholson_spt_t1 (by decide) hA _ _ (u := 5) (v := 2)
        (by rw [nicholsonEdge_coe, Sym2.eq_swap])
        (by decide) (by decide) (by decide) hsumT ?_ ?_ <;>
        simp [nicholson_weightedDist_eight, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · refine nTwo_tt_omega nicholson_spt_s1 nicholson_spt_t1 (by decide) hA _ _ (u := 5) (v := 3)
        (by rw [nicholsonEdge_coe, Sym2.eq_swap])
        (by decide) (by decide) (by decide) hsumT ?_ ?_ <;>
        simp [nicholson_weightedDist_eight, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · rw [nTwo_join_zero_oo nicholson_spt_s1 nicholson_spt_t1 (by decide) hA _ _
        (by simp) (by simp) (by simp) (by simp)]; norm_num
    · refine nTwo_tt_omega nicholson_spt_s1 nicholson_spt_t1 (by decide) hA _ _ (u := 7) (v := 4)
        (by rw [nicholsonEdge_coe, Sym2.eq_swap])
        (by decide) (by decide) (by decide) hsumT ?_ ?_ <;>
        simp [nicholson_weightedDist_eight, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · rw [nTwo_join_zero_tt nicholson_spt_s1 nicholson_spt_t1 (by decide) hA _ _
        (by simp) (by simp)]; norm_num
    · exact absurd (by simp [At] : _ ∈ At) he
    · refine nTwo_tt_omega nicholson_spt_s1 nicholson_spt_t1 (by decide) hA _ _ (u := 8) (v := 6)
        (by rw [nicholsonEdge_coe, Sym2.eq_swap])
        (by decide) (by decide) (by decide) hsumT ?_ ?_ <;>
        simp [nicholson_weightedDist_eight, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · exact absurd (by simp [At] : _ ∈ At) he
  · simp only [At, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · rw [nTwo_cross_zero_t nicholson_spt_s1 nicholson_spt_t1 (by decide) hA _ _
        (by simp) nicholson_subtree_t1_58 ?_]
      · norm_num
      · simp [nicholson_weightedDist_eight, WithTop.coe_lt_coe]; norm_num
    · rw [nTwo_cross_zero_t nicholson_spt_s1 nicholson_spt_t1 (by decide) hA _ _
        (by simp) nicholson_subtree_t1_78 ?_]
      · norm_num
      · simp [nicholson_weightedDist_eight, WithTop.coe_lt_coe]; norm_num

/-- Step 2 LARS breakpoint on Nicholson's graph (`λ₃ = 1 / 5`), attained simultaneously by
`(1, 2)` and `(4, 7)`. -/
theorem nicholson_larsNextBreak_step2 :
    let Ts : Finset (Fin 9) := {0, 1}
    let Tt : Finset (Fin 9) := {5, 7, 8}
    let As : Finset nicholsonGraph.edgeSet := {nicholsonEdge 0 1 (by decide)}
    let At : Finset nicholsonGraph.edgeSet :=
      {nicholsonEdge 5 8 (by decide), nicholsonEdge 7 8 (by decide)}
    let A : Finset nicholsonGraph.edgeSet := As ∪ At
    let sgn := twoTreesSign nicholsonOrientation Ts Tt As At A
      nicholson_spt_s2.isTree nicholson_spt_t1.isTree 0 8
      nicholson_spt_s2.root_mem nicholson_spt_t1.root_mem
    larsNextBreak nicholsonOrientation nicholsonWeight 0 8 A sgn ((1 / 3 : ℝ) : WithTop ℝ) =
        1 / 5 ∧
      larsJoinTime nicholsonOrientation nicholsonWeight 0 8 A sgn ((1 / 3 : ℝ) : WithTop ℝ)
        (nicholsonEdge 1 2 (by decide)) = 1 / 5 ∧
      larsJoinTime nicholsonOrientation nicholsonWeight 0 8 A sgn ((1 / 3 : ℝ) : WithTop ℝ)
        (nicholsonEdge 4 7 (by decide)) = 1 / 5 := by
  intro Ts Tt As At A sgn
  have hsumS : ∑ x ∈ Ts, nicholsonGraph.weightedDist nicholsonWeight 0 x = 3 := by
    simp [Ts, nicholson_weightedDist_zero]
  have hsumT : ∑ x ∈ Tt, nicholsonGraph.weightedDist nicholsonWeight 8 x = 4 := by
    simp [Tt, nicholson_weightedDist_eight]; norm_num
  have hj12 : larsJoinTime nicholsonOrientation nicholsonWeight 0 8 A sgn
      ((1 / 3 : ℝ) : WithTop ℝ) (nicholsonEdge 1 2 (by decide)) = 1 / 5 := by
    refine le_antisymm ?_ ?_
    · refine nTwo_ts_omega nicholson_spt_s2 nicholson_spt_t1 (by decide) rfl _ _ (u := 1) (v := 2)
        (nicholsonEdge_coe 1 2 (by decide)) (by decide) (by decide) (by decide) hsumS ?_ ?_ <;>
        simp [nicholson_weightedDist_zero, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · have c1 := twoTrees_larsJoinCandidate_ts_omega nicholsonOrientation nicholsonWeight_isPos
        Ts Tt (by decide) As At A rfl (nicholson_spt_s2.src_dst_mem _)
        (nicholson_spt_t1.src_dst_mem _) nicholson_spt_s2.isTree nicholson_spt_t1.isTree 0 8
        nicholson_spt_s2.root_mem nicholson_spt_t1.root_mem (nicholsonEdge 1 2 (by decide))
        (u := 1) (v := 2) (nicholsonEdge_coe 1 2 (by decide)) (by decide) (by decide) (by decide)
      dsimp only at c1
      rw [treeDist_eq_wDist nicholson_spt_s2 1 (by decide),
        Finset.sum_congr rfl fun x hx ↦ treeDist_eq_wDist nicholson_spt_s2 x hx, hsumS,
        edgeWeight_eq_of_eq_mk nicholsonOrientation nicholsonWeight_symm
          (nicholsonEdge_coe 1 2 (by decide))] at c1
      have hval : larsJoinCandidate nicholsonOrientation nicholsonWeight 0 8 A sgn
          (nicholsonEdge 1 2 (by decide)) 1 = 1 / 5 := by
        dsimp only [sgn]; rw [ite_eq_left (by simp)] at c1
        rw [c1]; dsimp only [Ts]; simp [nicholson_weightedDist_zero, nicholsonWeight_def]; norm_num
      rw [larsJoinTime_def]; apply le_max_of_le_left
      simp [hval, WithTop.coe_lt_coe]; norm_num
  have hj47 : larsJoinTime nicholsonOrientation nicholsonWeight 0 8 A sgn
      ((1 / 3 : ℝ) : WithTop ℝ) (nicholsonEdge 4 7 (by decide)) = 1 / 5 := by
    refine le_antisymm ?_ ?_
    · refine nTwo_tt_omega nicholson_spt_s2 nicholson_spt_t1 (by decide) rfl _ _ (u := 7) (v := 4)
        (by rw [nicholsonEdge_coe, Sym2.eq_swap])
        (by decide) (by decide) (by decide) hsumT ?_ ?_ <;>
        simp [nicholson_weightedDist_eight, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · have c1 := twoTrees_larsJoinCandidate_tt_omega nicholsonOrientation nicholsonWeight_isPos
        Ts Tt (by decide) As At A rfl (nicholson_spt_s2.src_dst_mem _)
        (nicholson_spt_t1.src_dst_mem _) nicholson_spt_s2.isTree nicholson_spt_t1.isTree 0 8
        nicholson_spt_s2.root_mem nicholson_spt_t1.root_mem (nicholsonEdge 4 7 (by decide))
        (u := 7) (v := 4) (by rw [nicholsonEdge_coe, Sym2.eq_swap])
        (by decide) (by decide) (by decide)
      dsimp only at c1
      rw [treeDist_eq_wDist nicholson_spt_t1 7 (by decide),
        Finset.sum_congr rfl fun x hx ↦ treeDist_eq_wDist nicholson_spt_t1 x hx, hsumT,
        edgeWeight_eq_of_eq_mk nicholsonOrientation nicholsonWeight_symm
          (by rw [nicholsonEdge_coe, Sym2.eq_swap])] at c1
      have hval : larsJoinCandidate nicholsonOrientation nicholsonWeight 0 8 A sgn
          (nicholsonEdge 4 7 (by decide)) 1 = 1 / 5 := by
        dsimp only [sgn]; rw [ite_eq_left (by simp)] at c1
        rw [c1]; dsimp only [Tt]; simp [nicholson_weightedDist_eight, nicholsonWeight_def]; norm_num
      rw [larsJoinTime_def]; apply le_max_of_le_left
      simp [hval, WithTop.coe_lt_coe]; norm_num
  have hge : 1 / 5 ≤ larsNextBreak nicholsonOrientation nicholsonWeight 0 8 A sgn
      ((1 / 3 : ℝ) : WithTop ℝ) := by
    rw [larsNextBreak_def]
    exact le_max_of_le_left (hj12 ▸ le_larsNextJoin nicholsonOrientation nicholsonWeight 0 8 A sgn _
      (by simp [A, As, At, nicholsonEdge_eq_iff]))
  refine ⟨le_antisymm ?_ hge, hj12, hj47⟩
  rw [larsNextBreak_def]
  refine max_le ((larsNextJoin_le_iff _ _ _ _ _ _ _).mpr ⟨by norm_num, fun e he ↦ ?_⟩)
    ((larsNextCross_le_iff _ _ _ _ _ _ _).mpr ⟨by norm_num, fun ⟨e, he⟩ ↦ ?_⟩)
  · rcases nicholson_edge_eq_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp [A, As] : _ ∈ A) he
    · refine nTwo_ts_omega nicholson_spt_s2 nicholson_spt_t1 (by decide) rfl _ _ (u := 0) (v := 2)
        (nicholsonEdge_coe 0 2 (by decide)) (by decide) (by decide) (by decide) hsumS ?_ ?_ <;>
        simp [nicholson_weightedDist_zero, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · refine nTwo_ts_omega nicholson_spt_s2 nicholson_spt_t1 (by decide) rfl _ _ (u := 0) (v := 3)
        (nicholsonEdge_coe 0 3 (by decide)) (by decide) (by decide) (by decide) hsumS ?_ ?_ <;>
        simp [nicholson_weightedDist_zero, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · exact hj12.le
    · refine nTwo_ts_omega nicholson_spt_s2 nicholson_spt_t1 (by decide) rfl _ _ (u := 1) (v := 4)
        (nicholsonEdge_coe 1 4 (by decide)) (by decide) (by decide) (by decide) hsumS ?_ ?_ <;>
        simp [nicholson_weightedDist_zero, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · refine nTwo_tt_omega nicholson_spt_s2 nicholson_spt_t1 (by decide) rfl _ _ (u := 5) (v := 2)
        (by rw [nicholsonEdge_coe, Sym2.eq_swap])
        (by decide) (by decide) (by decide) hsumT ?_ ?_ <;>
        simp [nicholson_weightedDist_eight, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · refine nTwo_tt_omega nicholson_spt_s2 nicholson_spt_t1 (by decide) rfl _ _ (u := 5) (v := 3)
        (by rw [nicholsonEdge_coe, Sym2.eq_swap])
        (by decide) (by decide) (by decide) hsumT ?_ ?_ <;>
        simp [nicholson_weightedDist_eight, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · rw [nTwo_join_zero_oo nicholson_spt_s2 nicholson_spt_t1 (by decide) rfl _ _
        (by simp) (by simp) (by simp) (by simp)]; norm_num
    · exact hj47.le
    · rw [nTwo_join_zero_tt nicholson_spt_s2 nicholson_spt_t1 (by decide) rfl _ _
        (by simp) (by simp)]; norm_num
    · exact absurd (by simp [A, At] : _ ∈ A) he
    · refine nTwo_tt_omega nicholson_spt_s2 nicholson_spt_t1 (by decide) rfl _ _ (u := 8) (v := 6)
        (by rw [nicholsonEdge_coe, Sym2.eq_swap])
        (by decide) (by decide) (by decide) hsumT ?_ ?_ <;>
        simp [nicholson_weightedDist_eight, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · exact absurd (by simp [A, At] : _ ∈ A) he
  · simp only [A, As, At, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | (rfl | rfl)
    · rw [nTwo_cross_zero_s nicholson_spt_s2 nicholson_spt_t1 (by decide) rfl _ _
        (by simp) nicholson_subtree_s2_01 ?_]
      · norm_num
      · simp [nicholson_weightedDist_zero, WithTop.coe_lt_coe]; norm_num
    · rw [nTwo_cross_zero_t nicholson_spt_s2 nicholson_spt_t1 (by decide) rfl _ _
        (by simp) nicholson_subtree_t1_58 ?_]
      · norm_num
      · simp [nicholson_weightedDist_eight, WithTop.coe_lt_coe]; norm_num
    · rw [nTwo_cross_zero_t nicholson_spt_s2 nicholson_spt_t1 (by decide) rfl _ _
        (by simp) nicholson_subtree_t1_78 ?_]
      · norm_num
      · simp [nicholson_weightedDist_eight, WithTop.coe_lt_coe]; norm_num

/-- Step 3 LARS breakpoint on Nicholson's graph (`λ₄ = 7 / 47`), attained by `(2, 5)`. -/
theorem nicholson_larsNextBreak_step3 :
    let Ts : Finset (Fin 9) := {0, 1, 2}
    let Tt : Finset (Fin 9) := {4, 5, 7, 8}
    let As : Finset nicholsonGraph.edgeSet :=
      {nicholsonEdge 0 1 (by decide), nicholsonEdge 1 2 (by decide)}
    let At : Finset nicholsonGraph.edgeSet :=
      {nicholsonEdge 4 7 (by decide), nicholsonEdge 5 8 (by decide),
        nicholsonEdge 7 8 (by decide)}
    let A : Finset nicholsonGraph.edgeSet := As ∪ At
    let sgn := twoTreesSign nicholsonOrientation Ts Tt As At A
      nicholson_spt_s3.isTree nicholson_spt_t3.isTree 0 8
      nicholson_spt_s3.root_mem nicholson_spt_t3.root_mem
    larsNextBreak nicholsonOrientation nicholsonWeight 0 8 A sgn ((1 / 5 : ℝ) : WithTop ℝ) =
        7 / 47 ∧
      larsJoinTime nicholsonOrientation nicholsonWeight 0 8 A sgn ((1 / 5 : ℝ) : WithTop ℝ)
        (nicholsonEdge 2 5 (by decide)) = 7 / 47 := by
  intro Ts Tt As At A sgn
  have hsumS : ∑ x ∈ Ts, nicholsonGraph.weightedDist nicholsonWeight 0 x = 7 := by
    simp [Ts, nicholson_weightedDist_zero]; norm_num
  have hsumT : ∑ x ∈ Tt, nicholsonGraph.weightedDist nicholsonWeight 8 x = 7 := by
    simp [Tt, nicholson_weightedDist_eight]; norm_num
  have hj25 : larsJoinTime nicholsonOrientation nicholsonWeight 0 8 A sgn
      ((1 / 5 : ℝ) : WithTop ℝ) (nicholsonEdge 2 5 (by decide)) = 7 / 47 := by
    refine le_antisymm ?_ ?_
    · refine nTwo_ts_tt nicholson_spt_s3 nicholson_spt_t3 (by decide) rfl _ _ (u := 2) (v := 5)
        (nicholsonEdge_coe 2 5 (by decide)) (by decide) (by decide) hsumS hsumT ?_ ?_ <;>
        simp [nicholson_weightedDist_zero, nicholson_weightedDist_eight,
          nicholsonWeight_def, WithTop.coe_lt_coe] <;> norm_num
    · have c1 := twoTrees_larsJoinCandidate_ts_tt nicholsonOrientation nicholsonWeight_isPos
        Ts Tt (by decide) As At A rfl (nicholson_spt_s3.src_dst_mem _)
        (nicholson_spt_t3.src_dst_mem _) nicholson_spt_s3.isTree nicholson_spt_t3.isTree 0 8
        nicholson_spt_s3.root_mem nicholson_spt_t3.root_mem (nicholsonEdge 2 5 (by decide))
        (u := 2) (v := 5) (nicholsonEdge_coe 2 5 (by decide)) (by decide) (by decide)
      dsimp only at c1
      rw [treeDist_eq_wDist nicholson_spt_s3 2 (by decide),
        treeDist_eq_wDist nicholson_spt_t3 5 (by decide),
        Finset.sum_congr rfl fun x hx ↦ treeDist_eq_wDist nicholson_spt_s3 x hx, hsumS,
        Finset.sum_congr rfl fun x hx ↦ treeDist_eq_wDist nicholson_spt_t3 x hx, hsumT,
        edgeWeight_eq_of_eq_mk nicholsonOrientation nicholsonWeight_symm
          (nicholsonEdge_coe 2 5 (by decide))] at c1
      have hval : larsJoinCandidate nicholsonOrientation nicholsonWeight 0 8 A sgn
          (nicholsonEdge 2 5 (by decide)) 1 = 7 / 47 := by
        dsimp only [sgn]; rw [ite_eq_left (by simp)] at c1
        rw [c1]; dsimp only [Ts, Tt]; simp [nicholson_weightedDist_zero,
          nicholson_weightedDist_eight, nicholsonWeight_def]
        norm_num
      rw [larsJoinTime_def]; apply le_max_of_le_left
      simp [hval, WithTop.coe_lt_coe]; norm_num
  have hge : 7 / 47 ≤ larsNextBreak nicholsonOrientation nicholsonWeight 0 8 A sgn
      ((1 / 5 : ℝ) : WithTop ℝ) := by
    rw [larsNextBreak_def]
    exact le_max_of_le_left (hj25 ▸ le_larsNextJoin nicholsonOrientation nicholsonWeight 0 8 A sgn _
      (by simp [A, As, At, nicholsonEdge_eq_iff]))
  refine ⟨le_antisymm ?_ hge, hj25⟩
  rw [larsNextBreak_def]
  refine max_le ((larsNextJoin_le_iff _ _ _ _ _ _ _).mpr ⟨by norm_num, fun e he ↦ ?_⟩)
    ((larsNextCross_le_iff _ _ _ _ _ _ _).mpr ⟨by norm_num, fun ⟨e, he⟩ ↦ ?_⟩)
  · rcases nicholson_edge_eq_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp [A, As] : _ ∈ A) he
    · rw [nTwo_join_zero_ss nicholson_spt_s3 nicholson_spt_t3 (by decide) rfl _ _
        (by simp) (by simp)]; norm_num
    · refine nTwo_ts_omega nicholson_spt_s3 nicholson_spt_t3 (by decide) rfl _ _ (u := 0) (v := 3)
        (nicholsonEdge_coe 0 3 (by decide)) (by decide) (by decide) (by decide) hsumS ?_ ?_ <;>
        simp [nicholson_weightedDist_zero, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · exact absurd (by simp [A, As] : _ ∈ A) he
    · refine nTwo_ts_tt nicholson_spt_s3 nicholson_spt_t3 (by decide) rfl _ _ (u := 1) (v := 4)
        (nicholsonEdge_coe 1 4 (by decide)) (by decide) (by decide) hsumS hsumT ?_ ?_ <;>
        simp [nicholson_weightedDist_zero, nicholson_weightedDist_eight,
          nicholsonWeight_def, WithTop.coe_lt_coe] <;> norm_num
    · exact hj25.le
    · refine nTwo_tt_omega nicholson_spt_s3 nicholson_spt_t3 (by decide) rfl _ _ (u := 5) (v := 3)
        (by rw [nicholsonEdge_coe, Sym2.eq_swap])
        (by decide) (by decide) (by decide) hsumT ?_ ?_ <;>
        simp [nicholson_weightedDist_eight, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · rw [nTwo_join_zero_oo nicholson_spt_s3 nicholson_spt_t3 (by decide) rfl _ _
        (by simp) (by simp) (by simp) (by simp)]; norm_num
    · exact absurd (by simp [A, At] : _ ∈ A) he
    · rw [nTwo_join_zero_tt nicholson_spt_s3 nicholson_spt_t3 (by decide) rfl _ _
        (by simp) (by simp)]; norm_num
    · exact absurd (by simp [A, At] : _ ∈ A) he
    · refine nTwo_tt_omega nicholson_spt_s3 nicholson_spt_t3 (by decide) rfl _ _ (u := 8) (v := 6)
        (by rw [nicholsonEdge_coe, Sym2.eq_swap])
        (by decide) (by decide) (by decide) hsumT ?_ ?_ <;>
        simp [nicholson_weightedDist_eight, nicholsonWeight_def, WithTop.coe_lt_coe] <;>
        norm_num
    · exact absurd (by simp [A, At] : _ ∈ A) he
  · simp only [A, As, At, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with (rfl | rfl) | (rfl | rfl | rfl)
    · rw [nTwo_cross_zero_s nicholson_spt_s3 nicholson_spt_t3 (by decide) rfl _ _
        (by simp) (nicholson_subtree_s3 _) ?_]
      · norm_num
      · simp [nicholson_weightedDist_zero, WithTop.coe_lt_coe]; norm_num
    · rw [nTwo_cross_zero_s nicholson_spt_s3 nicholson_spt_t3 (by decide) rfl _ _
        (by simp) (nicholson_subtree_s3 _) ?_]
      · norm_num
      · simp [nicholson_weightedDist_zero, nicholsonEdge_eq_iff, WithTop.coe_lt_coe]; norm_num
    · rw [nTwo_cross_zero_t nicholson_spt_s3 nicholson_spt_t3 (by decide) rfl _ _
        (by simp) (nicholson_subtree_t3 _) ?_]
      · norm_num
      · simp [nicholson_weightedDist_eight, WithTop.coe_lt_coe]; norm_num
    · rw [nTwo_cross_zero_t nicholson_spt_s3 nicholson_spt_t3 (by decide) rfl _ _
        (by simp) (nicholson_subtree_t3 _) ?_]
      · norm_num
      · simp [nicholson_weightedDist_eight, nicholsonEdge_eq_iff, WithTop.coe_lt_coe]; norm_num
    · rw [nTwo_cross_zero_t nicholson_spt_s3 nicholson_spt_t3 (by decide) rfl _ _
        (by simp) (nicholson_subtree_t3 _) ?_]
      · norm_num
      · simp [nicholson_weightedDist_eight, nicholsonEdge_eq_iff, WithTop.coe_lt_coe]; norm_num

end NicholsonSteps

end Papers.arxiv_2005_09152
