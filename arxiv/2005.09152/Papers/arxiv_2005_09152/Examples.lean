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

public import Papers.arxiv_2005_09152.NicholsonSteps

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nicholson's 9-Vertex Graph: Post-Connection Step 4 and Recovery (Section 4.3, Figure 1)

This module completes Nicholson's 9-vertex weighted graph example from Dong, Taghvaei, and
Georgiou (*Lasso formulation of the shortest path problem*, `arXiv:2005.09152v1`, Section 4.3 and
Figure 1(e)–(g)), proved under standard Lean axioms. It proves that the merged Step 4 active set
`nicholsonA4` induces a tree on `nicholsonS4`, computes the exact slopes and piecewise-linear
solution path `β(λ)` on `(0, 7/47]`, establishes `λ₅ = 0` termination, global Lasso optimality and
uniqueness via KKT conditions, and shortest-path recovery `0-1-2-5-8` (`1-2-3-6-9`) as `λ → 0⁺`.

## Source correspondence

* Section 4.3 and Figure 1(e)–(g) (`main-ArXiv.tex:142-357`, `903-908`): `nicholsonS4`,
  `nicholsonA4`, `nicholson_step4_isTree`, `nicholson_step4_larsNextBreak_eq_zero`,
  `nicholson_step4_larsBeta_eq`, `nicholson_step4_isLassoMinimizer`, and
  `nicholson_step4_tendsto_shortestPath`.
-/

public section

namespace Papers.arxiv_2005_09152

open Filter Matrix SimpleGraph
open scoped Topology

section NicholsonStep4

/-- Post-connection active vertex set `{0, 1, 2, 4, 5, 7, 8}` in Step 4 of Nicholson's graph. -/
def nicholsonS4 : Finset (Fin 9) := {0, 1, 2, 4, 5, 7, 8}

/-- Definitional formula for `nicholsonS4`. -/
lemma nicholsonS4_def : nicholsonS4 = {0, 1, 2, 4, 5, 7, 8} := by rfl

/-- Post-connection active edge set `{(0,1), (1,2), (2,5), (4,7), (5,8), (7,8)}` in Step 4. -/
def nicholsonA4 : Finset nicholsonGraph.edgeSet :=
  {nicholsonEdge 0 1 (by decide), nicholsonEdge 1 2 (by decide), nicholsonEdge 2 5 (by decide),
   nicholsonEdge 4 7 (by decide), nicholsonEdge 5 8 (by decide), nicholsonEdge 7 8 (by decide)}

/-- Definitional formula for `nicholsonA4`. -/
lemma nicholsonA4_def :
    nicholsonA4 =
      {nicholsonEdge 0 1 (by decide), nicholsonEdge 1 2 (by decide),
       nicholsonEdge 2 5 (by decide), nicholsonEdge 4 7 (by decide),
       nicholsonEdge 5 8 (by decide), nicholsonEdge 7 8 (by decide)} := by rfl

private lemma nicholsonA4_endpoints :
    ∀ e ∈ nicholsonA4, nicholsonOrientation.src e ∈ nicholsonS4 ∧
      nicholsonOrientation.dst e ∈ nicholsonS4 := by
  intro e he
  simp only [nicholsonA4_def, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [nicholsonS4_def]

private lemma nicholsonA4_endpoints_mem :
    ∀ e ∈ nicholsonA4, ∀ v, v ∈ e.1 → v ∈ nicholsonS4 := by
  intro e he v hv
  rcases Sym2.mem_iff.mp (nicholsonOrientation.mk_eq e ▸ hv) with rfl | rfl
  · exact (nicholsonA4_endpoints e he).1
  · exact (nicholsonA4_endpoints e he).2

/-- The Step 4 active edge set induces a spanning tree on `nicholsonS4`. -/
theorem nicholson_step4_isTree :
    ((activeEdgeGraph nicholsonGraph nicholsonA4).induce (nicholsonS4 : Set (Fin 9))).IsTree := by
  obtain ⟨hT, _⟩ := isShortestPathTree_merge_edge nicholsonWeight_isPos
    nicholson_spt_s3 nicholson_spt_t3 (by decide) (by decide) (by decide)
    (nicholsonEdge_coe 2 5 (by decide))
  have hS : ({0, 1, 2} ∪ {4, 5, 7, 8} : Finset (Fin 9)) = nicholsonS4 := by
    ext x; simp [nicholsonS4_def]; omega
  have hA : insert (nicholsonEdge 2 5 (by decide))
      ({nicholsonEdge 0 1 (by decide), nicholsonEdge 1 2 (by decide)} ∪
       {nicholsonEdge 4 7 (by decide), nicholsonEdge 5 8 (by decide),
        nicholsonEdge 7 8 (by decide)}) = nicholsonA4 := by
    ext e; rcases nicholson_edge_eq_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> simp [nicholsonA4_def, nicholsonEdge_eq_iff]
  rwa [hS, hA] at hT

private lemma fin9_cases (v : Fin 9) :
    v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 := by
  fin_cases v <;> decide

private lemma step4_h0S : (0 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
private lemma step4_h1S : (1 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
private lemma step4_h2S : (2 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
private lemma step4_h4S : (4 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
private lemma step4_h5S : (5 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
private lemma step4_h7S : (7 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
private lemma step4_h8S : (8 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]

private def step4_p1 :
    ((activeEdgeGraph nicholsonGraph nicholsonA4).induce (nicholsonS4 : Set (Fin 9))).Walk
      ⟨1, step4_h1S⟩ ⟨0, step4_h0S⟩ :=
  Walk.cons (activeAdj_of_mem (nicholsonEdge 0 1 (by decide)) (by simp [nicholsonA4_def])
    (by rw [nicholsonEdge_coe, Sym2.eq_swap])) Walk.nil

private def step4_p2 :
    ((activeEdgeGraph nicholsonGraph nicholsonA4).induce (nicholsonS4 : Set (Fin 9))).Walk
      ⟨2, step4_h2S⟩ ⟨0, step4_h0S⟩ :=
  Walk.cons (activeAdj_of_mem (nicholsonEdge 1 2 (by decide)) (by simp [nicholsonA4_def])
    (by rw [nicholsonEdge_coe, Sym2.eq_swap])) step4_p1

private def step4_p5 :
    ((activeEdgeGraph nicholsonGraph nicholsonA4).induce (nicholsonS4 : Set (Fin 9))).Walk
      ⟨5, step4_h5S⟩ ⟨0, step4_h0S⟩ :=
  Walk.cons (activeAdj_of_mem (nicholsonEdge 2 5 (by decide)) (by simp [nicholsonA4_def])
    (by rw [nicholsonEdge_coe, Sym2.eq_swap])) step4_p2

private def step4_p8 :
    ((activeEdgeGraph nicholsonGraph nicholsonA4).induce (nicholsonS4 : Set (Fin 9))).Walk
      ⟨8, step4_h8S⟩ ⟨0, step4_h0S⟩ :=
  Walk.cons (activeAdj_of_mem (nicholsonEdge 5 8 (by decide)) (by simp [nicholsonA4_def])
    (by rw [nicholsonEdge_coe, Sym2.eq_swap])) step4_p5

private def step4_p7 :
    ((activeEdgeGraph nicholsonGraph nicholsonA4).induce (nicholsonS4 : Set (Fin 9))).Walk
      ⟨7, step4_h7S⟩ ⟨0, step4_h0S⟩ :=
  Walk.cons (activeAdj_of_mem (nicholsonEdge 7 8 (by decide)) (by simp [nicholsonA4_def])
    (nicholsonEdge_coe 7 8 (by decide))) step4_p8

private def step4_p4 :
    ((activeEdgeGraph nicholsonGraph nicholsonA4).induce (nicholsonS4 : Set (Fin 9))).Walk
      ⟨4, step4_h4S⟩ ⟨0, step4_h0S⟩ :=
  Walk.cons (activeAdj_of_mem (nicholsonEdge 4 7 (by decide)) (by simp [nicholsonA4_def])
    (nicholsonEdge_coe 4 7 (by decide))) step4_p7

private lemma step4_spm_1 (e : nicholsonA4) :
    subsetPathMatrix nicholsonOrientation nicholsonS4 nicholsonA4 nicholson_step4_isTree 0
      step4_h0S e 1 =
      if e.1 = nicholsonEdge 0 1 (by decide) then -1 else 0 := by
  have hp : step4_p1.IsPath := by
    rw [Walk.isPath_def]; simp [step4_p1, Subtype.ext_iff]
  rw [subsetPathMatrix_of_isPath nicholsonOrientation nicholsonA4_endpoints_mem
    nicholson_step4_isTree (by simp [nicholsonS4_def]) step4_h0S step4_h1S hp e]
  dsimp only [step4_p1]
  simp only [walkLiftIncidence_cons, walkLiftIncidence_nil, Pi.add_apply, Pi.zero_apply,
    add_zero]
  rcases e with ⟨e, he⟩
  simp only [nicholsonA4_def, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [stepIndicator_apply, nicholsonEdge_eq_iff]

private lemma step4_spm_2 (e : nicholsonA4) :
    subsetPathMatrix nicholsonOrientation nicholsonS4 nicholsonA4 nicholson_step4_isTree 0
      step4_h0S e 2 =
      if e.1 = nicholsonEdge 0 1 (by decide) ∨ e.1 = nicholsonEdge 1 2 (by decide) then -1
      else 0 := by
  have hp : step4_p2.IsPath := by
    rw [Walk.isPath_def]; simp [step4_p2, step4_p1, Subtype.ext_iff]
  rw [subsetPathMatrix_of_isPath nicholsonOrientation nicholsonA4_endpoints_mem
    nicholson_step4_isTree (by simp [nicholsonS4_def]) step4_h0S step4_h2S hp e]
  dsimp only [step4_p2, step4_p1]
  simp only [walkLiftIncidence_cons, walkLiftIncidence_nil, Pi.add_apply, add_zero]
  rcases e with ⟨e, he⟩
  simp only [nicholsonA4_def, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [stepIndicator_apply, nicholsonEdge_eq_iff]

private lemma step4_spm_5 (e : nicholsonA4) :
    subsetPathMatrix nicholsonOrientation nicholsonS4 nicholsonA4 nicholson_step4_isTree 0
      step4_h0S e 5 =
      if e.1 = nicholsonEdge 0 1 (by decide) ∨ e.1 = nicholsonEdge 1 2 (by decide) ∨
        e.1 = nicholsonEdge 2 5 (by decide) then -1 else 0 := by
  have hp : step4_p5.IsPath := by
    rw [Walk.isPath_def]; simp [step4_p5, step4_p2, step4_p1, Subtype.ext_iff]
  rw [subsetPathMatrix_of_isPath nicholsonOrientation nicholsonA4_endpoints_mem
    nicholson_step4_isTree (by simp [nicholsonS4_def]) step4_h0S step4_h5S hp e]
  dsimp only [step4_p5, step4_p2, step4_p1]
  simp only [walkLiftIncidence_cons, walkLiftIncidence_nil, Pi.add_apply, add_zero]
  rcases e with ⟨e, he⟩
  simp only [nicholsonA4_def, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [stepIndicator_apply, nicholsonEdge_eq_iff]

private lemma step4_spm_8 (e : nicholsonA4) :
    subsetPathMatrix nicholsonOrientation nicholsonS4 nicholsonA4 nicholson_step4_isTree 0
      step4_h0S e 8 =
      if e.1 = nicholsonEdge 0 1 (by decide) ∨ e.1 = nicholsonEdge 1 2 (by decide) ∨
        e.1 = nicholsonEdge 2 5 (by decide) ∨ e.1 = nicholsonEdge 5 8 (by decide) then -1
      else 0 := by
  have hp : step4_p8.IsPath := by
    rw [Walk.isPath_def]; simp [step4_p8, step4_p5, step4_p2, step4_p1, Subtype.ext_iff]
  rw [subsetPathMatrix_of_isPath nicholsonOrientation nicholsonA4_endpoints_mem
    nicholson_step4_isTree (by simp [nicholsonS4_def]) step4_h0S step4_h8S hp e]
  dsimp only [step4_p8, step4_p5, step4_p2, step4_p1]
  simp only [walkLiftIncidence_cons, walkLiftIncidence_nil, Pi.add_apply, add_zero]
  rcases e with ⟨e, he⟩
  simp only [nicholsonA4_def, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [stepIndicator_apply, nicholsonEdge_eq_iff]

private lemma step4_spm_7 (e : nicholsonA4) :
    subsetPathMatrix nicholsonOrientation nicholsonS4 nicholsonA4 nicholson_step4_isTree 0
      step4_h0S e 7 =
      if e.1 = nicholsonEdge 0 1 (by decide) ∨ e.1 = nicholsonEdge 1 2 (by decide) ∨
        e.1 = nicholsonEdge 2 5 (by decide) ∨ e.1 = nicholsonEdge 5 8 (by decide) then -1
      else if e.1 = nicholsonEdge 7 8 (by decide) then 1 else 0 := by
  have hp : step4_p7.IsPath := by
    rw [Walk.isPath_def]
    simp [step4_p7, step4_p8, step4_p5, step4_p2, step4_p1, Subtype.ext_iff]
  rw [subsetPathMatrix_of_isPath nicholsonOrientation nicholsonA4_endpoints_mem
    nicholson_step4_isTree (by simp [nicholsonS4_def]) step4_h0S step4_h7S hp e]
  dsimp only [step4_p7, step4_p8, step4_p5, step4_p2, step4_p1]
  simp only [walkLiftIncidence_cons, walkLiftIncidence_nil, Pi.add_apply, add_zero]
  rcases e with ⟨e, he⟩
  simp only [nicholsonA4_def, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [stepIndicator_apply, nicholsonEdge_eq_iff]

private lemma step4_spm_4 (e : nicholsonA4) :
    subsetPathMatrix nicholsonOrientation nicholsonS4 nicholsonA4 nicholson_step4_isTree 0
      step4_h0S e 4 =
      if e.1 = nicholsonEdge 0 1 (by decide) ∨ e.1 = nicholsonEdge 1 2 (by decide) ∨
        e.1 = nicholsonEdge 2 5 (by decide) ∨ e.1 = nicholsonEdge 5 8 (by decide) then -1
      else if e.1 = nicholsonEdge 7 8 (by decide) ∨ e.1 = nicholsonEdge 4 7 (by decide) then 1
      else 0 := by
  have hp : step4_p4.IsPath := by
    rw [Walk.isPath_def]
    simp [step4_p4, step4_p7, step4_p8, step4_p5, step4_p2, step4_p1, Subtype.ext_iff]
  rw [subsetPathMatrix_of_isPath nicholsonOrientation nicholsonA4_endpoints_mem
    nicholson_step4_isTree (by simp [nicholsonS4_def]) step4_h0S step4_h4S hp e]
  dsimp only [step4_p4, step4_p7, step4_p8, step4_p5, step4_p2, step4_p1]
  simp only [walkLiftIncidence_cons, walkLiftIncidence_nil, Pi.add_apply, add_zero]
  rcases e with ⟨e, he⟩
  simp only [nicholsonA4_def, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [stepIndicator_apply, nicholsonEdge_eq_iff]

private lemma step4_treeSubtree_eq (e : nicholsonA4) :
    treeSubtree nicholsonOrientation nicholsonS4 nicholsonA4 nicholson_step4_isTree 0
      (by simp [nicholsonS4_def]) e =
      if e.1 = nicholsonEdge 0 1 (by decide) then {1, 2, 4, 5, 7, 8}
      else if e.1 = nicholsonEdge 1 2 (by decide) then {2, 4, 5, 7, 8}
      else if e.1 = nicholsonEdge 2 5 (by decide) then {4, 5, 7, 8}
      else if e.1 = nicholsonEdge 5 8 (by decide) then {4, 7, 8}
      else if e.1 = nicholsonEdge 7 8 (by decide) then {4, 7}
      else {4} := by
  have hm1 := step4_spm_1 e
  have hm2 := step4_spm_2 e
  have hm5 := step4_spm_5 e
  have hm8 := step4_spm_8 e
  have hm7 := step4_spm_7 e
  have hm4 := step4_spm_4 e
  rcases e with ⟨e, he⟩
  simp only [nicholsonA4_def, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · ext v; rcases fin9_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (refine iff_of_false (fun h ↦ ?_) ?_
         · have hs := treeSubtree_subset _ _ _ _ _ _ _ h
           simp [nicholsonS4_def] at hs
         · split_ifs <;> decide)
      | (refine iff_of_false (root_notMem_treeSubtree _ _ _ _ _ _ _) ?_
         split_ifs <;> decide)
      | (rw [mem_treeSubtree_iff]
         first | rw [hm1] | rw [hm2] | rw [hm5] | rw [hm8] | rw [hm7] | rw [hm4]
         simp [nicholsonS4_def, nicholsonEdge_eq_iff])

private lemma step4_treeAwaySign_eq (e : nicholsonA4) :
    treeAwaySign nicholsonOrientation nicholsonS4 nicholsonA4 nicholson_step4_isTree 0
      (by simp [nicholsonS4_def]) e =
      if e.1 = nicholsonEdge 4 7 (by decide) ∨ e.1 = nicholsonEdge 7 8 (by decide) then -1
      else 1 := by
  rcases e with ⟨e, he⟩
  simp only [nicholsonA4_def, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [treeAwaySign_def]
    simp only [nicholsonOrientation_dst_edge, nicholsonOrientation_src_edge,
      show max (0 : Fin 9) 1 = 1 from rfl, step4_spm_1]
    simp [nicholsonEdge_eq_iff]
  · rw [treeAwaySign_def]
    simp only [nicholsonOrientation_dst_edge, nicholsonOrientation_src_edge,
      show max (1 : Fin 9) 2 = 2 from rfl, step4_spm_2]
    simp [nicholsonEdge_eq_iff]
  · rw [treeAwaySign_def]
    simp only [nicholsonOrientation_dst_edge, nicholsonOrientation_src_edge,
      show max (2 : Fin 9) 5 = 5 from rfl, step4_spm_5]
    simp [nicholsonEdge_eq_iff]
  · rw [treeAwaySign_def]
    simp only [nicholsonOrientation_dst_edge, nicholsonOrientation_src_edge,
      show max (4 : Fin 9) 7 = 7 from rfl, step4_spm_7,
      show min (4 : Fin 9) 7 = 4 from rfl, step4_spm_4]
    simp [nicholsonEdge_eq_iff]
  · rw [treeAwaySign_def]
    simp only [nicholsonOrientation_dst_edge, nicholsonOrientation_src_edge,
      show max (5 : Fin 9) 8 = 8 from rfl, step4_spm_8]
    simp [nicholsonEdge_eq_iff]
  · rw [treeAwaySign_def]
    simp only [nicholsonOrientation_dst_edge, nicholsonOrientation_src_edge,
      show max (7 : Fin 9) 8 = 8 from rfl, step4_spm_8,
      show min (7 : Fin 9) 8 = 7 from rfl, step4_spm_7]
    simp [nicholsonEdge_eq_iff]

private def step4EdgeFin (i : Fin 6) : nicholsonA4 :=
  match i with
  | 0 => ⟨nicholsonEdge 0 1 (by decide), by simp [nicholsonA4_def]⟩
  | 1 => ⟨nicholsonEdge 1 2 (by decide), by simp [nicholsonA4_def]⟩
  | 2 => ⟨nicholsonEdge 2 5 (by decide), by simp [nicholsonA4_def]⟩
  | 3 => ⟨nicholsonEdge 4 7 (by decide), by simp [nicholsonA4_def]⟩
  | 4 => ⟨nicholsonEdge 5 8 (by decide), by simp [nicholsonA4_def]⟩
  | 5 => ⟨nicholsonEdge 7 8 (by decide), by simp [nicholsonA4_def]⟩

private lemma step4EdgeFin_bijective : Function.Bijective step4EdgeFin := by
  refine ⟨fun i j h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [step4EdgeFin, nicholsonEdge_eq_iff]
  · simp only [nicholsonA4_def, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩

private lemma step4_sum_eq (f : nicholsonA4 → ℝ) :
    ∑ e : nicholsonA4, f e =
      f (step4EdgeFin 0) + f (step4EdgeFin 1) + f (step4EdgeFin 2) +
        f (step4EdgeFin 3) + f (step4EdgeFin 4) + f (step4EdgeFin 5) := by
  rw [← (Equiv.ofBijective step4EdgeFin step4EdgeFin_bijective).sum_comp, Fin.sum_univ_six]
  simp only [Equiv.ofBijective_apply]

private lemma step4_signedPot_eq (v : Fin 9) (hv : v ∈ nicholsonS4) :
    singleTreeSignedPot nicholsonOrientation nicholsonWeight nicholsonS4 nicholsonA4
      nicholson_step4_isTree 0 (by simp [nicholsonS4_def]) (fun _ ↦ 1) v =
      ![0, 3, 4, 0, 5, 6, 0, 6, 8] v := by
  rw [singleTreeSignedPot_def, step4_sum_eq]
  simp only [subsetPathMatrix_eq_ite_treeSubtree nicholsonOrientation nicholsonS4 nicholsonA4
    nicholsonA4_endpoints nicholson_step4_isTree 0 (by simp [nicholsonS4_def]),
    step4_treeSubtree_eq, step4_treeAwaySign_eq, mul_one]
  fin_cases v
  all_goals first
    | (simp [nicholsonS4_def] at hv; done)
    | (simp [step4EdgeFin, nicholsonEdge_eq_iff, nicholsonWeight_def]; done)
    | (simp [step4EdgeFin, nicholsonEdge_eq_iff, nicholsonWeight_def]; norm_num)

private lemma step4_sum_signedPot :
    ∑ v ∈ nicholsonS4, singleTreeSignedPot nicholsonOrientation nicholsonWeight nicholsonS4
      nicholsonA4 nicholson_step4_isTree 0 (by simp [nicholsonS4_def]) (fun _ ↦ 1) v = 32 := by
  rw [Finset.sum_congr rfl step4_signedPot_eq]
  simp [nicholsonS4_def]; norm_num

/-- Unique shortest walk `0-1-2-5-8` (`1-2-3-6-9`) in Nicholson's graph. -/
def nicholsonShortestWalk : nicholsonGraph.Walk 0 8 :=
  Walk.cons (by decide : nicholsonGraph.Adj 0 1)
    (Walk.cons (by decide : nicholsonGraph.Adj 1 2)
      (Walk.cons (by decide : nicholsonGraph.Adj 2 5)
        (Walk.cons (by decide : nicholsonGraph.Adj 5 8) Walk.nil)))

private lemma step4_walkIncidence_eq (e : nicholsonGraph.edgeSet) :
    walkIncidence nicholsonOrientation
        ((treeUniquePath nicholson_step4_isTree ⟨0, (by simp [nicholsonS4_def])⟩
            ⟨8, (by simp [nicholsonS4_def])⟩).map
          (inducedActiveHom nicholsonGraph nicholsonS4 nicholsonA4)) e =
      walkIncidence nicholsonOrientation nicholsonShortestWalk e := by
  have h0S : (0 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
  have h1S : (1 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
  have h2S : (2 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
  have h5S : (5 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
  have h8S : (8 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
  let p58 : ((activeEdgeGraph nicholsonGraph nicholsonA4).induce (nicholsonS4 : Set (Fin 9))).Walk
      ⟨5, h5S⟩ ⟨8, h8S⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 5 8 (by decide)) (by simp [nicholsonA4_def])
      (nicholsonEdge_coe 5 8 (by decide))) Walk.nil
  let p28 : ((activeEdgeGraph nicholsonGraph nicholsonA4).induce (nicholsonS4 : Set (Fin 9))).Walk
      ⟨2, h2S⟩ ⟨8, h8S⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 2 5 (by decide)) (by simp [nicholsonA4_def])
      (nicholsonEdge_coe 2 5 (by decide))) p58
  let p18 : ((activeEdgeGraph nicholsonGraph nicholsonA4).induce (nicholsonS4 : Set (Fin 9))).Walk
      ⟨1, h1S⟩ ⟨8, h8S⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 1 2 (by decide)) (by simp [nicholsonA4_def])
      (nicholsonEdge_coe 1 2 (by decide))) p28
  let p08 : ((activeEdgeGraph nicholsonGraph nicholsonA4).induce (nicholsonS4 : Set (Fin 9))).Walk
      ⟨0, h0S⟩ ⟨8, h8S⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 0 1 (by decide)) (by simp [nicholsonA4_def])
      (nicholsonEdge_coe 0 1 (by decide))) p18
  have hp : p08.IsPath := by
    rw [Walk.isPath_def]
    simp [p08, p18, p28, p58, Subtype.ext_iff]
  rw [treeUniquePath_eq_of_isPath nicholson_step4_isTree hp]
  have hmap : ∀ (u : (nicholsonS4 : Set (Fin 9))),
      inducedActiveHom nicholsonGraph nicholsonS4 nicholsonA4 u = u.1 :=
    inducedActiveHom_apply_of_isTree nicholsonA4_endpoints_mem nicholson_step4_isTree
      (by simp [nicholsonS4_def])
  dsimp only [p08, p18, p28, p58]
  simp only [Walk.map_cons, Walk.map_nil, walkIncidence_cons, walkIncidence_nil, hmap,
    nicholsonShortestWalk]

private lemma step4_larsA_eq (e : nicholsonA4) :
    larsA nicholsonOrientation nicholsonWeight 0 8 nicholsonA4 e =
      if e.1 = nicholsonEdge 0 1 (by decide) then 3
      else if e.1 = nicholsonEdge 1 2 (by decide) then 1
      else if e.1 = nicholsonEdge 2 5 (by decide) then 2
      else if e.1 = nicholsonEdge 5 8 (by decide) then 2
      else 0 := by
  rw [singleTree_larsA_eq nicholsonOrientation nicholsonWeight_isPos nicholsonS4 nicholsonA4
    nicholsonA4_endpoints nicholson_step4_isTree 0 8 (by simp [nicholsonS4_def])
    (by simp [nicholsonS4_def]) e, step4_walkIncidence_eq]
  rcases e with ⟨e, he⟩
  simp only [nicholsonA4_def, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [nicholsonShortestWalk, stepIndicator_apply, nicholsonEdge_eq_iff, nicholsonWeight_def]

private lemma step4_larsB_eq (e : nicholsonA4) :
    larsB nicholsonOrientation nicholsonWeight nicholsonA4 (fun _ ↦ 1) e =
      if e.1 = nicholsonEdge 0 1 (by decide) then 96 / 7
      else if e.1 = nicholsonEdge 1 2 (by decide) then 43 / 7
      else if e.1 = nicholsonEdge 2 5 (by decide) then 94 / 7
      else if e.1 = nicholsonEdge 5 8 (by decide) then 74 / 7
      else if e.1 = nicholsonEdge 7 8 (by decide) then -26 / 7
      else -3 / 7 := by
  have hsub_sum :
      ∑ v ∈ treeSubtree nicholsonOrientation nicholsonS4 nicholsonA4 nicholson_step4_isTree 0
          (by simp [nicholsonS4_def]) e,
        singleTreeSignedPot nicholsonOrientation nicholsonWeight nicholsonS4 nicholsonA4
          nicholson_step4_isTree 0 (by simp [nicholsonS4_def]) (fun _ ↦ 1) v =
      ∑ v ∈ treeSubtree nicholsonOrientation nicholsonS4 nicholsonA4 nicholson_step4_isTree 0
          (by simp [nicholsonS4_def]) e,
        ![0, 3, 4, 0, 5, 6, 0, 6, 8] v :=
    Finset.sum_congr rfl fun v hv ↦ step4_signedPot_eq v (treeSubtree_subset _ _ _ _ _ _ _ hv)
  rw [singleTree_larsB_eq nicholsonOrientation nicholsonWeight_isPos nicholsonS4 nicholsonA4
    nicholsonA4_endpoints nicholson_step4_isTree 0 (by simp [nicholsonS4_def]) (fun _ ↦ 1) e,
    hsub_sum, step4_sum_signedPot, step4_treeAwaySign_eq, step4_treeSubtree_eq,
    show (nicholsonS4.card : ℝ) = 7 by simp [nicholsonS4_def]]
  rcases e with ⟨e, he⟩
  simp only [nicholsonA4_def, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [nicholsonEdge_eq_iff, nicholsonEdge_weight, nicholsonWeight_def, Sym2.eq_iff,
      Finset.mem_insert, Finset.mem_singleton, or_true, true_or, or_false, false_or, ↓reduceIte,
      Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton,
      Fin.reduceEq, not_false_eq_true, and_self, or_self]
    norm_num

/-- Step 4 LARS breakpoint on Nicholson's graph: `λ₅ = 0` (the algorithm terminates). -/
theorem nicholson_step4_larsNextBreak_eq_zero :
    larsNextBreak nicholsonOrientation nicholsonWeight 0 8 nicholsonA4 (fun _ ↦ 1)
      ((7 / 47 : ℝ) : WithTop ℝ) = 0 := by
  refine le_antisymm ?_ (larsNextBreak_nonneg _ _ _ _ _ _ _)
  rw [larsNextBreak_def]
  refine max_le ((larsNextJoin_le_iff _ _ _ _ _ _ _).mpr ⟨le_rfl, fun e _ ↦ ?_⟩)
    ((larsNextCross_le_iff _ _ _ _ _ _ _).mpr ⟨le_rfl, fun e ↦ ?_⟩)
  · rw [singleTree_larsJoinTime_eq_zero nicholsonOrientation nicholsonWeight_isPos nicholsonS4
      nicholsonA4 nicholsonA4_endpoints nicholson_step4_isTree 0 8
      (by simp [nicholsonS4_def]) (by simp [nicholsonS4_def])]
  · rw [larsCrossTime_def]; dsimp only
    rw [step4_larsA_eq e, step4_larsB_eq e]
    rcases e with ⟨e, he⟩
    simp only [nicholsonA4_def, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [↓reduceIte, WithTop.coe_lt_coe]
      split_ifs <;> first | exact le_rfl | (exfalso; norm_num at *)

/-- Exact piecewise-linear Step 4 LARS solution path `β(λ)` on `(0, 7/47]` (Figure 1(g)). -/
theorem nicholson_step4_larsBeta_eq (lam : ℝ) (e : nicholsonGraph.edgeSet) :
    larsBeta nicholsonOrientation nicholsonWeight 0 8 nicholsonA4 (fun _ ↦ 1) lam e =
      if e = nicholsonEdge 0 1 (by decide) then 3 - (96 / 7 : ℝ) * lam
      else if e = nicholsonEdge 1 2 (by decide) then 1 - (43 / 7 : ℝ) * lam
      else if e = nicholsonEdge 2 5 (by decide) then 2 - (94 / 7 : ℝ) * lam
      else if e = nicholsonEdge 5 8 (by decide) then 2 - (74 / 7 : ℝ) * lam
      else if e = nicholsonEdge 7 8 (by decide) then (26 / 7 : ℝ) * lam
      else if e = nicholsonEdge 4 7 (by decide) then (3 / 7 : ℝ) * lam
      else 0 := by
  by_cases he : e ∈ nicholsonA4
  · rw [larsBeta_apply_mem _ _ _ _ _ _ _ he, larsBetaActive_apply,
      step4_larsA_eq ⟨e, he⟩, step4_larsB_eq ⟨e, he⟩]
    simp only [nicholsonA4_def, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp [nicholsonEdge_eq_iff]; ring
  · rw [larsBeta_apply_not_mem _ _ _ _ _ _ _ he]
    rcases nicholson_edge_eq_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; apply he; simp [nicholsonA4_def, nicholsonEdge_eq_iff]; done)
      | simp [nicholsonEdge_eq_iff]

/-- Global Lasso optimality and uniqueness of Step 4 `larsBeta` for all `λ ∈ (0, 7/47]` on
Nicholson's graph. -/
theorem nicholson_step4_isLassoMinimizer {lam : ℝ} (h0 : 0 < lam) (hhi : lam ≤ 7 / 47) :
    IsLassoMinimizer nicholsonOrientation nicholsonWeight 0 8 lam
        (larsBeta nicholsonOrientation nicholsonWeight 0 8 nicholsonA4 (fun _ ↦ 1) lam) ∧
      (∀ β' : nicholsonGraph.edgeSet → ℝ,
        IsLassoMinimizer nicholsonOrientation nicholsonWeight 0 8 lam β' →
          β' = larsBeta nicholsonOrientation nicholsonWeight 0 8 nicholsonA4 (fun _ ↦ 1) lam) := by
  have hD := activeIncidence_mulVec_injective_of_singleTree nicholsonOrientation nicholsonS4
    nicholsonA4 nicholsonA4_endpoints nicholson_step4_isTree
  have hres : ∀ v : Fin 9,
      (demandVec (0 : Fin 9) 8 - scaledIncidence nicholsonOrientation nicholsonWeight *ᵥ
        larsBeta nicholsonOrientation nicholsonWeight 0 8 nicholsonA4 (fun _ ↦ 1) lam) v =
      lam * (if v ∈ nicholsonS4 then
        (32 / 7 : ℝ) - ![0, 3, 4, 0, 5, 6, 0, 6, 8] v else 0) := fun v ↦ by
    rw [Pi.sub_apply, scaledIncidence_mulVec_larsBeta, larsBetaActive_def, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      singleTree_Qa_eq_y nicholsonOrientation nicholsonWeight_isPos nicholsonS4 nicholsonA4
        nicholsonA4_endpoints nicholson_step4_isTree 0 8
        (by simp [nicholsonS4_def]) (by simp [nicholsonS4_def]),
      sub_sub_cancel,
      singleTree_Qb_eq nicholsonOrientation nicholsonWeight_isPos nicholsonS4 nicholsonA4
        nicholsonA4_endpoints nicholson_step4_isTree 0 (by simp [nicholsonS4_def]) (fun _ ↦ 1) v,
      step4_sum_signedPot, show (nicholsonS4.card : ℝ) = 7 by simp [nicholsonS4_def]]
    by_cases hv : v ∈ nicholsonS4
    · simp only [hv, ↓reduceIte, step4_signedPot_eq v hv]; ring
    · simp [hv]
  have hinact : ∀ e : nicholsonGraph.edgeSet, e ∉ nicholsonA4 →
      |((scaledIncidence nicholsonOrientation nicholsonWeight)ᵀ *ᵥ (demandVec 0 8 -
        scaledIncidence nicholsonOrientation nicholsonWeight *ᵥ
          larsBeta nicholsonOrientation nicholsonWeight 0 8 nicholsonA4 (fun _ ↦ 1) lam)) e| <
        lam := fun e he ↦ by
    rw [transpose_scaledIncidence_mulVec nicholsonOrientation, hres, hres, abs_mul,
      abs_of_pos (inv_pos.mpr (edgeWeight_pos nicholsonOrientation nicholsonWeight_isPos e)),
      ← mul_sub, abs_mul, abs_of_pos h0, mul_assoc]
    rcases nicholson_edge_eq_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (exfalso; apply he; simp [nicholsonA4_def, nicholsonEdge_eq_iff]; done)
      | (simp [nicholsonWeight_def, nicholsonS4_def]; linarith)
  have hmin : IsLassoMinimizer nicholsonOrientation nicholsonWeight 0 8 lam
      (larsBeta nicholsonOrientation nicholsonWeight 0 8 nicholsonA4 (fun _ ↦ 1) lam) := by
    rw [isLassoMinimizer_iff_isLassoKKT h0.le, isLassoKKT_iff_pointwise h0.le]
    intro e
    by_cases he : e ∈ nicholsonA4
    · have hakt := active_kkt_eq_of_injective nicholsonOrientation nicholsonWeight_isPos 0 8
        nicholsonA4 hD (fun _ ↦ 1) lam ⟨e, he⟩
      rw [mul_one] at hakt
      have hnonneg : 0 ≤ larsBeta nicholsonOrientation nicholsonWeight 0 8 nicholsonA4
          (fun _ ↦ 1) lam e := by
        rw [nicholson_step4_larsBeta_eq]
        simp only [nicholsonA4_def, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp [nicholsonEdge_eq_iff]; linarith
      refine ⟨fun _ ↦ hakt, fun hneg ↦ by linarith, fun _ ↦ ?_⟩
      rw [hakt, abs_of_pos h0]
    · refine ⟨fun hpos ↦ by rw [larsBeta_apply_not_mem _ _ _ _ _ _ _ he] at hpos; linarith,
        fun hneg ↦ by rw [larsBeta_apply_not_mem _ _ _ _ _ _ _ he] at hneg; linarith,
        fun _ ↦ (hinact e he).le⟩
  refine ⟨hmin, fun β' hβ' ↦ ?_⟩
  have heqE : equicorrSet (scaledIncidence nicholsonOrientation nicholsonWeight)
      (demandVec (0 : Fin 9) 8) lam
      (larsBeta nicholsonOrientation nicholsonWeight 0 8 nicholsonA4 (fun _ ↦ 1) lam) =
      nicholsonA4 := by
    ext e; rw [mem_equicorrSet]; constructor
    · intro h; by_contra he; linarith [hinact e he]
    · intro he
      rw [active_kkt_eq_of_injective nicholsonOrientation nicholsonWeight_isPos 0 8
        nicholsonA4 hD (fun _ ↦ 1) lam ⟨e, he⟩, mul_one, abs_of_pos h0]
  have hinjQ : Function.Injective (activeScaledIncidence nicholsonOrientation
      nicholsonWeight nicholsonA4).mulVec :=
    activeScaledIncidence_mulVec_injective_of_isAcyclic nicholsonOrientation
      nicholsonWeight_isPos nicholsonA4
      (activeEdgeGraph_isAcyclic_of_singleTree nicholsonOrientation nicholsonS4 nicholsonA4
        nicholsonA4_endpoints nicholson_step4_isTree)
  have hinjE : Function.Injective
      ((scaledIncidence nicholsonOrientation nicholsonWeight).submatrix id
        (Subtype.val : equicorrSet (scaledIncidence nicholsonOrientation nicholsonWeight)
          (demandVec (0 : Fin 9) 8) lam
          (larsBeta nicholsonOrientation nicholsonWeight 0 8 nicholsonA4 (fun _ ↦ 1) lam) →
          nicholsonGraph.edgeSet)).mulVec := by
    rw [heqE, ← activeScaledIncidence_def]; exact hinjQ
  exact lasso_unique_of_equicorr_injective h0
    (Eq.mp (isLassoMinimizer_def _ _ _ _ _ _) hmin) hinjE β'
    (Eq.mp (isLassoMinimizer_def _ _ _ _ _ _) hβ')

/-- As `λ → 0⁺`, any Lasso minimizer path `β(λ)` on Nicholson's graph converges to `W x^{(p)}`,
recovering the unique shortest path `p = 0-1-2-5-8` (`1-2-3-6-9`). -/
theorem nicholson_step4_tendsto_shortestPath {β : ℝ → nicholsonGraph.edgeSet → ℝ}
    (hβ : ∀ lam : ℝ, 0 < lam →
      IsLassoMinimizer nicholsonOrientation nicholsonWeight 0 8 lam (β lam)) :
    nicholsonShortestWalk.IsPath ∧
      nicholsonShortestWalk.weight nicholsonWeight =
        nicholsonGraph.weightedDist nicholsonWeight 0 8 ∧
      Tendsto β (𝓝[>] (0 : ℝ)) (𝓝 fun e ↦
        edgeWeight nicholsonOrientation nicholsonWeight e *
          walkIncidence nicholsonOrientation nicholsonShortestWalk e) := by
  refine ⟨by dsimp only [nicholsonShortestWalk]; rw [Walk.isPath_def]; decide, ?_, ?_⟩
  · dsimp only [nicholsonShortestWalk]
    rw [nicholson_weightedDist_zero]
    simp [nicholsonWeight_def]; norm_num
  · have hev : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
        larsBeta nicholsonOrientation nicholsonWeight 0 8 nicholsonA4 (fun _ ↦ 1) lam = β lam := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 7 / 47)] with lam ⟨h0, hlt⟩
      exact (nicholson_step4_isLassoMinimizer h0 hlt.le).2 (β lam) (hβ lam h0) |>.symm
    refine Tendsto.congr' hev ?_
    rw [tendsto_pi_nhds]
    intro e
    simp_rw [nicholson_step4_larsBeta_eq]
    have hW_walk :
        edgeWeight nicholsonOrientation nicholsonWeight e *
            walkIncidence nicholsonOrientation nicholsonShortestWalk e =
          if e = nicholsonEdge 0 1 (by decide) then (3 : ℝ)
          else if e = nicholsonEdge 1 2 (by decide) then 1
          else if e = nicholsonEdge 2 5 (by decide) then 2
          else if e = nicholsonEdge 5 8 (by decide) then 2
          else if e = nicholsonEdge 7 8 (by decide) then 0
          else if e = nicholsonEdge 4 7 (by decide) then 0
          else 0 := by
      rcases nicholson_edge_eq_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;>
      · simp [nicholsonShortestWalk, stepIndicator_apply, nicholsonEdge_eq_iff,
          nicholsonWeight_def]
    rw [hW_walk]
    split_ifs <;>
    · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (ContinuousAt.tendsto (by fun_prop)).trans_eq (by ring)

end NicholsonStep4

end Papers.arxiv_2005_09152
