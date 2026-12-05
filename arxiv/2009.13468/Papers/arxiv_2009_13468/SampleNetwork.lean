module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Samitha Samaranayake,
   "Shareability Network Based Decomposition Approach for Solving Large-scale Single School
   Routing Problems", arXiv:2009.13468v2, https://arxiv.org/abs/2009.13468, DOI:
   https://doi.org/10.1016/j.trc.2022.103691. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_13468.RoadNetwork

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Five-Vertex Road-Network Witness

Non-degenerate sparse asymmetric 5-vertex directed road network (`0` = depot, `1` = student 1,
`2` = student 2, `3` = candidate stop, `4` = school) with non-uniform arc distances and travel
times and nontrivial multi-hop shortest paths (`1 → 3 → 2` strictly beats direct arc `1 → 2`;
`3 → 2 → 4` strictly beats direct arc `3 → 4`), reused across intended-domain non-vacuity and
separating witnesses in the SSRP formalization.

## Main declarations

- `sampleRoadAdj`, `sampleRoadQuiver`, `instFiniteHomSampleRoadQuiver`, `sampleArcDist`,
  `sampleArcTime`, `sampleRoadNetwork`.
- `isStronglyConnected_sampleRoadQuiver`, `sampleRoadNetwork_roadDist`,
  `sampleRoadNetwork_roadTime`, `sampleRoadNetwork_nontrivial_shortestPaths`.

## Source correspondence

- `main.tex` (`arXiv:2009.13468v2`, Section 3, `\label{sec:problem}`,
  lines 386–415; Section 4, lines 457–828).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2009_13468

section SampleRoadWitness

/-- Directed adjacency predicate for a sparse asymmetric 5-vertex road network
(`0` = depot, `1` = student 1, `2` = student 2, `3` = stop, `4` = school). -/
def sampleRoadAdj (u v : Fin 5) : Bool :=
  (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨
  (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
  (u = 2 ∧ v = 4) ∨
  (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨
  (u = 4 ∧ v = 0)

/-- Concrete `Fin 5` road-network quiver instance. -/
@[instance_reducible]
def sampleRoadQuiver : Quiver (Fin 5) where
  Hom u v := PLift (sampleRoadAdj u v = true)

section SampleRoadInstance
attribute [local instance] sampleRoadQuiver

/-- Every hom type in `sampleRoadQuiver` is finite. -/
scoped instance instFiniteHomSampleRoadQuiver (u v : Fin 5) : Finite (u ⟶ v) := by
  change Finite (PLift (sampleRoadAdj u v = true))
  infer_instance

/-- Concrete arc distance table on `sampleRoadQuiver` with non-uniform edge lengths. -/
def sampleArcDist {u v : Fin 5} (_ : u ⟶ v) : ℝ :=
  match u.1, v.1 with
  | 0, 1 => 3
  | 0, 3 => 2
  | 1, 2 => 4
  | 1, 3 => 1
  | 2, 4 => 3
  | 3, 2 => 2
  | 3, 4 => 6
  | 4, 0 => 5
  | _, _ => 0

/-- Concrete arc travel-time table on `sampleRoadQuiver` with non-uniform travel times. -/
def sampleArcTime {u v : Fin 5} (_ : u ⟶ v) : ℝ :=
  match u.1, v.1 with
  | 0, 1 => 4
  | 0, 3 => 3
  | 1, 2 => 5
  | 1, 3 => 2
  | 2, 4 => 4
  | 3, 2 => 2
  | 3, 4 => 8
  | 4, 0 => 6
  | _, _ => 0

private lemma sampleRoadAdj_cases {u v : Fin 5} (h : sampleRoadAdj u v = true) :
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨
    (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨
    (u = 2 ∧ v = 4) ∨
    (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨
    (u = 4 ∧ v = 0) := by
  simpa [sampleRoadAdj] using h

/-- Non-degenerate 5-vertex `RoadNetwork` witness with direct shortcuts beaten by multi-hop
routes (`1 → 3 → 2` beats `1 → 2`; `3 → 2 → 4` beats `3 → 4`). -/
def sampleRoadNetwork : RoadNetwork (Fin 5) where
  arcDist := sampleArcDist
  arcTime := sampleArcTime
  arcDist_nonneg e := by
    rcases sampleRoadAdj_cases e.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [sampleArcDist]
  arcTime_nonneg e := by
    rcases sampleRoadAdj_cases e.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [sampleArcTime]

@[simp, grind =]
lemma sampleRoadNetwork_arcDist {u v : Fin 5} (e : u ⟶ v) :
    sampleRoadNetwork.arcDist e = sampleArcDist e := rfl

@[simp, grind =]
lemma sampleRoadNetwork_arcTime {u v : Fin 5} (e : u ⟶ v) :
    sampleRoadNetwork.arcTime e = sampleArcTime e := rfl

private def sampleArc_01 : (0 : Fin 5) ⟶ 1 := ⟨by decide⟩
private def sampleArc_03 : (0 : Fin 5) ⟶ 3 := ⟨by decide⟩
private def sampleArc_13 : (1 : Fin 5) ⟶ 3 := ⟨by decide⟩
private def sampleArc_32 : (3 : Fin 5) ⟶ 2 := ⟨by decide⟩
private def sampleArc_24 : (2 : Fin 5) ⟶ 4 := ⟨by decide⟩
private def sampleArc_40 : (4 : Fin 5) ⟶ 0 := ⟨by decide⟩

/-- `sampleRoadQuiver` is strongly connected via the Hamiltonian directed cycle
`0 → 1 → 3 → 2 → 4 → 0`. -/
theorem isStronglyConnected_sampleRoadQuiver : Quiver.IsStronglyConnected (Fin 5) := by
  intro i j
  have h01 : Nonempty (Quiver.Path (0 : Fin 5) 1) := ⟨sampleArc_01.toPath⟩
  have h13 : Nonempty (Quiver.Path (1 : Fin 5) 3) := ⟨sampleArc_13.toPath⟩
  have h32 : Nonempty (Quiver.Path (3 : Fin 5) 2) := ⟨sampleArc_32.toPath⟩
  have h24 : Nonempty (Quiver.Path (2 : Fin 5) 4) := ⟨sampleArc_24.toPath⟩
  have h40 : Nonempty (Quiver.Path (4 : Fin 5) 0) := ⟨sampleArc_40.toPath⟩
  have h03 : Nonempty (Quiver.Path (0 : Fin 5) 3) := ⟨h01.some.comp h13.some⟩
  have h02 : Nonempty (Quiver.Path (0 : Fin 5) 2) := ⟨h03.some.comp h32.some⟩
  have h04 : Nonempty (Quiver.Path (0 : Fin 5) 4) := ⟨h02.some.comp h24.some⟩
  have h12 : Nonempty (Quiver.Path (1 : Fin 5) 2) := ⟨h13.some.comp h32.some⟩
  have h14 : Nonempty (Quiver.Path (1 : Fin 5) 4) := ⟨h12.some.comp h24.some⟩
  have h10 : Nonempty (Quiver.Path (1 : Fin 5) 0) := ⟨h14.some.comp h40.some⟩
  have h34 : Nonempty (Quiver.Path (3 : Fin 5) 4) := ⟨h32.some.comp h24.some⟩
  have h30 : Nonempty (Quiver.Path (3 : Fin 5) 0) := ⟨h34.some.comp h40.some⟩
  have h31 : Nonempty (Quiver.Path (3 : Fin 5) 1) := ⟨h30.some.comp h01.some⟩
  have h20 : Nonempty (Quiver.Path (2 : Fin 5) 0) := ⟨h24.some.comp h40.some⟩
  have h21 : Nonempty (Quiver.Path (2 : Fin 5) 1) := ⟨h20.some.comp h01.some⟩
  have h23 : Nonempty (Quiver.Path (2 : Fin 5) 3) := ⟨h20.some.comp h03.some⟩
  have h41 : Nonempty (Quiver.Path (4 : Fin 5) 1) := ⟨h40.some.comp h01.some⟩
  have h43 : Nonempty (Quiver.Path (4 : Fin 5) 3) := ⟨h40.some.comp h03.some⟩
  have h42 : Nonempty (Quiver.Path (4 : Fin 5) 2) := ⟨h40.some.comp h02.some⟩
  fin_cases i <;> fin_cases j <;> first
    | exact ⟨Quiver.Path.nil⟩
    | exact h01 | exact h03 | exact h02 | exact h04
    | exact h13 | exact h12 | exact h14 | exact h10
    | exact h32 | exact h34 | exact h30 | exact h31
    | exact h24 | exact h20 | exact h21 | exact h23
    | exact h40 | exact h41 | exact h43 | exact h42

private def sampleRoadDistTable (u v : Fin 5) : ℝ :=
  match u.1, v.1 with
  | 0, 0 => 0  | 0, 1 => 3  | 0, 2 => 4  | 0, 3 => 2  | 0, 4 => 7
  | 1, 0 => 11 | 1, 1 => 0  | 1, 2 => 3  | 1, 3 => 1  | 1, 4 => 6
  | 2, 0 => 8  | 2, 1 => 11 | 2, 2 => 0  | 2, 3 => 10 | 2, 4 => 3
  | 3, 0 => 10 | 3, 1 => 13 | 3, 2 => 2  | 3, 3 => 0  | 3, 4 => 5
  | 4, 0 => 5  | 4, 1 => 8  | 4, 2 => 9  | 4, 3 => 7  | 4, 4 => 0
  | _, _ => 0

private def sampleRoadTimeTable (u v : Fin 5) : ℝ :=
  match u.1, v.1 with
  | 0, 0 => 0  | 0, 1 => 4  | 0, 2 => 5  | 0, 3 => 3  | 0, 4 => 9
  | 1, 0 => 14 | 1, 1 => 0  | 1, 2 => 4  | 1, 3 => 2  | 1, 4 => 8
  | 2, 0 => 10 | 2, 1 => 14 | 2, 2 => 0  | 2, 3 => 13 | 2, 4 => 4
  | 3, 0 => 12 | 3, 1 => 16 | 3, 2 => 2  | 3, 3 => 0  | 3, 4 => 6
  | 4, 0 => 6  | 4, 1 => 10 | 4, 2 => 11 | 4, 3 => 9  | 4, 4 => 0
  | _, _ => 0

private lemma sampleRoadDistTable_feasible (s : Fin 5) :
    Quiver.IsFeasiblePotential sampleRoadNetwork.arcDist (sampleRoadDistTable s) := by
  intro u v e
  change sampleRoadDistTable s v - sampleRoadDistTable s u ≤ sampleArcDist e
  rcases sampleRoadAdj_cases e.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases s <;> norm_num [sampleRoadDistTable, sampleArcDist]

private lemma sampleRoadTimeTable_feasible (s : Fin 5) :
    Quiver.IsFeasiblePotential sampleRoadNetwork.arcTime (sampleRoadTimeTable s) := by
  intro u v e
  change sampleRoadTimeTable s v - sampleRoadTimeTable s u ≤ sampleArcTime e
  rcases sampleRoadAdj_cases e.down with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases s <;> norm_num [sampleRoadTimeTable, sampleArcTime]

private lemma roadDist_sample_le_table (u v : Fin 5) :
    sampleRoadNetwork.roadDist isStronglyConnected_sampleRoadQuiver u v ≤
      sampleRoadDistTable u v := by
  let d := sampleRoadNetwork.roadDist isStronglyConnected_sampleRoadQuiver
  have h01 : d 0 1 ≤ 3 :=
    (sampleRoadNetwork.roadDist_le_addWeight isStronglyConnected_sampleRoadQuiver
      sampleArc_01.toPath).trans_eq (by simp [Quiver.Hom.toPath, sampleArcDist])
  have h03 : d 0 3 ≤ 2 :=
    (sampleRoadNetwork.roadDist_le_addWeight isStronglyConnected_sampleRoadQuiver
      sampleArc_03.toPath).trans_eq (by simp [Quiver.Hom.toPath, sampleArcDist])
  have h13 : d 1 3 ≤ 1 :=
    (sampleRoadNetwork.roadDist_le_addWeight isStronglyConnected_sampleRoadQuiver
      sampleArc_13.toPath).trans_eq (by simp [Quiver.Hom.toPath, sampleArcDist])
  have h32 : d 3 2 ≤ 2 :=
    (sampleRoadNetwork.roadDist_le_addWeight isStronglyConnected_sampleRoadQuiver
      sampleArc_32.toPath).trans_eq (by simp [Quiver.Hom.toPath, sampleArcDist])
  have h24 : d 2 4 ≤ 3 :=
    (sampleRoadNetwork.roadDist_le_addWeight isStronglyConnected_sampleRoadQuiver
      sampleArc_24.toPath).trans_eq (by simp [Quiver.Hom.toPath, sampleArcDist])
  have h40 : d 4 0 ≤ 5 :=
    (sampleRoadNetwork.roadDist_le_addWeight isStronglyConnected_sampleRoadQuiver
      sampleArc_40.toPath).trans_eq (by simp [Quiver.Hom.toPath, sampleArcDist])
  have htri := sampleRoadNetwork.roadDist_triangle isStronglyConnected_sampleRoadQuiver
  have h02 : d 0 2 ≤ 4 := (htri 0 3 2).trans ((add_le_add h03 h32).trans_eq (by norm_num))
  have h04 : d 0 4 ≤ 7 := (htri 0 2 4).trans ((add_le_add h02 h24).trans_eq (by norm_num))
  have h12 : d 1 2 ≤ 3 := (htri 1 3 2).trans ((add_le_add h13 h32).trans_eq (by norm_num))
  have h14 : d 1 4 ≤ 6 := (htri 1 2 4).trans ((add_le_add h12 h24).trans_eq (by norm_num))
  have h10 : d 1 0 ≤ 11 := (htri 1 4 0).trans ((add_le_add h14 h40).trans_eq (by norm_num))
  have h20 : d 2 0 ≤ 8 := (htri 2 4 0).trans ((add_le_add h24 h40).trans_eq (by norm_num))
  have h21 : d 2 1 ≤ 11 := (htri 2 0 1).trans ((add_le_add h20 h01).trans_eq (by norm_num))
  have h23 : d 2 3 ≤ 10 := (htri 2 0 3).trans ((add_le_add h20 h03).trans_eq (by norm_num))
  have h34 : d 3 4 ≤ 5 := (htri 3 2 4).trans ((add_le_add h32 h24).trans_eq (by norm_num))
  have h30 : d 3 0 ≤ 10 := (htri 3 4 0).trans ((add_le_add h34 h40).trans_eq (by norm_num))
  have h31 : d 3 1 ≤ 13 := (htri 3 0 1).trans ((add_le_add h30 h01).trans_eq (by norm_num))
  have h41 : d 4 1 ≤ 8 := (htri 4 0 1).trans ((add_le_add h40 h01).trans_eq (by norm_num))
  have h43 : d 4 3 ≤ 7 := (htri 4 0 3).trans ((add_le_add h40 h03).trans_eq (by norm_num))
  have h42 : d 4 2 ≤ 9 := (htri 4 0 2).trans ((add_le_add h40 h02).trans_eq (by norm_num))
  change d u v ≤ sampleRoadDistTable u v
  fin_cases u <;> fin_cases v <;> simp only [sampleRoadDistTable]
  all_goals first
    | exact (sampleRoadNetwork.roadDist_self isStronglyConnected_sampleRoadQuiver _).le
    | exact h01 | exact h02 | exact h03 | exact h04
    | exact h10 | exact h12 | exact h13 | exact h14
    | exact h20 | exact h21 | exact h23 | exact h24
    | exact h30 | exact h31 | exact h32 | exact h34
    | exact h40 | exact h41 | exact h42 | exact h43

private lemma roadTime_sample_le_table (u v : Fin 5) :
    sampleRoadNetwork.roadTime isStronglyConnected_sampleRoadQuiver u v ≤
      sampleRoadTimeTable u v := by
  let t := sampleRoadNetwork.roadTime isStronglyConnected_sampleRoadQuiver
  have h01 : t 0 1 ≤ 4 :=
    (sampleRoadNetwork.roadTime_le_addWeight isStronglyConnected_sampleRoadQuiver
      sampleArc_01.toPath).trans_eq (by simp [Quiver.Hom.toPath, sampleArcTime])
  have h03 : t 0 3 ≤ 3 :=
    (sampleRoadNetwork.roadTime_le_addWeight isStronglyConnected_sampleRoadQuiver
      sampleArc_03.toPath).trans_eq (by simp [Quiver.Hom.toPath, sampleArcTime])
  have h13 : t 1 3 ≤ 2 :=
    (sampleRoadNetwork.roadTime_le_addWeight isStronglyConnected_sampleRoadQuiver
      sampleArc_13.toPath).trans_eq (by simp [Quiver.Hom.toPath, sampleArcTime])
  have h32 : t 3 2 ≤ 2 :=
    (sampleRoadNetwork.roadTime_le_addWeight isStronglyConnected_sampleRoadQuiver
      sampleArc_32.toPath).trans_eq (by simp [Quiver.Hom.toPath, sampleArcTime])
  have h24 : t 2 4 ≤ 4 :=
    (sampleRoadNetwork.roadTime_le_addWeight isStronglyConnected_sampleRoadQuiver
      sampleArc_24.toPath).trans_eq (by simp [Quiver.Hom.toPath, sampleArcTime])
  have h40 : t 4 0 ≤ 6 :=
    (sampleRoadNetwork.roadTime_le_addWeight isStronglyConnected_sampleRoadQuiver
      sampleArc_40.toPath).trans_eq (by simp [Quiver.Hom.toPath, sampleArcTime])
  have htri := sampleRoadNetwork.roadTime_triangle isStronglyConnected_sampleRoadQuiver
  have h02 : t 0 2 ≤ 5 := (htri 0 3 2).trans ((add_le_add h03 h32).trans_eq (by norm_num))
  have h04 : t 0 4 ≤ 9 := (htri 0 2 4).trans ((add_le_add h02 h24).trans_eq (by norm_num))
  have h12 : t 1 2 ≤ 4 := (htri 1 3 2).trans ((add_le_add h13 h32).trans_eq (by norm_num))
  have h14 : t 1 4 ≤ 8 := (htri 1 2 4).trans ((add_le_add h12 h24).trans_eq (by norm_num))
  have h10 : t 1 0 ≤ 14 := (htri 1 4 0).trans ((add_le_add h14 h40).trans_eq (by norm_num))
  have h20 : t 2 0 ≤ 10 := (htri 2 4 0).trans ((add_le_add h24 h40).trans_eq (by norm_num))
  have h21 : t 2 1 ≤ 14 := (htri 2 0 1).trans ((add_le_add h20 h01).trans_eq (by norm_num))
  have h23 : t 2 3 ≤ 13 := (htri 2 0 3).trans ((add_le_add h20 h03).trans_eq (by norm_num))
  have h34 : t 3 4 ≤ 6 := (htri 3 2 4).trans ((add_le_add h32 h24).trans_eq (by norm_num))
  have h30 : t 3 0 ≤ 12 := (htri 3 4 0).trans ((add_le_add h34 h40).trans_eq (by norm_num))
  have h31 : t 3 1 ≤ 16 := (htri 3 0 1).trans ((add_le_add h30 h01).trans_eq (by norm_num))
  have h41 : t 4 1 ≤ 10 := (htri 4 0 1).trans ((add_le_add h40 h01).trans_eq (by norm_num))
  have h43 : t 4 3 ≤ 9 := (htri 4 0 3).trans ((add_le_add h40 h03).trans_eq (by norm_num))
  have h42 : t 4 2 ≤ 11 := (htri 4 0 2).trans ((add_le_add h40 h02).trans_eq (by norm_num))
  change t u v ≤ sampleRoadTimeTable u v
  fin_cases u <;> fin_cases v <;> simp only [sampleRoadTimeTable]
  all_goals first
    | exact (sampleRoadNetwork.roadTime_self isStronglyConnected_sampleRoadQuiver _).le
    | exact h01 | exact h02 | exact h03 | exact h04
    | exact h10 | exact h12 | exact h13 | exact h14
    | exact h20 | exact h21 | exact h23 | exact h24
    | exact h30 | exact h31 | exact h32 | exact h34
    | exact h40 | exact h41 | exact h42 | exact h43

/-- Exact all-pairs shortest-path distance matrix on `sampleRoadNetwork`. -/
theorem sampleRoadNetwork_roadDist (u v : Fin 5) :
    sampleRoadNetwork.roadDist isStronglyConnected_sampleRoadQuiver u v =
      match u.1, v.1 with
      | 0, 0 => 0  | 0, 1 => 3  | 0, 2 => 4  | 0, 3 => 2  | 0, 4 => 7
      | 1, 0 => 11 | 1, 1 => 0  | 1, 2 => 3  | 1, 3 => 1  | 1, 4 => 6
      | 2, 0 => 8  | 2, 1 => 11 | 2, 2 => 0  | 2, 3 => 10 | 2, 4 => 3
      | 3, 0 => 10 | 3, 1 => 13 | 3, 2 => 2  | 3, 3 => 0  | 3, 4 => 5
      | 4, 0 => 5  | 4, 1 => 8  | 4, 2 => 9  | 4, 3 => 7  | 4, 4 => 0
      | _, _ => 0 := by
  change sampleRoadNetwork.roadDist isStronglyConnected_sampleRoadQuiver u v =
    sampleRoadDistTable u v
  refine le_antisymm (roadDist_sample_le_table u v) ?_
  have hlow := sampleRoadNetwork.sub_le_roadDist_of_isFeasiblePotential
    isStronglyConnected_sampleRoadQuiver (sampleRoadDistTable_feasible u) u v
  have hself : sampleRoadDistTable u u = 0 := by fin_cases u <;> simp [sampleRoadDistTable]
  simpa [hself] using hlow

/-- Exact all-pairs shortest-path travel-time matrix on `sampleRoadNetwork`. -/
theorem sampleRoadNetwork_roadTime (u v : Fin 5) :
    sampleRoadNetwork.roadTime isStronglyConnected_sampleRoadQuiver u v =
      match u.1, v.1 with
      | 0, 0 => 0  | 0, 1 => 4  | 0, 2 => 5  | 0, 3 => 3  | 0, 4 => 9
      | 1, 0 => 14 | 1, 1 => 0  | 1, 2 => 4  | 1, 3 => 2  | 1, 4 => 8
      | 2, 0 => 10 | 2, 1 => 14 | 2, 2 => 0  | 2, 3 => 13 | 2, 4 => 4
      | 3, 0 => 12 | 3, 1 => 16 | 3, 2 => 2  | 3, 3 => 0  | 3, 4 => 6
      | 4, 0 => 6  | 4, 1 => 10 | 4, 2 => 11 | 4, 3 => 9  | 4, 4 => 0
      | _, _ => 0 := by
  change sampleRoadNetwork.roadTime isStronglyConnected_sampleRoadQuiver u v =
    sampleRoadTimeTable u v
  refine le_antisymm (roadTime_sample_le_table u v) ?_
  have hlow := sampleRoadNetwork.sub_le_roadTime_of_isFeasiblePotential
    isStronglyConnected_sampleRoadQuiver (sampleRoadTimeTable_feasible u) u v
  have hself : sampleRoadTimeTable u u = 0 := by fin_cases u <;> simp [sampleRoadTimeTable]
  simpa [hself] using hlow

/-- Nontrivial multi-hop shortest path on `sampleRoadNetwork`: `roadDist 1 2 = 3 < 4` (strictly
shorter than the direct arc `1 ⟶ 2`) and `roadDist 2 3 = 10` (multi-hop return via `4 → 0`). -/
theorem sampleRoadNetwork_nontrivial_shortestPaths :
    sampleRoadNetwork.roadDist isStronglyConnected_sampleRoadQuiver 1 2 = 3 ∧
      sampleRoadNetwork.roadDist isStronglyConnected_sampleRoadQuiver 1 2 <
        sampleRoadNetwork.arcDist (⟨by decide⟩ : (1 : Fin 5) ⟶ 2) ∧
      sampleRoadNetwork.roadDist isStronglyConnected_sampleRoadQuiver 2 3 = 10 ∧
      sampleRoadNetwork.roadTime isStronglyConnected_sampleRoadQuiver 3 4 = 6 := by
  simp only [sampleRoadNetwork_roadDist, sampleRoadNetwork_roadTime, sampleRoadNetwork_arcDist]
  norm_num [sampleArcDist]

end SampleRoadInstance

end SampleRoadWitness

end Papers.arxiv_2009_13468
