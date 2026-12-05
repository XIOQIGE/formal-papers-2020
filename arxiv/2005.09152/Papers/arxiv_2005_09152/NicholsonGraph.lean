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

public import Papers.arxiv_2005_09152.TwoTreesLars
public import Papers.arxiv_2005_09152.Dijkstra
public import Papers.arxiv_2005_09152.LPAndKKT

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nicholson's 9-Vertex Graph: Setup, Shortest Paths, and Step 0 (Section 4.3, Figure 1)

This module sets up Nicholson's 9-vertex weighted graph (`Fin 9`, vertices `0..8` representing
`1..9`) with `s = 0` (`1`) and `t = 8` (`9`) from Dong, Taghvaei, and Georgiou (*Lasso formulation
of the shortest path problem*, `arXiv:2005.09152v1`, Section 4.3 and Figure 1), together with
reusable finite-graph shortest-path certificate helpers, Assumption A1 verification, shortest-path
tree certificates for Steps 1–3, and the Step 0 (`λ₁ = 1/2`) LARS breakpoint.

## Source correspondence

* Section 4.3 and Figure 1 (`main-ArXiv.tex:142-244`, `903-908`):
  `nicholsonGraph`, `nicholsonWeight`, `nicholsonOrientation`, `nicholson_weightedDist_zero`,
  `nicholson_weightedDist_eight`, `nicholson_hasUniqueShortestPaths`,
  `nicholson_larsNextBreak_step0`, and `nicholson_larsJoinTime_step0_attained`.
-/

public section

namespace Papers.arxiv_2005_09152

open Matrix SimpleGraph

/-! ### Finite-graph shortest-path and tree-walk certificate helpers -/

section Helpers

/-- Canonical orientation `min a b → max a b` for a simple graph on a linearly ordered vertex
type. -/
def orderOrientation {V : Type*} [LinearOrder V] (G : SimpleGraph V) :
    EdgeOrientation G where
  src e := Sym2.lift ⟨min, min_comm⟩ e.1
  dst e := Sym2.lift ⟨max, max_comm⟩ e.1
  mk_eq e := by
    rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      dsimp only [Sym2.lift_mk]
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap]

/-- Every edge under `orderOrientation` satisfies `src e < dst e`. -/
lemma orderOrientation_src_lt_dst {V : Type*} [LinearOrder V] (G : SimpleGraph V)
    (e : G.edgeSet) : (orderOrientation G).src e < (orderOrientation G).dst e := by
  have hne : (orderOrientation G).src e ≠ (orderOrientation G).dst e :=
    (orderOrientation G).src_ne_dst e
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b => exact lt_of_le_of_ne ((min_le_left a b).trans (le_max_left a b)) hne

private lemma potential_le_walk_weight {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, w x y = w y x) {r : V} (d : V → ℝ) (hd_r : d r = 0)
    (hd_le : ∀ x y, G.Adj x y → d y ≤ d x + w x y) :
    ∀ {u : V} (q : G.Walk u r), d u ≤ q.weight w
  | _, .nil => by rw [hd_r, Walk.weight_nil]
  | _, .cons h q' => by
    have ih := potential_le_walk_weight hw d hd_r hd_le q'
    have hstep := hd_le _ _ h.symm
    rw [hw] at hstep
    rw [Walk.weight_cons]
    linarith

private lemma uniqueShortestPaths_rev_aux {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, w x y = w y x) {r : V} (d : V → ℝ) (parent : V → V)
    (hd_le : ∀ x y, G.Adj x y → d y ≤ d x + w x y)
    (hd_eq : ∀ x y, G.Adj x y → d y = d x + w x y → y ≠ r ∧ x = parent y)
    (hlb : ∀ {u : V} (q : G.Walk u r), d u ≤ q.weight w) :
    ∀ {u : V} (q₁ q₂ : G.Walk u r),
      q₁.weight w = d u → q₂.weight w = d u → q₁ = q₂
  | _, .nil, q₂, _, hq₂ => by
    cases q₂ with
    | nil => rfl
    | cons h₂ q₂' =>
      have h1 := hlb q₂'; have h2 := hd_le _ _ h₂.symm; rw [hw] at h2
      rw [Walk.weight_cons] at hq₂
      exact absurd rfl (hd_eq _ _ h₂.symm (by rw [hw]; linarith)).1
  | _, .cons (v := c₁) h₁ q₁', q₂, hq₁, hq₂ => by
    have h1a := hlb q₁'; have h1b := hd_le _ _ h₁.symm; rw [hw] at h1b
    rw [Walk.weight_cons] at hq₁
    have hc₁ := hd_eq _ _ h₁.symm (by rw [hw]; linarith)
    cases q₂ with
    | nil => exact absurd rfl hc₁.1
    | cons h₂ q₂' =>
      rename_i c₂
      have h2a := hlb q₂'; have h2b := hd_le _ _ h₂.symm; rw [hw] at h2b
      rw [Walk.weight_cons] at hq₂
      have hc₂ := hd_eq _ _ h₂.symm (by rw [hw]; linarith)
      have hce : c₁ = c₂ := hc₁.2.trans hc₂.2.symm
      subst hce; congr 1
      exact uniqueShortestPaths_rev_aux hw d parent hd_le hd_eq hlb q₁' q₂'
        (by linarith) (by linarith)

/-- Certifies exact shortest-path distances `d` and uniqueness of shortest paths from `r` via a
parent pointer and explicit attaining paths. -/
lemma uniqueShortestPaths_from_potential {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (r : V) (d : V → ℝ) (parent : V → V)
    (hd_r : d r = 0) (hd_le : ∀ x y, G.Adj x y → d y ≤ d x + w x y)
    (hd_eq : ∀ x y, G.Adj x y → d y = d x + w x y → y ≠ r ∧ x = parent y)
    (hwalk : ∀ v : V, ∃ p : G.Walk r v, p.IsPath ∧ p.weight w = d v) :
    (∀ v : V, G.weightedDist w r v = d v) ∧
      (∀ v : V, ∃! p : G.Walk r v, p.IsPath ∧ p.weight w = G.weightedDist w r v) := by
  have hlb : ∀ {u : V} (q : G.Walk u r), d u ≤ q.weight w :=
    potential_le_walk_weight hw.symm d hd_r hd_le
  have hdist : ∀ v : V, G.weightedDist w r v = d v := fun v ↦ by
    apply le_antisymm
    · obtain ⟨p, _, hp⟩ := hwalk v
      exact (G.weightedDist_le_weight (fun _ _ h ↦ hw.nonneg h) p).trans_eq hp
    · rw [G.weightedDist_def]
      refine le_csInf (let ⟨p⟩ := hG r v; ⟨p.weight w, p, rfl⟩) ?_
      rintro _ ⟨q, rfl⟩
      simpa [Walk.weight_reverse hw.symm] using hlb q.reverse
  refine ⟨hdist, fun v ↦ ?_⟩
  obtain ⟨p, hp, hpw⟩ := hwalk v
  refine ⟨p, ⟨hp, by rw [hpw, hdist v]⟩, fun q ⟨_, hqw⟩ ↦ ?_⟩
  rw [hdist v] at hqw
  have hrev := uniqueShortestPaths_rev_aux hw.symm d parent hd_le hd_eq hlb q.reverse p.reverse
    (by simpa [Walk.weight_reverse hw.symm] using hqw)
    (by simpa [Walk.weight_reverse hw.symm] using hpw)
  simpa using congrArg Walk.reverse hrev

/-- Incidence vector lifted to `G.edgeSet` from a walk in the induced active tree on `S`. -/
noncomputable def walkLiftIncidence {V : Type*} {G : SimpleGraph V}
    (o : EdgeOrientation G) {S : Finset V} {A : Finset G.edgeSet} :
    ∀ {a b : (S : Set V)}, ((activeEdgeGraph G A).induce (S : Set V)).Walk a b → G.edgeSet → ℝ
  | _, _, .nil => 0
  | a, _, .cons (v := b) _ q => stepIndicator o a.1 b.1 + walkLiftIncidence o q

/-- Lifted incidence of the empty induced walk is `0`. -/
@[simp]
lemma walkLiftIncidence_nil {V : Type*} {G : SimpleGraph V} (o : EdgeOrientation G)
    {S : Finset V} {A : Finset G.edgeSet} {a : (S : Set V)} :
    walkLiftIncidence o (SimpleGraph.Walk.nil :
      ((activeEdgeGraph G A).induce (S : Set V)).Walk a a) = 0 := by rfl

/-- Lifted incidence of a `Walk.cons` step adds `stepIndicator` and the tail incidence. -/
@[simp]
lemma walkLiftIncidence_cons {V : Type*} {G : SimpleGraph V} (o : EdgeOrientation G)
    {S : Finset V} {A : Finset G.edgeSet} {a b c : (S : Set V)}
    (h : ((activeEdgeGraph G A).induce (S : Set V)).Adj a b)
    (q : ((activeEdgeGraph G A).induce (S : Set V)).Walk b c) :
    walkLiftIncidence o (Walk.cons h q) = stepIndicator o a.1 b.1 + walkLiftIncidence o q := by
  rfl

private lemma walkLiftIncidence_eq_walkIncidence {V : Type*} [Finite V] {G : SimpleGraph V}
    (o : EdgeOrientation G) {S : Finset V} {A : Finset G.edgeSet}
    (hA : ∀ e ∈ A, ∀ v, v ∈ e.1 → v ∈ S)
    (hT : ((activeEdgeGraph G A).induce (S : Set V)).IsTree) (hcard : 1 < S.card)
    {x y : (S : Set V)} (p : ((activeEdgeGraph G A).induce (S : Set V)).Walk x y)
    (e : G.edgeSet) :
    walkIncidence o (p.map (inducedActiveHom G S A)) e = walkLiftIncidence o p e := by
  induction p with
  | nil =>
    rw [Walk.map_nil, walkIncidence_nil, walkLiftIncidence_nil]
  | cons hadj q ih =>
    rename_i a b _
    rw [Walk.map_cons, walkIncidence_cons, Pi.add_apply, walkLiftIncidence_cons,
      Pi.add_apply, ih, inducedActiveHom_apply_of_isTree hA hT hcard a,
      inducedActiveHom_apply_of_isTree hA hT hcard b]

/-- Evaluates `subsetPathMatrix` along an explicit induced-tree path `p` from `v` to `r`. -/
lemma subsetPathMatrix_of_isPath {V : Type*} [Finite V] {G : SimpleGraph V}
    (o : EdgeOrientation G) {S : Finset V} {A : Finset G.edgeSet}
    (hA : ∀ e ∈ A, ∀ v, v ∈ e.1 → v ∈ S)
    (hT : ((activeEdgeGraph G A).induce (S : Set V)).IsTree) (hcard : 1 < S.card)
    {r v : V} (hr : r ∈ S) (hv : v ∈ S)
    {p : ((activeEdgeGraph G A).induce (S : Set V)).Walk ⟨v, hv⟩ ⟨r, hr⟩}
    (hp : p.IsPath) (e : A) :
    subsetPathMatrix o S A hT r hr e v = walkLiftIncidence o p e.1 := by
  rw [subsetPathMatrix_apply_mem o S A hT r hr e hv, treeUniquePath_eq_of_isPath hT hp]
  exact walkLiftIncidence_eq_walkIncidence o hA hT hcard p e.1

/-- Constructs an adjacency witness in the induced active-edge graph from `e ∈ A`. -/
lemma activeAdj_of_mem {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {A : Finset G.edgeSet} {a b : (S : Set V)} (e : G.edgeSet) (he : e ∈ A)
    (hmk : e.1 = s(a.1, b.1)) : ((activeEdgeGraph G A).induce (S : Set V)).Adj a b :=
  (activeEdgeGraph_adj G A).mpr ⟨e, he, hmk⟩

/-- Simplifies `larsJoinTime` from evaluated `+σ` and `-σ` joining candidates. -/
lemma larsJoinTime_eq_of_cand_pair {V : Type*} [Fintype V] {G : SimpleGraph V}
    (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) (A : Finset G.edgeSet)
    (sgn : A → ℝ) (lamPrev : WithTop ℝ) (e : G.edgeSet) {σ c₁ c₂ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hc₁ : larsJoinCandidate o w s t A sgn e σ = c₁)
    (hc₂ : larsJoinCandidate o w s t A sgn e (-σ) = c₂) :
    larsJoinTime o w s t A sgn lamPrev e =
      max (if 0 < c₁ ∧ (c₁ : WithTop ℝ) < lamPrev then c₁ else 0)
        (if 0 < c₂ ∧ (c₂ : WithTop ℝ) < lamPrev then c₂ else 0) := by
  rw [larsJoinTime_def]
  rcases hσ with rfl | rfl
  · simp only [hc₁, hc₂]
  · simp only [neg_neg] at hc₂; rw [hc₁, hc₂, max_comm]

/-- Shows `larsCrossTime` vanishes when the crossing ratio falls outside `(0, lamPrev)`. -/
lemma larsCrossTime_eq_zero_of_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    (o : EdgeOrientation G) (w : V → V → ℝ) (s t : V) (A : Finset G.edgeSet)
    (sgn : A → ℝ) (lamPrev : WithTop ℝ) (e : A) {r : ℝ}
    (hr : larsA o w s t A e / larsB o w A sgn e = r)
    (hnot : ¬ (0 < r ∧ (r : WithTop ℝ) < lamPrev)) :
    larsCrossTime o w s t A sgn lamPrev e = 0 := by
  rw [larsCrossTime_def]; dsimp only; rw [hr]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

end Helpers

/-! ### Section 4.3 / Figure 1: Nicholson's 9-vertex graph -/

section NicholsonGraph

private def nicholsonPairProp (a b : Fin 9) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
  (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 4) ∨ (a = 2 ∧ b = 5) ∨
  (a = 3 ∧ b = 5) ∨ (a = 3 ∧ b = 6) ∨ (a = 4 ∧ b = 7) ∨
  (a = 5 ∧ b = 7) ∨ (a = 5 ∧ b = 8) ∨ (a = 6 ∧ b = 8) ∨
  (a = 7 ∧ b = 8)

/-- Nicholson's 9-vertex undirected simple graph (`Fin 9`, vertices `0..8` representing `1..9`)
from Figure 1 (`main-ArXiv.tex:142-174`). -/
def nicholsonGraph : SimpleGraph (Fin 9) where
  Adj i j := nicholsonPairProp (min i j) (max i j)
  symm := ⟨fun _ _ h ↦ by simp only [min_comm, max_comm]; exact h⟩
  loopless := ⟨fun i h ↦ by
    change nicholsonPairProp (min i i) (max i i) at h
    rw [min_self, max_self] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega⟩

/-- Characterization of adjacency in `nicholsonGraph`. -/
@[simp]
theorem nicholsonGraph_adj (i j : Fin 9) :
    nicholsonGraph.Adj i j ↔
      (min i j = 0 ∧ max i j = 1) ∨ (min i j = 0 ∧ max i j = 2) ∨
      (min i j = 0 ∧ max i j = 3) ∨ (min i j = 1 ∧ max i j = 2) ∨
      (min i j = 1 ∧ max i j = 4) ∨ (min i j = 2 ∧ max i j = 5) ∨
      (min i j = 3 ∧ max i j = 5) ∨ (min i j = 3 ∧ max i j = 6) ∨
      (min i j = 4 ∧ max i j = 7) ∨ (min i j = 5 ∧ max i j = 7) ∨
      (min i j = 5 ∧ max i j = 8) ∨ (min i j = 6 ∧ max i j = 8) ∨
      (min i j = 7 ∧ max i j = 8) := by rfl

/-- Decidability of adjacency in `nicholsonGraph`. -/
instance instDecidableRelNicholsonGraphAdj : DecidableRel nicholsonGraph.Adj := fun i j ↦
  decidable_of_iff' _ (nicholsonGraph_adj i j)

/-- Symmetric positive edge-weight function on `nicholsonGraph` from Figure 1. -/
def nicholsonWeight (i j : Fin 9) : ℝ :=
  if min i j = 0 ∧ max i j = 1 then 3
  else if min i j = 0 ∧ max i j = 2 then 6
  else if min i j = 0 ∧ max i j = 3 then 7
  else if min i j = 1 ∧ max i j = 2 then 1
  else if min i j = 1 ∧ max i j = 4 then 4
  else if min i j = 2 ∧ max i j = 5 then 2
  else if min i j = 3 ∧ max i j = 5 then 3
  else if min i j = 3 ∧ max i j = 6 then 4
  else if min i j = 4 ∧ max i j = 7 then 1
  else if min i j = 5 ∧ max i j = 7 then 1
  else if min i j = 5 ∧ max i j = 8 then 2
  else if min i j = 6 ∧ max i j = 8 then 5
  else if min i j = 7 ∧ max i j = 8 then 2
  else 0

/-- Definitional formula for `nicholsonWeight`. -/
lemma nicholsonWeight_def (i j : Fin 9) :
    nicholsonWeight i j =
      if min i j = 0 ∧ max i j = 1 then 3
      else if min i j = 0 ∧ max i j = 2 then 6
      else if min i j = 0 ∧ max i j = 3 then 7
      else if min i j = 1 ∧ max i j = 2 then 1
      else if min i j = 1 ∧ max i j = 4 then 4
      else if min i j = 2 ∧ max i j = 5 then 2
      else if min i j = 3 ∧ max i j = 5 then 3
      else if min i j = 3 ∧ max i j = 6 then 4
      else if min i j = 4 ∧ max i j = 7 then 1
      else if min i j = 5 ∧ max i j = 7 then 1
      else if min i j = 5 ∧ max i j = 8 then 2
      else if min i j = 6 ∧ max i j = 8 then 5
      else if min i j = 7 ∧ max i j = 8 then 2
      else 0 := by rfl

/-- Symmetry of `nicholsonWeight`. -/
theorem nicholsonWeight_symm (i j : Fin 9) : nicholsonWeight i j = nicholsonWeight j i := by
  simp only [nicholsonWeight_def, min_comm i j, max_comm i j]

/-- Canonical orientation `src < dst` on `nicholsonGraph`. -/
def nicholsonOrientation : EdgeOrientation nicholsonGraph := orderOrientation nicholsonGraph

/-- Definitional formula for `nicholsonOrientation`. -/
lemma nicholsonOrientation_def : nicholsonOrientation = orderOrientation nicholsonGraph := by rfl

/-- Every edge of `nicholsonGraph` is oriented with `src e < dst e`. -/
theorem nicholsonOrientation_src_lt_dst (e : nicholsonGraph.edgeSet) :
    nicholsonOrientation.src e < nicholsonOrientation.dst e :=
  orderOrientation_src_lt_dst nicholsonGraph e

/-- Source of an unordered edge in `nicholsonOrientation`. -/
@[simp]
lemma nicholsonOrientation_src_mk (a b : Fin 9) (h : s(a, b) ∈ nicholsonGraph.edgeSet) :
    nicholsonOrientation.src ⟨s(a, b), h⟩ = min a b := by rfl

/-- Target of an unordered edge in `nicholsonOrientation`. -/
@[simp]
lemma nicholsonOrientation_dst_mk (a b : Fin 9) (h : s(a, b) ∈ nicholsonGraph.edgeSet) :
    nicholsonOrientation.dst ⟨s(a, b), h⟩ = max a b := by rfl

/-- Canonical edge constructor for `nicholsonGraph`. -/
def nicholsonEdge (i j : Fin 9) (h : nicholsonGraph.Adj i j) : nicholsonGraph.edgeSet :=
  ⟨s(i, j), nicholsonGraph.mem_edgeSet.mpr h⟩

/-- Definitional formula for `nicholsonEdge`. -/
lemma nicholsonEdge_def (i j : Fin 9) (h : nicholsonGraph.Adj i j) :
    nicholsonEdge i j h = ⟨s(i, j), nicholsonGraph.mem_edgeSet.mpr h⟩ := by rfl

/-- Underlying unordered pair of `nicholsonEdge`. -/
@[simp]
lemma nicholsonEdge_coe (i j : Fin 9) (h : nicholsonGraph.Adj i j) :
    (nicholsonEdge i j h).1 = s(i, j) := by rfl

/-- Equality characterization for `nicholsonEdge`. -/
lemma nicholsonEdge_eq_iff (i₁ j₁ : Fin 9) (h₁ : nicholsonGraph.Adj i₁ j₁)
    (i₂ j₂ : Fin 9) (h₂ : nicholsonGraph.Adj i₂ j₂) :
    nicholsonEdge i₁ j₁ h₁ = nicholsonEdge i₂ j₂ h₂ ↔ s(i₁, j₁) = s(i₂, j₂) :=
  Subtype.ext_iff

/-- Source of `nicholsonEdge` under `nicholsonOrientation`. -/
@[simp]
lemma nicholsonOrientation_src_edge (i j : Fin 9) (h : nicholsonGraph.Adj i j) :
    nicholsonOrientation.src (nicholsonEdge i j h) = min i j := by rfl

/-- Target of `nicholsonEdge` under `nicholsonOrientation`. -/
@[simp]
lemma nicholsonOrientation_dst_edge (i j : Fin 9) (h : nicholsonGraph.Adj i j) :
    nicholsonOrientation.dst (nicholsonEdge i j h) = max i j := by rfl

/-- Edge weight of `nicholsonEdge` under `nicholsonOrientation`. -/
@[simp]
lemma nicholsonEdge_weight (i j : Fin 9) (h : nicholsonGraph.Adj i j) :
    edgeWeight nicholsonOrientation nicholsonWeight (nicholsonEdge i j h) =
      nicholsonWeight i j :=
  edgeWeight_eq_of_eq_mk nicholsonOrientation nicholsonWeight_symm rfl

private lemma nicholson_forall_adj {P : Fin 9 → Fin 9 → Prop}
    (h : ∀ a b, nicholsonPairProp a b → P a b ∧ P b a)
    {x y : Fin 9} (hxy : nicholsonGraph.Adj x y) : P x y := by
  rw [nicholsonGraph_adj] at hxy
  rcases le_total x y with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at hxy; exact (h x y hxy).1
  · rw [min_eq_right hle, max_eq_left hle] at hxy; exact (h y x hxy).2

/-- Exhaustive 13-edge case split on `nicholsonGraph.edgeSet`. -/
lemma nicholson_edge_eq_cases (e : nicholsonGraph.edgeSet) :
    e = nicholsonEdge 0 1 (by decide) ∨ e = nicholsonEdge 0 2 (by decide) ∨
    e = nicholsonEdge 0 3 (by decide) ∨ e = nicholsonEdge 1 2 (by decide) ∨
    e = nicholsonEdge 1 4 (by decide) ∨ e = nicholsonEdge 2 5 (by decide) ∨
    e = nicholsonEdge 3 5 (by decide) ∨ e = nicholsonEdge 3 6 (by decide) ∨
    e = nicholsonEdge 4 7 (by decide) ∨ e = nicholsonEdge 5 7 (by decide) ∨
    e = nicholsonEdge 5 8 (by decide) ∨ e = nicholsonEdge 6 8 (by decide) ∨
    e = nicholsonEdge 7 8 (by decide) := by
  have hadj := nicholsonOrientation.adj_src_dst e
  have hlt := nicholsonOrientation_src_lt_dst e
  have hmk : ∀ a b : Fin 9, (h : nicholsonGraph.Adj a b) →
      nicholsonOrientation.src e = a → nicholsonOrientation.dst e = b →
      e = nicholsonEdge a b h := fun a b _ hs hd ↦
    Subtype.ext (by rw [← nicholsonOrientation.mk_eq e, hs, hd]; rfl)
  refine nicholson_forall_adj (P := fun u v ↦ nicholsonOrientation.src e = u →
      nicholsonOrientation.dst e = v → _) (fun a b hab ↦ ?_) hadj rfl rfl
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    refine ⟨fun hs hd ↦ ?_, fun hs hd ↦ absurd (hs ▸ hd ▸ hlt) (by decide)⟩ <;>
    simp [hmk _ _ (by decide) hs hd]

/-- `nicholsonGraph` is connected. -/
theorem nicholsonGraph_connected : nicholsonGraph.Connected := by
  have h0 : ∀ v : Fin 9, nicholsonGraph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.rfl
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : nicholsonGraph.Adj 0 1)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : nicholsonGraph.Adj 0 2)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (by decide : nicholsonGraph.Adj 0 3)).trans (Adj.reachable (by decide))
    · exact ((Adj.reachable (by decide : nicholsonGraph.Adj 0 1)).trans
        (Adj.reachable (by decide : nicholsonGraph.Adj 1 4))).trans (Adj.reachable (by decide))
    · exact ((Adj.reachable (by decide : nicholsonGraph.Adj 0 2)).trans
        (Adj.reachable (by decide : nicholsonGraph.Adj 2 5))).trans (Adj.reachable (by decide))
  exact Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)

/-- `nicholsonWeight` is a positive symmetric edge weight on `nicholsonGraph`. -/
theorem nicholsonWeight_isPos : nicholsonGraph.IsPosEdgeWeight nicholsonWeight := by
  refine ⟨fun i j h ↦ nicholson_forall_adj (P := fun x y ↦ 0 < nicholsonWeight x y)
    (fun a b hab ↦ ?_) h, nicholsonWeight_symm⟩
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [nicholsonWeight_def] <;> constructor <;> norm_num

private lemma nicholson_potential_zero :
    (∀ v : Fin 9,
      nicholsonGraph.weightedDist nicholsonWeight 0 v = ![0, 3, 4, 7, 7, 6, 11, 7, 8] v) ∧
    (∀ v : Fin 9, ∃! p : nicholsonGraph.Walk 0 v,
      p.IsPath ∧ p.weight nicholsonWeight = nicholsonGraph.weightedDist nicholsonWeight 0 v) := by
  let d : Fin 9 → ℝ := ![0, 3, 4, 7, 7, 6, 11, 7, 8]
  let par : Fin 9 → Fin 9 := ![0, 0, 1, 0, 1, 2, 3, 5, 5]
  refine uniqueShortestPaths_from_potential nicholsonGraph_connected nicholsonWeight_isPos
    0 d par (by simp [d]) ?_ ?_ ?_
  · intro x y hxy
    refine nicholson_forall_adj (P := fun x y ↦ d y ≤ d x + nicholsonWeight x y)
      (fun a b hab ↦ ?_) hxy
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [d, nicholsonWeight_def] <;> constructor <;> norm_num
  · intro x y hxy heq
    refine nicholson_forall_adj (P := fun x y ↦ d y = d x + nicholsonWeight x y →
        y ≠ 0 ∧ x = par y) (fun a b hab ↦ ?_) hxy heq
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> simp only [d, par, nicholsonWeight_def] at h ⊢ <;>
      first | (norm_num at h; done) | exact ⟨by decide, by decide⟩
  · let p0 : nicholsonGraph.Walk 0 0 := Walk.nil
    let p1 : nicholsonGraph.Walk 0 1 := p0.concat (by decide)
    let p2 : nicholsonGraph.Walk 0 2 := p1.concat (by decide)
    let p3 : nicholsonGraph.Walk 0 3 := p0.concat (by decide)
    let p4 : nicholsonGraph.Walk 0 4 := p1.concat (by decide)
    let p5 : nicholsonGraph.Walk 0 5 := p2.concat (by decide)
    let p6 : nicholsonGraph.Walk 0 6 := p3.concat (by decide)
    let p7 : nicholsonGraph.Walk 0 7 := p5.concat (by decide)
    let p8 : nicholsonGraph.Walk 0 8 := p5.concat (by decide)
    intro v; fin_cases v
    · exact ⟨p0, by simp [p0], by simp [p0, d]⟩
    · exact ⟨p1, by rw [Walk.isPath_def]; decide, by simp [p1, p0, nicholsonWeight_def, d]⟩
    · exact ⟨p2, by rw [Walk.isPath_def]; decide,
        by simp [p2, p1, p0, nicholsonWeight_def, d]; norm_num⟩
    · exact ⟨p3, by rw [Walk.isPath_def]; decide, by simp [p3, p0, nicholsonWeight_def, d]⟩
    · exact ⟨p4, by rw [Walk.isPath_def]; decide,
        by simp [p4, p1, p0, nicholsonWeight_def, d]; norm_num⟩
    · exact ⟨p5, by rw [Walk.isPath_def]; decide,
        by simp [p5, p2, p1, p0, nicholsonWeight_def, d]; norm_num⟩
    · exact ⟨p6, by rw [Walk.isPath_def]; decide,
        by simp [p6, p3, p0, nicholsonWeight_def, d]; norm_num⟩
    · exact ⟨p7, by rw [Walk.isPath_def]; decide,
        by simp [p7, p5, p2, p1, p0, nicholsonWeight_def, d]; norm_num⟩
    · exact ⟨p8, by rw [Walk.isPath_def]; decide,
        by simp [p8, p5, p2, p1, p0, nicholsonWeight_def, d]; norm_num⟩

private lemma nicholson_potential_eight :
    (∀ v : Fin 9,
      nicholsonGraph.weightedDist nicholsonWeight 8 v = ![8, 5, 4, 5, 3, 2, 5, 2, 0] v) ∧
    (∀ v : Fin 9, ∃! p : nicholsonGraph.Walk 8 v,
      p.IsPath ∧ p.weight nicholsonWeight = nicholsonGraph.weightedDist nicholsonWeight 8 v) := by
  let d : Fin 9 → ℝ := ![8, 5, 4, 5, 3, 2, 5, 2, 0]
  let par : Fin 9 → Fin 9 := ![1, 2, 5, 5, 7, 8, 8, 8, 8]
  refine uniqueShortestPaths_from_potential nicholsonGraph_connected nicholsonWeight_isPos
    8 d par (by simp [d]) ?_ ?_ ?_
  · intro x y hxy
    refine nicholson_forall_adj (P := fun x y ↦ d y ≤ d x + nicholsonWeight x y)
      (fun a b hab ↦ ?_) hxy
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [d, nicholsonWeight_def] <;> constructor <;> norm_num
  · intro x y hxy heq
    refine nicholson_forall_adj (P := fun x y ↦ d y = d x + nicholsonWeight x y →
        y ≠ 8 ∧ x = par y) (fun a b hab ↦ ?_) hxy heq
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> simp only [d, par, nicholsonWeight_def] at h ⊢ <;>
      first | (norm_num at h; done) | exact ⟨by decide, by decide⟩
  · let p8 : nicholsonGraph.Walk 8 8 := Walk.nil
    let p7 : nicholsonGraph.Walk 8 7 := p8.concat (by decide)
    let p6 : nicholsonGraph.Walk 8 6 := p8.concat (by decide)
    let p5 : nicholsonGraph.Walk 8 5 := p8.concat (by decide)
    let p4 : nicholsonGraph.Walk 8 4 := p7.concat (by decide)
    let p3 : nicholsonGraph.Walk 8 3 := p5.concat (by decide)
    let p2 : nicholsonGraph.Walk 8 2 := p5.concat (by decide)
    let p1 : nicholsonGraph.Walk 8 1 := p2.concat (by decide)
    let p0 : nicholsonGraph.Walk 8 0 := p1.concat (by decide)
    intro v; fin_cases v
    · exact ⟨p0, by rw [Walk.isPath_def]; decide,
        by simp [p0, p1, p2, p5, p8, nicholsonWeight_def, d]; norm_num⟩
    · exact ⟨p1, by rw [Walk.isPath_def]; decide,
        by simp [p1, p2, p5, p8, nicholsonWeight_def, d]; norm_num⟩
    · exact ⟨p2, by rw [Walk.isPath_def]; decide,
        by simp [p2, p5, p8, nicholsonWeight_def, d]; norm_num⟩
    · exact ⟨p3, by rw [Walk.isPath_def]; decide,
        by simp [p3, p5, p8, nicholsonWeight_def, d]; norm_num⟩
    · exact ⟨p4, by rw [Walk.isPath_def]; decide,
        by simp [p4, p7, p8, nicholsonWeight_def, d]; norm_num⟩
    · exact ⟨p5, by rw [Walk.isPath_def]; decide, by simp [p5, p8, nicholsonWeight_def, d]⟩
    · exact ⟨p6, by rw [Walk.isPath_def]; decide, by simp [p6, p8, nicholsonWeight_def, d]⟩
    · exact ⟨p7, by rw [Walk.isPath_def]; decide, by simp [p7, p8, nicholsonWeight_def, d]⟩
    · exact ⟨p8, by simp [p8], by simp [p8, d]⟩

/-- Exact shortest-path distances from vertex `0` (`1`) in Nicholson's graph. -/
theorem nicholson_weightedDist_zero (v : Fin 9) :
    nicholsonGraph.weightedDist nicholsonWeight 0 v = ![0, 3, 4, 7, 7, 6, 11, 7, 8] v :=
  nicholson_potential_zero.1 v

/-- Exact shortest-path distances from vertex `8` (`9`) in Nicholson's graph. -/
theorem nicholson_weightedDist_eight (v : Fin 9) :
    nicholsonGraph.weightedDist nicholsonWeight 8 v = ![8, 5, 4, 5, 3, 2, 5, 2, 0] v :=
  nicholson_potential_eight.1 v

/-- Nicholson's graph satisfies Assumption A1 (`HasUniqueShortestPaths`) between `0` and `8`. -/
theorem nicholson_hasUniqueShortestPaths :
    HasUniqueShortestPaths nicholsonGraph nicholsonWeight 0 8 :=
  hasUniqueShortestPaths_iff.mpr ⟨nicholson_potential_zero.2, nicholson_potential_eight.2⟩

/-- Step 0 LARS breakpoint on Nicholson's graph (`λ₁ = 1 / 2`). -/
theorem nicholson_larsNextBreak_step0 :
    larsNextBreak nicholsonOrientation nicholsonWeight 0 8 ∅ (fun _ ↦ 0) ⊤ = 1 / 2 := by
  have hj58 : larsJoinTime nicholsonOrientation nicholsonWeight 0 8 ∅ (fun _ ↦ 0) ⊤
      (nicholsonEdge 5 8 (by decide)) = 1 / 2 := by
    rw [larsJoinTime_empty, ite_eq_left_iff.mpr (fun h ↦ absurd (WithTop.coe_lt_top _) h),
      transpose_scaledIncidence_mulVec nicholsonOrientation]
    simp [nicholsonWeight_def, demandVec_apply]
  refine le_antisymm ?_ ?_
  · rw [larsNextBreak_def, larsNextCross_empty, max_eq_left (larsNextJoin_nonneg _ _ _ _ _ _ _),
      larsNextJoin_le_iff]
    refine ⟨by norm_num, fun e _ ↦ ?_⟩
    rw [larsJoinTime_empty, ite_eq_left_iff.mpr (fun h ↦ absurd (WithTop.coe_lt_top _) h),
      transpose_scaledIncidence_mulVec nicholsonOrientation]
    rcases nicholson_edge_eq_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    all_goals simp [nicholsonWeight_def, demandVec_apply]
    all_goals norm_num
  · rw [larsNextBreak_def]
    exact le_max_of_le_left (hj58 ▸ le_larsNextJoin nicholsonOrientation nicholsonWeight 0 8 ∅
      (fun _ ↦ 0) ⊤ (Finset.notMem_empty _))

/-- Step 0 breakpoint `1 / 2` is simultaneously attained by edges `(5, 8)` and `(7, 8)`. -/
theorem nicholson_larsJoinTime_step0_attained :
    larsJoinTime nicholsonOrientation nicholsonWeight 0 8 ∅ (fun _ ↦ 0) ⊤
        (nicholsonEdge 5 8 (by decide)) = 1 / 2 ∧
      larsJoinTime nicholsonOrientation nicholsonWeight 0 8 ∅ (fun _ ↦ 0) ⊤
        (nicholsonEdge 7 8 (by decide)) = 1 / 2 := by
  constructor <;>
  · rw [larsJoinTime_empty, ite_eq_left_iff.mpr (fun h ↦ absurd (WithTop.coe_lt_top _) h),
      transpose_scaledIncidence_mulVec nicholsonOrientation]
    simp [nicholsonWeight_def, demandVec_apply]

/-- Shortest-path tree on `{0}` at Step 1 for Nicholson's graph. -/
lemma nicholson_spt_s1 : IsShortestPathTree nicholsonGraph nicholsonWeight 0 {0} ∅ :=
  isShortestPathTree_singleton nicholsonWeight_isPos 0

/-- Shortest-path tree on `{5, 7, 8}` at Step 1 for Nicholson's graph. -/
lemma nicholson_spt_t1 :
    IsShortestPathTree nicholsonGraph nicholsonWeight 8 {5, 7, 8}
      {nicholsonEdge 5 8 (by decide), nicholsonEdge 7 8 (by decide)} := by
  have h1 := isShortestPathTree_extend_one nicholsonWeight_isPos
    (isShortestPathTree_singleton nicholsonWeight_isPos 8) (u := 8) (v := 5)
    (Finset.mem_singleton_self 8) (by decide) (e := nicholsonEdge 5 8 (by decide))
    (by rw [nicholsonEdge_coe, Sym2.eq_swap])
    (by simp only [nicholson_weightedDist_eight, nicholsonWeight_def]; norm_num)
  have h2 := isShortestPathTree_extend_one nicholsonWeight_isPos h1 (u := 8) (v := 7)
    (by decide) (by decide) (e := nicholsonEdge 7 8 (by decide))
    (by rw [nicholsonEdge_coe, Sym2.eq_swap])
    (by simp only [nicholson_weightedDist_eight, nicholsonWeight_def]; norm_num)
  have hS : insert (7 : Fin 9) (insert 5 ({8} : Finset (Fin 9))) = {5, 7, 8} := by
    ext x; fin_cases x <;> decide
  have hA : insert (nicholsonEdge 7 8 (by decide))
      (insert (nicholsonEdge 5 8 (by decide)) (∅ : Finset nicholsonGraph.edgeSet)) =
      {nicholsonEdge 5 8 (by decide), nicholsonEdge 7 8 (by decide)} := by
    ext x; simp [Finset.mem_insert]; tauto
  rwa [hS, hA] at h2

/-- Shortest-path tree on `{0, 1}` at Step 2 for Nicholson's graph. -/
lemma nicholson_spt_s2 :
    IsShortestPathTree nicholsonGraph nicholsonWeight 0 {0, 1}
      {nicholsonEdge 0 1 (by decide)} := by
  have h1 := isShortestPathTree_extend_one nicholsonWeight_isPos nicholson_spt_s1
    (u := 0) (v := 1) (Finset.mem_singleton_self 0) (by decide)
    (e := nicholsonEdge 0 1 (by decide)) (nicholsonEdge_coe 0 1 (by decide))
    (by simp only [nicholson_weightedDist_zero, nicholsonWeight_def]; norm_num)
  have hS : insert (1 : Fin 9) ({0} : Finset (Fin 9)) = {0, 1} := by
    ext x; fin_cases x <;> decide
  rwa [hS] at h1

/-- Shortest-path tree on `{0, 1, 2}` at Step 3 for Nicholson's graph. -/
lemma nicholson_spt_s3 :
    IsShortestPathTree nicholsonGraph nicholsonWeight 0 {0, 1, 2}
      {nicholsonEdge 0 1 (by decide), nicholsonEdge 1 2 (by decide)} := by
  have h1 := isShortestPathTree_extend_one nicholsonWeight_isPos nicholson_spt_s2
    (u := 1) (v := 2) (by decide) (by decide) (e := nicholsonEdge 1 2 (by decide))
    (nicholsonEdge_coe 1 2 (by decide))
    (by simp only [nicholson_weightedDist_zero, nicholsonWeight_def]; norm_num)
  have hS : insert (2 : Fin 9) ({0, 1} : Finset (Fin 9)) = {0, 1, 2} := by
    ext x; fin_cases x <;> decide
  have hA : insert (nicholsonEdge 1 2 (by decide))
      ({nicholsonEdge 0 1 (by decide)} : Finset nicholsonGraph.edgeSet) =
      {nicholsonEdge 0 1 (by decide), nicholsonEdge 1 2 (by decide)} := by
    ext x; simp [Finset.mem_insert]; tauto
  rwa [hS, hA] at h1

/-- Shortest-path tree on `{4, 5, 7, 8}` at Step 3 for Nicholson's graph. -/
lemma nicholson_spt_t3 :
    IsShortestPathTree nicholsonGraph nicholsonWeight 8 {4, 5, 7, 8}
      {nicholsonEdge 4 7 (by decide), nicholsonEdge 5 8 (by decide),
        nicholsonEdge 7 8 (by decide)} := by
  have h1 := isShortestPathTree_extend_one nicholsonWeight_isPos nicholson_spt_t1
    (u := 7) (v := 4) (by decide) (by decide) (e := nicholsonEdge 4 7 (by decide))
    (by rw [nicholsonEdge_coe, Sym2.eq_swap])
    (by simp only [nicholson_weightedDist_eight, nicholsonWeight_def]; norm_num)
  have hS : insert (4 : Fin 9) ({5, 7, 8} : Finset (Fin 9)) = {4, 5, 7, 8} := by
    ext x; fin_cases x <;> decide
  rwa [hS] at h1

/-- Evaluates `treeDist` as `weightedDist` on any shortest-path tree of `nicholsonGraph`. -/
lemma treeDist_eq_wDist {r : Fin 9} {S : Finset (Fin 9)}
    {A : Finset nicholsonGraph.edgeSet}
    (hSPT : IsShortestPathTree nicholsonGraph nicholsonWeight r S A) :
    ∀ v ∈ S, treeDist S A hSPT.isTree r hSPT.root_mem nicholsonWeight v =
      nicholsonGraph.weightedDist nicholsonWeight r v := fun v hv ↦ by
  rw [treeDist_mem S A hSPT.isTree r hSPT.root_mem nicholsonWeight hv,
    hSPT.treeDist_eq_weightedDist v hv]

end NicholsonGraph

end Papers.arxiv_2005_09152
