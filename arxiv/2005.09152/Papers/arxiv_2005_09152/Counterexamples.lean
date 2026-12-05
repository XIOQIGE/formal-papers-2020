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

public import Papers.arxiv_2005_09152.Examples
public import Papers.arxiv_2005_09152.LarsTwoTreeState

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples Without Assumption A1 and Source Formula Refutations

This module formalizes the non-uniqueness counterexample when Assumption A1 fails (`C₄`), together
with explicit counterexamples refuting literal intermediate LARS formulas in Dong, Taghvaei, and
Georgiou (*Lasso formulation of the shortest path problem*, `arXiv:2005.09152v1`), proved
completely under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_09152.cycle4Graph`, `cycle4Weight`, `cycle4Orientation`, `cycle4WalkA`,
  `cycle4WalkB`, `cycle4_not_hasUniqueShortestPaths`, `cycle4_lp_nonunique`,
  `cycle4_lasso_nonunique`: unit-weight 4-cycle failing Assumption A1, exhibiting multiple shortest
  paths, multiple LP minimizers, and multiple Lasso minimizers for all `λ ∈ (0, 1)`.
* `Papers.arxiv_2005_09152.twoTreesJoinLiteralTsOmega`, `twoTreesJoinLiteralTtOmega`,
  `twoTreesJoinLiteralBridge`, `twoTreesJoin_ttOmega_refutation`,
  `twoTreesJoin_tsOmega_refutation`, `twoTreesJoin_bridge_refutation`: refutations of the literal
  Equation (15) joining-time branches on Nicholson's graph.
* `Papers.arxiv_2005_09152.sec5aLiteralSecondTerm`, `sec5a_display_refutation`: refutation of
  the literal Section 5(a) joining-time maximum second term on Nicholson Step 1.
* `Papers.arxiv_2005_09152.postConnCrossLiteralRatio`, `postConnCross_refutation`: refutation of
  the literal Equation (17) single-tree crossing ratio on Nicholson Step 4.
* `Papers.arxiv_2005_09152.tree4Graph`, `tree4Weight`, `tree4Orientation`,
  `sec5cLiteralDisplay`, `sec5c_display_refutation`: refutation of the literal Section 5(c)
  crossing-ratio identity on a minimal 4-vertex tree.

## Source correspondence

* Section 3.3, Remark 3.3 (`main-ArXiv.tex:663-666`):
  `cycle4_not_hasUniqueShortestPaths`, `cycle4_lp_nonunique`, `cycle4_lasso_nonunique`.
* Section 5, Equation (15) (`main-ArXiv.tex:978-983`): `twoTreesJoin_ttOmega_refutation`,
  `twoTreesJoin_tsOmega_refutation`, `twoTreesJoin_bridge_refutation`.
* Section 5(a) (`main-ArXiv.tex:1007`): `sec5a_display_refutation`.
* Section 5(c), Equation (17) (`main-ArXiv.tex:1154`) and `main-ArXiv.tex:1159`:
  `postConnCross_refutation`, `sec5c_display_refutation`.

## Formalization notes

* Equation (15) (`main-ArXiv.tex:978-980,983`), Section 5(a) (`main-ArXiv.tex:1007`),
  Equation (17) (`main-ArXiv.tex:1154`), and Section 5(c) (`main-ArXiv.tex:1159`) are checked
  against the exact LARS quantities `twoTreesJoinVal`, `larsJoinTime`, `larsA`, and `larsB`.
-/

public section

namespace Papers.arxiv_2005_09152

open Matrix SimpleGraph

/-! ### Section 3.3 (Remark): Counterexample to uniqueness without Assumption A1 -/

section Cycle4Counterexample

/-- Four-cycle simple graph `C₄` (`0-1-2-3-0`) failing Assumption A1 between `0` and `2`. -/
def cycle4Graph : SimpleGraph (Fin 4) where
  Adj i j := s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(3, 0)
  symm := ⟨fun i j h ↦ by have hsw : s(j, i) = s(i, j) := Sym2.eq_swap; rwa [hsw]⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> exact absurd h (by decide)⟩

/-- Adjacency characterization in `cycle4Graph`. -/
@[simp]
theorem cycle4Graph_adj (i j : Fin 4) :
    cycle4Graph.Adj i j ↔
      s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(3, 0) := by
  rfl

/-- Decidability of adjacency in `cycle4Graph`. -/
instance instDecidableRelCycle4GraphAdj : DecidableRel cycle4Graph.Adj := fun i j ↦
  decidable_of_iff' _ (cycle4Graph_adj i j)

/-- Unit symmetric edge weight function on `cycle4Graph`. -/
def cycle4Weight (_ _ : Fin 4) : ℝ := 1

/-- Definitional formula for `cycle4Weight`. -/
lemma cycle4Weight_def : cycle4Weight = fun (_ _ : Fin 4) ↦ (1 : ℝ) := by rfl

/-- Evaluation of `cycle4Weight`. -/
@[simp]
lemma cycle4Weight_apply (i j : Fin 4) : cycle4Weight i j = 1 := by rfl

/-- `cycle4Weight` is a positive symmetric edge weight on `cycle4Graph`. -/
theorem cycle4Weight_isPos : cycle4Graph.IsPosEdgeWeight cycle4Weight :=
  ⟨fun _ _ _ ↦ by norm_num [cycle4Weight_apply], fun _ _ ↦ rfl⟩

private lemma fin4_cases (v : Fin 4) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
  fin_cases v <;> decide

/-- Canonical orientation `src < dst` on `cycle4Graph`. -/
def cycle4Orientation : EdgeOrientation cycle4Graph where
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

/-- Definitional formula for `cycle4Orientation` source. -/
lemma cycle4Orientation_src_def (e : cycle4Graph.edgeSet) :
    cycle4Orientation.src e = Sym2.lift ⟨min, min_comm⟩ e.1 := by rfl

/-- Definitional formula for `cycle4Orientation` target. -/
lemma cycle4Orientation_dst_def (e : cycle4Graph.edgeSet) :
    cycle4Orientation.dst e = Sym2.lift ⟨max, max_comm⟩ e.1 := by rfl

/-- Canonical edge constructor for `cycle4Graph`. -/
def cycle4Edge (i j : Fin 4) (h : cycle4Graph.Adj i j) : cycle4Graph.edgeSet :=
  ⟨s(i, j), cycle4Graph.mem_edgeSet.mpr h⟩

/-- Definitional formula for `cycle4Edge`. -/
lemma cycle4Edge_def (i j : Fin 4) (h : cycle4Graph.Adj i j) :
    cycle4Edge i j h = ⟨s(i, j), cycle4Graph.mem_edgeSet.mpr h⟩ := by rfl

/-- Underlying unordered pair of `cycle4Edge`. -/
@[simp]
lemma cycle4Edge_coe (i j : Fin 4) (h : cycle4Graph.Adj i j) :
    (cycle4Edge i j h).1 = s(i, j) := by rfl

/-- Equality characterization for `cycle4Edge`. -/
lemma cycle4Edge_eq_iff (i₁ j₁ : Fin 4) (h₁ : cycle4Graph.Adj i₁ j₁)
    (i₂ j₂ : Fin 4) (h₂ : cycle4Graph.Adj i₂ j₂) :
    cycle4Edge i₁ j₁ h₁ = cycle4Edge i₂ j₂ h₂ ↔ s(i₁, j₁) = s(i₂, j₂) :=
  Subtype.ext_iff

/-- Source of `cycle4Edge` under `cycle4Orientation`. -/
@[simp]
lemma cycle4Orientation_src_edge (i j : Fin 4) (h : cycle4Graph.Adj i j) :
    cycle4Orientation.src (cycle4Edge i j h) = min i j := by rfl

/-- Target of `cycle4Edge` under `cycle4Orientation`. -/
@[simp]
lemma cycle4Orientation_dst_edge (i j : Fin 4) (h : cycle4Graph.Adj i j) :
    cycle4Orientation.dst (cycle4Edge i j h) = max i j := by rfl

/-- Edge weight of `cycle4Edge` under `cycle4Orientation`. -/
@[simp]
lemma cycle4Edge_weight (i j : Fin 4) (h : cycle4Graph.Adj i j) :
    edgeWeight cycle4Orientation cycle4Weight (cycle4Edge i j h) = 1 := by
  rw [edgeWeight_def, cycle4Weight_apply]

private lemma cycle4_edge_eq_cases (e : cycle4Graph.edgeSet) :
    e = cycle4Edge 0 1 (by decide) ∨ e = cycle4Edge 1 2 (by decide) ∨
    e = cycle4Edge 2 3 (by decide) ∨ e = cycle4Edge 0 3 (by decide) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    rw [cycle4Graph.mem_edgeSet, cycle4Graph_adj] at hs
    rcases fin4_cases a with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases b with rfl | rfl | rfl | rfl <;>
      first | exact absurd hs (by decide) | simp [cycle4Edge]

/-- `cycle4Graph` is connected. -/
theorem cycle4Connected : cycle4Graph.Connected := by
  have h0 : ∀ v : Fin 4, cycle4Graph.Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Reachable.rfl
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : cycle4Graph.Adj 0 1)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
  exact Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)

/-- First shortest path `0-1-2` in `cycle4Graph`. -/
def cycle4WalkA : cycle4Graph.Walk 0 2 :=
  Walk.cons (by decide : cycle4Graph.Adj 0 1)
    (Walk.cons (by decide : cycle4Graph.Adj 1 2) Walk.nil)

/-- Definitional formula for `cycle4WalkA`. -/
lemma cycle4WalkA_def :
    cycle4WalkA =
      Walk.cons (by decide : cycle4Graph.Adj 0 1)
        (Walk.cons (by decide : cycle4Graph.Adj 1 2) Walk.nil) := by rfl

/-- Second shortest path `0-3-2` in `cycle4Graph`. -/
def cycle4WalkB : cycle4Graph.Walk 0 2 :=
  Walk.cons (by decide : cycle4Graph.Adj 0 3)
    (Walk.cons (by decide : cycle4Graph.Adj 3 2) Walk.nil)

/-- Definitional formula for `cycle4WalkB`. -/
lemma cycle4WalkB_def :
    cycle4WalkB =
      Walk.cons (by decide : cycle4Graph.Adj 0 3)
        (Walk.cons (by decide : cycle4Graph.Adj 3 2) Walk.nil) := by rfl

private lemma cycle4WalkA_isPath : cycle4WalkA.IsPath := by
  rw [cycle4WalkA_def, Walk.isPath_def]; decide

private lemma cycle4WalkB_isPath : cycle4WalkB.IsPath := by
  rw [cycle4WalkB_def, Walk.isPath_def]; decide

private lemma cycle4WalkA_weight : cycle4WalkA.weight cycle4Weight = 2 := by
  simp [cycle4WalkA_def]; norm_num

private lemma cycle4WalkB_weight : cycle4WalkB.weight cycle4Weight = 2 := by
  simp [cycle4WalkB_def]; norm_num

/-- Shortest-path distance from `0` to `2` in `(cycle4Graph, cycle4Weight)` is `2`. -/
theorem cycle4_weightedDist_zero_two :
    cycle4Graph.weightedDist cycle4Weight 0 2 = 2 := by
  refine le_antisymm
    ((cycle4Graph.weightedDist_le_weight (fun _ _ _ ↦ by norm_num) cycle4WalkA).trans_eq
      cycle4WalkA_weight) ?_
  rw [cycle4Graph.weightedDist_def]
  refine le_csInf ⟨2, cycle4WalkA, cycle4WalkA_weight⟩ ?_
  rintro _ ⟨q, rfl⟩
  cases q with
  | cons h₁ q₁ =>
    rename_i u
    have hu_ne : u ≠ 2 := by
      intro hu; subst hu; exact absurd h₁ (by decide)
    cases q₁ with
    | nil => exact absurd rfl hu_ne
    | cons h₂ q₂ =>
      have hnonneg : 0 ≤ q₂.weight cycle4Weight :=
        Walk.weight_nonneg (fun _ _ _ ↦ by norm_num) q₂
      rw [Walk.weight_cons, Walk.weight_cons, cycle4Weight_apply, cycle4Weight_apply]
      linarith

/-- `(cycle4Graph, cycle4Weight)` fails Assumption A1 (`HasUniqueShortestPaths`) between `0` and
`2` because `0-1-2` and `0-3-2` are distinct shortest paths. -/
theorem cycle4_not_hasUniqueShortestPaths :
    ¬ HasUniqueShortestPaths cycle4Graph cycle4Weight 0 2 := by
  intro h
  obtain ⟨p, _, hpuniq⟩ := (hasUniqueShortestPaths_iff.mp h).1 2
  have hA := hpuniq cycle4WalkA ⟨cycle4WalkA_isPath,
    cycle4WalkA_weight.trans cycle4_weightedDist_zero_two.symm⟩
  have hB := hpuniq cycle4WalkB ⟨cycle4WalkB_isPath,
    cycle4WalkB_weight.trans cycle4_weightedDist_zero_two.symm⟩
  have hsupp := congrArg Walk.support (hA.trans hB.symm)
  simp [cycle4WalkA_def, cycle4WalkB_def] at hsupp

/-- Without Assumption A1, the shortest-path LP relaxation admits distinct optimal solutions
`x^{(p₁)} ≠ x^{(p₂)}` on `cycle4Graph`. -/
theorem cycle4_lp_nonunique :
    walkIncidence cycle4Orientation cycle4WalkA ≠ walkIncidence cycle4Orientation cycle4WalkB ∧
    incidenceMatrix cycle4Orientation *ᵥ walkIncidence cycle4Orientation cycle4WalkA =
      demandVec 0 2 ∧
    incidenceMatrix cycle4Orientation *ᵥ walkIncidence cycle4Orientation cycle4WalkB =
      demandVec 0 2 ∧
    (∑ e : cycle4Graph.edgeSet,
      edgeWeight cycle4Orientation cycle4Weight e *
        |walkIncidence cycle4Orientation cycle4WalkA e| = 2) ∧
    (∑ e : cycle4Graph.edgeSet,
      edgeWeight cycle4Orientation cycle4Weight e *
        |walkIncidence cycle4Orientation cycle4WalkB e| = 2) ∧
    (∀ x : cycle4Graph.edgeSet → ℝ,
      incidenceMatrix cycle4Orientation *ᵥ x = demandVec 0 2 →
        2 ≤ ∑ e : cycle4Graph.edgeSet,
          edgeWeight cycle4Orientation cycle4Weight e * |x e|) := by
  have hmA := lp_minimizer_of_shortestPath cycle4Connected cycle4Orientation cycle4Weight_isPos
    cycle4WalkA_isPath (cycle4WalkA_weight.trans cycle4_weightedDist_zero_two.symm)
  have hmB := lp_minimizer_of_shortestPath cycle4Connected cycle4Orientation cycle4Weight_isPos
    cycle4WalkB_isPath (cycle4WalkB_weight.trans cycle4_weightedDist_zero_two.symm)
  refine ⟨fun heq ↦ ?_, hmA.1, hmB.1, ?_, ?_, fun x hx ↦ ?_⟩
  · have hval := congrFun heq (cycle4Edge 0 1 (by decide))
    simp [cycle4WalkA_def, cycle4WalkB_def, stepIndicator_apply] at hval
  · rw [sum_edgeWeight_mul_abs_walkIncidence cycle4Orientation cycle4Weight_isPos.symm
      cycle4WalkA_isPath.isTrail, cycle4WalkA_weight]
  · rw [sum_edgeWeight_mul_abs_walkIncidence cycle4Orientation cycle4Weight_isPos.symm
      cycle4WalkB_isPath.isTrail, cycle4WalkB_weight]
  · exact cycle4_weightedDist_zero_two ▸ lp_weak_duality cycle4Connected cycle4Orientation
      cycle4Weight_isPos 0 2 hx

/-- Without Assumption A1, the shortest-path Lasso problem on `cycle4Graph` admits distinct global
minimizers `(1 - λ) x^{(0-1-2)}` and `(1 - λ) x^{(0-3-2)}` for every `λ ∈ (0, 1)`. -/
theorem cycle4_lasso_nonunique {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    let β₁ := (1 - lam) • walkIncidence cycle4Orientation cycle4WalkA
    let β₂ := (1 - lam) • walkIncidence cycle4Orientation cycle4WalkB
    β₁ ≠ β₂ ∧
    IsLassoMinimizer cycle4Orientation cycle4Weight 0 2 lam β₁ ∧
    IsLassoMinimizer cycle4Orientation cycle4Weight 0 2 lam β₂ := by
  intro β₁ β₂
  have hQ :
      scaledIncidence cycle4Orientation cycle4Weight = incidenceMatrix cycle4Orientation := by
    ext v e
    rw [scaledIncidence_apply, edgeWeight_def, cycle4Weight_apply, inv_one, mul_one]
  have hcorr : ∀ (p : cycle4Graph.Walk 0 2) (e : cycle4Graph.edgeSet),
      ((scaledIncidence cycle4Orientation cycle4Weight)ᵀ *ᵥ
          (demandVec 0 2 - scaledIncidence cycle4Orientation cycle4Weight *ᵥ
            ((1 - lam) • walkIncidence cycle4Orientation p))) e =
        lam * (demandVec 0 2 (cycle4Orientation.src e) -
          demandVec 0 2 (cycle4Orientation.dst e)) := fun p e ↦ by
    rw [hQ, Matrix.mulVec_smul, incidenceMatrix_mulVec_walkIncidence cycle4Orientation p,
      transpose_incidenceMatrix_mulVec]
    simp [demandVec_apply]; ring
  refine ⟨fun heq ↦ ?_, ?_, ?_⟩
  · have hval := congrFun heq (cycle4Edge 0 1 (by decide))
    simp only [β₁, β₂, Pi.smul_apply, smul_eq_mul, cycle4WalkA_def, cycle4WalkB_def,
      walkIncidence_cons, walkIncidence_nil, Pi.add_apply, stepIndicator_apply,
      cycle4Edge_coe, cycle4Orientation_src_edge] at hval
    norm_num [Sym2.eq_iff] at hval
    linarith
  · rw [isLassoMinimizer_iff_isLassoKKT h0.le, isLassoKKT_iff_pointwise h0.le]
    intro e
    rw [hcorr cycle4WalkA e]
    rcases cycle4_edge_eq_cases e with rfl | rfl | rfl | rfl <;>
    · simp only [β₁, Pi.smul_apply, smul_eq_mul, cycle4WalkA_def,
        walkIncidence_cons, walkIncidence_nil, Pi.add_apply,
        stepIndicator_apply, cycle4Edge_coe, cycle4Orientation_src_edge,
        cycle4Orientation_dst_edge, demandVec_apply, Sym2.eq_iff]
      norm_num
      first
      | exact ⟨fun hlt ↦ absurd hlt (by linarith), fun heq ↦ absurd heq (by linarith)⟩
      | exact (by rw [abs_of_pos h0])
  · rw [isLassoMinimizer_iff_isLassoKKT h0.le, isLassoKKT_iff_pointwise h0.le]
    intro e
    rw [hcorr cycle4WalkB e]
    rcases cycle4_edge_eq_cases e with rfl | rfl | rfl | rfl <;>
    · simp only [β₂, Pi.smul_apply, smul_eq_mul, cycle4WalkB_def,
        walkIncidence_cons, walkIncidence_nil, Pi.add_apply,
        stepIndicator_apply, cycle4Edge_coe, cycle4Orientation_src_edge,
        cycle4Orientation_dst_edge, demandVec_apply, Sym2.eq_iff]
      norm_num
      first
      | exact ⟨fun hlt ↦ absurd hlt (by linarith), fun heq ↦ absurd heq (by linarith)⟩
      | exact (by rw [abs_of_pos h0])

end Cycle4Counterexample

/-! ### Formalization Note 2: Equation (15) (`main-ArXiv.tex:978-983`) -/

section TwoTreesJoinRefutations

/-- Literal Equation (15) (`main-ArXiv.tex:978`) joining-time expression for an edge in `Ts × Ω`,
evaluating `d_s v₂` instead of `d_s u + w u v₂`. -/
noncomputable def twoTreesJoinLiteralTsOmega {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (s : V) (Ts : Finset V) (v₂ : V) : ℝ :=
  1 / ((Ts.card : ℝ) * G.weightedDist w s v₂ - ∑ v ∈ Ts, G.weightedDist w s v)

/-- Definitional formula for `twoTreesJoinLiteralTsOmega`. -/
lemma twoTreesJoinLiteralTsOmega_def {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ) (s : V)
    (Ts : Finset V) (v₂ : V) :
    twoTreesJoinLiteralTsOmega G w s Ts v₂ =
      1 / ((Ts.card : ℝ) * G.weightedDist w s v₂ - ∑ v ∈ Ts, G.weightedDist w s v) := by
  rfl

/-- Literal Equation (15) (`main-ArXiv.tex:979`) joining-time expression for an edge in `Tt × Ω`,
evaluating `d_s v₂` instead of `d_t u + w u v₂`. -/
noncomputable def twoTreesJoinLiteralTtOmega {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (s t : V) (Tt : Finset V) (v₂ : V) : ℝ :=
  1 / ((Tt.card : ℝ) * G.weightedDist w s v₂ - ∑ v ∈ Tt, G.weightedDist w t v)

/-- Definitional formula for `twoTreesJoinLiteralTtOmega`. -/
lemma twoTreesJoinLiteralTtOmega_def {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ) (s t : V)
    (Tt : Finset V) (v₂ : V) :
    twoTreesJoinLiteralTtOmega G w s t Tt v₂ =
      1 / ((Tt.card : ℝ) * G.weightedDist w s v₂ - ∑ v ∈ Tt, G.weightedDist w t v) := by
  rfl

/-- Literal Equation (15) (`main-ArXiv.tex:980,983`) joining-time expression for a bridge edge
`(u, v) ∈ Ts × Tt`, using `d(s, t)` instead of `d_s u + w u v + d_t v` in `γ`. -/
noncomputable def twoTreesJoinLiteralBridge {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (s t : V) (Ts Tt : Finset V) (_ _ : V) : ℝ :=
  let gamma := (Ts.card : ℝ) * (Tt.card : ℝ) * G.weightedDist w s t -
    (Tt.card : ℝ) * ∑ v ∈ Ts, G.weightedDist w s v -
    (Ts.card : ℝ) * ∑ v ∈ Tt, G.weightedDist w t v
  ((Ts.card : ℝ) + (Tt.card : ℝ)) / gamma

/-- Definitional formula for `twoTreesJoinLiteralBridge`. -/
lemma twoTreesJoinLiteralBridge_def {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ) (s t : V)
    (Ts Tt : Finset V) (u v : V) :
    twoTreesJoinLiteralBridge G w s t Ts Tt u v =
      ((Ts.card : ℝ) + (Tt.card : ℝ)) /
        ((Ts.card : ℝ) * (Tt.card : ℝ) * G.weightedDist w s t -
          (Tt.card : ℝ) * ∑ x ∈ Ts, G.weightedDist w s x -
          (Ts.card : ℝ) * ∑ x ∈ Tt, G.weightedDist w t x) := by
  rfl

/-- Refutation of the `Tt × Ω` branch of Equation (15) (`main-ArXiv.tex:979`) on Nicholson Step 0
(`Ts = {0}`, `Tt = {8}`, edge `(5, 8)`): the literal formula yields `1 / 6`, whereas the true
joining time is `1 / 2`. -/
theorem twoTreesJoin_ttOmega_refutation :
    let e := nicholsonEdge 5 8 (by decide)
    twoTreesJoinLiteralTtOmega nicholsonGraph nicholsonWeight 0 8 {8} 5 = 1 / 6 ∧
    twoTreesJoinVal nicholsonOrientation nicholsonWeight 0 8 {0} {8} e = 1 / 2 ∧
    larsJoinTime nicholsonOrientation nicholsonWeight 0 8 ∅ (fun _ ↦ 0) ⊤ e = 1 / 2 ∧
    twoTreesJoinLiteralTtOmega nicholsonGraph nicholsonWeight 0 8 {8} 5 ≠
      twoTreesJoinVal nicholsonOrientation nicholsonWeight 0 8 {0} {8} e := by
  intro e
  have hlit : twoTreesJoinLiteralTtOmega nicholsonGraph nicholsonWeight 0 8 {8} 5 = 1 / 6 := by
    rw [twoTreesJoinLiteralTtOmega_def]
    simp only [Finset.card_singleton, Nat.cast_one, Finset.sum_singleton,
      nicholson_weightedDist_zero, nicholson_weightedDist_eight]
    norm_num
  have hjoin : twoTreesJoinVal nicholsonOrientation nicholsonWeight 0 8 {0} {8} e = 1 / 2 := by
    rw [twoTreesJoinVal_tt_omega nicholsonOrientation nicholsonWeight
      (Finset.disjoint_singleton.mpr (by decide)) (u := 8) (v := 5)
      (by rw [nicholsonEdge_coe, Sym2.eq_swap]) (by decide) (by decide) (by decide),
      tsFrontDen_def]
    simp [nicholson_weightedDist_eight, nicholsonWeight_def]
  refine ⟨hlit, hjoin, nicholson_larsJoinTime_step0_attained.1, ?_⟩
  rw [hlit, hjoin]; norm_num

/-- Refutation of the `Ts × Ω` branch of Equation (15) (`main-ArXiv.tex:978`) on Nicholson Step 0
(`Ts = {0}`, `Tt = {8}`, edge `(0, 2)`): the literal formula yields `1 / 4`, whereas the true
joining time is `1 / 6`. -/
theorem twoTreesJoin_tsOmega_refutation :
    let e := nicholsonEdge 0 2 (by decide)
    twoTreesJoinLiteralTsOmega nicholsonGraph nicholsonWeight 0 {0} 2 = 1 / 4 ∧
    twoTreesJoinVal nicholsonOrientation nicholsonWeight 0 8 {0} {8} e = 1 / 6 ∧
    larsJoinTime nicholsonOrientation nicholsonWeight 0 8 ∅ (fun _ ↦ 0) ⊤ e = 1 / 6 ∧
    twoTreesJoinLiteralTsOmega nicholsonGraph nicholsonWeight 0 {0} 2 ≠
      twoTreesJoinVal nicholsonOrientation nicholsonWeight 0 8 {0} {8} e := by
  intro e
  have hlit : twoTreesJoinLiteralTsOmega nicholsonGraph nicholsonWeight 0 {0} 2 = 1 / 4 := by
    rw [twoTreesJoinLiteralTsOmega_def]
    simp only [Finset.card_singleton, Nat.cast_one, Finset.sum_singleton,
      nicholson_weightedDist_zero]
    norm_num
  have hjoin : twoTreesJoinVal nicholsonOrientation nicholsonWeight 0 8 {0} {8} e = 1 / 6 := by
    rw [twoTreesJoinVal_ts_omega nicholsonOrientation nicholsonWeight (u := 0) (v := 2)
      (nicholsonEdge_coe 0 2 (by decide)) (by decide) (by decide) (by decide), tsFrontDen_def]
    simp [nicholson_weightedDist_zero, nicholsonWeight_def]
  have hlars : larsJoinTime nicholsonOrientation nicholsonWeight 0 8 ∅ (fun _ ↦ 0) ⊤ e = 1 / 6 := by
    rw [larsJoinTime_empty, ite_eq_left_iff.mpr (fun h ↦ absurd (WithTop.coe_lt_top _) h),
      transpose_scaledIncidence_mulVec nicholsonOrientation]
    simp [e, nicholsonWeight_def, demandVec_apply]
  refine ⟨hlit, hjoin, hlars, ?_⟩
  rw [hlit, hjoin]; norm_num

/-- Refutation of the `Ts × Tt` bridge branch of Equation (15) (`main-ArXiv.tex:980,983`) on
Nicholson Step 3 (`Ts = {0, 1, 2}`, `Tt = {4, 5, 7, 8}`, non-optimal bridge `(1, 4)`): the literal
formula yields `7 / 47`, whereas the true joining time is `7 / 71`. -/
theorem twoTreesJoin_bridge_refutation :
    let Ts : Finset (Fin 9) := {0, 1, 2}
    let Tt : Finset (Fin 9) := {4, 5, 7, 8}
    let As : Finset nicholsonGraph.edgeSet :=
      {nicholsonEdge 0 1 (by decide), nicholsonEdge 1 2 (by decide)}
    let At : Finset nicholsonGraph.edgeSet :=
      {nicholsonEdge 4 7 (by decide), nicholsonEdge 5 8 (by decide),
        nicholsonEdge 7 8 (by decide)}
    let A := As ∪ At
    let sgn := twoTreesSign nicholsonOrientation Ts Tt As At A
      nicholson_spt_s3.isTree nicholson_spt_t3.isTree 0 8
      nicholson_spt_s3.root_mem nicholson_spt_t3.root_mem
    let e := nicholsonEdge 1 4 (by decide)
    twoTreesJoinLiteralBridge nicholsonGraph nicholsonWeight 0 8 Ts Tt 1 4 = 7 / 47 ∧
    twoTreesJoinVal nicholsonOrientation nicholsonWeight 0 8 Ts Tt e = 7 / 71 ∧
    larsJoinTime nicholsonOrientation nicholsonWeight 0 8 A sgn ((1 / 5 : ℝ) : WithTop ℝ) e =
      7 / 71 ∧
    twoTreesJoinLiteralBridge nicholsonGraph nicholsonWeight 0 8 Ts Tt 1 4 ≠
      twoTreesJoinVal nicholsonOrientation nicholsonWeight 0 8 Ts Tt e := by
  intro Ts Tt As At A sgn e
  have hsumS : ∑ x ∈ Ts, nicholsonGraph.weightedDist nicholsonWeight 0 x = 7 := by
    simp [Ts, nicholson_weightedDist_zero]; norm_num
  have hsumT : ∑ x ∈ Tt, nicholsonGraph.weightedDist nicholsonWeight 8 x = 7 := by
    simp [Tt, nicholson_weightedDist_eight]; norm_num
  have hlit : twoTreesJoinLiteralBridge nicholsonGraph nicholsonWeight 0 8 Ts Tt 1 4 = 7 / 47 := by
    rw [twoTreesJoinLiteralBridge_def, hsumS, hsumT, nicholson_weightedDist_zero]
    have hcS : (Ts.card : ℝ) = 3 := by exact_mod_cast (by decide : Ts.card = 3)
    have hcT : (Tt.card : ℝ) = 4 := by exact_mod_cast (by decide : Tt.card = 4)
    rw [hcS, hcT]; norm_num
  have hjoin : twoTreesJoinVal nicholsonOrientation nicholsonWeight 0 8 Ts Tt e = 7 / 71 := by
    rw [twoTreesJoinVal_ts_tt nicholsonOrientation nicholsonWeight (by decide) (u := 1) (v := 4)
      (nicholsonEdge_coe 1 4 (by decide)) (by decide) (by decide), bridgeDen_def, hsumS, hsumT]
    have hcS : (Ts.card : ℝ) = 3 := by exact_mod_cast (by decide : Ts.card = 3)
    have hcT : (Tt.card : ℝ) = 4 := by exact_mod_cast (by decide : Tt.card = 4)
    rw [hcS, hcT]; simp [nicholson_weightedDist_zero, nicholson_weightedDist_eight,
      nicholsonWeight_def]
    norm_num
  have hlars :
      larsJoinTime nicholsonOrientation nicholsonWeight 0 8 A sgn
        ((1 / 5 : ℝ) : WithTop ℝ) e = 7 / 71 := by
    have c1 := twoTrees_larsJoinCandidate_ts_tt nicholsonOrientation nicholsonWeight_isPos
      Ts Tt (by decide) As At A rfl (nicholson_spt_s3.src_dst_mem _)
      (nicholson_spt_t3.src_dst_mem _) nicholson_spt_s3.isTree nicholson_spt_t3.isTree 0 8
      nicholson_spt_s3.root_mem nicholson_spt_t3.root_mem e (u := 1) (v := 4)
      (nicholsonEdge_coe 1 4 (by decide)) (by decide) (by decide)
    have c2 := twoTrees_larsJoinCandidate_ts_tt_neg nicholsonOrientation nicholsonWeight_isPos
      Ts Tt (by decide) As At A rfl (nicholson_spt_s3.src_dst_mem _)
      (nicholson_spt_t3.src_dst_mem _) nicholson_spt_s3.isTree nicholson_spt_t3.isTree 0 8
      nicholson_spt_s3.root_mem nicholson_spt_t3.root_mem e (u := 1) (v := 4)
      (nicholsonEdge_coe 1 4 (by decide)) (by decide) (by decide)
    dsimp only at c1 c2
    rw [treeDist_eq_wDist nicholson_spt_s3 1 (by decide),
      treeDist_eq_wDist nicholson_spt_t3 4 (by decide),
      Finset.sum_congr rfl fun x hx ↦ treeDist_eq_wDist nicholson_spt_s3 x hx, hsumS,
      Finset.sum_congr rfl fun x hx ↦ treeDist_eq_wDist nicholson_spt_t3 x hx, hsumT,
      edgeWeight_eq_of_eq_mk nicholsonOrientation nicholsonWeight_symm
        (nicholsonEdge_coe 1 4 (by decide))] at c1 c2
    have hsigma : (if nicholsonOrientation.src e = 1 then (1 : ℝ) else -1) = 1 := by
      simp [e]
    rw [hsigma] at c1 c2
    have h1 : larsJoinCandidate nicholsonOrientation nicholsonWeight 0 8 A sgn e 1 = 7 / 71 := by
      rw [c1]; simp [Ts, Tt, nicholson_weightedDist_zero, nicholson_weightedDist_eight,
        nicholsonWeight_def]
      norm_num
    have h2 : larsJoinCandidate nicholsonOrientation nicholsonWeight 0 8 A sgn e (-1) =
        -7 / 25 := by
      rw [c2]; simp [Ts, Tt, nicholson_weightedDist_zero, nicholson_weightedDist_eight,
        nicholsonWeight_def]
      norm_num
    rw [larsJoinTime_eq_of_cand_pair nicholsonOrientation nicholsonWeight 0 8 A sgn _ e
      (Or.inl rfl) h1 h2]
    simp only [WithTop.coe_lt_coe]
    norm_num
  refine ⟨hlit, hjoin, hlars, ?_⟩
  rw [hlit, hjoin]; norm_num

end TwoTreesJoinRefutations

/-! ### Formalization Note 3: Section 5(a) display (`main-ArXiv.tex:1007`) -/

section Sec5aRefutation

/-- Literal second term of the Section 5(a) joining-time maximum display (`main-ArXiv.tex:1007`),
which mistakenly subtracts `∑_{x ∈ Ts} d_s x` instead of `∑_{x ∈ Tt} d_t x`. -/
noncomputable def sec5aLiteralSecondTerm {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (s t : V) (Ts Tt : Finset V) (u v : V) : ℝ :=
  1 / ((Tt.card : ℝ) * (G.weightedDist w t u + w u v) - ∑ x ∈ Ts, G.weightedDist w s x)

/-- Definitional formula for `sec5aLiteralSecondTerm`. -/
lemma sec5aLiteralSecondTerm_def {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (s t : V) (Ts Tt : Finset V) (u v : V) :
    sec5aLiteralSecondTerm G w s t Ts Tt u v =
      1 / ((Tt.card : ℝ) * (G.weightedDist w t u + w u v) -
        ∑ x ∈ Ts, G.weightedDist w s x) := by
  rfl

/-- Refutation of the literal Section 5(a) display (`main-ArXiv.tex:1007`) on Nicholson Step 1
(`Ts = {0}`, `Tt = {5, 7, 8}`, edge `(4, 7)` minimizing `d_8(u) + w(u, v)` on `Tt × Ω`): the
literal second term yields `1 / 9`, whereas the true joining time is `1 / 5`. -/
theorem sec5a_display_refutation :
    let Ts : Finset (Fin 9) := {0}
    let Tt : Finset (Fin 9) := {5, 7, 8}
    let At : Finset nicholsonGraph.edgeSet :=
      {nicholsonEdge 5 8 (by decide), nicholsonEdge 7 8 (by decide)}
    let sgn := twoTreesSign nicholsonOrientation Ts Tt ∅ At At
      nicholson_spt_s1.isTree nicholson_spt_t1.isTree 0 8
      nicholson_spt_s1.root_mem nicholson_spt_t1.root_mem
    let e := nicholsonEdge 4 7 (by decide)
    (∀ u' ∈ Tt, ∀ v' ∉ Ts ∪ Tt, nicholsonGraph.Adj u' v' →
      nicholsonGraph.weightedDist nicholsonWeight 8 7 + nicholsonWeight 7 4 ≤
        nicholsonGraph.weightedDist nicholsonWeight 8 u' + nicholsonWeight u' v') ∧
    sec5aLiteralSecondTerm nicholsonGraph nicholsonWeight 0 8 Ts Tt 7 4 = 1 / 9 ∧
    twoTreesJoinVal nicholsonOrientation nicholsonWeight 0 8 Ts Tt e = 1 / 5 ∧
    larsJoinTime nicholsonOrientation nicholsonWeight 0 8 At sgn ((1 / 2 : ℝ) : WithTop ℝ) e =
      1 / 5 ∧
    sec5aLiteralSecondTerm nicholsonGraph nicholsonWeight 0 8 Ts Tt 7 4 ≠
      twoTreesJoinVal nicholsonOrientation nicholsonWeight 0 8 Ts Tt e := by
  intro Ts Tt At sgn e
  have hmin : ∀ u' ∈ Tt, ∀ v' ∉ Ts ∪ Tt, nicholsonGraph.Adj u' v' →
      nicholsonGraph.weightedDist nicholsonWeight 8 7 + nicholsonWeight 7 4 ≤
        nicholsonGraph.weightedDist nicholsonWeight 8 u' + nicholsonWeight u' v' := by
    intro u' hu' v' hv' hadj
    fin_cases u' <;> fin_cases v' <;>
      first
      | (simp [Tt] at hu'; done)
      | (simp [Ts, Tt] at hv'; done)
      | (exact absurd hadj (by decide))
      | (simp [nicholson_weightedDist_eight, nicholsonWeight_def]; done)
      | (simp [nicholson_weightedDist_eight, nicholsonWeight_def]; norm_num)
  have hlit : sec5aLiteralSecondTerm nicholsonGraph nicholsonWeight 0 8 Ts Tt 7 4 = 1 / 9 := by
    rw [sec5aLiteralSecondTerm_def]
    simp [Ts, Tt, nicholson_weightedDist_zero, nicholson_weightedDist_eight, nicholsonWeight_def]
    norm_num
  have hjoin : twoTreesJoinVal nicholsonOrientation nicholsonWeight 0 8 Ts Tt e = 1 / 5 := by
    rw [twoTreesJoinVal_tt_omega nicholsonOrientation nicholsonWeight (by decide) (u := 7) (v := 4)
      (by rw [nicholsonEdge_coe, Sym2.eq_swap]) (by decide) (by decide) (by decide), tsFrontDen_def]
    simp [Tt, nicholson_weightedDist_eight, nicholsonWeight_def]; norm_num
  have hlars :
      larsJoinTime nicholsonOrientation nicholsonWeight 0 8 At sgn
        ((1 / 2 : ℝ) : WithTop ℝ) e = 1 / 5 := by
    have hsumT : ∑ x ∈ Tt, nicholsonGraph.weightedDist nicholsonWeight 8 x = 4 := by
      simp [Tt, nicholson_weightedDist_eight]; norm_num
    have hA : At = (∅ : Finset nicholsonGraph.edgeSet) ∪ At := by simp
    have c1 := twoTrees_larsJoinCandidate_tt_omega nicholsonOrientation nicholsonWeight_isPos
      Ts Tt (by decide) ∅ At At hA (nicholson_spt_s1.src_dst_mem _)
      (nicholson_spt_t1.src_dst_mem _) nicholson_spt_s1.isTree nicholson_spt_t1.isTree 0 8
      nicholson_spt_s1.root_mem nicholson_spt_t1.root_mem e (u := 7) (v := 4)
      (by rw [nicholsonEdge_coe, Sym2.eq_swap]) (by decide) (by decide) (by decide)
    have c2 := twoTrees_larsJoinCandidate_tt_omega_neg nicholsonOrientation nicholsonWeight_isPos
      Ts Tt (by decide) ∅ At At hA (nicholson_spt_s1.src_dst_mem _)
      (nicholson_spt_t1.src_dst_mem _) nicholson_spt_s1.isTree nicholson_spt_t1.isTree 0 8
      nicholson_spt_s1.root_mem nicholson_spt_t1.root_mem e (u := 7) (v := 4)
      (by rw [nicholsonEdge_coe, Sym2.eq_swap]) (by decide) (by decide) (by decide)
    dsimp only at c1 c2
    rw [treeDist_eq_wDist nicholson_spt_t1 7 (by decide),
      Finset.sum_congr rfl fun x hx ↦ treeDist_eq_wDist nicholson_spt_t1 x hx, hsumT,
      edgeWeight_eq_of_eq_mk nicholsonOrientation nicholsonWeight_symm
        (by rw [nicholsonEdge_coe, Sym2.eq_swap])] at c1 c2
    have hsigma : (if nicholsonOrientation.dst e = 7 then (1 : ℝ) else -1) = 1 := by
      simp [e]
    rw [hsigma] at c1 c2
    have h1 : larsJoinCandidate nicholsonOrientation nicholsonWeight 0 8 At sgn e 1 = 1 / 5 := by
      rw [c1]; simp [Tt, nicholson_weightedDist_eight, nicholsonWeight_def]; norm_num
    have h2 : larsJoinCandidate nicholsonOrientation nicholsonWeight 0 8 At sgn e (-1) = -1 := by
      rw [c2]; simp [Tt, nicholson_weightedDist_eight, nicholsonWeight_def]; norm_num
    rw [larsJoinTime_eq_of_cand_pair nicholsonOrientation nicholsonWeight 0 8 At sgn _ e
      (Or.inl rfl) h1 h2]
    simp only [WithTop.coe_lt_coe]
    norm_num
  refine ⟨hmin, hlit, hjoin, hlars, ?_⟩
  rw [hlit, hjoin]; norm_num

end Sec5aRefutation

/-! ### Formalization Notes 4–5: Equation (17) and Section 5(c) (`main-ArXiv.tex:1154,1159`) -/

section PostConnCrossAndSec5cRefutations

/-- Literal Equation (17) (`main-ArXiv.tex:1154`) crossing-ratio formula on a merged active tree
`(S, A)` rooted at `s`, which evaluates `d_s v` instead of `singleTreeSignedPot`. -/
noncomputable def postConnCrossLiteralRatio {V : Type*} {G : SimpleGraph V} (o : EdgeOrientation G)
    (w : V → V → ℝ) (S : Finset V) (A : Finset G.edgeSet)
    (hTS : ((activeEdgeGraph G A).induce (S : Set V)).IsTree) (s : V) (hs : s ∈ S)
    (e : A) : ℝ :=
  let R := treeSubtree o S A hTS s hs e
  1 / (∑ v ∈ R, G.weightedDist w s v -
    (R.card : ℝ) / (S.card : ℝ) * ∑ v ∈ S, G.weightedDist w s v)

/-- Definitional formula for `postConnCrossLiteralRatio`. -/
lemma postConnCrossLiteralRatio_def {V : Type*} {G : SimpleGraph V} (o : EdgeOrientation G)
    (w : V → V → ℝ) (S : Finset V) (A : Finset G.edgeSet)
    (hTS : ((activeEdgeGraph G A).induce (S : Set V)).IsTree) (s : V) (hs : s ∈ S)
    (e : A) :
    postConnCrossLiteralRatio o w S A hTS s hs e =
      1 / (∑ v ∈ treeSubtree o S A hTS s hs e, G.weightedDist w s v -
        ((treeSubtree o S A hTS s hs e).card : ℝ) / (S.card : ℝ) *
          ∑ v ∈ S, G.weightedDist w s v) := by
  rfl

private lemma step4_endpoints_mem' :
    ∀ e ∈ nicholsonA4, ∀ v, v ∈ e.1 → v ∈ nicholsonS4 := by
  intro e he v hv
  simp only [nicholsonA4_def, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · rw [nicholsonEdge_coe, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> simp [nicholsonS4_def]

private lemma step4_subtree_01 :
    treeSubtree nicholsonOrientation nicholsonS4 nicholsonA4 nicholson_step4_isTree 0
      (by simp [nicholsonS4_def])
      ⟨nicholsonEdge 0 1 (by decide), by simp [nicholsonA4_def]⟩ = {1, 2, 4, 5, 7, 8} := by
  let h0 : (0 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
  let h1 : (1 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
  let h2 : (2 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
  let h4 : (4 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
  let h5 : (5 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
  let h7 : (7 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
  let h8 : (8 : Fin 9) ∈ nicholsonS4 := by simp [nicholsonS4_def]
  let T4 := (activeEdgeGraph nicholsonGraph nicholsonA4).induce (nicholsonS4 : Set (Fin 9))
  let p1 : T4.Walk ⟨1, h1⟩ ⟨0, h0⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 0 1 (by decide)) (by simp [nicholsonA4_def])
      (by rw [nicholsonEdge_coe, Sym2.eq_swap])) Walk.nil
  let p2 : T4.Walk ⟨2, h2⟩ ⟨0, h0⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 1 2 (by decide)) (by simp [nicholsonA4_def])
      (by rw [nicholsonEdge_coe, Sym2.eq_swap])) p1
  let p5 : T4.Walk ⟨5, h5⟩ ⟨0, h0⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 2 5 (by decide)) (by simp [nicholsonA4_def])
      (by rw [nicholsonEdge_coe, Sym2.eq_swap])) p2
  let p8 : T4.Walk ⟨8, h8⟩ ⟨0, h0⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 5 8 (by decide)) (by simp [nicholsonA4_def])
      (by rw [nicholsonEdge_coe, Sym2.eq_swap])) p5
  let p7 : T4.Walk ⟨7, h7⟩ ⟨0, h0⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 7 8 (by decide)) (by simp [nicholsonA4_def])
      (nicholsonEdge_coe 7 8 (by decide))) p8
  let p4 : T4.Walk ⟨4, h4⟩ ⟨0, h0⟩ :=
    Walk.cons (activeAdj_of_mem (nicholsonEdge 4 7 (by decide)) (by simp [nicholsonA4_def])
      (nicholsonEdge_coe 4 7 (by decide))) p7
  ext v
  rcases (by fin_cases v <;> decide :
    v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (root_notMem_treeSubtree _ _ _ _ _ _ _) (by decide)
  · rw [mem_treeSubtree_iff, subsetPathMatrix_of_isPath nicholsonOrientation step4_endpoints_mem'
      nicholson_step4_isTree (by simp [nicholsonS4_def]) h0 h1 (p := p1)
      (by rw [Walk.isPath_def]; simp [p1, Subtype.ext_iff])]
    dsimp only [p1]
    rw [walkLiftIncidence_cons, walkLiftIncidence_nil]
    simp [stepIndicator_apply, nicholsonS4_def]
  · rw [mem_treeSubtree_iff, subsetPathMatrix_of_isPath nicholsonOrientation step4_endpoints_mem'
      nicholson_step4_isTree (by simp [nicholsonS4_def]) h0 h2 (p := p2)
      (by rw [Walk.isPath_def]; simp [p2, p1, Subtype.ext_iff])]
    dsimp only [p2, p1]
    rw [walkLiftIncidence_cons, walkLiftIncidence_cons, walkLiftIncidence_nil]
    simp [stepIndicator_apply, nicholsonS4_def]
  · exact iff_of_false (fun h ↦ absurd (treeSubtree_subset _ _ _ _ _ _ _ h)
      (by simp [nicholsonS4_def])) (by decide)
  · rw [mem_treeSubtree_iff, subsetPathMatrix_of_isPath nicholsonOrientation step4_endpoints_mem'
      nicholson_step4_isTree (by simp [nicholsonS4_def]) h0 h4 (p := p4)
      (by rw [Walk.isPath_def]; simp [p4, p7, p8, p5, p2, p1, Subtype.ext_iff])]
    dsimp only [p4, p7, p8, p5, p2, p1]
    iterate 6 rw [walkLiftIncidence_cons]
    rw [walkLiftIncidence_nil]
    simp [stepIndicator_apply, nicholsonS4_def]
  · rw [mem_treeSubtree_iff, subsetPathMatrix_of_isPath nicholsonOrientation step4_endpoints_mem'
      nicholson_step4_isTree (by simp [nicholsonS4_def]) h0 h5 (p := p5)
      (by rw [Walk.isPath_def]; simp [p5, p2, p1, Subtype.ext_iff])]
    dsimp only [p5, p2, p1]
    iterate 3 rw [walkLiftIncidence_cons]
    rw [walkLiftIncidence_nil]
    simp [stepIndicator_apply, nicholsonS4_def]
  · exact iff_of_false (fun h ↦ absurd (treeSubtree_subset _ _ _ _ _ _ _ h)
      (by simp [nicholsonS4_def])) (by decide)
  · rw [mem_treeSubtree_iff, subsetPathMatrix_of_isPath nicholsonOrientation step4_endpoints_mem'
      nicholson_step4_isTree (by simp [nicholsonS4_def]) h0 h7 (p := p7)
      (by rw [Walk.isPath_def]; simp [p7, p8, p5, p2, p1, Subtype.ext_iff])]
    dsimp only [p7, p8, p5, p2, p1]
    iterate 5 rw [walkLiftIncidence_cons]
    rw [walkLiftIncidence_nil]
    simp [stepIndicator_apply, nicholsonS4_def]
  · rw [mem_treeSubtree_iff, subsetPathMatrix_of_isPath nicholsonOrientation step4_endpoints_mem'
      nicholson_step4_isTree (by simp [nicholsonS4_def]) h0 h8 (p := p8)
      (by rw [Walk.isPath_def]; simp [p8, p5, p2, p1, Subtype.ext_iff])]
    dsimp only [p8, p5, p2, p1]
    iterate 4 rw [walkLiftIncidence_cons]
    rw [walkLiftIncidence_nil]
    simp [stepIndicator_apply, nicholsonS4_def]

/-- Refutation of the literal Equation (17) (`main-ArXiv.tex:1154`) on Nicholson Step 4
(`S = nicholsonS4`, `A = nicholsonA4`, edge `(0, 1)`): the literal formula yields `1 / 5`, whereas
the true crossing ratio `a_e / b_e` is `7 / 32`. -/
theorem postConnCross_refutation :
    let e : nicholsonA4 := ⟨nicholsonEdge 0 1 (by decide), by simp [nicholsonA4_def]⟩
    postConnCrossLiteralRatio nicholsonOrientation nicholsonWeight nicholsonS4 nicholsonA4
      nicholson_step4_isTree 0 (by simp [nicholsonS4_def]) e = 1 / 5 ∧
    larsA nicholsonOrientation nicholsonWeight 0 8 nicholsonA4 e /
      larsB nicholsonOrientation nicholsonWeight nicholsonA4 (fun _ ↦ 1) e = 7 / 32 ∧
    postConnCrossLiteralRatio nicholsonOrientation nicholsonWeight nicholsonS4 nicholsonA4
        nicholson_step4_isTree 0 (by simp [nicholsonS4_def]) e ≠
      larsA nicholsonOrientation nicholsonWeight 0 8 nicholsonA4 e /
        larsB nicholsonOrientation nicholsonWeight nicholsonA4 (fun _ ↦ 1) e := by
  intro e
  have hlit : postConnCrossLiteralRatio nicholsonOrientation nicholsonWeight nicholsonS4 nicholsonA4
      nicholson_step4_isTree 0 (by simp [nicholsonS4_def]) e = 1 / 5 := by
    rw [postConnCrossLiteralRatio_def, step4_subtree_01]
    simp [nicholsonS4_def, nicholson_weightedDist_zero]
    norm_num
  have hβ0 := nicholson_step4_larsBeta_eq 0 (nicholsonEdge 0 1 (by decide))
  have hβ1 := nicholson_step4_larsBeta_eq 1 (nicholsonEdge 0 1 (by decide))
  rw [larsBeta_apply_mem _ _ _ _ _ _ _ e.2, larsBetaActive_apply, zero_mul, sub_zero] at hβ0
  rw [larsBeta_apply_mem _ _ _ _ _ _ _ e.2, larsBetaActive_apply, one_mul] at hβ1
  simp only [↓reduceIte] at hβ0 hβ1
  have he_eta : (⟨e.1, e.2⟩ : nicholsonA4) = e := Subtype.eta e e.2
  rw [he_eta] at hβ0 hβ1
  have hA0 : larsA nicholsonOrientation nicholsonWeight 0 8 nicholsonA4 e = 3 := by linarith
  have hB0 : larsB nicholsonOrientation nicholsonWeight nicholsonA4 (fun _ ↦ 1) e = 96 / 7 := by
    linarith
  have htrue : larsA nicholsonOrientation nicholsonWeight 0 8 nicholsonA4 e /
      larsB nicholsonOrientation nicholsonWeight nicholsonA4 (fun _ ↦ 1) e = 7 / 32 := by
    rw [hA0, hB0]; norm_num
  refine ⟨hlit, htrue, ?_⟩
  rw [hlit, htrue]; norm_num

/-- Minimal 4-vertex tree (`0-1-2` with leaf `3` attached at `1`) used to refute
`main-ArXiv.tex:1159`. -/
def tree4Graph : SimpleGraph (Fin 4) where
  Adj i j := s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(1, 3)
  symm := ⟨fun i j h ↦ by have hsw : s(j, i) = s(i, j) := Sym2.eq_swap; rwa [hsw]⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> exact absurd h (by decide)⟩

/-- Adjacency characterization in `tree4Graph`. -/
@[simp]
theorem tree4Graph_adj (i j : Fin 4) :
    tree4Graph.Adj i j ↔ s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(1, 3) := by
  rfl

/-- Decidability of adjacency in `tree4Graph`. -/
instance instDecidableRelTree4GraphAdj : DecidableRel tree4Graph.Adj := fun i j ↦
  decidable_of_iff' _ (tree4Graph_adj i j)

/-- Unit symmetric edge weight function on `tree4Graph`. -/
def tree4Weight (_ _ : Fin 4) : ℝ := 1

/-- Definitional formula for `tree4Weight`. -/
lemma tree4Weight_def : tree4Weight = fun (_ _ : Fin 4) ↦ (1 : ℝ) := by rfl

/-- Evaluation of `tree4Weight`. -/
@[simp]
lemma tree4Weight_apply (i j : Fin 4) : tree4Weight i j = 1 := by rfl

/-- `tree4Weight` is a positive symmetric edge weight on `tree4Graph`. -/
theorem tree4Weight_isPos : tree4Graph.IsPosEdgeWeight tree4Weight :=
  ⟨fun _ _ _ ↦ by norm_num [tree4Weight_apply], fun _ _ ↦ rfl⟩

/-- Canonical orientation `src < dst` on `tree4Graph`. -/
def tree4Orientation : EdgeOrientation tree4Graph where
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

/-- Definitional formula for `tree4Orientation` source. -/
lemma tree4Orientation_src_def (e : tree4Graph.edgeSet) :
    tree4Orientation.src e = Sym2.lift ⟨min, min_comm⟩ e.1 := by rfl

/-- Definitional formula for `tree4Orientation` target. -/
lemma tree4Orientation_dst_def (e : tree4Graph.edgeSet) :
    tree4Orientation.dst e = Sym2.lift ⟨max, max_comm⟩ e.1 := by rfl

/-- Canonical edge constructor for `tree4Graph`. -/
def tree4Edge (i j : Fin 4) (h : tree4Graph.Adj i j) : tree4Graph.edgeSet :=
  ⟨s(i, j), tree4Graph.mem_edgeSet.mpr h⟩

/-- Definitional formula for `tree4Edge`. -/
lemma tree4Edge_def (i j : Fin 4) (h : tree4Graph.Adj i j) :
    tree4Edge i j h = ⟨s(i, j), tree4Graph.mem_edgeSet.mpr h⟩ := by rfl

/-- Underlying unordered pair of `tree4Edge`. -/
@[simp]
lemma tree4Edge_coe (i j : Fin 4) (h : tree4Graph.Adj i j) :
    (tree4Edge i j h).1 = s(i, j) := by rfl

/-- Equality characterization for `tree4Edge`. -/
lemma tree4Edge_eq_iff (i₁ j₁ : Fin 4) (h₁ : tree4Graph.Adj i₁ j₁)
    (i₂ j₂ : Fin 4) (h₂ : tree4Graph.Adj i₂ j₂) :
    tree4Edge i₁ j₁ h₁ = tree4Edge i₂ j₂ h₂ ↔ s(i₁, j₁) = s(i₂, j₂) :=
  Subtype.ext_iff

/-- Source of `tree4Edge` under `tree4Orientation`. -/
@[simp]
lemma tree4Orientation_src_edge (i j : Fin 4) (h : tree4Graph.Adj i j) :
    tree4Orientation.src (tree4Edge i j h) = min i j := by rfl

/-- Target of `tree4Edge` under `tree4Orientation`. -/
@[simp]
lemma tree4Orientation_dst_edge (i j : Fin 4) (h : tree4Graph.Adj i j) :
    tree4Orientation.dst (tree4Edge i j h) = max i j := by rfl

/-- Edge weight of `tree4Edge` under `tree4Orientation`. -/
@[simp]
lemma tree4Edge_weight (i j : Fin 4) (h : tree4Graph.Adj i j) :
    edgeWeight tree4Orientation tree4Weight (tree4Edge i j h) = 1 := by
  rw [edgeWeight_def, tree4Weight_apply]

/-- `tree4Graph` is a tree. -/
theorem tree4Graph_isTree : tree4Graph.IsTree := by
  have hconn : tree4Graph.Connected := by
    have h1 : ∀ v : Fin 4, tree4Graph.Reachable 1 v := fun v ↦ by
      fin_cases v
      · exact Adj.reachable (by decide)
      · exact Reachable.rfl
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
    exact Connected.mk fun u v ↦ (h1 u).symm.trans (h1 v)
  refine ⟨hconn, fun v c hc ↦ ?_⟩
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | cons h₁ q =>
    rename_i u
    have htr := (Walk.isTrail_cons _ _).mp hc.isTrail
    cases q with
    | nil => exact h₁.ne rfl
    | cons h₂ q' =>
      rename_i w
      have htr2 := (Walk.isTrail_cons _ _).mp htr.1
      have hne₁ : s(v, u) ≠ s(u, w) := fun heq ↦ htr.2 (by simp [heq])
      cases q' with
      | nil =>
        rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
          first
          | exact absurd h₁ (by decide)
          | exact absurd (by decide) hne₁
      | cons h₃ q'' =>
        rename_i z
        have hne₂ : s(u, w) ≠ s(w, z) := fun heq ↦ htr2.2 (by simp [heq])
        rcases fin4_cases v with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases w with rfl | rfl | rfl | rfl <;>
          rcases fin4_cases z with rfl | rfl | rfl | rfl <;>
          first
          | exact absurd h₁ (by decide)
          | exact absurd h₂ (by decide)
          | exact absurd h₃ (by decide)
          | exact absurd (by decide) hne₁
          | exact absurd (by decide) hne₂

private lemma tree4_potential_zero :
    (∀ v : Fin 4, tree4Graph.weightedDist tree4Weight 0 v = ![0, 1, 2, 2] v) ∧
    (∀ v : Fin 4, ∃! p : tree4Graph.Walk 0 v,
      p.IsPath ∧ p.weight tree4Weight = tree4Graph.weightedDist tree4Weight 0 v) := by
  let d : Fin 4 → ℝ := ![0, 1, 2, 2]
  let par : Fin 4 → Fin 4 := ![0, 0, 1, 1]
  refine uniqueShortestPaths_from_potential tree4Graph_isTree.connected tree4Weight_isPos
    0 d par (by simp [d]) ?_ ?_ ?_
  · intro x y hxy
    fin_cases x <;> fin_cases y <;>
      first
      | exact absurd hxy (by decide)
      | (simp [d, tree4Weight_apply]; done)
      | (simp [d, tree4Weight_apply]; norm_num)
  · intro x y hxy heq
    fin_cases x <;> fin_cases y <;>
      first | exact absurd hxy (by decide) |
      (simp only [d, par, tree4Weight_apply] at heq ⊢
       first | (norm_num at heq; done) | exact ⟨by decide, by decide⟩)
  · let p0 : tree4Graph.Walk 0 0 := Walk.nil
    let p1 : tree4Graph.Walk 0 1 := p0.concat (by decide)
    let p2 : tree4Graph.Walk 0 2 := p1.concat (by decide)
    let p3 : tree4Graph.Walk 0 3 := p1.concat (by decide)
    intro v; fin_cases v
    · exact ⟨p0, by simp [p0], by simp [p0, d]⟩
    · exact ⟨p1, by rw [Walk.isPath_def]; decide, by simp [p1, p0, d]⟩
    · exact ⟨p2, by rw [Walk.isPath_def]; decide, by simp [p2, p1, p0, d]; norm_num⟩
    · exact ⟨p3, by rw [Walk.isPath_def]; decide, by simp [p3, p1, p0, d]; norm_num⟩

private lemma tree4_potential_two :
    (∀ v : Fin 4, tree4Graph.weightedDist tree4Weight 2 v = ![2, 1, 0, 2] v) ∧
    (∀ v : Fin 4, ∃! p : tree4Graph.Walk 2 v,
      p.IsPath ∧ p.weight tree4Weight = tree4Graph.weightedDist tree4Weight 2 v) := by
  let d : Fin 4 → ℝ := ![2, 1, 0, 2]
  let par : Fin 4 → Fin 4 := ![1, 2, 2, 1]
  refine uniqueShortestPaths_from_potential tree4Graph_isTree.connected tree4Weight_isPos
    2 d par (by simp [d]) ?_ ?_ ?_
  · intro x y hxy
    fin_cases x <;> fin_cases y <;>
      first
      | exact absurd hxy (by decide)
      | (simp [d, tree4Weight_apply]; done)
      | (simp [d, tree4Weight_apply]; norm_num)
  · intro x y hxy heq
    fin_cases x <;> fin_cases y <;>
      first | exact absurd hxy (by decide) |
      (simp only [d, par, tree4Weight_apply] at heq ⊢
       first | (norm_num at heq; done) | exact ⟨by decide, by decide⟩)
  · let p2 : tree4Graph.Walk 2 2 := Walk.nil
    let p1 : tree4Graph.Walk 2 1 := p2.concat (by decide)
    let p0 : tree4Graph.Walk 2 0 := p1.concat (by decide)
    let p3 : tree4Graph.Walk 2 3 := p1.concat (by decide)
    intro v; fin_cases v
    · exact ⟨p0, by rw [Walk.isPath_def]; decide, by simp [p0, p1, p2, d]; norm_num⟩
    · exact ⟨p1, by rw [Walk.isPath_def]; decide, by simp [p1, p2, d]⟩
    · exact ⟨p2, by simp [p2], by simp [p2, d]⟩
    · exact ⟨p3, by rw [Walk.isPath_def]; decide, by simp [p3, p1, p2, d]; norm_num⟩

/-- `tree4Graph` satisfies Assumption A1 (`HasUniqueShortestPaths`) between `0` and `2`. -/
theorem tree4_hasUniqueShortestPaths :
    HasUniqueShortestPaths tree4Graph tree4Weight 0 2 :=
  hasUniqueShortestPaths_iff.mpr ⟨tree4_potential_zero.2, tree4_potential_two.2⟩

/-- Shortest-path tree `(Ts, As) = ({0, 1, 3}, {(0,1), (1,3)})` rooted at `0` in `tree4Graph`. -/
theorem tree4_spt_s :
    IsShortestPathTree tree4Graph tree4Weight 0 {0, 1, 3}
      {tree4Edge 0 1 (by decide), tree4Edge 1 3 (by decide)} := by
  have h1 := isShortestPathTree_extend_one tree4Weight_isPos
    (isShortestPathTree_singleton tree4Weight_isPos 0) (u := 0) (v := 1)
    (Finset.mem_singleton_self 0) (by decide) (e := tree4Edge 0 1 (by decide))
    (tree4Edge_coe 0 1 (by decide)) (by simp [tree4_potential_zero.1])
  have h2 := isShortestPathTree_extend_one tree4Weight_isPos h1 (u := 1) (v := 3)
    (by decide) (by decide) (e := tree4Edge 1 3 (by decide))
    (tree4Edge_coe 1 3 (by decide)) (by simp [tree4_potential_zero.1]; norm_num)
  have hS : insert (3 : Fin 4) (insert 1 ({0} : Finset (Fin 4))) = {0, 1, 3} := by
    ext x; fin_cases x <;> decide
  have hA : insert (tree4Edge 1 3 (by decide))
      (insert (tree4Edge 0 1 (by decide)) (∅ : Finset tree4Graph.edgeSet)) =
      {tree4Edge 0 1 (by decide), tree4Edge 1 3 (by decide)} := by
    ext x; simp [Finset.mem_insert]; tauto
  rwa [hS, hA] at h2

/-- Full spanning shortest-path tree `({0, 1, 2, 3}, {(0,1), (1,2), (1,3)})` in `tree4Graph`. -/
theorem tree4_spt_all :
    IsShortestPathTree tree4Graph tree4Weight 0 {0, 1, 2, 3}
      {tree4Edge 0 1 (by decide), tree4Edge 1 2 (by decide), tree4Edge 1 3 (by decide)} := by
  have h3 := isShortestPathTree_extend_one tree4Weight_isPos tree4_spt_s (u := 1) (v := 2)
    (by decide) (by decide) (e := tree4Edge 1 2 (by decide))
    (tree4Edge_coe 1 2 (by decide)) (by simp [tree4_potential_zero.1]; norm_num)
  have hS : insert (2 : Fin 4) ({0, 1, 3} : Finset (Fin 4)) = {0, 1, 2, 3} := by
    ext x; fin_cases x <;> decide
  have hA : insert (tree4Edge 1 2 (by decide))
      ({tree4Edge 0 1 (by decide), tree4Edge 1 3 (by decide)} : Finset tree4Graph.edgeSet) =
      {tree4Edge 0 1 (by decide), tree4Edge 1 2 (by decide), tree4Edge 1 3 (by decide)} := by
    ext x; simp [Finset.mem_insert]; tauto
  rwa [hS, hA] at h3

/-- Literal right-hand side of the Section 5(c) display (`main-ArXiv.tex:1159`) for an active
edge `e ∈ As` with `s`-tree descendant subtree `R = treeSubtree o Ts As hTs s hs e`. -/
noncomputable def sec5cLiteralDisplay {V : Type*} {G : SimpleGraph V} (o : EdgeOrientation G)
    (w : V → V → ℝ) (s t : V) (Ts Tt : Finset V) (As : Finset G.edgeSet)
    (hTs : ((activeEdgeGraph G As).induce (Ts : Set V)).IsTree) (hs : s ∈ Ts) (e : As) : ℝ :=
  let R := treeSubtree o Ts As hTs s hs e
  let gamma := (Ts.card : ℝ) * (Tt.card : ℝ) * G.weightedDist w s t -
    (Tt.card : ℝ) * ∑ v ∈ Ts, G.weightedDist w s v -
    (Ts.card : ℝ) * ∑ v ∈ Tt, G.weightedDist w t v
  gamma + (Ts.card : ℝ) * ∑ v ∈ R, G.weightedDist w s v -
    (R.card : ℝ) * ∑ v ∈ Ts, G.weightedDist w s v -
    (Tt.card : ℝ) * ∑ v ∈ R, G.weightedDist w t v +
    (R.card : ℝ) * ∑ v ∈ Tt, G.weightedDist w t v

/-- Definitional formula for `sec5cLiteralDisplay`. -/
lemma sec5cLiteralDisplay_def {V : Type*} {G : SimpleGraph V} (o : EdgeOrientation G)
    (w : V → V → ℝ) (s t : V) (Ts Tt : Finset V) (As : Finset G.edgeSet)
    (hTs : ((activeEdgeGraph G As).induce (Ts : Set V)).IsTree) (hs : s ∈ Ts) (e : As) :
    sec5cLiteralDisplay o w s t Ts Tt As hTs hs e =
      ((Ts.card : ℝ) * (Tt.card : ℝ) * G.weightedDist w s t -
        (Tt.card : ℝ) * ∑ v ∈ Ts, G.weightedDist w s v -
        (Ts.card : ℝ) * ∑ v ∈ Tt, G.weightedDist w t v) +
        (Ts.card : ℝ) * ∑ v ∈ treeSubtree o Ts As hTs s hs e, G.weightedDist w s v -
        ((treeSubtree o Ts As hTs s hs e).card : ℝ) * ∑ v ∈ Ts, G.weightedDist w s v -
        (Tt.card : ℝ) * ∑ v ∈ treeSubtree o Ts As hTs s hs e, G.weightedDist w t v +
        ((treeSubtree o Ts As hTs s hs e).card : ℝ) * ∑ v ∈ Tt, G.weightedDist w t v := by
  rfl

/-- Refutation of the literal Section 5(c) display (`main-ArXiv.tex:1159`) on `tree4Graph`
(`s = 0`, `t = 2`, `Ts = {0, 1, 3}`, `Tt = {2}`, bridge `(1, 2)`, edge `e = (0, 1)`): here
`R_e^{(s)} = {1, 3}`, the literal display equals `3`, while `(|Ts| + |Tt|) / (a_e / b_e)` equals
`5` (with `a_e = 1` and `b_e = 5 / 4`). -/
theorem sec5c_display_refutation :
    let Ts : Finset (Fin 4) := {0, 1, 3}
    let Tt : Finset (Fin 4) := {2}
    let As : Finset tree4Graph.edgeSet :=
      {tree4Edge 0 1 (by decide), tree4Edge 1 3 (by decide)}
    let A : Finset tree4Graph.edgeSet :=
      {tree4Edge 0 1 (by decide), tree4Edge 1 2 (by decide), tree4Edge 1 3 (by decide)}
    let eS : As := ⟨tree4Edge 0 1 (by decide), by simp [As]⟩
    let eA : A := ⟨tree4Edge 0 1 (by decide), by simp [A]⟩
    treeSubtree tree4Orientation Ts As tree4_spt_s.isTree 0 tree4_spt_s.root_mem eS = {1, 3} ∧
    sec5cLiteralDisplay tree4Orientation tree4Weight 0 2 Ts Tt As tree4_spt_s.isTree
      tree4_spt_s.root_mem eS = 3 ∧
    larsA tree4Orientation tree4Weight 0 2 A eA = 1 ∧
    larsB tree4Orientation tree4Weight A (fun _ ↦ 1) eA = 5 / 4 ∧
    ((Ts.card : ℝ) + (Tt.card : ℝ)) /
      (larsA tree4Orientation tree4Weight 0 2 A eA /
        larsB tree4Orientation tree4Weight A (fun _ ↦ 1) eA) = 5 ∧
    sec5cLiteralDisplay tree4Orientation tree4Weight 0 2 Ts Tt As tree4_spt_s.isTree
        tree4_spt_s.root_mem eS ≠
      ((Ts.card : ℝ) + (Tt.card : ℝ)) /
        (larsA tree4Orientation tree4Weight 0 2 A eA /
          larsB tree4Orientation tree4Weight A (fun _ ↦ 1) eA) := by
  intro Ts Tt As A eS eA
  let S : Finset (Fin 4) := {0, 1, 2, 3}
  let T_s := (activeEdgeGraph tree4Graph As).induce (Ts : Set (Fin 4))
  let pS1 : T_s.Walk ⟨1, by decide⟩ ⟨0, tree4_spt_s.root_mem⟩ :=
    Walk.cons (activeAdj_of_mem (tree4Edge 0 1 (by decide)) (by simp [As])
      (by rw [tree4Edge_coe, Sym2.eq_swap])) Walk.nil
  let pS3 : T_s.Walk ⟨3, by decide⟩ ⟨0, tree4_spt_s.root_mem⟩ :=
    Walk.cons (activeAdj_of_mem (tree4Edge 1 3 (by decide)) (by simp [As])
      (by rw [tree4Edge_coe, Sym2.eq_swap])) pS1
  have hRs :
      treeSubtree tree4Orientation Ts As tree4_spt_s.isTree 0 tree4_spt_s.root_mem eS =
        {1, 3} := by
    ext v
    rcases fin4_cases v with rfl | rfl | rfl | rfl
    · exact iff_of_false (root_notMem_treeSubtree _ _ _ _ _ _ _) (by decide)
    · rw [mem_treeSubtree_iff, subsetPathMatrix_of_isPath tree4Orientation
        tree4_spt_s.endpoints_mem tree4_spt_s.isTree (by decide) tree4_spt_s.root_mem
        (by decide) (p := pS1) (by rw [Walk.isPath_def]; simp [pS1, Subtype.ext_iff])]
      dsimp only [pS1]
      rw [walkLiftIncidence_cons, walkLiftIncidence_nil]
      simp [eS, Ts, stepIndicator_apply]
    · exact iff_of_false (fun h ↦ absurd (treeSubtree_subset _ _ _ _ _ _ _ h) (by decide))
        (by decide)
    · rw [mem_treeSubtree_iff, subsetPathMatrix_of_isPath tree4Orientation
        tree4_spt_s.endpoints_mem tree4_spt_s.isTree (by decide) tree4_spt_s.root_mem
        (by decide) (p := pS3) (by rw [Walk.isPath_def]; simp [pS3, pS1, Subtype.ext_iff])]
      dsimp only [pS3, pS1]
      rw [walkLiftIncidence_cons, walkLiftIncidence_cons, walkLiftIncidence_nil]
      simp [eS, Ts, stepIndicator_apply]
  have hlit : sec5cLiteralDisplay tree4Orientation tree4Weight 0 2 Ts Tt As tree4_spt_s.isTree
      tree4_spt_s.root_mem eS = 3 := by
    rw [sec5cLiteralDisplay_def, hRs]
    simp only [Ts, Tt, tree4_potential_zero.1, tree4_potential_two.1]
    norm_num
  let T_all := (activeEdgeGraph tree4Graph A).induce (S : Set (Fin 4))
  let p1 : T_all.Walk ⟨1, by decide⟩ ⟨0, tree4_spt_all.root_mem⟩ :=
    Walk.cons (activeAdj_of_mem (tree4Edge 0 1 (by decide)) (by simp [A])
      (by rw [tree4Edge_coe, Sym2.eq_swap])) Walk.nil
  let p2 : T_all.Walk ⟨2, by decide⟩ ⟨0, tree4_spt_all.root_mem⟩ :=
    Walk.cons (activeAdj_of_mem (tree4Edge 1 2 (by decide)) (by simp [A])
      (by rw [tree4Edge_coe, Sym2.eq_swap])) p1
  let p3 : T_all.Walk ⟨3, by decide⟩ ⟨0, tree4_spt_all.root_mem⟩ :=
    Walk.cons (activeAdj_of_mem (tree4Edge 1 3 (by decide)) (by simp [A])
      (by rw [tree4Edge_coe, Sym2.eq_swap])) p1
  have hspm1 : ∀ e : A,
      subsetPathMatrix tree4Orientation S A tree4_spt_all.isTree 0 tree4_spt_all.root_mem e 1 =
        if e.1 = tree4Edge 0 1 (by decide) then -1 else 0 := fun e ↦ by
    rw [subsetPathMatrix_of_isPath tree4Orientation tree4_spt_all.endpoints_mem
      tree4_spt_all.isTree (by decide) tree4_spt_all.root_mem (by decide) (p := p1)
      (by rw [Walk.isPath_def]; simp [p1, Subtype.ext_iff])]
    dsimp only [p1]; rw [walkLiftIncidence_cons, walkLiftIncidence_nil]
    rcases e with ⟨e, he⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;>
    · simp [stepIndicator_apply, tree4Edge_eq_iff]
  have hspm2 : ∀ e : A,
      subsetPathMatrix tree4Orientation S A tree4_spt_all.isTree 0 tree4_spt_all.root_mem e 2 =
        if e.1 = tree4Edge 0 1 (by decide) ∨ e.1 = tree4Edge 1 2 (by decide) then -1 else 0 :=
    fun e ↦ by
      rw [subsetPathMatrix_of_isPath tree4Orientation tree4_spt_all.endpoints_mem
        tree4_spt_all.isTree (by decide) tree4_spt_all.root_mem (by decide) (p := p2)
        (by rw [Walk.isPath_def]; simp [p2, p1, Subtype.ext_iff])]
      dsimp only [p2, p1]
      rw [walkLiftIncidence_cons, walkLiftIncidence_cons, walkLiftIncidence_nil]
      rcases e with ⟨e, he⟩
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
      · simp [stepIndicator_apply, tree4Edge_eq_iff]
  have hspm3 : ∀ e : A,
      subsetPathMatrix tree4Orientation S A tree4_spt_all.isTree 0 tree4_spt_all.root_mem e 3 =
        if e.1 = tree4Edge 0 1 (by decide) ∨ e.1 = tree4Edge 1 3 (by decide) then -1 else 0 :=
    fun e ↦ by
      rw [subsetPathMatrix_of_isPath tree4Orientation tree4_spt_all.endpoints_mem
        tree4_spt_all.isTree (by decide) tree4_spt_all.root_mem (by decide) (p := p3)
        (by rw [Walk.isPath_def]; simp [p3, p1, Subtype.ext_iff])]
      dsimp only [p3, p1]
      rw [walkLiftIncidence_cons, walkLiftIncidence_cons, walkLiftIncidence_nil]
      rcases e with ⟨e, he⟩
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;>
      · simp [stepIndicator_apply, tree4Edge_eq_iff]
  have hRa :
      treeSubtree tree4Orientation S A tree4_spt_all.isTree 0 tree4_spt_all.root_mem eA =
        {1, 2, 3} := by
    ext v
    rcases fin4_cases v with rfl | rfl | rfl | rfl
    · exact iff_of_false (root_notMem_treeSubtree _ _ _ _ _ _ _) (by decide)
    · rw [mem_treeSubtree_iff, hspm1 eA]; simp [S, eA]
    · rw [mem_treeSubtree_iff, hspm2 eA]; simp [S, eA]
    · rw [mem_treeSubtree_iff, hspm3 eA]; simp [S, eA]
  have hsgn_away : ∀ e : A,
      treeAwaySign tree4Orientation S A tree4_spt_all.isTree 0 tree4_spt_all.root_mem e = 1 := by
    intro e
    rcases e with ⟨e, he⟩
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · rw [treeAwaySign_def]
      simp [hspm1]
    · rw [treeAwaySign_def]
      simp [hspm2, tree4Edge_eq_iff]
    · rw [treeAwaySign_def]
      simp [hspm3, tree4Edge_eq_iff]
  have hpot : ∀ v ∈ S,
      singleTreeSignedPot tree4Orientation tree4Weight S A tree4_spt_all.isTree 0
        tree4_spt_all.root_mem (fun _ ↦ 1) v = tree4Graph.weightedDist tree4Weight 0 v := by
    intro v hv
    have hsgn_fun : (fun _ : A ↦ (1 : ℝ)) =
        treeAwaySign tree4Orientation S A tree4_spt_all.isTree 0 tree4_spt_all.root_mem := by
      ext e; exact (hsgn_away e).symm
    rw [hsgn_fun, singleTreeSignedPot_eq_treeDist_of_awaySign tree4Orientation S A
      tree4_spt_all.isTree 0 tree4_spt_all.root_mem (tree4_spt_all.src_dst_mem _)
      tree4Weight_isPos.symm hv, treeDist_mem S A tree4_spt_all.isTree 0 tree4_spt_all.root_mem
      tree4Weight hv, tree4_spt_all.treeDist_eq_weightedDist v hv]
  have hp02_inc :
      walkIncidence tree4Orientation
          ((treeUniquePath tree4_spt_all.isTree ⟨0, tree4_spt_all.root_mem⟩ ⟨2, by decide⟩).map
            (inducedActiveHom tree4Graph S A)) eA.1 =
        walkIncidence tree4Orientation
          (Walk.cons (by decide : tree4Graph.Adj 0 1)
            (Walk.cons (by decide : tree4Graph.Adj 1 2) Walk.nil)) eA.1 := by
    let h0S : (0 : Fin 4) ∈ S := tree4_spt_all.root_mem
    let h1S : (1 : Fin 4) ∈ S := by decide
    let h2S : (2 : Fin 4) ∈ S := by decide
    let p12 : T_all.Walk ⟨1, h1S⟩ ⟨2, h2S⟩ :=
      Walk.cons (activeAdj_of_mem (tree4Edge 1 2 (by decide)) (by simp [A])
        (tree4Edge_coe 1 2 (by decide))) Walk.nil
    let p02 : T_all.Walk ⟨0, h0S⟩ ⟨2, h2S⟩ :=
      Walk.cons (activeAdj_of_mem (tree4Edge 0 1 (by decide)) (by simp [A])
        (tree4Edge_coe 0 1 (by decide))) p12
    have hp02_path : p02.IsPath := by
      rw [Walk.isPath_def]; simp [p02, p12, Subtype.ext_iff]
    have hmap : ∀ u : (S : Set (Fin 4)), inducedActiveHom tree4Graph S A u = u.1 :=
      inducedActiveHom_apply_of_isTree (tree4_spt_all.endpoints_mem) tree4_spt_all.isTree
        (by decide)
    rw [treeUniquePath_eq_of_isPath tree4_spt_all.isTree hp02_path]
    dsimp only [p02, p12]
    simp only [Walk.map_cons, Walk.map_nil, walkIncidence_cons, walkIncidence_nil, hmap]
  have hA_val : larsA tree4Orientation tree4Weight 0 2 A eA = 1 := by
    rw [singleTree_larsA_eq tree4Orientation tree4Weight_isPos S A
      (tree4_spt_all.src_dst_mem _) tree4_spt_all.isTree 0 2 tree4_spt_all.root_mem
      (by decide) eA, hp02_inc]
    simp [eA, walkIncidence_cons, walkIncidence_nil, stepIndicator_apply]
  have hB_val : larsB tree4Orientation tree4Weight A (fun _ ↦ 1) eA = 5 / 4 := by
    rw [singleTree_larsB_eq tree4Orientation tree4Weight_isPos S A
      (tree4_spt_all.src_dst_mem _) tree4_spt_all.isTree 0 tree4_spt_all.root_mem
      (fun _ ↦ 1) eA, hsgn_away eA, hRa,
      Finset.sum_congr rfl fun v hv ↦
        hpot v (treeSubtree_subset _ _ _ _ _ _ _ (hRa.symm ▸ hv)),
      Finset.sum_congr rfl fun v hv ↦ hpot v hv]
    simp [S, eA, tree4_potential_zero.1]
    norm_num
  have hratio : ((Ts.card : ℝ) + (Tt.card : ℝ)) /
      (larsA tree4Orientation tree4Weight 0 2 A eA /
        larsB tree4Orientation tree4Weight A (fun _ ↦ 1) eA) = 5 := by
    rw [hA_val, hB_val]
    have hcS : (Ts.card : ℝ) = 3 := by exact_mod_cast (by decide : Ts.card = 3)
    have hcT : (Tt.card : ℝ) = 1 := by exact_mod_cast (by decide : Tt.card = 1)
    rw [hcS, hcT]; norm_num
  refine ⟨hRs, hlit, hA_val, hB_val, hratio, ?_⟩
  rw [hlit, hratio]; norm_num

end PostConnCrossAndSec5cRefutations

end Papers.arxiv_2005_09152
