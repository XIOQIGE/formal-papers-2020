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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2005_09152.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tree Path Matrix, Incidence Pseudoinverse, and Active-Set Block Formulas

This module formalizes the graph-theoretic and linear-algebraic pseudoinverse machinery of
Dong, Taghvaei, and Georgiou (*Lasso formulation of the shortest path problem*,
`arXiv:2005.09152v1`), stated on canonical `SimpleGraph.IsTree`, `SimpleGraph.IsAcyclic`,
`Matrix.pinv`, and `Matrix.IsMoorePenroseInverse` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_09152.incidenceMatrix_mulVec_injective_of_isAcyclic`,
  `scaledIncidence_mulVec_injective_of_isAcyclic`,
  `isAcyclic_iff_incidenceMatrix_mulVec_injective`: full column rank of `D` and `Q = D W⁻¹`
  characterized by acyclicity.
* `Papers.arxiv_2005_09152.treeUniquePath`, `treePathMatrixFull`, `treePathMatrix`,
  `reducedIncidence`: rooted tree path matrix `P` and inverse relations `D_{\r} P = I`,
  `P D_{\r} = I`.
* `Papers.arxiv_2005_09152.centerProj`, `incidenceMatrix_pinv_eq_treePathMatrixFull`,
  `incidenceMatrix_mul_pinv_eq_centerProj`, `pinv_mul_incidenceMatrix_eq_one`,
  `incidenceMatrix_pinv_block_eq`: Moore–Penrose pseudoinverse `D⁺` of a tree incidence matrix
  in full and root-partitioned block form.
* `Papers.arxiv_2005_09152.reducedJ_mulVec_ones`, `reducedJ_mul_reducedJ_ne`: exact action of
  the `(n - 1) × (n - 1)` matrix `J = I - n⁻¹ 𝟙 𝟙ᵀ`, documenting the formalization note that `J`
  is neither idempotent nor singular for `n > 1`.
* `Papers.arxiv_2005_09152.activeIncidence`, `activeScaledIncidence`, `activeEdgeGraph`:
  active-set incidence submatrices and weight-scaling pseudoinverse identities.
* `Papers.arxiv_2005_09152.inducedOrientation`, `subsetPathMatrix`,
  `activeIncidence_pinv_of_singleTree`, `activeIncidence_mul_pinv_of_singleTree`,
  `activeIncidence_pinv_of_twoTrees`, `activeIncidence_mul_pinv_of_twoTrees`: exact entrywise
  block formulas for `D_A⁺` and `D_A D_A⁺` on a single tree or two disjoint trees.

## Source correspondence

* Section 2.1 (`main-ArXiv.tex:431-453`): Definition 2.1 and Lemma 2.1 (Eq. (1)).
* Section 3.3 (`main-ArXiv.tex:647`) and Appendix C (`main-ArXiv.tex:2412`): acyclicity and
  full column rank of incidence and scaled incidence matrices.
* Appendix A–B (`main-ArXiv.tex:2120-2135`, `2264-2295`): active-set weight scaling and
  block-diagonal pseudoinverse decompositions for disjoint active trees.

## Formalization notes

* In Lemma 2.1 (`main-ArXiv.tex:450-451`), the paper describes the `(n - 1) × (n - 1)` matrix
  `J = I_{n-1} - n⁻¹ 𝟙_{n-1} 𝟙_{n-1}ᵀ` as an orthogonal projection with null space spanned by
  `𝟙_{n-1}`. For `n > 1`, `J 𝟙_{n-1} = n⁻¹ 𝟙_{n-1} ≠ 0` and `J² ≠ J` (formalized in
  `reducedJ_mulVec_ones` and `reducedJ_mul_reducedJ_ne`). Equation (1) itself remains valid
  because `J` is the `(n - 1) × (n - 1)` principal block of the `n × n` centering projection
  `I_n - n⁻¹ 𝟙_n 𝟙_nᵀ`.
-/

public section

namespace Papers.arxiv_2005_09152

open Matrix SimpleGraph

private lemma conjTranspose_eq_transpose_real {m n : Type*} (A : Matrix m n ℝ) : Aᴴ = Aᵀ := by
  ext i j; rfl

private lemma mul_left_cancel_of_mulVec_injective {l m n : Type*} [Fintype m]
    {A : Matrix l m ℝ} (hA : Function.Injective A.mulVec) {B C : Matrix m n ℝ}
    (h : A * B = A * C) : B = C := by
  ext i j
  have hcol : A *ᵥ (fun k ↦ B k j) = A *ᵥ (fun k ↦ C k j) := by
    ext r
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun h r) j
  exact congrFun (hA hcol) i

private lemma pinv_mul_self_of_mulVec_injective {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    A.pinv * A = 1 := by
  have hu : IsUnit (Aᴴ * A) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA
  rw [Matrix.pinv_eq_of_mulVec_injective hA, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)]

private lemma pinv_transpose_mul_self_real {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : (Aᵀ * A).pinv = A.pinv * A.pinvᵀ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have h1 : Aᵀ * A * A.pinv = Aᵀ := by
    simpa only [conjTranspose_eq_transpose_real] using Matrix.conjTranspose_mul_self_mul_pinv A
  have hPA : (A.pinv * A)ᵀ = A.pinv * A := by
    simpa only [conjTranspose_eq_transpose_real] using (Matrix.isHermitian_pinv_mul A).eq
  have hAP : (A * A.pinv)ᵀ = A * A.pinv := by
    simpa only [conjTranspose_eq_transpose_real] using (Matrix.isHermitian_mul_pinv A).eq
  have hMG : (Aᵀ * A) * (A.pinv * A.pinvᵀ) = A.pinv * A := by
    rw [← Matrix.mul_assoc, h1, ← Matrix.transpose_mul, hPA]
  have hGM : (A.pinv * A.pinvᵀ) * (Aᵀ * A) = A.pinv * A := by
    calc (A.pinv * A.pinvᵀ) * (Aᵀ * A)
        = A.pinv * (A * A.pinv)ᵀ * A := by simp only [Matrix.mul_assoc, Matrix.transpose_mul]
      _ = (A.pinv * A * A.pinv) * A := by rw [hAP]; simp only [Matrix.mul_assoc]
      _ = A.pinv * A := by rw [Matrix.pinv_mul_self_mul_pinv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hMG, ← hPA, ← Matrix.mul_assoc, ← Matrix.transpose_mul, ← Matrix.mul_assoc,
      Matrix.mul_pinv_mul_self]
  · rw [hGM, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
  · rw [hMG]; exact Matrix.isHermitian_pinv_mul A
  · rw [hGM]; exact Matrix.isHermitian_pinv_mul A

private lemma pinv_submatrix_equiv_left {m m' n : Type*} [Fintype m] [Fintype m'] [Fintype n]
    (A : Matrix m n ℝ) (e : m' ≃ m) :
    (A.submatrix e id).pinv = A.pinv.submatrix id e := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hAG : A.submatrix e id * A.pinv.submatrix id e = (A * A.pinv).submatrix e e := by
    ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  have hGA : A.pinv.submatrix id e * A.submatrix e id = A.pinv * A := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, hGA]
    ext i j
    have h1 := congrFun (congrFun (Matrix.mul_pinv_mul_self A) (e i)) j
    rw [Matrix.mul_assoc] at h1
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq] using h1
  · rw [hGA]
    ext i j
    have h2 := congrFun (congrFun (Matrix.pinv_mul_self_mul_pinv A) i) (e j)
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq] using h2
  · rw [hAG]; exact (Matrix.isHermitian_mul_pinv A).submatrix e
  · rw [hGA]; exact Matrix.isHermitian_pinv_mul A

section AcyclicityRank

variable {V : Type*} {G : SimpleGraph V}

/-- On a finite acyclic graph (forest), the oriented incidence matrix has trivial kernel and
therefore acts injectively by left multiplication on edge vectors. -/
theorem incidenceMatrix_mulVec_injective_of_isAcyclic [Finite V] [Fintype G.edgeSet]
    (o : EdgeOrientation G) (hG : G.IsAcyclic) :
    Function.Injective (incidenceMatrix o).mulVec := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro x y hxy
  suffices hzero : ∀ d : G.edgeSet → ℝ, incidenceMatrix o *ᵥ d = 0 → d = 0 by
    exact sub_eq_zero.mp (hzero (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))
  intro d hd
  by_contra hne
  obtain ⟨e0, he0⟩ : ∃ e : G.edgeSet, d e ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let S : Set (Sym2 V) := {s | ∃ e : G.edgeSet, d e ≠ 0 ∧ e.1 = s}
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet S
  have hHG : H ≤ G := by
    rw [SimpleGraph.fromEdgeSet_le]
    rintro s ⟨⟨e, _, rfl⟩, _⟩
    exact e.2
  have hH : H.IsAcyclic := hG.anti hHG
  have hadj0 : H.Adj (o.src e0) (o.dst e0) := by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨e0, he0, (o.mk_eq e0).symm⟩, o.src_ne_dst e0⟩
  let c : H.ConnectedComponent := H.connectedComponentMk (o.src e0)
  have htree : c.toSimpleGraph.IsTree := hH.isTree_connectedComponent c
  have : Nontrivial c := ⟨⟨⟨o.src e0, rfl⟩, ⟨o.dst e0, ConnectedComponent.sound
    hadj0.reachable.symm⟩, fun heq ↦ o.src_ne_dst e0 (congrArg Subtype.val heq)⟩⟩
  obtain ⟨w, hdeg⟩ := htree.exists_vert_degree_one_of_nontrivial
  obtain ⟨z, hwz, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  have hwzH : H.Adj w.1 z.1 := (c.toSimpleGraph_adj w.2 z.2).mp hwz
  rw [SimpleGraph.fromEdgeSet_adj] at hwzH
  obtain ⟨⟨e1, he1, he1_eq⟩, _⟩ := hwzH
  have hrow : (incidenceMatrix o *ᵥ d) w.1 = 0 := congrFun hd w.1
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single e1] at hrow
  · rcases (eq_endpoints_iff o e1).mp he1_eq with ⟨ht, _⟩ | ⟨_, hh⟩
    · rw [← ht, incidenceMatrix_apply_src, one_mul] at hrow; exact he1 hrow
    · rw [← hh, incidenceMatrix_apply_dst, neg_one_mul, neg_eq_zero] at hrow; exact he1 hrow
  · intro e _ he_ne
    by_cases hde : d e = 0
    · rw [hde, mul_zero]
    · suffices hw_not : w.1 ∉ e.1 by rw [incidenceMatrix_apply_of_not_mem o hw_not, zero_mul]
      intro hw_mem
      have h_eq_e1 : ∀ {y' : V}, e.1 = s(w.1, y') → w.1 ≠ y' → False := fun {y'} heq hne_wy ↦ by
        have hadj : H.Adj w.1 y' := by
          rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨⟨e, hde, heq⟩, hne_wy⟩
        have hmem_y : y' ∈ c := (ConnectedComponent.sound hadj.reachable.symm).trans w.2
        have hyz : y' = z.1 :=
          congrArg Subtype.val (huniq ⟨y', hmem_y⟩ ((c.toSimpleGraph_adj w.2 hmem_y).mpr hadj))
        exact he_ne (Subtype.ext (heq.trans (by rw [hyz, he1_eq])))
      rw [← o.mk_eq e, Sym2.mem_iff] at hw_mem
      rcases hw_mem with ht | hh
      · exact h_eq_e1 (by rw [← o.mk_eq e, ht]) (ht ▸ o.src_ne_dst e)
      · exact h_eq_e1 (by rw [← o.mk_eq e, hh, Sym2.eq_swap]) (hh ▸ (o.src_ne_dst e).symm)
  · intro hnot; exact absurd (Finset.mem_univ e1) hnot

/-- On a finite acyclic graph with positive edge weights, the scaled incidence matrix `Q = D W⁻¹`
acts injectively by left multiplication on edge vectors. -/
theorem scaledIncidence_mulVec_injective_of_isAcyclic [Finite V] [Fintype G.edgeSet]
    (o : EdgeOrientation G) {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (hG : G.IsAcyclic) :
    Function.Injective (scaledIncidence o w).mulVec := by
  intro x y hxy
  have hrewrite : ∀ z : G.edgeSet → ℝ,
      scaledIncidence o w *ᵥ z =
        incidenceMatrix o *ᵥ (fun e ↦ (edgeWeight o w e)⁻¹ * z e) := fun z ↦ by
    have h1 := scaledIncidence_mulVec_weight_mul o hw (fun e ↦ (edgeWeight o w e)⁻¹ * z e)
    have hfun : (fun e ↦ edgeWeight o w e * ((edgeWeight o w e)⁻¹ * z e)) = z := by
      ext e; rw [← mul_assoc, mul_inv_cancel₀ (edgeWeight_ne_zero o hw e), one_mul]
    rwa [hfun] at h1
  rw [hrewrite x, hrewrite y] at hxy
  have hscaled := incidenceMatrix_mulVec_injective_of_isAcyclic o hG hxy
  ext e
  exact mul_left_cancel₀ (inv_ne_zero (edgeWeight_ne_zero o hw e)) (congrFun hscaled e)

/-- A finite simple graph is acyclic if and only if its oriented incidence matrix has full column
rank (injective left action on edge vectors). -/
theorem isAcyclic_iff_incidenceMatrix_mulVec_injective [Finite V] [Fintype G.edgeSet]
    (o : EdgeOrientation G) :
    G.IsAcyclic ↔ Function.Injective (incidenceMatrix o).mulVec := by
  refine ⟨incidenceMatrix_mulVec_injective_of_isAcyclic o, fun hinj ↦ ?_⟩
  classical
  by_contra hnot
  obtain ⟨v, p, hp⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnot
  have hzero : walkIncidence o p = 0 :=
    hinj (by rw [incidenceMatrix_mulVec_walkIncidence_closed o p, Matrix.mulVec_zero])
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons hadj q =>
    rename_i u
    let e0 : G.edgeSet := ⟨s(v, u), G.mem_edgeSet.mpr hadj⟩
    have habs := abs_walkIncidence_of_isTrail o hp.isTrail e0
    rw [hzero, Pi.zero_apply, abs_zero] at habs
    have hmem : e0.1 ∈ (Walk.cons hadj q).edges := List.mem_cons_self
    simp only [hmem, ↓reduceIte] at habs
    exact zero_ne_one habs

end AcyclicityRank

section TreePathMatrix

variable {V : Type*} {T : SimpleGraph V}

/-- The unique simple path between two vertices `u` and `v` in a tree `T`. -/
noncomputable def treeUniquePath (hT : T.IsTree) (u v : V) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

/-- The canonical tree walk `treeUniquePath hT u v` is a path. -/
theorem treeUniquePath_isPath (hT : T.IsTree) (u v : V) : (treeUniquePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

/-- Every path between `u` and `v` in a tree `T` coincides with `treeUniquePath hT u v`. -/
theorem treeUniquePath_eq_of_isPath (hT : T.IsTree) {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    treeUniquePath hT u v = p :=
  ((hT.existsUnique_path u v).choose_spec.2 p hp).symm

/-- The unique path from a vertex to itself in a tree is the empty walk. -/
@[simp]
theorem treeUniquePath_self (hT : T.IsTree) (u : V) :
    treeUniquePath hT u u = SimpleGraph.Walk.nil :=
  treeUniquePath_eq_of_isPath hT SimpleGraph.Walk.IsPath.nil

/-- Reversing the unique path from `u` to `v` in a tree yields the unique path from `v` to `u`. -/
@[simp]
theorem treeUniquePath_reverse (hT : T.IsTree) (u v : V) :
    (treeUniquePath hT u v).reverse = treeUniquePath hT v u :=
  (treeUniquePath_eq_of_isPath hT (treeUniquePath_isPath hT u v).reverse).symm

/-- Full `|E| × |V|` tree path matrix whose `v`-th column is the signed incidence vector of the
unique path from `v` to the root `r` (with zero column at `r`). -/
noncomputable def treePathMatrixFull (hT : T.IsTree) (o : EdgeOrientation T) (r : V) :
    Matrix T.edgeSet V ℝ :=
  Matrix.of fun e v ↦ walkIncidence o (treeUniquePath hT v r) e

/-- Definitional formula for `treePathMatrixFull`. -/
lemma treePathMatrixFull_def (hT : T.IsTree) (o : EdgeOrientation T) (r : V) :
    treePathMatrixFull hT o r =
      Matrix.of fun e v ↦ walkIncidence o (treeUniquePath hT v r) e := by
  rfl

/-- Entrywise evaluation of `treePathMatrixFull`. -/
@[simp]
lemma treePathMatrixFull_apply (hT : T.IsTree) (o : EdgeOrientation T) (r : V)
    (e : T.edgeSet) (v : V) :
    treePathMatrixFull hT o r e v = walkIncidence o (treeUniquePath hT v r) e := by
  rfl

/-- The root column of `treePathMatrixFull` vanishes identically. -/
lemma treePathMatrixFull_apply_root (hT : T.IsTree) (o : EdgeOrientation T) (r : V)
    (e : T.edgeSet) :
    treePathMatrixFull hT o r e r = 0 := by
  rw [treePathMatrixFull_apply, treeUniquePath_self, walkIncidence_nil]; rfl

/-- Reduced `|E| × (|V| - 1)` tree path matrix `P` obtained by deleting the root column `r` from
`treePathMatrixFull`. -/
noncomputable def treePathMatrix (hT : T.IsTree) (o : EdgeOrientation T) (r : V) :
    Matrix T.edgeSet {v : V // v ≠ r} ℝ :=
  (treePathMatrixFull hT o r).submatrix id Subtype.val

/-- Definitional formula for `treePathMatrix`. -/
lemma treePathMatrix_def (hT : T.IsTree) (o : EdgeOrientation T) (r : V) :
    treePathMatrix hT o r = (treePathMatrixFull hT o r).submatrix id Subtype.val := by
  rfl

/-- Entrywise evaluation of `treePathMatrix`. -/
@[simp]
lemma treePathMatrix_apply (hT : T.IsTree) (o : EdgeOrientation T) (r : V)
    (e : T.edgeSet) (v : {v : V // v ≠ r}) :
    treePathMatrix hT o r e v = walkIncidence o (treeUniquePath hT v.1 r) e := by
  rfl

/-- Reduced incidence matrix obtained by deleting the root row `r` from `incidenceMatrix o`. -/
noncomputable def reducedIncidence (o : EdgeOrientation T) (r : V) :
    Matrix {v : V // v ≠ r} T.edgeSet ℝ :=
  (incidenceMatrix o).submatrix Subtype.val id

/-- Definitional formula for `reducedIncidence`. -/
lemma reducedIncidence_def (o : EdgeOrientation T) (r : V) :
    reducedIncidence o r = (incidenceMatrix o).submatrix Subtype.val id := by
  rfl

/-- Entrywise evaluation of `reducedIncidence`. -/
@[simp]
lemma reducedIncidence_apply (o : EdgeOrientation T) (r : V)
    (v : {v : V // v ≠ r}) (e : T.edgeSet) :
    reducedIncidence o r v e = incidenceMatrix o v.1 e := by
  rfl

/-- Multiplying the tree incidence matrix by `treePathMatrixFull` produces the matrix whose
`v`-th column is `e_v - e_r`. -/
theorem incidenceMatrix_mul_treePathMatrixFull [Fintype T.edgeSet] [DecidableEq V]
    (hT : T.IsTree) (o : EdgeOrientation T) (r : V) :
    incidenceMatrix o * treePathMatrixFull hT o r =
      Matrix.of fun u v ↦ (if u = v then (1 : ℝ) else 0) - if u = r then 1 else 0 := by
  ext u v
  have hwalk := congrFun (incidenceMatrix_mulVec_walkIncidence o (treeUniquePath hT v r)) u
  simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, treePathMatrixFull_apply,
    Matrix.of_apply, demandVec_apply] using hwalk

/-- The reduced tree incidence matrix and reduced tree path matrix satisfy `D_{\r} P = I`. -/
theorem reducedIncidence_mul_treePathMatrix [Fintype T.edgeSet] [DecidableEq V]
    (hT : T.IsTree) (o : EdgeOrientation T) (r : V) :
    reducedIncidence o r * treePathMatrix hT o r = 1 := by
  ext u v
  have hfull := congrFun (congrFun (incidenceMatrix_mul_treePathMatrixFull hT o r) u.1) v.1
  simp only [Matrix.mul_apply, reducedIncidence_apply, treePathMatrix_apply, Matrix.one_apply]
  simp only [Matrix.mul_apply, treePathMatrixFull_apply, Matrix.of_apply, u.2, ↓reduceIte,
    sub_zero] at hfull
  rw [hfull]
  by_cases huv : u = v
  · subst huv; simp
  · have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    simp [huv, huv']

/-- On a finite tree, `treePathMatrixFull hT o r * incidenceMatrix o = I`. -/
theorem treePathMatrixFull_mul_incidenceMatrix [Fintype V] [DecidableEq V]
    (hT : T.IsTree) (o : EdgeOrientation T) (r : V) :
    treePathMatrixFull hT o r * incidenceMatrix o = 1 := by
  classical
  have : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  apply mul_left_cancel_of_mulVec_injective
    (incidenceMatrix_mulVec_injective_of_isAcyclic o hT.isAcyclic)
  rw [← Matrix.mul_assoc, incidenceMatrix_mul_treePathMatrixFull hT o r, Matrix.mul_one]
  ext u e
  simp only [Matrix.mul_apply, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hur : u = r <;> simp [hur]

/-- The reduced tree path matrix is also the left inverse of the reduced incidence matrix:
`P D_{\r} = I`. -/
theorem treePathMatrix_mul_reducedIncidence [Fintype V] [DecidableEq V]
    (hT : T.IsTree) (o : EdgeOrientation T) (r : V) :
    treePathMatrix hT o r * reducedIncidence o r = 1 := by
  have hfull := treePathMatrixFull_mul_incidenceMatrix hT o r
  ext e₁ e₂
  rw [← congrFun (congrFun hfull e₁) e₂]
  simp only [Matrix.mul_apply, treePathMatrix_apply, reducedIncidence_apply,
    treePathMatrixFull_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), treeUniquePath_self, walkIncidence_nil,
    Pi.zero_apply, zero_mul, zero_add]
  have hfilt : Finset.univ.erase r = Finset.univ.filter (· ≠ r) := by
    ext v; simp [Finset.mem_erase, Finset.mem_filter]
  rw [hfilt]
  exact (Finset.sum_subtype (Finset.univ.filter (· ≠ r)) (p := (· ≠ r)) (by simp)
    (fun v ↦ walkIncidence o (treeUniquePath hT v r) e₁ * incidenceMatrix o v e₂)).symm

end TreePathMatrix

section TreePseudoinverse

variable {V : Type*} {T : SimpleGraph V}

/-- The orthogonal centering projection `I - |V|⁻¹ 𝟙 𝟙ᵀ` on `ℝ^V`. -/
noncomputable def centerProj (V : Type*) [Fintype V] : Matrix V V ℝ := by
  classical
  exact 1 - (Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Definitional formula for `centerProj`. -/
lemma centerProj_def (V : Type*) [Fintype V] [DecidableEq V] :
    centerProj V = 1 - (Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ) := by
  ext u v
  unfold centerProj
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    mul_one]
  split_ifs <;> rfl

/-- Entrywise evaluation of `centerProj`. -/
@[simp]
lemma centerProj_apply (V : Type*) [Fintype V] [DecidableEq V] (u v : V) :
    centerProj V u v = (if u = v then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹ := by
  rw [centerProj_def]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    mul_one]

/-- The centering projection matrix `centerProj V` is Hermitian (symmetric). -/
theorem centerProj_isHermitian (V : Type*) [Fintype V] : (centerProj V).IsHermitian := by
  classical
  ext u v
  simp only [Matrix.conjTranspose_apply, star_trivial, centerProj_apply, eq_comm]

/-- Action of `centerProj V` on a vector subtracts its arithmetic mean. -/
theorem centerProj_mulVec_apply [Fintype V] (x : V → ℝ) (v : V) :
    (centerProj V *ᵥ x) v = x v - (Fintype.card V : ℝ)⁻¹ * ∑ u : V, x u := by
  classical
  simp only [Matrix.mulVec, dotProduct, centerProj_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]

/-- Every column of `centerProj V` sums to zero whenever `V` is nonempty. -/
theorem sum_centerProj_col [Fintype V] [Nonempty V] (w : V) :
    ∑ v : V, centerProj V v w = 0 := by
  classical
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [centerProj_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_inv_cancel₀ hcard, sub_self]

/-- Left multiplication by `centerProj V` fixes the oriented incidence matrix `D`. -/
theorem centerProj_mul_incidenceMatrix [Fintype V] (o : EdgeOrientation T) :
    centerProj V * incidenceMatrix o = incidenceMatrix o := by
  classical
  ext u e
  simp only [Matrix.mul_apply, centerProj_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
    sum_incidenceMatrix_col, mul_zero, sub_zero]

private lemma incidenceMatrix_mul_treePathMatrixFull_mul_centerProj [Fintype V]
    [Fintype T.edgeSet] (hT : T.IsTree) (o : EdgeOrientation T) (r : V) :
    incidenceMatrix o * (treePathMatrixFull hT o r * centerProj V) = centerProj V := by
  classical
  have : Nonempty V := hT.connected.nonempty
  rw [← Matrix.mul_assoc, incidenceMatrix_mul_treePathMatrixFull hT o r]
  ext u w
  simp only [Matrix.mul_apply, Matrix.of_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum : ∑ v : V, (if u = r then centerProj V v w else 0) = 0 := by
    by_cases hur : u = r
    · simp only [hur, ↓reduceIte]; exact sum_centerProj_col w
    · simp [hur]
  rw [hsum, sub_zero]

/-- On a finite tree `T`, `treePathMatrixFull hT o r * centerProj V` is a Moore–Penrose inverse
of the oriented incidence matrix `incidenceMatrix o`. -/
theorem isMoorePenroseInverse_treePathMatrixFull_mul_centerProj [Fintype V] [Fintype T.edgeSet]
    (hT : T.IsTree) (o : EdgeOrientation T) (r : V) :
    Matrix.IsMoorePenroseInverse (incidenceMatrix o)
      (treePathMatrixFull hT o r * centerProj V) := by
  classical
  have hDG := incidenceMatrix_mul_treePathMatrixFull_mul_centerProj hT o r
  have hGD : (treePathMatrixFull hT o r * centerProj V) * incidenceMatrix o = 1 := by
    rw [Matrix.mul_assoc, centerProj_mul_incidenceMatrix o,
      treePathMatrixFull_mul_incidenceMatrix hT o r]
  refine ⟨by rw [Matrix.mul_assoc, hGD, Matrix.mul_one], by rw [hGD, Matrix.one_mul],
    by rw [hDG]; exact centerProj_isHermitian V, by rw [hGD]; exact Matrix.isHermitian_one⟩

/-- On a finite tree `T`, the Moore–Penrose pseudoinverse of the oriented incidence matrix equals
`treePathMatrixFull hT o r * centerProj V`. -/
theorem incidenceMatrix_pinv_eq_treePathMatrixFull [Fintype V] [Fintype T.edgeSet]
    (hT : T.IsTree) (o : EdgeOrientation T) (r : V) :
    (incidenceMatrix o).pinv = treePathMatrixFull hT o r * centerProj V :=
  Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (isMoorePenroseInverse_treePathMatrixFull_mul_centerProj hT o r)

/-- On a finite tree `T`, the range projector `D D⁺` equals the centering projection
`centerProj V`. -/
theorem incidenceMatrix_mul_pinv_eq_centerProj [Fintype V] [Fintype T.edgeSet]
    (hT : T.IsTree) (o : EdgeOrientation T) :
    incidenceMatrix o * (incidenceMatrix o).pinv = centerProj V := by
  obtain ⟨r⟩ := hT.connected.nonempty
  rw [incidenceMatrix_pinv_eq_treePathMatrixFull hT o r]
  exact incidenceMatrix_mul_treePathMatrixFull_mul_centerProj hT o r

/-- On a finite tree `T`, the pseudoinverse is a left inverse of the incidence matrix:
`D⁺ D = I`. -/
theorem pinv_mul_incidenceMatrix_eq_one [Fintype V] [Fintype T.edgeSet]
    [DecidableEq T.edgeSet] (hT : T.IsTree) (o : EdgeOrientation T) :
    (incidenceMatrix o).pinv * incidenceMatrix o = 1 :=
  pinv_mul_self_of_mulVec_injective (incidenceMatrix_mulVec_injective_of_isAcyclic o hT.isAcyclic)

/-- Equivalence partitioning a vertex type `V` into a distinguished root `r` and the remaining
vertices `{v : V // v ≠ r}`. -/
noncomputable def rootEquiv (r : V) : Unit ⊕ {v : V // v ≠ r} ≃ V where
  toFun := Sum.elim (fun _ ↦ r) Subtype.val
  invFun v := by
    classical
    exact if h : v = r then Sum.inl () else Sum.inr ⟨v, h⟩
  left_inv := by
    rintro (⟨⟩ | ⟨v, hv⟩) <;> dsimp <;> split_ifs with h
    · rfl
    · exact absurd rfl h
    · exact absurd h hv
    · rfl
  right_inv v := by
    dsimp; split_ifs with h
    · exact h.symm
    · rfl

/-- Evaluation of `rootEquiv r` on the root summand. -/
@[simp]
lemma rootEquiv_inl (r : V) (u : Unit) : rootEquiv r (Sum.inl u) = r := by
  rfl

/-- Evaluation of `rootEquiv r` on a non-root vertex. -/
@[simp]
lemma rootEquiv_inr (r : V) (v : {v : V // v ≠ r}) : rootEquiv r (Sum.inr v) = v.1 := by
  rfl

/-- The `(|V| - 1) × (|V| - 1)` principal submatrix `J = I_{|V|-1} - |V|⁻¹ 𝟙 𝟙ᵀ` of
`centerProj V` obtained by deleting the root row and column. -/
noncomputable def reducedJ (V : Type*) [Fintype V] (r : V) :
    Matrix {v : V // v ≠ r} {v : V // v ≠ r} ℝ := by
  classical
  exact 1 - (Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Definitional formula for `reducedJ`. -/
lemma reducedJ_def (V : Type*) [Fintype V] (r : V) [DecidableEq {v : V // v ≠ r}] :
    reducedJ V r = 1 - (Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ) := by
  ext u v
  unfold reducedJ
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    mul_one]
  split_ifs <;> rfl

/-- Entrywise evaluation of `reducedJ`. -/
@[simp]
lemma reducedJ_apply (V : Type*) [Fintype V] (r : V) [DecidableEq {v : V // v ≠ r}]
    (u v : {v : V // v ≠ r}) :
    reducedJ V r u v = (if u = v then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹ := by
  rw [reducedJ_def]
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    mul_one]

/-- Root-partitioned block representation of the Moore–Penrose pseudoinverse of a tree incidence
matrix: `D⁺ = [ -|V|⁻¹ P 𝟙  |  P J ]`. -/
theorem incidenceMatrix_pinv_block_eq [Fintype V] [DecidableEq V] [Fintype T.edgeSet]
    (hT : T.IsTree) (o : EdgeOrientation T) (r : V) :
    ((incidenceMatrix o).submatrix (rootEquiv r) id).pinv =
      Matrix.fromCols
        (fun e _ ↦ -((Fintype.card V : ℝ)⁻¹) * ∑ v : {v : V // v ≠ r}, treePathMatrix hT o r e v)
        (treePathMatrix hT o r * reducedJ V r) := by
  rw [pinv_submatrix_equiv_left, incidenceMatrix_pinv_eq_treePathMatrixFull hT o r]
  ext e j
  have hsum_split : ∀ f : V → ℝ, f r = 0 → ∑ v : V, f v = ∑ v : {v : V // v ≠ r}, f v.1 := by
    intro f hfr
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hfr, zero_add]
    have hfilt : Finset.univ.erase r = Finset.univ.filter (· ≠ r) := by
      ext v; simp [Finset.mem_erase, Finset.mem_filter]
    rw [hfilt]
    exact Finset.sum_subtype (Finset.univ.filter (· ≠ r)) (p := (· ≠ r)) (by simp) f
  cases j with
  | inl u =>
    change (treePathMatrixFull hT o r * centerProj V) e (rootEquiv r (Sum.inl u)) =
      -((Fintype.card V : ℝ)⁻¹) * ∑ v : {v : V // v ≠ r}, treePathMatrix hT o r e v
    simp only [rootEquiv_inl, Matrix.mul_apply, centerProj_apply]
    rw [hsum_split _ (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [v.2, ↓reduceIte, zero_sub, treePathMatrixFull_apply, treePathMatrix_apply]
    ring
  | inr w =>
    change (treePathMatrixFull hT o r * centerProj V) e (rootEquiv r (Sum.inr w)) =
      (treePathMatrix hT o r * reducedJ V r) e w
    simp only [rootEquiv_inr, Matrix.mul_apply, centerProj_apply, reducedJ_apply]
    rw [hsum_split _ (by simp)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [treePathMatrixFull_apply, treePathMatrix_apply]
    by_cases hvw : v = w
    · subst hvw; simp
    · have hvw' : v.1 ≠ w.1 := fun h ↦ hvw (Subtype.ext h)
      simp [hvw, hvw']

private lemma card_subtype_ne [Fintype V] [DecidableEq V] (r : V) :
    Fintype.card {x : V // x ≠ r} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl, show Fintype.card {x : V // x = r} = 1 from Fintype.card_unique]

private lemma exists_ne_of_one_lt_card [Fintype V] (r : V)
    (hV : 1 < Fintype.card V) : ∃ v : V, v ≠ r := by
  classical
  have hpos : 0 < Fintype.card {x : V // x ≠ r} := by rw [card_subtype_ne]; omega
  obtain ⟨⟨v, hv⟩⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨v, hv⟩

/-- Multiplying `reducedJ V r` by the all-ones vector scales every coordinate by `|V|⁻¹`. -/
theorem reducedJ_mulVec_ones [Fintype V] [DecidableEq V] (r : V) (v : {v : V // v ≠ r}) :
    (reducedJ V r *ᵥ (fun _ ↦ (1 : ℝ))) v = (Fintype.card V : ℝ)⁻¹ := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  simp only [Matrix.mulVec, dotProduct, reducedJ_apply, mul_one, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_subtype_ne]
  rw [Nat.cast_sub hpos, Nat.cast_one]
  field_simp [hcard_ne]
  ring

/-- For every vertex type with at least two vertices, `reducedJ V r *ᵥ 𝟙 ≠ 0`, so `𝟙` does not
lie in the kernel of `reducedJ V r`. -/
theorem reducedJ_mulVec_ones_ne_zero [Fintype V] [DecidableEq V] (r : V)
    (hV : 1 < Fintype.card V) :
    reducedJ V r *ᵥ (fun _ ↦ (1 : ℝ)) ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne_of_one_lt_card r hV
  intro hzero
  have hval := congrFun hzero ⟨v, hv⟩
  rw [reducedJ_mulVec_ones r ⟨v, hv⟩, Pi.zero_apply] at hval
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hval

/-- For every vertex type with at least two vertices, `reducedJ V r` is not idempotent
(`J² ≠ J`). -/
theorem reducedJ_mul_reducedJ_ne [Fintype V] [DecidableEq V] (r : V)
    (hV : 1 < Fintype.card V) :
    reducedJ V r * reducedJ V r ≠ reducedJ V r := by
  obtain ⟨v, hv⟩ := exists_ne_of_one_lt_card r hV
  intro hidem
  have h1 : (reducedJ V r * reducedJ V r) *ᵥ (fun _ ↦ (1 : ℝ)) =
      reducedJ V r *ᵥ (fun _ ↦ (1 : ℝ)) := by rw [hidem]
  have hones : reducedJ V r *ᵥ (fun _ ↦ (1 : ℝ)) = (Fintype.card V : ℝ)⁻¹ • (fun _ ↦ (1 : ℝ)) := by
    ext u; simp [reducedJ_mulVec_ones r u]
  rw [← Matrix.mulVec_mulVec, hones, Matrix.mulVec_smul] at h1
  have hv_eq := congrFun h1 ⟨v, hv⟩
  simp only [Pi.smul_apply, smul_eq_mul, reducedJ_mulVec_ones r ⟨v, hv⟩, mul_one] at hv_eq
  have hcard_gt : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hV
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := by linarith
  have hinv_eq : (Fintype.card V : ℝ)⁻¹ = 1 :=
    mul_right_cancel₀ (inv_ne_zero hcard_ne) (by simpa only [one_mul] using hv_eq)
  have hcard_eq : (Fintype.card V : ℝ) = 1 := by
    simpa only [inv_inv, inv_one] using congrArg Inv.inv hinv_eq
  linarith

end TreePseudoinverse

section ActiveSetAndWeightScaling

variable {V : Type*} {G : SimpleGraph V}

/-- Active-set incidence submatrix `D_A ∈ ℝ^{V × A}` obtained by restricting columns of
`incidenceMatrix o` to an edge subset `A`. -/
noncomputable def activeIncidence (o : EdgeOrientation G) (A : Finset G.edgeSet) :
    Matrix V A ℝ :=
  (incidenceMatrix o).submatrix id Subtype.val

/-- Definitional formula for `activeIncidence`. -/
lemma activeIncidence_def (o : EdgeOrientation G) (A : Finset G.edgeSet) :
    activeIncidence o A = (incidenceMatrix o).submatrix id Subtype.val := by
  rfl

/-- Entrywise evaluation of `activeIncidence`. -/
@[simp]
lemma activeIncidence_apply (o : EdgeOrientation G) (A : Finset G.edgeSet) (v : V) (e : A) :
    activeIncidence o A v e = incidenceMatrix o v e.1 := by
  rfl

/-- Active-set scaled incidence submatrix `Q_A = D_A W_A⁻¹ ∈ ℝ^{V × A}` obtained by restricting
columns of `scaledIncidence o w` to an edge subset `A`. -/
noncomputable def activeScaledIncidence (o : EdgeOrientation G) (w : V → V → ℝ)
    (A : Finset G.edgeSet) : Matrix V A ℝ :=
  (scaledIncidence o w).submatrix id Subtype.val

/-- Definitional formula for `activeScaledIncidence`. -/
lemma activeScaledIncidence_def (o : EdgeOrientation G) (w : V → V → ℝ) (A : Finset G.edgeSet) :
    activeScaledIncidence o w A = (scaledIncidence o w).submatrix id Subtype.val := by
  rfl

/-- Entrywise evaluation of `activeScaledIncidence`. -/
@[simp]
lemma activeScaledIncidence_apply (o : EdgeOrientation G) (w : V → V → ℝ)
    (A : Finset G.edgeSet) (v : V) (e : A) :
    activeScaledIncidence o w A v e = scaledIncidence o w v e.1 := by
  rfl

/-- Matrix factorization `Q_A = D_A * diag(w_A⁻¹)` for an active edge subset `A`. -/
lemma activeScaledIncidence_eq_mul_diagonal (o : EdgeOrientation G) (w : V → V → ℝ)
    (A : Finset G.edgeSet) [DecidableEq A] :
    activeScaledIncidence o w A =
      activeIncidence o A * Matrix.diagonal (fun e : A ↦ (edgeWeight o w e.1)⁻¹) := by
  ext v e
  rw [activeScaledIncidence_apply, scaledIncidence_apply, Matrix.mul_diagonal,
    activeIncidence_apply]

/-- Spanning subgraph of `G` formed by the edges in an active edge set `A`. -/
def activeEdgeGraph (G : SimpleGraph V) (A : Finset G.edgeSet) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Subtype.val '' (A : Set G.edgeSet))

/-- Definitional formula for `activeEdgeGraph`. -/
lemma activeEdgeGraph_def (G : SimpleGraph V) (A : Finset G.edgeSet) :
    activeEdgeGraph G A = SimpleGraph.fromEdgeSet (Subtype.val '' (A : Set G.edgeSet)) := by
  rfl

/-- The active-edge subgraph `activeEdgeGraph G A` is a subgraph of `G`. -/
lemma activeEdgeGraph_le (G : SimpleGraph V) (A : Finset G.edgeSet) :
    activeEdgeGraph G A ≤ G := by
  rw [activeEdgeGraph_def, SimpleGraph.fromEdgeSet_le]
  rintro s ⟨⟨e, _, rfl⟩, _⟩
  exact e.2

/-- Two vertices are adjacent in `activeEdgeGraph G A` if and only if they are joined by an edge
belonging to `A`. -/
lemma activeEdgeGraph_adj (G : SimpleGraph V) (A : Finset G.edgeSet) {u v : V} :
    (activeEdgeGraph G A).Adj u v ↔ ∃ e ∈ A, e.1 = s(u, v) := by
  rw [activeEdgeGraph_def, SimpleGraph.fromEdgeSet_adj]
  refine ⟨fun ⟨⟨e, he, hEq⟩, _⟩ ↦ ⟨e, he, hEq⟩, fun ⟨e, he, hEq⟩ ↦ ⟨⟨e, he, hEq⟩, ?_⟩⟩
  have hadj : G.Adj u v := by rw [← G.mem_edgeSet, ← hEq]; exact e.2
  exact hadj.ne

/-- If the active-edge subgraph `activeEdgeGraph G A` is acyclic, then `activeIncidence o A` has
injective left multiplication on vectors. -/
theorem activeIncidence_mulVec_injective_of_isAcyclic [Finite V] (o : EdgeOrientation G)
    (A : Finset G.edgeSet) (hA : (activeEdgeGraph G A).IsAcyclic) :
    Function.Injective (activeIncidence o A).mulVec := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let H := activeEdgeGraph G A
  have hle : H ≤ G := activeEdgeGraph_le G A
  let oH : EdgeOrientation H :=
    { src := fun e ↦ o.src ⟨e.1, SimpleGraph.edgeSet_mono hle e.2⟩
      dst := fun e ↦ o.dst ⟨e.1, SimpleGraph.edgeSet_mono hle e.2⟩
      mk_eq := fun e ↦ o.mk_eq ⟨e.1, SimpleGraph.edgeSet_mono hle e.2⟩ }
  let eEquiv : A ≃ H.edgeSet :=
    { toFun := fun e ↦
        ⟨e.1.1, by
          rw [← o.mk_eq e.1, H.mem_edgeSet, activeEdgeGraph_adj]
          exact ⟨e.1, e.2, (o.mk_eq e.1).symm⟩⟩
      invFun := fun e ↦
        ⟨⟨e.1, SimpleGraph.edgeSet_mono hle e.2⟩, by
          have hmem : e.1 ∈ (activeEdgeGraph G A).edgeSet := e.2
          rw [activeEdgeGraph_def, SimpleGraph.edgeSet_fromEdgeSet] at hmem
          rcases hmem.1 with ⟨e', he', heq⟩
          have hsub : (⟨e.1, SimpleGraph.edgeSet_mono hle e.2⟩ : G.edgeSet) = e' :=
            Subtype.ext heq.symm
          rwa [hsub]⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hmul : ∀ x : A → ℝ, activeIncidence o A *ᵥ x = incidenceMatrix oH *ᵥ (x ∘ eEquiv.symm) :=
    fun x ↦ by
      ext v
      simp only [Matrix.mulVec, dotProduct]
      refine Fintype.sum_equiv eEquiv _ _ fun e ↦ ?_
      simp only [Function.comp_apply, Equiv.symm_apply_apply, activeIncidence_apply,
        incidenceMatrix_apply]
      rfl
  intro x y hxy
  rw [hmul x, hmul y] at hxy
  have hcomp := incidenceMatrix_mulVec_injective_of_isAcyclic oH hA hxy
  ext e
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun hcomp (eEquiv e)

/-- If the active-edge subgraph `activeEdgeGraph G A` is acyclic and edge weights are positive,
then `activeScaledIncidence o w A` has injective left multiplication on vectors. -/
theorem activeScaledIncidence_mulVec_injective_of_isAcyclic [Finite V] (o : EdgeOrientation G)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (A : Finset G.edgeSet)
    (hA : (activeEdgeGraph G A).IsAcyclic) :
    Function.Injective (activeScaledIncidence o w A).mulVec := by
  intro x y hxy
  have hrewrite : ∀ z : A → ℝ,
      activeScaledIncidence o w A *ᵥ z =
        activeIncidence o A *ᵥ (fun e ↦ (edgeWeight o w e.1)⁻¹ * z e) := fun z ↦ by
    ext v
    simp only [Matrix.mulVec, dotProduct, activeScaledIncidence_apply, scaledIncidence_apply,
      activeIncidence_apply]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hrewrite x, hrewrite y] at hxy
  have hscaled := activeIncidence_mulVec_injective_of_isAcyclic o A hA hxy
  ext e
  exact mul_left_cancel₀ (inv_ne_zero (edgeWeight_ne_zero o hw e.1)) (congrFun hscaled e)

private lemma activeWeight_inv_mul (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (A : Finset G.edgeSet) [DecidableEq A] :
    Matrix.diagonal (fun e : A ↦ (edgeWeight o w e.1)⁻¹) *
      Matrix.diagonal (fun e : A ↦ edgeWeight o w e.1) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext e₁ e₂
  by_cases he : e₁ = e₂
  · subst he; simp [inv_mul_cancel₀ (edgeWeight_ne_zero o hw e₁.1)]
  · simp [he]

private lemma activeWeight_mul_inv (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (A : Finset G.edgeSet) [DecidableEq A] :
    Matrix.diagonal (fun e : A ↦ edgeWeight o w e.1) *
      Matrix.diagonal (fun e : A ↦ (edgeWeight o w e.1)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext e₁ e₂
  by_cases he : e₁ = e₂
  · subst he; simp [mul_inv_cancel₀ (edgeWeight_ne_zero o hw e₁.1)]
  · simp [he]

/-- Weight-scaling pseudoinverse formula `Q_A⁺ = W_A D_A⁺` when `D_A` has full column rank and
edge weights are positive. -/
theorem activeScaledIncidence_pinv_eq [Fintype V] (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (A : Finset G.edgeSet) [DecidableEq A]
    (hD : Function.Injective (activeIncidence o A).mulVec) :
    (activeScaledIncidence o w A).pinv =
      Matrix.diagonal (fun e : A ↦ edgeWeight o w e.1) * (activeIncidence o A).pinv := by
  let D := activeIncidence o A
  let W : Matrix A A ℝ := Matrix.diagonal (fun e : A ↦ edgeWeight o w e.1)
  let Winv : Matrix A A ℝ := Matrix.diagonal (fun e : A ↦ (edgeWeight o w e.1)⁻¹)
  have hWinvW : Winv * W = 1 := activeWeight_inv_mul o hw A
  have hWWinv : W * Winv = 1 := activeWeight_mul_inv o hw A
  have hDpD : D.pinv * D = 1 := pinv_mul_self_of_mulVec_injective hD
  rw [activeScaledIncidence_eq_mul_diagonal o w A]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hleft : (D * Winv) * (W * D.pinv) = D * D.pinv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Winv W D.pinv, hWinvW, Matrix.one_mul]
  have hright : (W * D.pinv) * (D * Winv) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D.pinv D Winv, hDpD, Matrix.one_mul, hWWinv]
  refine ⟨by rw [Matrix.mul_assoc, hright, Matrix.mul_one], by rw [hright, Matrix.one_mul],
    by rw [hleft]; exact Matrix.isHermitian_mul_pinv D,
    by rw [hright]; exact Matrix.isHermitian_one⟩

/-- Gram pseudoinverse factorization `(Q_Aᵀ Q_A)⁺ = Q_A⁺ (Q_A⁺)ᵀ`. -/
theorem gram_activeScaledIncidence_pinv_eq [Fintype V]
    (o : EdgeOrientation G) (w : V → V → ℝ) (A : Finset G.edgeSet) :
    ((activeScaledIncidence o w A)ᵀ * activeScaledIncidence o w A).pinv =
      (activeScaledIncidence o w A).pinv * (activeScaledIncidence o w A).pinvᵀ :=
  pinv_transpose_mul_self_real (activeScaledIncidence o w A)

/-- Normal-equation pseudoinverse identity `(Q_Aᵀ Q_A)⁺ Q_Aᵀ = Q_A⁺`. -/
theorem gram_activeScaledIncidence_pinv_mul_transpose [Fintype V]
    (o : EdgeOrientation G) (w : V → V → ℝ) (A : Finset G.edgeSet) :
    ((activeScaledIncidence o w A)ᵀ * activeScaledIncidence o w A).pinv *
        (activeScaledIncidence o w A)ᵀ =
      (activeScaledIncidence o w A).pinv := by
  let Q := activeScaledIncidence o w A
  have hQP : (Q * Q.pinv)ᵀ = Q * Q.pinv := by
    simpa only [conjTranspose_eq_transpose_real] using (Matrix.isHermitian_mul_pinv Q).eq
  change (Qᵀ * Q).pinv * Qᵀ = Q.pinv
  rw [pinv_transpose_mul_self_real Q, Matrix.mul_assoc, ← Matrix.transpose_mul, hQP,
    ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]

/-- The orthogonal projection onto the column space of `Q_A = D_A W_A⁻¹` coincides with that of
`D_A` whenever edge weights are positive. -/
theorem activeScaledIncidence_mul_pinv_eq [Fintype V] (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (A : Finset G.edgeSet) :
    activeScaledIncidence o w A * (activeScaledIncidence o w A).pinv =
      activeIncidence o A * (activeIncidence o A).pinv := by
  classical
  let D := activeIncidence o A
  let W : Matrix A A ℝ := Matrix.diagonal (fun e : A ↦ edgeWeight o w e.1)
  let Winv : Matrix A A ℝ := Matrix.diagonal (fun e : A ↦ (edgeWeight o w e.1)⁻¹)
  have hWinvW : Winv * W = 1 := activeWeight_inv_mul o hw A
  have hleft : (D * Winv) * (W * D.pinv) = D * D.pinv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Winv W D.pinv, hWinvW, Matrix.one_mul]
  have hLS : Matrix.IsLeastSquaresInverse (D * Winv) (W * D.pinv) := by
    refine ⟨?_, by rw [hleft]; exact Matrix.isHermitian_mul_pinv D⟩
    rw [hleft, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  rw [activeScaledIncidence_eq_mul_diagonal o w A,
    (Matrix.isLeastSquaresInverse_pinv (D * Winv)).mul_eq hLS, hleft]

/-- Combined Gram-scaling identity `Q_A (Q_Aᵀ Q_A)⁺ = (D_A⁺)ᵀ W_A` when `D_A` has full column
rank and edge weights are positive. -/
theorem activeScaledIncidence_mul_gram_pinv_eq [Fintype V] (o : EdgeOrientation G) {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (A : Finset G.edgeSet) [DecidableEq A]
    (hD : Function.Injective (activeIncidence o A).mulVec) :
    activeScaledIncidence o w A *
        ((activeScaledIncidence o w A)ᵀ * activeScaledIncidence o w A).pinv =
      (activeIncidence o A).pinvᵀ * Matrix.diagonal (fun e : A ↦ edgeWeight o w e.1) := by
  let D := activeIncidence o A
  let W : Matrix A A ℝ := Matrix.diagonal (fun e : A ↦ edgeWeight o w e.1)
  have hDP : (D * D.pinv)ᵀ = D * D.pinv := by
    simpa only [conjTranspose_eq_transpose_real] using (Matrix.isHermitian_mul_pinv D).eq
  rw [gram_activeScaledIncidence_pinv_eq, ← Matrix.mul_assoc,
    activeScaledIncidence_mul_pinv_eq o hw A, activeScaledIncidence_pinv_eq o hw A hD,
    Matrix.transpose_mul, Matrix.diagonal_transpose]
  change (D * D.pinv) * (D.pinvᵀ * W) = D.pinvᵀ * W
  rw [← Matrix.mul_assoc, ← hDP, ← Matrix.transpose_mul, ← Matrix.mul_assoc,
    Matrix.pinv_mul_self_mul_pinv]

end ActiveSetAndWeightScaling

section BlockTreePseudoinverses

variable {V : Type*} {G : SimpleGraph V}

/-- Canonical graph homomorphism embedding the induced active subgraph on `S` into `G`. -/
def inducedActiveHom (G : SimpleGraph V) (S : Finset V) (A : Finset G.edgeSet) :
    ((activeEdgeGraph G A).induce (S : Set V)) →g G where
  toFun := Subtype.val
  map_rel' h := activeEdgeGraph_le G A h

private def inducedEdgeToG (G : SimpleGraph V) (S : Finset V) (A : Finset G.edgeSet)
    (e : ((activeEdgeGraph G A).induce (S : Set V)).edgeSet) : G.edgeSet :=
  ⟨Sym2.map Subtype.val e.1, by
    rcases e with ⟨⟨u, v⟩, huv⟩
    exact G.mem_edgeSet.mpr (activeEdgeGraph_le G A huv)⟩

private lemma inducedEdgeToG_mem (G : SimpleGraph V) (S : Finset V) (A : Finset G.edgeSet)
    (e : ((activeEdgeGraph G A).induce (S : Set V)).edgeSet) :
    inducedEdgeToG G S A e ∈ A := by
  rcases e with ⟨⟨u, v⟩, huv⟩
  obtain ⟨e', he', hEq⟩ := (activeEdgeGraph_adj G A).mp huv
  have hsub : inducedEdgeToG G S A ⟨s(u, v), huv⟩ = e' := Subtype.ext hEq.symm
  rwa [hsub]

/-- Edge orientation induced on `(activeEdgeGraph G A).induce S` from an orientation `o` of `G`
when all edges of `A` have both endpoints in `S`. -/
noncomputable def inducedOrientation (o : EdgeOrientation G) (S : Finset V)
    (A : Finset G.edgeSet) (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S) :
    EdgeOrientation ((activeEdgeGraph G A).induce (S : Set V)) where
  src e := ⟨o.src (inducedEdgeToG G S A e), (hA _ (inducedEdgeToG_mem G S A e)).1⟩
  dst e := ⟨o.dst (inducedEdgeToG G S A e), (hA _ (inducedEdgeToG_mem G S A e)).2⟩
  mk_eq e := Sym2.map.injective Subtype.val_injective (o.mk_eq (inducedEdgeToG G S A e))

private noncomputable def activeEdgeEquiv (o : EdgeOrientation G) (S : Finset V)
    (A : Finset G.edgeSet) (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S) :
    A ≃ ((activeEdgeGraph G A).induce (S : Set V)).edgeSet where
  toFun e :=
    ⟨s(⟨o.src e.1, (hA e.1 e.2).1⟩, ⟨o.dst e.1, (hA e.1 e.2).2⟩), by
      change (activeEdgeGraph G A).Adj (o.src e.1) (o.dst e.1)
      exact (activeEdgeGraph_adj G A).mpr ⟨e.1, e.2, (o.mk_eq e.1).symm⟩⟩
  invFun e := ⟨inducedEdgeToG G S A e, inducedEdgeToG_mem G S A e⟩
  left_inv e := Subtype.ext (Subtype.ext (o.mk_eq e.1))
  right_inv e := Subtype.ext (Sym2.map.injective Subtype.val_injective
    (o.mk_eq (inducedEdgeToG G S A e)))

private lemma inducedEdgeToG_activeEdgeEquiv (o : EdgeOrientation G) (S : Finset V)
    (A : Finset G.edgeSet) (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S) (e : A) :
    inducedEdgeToG G S A (activeEdgeEquiv o S A hA e) = e.1 :=
  Subtype.ext (o.mk_eq e.1)

private lemma inducedOrientation_incidenceMatrix_apply (o : EdgeOrientation G) (S : Finset V)
    (A : Finset G.edgeSet) (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S)
    (u : (S : Set V)) (e : A) :
    incidenceMatrix (inducedOrientation o S A hA) u (activeEdgeEquiv o S A hA e) =
      activeIncidence o A u.1 e := by
  classical
  rw [incidenceMatrix_apply, activeIncidence_apply, incidenceMatrix_apply]
  have ht : ((inducedOrientation o S A hA).src (activeEdgeEquiv o S A hA e) = u) ↔
      o.src e.1 = u.1 := by
    rw [Subtype.ext_iff]
    exact Iff.of_eq
      (congrArg (· = u.1) (congrArg o.src (inducedEdgeToG_activeEdgeEquiv o S A hA e)))
  have hh : ((inducedOrientation o S A hA).dst (activeEdgeEquiv o S A hA e) = u) ↔
      o.dst e.1 = u.1 := by
    rw [Subtype.ext_iff]
    exact Iff.of_eq
      (congrArg (· = u.1) (congrArg o.dst (inducedEdgeToG_activeEdgeEquiv o S A hA e)))
  simp only [ht, hh]

private lemma inducedOrientation_walkIncidence_eq (o : EdgeOrientation G) (S : Finset V)
    (A : Finset G.edgeSet) (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S)
    {u v : (S : Set V)} (p : ((activeEdgeGraph G A).induce (S : Set V)).Walk u v) (e : A) :
    walkIncidence (inducedOrientation o S A hA) p (activeEdgeEquiv o S A hA e) =
      walkIncidence o (p.map (inducedActiveHom G S A)) e.1 := by
  classical
  induction p with
  | nil => simp only [Walk.map_nil, walkIncidence_nil, Pi.zero_apply]
  | cons hadj q ih =>
    rename_i a b c
    simp only [Walk.map_cons, walkIncidence_cons, Pi.add_apply, ih]
    congr 1
    rw [stepIndicator_apply, stepIndicator_apply]
    have hmk : ((activeEdgeEquiv o S A hA e).1 = s(a, b)) ↔ e.1.1 = s(a.1, b.1) := by
      refine ⟨fun h ↦ ?_, fun h ↦ Sym2.map.injective Subtype.val_injective ?_⟩
      · have h' := congrArg (Sym2.map Subtype.val) h
        change s(o.src e.1, o.dst e.1) = s(a.1, b.1) at h'
        rwa [o.mk_eq e.1] at h'
      · change s(o.src e.1, o.dst e.1) = s(a.1, b.1)
        rwa [o.mk_eq e.1]
    have ht : ((inducedOrientation o S A hA).src (activeEdgeEquiv o S A hA e) = a) ↔
        o.src e.1 = a.1 := by
      rw [Subtype.ext_iff]
      exact Iff.of_eq
        (congrArg (· = a.1) (congrArg o.src (inducedEdgeToG_activeEdgeEquiv o S A hA e)))
    change (if (activeEdgeEquiv o S A hA e).1 = s(a, b) then
        if (inducedOrientation o S A hA).src (activeEdgeEquiv o S A hA e) = a then (1 : ℝ)
        else -1 else 0) =
      if e.1.1 = s(a.1, b.1) then if o.src e.1 = a.1 then 1 else -1 else 0
    simp only [hmk, ht]

/-- Lifted path matrix `P_S ∈ ℝ^{A × V}` for an active edge subset `A` forming a tree on a vertex
subset `S` with root `r ∈ S`: entry `(e, v)` is the signed incidence of `e` along the unique tree
path from `v` to `r` in `S` when `v ∈ S`, and `0` for `v ∉ S`. -/
noncomputable def subsetPathMatrix (o : EdgeOrientation G) (S : Finset V)
    (A : Finset G.edgeSet) (hTS : ((activeEdgeGraph G A).induce (S : Set V)).IsTree)
    (r : V) (hr : r ∈ S) : Matrix A V ℝ := by
  classical
  exact Matrix.of fun e v ↦
    if hv : v ∈ S then
      walkIncidence o
        ((treeUniquePath hTS ⟨v, hv⟩ ⟨r, hr⟩).map (inducedActiveHom G S A)) e.1
    else 0

/-- Definitional formula for `subsetPathMatrix`. -/
lemma subsetPathMatrix_def [DecidableEq V] (o : EdgeOrientation G) (S : Finset V)
    (A : Finset G.edgeSet) (hTS : ((activeEdgeGraph G A).induce (S : Set V)).IsTree)
    (r : V) (hr : r ∈ S) :
    subsetPathMatrix o S A hTS r hr =
      Matrix.of fun e v ↦
        if hv : v ∈ S then
          walkIncidence o
            ((treeUniquePath hTS ⟨v, hv⟩ ⟨r, hr⟩).map (inducedActiveHom G S A)) e.1
        else 0 := by
  ext e v; unfold subsetPathMatrix; simp only [Matrix.of_apply]; split_ifs <;> rfl

/-- Evaluation of `subsetPathMatrix` at a vertex `v ∈ S`. -/
lemma subsetPathMatrix_apply_mem (o : EdgeOrientation G) (S : Finset V)
    (A : Finset G.edgeSet) (hTS : ((activeEdgeGraph G A).induce (S : Set V)).IsTree)
    (r : V) (hr : r ∈ S) (e : A) {v : V} (hv : v ∈ S) :
    subsetPathMatrix o S A hTS r hr e v =
      walkIncidence o
        ((treeUniquePath hTS ⟨v, hv⟩ ⟨r, hr⟩).map (inducedActiveHom G S A)) e.1 := by
  classical
  rw [subsetPathMatrix_def, Matrix.of_apply, dif_pos_eq hv]
where
  dif_pos_eq {P : Prop} [Decidable P] (hP : P) {f : P → ℝ} {b : ℝ} :
      (if h : P then f h else b) = f hP := by simp [hP]

/-- Evaluation of `subsetPathMatrix` at a vertex `v ∉ S` vanishes. -/
lemma subsetPathMatrix_apply_not_mem (o : EdgeOrientation G) (S : Finset V)
    (A : Finset G.edgeSet) (hTS : ((activeEdgeGraph G A).induce (S : Set V)).IsTree)
    (r : V) (hr : r ∈ S) (e : A) {v : V} (hv : v ∉ S) :
    subsetPathMatrix o S A hTS r hr e v = 0 := by
  classical
  rw [subsetPathMatrix_def, Matrix.of_apply]; simp [hv]

/-- Evaluation of `subsetPathMatrix` at the root `r` vanishes. -/
@[simp]
lemma subsetPathMatrix_apply_root (o : EdgeOrientation G) (S : Finset V)
    (A : Finset G.edgeSet) (hTS : ((activeEdgeGraph G A).induce (S : Set V)).IsTree)
    (r : V) (hr : r ∈ S) (e : A) :
    subsetPathMatrix o S A hTS r hr e r = 0 := by
  rw [subsetPathMatrix_apply_mem o S A hTS r hr e hr, treeUniquePath_self, Walk.map_nil,
    walkIncidence_nil]; rfl

private lemma activeIncidence_apply_of_not_mem (o : EdgeOrientation G) (S : Finset V)
    (A : Finset G.edgeSet) (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S)
    {v : V} (hv : v ∉ S) (e : A) :
    activeIncidence o A v e = 0 := by
  rw [activeIncidence_apply]
  exact incidenceMatrix_apply_of_ne o (fun h ↦ hv (by rw [← h]; exact (hA e.1 e.2).1))
    (fun h ↦ hv (by rw [← h]; exact (hA e.1 e.2).2))

private noncomputable def singleTreePinv [DecidableEq V] (o : EdgeOrientation G) (S : Finset V)
    (A : Finset G.edgeSet) (hTS : ((activeEdgeGraph G A).induce (S : Set V)).IsTree)
    (r : V) (hr : r ∈ S) : Matrix A V ℝ :=
  Matrix.of fun e v ↦
    if v ∈ S then
      subsetPathMatrix o S A hTS r hr e v -
        (S.card : ℝ)⁻¹ * ∑ u ∈ S, subsetPathMatrix o S A hTS r hr e u
    else 0

private lemma isMoorePenroseInverse_singleTree [Fintype V] [DecidableEq V]
    (o : EdgeOrientation G) (S : Finset V) (A : Finset G.edgeSet)
    (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S)
    (hTS : ((activeEdgeGraph G A).induce (S : Set V)).IsTree)
    (r : V) (hr : r ∈ S) :
    Matrix.IsMoorePenroseInverse (activeIncidence o A) (singleTreePinv o S A hTS r hr) ∧
      (∀ u v : V, (activeIncidence o A * singleTreePinv o S A hTS r hr) u v =
        if u ∈ S ∧ v ∈ S then (if u = v then (1 : ℝ) else 0) - (S.card : ℝ)⁻¹ else 0) ∧
      singleTreePinv o S A hTS r hr * activeIncidence o A = 1 := by
  classical
  let TS := (activeEdgeGraph G A).induce (S : Set V)
  let oS := inducedOrientation o S A hA
  let eEq := activeEdgeEquiv o S A hA
  let : Fintype TS.edgeSet := Fintype.ofEquiv A eEq
  have hcard : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  have hDSGS : incidenceMatrix oS * (treePathMatrixFull hTS oS ⟨r, hr⟩ * centerProj (S : Set V)) =
      centerProj (S : Set V) :=
    incidenceMatrix_mul_treePathMatrixFull_mul_centerProj hTS oS ⟨r, hr⟩
  have hGSDS : (treePathMatrixFull hTS oS ⟨r, hr⟩ * centerProj (S : Set V)) * incidenceMatrix oS =
      1 := by
    rw [← incidenceMatrix_pinv_eq_treePathMatrixFull hTS oS ⟨r, hr⟩]
    exact pinv_mul_incidenceMatrix_eq_one hTS oS
  have hGA_eq : ∀ (e : A) (v : (S : Set V)),
      singleTreePinv o S A hTS r hr e v.1 =
        (treePathMatrixFull hTS oS ⟨r, hr⟩ * centerProj (S : Set V)) (eEq e) v := by
    intro e v
    have hvS : v.1 ∈ S := v.2
    simp only [singleTreePinv, Matrix.of_apply, hvS, ↓reduceIte, Matrix.mul_apply, centerProj_apply,
      hcard, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ← Finset.sum_mul]
    have h1 : treePathMatrixFull hTS oS ⟨r, hr⟩ (eEq e) v =
        subsetPathMatrix o S A hTS r hr e v.1 := by
      rw [treePathMatrixFull_apply, inducedOrientation_walkIncidence_eq,
        subsetPathMatrix_apply_mem o S A hTS r hr e hvS]
    have h2 : ∑ u : (S : Set V), treePathMatrixFull hTS oS ⟨r, hr⟩ (eEq e) u =
        ∑ u ∈ S, subsetPathMatrix o S A hTS r hr e u := by
      rw [← Finset.sum_coe_sort S (fun u ↦ subsetPathMatrix o S A hTS r hr e u)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [treePathMatrixFull_apply, inducedOrientation_walkIncidence_eq,
        subsetPathMatrix_apply_mem o S A hTS r hr e u.2]
    rw [h1, h2]; ring
  have hDAGA : ∀ u v : V, (activeIncidence o A * singleTreePinv o S A hTS r hr) u v =
      if u ∈ S ∧ v ∈ S then (if u = v then (1 : ℝ) else 0) - (S.card : ℝ)⁻¹ else 0 := by
    intro u v
    by_cases huv : u ∈ S ∧ v ∈ S
    · rcases huv with ⟨hu, hv⟩
      simp only [hu, hv, and_self, ↓reduceIte, Matrix.mul_apply]
      have hsum : ∑ e : A, activeIncidence o A u e * singleTreePinv o S A hTS r hr e v =
          ∑ e' : TS.edgeSet, incidenceMatrix oS ⟨u, hu⟩ e' *
            (treePathMatrixFull hTS oS ⟨r, hr⟩ * centerProj (S : Set V)) e' ⟨v, hv⟩ := by
        refine Fintype.sum_equiv eEq _ _ fun e ↦ ?_
        rw [← inducedOrientation_incidenceMatrix_apply o S A hA ⟨u, hu⟩ e, hGA_eq e ⟨v, hv⟩]
      rw [hsum]
      have hentry := congrFun (congrFun hDSGS ⟨u, hu⟩) ⟨v, hv⟩
      rw [Matrix.mul_apply, centerProj_apply, hcard] at hentry
      simpa only [Subtype.mk.injEq] using hentry
    · simp only [huv, ↓reduceIte, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hu : u ∈ S
      · have hv : v ∉ S := fun hv' ↦ huv ⟨hu, hv'⟩
        simp [singleTreePinv, hv]
      · rw [activeIncidence_apply_of_not_mem o S A hA hu e, zero_mul]
  have hGADA : singleTreePinv o S A hTS r hr * activeIncidence o A = 1 := by
    ext e₁ e₂
    simp only [Matrix.mul_apply, Matrix.one_apply]
    have hsplit : ∑ v : V, singleTreePinv o S A hTS r hr e₁ v * activeIncidence o A v e₂ =
        ∑ v ∈ S, singleTreePinv o S A hTS r hr e₁ v * activeIncidence o A v e₂ := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro v _ hv; rw [activeIncidence_apply_of_not_mem o S A hA hv e₂, mul_zero]
    rw [hsplit, ← Finset.sum_coe_sort S
      (fun v ↦ singleTreePinv o S A hTS r hr e₁ v * activeIncidence o A v e₂)]
    have hsum : ∑ v : (S : Set V),
          singleTreePinv o S A hTS r hr e₁ v.1 * activeIncidence o A v.1 e₂ =
        ((treePathMatrixFull hTS oS ⟨r, hr⟩ * centerProj (S : Set V)) * incidenceMatrix oS)
          (eEq e₁) (eEq e₂) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hGA_eq e₁ v, ← inducedOrientation_incidenceMatrix_apply o S A hA v e₂]
    change ∑ v : (S : Set V),
        singleTreePinv o S A hTS r hr e₁ v.1 * activeIncidence o A v.1 e₂ = _
    rw [hsum, hGSDS, Matrix.one_apply]
    by_cases he : e₁ = e₂
    · subst he; simp
    · have he' : eEq e₁ ≠ eEq e₂ := fun h ↦ he (eEq.injective h)
      simp [he, he']
  refine ⟨⟨by rw [Matrix.mul_assoc, hGADA, Matrix.mul_one], by rw [hGADA, Matrix.one_mul], ?_,
    by rw [hGADA]; exact Matrix.isHermitian_one⟩, hDAGA, hGADA⟩
  ext u v
  rw [Matrix.conjTranspose_apply, star_trivial, hDAGA v u, hDAGA u v]
  simp only [and_comm, eq_comm]

/-- Exact entrywise formula for the Moore–Penrose pseudoinverse `(activeIncidence o A).pinv`
when the active edges `A` span a tree on a vertex subset `S` with root `r ∈ S`. -/
theorem activeIncidence_pinv_of_singleTree [Fintype V] [DecidableEq V]
    (o : EdgeOrientation G) (S : Finset V) (A : Finset G.edgeSet)
    (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S)
    (hTS : ((activeEdgeGraph G A).induce (S : Set V)).IsTree)
    (r : V) (hr : r ∈ S) (e : A) (v : V) :
    (activeIncidence o A).pinv e v =
      if v ∈ S then
        subsetPathMatrix o S A hTS r hr e v -
          (S.card : ℝ)⁻¹ * ∑ u ∈ S, subsetPathMatrix o S A hTS r hr e u
      else 0 := by
  have h := isMoorePenroseInverse_singleTree o S A hA hTS r hr
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr h.1, singleTreePinv, Matrix.of_apply]

/-- Exact entrywise formula for the column-space projector `D_A D_A⁺` when the active edges `A`
span a tree on a vertex subset `S`. -/
theorem activeIncidence_mul_pinv_of_singleTree [Fintype V] [DecidableEq V]
    (o : EdgeOrientation G) (S : Finset V) (A : Finset G.edgeSet)
    (hA : ∀ e ∈ A, o.src e ∈ S ∧ o.dst e ∈ S)
    (hTS : ((activeEdgeGraph G A).induce (S : Set V)).IsTree) (u v : V) :
    (activeIncidence o A * (activeIncidence o A).pinv) u v =
      if u ∈ S ∧ v ∈ S then (if u = v then (1 : ℝ) else 0) - (S.card : ℝ)⁻¹ else 0 := by
  obtain ⟨⟨r, hr⟩⟩ := hTS.connected.nonempty
  have h := isMoorePenroseInverse_singleTree o S A hA hTS r hr
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr h.1]
  exact h.2.1 u v

private lemma disjoint_edges_of_disjoint_verts (o : EdgeOrientation G)
    {Ts Tt : Finset V} (hdisjV : Disjoint Ts Tt) {As At : Finset G.edgeSet}
    (hAs : ∀ e ∈ As, o.src e ∈ Ts ∧ o.dst e ∈ Ts)
    (hAt : ∀ e ∈ At, o.src e ∈ Tt ∧ o.dst e ∈ Tt) :
    Disjoint As At :=
  Finset.disjoint_left.mpr fun e hes het ↦
    Finset.disjoint_left.mp hdisjV (hAs e hes).1 (hAt e het).1

private noncomputable def twoTreesPinv [DecidableEq V] (o : EdgeOrientation G)
    (Ts Tt : Finset V) (As At A : Finset G.edgeSet)
    (hTs : ((activeEdgeGraph G As).induce (Ts : Set V)).IsTree)
    (hTt : ((activeEdgeGraph G At).induce (Tt : Set V)).IsTree)
    (s t : V) (hs : s ∈ Ts) (ht : t ∈ Tt) : Matrix A V ℝ :=
  Matrix.of fun e v ↦
    if hes : e.1 ∈ As then singleTreePinv o Ts As hTs s hs ⟨e.1, hes⟩ v
    else if het : e.1 ∈ At then singleTreePinv o Tt At hTt t ht ⟨e.1, het⟩ v
    else 0

private lemma isMoorePenroseInverse_twoTrees [Fintype V] [DecidableEq V]
    (o : EdgeOrientation G) (Ts Tt : Finset V) (hdisjV : Disjoint Ts Tt)
    (As At A : Finset G.edgeSet) (hA : A = As ∪ At)
    (hAs : ∀ e ∈ As, o.src e ∈ Ts ∧ o.dst e ∈ Ts)
    (hAt : ∀ e ∈ At, o.src e ∈ Tt ∧ o.dst e ∈ Tt)
    (hTs : ((activeEdgeGraph G As).induce (Ts : Set V)).IsTree)
    (hTt : ((activeEdgeGraph G At).induce (Tt : Set V)).IsTree)
    (s t : V) (hs : s ∈ Ts) (ht : t ∈ Tt) :
    Matrix.IsMoorePenroseInverse (activeIncidence o A)
        (twoTreesPinv o Ts Tt As At A hTs hTt s t hs ht) ∧
      (∀ u v : V,
        (activeIncidence o A * twoTreesPinv o Ts Tt As At A hTs hTt s t hs ht) u v =
          if u ∈ Ts ∧ v ∈ Ts then (if u = v then (1 : ℝ) else 0) - (Ts.card : ℝ)⁻¹
          else if u ∈ Tt ∧ v ∈ Tt then (if u = v then (1 : ℝ) else 0) - (Tt.card : ℝ)⁻¹
          else 0) ∧
      twoTreesPinv o Ts Tt As At A hTs hTt s t hs ht * activeIncidence o A = 1 := by
  have hdisjE : Disjoint As At := disjoint_edges_of_disjoint_verts o hdisjV hAs hAt
  have hsingle_s := isMoorePenroseInverse_singleTree o Ts As hAs hTs s hs
  have hsingle_t := isMoorePenroseInverse_singleTree o Tt At hAt hTt t ht
  let Gs := singleTreePinv o Ts As hTs s hs
  let Gt := singleTreePinv o Tt At hTt t ht
  let G_A := twoTreesPinv o Ts Tt As At A hTs hTt s t hs ht
  have hGA_as : ∀ (e : A) (hes : e.1 ∈ As) (v : V), G_A e v = Gs ⟨e.1, hes⟩ v := fun e hes v ↦ by
    simp only [G_A, twoTreesPinv, Matrix.of_apply, hes, ↓reduceDIte, Gs]
  have hGA_at : ∀ (e : A) (het : e.1 ∈ At) (v : V), G_A e v = Gt ⟨e.1, het⟩ v := fun e het v ↦ by
    have hnot : e.1 ∉ As := fun hes ↦ Finset.disjoint_left.mp hdisjE hes het
    simp only [G_A, twoTreesPinv, Matrix.of_apply, hnot, ↓reduceDIte, het, Gt]
  have hmemA : ∀ e : A, e.1 ∈ As ∨ e.1 ∈ At := fun e ↦ by
    rw [← Finset.mem_union, ← hA]; exact e.2
  have hDAGA : ∀ u v : V, (activeIncidence o A * G_A) u v =
      if u ∈ Ts ∧ v ∈ Ts then (if u = v then (1 : ℝ) else 0) - (Ts.card : ℝ)⁻¹
      else if u ∈ Tt ∧ v ∈ Tt then (if u = v then (1 : ℝ) else 0) - (Tt.card : ℝ)⁻¹
      else 0 := by
    intro u v
    have hsplit : (activeIncidence o A * G_A) u v =
        (activeIncidence o As * Gs) u v + (activeIncidence o At * Gt) u v := by
      simp only [Matrix.mul_apply]
      let f : G.edgeSet → ℝ := fun e ↦
        if hes : e ∈ As then incidenceMatrix o u e * Gs ⟨e, hes⟩ v
        else if het : e ∈ At then incidenceMatrix o u e * Gt ⟨e, het⟩ v
        else 0
      have hL : ∑ e : A, activeIncidence o A u e * G_A e v = ∑ e ∈ A, f e := by
        rw [← Finset.sum_coe_sort A f]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rcases hmemA e with hes | het
        · simp only [activeIncidence_apply, hGA_as e hes v, f, hes, ↓reduceDIte]
        · have hnot : e.1 ∉ As := fun hes ↦ Finset.disjoint_left.mp hdisjE hes het
          simp only [activeIncidence_apply, hGA_at e het v, f, hnot, ↓reduceDIte, het]
      have hRs : ∑ e : As, activeIncidence o As u e * Gs e v = ∑ e ∈ As, f e := by
        rw [← Finset.sum_coe_sort As f]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp only [activeIncidence_apply, f, e.2, ↓reduceDIte]
      have hRt : ∑ e : At, activeIncidence o At u e * Gt e v = ∑ e ∈ At, f e := by
        rw [← Finset.sum_coe_sort At f]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hnot : e.1 ∉ As := fun hes ↦ Finset.disjoint_left.mp hdisjE hes e.2
        simp only [activeIncidence_apply, f, hnot, ↓reduceDIte, e.2]
      rw [hL, hRs, hRt, hA, Finset.sum_union hdisjE]
    rw [hsplit, hsingle_s.2.1 u v, hsingle_t.2.1 u v]
    by_cases hus : u ∈ Ts ∧ v ∈ Ts
    · have hnot : ¬ (u ∈ Tt ∧ v ∈ Tt) := fun h ↦ Finset.disjoint_left.mp hdisjV hus.1 h.1
      simp [hus, hnot]
    · by_cases hut : u ∈ Tt ∧ v ∈ Tt <;> simp [hus, hut]
  have hGADA : G_A * activeIncidence o A = 1 := by
    ext e₁ e₂
    simp only [Matrix.mul_apply, Matrix.one_apply]
    rcases hmemA e₁ with h1s | h1t <;> rcases hmemA e₂ with h2s | h2t
    · have heq : ∑ v : V, G_A e₁ v * activeIncidence o A v e₂ =
          (Gs * activeIncidence o As) ⟨e₁.1, h1s⟩ ⟨e₂.1, h2s⟩ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hGA_as e₁ h1s v, activeIncidence_apply, activeIncidence_apply]
      rw [heq, hsingle_s.2.2, Matrix.one_apply]
      by_cases h12 : e₁ = e₂
      · subst h12; simp
      · have h12' : (⟨e₁.1, h1s⟩ : As) ≠ ⟨e₂.1, h2s⟩ := fun h ↦
          h12 (Subtype.ext (congrArg (Subtype.val : As → G.edgeSet) h))
        simp [h12, h12']
    · have hne : e₁ ≠ e₂ := fun h ↦ Finset.disjoint_left.mp hdisjE h1s (h ▸ h2t)
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [hGA_as e₁ h1s v]
      by_cases hv : v ∈ Ts
      · have hnot : v ∉ Tt := Finset.disjoint_left.mp hdisjV hv
        rw [activeIncidence_apply,
          incidenceMatrix_apply_of_ne o (fun h ↦ hnot (by rw [← h]; exact (hAt e₂.1 h2t).1))
            (fun h ↦ hnot (by rw [← h]; exact (hAt e₂.1 h2t).2)),
          mul_zero]
      · simp [Gs, singleTreePinv, hv]
    · have hne : e₁ ≠ e₂ := fun h ↦ Finset.disjoint_left.mp hdisjE (h ▸ h2s) h1t
      simp only [hne, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [hGA_at e₁ h1t v]
      by_cases hv : v ∈ Tt
      · have hnot : v ∉ Ts := Finset.disjoint_right.mp hdisjV hv
        rw [activeIncidence_apply,
          incidenceMatrix_apply_of_ne o (fun h ↦ hnot (by rw [← h]; exact (hAs e₂.1 h2s).1))
            (fun h ↦ hnot (by rw [← h]; exact (hAs e₂.1 h2s).2)),
          mul_zero]
      · simp [Gt, singleTreePinv, hv]
    · have heq : ∑ v : V, G_A e₁ v * activeIncidence o A v e₂ =
          (Gt * activeIncidence o At) ⟨e₁.1, h1t⟩ ⟨e₂.1, h2t⟩ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hGA_at e₁ h1t v, activeIncidence_apply, activeIncidence_apply]
      rw [heq, hsingle_t.2.2, Matrix.one_apply]
      by_cases h12 : e₁ = e₂
      · subst h12; simp
      · have h12' : (⟨e₁.1, h1t⟩ : At) ≠ ⟨e₂.1, h2t⟩ := fun h ↦
          h12 (Subtype.ext (congrArg (Subtype.val : At → G.edgeSet) h))
        simp [h12, h12']
  refine ⟨⟨by rw [Matrix.mul_assoc, hGADA, Matrix.mul_one], by rw [hGADA, Matrix.one_mul], ?_,
    by rw [hGADA]; exact Matrix.isHermitian_one⟩, hDAGA, hGADA⟩
  ext u v
  rw [Matrix.conjTranspose_apply, star_trivial, hDAGA v u, hDAGA u v]
  simp only [and_comm, eq_comm]

/-- Exact entrywise block-diagonal formula for the Moore–Penrose pseudoinverse
`(activeIncidence o A).pinv` when `A = As ∪ At` is the union of two vertex-disjoint trees on
`Ts` (rooted at `s`) and `Tt` (rooted at `t`). -/
theorem activeIncidence_pinv_of_twoTrees [Fintype V] [DecidableEq V]
    (o : EdgeOrientation G) (Ts Tt : Finset V) (hdisjV : Disjoint Ts Tt)
    (As At A : Finset G.edgeSet) (hA : A = As ∪ At)
    (hAs : ∀ e ∈ As, o.src e ∈ Ts ∧ o.dst e ∈ Ts)
    (hAt : ∀ e ∈ At, o.src e ∈ Tt ∧ o.dst e ∈ Tt)
    (hTs : ((activeEdgeGraph G As).induce (Ts : Set V)).IsTree)
    (hTt : ((activeEdgeGraph G At).induce (Tt : Set V)).IsTree)
    (s t : V) (hs : s ∈ Ts) (ht : t ∈ Tt) (e : A) (v : V) :
    (activeIncidence o A).pinv e v =
      if hes : e.1 ∈ As then
        if v ∈ Ts then
          subsetPathMatrix o Ts As hTs s hs ⟨e.1, hes⟩ v -
            (Ts.card : ℝ)⁻¹ * ∑ u ∈ Ts, subsetPathMatrix o Ts As hTs s hs ⟨e.1, hes⟩ u
        else 0
      else if het : e.1 ∈ At then
        if v ∈ Tt then
          subsetPathMatrix o Tt At hTt t ht ⟨e.1, het⟩ v -
            (Tt.card : ℝ)⁻¹ * ∑ u ∈ Tt, subsetPathMatrix o Tt At hTt t ht ⟨e.1, het⟩ u
        else 0
      else 0 := by
  have h := isMoorePenroseInverse_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr h.1, twoTreesPinv, Matrix.of_apply]
  split_ifs <;> simp [singleTreePinv, *]

/-- Exact entrywise block-diagonal formula for the column-space projector `D_A D_A⁺` when
`A = As ∪ At` is the union of two vertex-disjoint trees on `Ts` and `Tt`. -/
theorem activeIncidence_mul_pinv_of_twoTrees [Fintype V] [DecidableEq V]
    (o : EdgeOrientation G) (Ts Tt : Finset V) (hdisjV : Disjoint Ts Tt)
    (As At A : Finset G.edgeSet) (hA : A = As ∪ At)
    (hAs : ∀ e ∈ As, o.src e ∈ Ts ∧ o.dst e ∈ Ts)
    (hAt : ∀ e ∈ At, o.src e ∈ Tt ∧ o.dst e ∈ Tt)
    (hTs : ((activeEdgeGraph G As).induce (Ts : Set V)).IsTree)
    (hTt : ((activeEdgeGraph G At).induce (Tt : Set V)).IsTree) (u v : V) :
    (activeIncidence o A * (activeIncidence o A).pinv) u v =
      if u ∈ Ts ∧ v ∈ Ts then (if u = v then (1 : ℝ) else 0) - (Ts.card : ℝ)⁻¹
      else if u ∈ Tt ∧ v ∈ Tt then (if u = v then (1 : ℝ) else 0) - (Tt.card : ℝ)⁻¹
      else 0 := by
  obtain ⟨⟨s, hs⟩⟩ := hTs.connected.nonempty
  obtain ⟨⟨t, ht⟩⟩ := hTt.connected.nonempty
  have h := isMoorePenroseInverse_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr h.1]
  exact h.2.1 u v

/-- When `A = As ∪ At` is the union of two vertex-disjoint trees on `Ts` and `Tt`, the active
incidence matrix `activeIncidence o A` has injective left multiplication on vectors. -/
theorem activeIncidence_mulVec_injective_of_twoTrees [Finite V] [DecidableEq V]
    (o : EdgeOrientation G) (Ts Tt : Finset V) (hdisjV : Disjoint Ts Tt)
    (As At A : Finset G.edgeSet) (hA : A = As ∪ At)
    (hAs : ∀ e ∈ As, o.src e ∈ Ts ∧ o.dst e ∈ Ts)
    (hAt : ∀ e ∈ At, o.src e ∈ Tt ∧ o.dst e ∈ Tt)
    (hTs : ((activeEdgeGraph G As).induce (Ts : Set V)).IsTree)
    (hTt : ((activeEdgeGraph G At).induce (Tt : Set V)).IsTree) :
    Function.Injective (activeIncidence o A).mulVec := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨⟨s, hs⟩⟩ := hTs.connected.nonempty
  obtain ⟨⟨t, ht⟩⟩ := hTt.connected.nonempty
  have h := isMoorePenroseInverse_twoTrees o Ts Tt hdisjV As At A hA hAs hAt hTs hTt s t hs ht
  intro x y hxy
  have hG := congrArg (· *ᵥ x) h.2.2
  have hG' := congrArg (· *ᵥ y) h.2.2
  simp only [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hG hG'
  rw [← hG, hxy, hG']

end BlockTreePseudoinverses

end Papers.arxiv_2005_09152
