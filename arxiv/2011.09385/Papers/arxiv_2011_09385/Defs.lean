module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory Glover and Mark Kempton,
   "Spectral properties of the non-backtracking matrix of a graph", arXiv:2011.09385 (v1),
   https://arxiv.org/abs/2011.09385. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Core Definitions, Matrix Identities, and Ihara's Theorem

Foundational matrices, incidence/block decompositions, and Ihara's Theorem for Cory Glover and
Mark Kempton, *Spectral properties of the non-backtracking matrix of a graph*
(`arXiv:2011.09385v1`), placed strictly inside `namespace Papers.arxiv_2011_09385`.

## Main declarations
- **Core matrices**: `Papers.arxiv_2011_09385.isoDartEquiv`,
  `Papers.arxiv_2011_09385.nonBacktrackingMatrix`, `Papers.arxiv_2011_09385.dartAdjMatrix`,
  `Papers.arxiv_2011_09385.dartRevMatrix`, `Papers.arxiv_2011_09385.dartHeadMatrix`,
  `Papers.arxiv_2011_09385.dartTailMatrix`, `Papers.arxiv_2011_09385.iharaMatrix`,
  `Papers.arxiv_2011_09385.det_one_sub_smul_dartRevMatrix`,
  `Papers.arxiv_2011_09385.charpoly_dartRevMatrix`.
- **Section 4 identities**: `Papers.arxiv_2011_09385.dartHeadMatrix_mul_dartTailMatrix`,
  `Papers.arxiv_2011_09385.nonBacktrackingMatrix_eq_dartAdjMatrix_sub_dartRevMatrix`,
  `Papers.arxiv_2011_09385.dartHeadMatrix_mul_dartTailMatrix_sub_dartRevMatrix`,
  `Papers.arxiv_2011_09385.dartTailMatrix_mul_dartRevMatrix_mul_dartHeadMatrix`,
  `Papers.arxiv_2011_09385.dartTailMatrix_mul_dartHeadMatrix`,
  `Papers.arxiv_2011_09385.dartRevMatrix_mul_dartHeadMatrix`,
  `Papers.arxiv_2011_09385.dartTailMatrix_mul_dartRevMatrix`,
  `Papers.arxiv_2011_09385.dartTailMatrix_mul_transpose_dartTailMatrix`,
  `Papers.arxiv_2011_09385.transpose_dartHeadMatrix_mul_dartHeadMatrix`,
  `Papers.arxiv_2011_09385.nonBacktrackingMatrix_mul_fromCols_dartHead_transpose_dartTail`.
- **Ihara's Theorem**: `Papers.arxiv_2011_09385.charpoly_iharaMatrix`,
  `Papers.arxiv_2011_09385.det_one_sub_smul_iharaMatrix`,
  `Papers.arxiv_2011_09385.pow_one_sub_X_sq_mul_det_one_sub_X_smul_nonBacktrackingMatrix`,
  `Papers.arxiv_2011_09385.det_one_sub_smul_nonBacktrackingMatrix`,
  `Papers.arxiv_2011_09385.det_one_sub_smul_nonBacktrackingMatrix_zpow`,
  `Papers.arxiv_2011_09385.pow_X_sq_sub_one_mul_charpoly_nonBacktrackingMatrix`,
  `Papers.arxiv_2011_09385.charpoly_nonBacktrackingMatrix_of_card_le`,
  `Papers.arxiv_2011_09385.spectrum_nonBacktrackingMatrix_diff_pm_one`,
  `Papers.arxiv_2011_09385.spectrum_iharaMatrix_subset_spectrum_nonBacktrackingMatrix`.

## Source correspondence

`arXiv:2011.09385v1` — Section 2 (Definition of `B`, Theorem 2.1 / Ihara's Theorem) and Section 4
(incidence matrices `S`, `T`, reversal `τ`, and matrix `K`):
`nonBacktrackingMatrix`, `dart_snd_eq_fst_and_fst_ne_snd_iff`,
`nonBacktrackingMatrix_apply_eq_ite_ne_symm`, `sum_nonBacktrackingMatrix_row`,
`sum_nonBacktrackingMatrix_row_nat`,
`pow_one_sub_X_sq_mul_det_one_sub_X_smul_nonBacktrackingMatrix`,
`det_one_sub_smul_nonBacktrackingMatrix`, `det_one_sub_smul_nonBacktrackingMatrix_zpow`,
`pow_X_sq_sub_one_mul_charpoly_nonBacktrackingMatrix`,
`charpoly_nonBacktrackingMatrix_of_card_le`, `spectrum_nonBacktrackingMatrix_diff_pm_one`,
`spectrum_iharaMatrix_subset_spectrum_nonBacktrackingMatrix`, `dartAdjMatrix`, `iharaMatrix`,
`charpoly_iharaMatrix`, `det_one_sub_smul_iharaMatrix`, `dartHeadMatrix`, `dartTailMatrix`,
`dartRevMatrix`, `det_one_sub_smul_dartRevMatrix`, `charpoly_dartRevMatrix`,
`dartHeadMatrix_mul_dartTailMatrix`,
`nonBacktrackingMatrix_eq_dartAdjMatrix_sub_dartRevMatrix`,
`dartHeadMatrix_mul_dartTailMatrix_sub_dartRevMatrix`,
`dartTailMatrix_mul_dartRevMatrix_mul_dartHeadMatrix`, `dartTailMatrix_mul_dartHeadMatrix`,
`dartRevMatrix_mul_dartHeadMatrix`, `dartTailMatrix_mul_dartRevMatrix`,
`nonBacktrackingMatrix_mul_fromCols_dartHead_transpose_dartTail`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2011_09385

open Finset Matrix SimpleGraph
open scoped Polynomial

/-! ### 1. Dart Equivalence and Non-Backtracking Condition -/

section DartBasic
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Equivalence between dart types induced by a graph isomorphism `e : G ≃g H`. -/
def isoDartEquiv (e : G ≃g H) : G.Dart ≃ H.Dart where
  toFun d := ⟨(e d.fst, e d.snd), e.map_adj_iff.mpr d.adj⟩
  invFun d := ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_adj_iff.mpr d.adj⟩
  left_inv d := by ext <;> simp
  right_inv d := by ext <;> simp
theorem isoDartEquiv_def (e : G ≃g H) : isoDartEquiv e =
    { toFun := fun d ↦ ⟨(e d.fst, e d.snd), e.map_adj_iff.mpr d.adj⟩
      invFun := fun d ↦ ⟨(e.symm d.fst, e.symm d.snd), e.symm.map_adj_iff.mpr d.adj⟩
      left_inv := fun d ↦ by ext <;> simp
      right_inv := fun d ↦ by ext <;> simp } := by rfl
@[simp, grind =] theorem isoDartEquiv_fst (e : G ≃g H) (d : G.Dart) :
    (isoDartEquiv e d).fst = e d.fst := by rfl
@[simp, grind =] theorem isoDartEquiv_snd (e : G ≃g H) (d : G.Dart) :
    (isoDartEquiv e d).snd = e d.snd := by rfl
@[simp, grind =] theorem isoDartEquiv_symm (e : G ≃g H) :
    (isoDartEquiv e).symm = isoDartEquiv e.symm := by rfl
@[simp, grind =] theorem isoDartEquiv_map_symm (e : G ≃g H) (d : G.Dart) :
    isoDartEquiv e d.symm = (isoDartEquiv e d).symm := by rfl

/-- Non-backtracking condition `d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd` via `d₂ ≠ d₁.symm`. -/
theorem dart_snd_eq_fst_and_fst_ne_snd_iff (d₁ d₂ : G.Dart) :
    d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd ↔ d₁.snd = d₂.fst ∧ d₂ ≠ d₁.symm := by
  refine and_congr_right fun hsnd ↦ not_iff_not.mpr ?_
  rw [Dart.ext_iff, Prod.ext_iff]; simpa [hsnd] using eq_comm

private lemma dart_snd_eq_fst_and_fst_eq_snd_iff (d₁ d₂ : G.Dart) :
    d₁.snd = d₂.fst ∧ d₁.fst = d₂.snd ↔ d₂ = d₁.symm := by
  rw [Dart.ext_iff, Prod.ext_iff]; simp [eq_comm]
end DartBasic

/-! ### 2. Core Graph Matrices (`B`, `C`, `τ`, `S`, `T`, `K`) -/

section CoreZeroOne
variable {V : Type*} (G : SimpleGraph V) (R : Type*) [Zero R] [One R] [DecidableEq V]

/-- The non-backtracking matrix `B` of `G` indexed by `G.Dart`. -/
def nonBacktrackingMatrix : Matrix G.Dart G.Dart R :=
  Matrix.of fun d₁ d₂ ↦ if d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd then 1 else 0
theorem nonBacktrackingMatrix_def : nonBacktrackingMatrix G R =
    Matrix.of fun d₁ d₂ ↦ if d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd then 1 else 0 := by rfl
@[simp, grind =] theorem nonBacktrackingMatrix_apply (d₁ d₂ : G.Dart) :
    nonBacktrackingMatrix G R d₁ d₂ =
      if d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd then 1 else 0 := by rfl
/-- Reformulation of `nonBacktrackingMatrix` entries via `d₂ ≠ d₁.symm`. -/
theorem nonBacktrackingMatrix_apply_eq_ite_ne_symm (d₁ d₂ : G.Dart) :
    nonBacktrackingMatrix G R d₁ d₂ =
      if d₁.snd = d₂.fst ∧ d₂ ≠ d₁.symm then 1 else 0 := by
  simp only [nonBacktrackingMatrix_apply, dart_snd_eq_fst_and_fst_ne_snd_iff]

/-- The directed-edge adjacency matrix `C` of `G` on `G.Dart`. -/
def dartAdjMatrix : Matrix G.Dart G.Dart R :=
  Matrix.of fun d₁ d₂ ↦ if d₁.snd = d₂.fst then 1 else 0
theorem dartAdjMatrix_def : dartAdjMatrix G R =
    Matrix.of fun d₁ d₂ ↦ if d₁.snd = d₂.fst then 1 else 0 := by rfl
@[simp, grind =] theorem dartAdjMatrix_apply (d₁ d₂ : G.Dart) :
    dartAdjMatrix G R d₁ d₂ = if d₁.snd = d₂.fst then 1 else 0 := by rfl

/-- The dart-reversal involution matrix `τ` of `G` on `G.Dart`. -/
def dartRevMatrix : Matrix G.Dart G.Dart R :=
  Matrix.of fun d₁ d₂ ↦ if d₁.snd = d₂.fst ∧ d₁.fst = d₂.snd then 1 else 0
theorem dartRevMatrix_def : dartRevMatrix G R =
    Matrix.of fun d₁ d₂ ↦ if d₁.snd = d₂.fst ∧ d₁.fst = d₂.snd then 1 else 0 := by rfl
@[simp, grind =] theorem dartRevMatrix_apply (d₁ d₂ : G.Dart) :
    dartRevMatrix G R d₁ d₂ = if d₁.snd = d₂.fst ∧ d₁.fst = d₂.snd then 1 else 0 := by rfl
/-- Entrywise characterization of `dartRevMatrix G R` via `d₂ = d₁.symm`. -/
theorem dartRevMatrix_apply_eq_ite_symm (d₁ d₂ : G.Dart) :
    dartRevMatrix G R d₁ d₂ = if d₂ = d₁.symm then 1 else 0 := by
  simp only [dartRevMatrix_apply, dart_snd_eq_fst_and_fst_eq_snd_iff]
/-- The dart-reversal matrix `τ` is symmetric. -/
@[simp] theorem dartRevMatrix_transpose : (dartRevMatrix G R)ᵀ = dartRevMatrix G R := by
  ext d₁ d₂; simp [Matrix.transpose_apply, dartRevMatrix_apply, and_comm, eq_comm]

/-- The `2m × n` head incidence matrix `S` of `G`, with `(d, x)` entry `1` when `d.snd = x`. -/
def dartHeadMatrix : Matrix G.Dart V R := Matrix.of fun d x ↦ if d.snd = x then 1 else 0
theorem dartHeadMatrix_def : dartHeadMatrix G R =
    Matrix.of fun d x ↦ if d.snd = x then 1 else 0 := by rfl
@[simp, grind =] theorem dartHeadMatrix_apply (d : G.Dart) (x : V) :
    dartHeadMatrix G R d x = if d.snd = x then 1 else 0 := by rfl

/-- The `n × 2m` tail incidence matrix `T` of `G`, with `(x, d)` entry `1` when `x = d.fst`. -/
def dartTailMatrix : Matrix V G.Dart R := Matrix.of fun x d ↦ if x = d.fst then 1 else 0
theorem dartTailMatrix_def : dartTailMatrix G R =
    Matrix.of fun x d ↦ if x = d.fst then 1 else 0 := by rfl
@[simp, grind =] theorem dartTailMatrix_apply (x : V) (d : G.Dart) :
    dartTailMatrix G R x d = if x = d.fst then 1 else 0 := by rfl
end CoreZeroOne

section CoreMaps
variable {V R S F : Type*} [DecidableEq V] [Zero R] [One R] [Zero S] [One S]
  [FunLike F R S] [ZeroHomClass F R S] [OneHomClass F R S] (f : F) (G : SimpleGraph V)
@[simp, grind =] theorem map_nonBacktrackingMatrix :
    (nonBacktrackingMatrix G R).map f = nonBacktrackingMatrix G S := by
  ext d₁ d₂; simp only [Matrix.map_apply, nonBacktrackingMatrix_apply]; split_ifs <;> simp
@[simp, grind =] theorem map_dartAdjMatrix :
    (dartAdjMatrix G R).map f = dartAdjMatrix G S := by
  ext d₁ d₂; simp only [Matrix.map_apply, dartAdjMatrix_apply]; split_ifs <;> simp
@[simp, grind =] theorem map_dartRevMatrix :
    (dartRevMatrix G R).map f = dartRevMatrix G S := by
  ext d₁ d₂; simp only [Matrix.map_apply, dartRevMatrix_apply]; split_ifs <;> simp
@[simp, grind =] theorem map_dartHeadMatrix :
    (dartHeadMatrix G R).map f = dartHeadMatrix G S := by
  ext d x; simp only [Matrix.map_apply, dartHeadMatrix_apply]; split_ifs <;> simp
@[simp, grind =] theorem map_dartTailMatrix :
    (dartTailMatrix G R).map f = dartTailMatrix G S := by
  ext x d; simp only [Matrix.map_apply, dartTailMatrix_apply]; split_ifs <;> simp
end CoreMaps

/-- Every entry of `nonBacktrackingMatrix G R` is nonnegative when `0 ≤ (1 : R)`. -/
theorem nonBacktrackingMatrix_nonneg {V : Type*} [DecidableEq V] (G : SimpleGraph V) (R : Type*)
    [Zero R] [One R] [Preorder R] [ZeroLEOneClass R] (d₁ d₂ : G.Dart) :
    0 ≤ nonBacktrackingMatrix G R d₁ d₂ := by
  rw [nonBacktrackingMatrix_apply]; split_ifs; exacts [zero_le_one, le_rfl]

/-- Reindexing `nonBacktrackingMatrix G R` along `e : G ≃g H` yields
`nonBacktrackingMatrix H R`. -/
theorem reindex_nonBacktrackingMatrix {V W : Type*} [DecidableEq V] [DecidableEq W]
    (R : Type*) [Zero R] [One R] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (nonBacktrackingMatrix G R).reindex (isoDartEquiv e) (isoDartEquiv e) =
      nonBacktrackingMatrix H R := by
  ext d₁ d₂; simp [Matrix.reindex_apply, e.symm.injective.eq_iff]

section CoreFinite
variable {V W : Type*} [Fintype V] [DecidableEq V]
@[simp, grind =] theorem dartHeadMatrix_mulVec_apply {R : Type*} [NonAssocSemiring R]
    (G : SimpleGraph V) (x : V → R) (d : G.Dart) : (dartHeadMatrix G R *ᵥ x) d = x d.snd := by
  simp [Matrix.mulVec, dotProduct]
@[simp, grind =] theorem transpose_dartTailMatrix_mulVec_apply {R : Type*} [NonAssocSemiring R]
    (G : SimpleGraph V) (x : V → R) (d : G.Dart) :
    ((dartTailMatrix G R)ᵀ *ᵥ x) d = x d.fst := by
  simp [Matrix.mulVec, dotProduct]
@[simp, grind =] theorem fromCols_dartHead_transpose_dartTail_mulVec_apply {R : Type*}
    [NonAssocSemiring R] (G : SimpleGraph V) (v : V ⊕ V → R) (d : G.Dart) :
    (Matrix.fromCols (dartHeadMatrix G R) (dartTailMatrix G R)ᵀ *ᵥ v) d =
      v (Sum.inl d.snd) + v (Sum.inr d.fst) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

section WithDecidableAdj
variable (G : SimpleGraph V) [DecidableRel G.Adj]
/-- Over `ℕ`, row sum `d₁` of `nonBacktrackingMatrix G ℕ` equals `G.degree d₁.snd - 1`. -/
theorem sum_nonBacktrackingMatrix_row_nat (d₁ : G.Dart) :
    ∑ d₂ : G.Dart, nonBacktrackingMatrix G ℕ d₁ d₂ = G.degree d₁.snd - 1 := by
  simp_rw [nonBacktrackingMatrix_apply_eq_ite_ne_symm, sum_boole, Nat.cast_id]
  have hset : ({d₂ : G.Dart | d₁.snd = d₂.fst ∧ d₂ ≠ d₁.symm} : Finset G.Dart) =
      ({d₂ : G.Dart | d₂.fst = d₁.snd} : Finset G.Dart).erase d₁.symm := by
    ext d₂; simp [and_comm, eq_comm]
  rw [hset, card_erase_of_mem (by simp), G.dart_fst_fiber_card_eq_degree d₁.snd]
/-- Over `AddCommGroupWithOne R`, row sum `d₁` of `nonBacktrackingMatrix G R` equals
`(G.degree d₁.snd : R) - 1`. -/
theorem sum_nonBacktrackingMatrix_row (R : Type*) [AddCommGroupWithOne R] (d₁ : G.Dart) :
    ∑ d₂ : G.Dart, nonBacktrackingMatrix G R d₁ d₂ = (G.degree d₁.snd : R) - 1 := by
  have hpos : 1 ≤ G.degree d₁.snd := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨d₁.fst, (G.mem_neighborFinset d₁.snd d₁.fst).mpr d₁.adj.symm⟩
  have hcast : nonBacktrackingMatrix G R d₁ =
      fun d₂ ↦ (nonBacktrackingMatrix G ℕ d₁ d₂ : R) := by
    ext d₂; simp [nonBacktrackingMatrix_apply]
  rw [hcast, ← Nat.cast_sum, sum_nonBacktrackingMatrix_row_nat, Nat.cast_sub hpos, Nat.cast_one]
theorem nonBacktrackingMatrix_mulVec_apply {R : Type*} [NonAssocSemiring R] (w : G.Dart → R)
    (d₁ : G.Dart) : (nonBacktrackingMatrix G R *ᵥ w) d₁ =
      ∑ d₂ : G.Dart with d₁.snd = d₂.fst ∧ d₁.fst ≠ d₂.snd, w d₂ := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_filter]
theorem dartAdjMatrix_mulVec_apply {R : Type*} [NonAssocSemiring R] (w : G.Dart → R)
    (d₁ : G.Dart) :
    (dartAdjMatrix G R *ᵥ w) d₁ = ∑ d₂ : G.Dart with d₁.snd = d₂.fst, w d₂ := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_filter]
theorem transpose_dartHeadMatrix_mulVec_apply {R : Type*} [NonAssocSemiring R] (w : G.Dart → R)
    (x : V) : ((dartHeadMatrix G R)ᵀ *ᵥ w) x = ∑ d : G.Dart with d.snd = x, w d := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_filter]
theorem dartTailMatrix_mulVec_apply {R : Type*} [NonAssocSemiring R] (w : G.Dart → R) (x : V) :
    (dartTailMatrix G R *ᵥ w) x = ∑ d : G.Dart with x = d.fst, w d := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_filter]
/-- The dart-reversal matrix `τ` is involutive: `τ * τ = 1`. -/
@[simp] theorem dartRevMatrix_mul_self (R : Type*) [NonAssocSemiring R] :
    dartRevMatrix G R * dartRevMatrix G R = 1 := by
  ext d₁ d₂; simp only [Matrix.mul_apply, dartRevMatrix_apply_eq_ite_symm, Matrix.one_apply]
  rw [Finset.sum_eq_single_of_mem d₁.symm (Finset.mem_univ _)]; · simp [Dart.ext_iff, eq_comm]
  · intro b _ hb; simp [hb]
@[simp, grind =] theorem dartRevMatrix_mulVec_apply {R : Type*} [NonAssocSemiring R]
    (w : G.Dart → R) (d : G.Dart) : (dartRevMatrix G R *ᵥ w) d = w d.symm := by
  simp_rw [Matrix.mulVec, dotProduct, dartRevMatrix_apply_eq_ite_symm]; simp
end WithDecidableAdj

section IharaMatrix
variable (G : SimpleGraph V) (R : Type*) [AddGroupWithOne R] [DecidableRel G.Adj]
/-- The `2n × 2n` Ihara-Bass block matrix `K = fromBlocks A (D - 1) (-1) 0` of `G`. -/
def iharaMatrix : Matrix (V ⊕ V) (V ⊕ V) R :=
  Matrix.fromBlocks (G.adjMatrix R) (G.degMatrix R - 1) (-1) 0
theorem iharaMatrix_def :
    iharaMatrix G R = Matrix.fromBlocks (G.adjMatrix R) (G.degMatrix R - 1) (-1) 0 := by rfl
@[simp, grind =] theorem iharaMatrix_apply_inl_inl (u v : V) :
    iharaMatrix G R (Sum.inl u) (Sum.inl v) = G.adjMatrix R u v := by rfl
@[simp, grind =] theorem iharaMatrix_apply_inl_inr (u v : V) :
    iharaMatrix G R (Sum.inl u) (Sum.inr v) = (G.degMatrix R - 1) u v := by rfl
@[simp, grind =] theorem iharaMatrix_apply_inr_inl (u v : V) :
    iharaMatrix G R (Sum.inr u) (Sum.inl v) = (-1 : Matrix V V R) u v := by rfl
@[simp, grind =] theorem iharaMatrix_apply_inr_inr (u v : V) :
    iharaMatrix G R (Sum.inr u) (Sum.inr v) = 0 := by rfl
end IharaMatrix

/-- Mapping `iharaMatrix G R` along `f : R →+* S` yields `iharaMatrix G S`. -/
@[simp, grind =] theorem map_iharaMatrix {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (iharaMatrix G R).map f = iharaMatrix G S := by
  ext (u | u) (v | v)
  · simp only [Matrix.map_apply, iharaMatrix_apply_inl_inl, adjMatrix_apply]; split_ifs <;> simp
  · by_cases huv : u = v <;> simp [degMatrix, huv]
  · by_cases huv : u = v <;> simp [huv]
  · simp
/-- Action of `iharaMatrix G R` on `Sum.elim x y`. -/
@[simp, grind =] theorem iharaMatrix_mulVec_sumElim {R : Type*} [NonAssocRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V → R) :
    iharaMatrix G R *ᵥ Sum.elim x y =
      Sum.elim (G.adjMatrix R *ᵥ x + (G.degMatrix R - 1) *ᵥ y) (-x) := by
  rw [iharaMatrix_def, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]; simp
@[simp, grind =] theorem iharaMatrix_mulVec_apply_inl {R : Type*} [NonAssocRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V ⊕ V → R) (u : V) :
    (iharaMatrix G R *ᵥ v) (Sum.inl u) =
      (G.adjMatrix R *ᵥ (v ∘ Sum.inl)) u + ((G.degMatrix R - 1) *ᵥ (v ∘ Sum.inr)) u := by
  have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (x | x) <;> rfl
  conv_lhs => rw [hv, iharaMatrix_mulVec_sumElim]
  rfl
@[simp, grind =] theorem iharaMatrix_mulVec_apply_inr {R : Type*} [NonAssocRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V ⊕ V → R) (u : V) :
    (iharaMatrix G R *ᵥ v) (Sum.inr u) = -v (Sum.inl u) := by
  have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (x | x) <;> rfl
  conv_lhs => rw [hv, iharaMatrix_mulVec_sumElim]
  rfl
/-- Reindexing `iharaMatrix G R` along `e : G ≃g H` yields `iharaMatrix H R`. -/
theorem reindex_iharaMatrix [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (R : Type*) [AddGroupWithOne R] :
    (iharaMatrix G R).reindex (Equiv.sumCongr e.toEquiv e.toEquiv)
        (Equiv.sumCongr e.toEquiv e.toEquiv) = iharaMatrix H R := by
  ext (u | u) (v | v); · exact congrFun (congrFun (e.reindex_adjMatrix R) u) v
  · by_cases huv : u = v
    · subst huv; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.sumCongr_symm,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, iharaMatrix_apply_inl_inr,
        Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      change (G.degree (e.symm u) : R) - 1 = (H.degree u : R) - 1; rw [e.symm.degree_eq]
    · simp [Matrix.reindex_apply, degMatrix, huv]
  · by_cases huv : u = v <;> simp [Matrix.reindex_apply, huv]
  · simp [Matrix.reindex_apply]
end CoreFinite

/-! ### 3. Determinant and Characteristic Polynomial of `τ` -/

section DartRevDet
private noncomputable def canonDartOfEdge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : G.edgeFinset) : G.Dart :=
  ⟨Quot.out e.val, by have h := G.mem_edgeFinset.mp e.prop; rwa [← Quot.out_eq e.val] at h⟩
private noncomputable def dartEquivBoolProdEdge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.Dart ≃ Bool × G.edgeFinset := by
  classical
  refine { toFun := fun d ↦ (decide (d ≠ canonDartOfEdge G ⟨d.edge, G.mem_edgeFinset.mpr
             d.edge_mem⟩), ⟨d.edge, G.mem_edgeFinset.mpr d.edge_mem⟩)
           invFun := fun ⟨b, e⟩ ↦ if b then (canonDartOfEdge G e).symm else canonDartOfEdge G e
           left_inv := fun d ↦ ?_, right_inv := fun ⟨b, e⟩ ↦ ?_ }
  · dsimp only; let e : G.edgeFinset := ⟨d.edge, G.mem_edgeFinset.mpr d.edge_mem⟩
    have he : d.edge = (canonDartOfEdge G e).edge := (Quot.out_eq e.val).symm
    rcases (G.dart_edge_eq_iff d (canonDartOfEdge G e)).mp he with hd | hd
    · rw [decide_eq_false (not_not.mpr hd)]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hd.symm
    · have hne : d ≠ canonDartOfEdge G e := by rw [hd]; exact (canonDartOfEdge G e).symm_ne
      rw [decide_eq_true hne]; simp only [↓reduceIte]; exact hd.symm
  · cases b
    · have he : (canonDartOfEdge G e).edge = e.val := Quot.out_eq e.val
      refine Prod.ext ?_ (Subtype.ext he); dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsub : (⟨(canonDartOfEdge G e).edge,
          G.mem_edgeFinset.mpr (canonDartOfEdge G e).edge_mem⟩ : G.edgeFinset) = e := Subtype.ext he
      rw [hsub, decide_eq_false (not_not.mpr rfl)]
    · have he : (canonDartOfEdge G e).symm.edge = e.val :=
        (Dart.edge_symm _).trans (Quot.out_eq e.val)
      refine Prod.ext ?_ (Subtype.ext he); dsimp only; simp only [↓reduceIte]
      have hsub : (⟨(canonDartOfEdge G e).symm.edge,
          G.mem_edgeFinset.mpr (canonDartOfEdge G e).symm.edge_mem⟩ : G.edgeFinset) = e :=
        Subtype.ext he
      rw [hsub, decide_eq_true (canonDartOfEdge G e).symm_ne]
private def swapBoolMatrix (R : Type*) [Zero R] [One R] : Matrix Bool Bool R :=
  Matrix.of fun b₁ b₂ ↦ if b₂ = !b₁ then 1 else 0
private def boolEquivFin2 : Bool ≃ Fin 2 :=
  { toFun := fun b ↦ if b then 1 else 0, invFun := (· = 1),
    left_inv := fun b ↦ by cases b <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
private lemma det_smul_one_sub_smul_dartRevMatrix {R : Type*} [CommRing R] (a b : R) :
    (a • (1 : Matrix G.Dart G.Dart R) - b • dartRevMatrix G R).det =
      (a ^ 2 - b ^ 2) ^ #G.edgeFinset := by
  let e := dartEquivBoolProdEdge G
  have hsymm : ∀ (x : Bool) (ed : G.edgeFinset), (e.symm (x, ed)).symm = e.symm (!x, ed) :=
    fun x ed ↦ by cases x <;> simp [e, dartEquivBoolProdEdge]
  rw [← Matrix.det_reindex_self e]
  have hblk : (a • (1 : Matrix G.Dart G.Dart R) - b • dartRevMatrix G R).reindex e e =
      Matrix.blockDiagonal fun _ : G.edgeFinset ↦
        (a • (1 : Matrix Bool Bool R) - b • swapBoolMatrix R) := by
    refine Matrix.ext fun ⟨b₁, e₁⟩ ⟨b₂, e₂⟩ ↦ ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply,
      dartRevMatrix_apply_eq_ite_symm, hsymm, e.symm.injective.eq_iff]
    by_cases he : e₁ = e₂
    · subst he; by_cases hb : b₁ = b₂
      · subst hb; simp [Matrix.blockDiagonal_apply_eq, swapBoolMatrix]
      · have hne : e.symm (b₁, e₁) ≠ e.symm (b₂, e₁) := e.symm.injective.ne (by simp [hb])
        simp [Matrix.blockDiagonal_apply_eq, Matrix.one_apply_ne hne, swapBoolMatrix, hb]
    · have h1 : e.symm (b₁, e₁) ≠ e.symm (b₂, e₂) :=
        e.symm.injective.ne fun h ↦ he (congrArg Prod.snd h)
      have h2 : (b₂, e₂) ≠ (!b₁, e₁) := fun h ↦ he (congrArg Prod.snd h).symm
      rw [Matrix.blockDiagonal_apply_ne _ _ _ he]; simp [Matrix.one_apply_ne h1, h2]
  rw [hblk, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  congr 1; rw [← Matrix.det_reindex_self boolEquivFin2, Matrix.det_fin_two]
  simp [boolEquivFin2, swapBoolMatrix]; ring
/-- Over any commutative ring `R` and scalar `u : R`,
`det (1 - u • dartRevMatrix G R) = (1 - u ^ 2) ^ #G.edgeFinset`. -/
theorem det_one_sub_smul_dartRevMatrix (R : Type*) [CommRing R] (u : R) :
    (1 - u • dartRevMatrix G R).det = (1 - u ^ 2) ^ #G.edgeFinset := by
  simpa using det_smul_one_sub_smul_dartRevMatrix G (1 : R) u
/-- Polynomial determinant formula `det (X • 1 - τ.map C) = (X ^ 2 - 1) ^ #G.edgeFinset`. -/
theorem det_X_smul_one_sub_map_C_dartRevMatrix (R : Type*) [CommRing R] :
    ((Polynomial.X : R[X]) • (1 : Matrix G.Dart G.Dart R[X]) -
        (dartRevMatrix G R).map Polynomial.C).det =
      ((Polynomial.X : R[X]) ^ 2 - 1) ^ #G.edgeFinset := by
  rw [map_dartRevMatrix Polynomial.C G]
  simpa using det_smul_one_sub_smul_dartRevMatrix G (Polynomial.X : R[X]) 1
/-- Characteristic polynomial `(dartRevMatrix G R).charpoly = (X ^ 2 - 1) ^ #G.edgeFinset`. -/
theorem charpoly_dartRevMatrix (R : Type*) [CommRing R] :
    (dartRevMatrix G R).charpoly = ((Polynomial.X : R[X]) ^ 2 - 1) ^ #G.edgeFinset := by
  rw [Matrix.charpoly, ← det_X_smul_one_sub_map_C_dartRevMatrix G R]
  congr 1; refine Matrix.ext fun d₁ d₂ ↦ ?_; by_cases hd : d₁ = d₂ <;> simp [Matrix.charmatrix, hd]
end DartRevDet

/-! ### 4. Section 4 Incidence and Intertwining Matrix Identities -/

section MatrixIdentities
/-- Decomposition `B = C - τ` (`nonBacktrackingMatrix = dartAdjMatrix - dartRevMatrix`). -/
theorem nonBacktrackingMatrix_eq_dartAdjMatrix_sub_dartRevMatrix {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (R : Type*) [AddGroupWithOne R] :
    nonBacktrackingMatrix G R = dartAdjMatrix G R - dartRevMatrix G R := by
  refine Matrix.ext fun d₁ d₂ ↦ ?_
  simp only [nonBacktrackingMatrix_apply, Matrix.sub_apply, dartAdjMatrix_apply,
    dartRevMatrix_apply]
  by_cases hs : d₁.snd = d₂.fst <;> by_cases hf : d₁.fst = d₂.snd <;> simp [hs, hf]
/-- Product identity `S * T = C` (`dartHeadMatrix * dartTailMatrix = dartAdjMatrix`). -/
theorem dartHeadMatrix_mul_dartTailMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Type*) [NonAssocSemiring R] :
    dartHeadMatrix G R * dartTailMatrix G R = dartAdjMatrix G R := by
  refine Matrix.ext fun d₁ d₂ ↦ ?_
  simp only [Matrix.mul_apply, dartHeadMatrix_apply, dartTailMatrix_apply, dartAdjMatrix_apply]
  rw [Finset.sum_eq_single_of_mem d₁.snd (Finset.mem_univ _)]; · simp
  · intro x _ hx; simp [hx.symm]
/-- Decomposition `S * T - τ = B`. -/
theorem dartHeadMatrix_mul_dartTailMatrix_sub_dartRevMatrix {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (R : Type*) [NonAssocRing R] :
    dartHeadMatrix G R * dartTailMatrix G R - dartRevMatrix G R = nonBacktrackingMatrix G R := by
  rw [dartHeadMatrix_mul_dartTailMatrix, nonBacktrackingMatrix_eq_dartAdjMatrix_sub_dartRevMatrix]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
/-- Reversal-incidence identity `τ * S = Tᵀ`. -/
theorem dartRevMatrix_mul_dartHeadMatrix (R : Type*) [NonAssocSemiring R] :
    dartRevMatrix G R * dartHeadMatrix G R = (dartTailMatrix G R)ᵀ := by
  refine Matrix.ext fun d x ↦ ?_
  simp only [Matrix.mul_apply, dartRevMatrix_apply_eq_ite_symm, dartHeadMatrix_apply,
    Matrix.transpose_apply, dartTailMatrix_apply]
  rw [Finset.sum_eq_single_of_mem d.symm (Finset.mem_univ _)]; · simp [eq_comm]
  · intro d' _ hd'; simp [hd']
/-- Reversal-incidence identity `T * τ = Sᵀ`. -/
theorem dartTailMatrix_mul_dartRevMatrix (R : Type*) [NonAssocSemiring R] :
    dartTailMatrix G R * dartRevMatrix G R = (dartHeadMatrix G R)ᵀ := by
  refine Matrix.ext fun x d ↦ ?_
  simp only [Matrix.mul_apply, dartTailMatrix_apply, dartRevMatrix_apply_eq_ite_symm,
    Matrix.transpose_apply, dartHeadMatrix_apply]
  rw [Finset.sum_eq_single_of_mem d.symm (Finset.mem_univ _)]; · simp [eq_comm]
  · intro d' _ hd'; have hne : d ≠ d'.symm := fun h ↦ hd' (by rw [h, Dart.symm_symm]); simp [hne]
/-- Degree factorization `T * τ * S = D`. -/
theorem dartTailMatrix_mul_dartRevMatrix_mul_dartHeadMatrix (R : Type*) [Semiring R] :
    dartTailMatrix G R * dartRevMatrix G R * dartHeadMatrix G R = G.degMatrix R := by
  rw [dartTailMatrix_mul_dartRevMatrix]; refine Matrix.ext fun x y ↦ ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dartHeadMatrix_apply, degMatrix,
    Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    have hcard : #{d : G.Dart | d.snd = x} = G.degree x := by
      rw [← G.dart_fst_fiber_card_eq_degree x]
      refine Finset.card_bij (fun d _ ↦ d.symm) (fun d hd ↦ by simpa using hd)
        (fun d₁ _ d₂ _ h ↦ by simpa using congrArg Dart.symm h)
        fun d hd ↦ ⟨d.symm, by simpa using hd, d.symm_symm⟩
    have hite : ∀ d : G.Dart, (if d.snd = x then (1 : R) else 0) *
        (if d.snd = x then 1 else 0) = if d.snd = x then 1 else 0 := fun d ↦ by split_ifs <;> simp
    simp only [↓reduceIte]; simp_rw [hite, sum_boole, hcard]
  · simp only [hxy, ↓reduceIte]; refine Finset.sum_eq_zero fun d _ ↦ ?_
    by_cases hd : d.snd = x; · subst hd; simp [hxy]
    · simp [hd]
/-- Degree factorization `T * Tᵀ = D`. -/
theorem dartTailMatrix_mul_transpose_dartTailMatrix (R : Type*) [Semiring R] :
    dartTailMatrix G R * (dartTailMatrix G R)ᵀ = G.degMatrix R := by
  rw [← dartRevMatrix_mul_dartHeadMatrix, ← Matrix.mul_assoc,
    dartTailMatrix_mul_dartRevMatrix_mul_dartHeadMatrix]
/-- Degree factorization `Sᵀ * S = D`. -/
theorem transpose_dartHeadMatrix_mul_dartHeadMatrix (R : Type*) [Semiring R] :
    (dartHeadMatrix G R)ᵀ * dartHeadMatrix G R = G.degMatrix R := by
  rw [← dartTailMatrix_mul_dartRevMatrix, Matrix.mul_assoc,
    ← dartTailMatrix_mul_dartRevMatrix_mul_dartHeadMatrix, Matrix.mul_assoc]
/-- Adjacency factorization `T * S = A`. -/
theorem dartTailMatrix_mul_dartHeadMatrix (R : Type*) [NonAssocSemiring R] :
    dartTailMatrix G R * dartHeadMatrix G R = G.adjMatrix R := by
  refine Matrix.ext fun x y ↦ ?_
  simp only [Matrix.mul_apply, dartTailMatrix_apply, dartHeadMatrix_apply, adjMatrix_apply]
  by_cases hxy : G.Adj x y
  · rw [Finset.sum_eq_single_of_mem (⟨(x, y), hxy⟩ : G.Dart) (Finset.mem_univ _)]; · simp [hxy]
    · intro d _ hd; rcases eq_or_ne x d.fst with h1 | h1 <;> rcases eq_or_ne d.snd y with h2 | h2
      · exact False.elim (hd (by ext <;> simp [h1, h2]))
      · simp [h1, h2]
      · simp [h1]
      · simp [h1]
  · simp only [hxy, ↓reduceIte]; refine Finset.sum_eq_zero fun d _ ↦ ?_
    by_cases h1 : x = d.fst; · have h2 : d.snd ≠ y := fun h2 ↦ hxy (h1 ▸ h2 ▸ d.adj); simp [h1, h2]
    · simp [h1]
/-- Intertwining identity `B * fromCols S Tᵀ = fromCols S Tᵀ * K` relating `B` and `K`. -/
theorem nonBacktrackingMatrix_mul_fromCols_dartHead_transpose_dartTail (R : Type*) [Ring R] :
    nonBacktrackingMatrix G R * Matrix.fromCols (dartHeadMatrix G R) (dartTailMatrix G R)ᵀ =
      Matrix.fromCols (dartHeadMatrix G R) (dartTailMatrix G R)ᵀ * iharaMatrix G R := by
  rw [iharaMatrix_def, Matrix.mul_fromCols, Matrix.fromCols_mul_fromBlocks]; congr 1
  · rw [← dartHeadMatrix_mul_dartTailMatrix_sub_dartRevMatrix, Matrix.sub_mul, Matrix.mul_assoc,
      dartTailMatrix_mul_dartHeadMatrix, dartRevMatrix_mul_dartHeadMatrix, Matrix.mul_neg,
      Matrix.mul_one, sub_eq_add_neg]
  · have hτT : dartRevMatrix G R * (dartTailMatrix G R)ᵀ = dartHeadMatrix G R := by
      rw [← dartRevMatrix_mul_dartHeadMatrix, ← Matrix.mul_assoc, dartRevMatrix_mul_self,
        Matrix.one_mul]
    rw [← dartHeadMatrix_mul_dartTailMatrix_sub_dartRevMatrix, Matrix.sub_mul, Matrix.mul_assoc,
      dartTailMatrix_mul_transpose_dartTailMatrix, hτT, Matrix.mul_sub, Matrix.mul_one,
      Matrix.mul_zero, add_zero]
end MatrixIdentities

/-! ### 5. Characteristic Polynomial of `K` and Ihara's Theorem -/

section IharaTheorem
private lemma map_C_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [CommRing R] : (G.adjMatrix R).map Polynomial.C = G.adjMatrix R[X] := by
  refine Matrix.ext fun i j ↦ ?_; simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp
private lemma scalar_eq_smul_one {ι S : Type*} [Fintype ι] [DecidableEq ι] [Semiring S] (c : S) :
    Matrix.scalar ι c = c • (1 : Matrix ι ι S) := by
  refine Matrix.ext fun i j ↦ ?_; by_cases hij : i = j <;> simp [hij]
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
private lemma map_C_degMatrix (R : Type*) [CommRing R] :
    (G.degMatrix R).map Polynomial.C = G.degMatrix R[X] := by
  refine Matrix.ext fun i j ↦ ?_; by_cases hij : i = j <;> simp [degMatrix, hij]
/-- Characteristic polynomial `(iharaMatrix G R).charpoly = det (X ^ 2 • 1 - X • A + (D - 1))`. -/
theorem charpoly_iharaMatrix (R : Type*) [CommRing R] : (iharaMatrix G R).charpoly =
    ((Polynomial.X : R[X]) ^ 2 • (1 : Matrix V V R[X]) - (Polynomial.X : R[X]) •
      (G.adjMatrix R).map Polynomial.C + ((G.degMatrix R).map Polynomial.C - 1)).det := by
  rw [Matrix.charpoly]
  have hcm : (iharaMatrix G R).charmatrix = Matrix.fromBlocks
      ((Polynomial.X : R[X]) • (1 : Matrix V V R[X]) - (G.adjMatrix R).map Polynomial.C)
      (-((G.degMatrix R).map Polynomial.C - 1))
      (1 : Matrix V V R[X]) ((Polynomial.X : R[X]) • (1 : Matrix V V R[X])) := by
    refine Matrix.ext fun i j ↦ ?_; rcases i with i | i <;> rcases j with j | j <;>
      by_cases hij : i = j <;> simp [Matrix.charmatrix, degMatrix, hij]
  rw [hcm, Matrix.det_fromBlocks_of_commute_bottom (Commute.one_left _)]; congr 1
  rw [Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, ← sq, Matrix.neg_mul, Matrix.mul_one,
    sub_neg_eq_add]
/-- Scalar reciprocal determinant `det (1 - u • K) = det (u ^ 2 • (D - 1) - u • A + 1)`. -/
theorem det_one_sub_smul_iharaMatrix (R : Type*) [CommRing R] (u : R) :
    (1 - u • iharaMatrix G R).det =
      (u ^ 2 • (G.degMatrix R - 1) - u • G.adjMatrix R + 1).det := by
  have hblk : 1 - u • iharaMatrix G R =
      Matrix.fromBlocks (1 - u • G.adjMatrix R) (-(u • (G.degMatrix R - 1)))
        (u • (1 : Matrix V V R)) (1 : Matrix V V R) := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;> by_cases hij : i = j <;> simp [hij]
  rw [hblk, Matrix.det_fromBlocks_of_commute_bottom (Commute.one_right _)]; congr 1
  rw [Matrix.mul_one, Matrix.neg_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq,
    sub_neg_eq_add]; abel

private lemma pow_sub_sq_mul_det_smul_nonBacktrackingMatrix {S : Type*} [CommRing S] (a b : S) :
    ((a ^ 2 - b ^ 2) ^ Fintype.card V *
        (a • (1 : Matrix G.Dart G.Dart S) - b • nonBacktrackingMatrix G S).det) *
        (a ^ 2 - b ^ 2) ^ #G.edgeFinset = ((a ^ 2 - b ^ 2) ^ #G.edgeFinset *
        (a ^ 2 • (1 : Matrix V V S) - (a * b) • G.adjMatrix S +
          b ^ 2 • (G.degMatrix S - 1)).det) * (a ^ 2 - b ^ 2) ^ #G.edgeFinset := by
  let B := nonBacktrackingMatrix G S; let τ := dartRevMatrix G S
  let Sh := dartHeadMatrix G S; let Tt := dartTailMatrix G S
  let M₁ : Matrix G.Dart V S := Sh; let M₂ : Matrix V G.Dart S := b • (Tt * (a • 1 - b • τ))
  have h12 : (a • 1 - b • B) * (a • 1 - b • τ) =
      (a ^ 2 - b ^ 2) • (1 : Matrix G.Dart G.Dart S) - M₁ * M₂ := by
    have hST : B = Sh * Tt - τ := (dartHeadMatrix_mul_dartTailMatrix_sub_dartRevMatrix G S).symm
    have hτ2 : τ * τ = 1 := dartRevMatrix_mul_self G S
    have hlhs : (a • 1 - b • B) * (a • 1 - b • τ) =
        (a * a) • 1 - (a * b) • (Sh * Tt) + (b * a) • τ - (a * b) • τ +
          (b * b) • (Sh * (Tt * τ)) - (b * b) • 1 := by
      simp only [hST, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul, Matrix.mul_assoc, hτ2]
      rw [mul_comm b a]; abel
    have hrhs : M₁ * M₂ = (b * a) • (Sh * Tt) - (b * b) • (Sh * (Tt * τ)) := by
      simp only [M₁, M₂, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, smul_sub, smul_smul]
    rw [hlhs, hrhs]; refine Matrix.ext fun d₁ d₂ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sq]; ring
  have h21 : (a ^ 2 - b ^ 2) • (1 : Matrix V V S) - M₂ * M₁ =
      a ^ 2 • (1 : Matrix V V S) - (a * b) • G.adjMatrix S + b ^ 2 • (G.degMatrix S - 1) := by
    have hexp : M₂ * M₁ = (b * a) • (Tt * Sh) - (b * b) • (Tt * τ * Sh) := by
      dsimp only [M₁, M₂]
      rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
        ← Matrix.mul_assoc Tt τ Sh, smul_sub, smul_smul, smul_smul]
    rw [hexp, dartTailMatrix_mul_dartHeadMatrix G S,
      dartTailMatrix_mul_dartRevMatrix_mul_dartHeadMatrix G S]; refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sq]; ring
  have hcomm := congrArg (Polynomial.eval (a ^ 2 - b ^ 2)) (Matrix.charpoly_mul_comm' M₁ M₂)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Matrix.eval_charpoly, scalar_eq_smul_one] at hcomm
  rw [← h12, h21, Matrix.det_mul, det_smul_one_sub_smul_dartRevMatrix G a b,
    G.dart_card_eq_twice_card_edges, two_mul, pow_add] at hcomm
  calc ((a ^ 2 - b ^ 2) ^ Fintype.card V * (a • 1 - b • B).det) * (a ^ 2 - b ^ 2) ^ #G.edgeFinset
      = (a ^ 2 - b ^ 2) ^ Fintype.card V *
          ((a • 1 - b • B).det * (a ^ 2 - b ^ 2) ^ #G.edgeFinset) := mul_assoc _ _ _
    _ = ((a ^ 2 - b ^ 2) ^ #G.edgeFinset * (a ^ 2 - b ^ 2) ^ #G.edgeFinset) *
          (a ^ 2 • 1 - (a * b) • G.adjMatrix S + b ^ 2 • (G.degMatrix S - 1)).det := hcomm
    _ = ((a ^ 2 - b ^ 2) ^ #G.edgeFinset * (a ^ 2 • 1 - (a * b) • G.adjMatrix S +
          b ^ 2 • (G.degMatrix S - 1)).det) * (a ^ 2 - b ^ 2) ^ #G.edgeFinset := by ring
private lemma isRegular_pow_one_sub_X_sq (R : Type*) [CommRing R] (k : ℕ) :
    IsRegular ((1 - (Polynomial.X : R[X]) ^ 2) ^ k) := by
  have heq : (1 - (Polynomial.X : R[X]) ^ 2) ^ k =
      (-1 : R[X]) ^ k * ((Polynomial.X : R[X]) ^ 2 - 1) ^ k := by rw [← mul_pow]; congr 1; ring
  rw [heq]; exact (isUnit_neg_one.pow k).isRegular.mul
    ((Polynomial.monic_X_pow_sub_C (1 : R) (by norm_num)).pow k).isRegular
/-- **Ihara's Theorem (universal polynomial form)** over any commutative ring `R`. -/
theorem pow_one_sub_X_sq_mul_det_one_sub_X_smul_nonBacktrackingMatrix (R : Type*) [CommRing R] :
    (1 - (Polynomial.X : R[X]) ^ 2) ^ Fintype.card V *
        (1 - (Polynomial.X : R[X]) • (nonBacktrackingMatrix G R).map Polynomial.C).det =
      (1 - (Polynomial.X : R[X]) ^ 2) ^ #G.edgeFinset *
        ((Polynomial.X : R[X]) ^ 2 • ((G.degMatrix R).map Polynomial.C - 1) -
          (Polynomial.X : R[X]) • (G.adjMatrix R).map Polynomial.C + 1).det := by
  rw [map_nonBacktrackingMatrix Polynomial.C G, map_C_adjMatrix G R, map_C_degMatrix G R]
  have hid := pow_sub_sq_mul_det_smul_nonBacktrackingMatrix G (1 : R[X]) Polynomial.X
  simp only [one_pow, one_smul, one_mul] at hid
  have hcomm_mat : (1 : Matrix V V R[X]) - (Polynomial.X : R[X]) • G.adjMatrix R[X] +
      (Polynomial.X : R[X]) ^ 2 • (G.degMatrix R[X] - 1) =
      (Polynomial.X : R[X]) ^ 2 • (G.degMatrix R[X] - 1) -
        (Polynomial.X : R[X]) • G.adjMatrix R[X] + 1 := by abel
  rw [hcomm_mat] at hid; exact (isRegular_pow_one_sub_X_sq R #G.edgeFinset).right hid
private lemma eval_det_one_sub_X_smul {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (u : R) :
    ((1 - (Polynomial.X : R[X]) • M.map Polynomial.C).det).eval u = (1 - u • M).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]; congr 1; refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j <;> simp [hij] <;> ring
private lemma eval_det_ihara_quadratic (R : Type*) [CommRing R] (u : R) :
    (((Polynomial.X : R[X]) ^ 2 • ((G.degMatrix R).map Polynomial.C - 1) -
        (Polynomial.X : R[X]) • (G.adjMatrix R).map Polynomial.C + 1).det).eval u =
      (u ^ 2 • (G.degMatrix R - 1) - u • G.adjMatrix R + 1).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]; congr 1; refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j <;> by_cases hadj : G.Adj i j <;>
    simp [hij, adjMatrix_apply, hadj] <;> ring
/-- **Ihara's Theorem (`ℕ`-exponent form for `|V| ≤ #G.edgeFinset`)** over any commutative ring. -/
theorem det_one_sub_smul_nonBacktrackingMatrix (R : Type*) [CommRing R]
    (hle : Fintype.card V ≤ #G.edgeFinset) (u : R) :
    (1 - u • nonBacktrackingMatrix G R).det =
      (1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) *
        (u ^ 2 • (G.degMatrix R - 1) - u • G.adjMatrix R + 1).det := by
  have hpoly := pow_one_sub_X_sq_mul_det_one_sub_X_smul_nonBacktrackingMatrix G R
  rw [(Nat.add_sub_cancel' hle).symm, pow_add, mul_assoc] at hpoly
  simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, eval_det_one_sub_X_smul, eval_det_ihara_quadratic] using
    congrArg (Polynomial.eval u) ((isRegular_pow_one_sub_X_sq R (Fintype.card V)).left hpoly)
/-- **Ihara's Theorem (`ℤ`-exponent form over a field)** for all `u : 𝔽` with `u ^ 2 ≠ 1`. -/
theorem det_one_sub_smul_nonBacktrackingMatrix_zpow (𝔽 : Type*) [Field 𝔽] {u : 𝔽}
    (hu : u ^ 2 ≠ 1) : (1 - u • nonBacktrackingMatrix G 𝔽).det =
      (1 - u ^ 2) ^ ((#G.edgeFinset : ℤ) - (Fintype.card V : ℤ)) *
        (u ^ 2 • (G.degMatrix 𝔽 - 1) - u • G.adjMatrix 𝔽 + 1).det := by
  have h1 : 1 - u ^ 2 ≠ 0 := sub_ne_zero.mpr hu.symm
  rw [zpow_sub₀ h1, zpow_natCast, zpow_natCast, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero _ h1), mul_comm]
  simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, eval_det_one_sub_X_smul, eval_det_ihara_quadratic] using
    congrArg (Polynomial.eval u)
      (pow_one_sub_X_sq_mul_det_one_sub_X_smul_nonBacktrackingMatrix G 𝔽)
/-- **Ihara's Theorem (characteristic polynomial form)** over any commutative ring `R`. -/
theorem pow_X_sq_sub_one_mul_charpoly_nonBacktrackingMatrix (R : Type*) [CommRing R] :
    ((Polynomial.X : R[X]) ^ 2 - 1) ^ Fintype.card V * (nonBacktrackingMatrix G R).charpoly =
      ((Polynomial.X : R[X]) ^ 2 - 1) ^ #G.edgeFinset * (iharaMatrix G R).charpoly := by
  have hid := pow_sub_sq_mul_det_smul_nonBacktrackingMatrix G (Polynomial.X : R[X]) 1
  simp only [one_pow, one_smul, mul_one] at hid
  have hB : ((Polynomial.X : R[X]) • (1 : Matrix G.Dart G.Dart R[X]) -
      nonBacktrackingMatrix G R[X]).det = (nonBacktrackingMatrix G R).charpoly := by
    rw [Matrix.charpoly, ← map_nonBacktrackingMatrix Polynomial.C G]; congr 1
    refine Matrix.ext fun d₁ d₂ ↦ ?_; by_cases hd : d₁ = d₂ <;> simp [Matrix.charmatrix, hd]
  have hK : ((Polynomial.X : R[X]) ^ 2 • (1 : Matrix V V R[X]) -
      (Polynomial.X : R[X]) • G.adjMatrix R[X] + (G.degMatrix R[X] - 1)).det =
      (iharaMatrix G R).charpoly := by
    rw [charpoly_iharaMatrix G R, map_C_adjMatrix G R, map_C_degMatrix G R]
  rw [hB, hK] at hid
  exact ((Polynomial.monic_X_pow_sub_C (1 : R) (by norm_num)).pow #G.edgeFinset).isRegular.right hid
/-- **Ihara's Theorem (monic characteristic polynomial when `|V| ≤ #G.edgeFinset`)**. -/
theorem charpoly_nonBacktrackingMatrix_of_card_le (R : Type*) [CommRing R]
    (hle : Fintype.card V ≤ #G.edgeFinset) : (nonBacktrackingMatrix G R).charpoly =
      ((Polynomial.X : R[X]) ^ 2 - 1) ^ (#G.edgeFinset - Fintype.card V) *
        (iharaMatrix G R).charpoly := by
  have hid := pow_X_sq_sub_one_mul_charpoly_nonBacktrackingMatrix G R
  rw [(Nat.add_sub_cancel' hle).symm, pow_add, mul_assoc] at hid
  exact ((Polynomial.monic_X_pow_sub_C (1 : R) (by norm_num)).pow
    (Fintype.card V)).isRegular.left hid
/-- Away from `±1`, the spectra of `nonBacktrackingMatrix G 𝔽` and `iharaMatrix G 𝔽` coincide. -/
theorem spectrum_nonBacktrackingMatrix_diff_pm_one (𝔽 : Type*) [Field 𝔽] :
    {μ ∈ spectrum 𝔽 (nonBacktrackingMatrix G 𝔽) | μ ≠ 1 ∧ μ ≠ -1} =
      {μ ∈ spectrum 𝔽 (iharaMatrix G 𝔽) | μ ≠ 1 ∧ μ ≠ -1} := by
  ext μ; simp only [Set.mem_ofPred_eq, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Polynomial.IsRoot.def]; refine and_congr_left fun hne ↦ ?_
  have hsq : μ ^ 2 - 1 ≠ 0 := by rw [sub_ne_zero, ne_eq, sq_eq_one_iff]; exact not_or.mpr hne
  have hid := congrArg (Polynomial.eval μ)
    (pow_X_sq_sub_one_mul_charpoly_nonBacktrackingMatrix G 𝔽)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one] at hid; constructor <;> intro h0
  · rw [h0, mul_zero] at hid; exact (mul_eq_zero.mp hid.symm).resolve_left (pow_ne_zero _ hsq)
  · rw [h0, mul_zero] at hid; exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero _ hsq)
/-- When `Fintype.card V ≤ #G.edgeFinset`,
`spectrum 𝔽 (iharaMatrix G 𝔽) ⊆ spectrum 𝔽 (nonBacktrackingMatrix G 𝔽)`. -/
theorem spectrum_iharaMatrix_subset_spectrum_nonBacktrackingMatrix (𝔽 : Type*) [Field 𝔽]
    (hle : Fintype.card V ≤ #G.edgeFinset) :
    spectrum 𝔽 (iharaMatrix G 𝔽) ⊆ spectrum 𝔽 (nonBacktrackingMatrix G 𝔽) := by
  intro μ hμ; rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def] at hμ ⊢
  rw [charpoly_nonBacktrackingMatrix_of_card_le G 𝔽 hle, Polynomial.eval_mul, hμ, mul_zero]
end IharaTheorem

end Papers.arxiv_2011_09385
