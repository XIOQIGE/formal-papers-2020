module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Komatsu, Norio Konno, Iwao Sato, "A
   Characteristic Polynomial for The Transition Probability Matrix of A Correlated Random Walk
   on A Graph", arXiv:2012.09619, https://arxiv.org/abs/2012.09619v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Second-Type Correlated Random Walks on Cycle Graphs and Regular Graphs

This module formalizes Section 7 of Takashi Komatsu, Norio Konno, and Iwao Sato,
*A Characteristic Polynomial for The Transition Probability Matrix of A Correlated Random Walk on
A Graph* (`arXiv:2012.09619`), over canonical simple-graph and dart carriers (`SimpleGraph.Dart`,
`SimpleGraph.cycleGraph`, `SimpleGraph.adjMatrix`, `Matrix.fromBlocks`, and `Matrix.rowCirculant`):

1. **Two-state CRW and cycle shift matrices**: `twoStateCRWMatrix` (`P`) and `cycleShiftMatrix`
   (`Q`), together with orthogonality `Q * Qᵀ = Qᵀ * Q = 1` and row-circulant structure.
2. **Second-type CRW on the cycle graph `C_n` and Theorem 7**:
   - `cycleDartEquiv`: explicit equivalence `Fin n ⊕ Fin n ≃ (SimpleGraph.cycleGraph n).Dart`
     for `3 ≤ n` matching `e_j = (j, j + 1)` and `e_j⁻¹ = (j + 1, j)`.
   - `cycleSecondCRWMatrix` (`U`) and `cycleSecondCRWBlockMatrix`, connected via
     `cycleSecondCRWMatrix_reindex_cycleDartEquiv`.
   - `cycleArcWeight` (`w`) and `cycleWeightMatrix` (`W(C_n)`).
   - `thm_cycle_secondCRW_charpoly`: for `3 ≤ n` and any commutative ring `R`,
     `det (λ I_{2n} - U) = det ((λ^2 + (ad - bc)) I_n - λ W(C_n))`, proved directly via
     `Matrix.det_fromBlocks_of_commute_bottom`.
3. **Spectrum on `C_n` (Corollaries 6 and 7)**:
   - `cor_cycle_secondCRW_charpoly_roots` and `cor_cycle_secondCRW_spec`: over `ℂ`, exact multiset
     root decomposition of `U` in terms of `Spec(W(C_n))` and the circulant Fourier eigenvalues
     `d exp(2π i j / n) + a exp(-2π i j / n)`.
   - `cor_cycle_secondCRW_unbiased_spec`: for `a = b = c = d = 1/2`, `W(C_n) = (1/2) A(C_n)` and
     `Spec(U)` consists of `cos(2π j / n)` (`0 ≤ j < n`) together with `0` of multiplicity `n`.
4. **Uniform CRW on `d`-regular graphs (Theorem 8 and Corollary 8)**:
   - `regularUniformCRWMatrix` (`U` with `U_{ef} = 1/d` when `t(e) = o(f)`).
   - `thm_regular_uniformCRW_charpoly`: for a finite `d`-regular graph (`1 ≤ d`),
     `det (λ I_{2m} - U) = λ^{2m - n} det (λ I_n - (1/d) A(G))`.
   - `cor_regular_uniformCRW_charpoly_roots` and `cor_regular_uniformCRW_spec`: over `ℂ`,
     `Spec(U)` consists of `μ / d` for `μ ∈ Spec(A(G))` and `0` with multiplicity `2m - n`.

## Main declarations

- `twoStateCRWMatrix`, `cycleShiftMatrix`, `cycleShiftMatrix_mul_transpose`,
  `transpose_mul_cycleShiftMatrix`.
- `cycleSecondCRWBlockMatrix`, `cycleDartEquiv`, `cycleSecondCRWMatrix`,
  `cycleSecondCRWMatrix_reindex_cycleDartEquiv`, `cycleArcWeight`, `cycleWeightMatrix`.
- `thm_cycle_secondCRW_charpoly` (Theorem 7).
- `cor_cycle_secondCRW_charpoly_roots`, `cor_cycle_secondCRW_spec` (Corollary 6).
- `cycleWeightMatrix_unbiased`, `cor_cycle_secondCRW_unbiased_spec` (Corollary 7).
- `regularUniformCRWMatrix`, `thm_regular_uniformCRW_charpoly` (Theorem 8).
- `cor_regular_uniformCRW_charpoly_roots`, `cor_regular_uniformCRW_spec` (Corollary 8).

## Source correspondence

Corresponds to `main.tex`, Section 7 (lines 964–1326):
- Two-state CRW matrix `P` and cycle shift `Q` (lines 967–1016): `twoStateCRWMatrix`,
  `cycleShiftMatrix`, `cycleSecondCRWBlockMatrix`, `cycleSecondCRWMatrix`.
- Arc weights `w` and weighted adjacency matrix `W(C_n)` (lines 1018–1035): `cycleArcWeight`,
  `cycleWeightMatrix`.
- Theorem 7 (lines 1041–1048): `thm_cycle_secondCRW_charpoly`.
- Corollary 6 (lines 1213–1220): `cor_cycle_secondCRW_charpoly_roots`, `cor_cycle_secondCRW_spec`.
- Corollary 7 (lines 1251–1260): `cycleWeightMatrix_unbiased`, `cor_cycle_secondCRW_unbiased_spec`.
- Theorem 8 (lines 1302–1310): `regularUniformCRWMatrix`, `thm_regular_uniformCRW_charpoly`.
- Corollary 8 (lines 1316–1325): `cor_regular_uniformCRW_charpoly_roots`,
  `cor_regular_uniformCRW_spec`.

## Formalization Notes

None.
-/

public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2012_09619

/-! ### 1. Two-State CRW Matrix and Cycle Shift Matrix -/

section BasicMatrices

/-- The `2 × 2` transition matrix `P` of a one-dimensional correlated random walk with entries
`a, b` in the first row and `c, d` in the second row. -/
def twoStateCRWMatrix {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b)
    else (if j = 0 then c else d)

/-- Definitional expansion of `twoStateCRWMatrix`. -/
theorem twoStateCRWMatrix_def {R : Type*} (a b c d : R) :
    twoStateCRWMatrix a b c d =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then a else b)
        else (if j = 0 then c else d) := by
  rfl

@[simp, grind =]
theorem twoStateCRWMatrix_apply_zero_zero {R : Type*} (a b c d : R) :
    twoStateCRWMatrix a b c d 0 0 = a := by
  rfl

@[simp, grind =]
theorem twoStateCRWMatrix_apply_zero_one {R : Type*} (a b c d : R) :
    twoStateCRWMatrix a b c d 0 1 = b := by
  rfl

@[simp, grind =]
theorem twoStateCRWMatrix_apply_one_zero {R : Type*} (a b c d : R) :
    twoStateCRWMatrix a b c d 1 0 = c := by
  rfl

@[simp, grind =]
theorem twoStateCRWMatrix_apply_one_one {R : Type*} (a b c d : R) :
    twoStateCRWMatrix a b c d 1 1 = d := by
  rfl

/-- Determinant of `twoStateCRWMatrix a b c d` over a commutative ring. -/
theorem det_twoStateCRWMatrix {R : Type*} [CommRing R] (a b c d : R) :
    (twoStateCRWMatrix a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]
  rfl

/-- The `n × n` cyclic shift permutation matrix `Q` with `(i, j)`-entry `1` if `j = i + 1` in
`Fin n` and `0` otherwise. -/
def cycleShiftMatrix (n : ℕ) (R : Type*) [Semiring R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    have : NeZero n := ⟨i.pos.ne'⟩
    if j = i + 1 then 1 else 0

/-- Definitional expansion of `cycleShiftMatrix`. -/
theorem cycleShiftMatrix_def (n : ℕ) [NeZero n] (R : Type*) [Semiring R] :
    cycleShiftMatrix n R = Matrix.of fun i j ↦ if j = i + 1 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `cycleShiftMatrix`. -/
@[simp, grind =]
theorem cycleShiftMatrix_apply (n : ℕ) [NeZero n] (R : Type*) [Semiring R] (i j : Fin n) :
    cycleShiftMatrix n R i j = if j = i + 1 then 1 else 0 := by
  rfl

/-- `cycleShiftMatrix n R` is the row-circulant matrix with indicator at `1 : Fin n`. -/
theorem cycleShiftMatrix_eq_rowCirculant (n : ℕ) [NeZero n] (R : Type*) [Semiring R] :
    cycleShiftMatrix n R = Matrix.rowCirculant fun k : Fin n ↦ if k = 1 then (1 : R) else 0 := by
  ext i j
  simp only [cycleShiftMatrix_apply, Matrix.rowCirculant_apply, sub_eq_iff_eq_add']

/-- `(cycleShiftMatrix n R)ᵀ` is the row-circulant matrix with indicator at `-1 : Fin n`. -/
theorem transpose_cycleShiftMatrix_eq_rowCirculant (n : ℕ) [NeZero n] (R : Type*) [Semiring R] :
    (cycleShiftMatrix n R)ᵀ =
      Matrix.rowCirculant fun k : Fin n ↦ if k = -1 then (1 : R) else 0 := by
  ext i j
  simp only [Matrix.transpose_apply, cycleShiftMatrix_apply, Matrix.rowCirculant_apply]
  have hiff : i = j + 1 ↔ j - i = -1 := by
    constructor
    · rintro rfl
      exact sub_add_cancel_left j 1
    · intro h
      have h1 : j = -1 + i := eq_add_of_sub_eq h
      rw [h1]
      abel
  simp [hiff]

/-- `cycleShiftMatrix n R` and its transpose commute over any commutative semiring. -/
theorem commute_cycleShiftMatrix_transpose (n : ℕ) [NeZero n] (R : Type*) [CommSemiring R] :
    Commute (cycleShiftMatrix n R) (cycleShiftMatrix n R)ᵀ := by
  rw [Commute, SemiconjBy, transpose_cycleShiftMatrix_eq_rowCirculant,
    cycleShiftMatrix_eq_rowCirculant, Matrix.rowCirculant_mul_comm]

/-- `Q * Qᵀ = 1` for the cyclic shift matrix on `Fin n` (`[NeZero n]`). -/
@[simp]
theorem cycleShiftMatrix_mul_transpose (n : ℕ) [NeZero n] (R : Type*) [Semiring R] :
    cycleShiftMatrix n R * (cycleShiftMatrix n R)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cycleShiftMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (i + 1)]
  · by_cases hij : i = j
    · subst hij; simp
    · have hne : ¬ (i + 1 = j + 1) := fun h ↦ hij (add_right_cancel h)
      simp [hij, hne]
  · intro k _ hk
    simp [hk]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- `Qᵀ * Q = 1` for the cyclic shift matrix on `Fin n` (`[NeZero n]`). -/
@[simp]
theorem transpose_mul_cycleShiftMatrix (n : ℕ) [NeZero n] (R : Type*) [Semiring R] :
    (cycleShiftMatrix n R)ᵀ * cycleShiftMatrix n R = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cycleShiftMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (i - 1)]
  · have hi : i = i - 1 + 1 := (sub_add_cancel i 1).symm
    by_cases hij : i = j
    · subst hij; simp [← hi]
    · simp [hij, eq_comm]
  · intro k _ hk
    have hne : ¬ (i = k + 1) := fun h ↦ hk (eq_sub_of_add_eq h.symm)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

end BasicMatrices

/-! ### 2. Second-Type CRW on `C_n` and Theorem 7 -/

section CycleSecondCRW

private lemma ne_add_two_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) (j : Fin n) :
    j ≠ j + 1 + 1 := by
  intro h
  have h11 : (1 : Fin n) + 1 = 0 := by
    calc (1 : Fin n) + 1 = (j + 1 + 1) - j := by abel
      _ = j - j := by rw [← h]
      _ = 0 := sub_self j
  have hval := congrArg Fin.val h11
  rw [Fin.val_add, Fin.val_zero] at hval
  have h1 : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- Adjacency characterization on `SimpleGraph.cycleGraph n` for `3 ≤ n`. -/
theorem cycleGraph_adj_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) {u v : Fin n} :
    (SimpleGraph.cycleGraph n).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add', or_comm]

/-- Forward step `(j, j + 1)` is an edge of `SimpleGraph.cycleGraph n` for `3 ≤ n`. -/
theorem cycleGraph_adj_succ {n : ℕ} [NeZero n] (hn : 3 ≤ n) (j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj j (j + 1) :=
  (cycleGraph_adj_of_three_le hn).mpr (Or.inl rfl)

/-- Reverse step `(j + 1, j)` is an edge of `SimpleGraph.cycleGraph n` for `3 ≤ n`. -/
theorem cycleGraph_adj_pred {n : ℕ} [NeZero n] (hn : 3 ≤ n) (j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj (j + 1) j :=
  (cycleGraph_adj_of_three_le hn).mpr (Or.inr rfl)

/-- The `2 × 2` block matrix form `fromBlocks (d • Qᵀ) (c • 1) (b • 1) (a • Q)` of the transition
matrix of the second type of correlated random walk on the `n`-cycle. -/
def cycleSecondCRWBlockMatrix (n : ℕ) {R : Type*} [Semiring R] (a b c d : R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks (d • (cycleShiftMatrix n R)ᵀ) (c • 1) (b • 1) (a • cycleShiftMatrix n R)

/-- Definitional expansion of `cycleSecondCRWBlockMatrix`. -/
theorem cycleSecondCRWBlockMatrix_def (n : ℕ) {R : Type*} [Semiring R] (a b c d : R) :
    cycleSecondCRWBlockMatrix n a b c d =
      Matrix.fromBlocks (d • (cycleShiftMatrix n R)ᵀ) (c • 1) (b • 1)
        (a • cycleShiftMatrix n R) := by
  rfl

@[simp]
theorem cycleSecondCRWBlockMatrix_apply_inl_inl (n : ℕ) {R : Type*} [Semiring R]
    (a b c d : R) (i j : Fin n) :
    cycleSecondCRWBlockMatrix n a b c d (Sum.inl i) (Sum.inl j) =
      (d • (cycleShiftMatrix n R)ᵀ) i j := by
  rfl

@[simp]
theorem cycleSecondCRWBlockMatrix_apply_inl_inr (n : ℕ) {R : Type*} [Semiring R]
    (a b c d : R) (i j : Fin n) :
    cycleSecondCRWBlockMatrix n a b c d (Sum.inl i) (Sum.inr j) =
      (c • (1 : Matrix (Fin n) (Fin n) R)) i j := by
  rfl

@[simp]
theorem cycleSecondCRWBlockMatrix_apply_inr_inl (n : ℕ) {R : Type*} [Semiring R]
    (a b c d : R) (i j : Fin n) :
    cycleSecondCRWBlockMatrix n a b c d (Sum.inr i) (Sum.inl j) =
      (b • (1 : Matrix (Fin n) (Fin n) R)) i j := by
  rfl

@[simp]
theorem cycleSecondCRWBlockMatrix_apply_inr_inr (n : ℕ) {R : Type*} [Semiring R]
    (a b c d : R) (i j : Fin n) :
    cycleSecondCRWBlockMatrix n a b c d (Sum.inr i) (Sum.inr j) =
      (a • cycleShiftMatrix n R) i j := by
  rfl

/-- Canonical equivalence `Fin n ⊕ Fin n ≃ (SimpleGraph.cycleGraph n).Dart` (`3 ≤ n`), mapping
`Sum.inl j` to the forward dart `(j, j + 1)` and `Sum.inr j` to the reverse dart `(j + 1, j)`. -/
def cycleDartEquiv (n : ℕ) (hn : 3 ≤ n) : Fin n ⊕ Fin n ≃ (SimpleGraph.cycleGraph n).Dart :=
  have : NeZero n := ⟨by omega⟩
  { toFun := fun
      | Sum.inl j => ⟨(j, j + 1), cycleGraph_adj_succ hn j⟩
      | Sum.inr j => ⟨(j + 1, j), cycleGraph_adj_pred hn j⟩
    invFun := fun e ↦ if e.snd = e.fst + 1 then Sum.inl e.fst else Sum.inr e.snd
    left_inv := fun x ↦ by
      cases x with
      | inl j => simp
      | inr j =>
        have hne : j ≠ j + 1 + 1 := ne_add_two_fin hn j
        simp [hne]
    right_inv := fun e ↦ by
      by_cases h : e.snd = e.fst + 1
      · simp only [h, ↓reduceIte]
        ext <;> simp [h]
      · simp only [h, ↓reduceIte]
        have hadj := (cycleGraph_adj_of_three_le hn).mp e.adj
        have hfst : e.fst = e.snd + 1 := hadj.resolve_left h
        ext <;> simp [hfst] }

@[simp, grind =]
theorem cycleDartEquiv_apply_inl (n : ℕ) [NeZero n] (hn : 3 ≤ n) (j : Fin n) :
    cycleDartEquiv n hn (Sum.inl j) = ⟨(j, j + 1), cycleGraph_adj_succ hn j⟩ := by
  rfl

@[simp, grind =]
theorem cycleDartEquiv_apply_inr (n : ℕ) [NeZero n] (hn : 3 ≤ n) (j : Fin n) :
    cycleDartEquiv n hn (Sum.inr j) = ⟨(j + 1, j), cycleGraph_adj_pred hn j⟩ := by
  rfl

@[simp]
theorem cycleDartEquiv_symm_inl (n : ℕ) (hn : 3 ≤ n) (j : Fin n) :
    (cycleDartEquiv n hn (Sum.inl j)).symm = cycleDartEquiv n hn (Sum.inr j) := by
  ext <;> rfl

@[simp]
theorem cycleDartEquiv_symm_inr (n : ℕ) (hn : 3 ≤ n) (j : Fin n) :
    (cycleDartEquiv n hn (Sum.inr j)).symm = cycleDartEquiv n hn (Sum.inl j) := by
  ext <;> rfl

/-- Transition probability matrix `U` of the second type of correlated random walk on the dart
set of `SimpleGraph.cycleGraph n`, defined directly by the five-branch rule in terms of dart
endpoints, dart reversal `e.symm`, and forward orientation `f.snd = f.fst + 1`. -/
def cycleSecondCRWMatrix (n : ℕ) {R : Type*} [Zero R] (a b c d : R) :
    Matrix (SimpleGraph.cycleGraph n).Dart (SimpleGraph.cycleGraph n).Dart R :=
  Matrix.of fun e f ↦
    have : NeZero n := ⟨e.fst.pos.ne'⟩
    if f.snd = e.fst then
      if f = e.symm then
        if f.snd = f.fst + 1 then b else c
      else
        if f.snd = f.fst + 1 then d else a
    else 0

/-- Definitional expansion of `cycleSecondCRWMatrix`. -/
theorem cycleSecondCRWMatrix_def (n : ℕ) [NeZero n] {R : Type*} [Zero R] (a b c d : R) :
    cycleSecondCRWMatrix n a b c d =
      Matrix.of fun e f ↦
        if f.snd = e.fst then
          if f = e.symm then
            if f.snd = f.fst + 1 then b else c
          else
            if f.snd = f.fst + 1 then d else a
        else 0 := by
  rfl

/-- Entrywise evaluation of `cycleSecondCRWMatrix`. -/
@[simp, grind =]
theorem cycleSecondCRWMatrix_apply (n : ℕ) [NeZero n] {R : Type*} [Zero R] (a b c d : R)
    (e f : (SimpleGraph.cycleGraph n).Dart) :
    cycleSecondCRWMatrix n a b c d e f =
      if f.snd = e.fst then
        if f = e.symm then
          if f.snd = f.fst + 1 then b else c
        else
          if f.snd = f.fst + 1 then d else a
      else 0 := by
  rfl

/-- Reindexing `cycleSecondCRWMatrix n a b c d` along `cycleDartEquiv n hn` (`3 ≤ n`) produces
`cycleSecondCRWBlockMatrix n a b c d`. -/
theorem cycleSecondCRWMatrix_reindex_cycleDartEquiv {n : ℕ} (hn : 3 ≤ n) {R : Type*} [Semiring R]
    (a b c d : R) :
    Matrix.reindex (cycleDartEquiv n hn).symm (cycleDartEquiv n hn).symm
        (cycleSecondCRWMatrix n a b c d) =
      cycleSecondCRWBlockMatrix n a b c d := by
  have : NeZero n := ⟨by omega⟩
  have hne2 : ∀ j : Fin n, j ≠ j + 1 + 1 := ne_add_two_fin hn
  ext (i | i) (j | j)
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      cycleDartEquiv_apply_inl, cycleSecondCRWMatrix_apply,
      cycleSecondCRWBlockMatrix_apply_inl_inl, Matrix.smul_apply, Matrix.transpose_apply,
      cycleShiftMatrix_apply, smul_eq_mul]
    have hnot_symm :
        (⟨(j, j + 1), cycleGraph_adj_succ hn j⟩ : (SimpleGraph.cycleGraph n).Dart) ≠
          (⟨(i, i + 1), cycleGraph_adj_succ hn i⟩ : (SimpleGraph.cycleGraph n).Dart).symm := by
      intro h
      have hfst := congrArg (fun d ↦ d.toProd.1) h
      have hsnd := congrArg (fun d ↦ d.toProd.2) h
      dsimp at hfst hsnd
      exact hne2 i (hsnd.symm.trans (congrArg (· + 1) hfst))
    simp only [hnot_symm, ↓reduceIte, mul_ite, mul_one, mul_zero]
    by_cases hji : j + 1 = i
    · rw [← hji]
    · have hij : i ≠ j + 1 := fun h ↦ hji h.symm
      simp [hji, hij]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      cycleDartEquiv_apply_inl, cycleDartEquiv_apply_inr, cycleSecondCRWMatrix_apply,
      cycleSecondCRWBlockMatrix_apply_inl_inr, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hsymm :
          (⟨(i + 1, i), cycleGraph_adj_pred hn i⟩ : (SimpleGraph.cycleGraph n).Dart) =
            (⟨(i, i + 1), cycleGraph_adj_succ hn i⟩ : (SimpleGraph.cycleGraph n).Dart).symm := by
        ext <;> rfl
      simp only [hsymm, hne2 i, ↓reduceIte, mul_one]
    · have hji : j ≠ i := fun h ↦ hij h.symm
      simp [hij, hji]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      cycleDartEquiv_apply_inl, cycleDartEquiv_apply_inr, cycleSecondCRWMatrix_apply,
      cycleSecondCRWBlockMatrix_apply_inr_inl, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hsymm :
          (⟨(i, i + 1), cycleGraph_adj_succ hn i⟩ : (SimpleGraph.cycleGraph n).Dart) =
            (⟨(i + 1, i), cycleGraph_adj_pred hn i⟩ : (SimpleGraph.cycleGraph n).Dart).symm := by
        ext <;> rfl
      simp only [hsymm, ↓reduceIte, mul_one]
    · have hji : j + 1 ≠ i + 1 := fun h ↦ hij (add_right_cancel h).symm
      simp [hij, hji]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      cycleDartEquiv_apply_inr, cycleSecondCRWMatrix_apply,
      cycleSecondCRWBlockMatrix_apply_inr_inr, Matrix.smul_apply, cycleShiftMatrix_apply,
      smul_eq_mul]
    have hnot_symm :
        (⟨(j + 1, j), cycleGraph_adj_pred hn j⟩ : (SimpleGraph.cycleGraph n).Dart) ≠
          (⟨(i + 1, i), cycleGraph_adj_pred hn i⟩ : (SimpleGraph.cycleGraph n).Dart).symm := by
      intro h
      have hfst := congrArg (fun d ↦ d.toProd.1) h
      have hsnd := congrArg (fun d ↦ d.toProd.2) h
      dsimp at hfst hsnd
      exact hne2 i (hfst.symm.trans (congrArg (· + 1) hsnd))
    simp only [hnot_symm, ↓reduceIte, hne2 j, mul_ite, mul_one, mul_zero]

/-- Arc weight function `w : D(C_n) → R` assigning `d` to forward arcs `(j, j + 1)` and `a` to
reverse arcs `(j + 1, j)`. -/
def cycleArcWeight (n : ℕ) {R : Type*} (a d : R) (e : (SimpleGraph.cycleGraph n).Dart) : R :=
  have : NeZero n := ⟨e.fst.pos.ne'⟩
  if e.snd = e.fst + 1 then d else a

/-- Definitional expansion of `cycleArcWeight`. -/
theorem cycleArcWeight_def (n : ℕ) [NeZero n] {R : Type*} (a d : R) :
    cycleArcWeight n a d = fun e : (SimpleGraph.cycleGraph n).Dart ↦
      if e.snd = e.fst + 1 then d else a := by
  rfl

/-- Evaluation of `cycleArcWeight` at a dart. -/
@[simp, grind =]
theorem cycleArcWeight_apply (n : ℕ) [NeZero n] {R : Type*} (a d : R)
    (e : (SimpleGraph.cycleGraph n).Dart) :
    cycleArcWeight n a d e = if e.snd = e.fst + 1 then d else a := by
  rfl

theorem cycleArcWeight_inl (n : ℕ) [NeZero n] (hn : 3 ≤ n) {R : Type*} (a d : R) (j : Fin n) :
    cycleArcWeight n a d (cycleDartEquiv n hn (Sum.inl j)) = d := by
  simp [cycleArcWeight_apply]

theorem cycleArcWeight_inr (n : ℕ) [NeZero n] (hn : 3 ≤ n) {R : Type*} (a d : R) (j : Fin n) :
    cycleArcWeight n a d (cycleDartEquiv n hn (Sum.inr j)) = a := by
  simp [cycleArcWeight_apply, ne_add_two_fin hn j]

/-- The `n × n` weighted adjacency matrix `W(C_n)` whose `(u, v)`-entry is `w(u, v)` when `u`
and `v` are adjacent in `cycleGraph n` and `0` otherwise. -/
def cycleWeightMatrix (n : ℕ) {R : Type*} [Zero R] (a d : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun u v ↦
    if h : (SimpleGraph.cycleGraph n).Adj u v then cycleArcWeight n a d ⟨(u, v), h⟩ else 0

/-- Definitional expansion of `cycleWeightMatrix`. -/
theorem cycleWeightMatrix_def (n : ℕ) {R : Type*} [Zero R] (a d : R) :
    cycleWeightMatrix n a d =
      Matrix.of fun u v ↦
        if h : (SimpleGraph.cycleGraph n).Adj u v then cycleArcWeight n a d ⟨(u, v), h⟩ else 0 := by
  rfl

/-- Entrywise evaluation of `cycleWeightMatrix`. -/
@[simp, grind =]
theorem cycleWeightMatrix_apply (n : ℕ) {R : Type*} [Zero R] (a d : R) (u v : Fin n) :
    cycleWeightMatrix n a d u v =
      if h : (SimpleGraph.cycleGraph n).Adj u v then cycleArcWeight n a d ⟨(u, v), h⟩ else 0 := by
  rfl

/-- For `3 ≤ n`, `W(C_n) = d • Q + a • Qᵀ`. -/
theorem cycleWeightMatrix_eq_smul_add_smul_transpose {n : ℕ} (hn : 3 ≤ n) {R : Type*} [Semiring R]
    (a d : R) :
    cycleWeightMatrix n a d = d • cycleShiftMatrix n R + a • (cycleShiftMatrix n R)ᵀ := by
  have : NeZero n := ⟨by omega⟩
  ext u v
  simp only [cycleWeightMatrix_apply, cycleArcWeight_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.transpose_apply, cycleShiftMatrix_apply, smul_eq_mul]
  by_cases hv : v = u + 1
  · have hadj : (SimpleGraph.cycleGraph n).Adj u v :=
      (cycleGraph_adj_of_three_le hn).mpr (Or.inl hv)
    rw [dite_eq_left hadj]
    simp [hv, ne_add_two_fin hn u]
  · by_cases hu : u = v + 1
    · have hadj : (SimpleGraph.cycleGraph n).Adj u v :=
        (cycleGraph_adj_of_three_le hn).mpr (Or.inr hu)
      rw [dite_eq_left hadj]
      simp [hu, ne_add_two_fin hn v]
    · have hnot : ¬ (SimpleGraph.cycleGraph n).Adj u v :=
        (cycleGraph_adj_of_three_le hn).not.mpr (not_or.mpr ⟨hv, hu⟩)
      rw [dite_eq_right hnot]
      simp [hv, hu]

/-- For `3 ≤ n`, `(W(C_n))ᵀ = d • Qᵀ + a • Q`. -/
theorem transpose_cycleWeightMatrix_eq {n : ℕ} (hn : 3 ≤ n) {R : Type*} [Semiring R] (a d : R) :
    (cycleWeightMatrix n a d)ᵀ = d • (cycleShiftMatrix n R)ᵀ + a • cycleShiftMatrix n R := by
  rw [cycleWeightMatrix_eq_smul_add_smul_transpose hn, transpose_add, transpose_smul,
    transpose_smul, transpose_transpose]

/-- **Theorem 7** (`arXiv:2012.09619`, Section 7): for `3 ≤ n` and any commutative ring `R`, the
characteristic determinant of the second-type CRW transition matrix `U` on `C_n` satisfies
`det (λ I_{2n} - U) = det ((λ^2 + (ad - bc)) I_n - λ W(C_n))`. -/
theorem thm_cycle_secondCRW_charpoly {n : ℕ} (hn : 3 ≤ n) {R : Type*} [CommRing R]
    (a b c d lam : R) :
    (lam • (1 : Matrix (SimpleGraph.cycleGraph n).Dart (SimpleGraph.cycleGraph n).Dart R) -
        cycleSecondCRWMatrix n a b c d).det =
      ((lam ^ 2 + (a * d - b * c)) • (1 : Matrix (Fin n) (Fin n) R) -
        lam • cycleWeightMatrix n a d).det := by
  have hne : NeZero n := ⟨by omega⟩
  let φ := cycleDartEquiv n hn
  let Q := cycleShiftMatrix n R
  have hreindex :
      Matrix.reindex φ.symm φ.symm
          (lam • (1 : Matrix (SimpleGraph.cycleGraph n).Dart (SimpleGraph.cycleGraph n).Dart R) -
            cycleSecondCRWMatrix n a b c d) =
        Matrix.fromBlocks (lam • (1 : Matrix (Fin n) (Fin n) R) - d • Qᵀ)
          (-c • (1 : Matrix (Fin n) (Fin n) R)) (-b • (1 : Matrix (Fin n) (Fin n) R))
          (lam • (1 : Matrix (Fin n) (Fin n) R) - a • Q) := by
    have hsub :
        Matrix.reindex φ.symm φ.symm
            (lam • (1 : Matrix (SimpleGraph.cycleGraph n).Dart
              (SimpleGraph.cycleGraph n).Dart R) - cycleSecondCRWMatrix n a b c d) =
          lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) -
            cycleSecondCRWBlockMatrix n a b c d := by
      rw [← cycleSecondCRWMatrix_reindex_cycleDartEquiv hn a b c d]
      ext x y
      simp [φ, Matrix.reindex_apply, Matrix.one_apply]
    rw [hsub]
    ext (i | i) (j | j) <;> simp [cycleSecondCRWBlockMatrix, Q, neg_smul, Matrix.one_apply]
  have hcomm :
      Commute (-b • (1 : Matrix (Fin n) (Fin n) R))
        (lam • (1 : Matrix (Fin n) (Fin n) R) - a • Q) := by
    rw [Commute, SemiconjBy]
    simp
  have hdet_reindex :
      (lam • (1 : Matrix (SimpleGraph.cycleGraph n).Dart (SimpleGraph.cycleGraph n).Dart R) -
          cycleSecondCRWMatrix n a b c d).det =
        (Matrix.reindex φ.symm φ.symm
          (lam • (1 : Matrix (SimpleGraph.cycleGraph n).Dart (SimpleGraph.cycleGraph n).Dart R) -
            cycleSecondCRWMatrix n a b c d)).det :=
    (Matrix.det_reindex_self φ.symm _).symm
  rw [hdet_reindex, hreindex, Matrix.det_fromBlocks_of_commute_bottom hcomm]
  have hQtQ : Qᵀ * Q = 1 := transpose_mul_cycleShiftMatrix n R
  have halg :
      (lam • (1 : Matrix (Fin n) (Fin n) R) - d • Qᵀ) *
          (lam • (1 : Matrix (Fin n) (Fin n) R) - a • Q) -
        (-c • (1 : Matrix (Fin n) (Fin n) R)) * (-b • (1 : Matrix (Fin n) (Fin n) R)) =
      ((lam ^ 2 + (a * d - b * c)) • (1 : Matrix (Fin n) (Fin n) R) -
        lam • (cycleWeightMatrix n a d)ᵀ) := by
    rw [transpose_cycleWeightMatrix_eq hn]
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hQtQ, smul_add, smul_sub, add_smul, sub_smul,
      neg_smul, neg_mul_neg, smul_smul, sq]
    module
  rw [halg, ← Matrix.det_transpose, transpose_sub, transpose_smul, transpose_smul,
    transpose_one, transpose_transpose]

end CycleSecondCRW

/-! ### 3. Spectrum of the Second-Type CRW on `C_n` (Corollaries 6 and 7) -/

section CycleSpectrum

private lemma complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul]
    have h2 : (2 : ℕ) * (Complex.log z / 2) = Complex.log z := by push_cast; ring
    rw [h2, Complex.exp_log hz]

private lemma natDegree_multiset_prod_X_sub_C (s : Multiset ℂ) :
    (s.map fun r : ℂ ↦ Polynomial.X - Polynomial.C r).prod.natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.natDegree_mul
      (Polynomial.X_sub_C_ne_zero a) (Multiset.prod_ne_zero (by simp [Polynomial.X_sub_C_ne_zero])),
      Polynomial.natDegree_X_sub_C, ih, Multiset.card_cons]
    omega

private lemma splits_complex_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    M.charpoly.Splits :=
  IsAlgClosed.splits M.charpoly

private lemma card_roots_charpoly_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) :
    M.charpoly.roots.card = Fintype.card ι := by
  have hprod := (splits_complex_charpoly M).eq_prod_roots_of_monic (Matrix.charpoly_monic M)
  have hdeg := congrArg Polynomial.natDegree hprod
  rw [Matrix.charpoly_natDegree_eq_dim, natDegree_multiset_prod_X_sub_C] at hdeg
  exact hdeg.symm

/-- **Corollary 6 (eigenvalue lift formula)** (`arXiv:2012.09619`, Section 7): for `3 ≤ n` and
complex parameters `a, b, c, d`, the characteristic polynomial roots of `U` on `C_n` are obtained
by lifting each eigenvalue `μ` of `W(C_n)` to the two roots `(μ ± √(μ^2 - 4(ad - bc))) / 2`. -/
theorem cor_cycle_secondCRW_charpoly_roots {n : ℕ} (hn : 3 ≤ n) (a b c d : ℂ) :
    (cycleSecondCRWMatrix n a b c d).charpoly.roots =
      (cycleWeightMatrix n a d).charpoly.roots.bind fun μ ↦
        {(μ + Complex.sqrt (μ ^ 2 - 4 * (a * d - b * c))) / 2,
         (μ - Complex.sqrt (μ ^ 2 - 4 * (a * d - b * c))) / 2} := by
  let U := cycleSecondCRWMatrix n a b c d
  let W := cycleWeightMatrix n a d
  let Δ : ℂ := a * d - b * c
  let rPlus : ℂ → ℂ := fun μ ↦ (μ + Complex.sqrt (μ ^ 2 - 4 * Δ)) / 2
  let rMinus : ℂ → ℂ := fun μ ↦ (μ - Complex.sqrt (μ ^ 2 - 4 * Δ)) / 2
  let P : ℂ[X] :=
    (W.charpoly.roots.map fun μ ↦
      (Polynomial.X - Polynomial.C (rPlus μ)) * (Polynomial.X - Polynomial.C (rMinus μ))).prod
  have hW_prod : W.charpoly = (W.charpoly.roots.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod :=
    (splits_complex_charpoly W).eq_prod_roots_of_monic (Matrix.charpoly_monic W)
  have hW_card : W.charpoly.roots.card = n := by
    simpa using card_roots_charpoly_complex W
  have hquad : ∀ μ z : ℂ, (z - rPlus μ) * (z - rMinus μ) = (z ^ 2 + Δ) - z * μ := by
    intro μ z
    have hsq : Complex.sqrt (μ ^ 2 - 4 * Δ) ^ 2 = μ ^ 2 - 4 * Δ :=
      complex_sqrt_sq (μ ^ 2 - 4 * Δ)
    dsimp [rPlus, rMinus]
    linear_combination -(1 / 4 : ℂ) * hsq
  have hpoly : U.charpoly = P := by
    apply Polynomial.funext
    intro z
    have hevU : U.charpoly.eval z = ((z ^ 2 + Δ) • (1 : Matrix (Fin n) (Fin n) ℂ) - z • W).det := by
      rw [Matrix.eval_charpoly]
      have hmat :
          Matrix.scalar (SimpleGraph.cycleGraph n).Dart z - U =
            z • (1 : Matrix (SimpleGraph.cycleGraph n).Dart
              (SimpleGraph.cycleGraph n).Dart ℂ) - U := by
        ext e f
        by_cases hef : e = f <;> simp [hef]
      rw [hmat]
      exact thm_cycle_secondCRW_charpoly hn a b c d z
    have hevP : P.eval z = (W.charpoly.roots.map fun μ ↦ (z ^ 2 + Δ) - z * μ).prod := by
      dsimp [P]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun μ _ ↦ ?_
      simp [hquad μ z]
    rw [hevU, hevP]
    by_cases hz : z = 0
    · subst hz
      simp [hW_card]
    · set w : ℂ := (z ^ 2 + Δ) / z
      have hzw : z ^ 2 + Δ = z * w := (mul_div_cancel₀ _ hz).symm
      have hmat_w :
          (z ^ 2 + Δ) • (1 : Matrix (Fin n) (Fin n) ℂ) - z • W =
            z • (w • (1 : Matrix (Fin n) (Fin n) ℂ) - W) := by
        rw [hzw, mul_smul, ← smul_sub]
      have hevW : (w • (1 : Matrix (Fin n) (Fin n) ℂ) - W).det =
          (W.charpoly.roots.map fun μ ↦ w - μ).prod := by
        have hmat' : Matrix.scalar (Fin n) w - W = w • (1 : Matrix (Fin n) (Fin n) ℂ) - W := by
          ext i j
          by_cases hij : i = j <;> simp [hij]
        rw [← hmat', ← Matrix.eval_charpoly, hW_prod, Polynomial.eval_multiset_prod,
          Multiset.map_map]
        simp
      have hzpow : z ^ n = z ^ W.charpoly.roots.card := by rw [hW_card]
      rw [hmat_w, Matrix.det_smul, Fintype.card_fin, hevW, hzpow]
      have hconst : (W.charpoly.roots.map fun _ ↦ z).prod = z ^ W.charpoly.roots.card := by
        simp
      rw [← hconst, ← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun μ _ ↦ ?_
      simp [hzw, mul_sub]
  rw [hpoly]
  dsimp [P]
  have hP_eq :
      (W.charpoly.roots.map fun μ ↦
          (Polynomial.X - Polynomial.C (rPlus μ)) * (Polynomial.X - Polynomial.C (rMinus μ))).prod =
        ((W.charpoly.roots.bind fun μ ↦ ({rPlus μ, rMinus μ} : Multiset ℂ)).map
          fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    rw [Multiset.map_bind, Multiset.prod_bind]
    congr 1
    refine Multiset.map_congr rfl fun μ _ ↦ ?_
    have hpair : ({rPlus μ, rMinus μ} : Multiset ℂ) = rPlus μ ::ₘ rMinus μ ::ₘ 0 := rfl
    rw [hpair, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero,
      Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_zero, mul_one]
  rw [hP_eq, Polynomial.roots_multiset_prod_X_sub_C]
  rfl

private def cycleWeightRow (n : ℕ) [NeZero n] (a d : ℂ) (k : Fin n) : ℂ :=
  (if k = 1 then d else 0) + (if k = -1 then a else 0)

private lemma cycleWeightMatrix_eq_rowCirculant {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a d : ℂ) :
    cycleWeightMatrix n a d = Matrix.rowCirculant (cycleWeightRow n a d) := by
  rw [cycleWeightMatrix_eq_smul_add_smul_transpose hn, transpose_cycleShiftMatrix_eq_rowCirculant,
    cycleShiftMatrix_eq_rowCirculant, ← Matrix.rowCirculant_smul, ← Matrix.rowCirculant_smul,
    ← Matrix.rowCirculant_add]
  congr 1
  ext k
  simp [cycleWeightRow]

private lemma eval_circulantPoly_cycleWeightRow {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a d : ℂ)
    (j : Fin n) :
    (Matrix.circulantPoly (cycleWeightRow n a d)).eval
        ((Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j : ℕ)) =
      d * Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / n) +
        a * Complex.exp (-2 * Real.pi * Complex.I * (j : ℕ) / n) := by
  have hn0 : n ≠ 0 := by omega
  let ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  change (Matrix.circulantPoly (cycleWeightRow n a d)).eval (ε ^ (j : ℕ)) = _
  have h1_val : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have hneg1_val : (-1 : Fin n).val = n - 1 := by
    rw [Fin.val_neg, h1_val]
    simp
    omega
  have h1_ne_neg1 : (1 : Fin n) ≠ (-1 : Fin n) := by
    intro h
    have hval := congrArg Fin.val h
    rw [h1_val, hneg1_val] at hval
    omega
  rw [Matrix.eval_circulantPoly]
  simp_rw [cycleWeightRow, add_mul, ite_mul, zero_mul]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, h1_val, hneg1_val, pow_one]
  have hε_pow_n : (ε ^ (j : ℕ)) ^ n = 1 := by
    rw [← pow_mul, mul_comm (j : ℕ) n, pow_mul, (Complex.isPrimitiveRoot_exp n hn0).pow_eq_one,
      one_pow]
  have hε_ne : ε ^ (j : ℕ) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn0] at hε_pow_n
    exact zero_ne_one hε_pow_n
  have hε_sub : (ε ^ (j : ℕ)) ^ (n - 1) = (ε ^ (j : ℕ))⁻¹ := by
    apply mul_right_cancel₀ hε_ne
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n), hε_pow_n, inv_mul_cancel₀ hε_ne]
  rw [hε_sub]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hexp_pos : ε ^ (j : ℕ) = Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / n) := by
    dsimp [ε]
    rw [← Complex.exp_nat_mul]
    congr 1
    field_simp [hnC]
  have hexp_neg : (ε ^ (j : ℕ))⁻¹ = Complex.exp (-2 * Real.pi * Complex.I * (j : ℕ) / n) := by
    rw [hexp_pos, ← Complex.exp_neg]
    congr 1
    field_simp [hnC]
  rw [hexp_neg, hexp_pos]

/-- **Corollary 6 (circulant spectrum of `W(C_n)`)** (`arXiv:2012.09619`, Section 7): for `3 ≤ n`,
the eigenvalues of `W(C_n)` are `d exp(2π i j / n) + a exp(-2π i j / n)` for `j : Fin n`. -/
theorem cor_cycle_secondCRW_spec {n : ℕ} (hn : 3 ≤ n) (a d : ℂ) :
    (cycleWeightMatrix n a d).charpoly.roots =
      (Finset.univ : Finset (Fin n)).val.map fun j : Fin n ↦
        d * Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / n) +
          a * Complex.exp (-2 * Real.pi * Complex.I * (j : ℕ) / n) := by
  have hn0 : n ≠ 0 := by omega
  have hne : NeZero n := ⟨hn0⟩
  let ε : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hε : IsPrimitiveRoot ε n := Complex.isPrimitiveRoot_exp n hn0
  let ev : Fin n → ℂ := fun j ↦
    d * Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / n) +
      a * Complex.exp (-2 * Real.pi * Complex.I * (j : ℕ) / n)
  have hpoly : (cycleWeightMatrix n a d).charpoly =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (ev j)) := by
    apply Polynomial.funext
    intro z
    rw [Matrix.eval_charpoly, Polynomial.eval_prod]
    have hmat :
        Matrix.scalar (Fin n) z - cycleWeightMatrix n a d =
          Matrix.rowCirculant (Pi.single 0 z - cycleWeightRow n a d) := by
      rw [cycleWeightMatrix_eq_rowCirculant hn, Matrix.rowCirculant_sub]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Matrix.rowCirculant_apply]
      · simp [Matrix.rowCirculant_apply, sub_eq_zero, hij, eq_comm]
    rw [hmat, Matrix.det_rowCirculant_eq_prod_eval hε]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Matrix.circulantPoly_sub, Polynomial.eval_sub, eval_circulantPoly_cycleWeightRow hn a d j]
    have hsingle :
        (Matrix.circulantPoly (Pi.single 0 z : Fin n → ℂ)).eval (ε ^ (j : ℕ)) = z := by
      rw [Matrix.eval_circulantPoly, Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        simp [hk]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsingle]
    simp [ev]
  rw [hpoly]
  have hprod_eq :
      (∏ j : Fin n, (Polynomial.X - Polynomial.C (ev j))) =
        (((Finset.univ : Finset (Fin n)).val.map ev).map
          fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hprod_eq, Polynomial.roots_multiset_prod_X_sub_C]

/-- When `a = d = 1 / 2`, `W(C_n) = (1 / 2) • A(C_n)`. -/
theorem cycleWeightMatrix_unbiased (n : ℕ) :
    cycleWeightMatrix n (1 / 2 : ℂ) (1 / 2) =
      (1 / 2 : ℂ) • (SimpleGraph.cycleGraph n).adjMatrix ℂ := by
  ext u v
  have : NeZero n := ⟨u.pos.ne'⟩
  simp only [cycleWeightMatrix_apply, cycleArcWeight_apply, Matrix.smul_apply,
    SimpleGraph.adjMatrix_apply, smul_eq_mul]
  split_ifs <;> norm_num

private lemma half_exp_neg_add_half_exp_pos (θ : ℝ) :
    (1 / 2 : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) +
      (1 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) := by
  have h1 : -(θ : ℂ) * Complex.I = (-(θ : ℂ)) * Complex.I := by ring
  rw [h1, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Complex.ofReal_cos]
  ring

private lemma pair_sqrt_sq (μ : ℂ) :
    ({(μ + Complex.sqrt (μ ^ 2 - 4 * 0)) / 2,
      (μ - Complex.sqrt (μ ^ 2 - 4 * 0)) / 2} : Multiset ℂ) = ({μ, 0} : Multiset ℂ) := by
  have hsub : μ ^ 2 - 4 * 0 = μ ^ 2 := by ring
  rw [hsub]
  have hsq : Complex.sqrt (μ ^ 2) ^ 2 = μ ^ 2 := complex_sqrt_sq (μ ^ 2)
  have hor : Complex.sqrt (μ ^ 2) = μ ∨ Complex.sqrt (μ ^ 2) = -μ :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  rcases hor with h | h <;> rw [h]
  · have h1 : (μ + μ) / 2 = μ := by ring
    have h2 : (μ - μ) / 2 = 0 := by ring
    rw [h1, h2]
  · have h1 : (μ + -μ) / 2 = 0 := by ring
    have h2 : (μ - -μ) / 2 = μ := by ring
    rw [h1, h2, Multiset.pair_comm]

/-- **Corollary 7** (`arXiv:2012.09619`, Section 7): for `3 ≤ n` and unbiased parameters
`a = b = c = d = 1 / 2`, `W(C_n) = (1 / 2) A(C_n)` and the characteristic polynomial roots of `U`
are `cos(2π j / n)` (`j : Fin n`) together with `0` of multiplicity `n`. -/
theorem cor_cycle_secondCRW_unbiased_spec {n : ℕ} (hn : 3 ≤ n) :
    cycleWeightMatrix n (1 / 2 : ℂ) (1 / 2) =
      (1 / 2 : ℂ) • (SimpleGraph.cycleGraph n).adjMatrix ℂ ∧
    (cycleSecondCRWMatrix n (1 / 2 : ℂ) (1 / 2) (1 / 2) (1 / 2)).charpoly.roots =
      ((Finset.univ : Finset (Fin n)).val.map fun j : Fin n ↦
        (Real.cos (2 * Real.pi * (j : ℕ) / n) : ℂ)) + Multiset.replicate n 0 := by
  refine ⟨cycleWeightMatrix_unbiased n, ?_⟩
  rw [cor_cycle_secondCRW_charpoly_roots hn, cor_cycle_secondCRW_spec hn]
  have hΔ : (1 / 2 : ℂ) * (1 / 2) - (1 / 2) * (1 / 2) = 0 := by norm_num
  simp_rw [hΔ, pair_sqrt_sq]
  have hcos :
      ((Finset.univ : Finset (Fin n)).val.map fun j : Fin n ↦
          (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / n) +
            (1 / 2 : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (j : ℕ) / n)) =
        (Finset.univ : Finset (Fin n)).val.map fun j : Fin n ↦
          (Real.cos (2 * Real.pi * (j : ℕ) / n) : ℂ) := by
    refine Multiset.map_congr rfl fun j _ ↦ ?_
    have h1 : (-2 * Real.pi * Complex.I * (j : ℕ) / n : ℂ) =
        -((2 * Real.pi * ((j : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : (2 * Real.pi * Complex.I * (j : ℕ) / n : ℂ) =
        ((2 * Real.pi * ((j : ℕ) : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, add_comm, half_exp_neg_add_half_exp_pos]
  rw [hcos]
  set s := (Finset.univ : Finset (Fin n)).val.map fun j : Fin n ↦
    (Real.cos (2 * Real.pi * (j : ℕ) / n) : ℂ)
  have hbind : (s.bind fun μ : ℂ ↦ ({μ, 0} : Multiset ℂ)) = s + Multiset.replicate s.card 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.cons_bind, ih, Multiset.card_cons, Multiset.replicate_succ]
      have hpair : ({a, 0} : Multiset ℂ) = a ::ₘ (0 ::ₘ 0) := rfl
      rw [hpair, Multiset.cons_add, Multiset.cons_add, Multiset.zero_add,
        Multiset.cons_add, Multiset.add_cons]
  rw [hbind]
  simp [s]

end CycleSpectrum

/-! ### 4. Uniform Correlated Random Walk on `d`-Regular Graphs (Theorem 8 and Corollary 8) -/

section RegularUniformCRW

/-- Transition probability matrix `U` of the uniform correlated random walk on a graph `G` with
respect to `P = (1 / d) J_d`, where `U_{ef} = d⁻¹` if `t(e) = o(f)` and `0` otherwise. -/
def regularUniformCRWMatrix {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    (d : ℕ) (R : Type*) [Field R] : Matrix G.Dart G.Dart R :=
  Matrix.of fun e f ↦ if e.snd = f.fst then (d : R)⁻¹ else 0

/-- Definitional expansion of `regularUniformCRWMatrix`. -/
theorem regularUniformCRWMatrix_def {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    (d : ℕ) (R : Type*) [Field R] :
    regularUniformCRWMatrix G d R =
      Matrix.of fun e f ↦ if e.snd = f.fst then (d : R)⁻¹ else 0 := by
  rfl

/-- Entrywise evaluation of `regularUniformCRWMatrix`. -/
@[simp, grind =]
theorem regularUniformCRWMatrix_apply {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    (d : ℕ) (R : Type*) [Field R] (e f : G.Dart) :
    regularUniformCRWMatrix G d R e f = if e.snd = f.fst then (d : R)⁻¹ else 0 := by
  rfl

private def dartTargetMat {V : Type*} (G : SimpleGraph V) [DecidableEq V] (R : Type*)
    [Zero R] [One R] : Matrix G.Dart V R :=
  Matrix.of fun e v ↦ if e.snd = v then 1 else 0

private def vertexOriginMat {V : Type*} (G : SimpleGraph V) [DecidableEq V] (R : Type*)
    [Zero R] [One R] : Matrix V G.Dart R :=
  Matrix.of fun v f ↦ if f.fst = v then 1 else 0

private lemma dartTargetMat_mul_vertexOriginMat {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] (d : ℕ) (R : Type*) [Field R] :
    ((d : R)⁻¹ • dartTargetMat G R) * vertexOriginMat G R = regularUniformCRWMatrix G d R := by
  ext e f
  simp only [Matrix.smul_apply, Matrix.mul_apply, dartTargetMat, vertexOriginMat,
    Matrix.of_apply, regularUniformCRWMatrix_apply, smul_eq_mul]
  rw [Finset.sum_eq_single e.snd]
  · by_cases hef : e.snd = f.fst
    · simp [hef]
    · simp [hef, Ne.symm hef]
  · intro v _ hv
    have hne : ¬ (e.snd = v) := fun h ↦ hv h.symm
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma vertexOriginMat_mul_dartTargetMat {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (d : ℕ) (R : Type*) [Field R] :
    vertexOriginMat G R * ((d : R)⁻¹ • dartTargetMat G R) = (d : R)⁻¹ • G.adjMatrix R := by
  ext u v
  simp only [Matrix.smul_apply, Matrix.mul_apply, vertexOriginMat, dartTargetMat,
    Matrix.of_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
  by_cases hadj : G.Adj u v
  · simp only [hadj, ↓reduceIte, mul_one]
    let d₀ : G.Dart := ⟨(u, v), hadj⟩
    rw [Finset.sum_eq_single d₀]
    · simp [d₀]
    · intro e _ he
      have hnot : ¬ (e.fst = u ∧ e.snd = v) := by
        rintro ⟨hu, hv⟩
        exact he (SimpleGraph.Dart.ext _ _ (Prod.ext hu hv))
      by_cases h1 : e.fst = u <;> by_cases h2 : e.snd = v <;> simp_all
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [hadj, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hnot : ¬ (e.fst = u ∧ e.snd = v) := by
      rintro ⟨rfl, rfl⟩
      exact hadj e.adj
    by_cases h1 : e.fst = u <;> by_cases h2 : e.snd = v <;> simp_all

private lemma card_vert_le_twice_card_edges_of_regular {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    Fintype.card V ≤ 2 * G.edgeFinset.card := by
  have hsum : Fintype.card V * d = 2 * G.edgeFinset.card := by
    calc Fintype.card V * d = ∑ _v : V, d := by simp
      _ = ∑ v : V, G.degree v := Finset.sum_congr rfl fun v _ ↦ (hreg v).symm
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  calc Fintype.card V = Fintype.card V * 1 := (mul_one _).symm
    _ ≤ Fintype.card V * d := Nat.mul_le_mul_left _ hd
    _ = 2 * G.edgeFinset.card := hsum

private lemma charpoly_regularUniformCRWMatrix {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 1 ≤ d) (R : Type*) [Field R] :
    (regularUniformCRWMatrix G d R).charpoly =
      Polynomial.X ^ (2 * G.edgeFinset.card - Fintype.card V) *
        ((d : R)⁻¹ • G.adjMatrix R).charpoly := by
  have hcard_dart : Fintype.card G.Dart = 2 * G.edgeFinset.card :=
    G.dart_card_eq_twice_card_edges
  have hle : Fintype.card V ≤ Fintype.card G.Dart := by
    rw [hcard_dart]
    exact card_vert_le_twice_card_edges_of_regular G hreg hd
  rw [← dartTargetMat_mul_vertexOriginMat G d R,
    Matrix.charpoly_mul_comm_of_le _ _ hle,
    vertexOriginMat_mul_dartTargetMat G d R, hcard_dart]

/-- **Theorem 8** (`arXiv:2012.09619`, Section 7): for a finite `d`-regular simple graph `G`
(`1 ≤ d`) with `n` vertices and `m` edges, the transition matrix `U` of the uniform correlated
random walk satisfies `det (λ I_{2m} - U) = λ^{2m - n} det (λ I_n - (1 / d) A(G))`. -/
theorem thm_regular_uniformCRW_charpoly {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 1 ≤ d) {R : Type*} [Field R] (lam : R) :
    (lam • (1 : Matrix G.Dart G.Dart R) - regularUniformCRWMatrix G d R).det =
      lam ^ (2 * G.edgeFinset.card - Fintype.card V) *
        (lam • (1 : Matrix V V R) - (d : R)⁻¹ • G.adjMatrix R).det := by
  have hev := congrArg (Polynomial.eval lam) (charpoly_regularUniformCRWMatrix G hreg hd R)
  rw [Matrix.eval_charpoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Matrix.eval_charpoly] at hev
  have h1 : Matrix.scalar G.Dart lam - regularUniformCRWMatrix G d R =
      lam • (1 : Matrix G.Dart G.Dart R) - regularUniformCRWMatrix G d R := by
    ext e f
    by_cases hef : e = f <;> simp [hef]
  have h2 : Matrix.scalar V lam - (d : R)⁻¹ • G.adjMatrix R =
      lam • (1 : Matrix V V R) - (d : R)⁻¹ • G.adjMatrix R := by
    ext u v
    by_cases huv : u = v <;> simp [huv]
  rwa [h1, h2] at hev

/-- **Corollary 8 (eigenvalue multiset)** (`arXiv:2012.09619`, Section 7): for a finite
`d`-regular simple graph `G` (`1 ≤ d`) with `n` vertices and `m` edges, the complex characteristic
polynomial roots of `U` are `μ / d` for `μ ∈ Spec(A(G))` together with `0` of multiplicity
`2m - n`. -/
theorem cor_regular_uniformCRW_charpoly_roots {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 1 ≤ d) :
    (regularUniformCRWMatrix G d ℂ).charpoly.roots =
      ((G.adjMatrix ℂ).charpoly.roots.map fun μ ↦ μ / (d : ℂ)) +
        Multiset.replicate (2 * G.edgeFinset.card - Fintype.card V) 0 := by
  let A := G.adjMatrix ℂ
  let c : ℂ := (d : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hA_prod : A.charpoly = (A.charpoly.roots.map fun μ ↦ Polynomial.X - Polynomial.C μ).prod :=
    (splits_complex_charpoly A).eq_prod_roots_of_monic (Matrix.charpoly_monic A)
  have hA_card : A.charpoly.roots.card = Fintype.card V := card_roots_charpoly_complex A
  have hcA_poly :
      (c • A).charpoly =
        ((A.charpoly.roots.map fun μ ↦ μ / (d : ℂ)).map
          fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    apply Polynomial.funext
    intro z
    rw [Matrix.eval_charpoly, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    have hmat :
        Matrix.scalar V z - c • A = c • ((z * c⁻¹) • (1 : Matrix V V ℂ) - A) := by
      ext u v
      by_cases huv : u = v
      · subst huv
        simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.smul_apply, Matrix.one_apply,
          ↓reduceIte, smul_eq_mul, diagonal_apply_eq]
        field_simp [hc]
      · simp [huv]
    have hevA : ((z * c⁻¹) • (1 : Matrix V V ℂ) - A).det =
        (A.charpoly.roots.map fun μ ↦ z * c⁻¹ - μ).prod := by
      have hmat' : Matrix.scalar V (z * c⁻¹) - A = (z * c⁻¹) • (1 : Matrix V V ℂ) - A := by
        ext u v
        by_cases huv : u = v <;> simp [huv]
      rw [← hmat', ← Matrix.eval_charpoly, hA_prod, Polynomial.eval_multiset_prod, Multiset.map_map]
      simp
    rw [hmat, Matrix.det_smul, hevA, ← hA_card]
    have hconst : (A.charpoly.roots.map fun _ ↦ c).prod = c ^ A.charpoly.roots.card := by
      simp
    rw [← hconst, ← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun μ _ ↦ ?_
    simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, c,
      inv_inv]
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hdC]
  have hcA_roots :
      ((d : ℂ)⁻¹ • G.adjMatrix ℂ).charpoly.roots =
        (G.adjMatrix ℂ).charpoly.roots.map fun μ ↦ μ / (d : ℂ) := by
    change (c • A).charpoly.roots = A.charpoly.roots.map fun μ ↦ μ / (d : ℂ)
    rw [hcA_poly, Polynomial.roots_multiset_prod_X_sub_C]
  rw [charpoly_regularUniformCRWMatrix G hreg hd ℂ,
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)
      (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_X_pow, hcA_roots, Multiset.nsmul_singleton, add_comm]

/-- **Corollary 8 (spectrum membership)** (`arXiv:2012.09619`, Section 7): a complex number `lam`
belongs to the eigenvalue multiset of `regularUniformCRWMatrix G d ℂ` (`G.IsRegularOfDegree d`,
`1 ≤ d`) if and only if either `lam = μ / d` for an eigenvalue `μ` of `G.adjMatrix ℂ`, or
`Fintype.card V < 2 * G.edgeFinset.card` and `lam = 0`. -/
theorem cor_regular_uniformCRW_spec {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hd : 1 ≤ d) (lam : ℂ) :
    lam ∈ (regularUniformCRWMatrix G d ℂ).charpoly.roots ↔
      (∃ μ ∈ (G.adjMatrix ℂ).charpoly.roots, lam = μ / (d : ℂ)) ∨
        (Fintype.card V < 2 * G.edgeFinset.card ∧ lam = 0) := by
  rw [cor_regular_uniformCRW_charpoly_roots G hreg hd, Multiset.mem_add, Multiset.mem_map,
    Multiset.mem_replicate]
  constructor
  · rintro (⟨μ, hμ, rfl⟩ | ⟨hne, rfl⟩)
    · exact Or.inl ⟨μ, hμ, rfl⟩
    · exact Or.inr ⟨by omega, rfl⟩
  · rintro (⟨μ, hμ, rfl⟩ | ⟨hlt, rfl⟩)
    · exact Or.inl ⟨μ, hμ, rfl⟩
    · exact Or.inr ⟨by omega, rfl⟩

end RegularUniformCRW

end Papers.arxiv_2012_09619
