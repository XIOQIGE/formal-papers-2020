module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pavel Pudlák, "On matrices potentially useful for tree codes", arXiv:2012.03013 (v1),
https://arxiv.org/abs/2012.03013v1. Original paper copyright (c) 2020 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.InformationTheory.Coding.Matrix
public import Papers.arxiv_2012_03013.Patterns
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Block Matrices, Linear Tree Codes, and Normal Form

This module formalizes Section 2.2 (block matrices, flattening, pattern consistency, and totally
full rank block matrices), Section 2.3 (linear tree codes, rate, block relative weight, and
minimum relative distance), and the normal-form reduction of Section 4 of Pavel Pudlák,
*"On matrices potentially useful for tree codes"* (`arXiv:2012.03013v1`), on canonical `Matrix`
and `TauCeti.LinearCode` carriers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_03013.BlockMatrix`, `Papers.arxiv_2012_03013.flattenBlockMatrix`,
  `Papers.arxiv_2012_03013.flattenBlockMatrixFin`: `(a, b)`-block matrices of block dimensions
  `m × n` and their flattened `ma × nb` representations `M^♭`.
* `Papers.arxiv_2012_03013.IsBlockConsistentWith`,
  `Papers.arxiv_2012_03013.blockConsistentFinsetEquiv`: pattern consistency for block matrices
  and explicit bijection onto entries over `starPositions P × Fin a × Fin b`.
* `Papers.arxiv_2012_03013.IsBlockTriangularTotallyFullRank`,
  `Papers.arxiv_2012_03013.isBlockTriangularTotallyFullRank_iff_rank`,
  `Papers.arxiv_2012_03013.IsBlockTriangularTotallyFullRank.submatrix_diag`: triangular totally
  full rank block matrices and closure under principal diagonal block submatrices.
* `Papers.arxiv_2012_03013.blockColCode`,
  `Papers.arxiv_2012_03013.IsPrefixInjectiveBlockMatrix`,
  `Papers.arxiv_2012_03013.isPrefixInjectiveBlockMatrix_iff_diag`,
  `Papers.arxiv_2012_03013.IsLinearTreeCode`,
  `Papers.arxiv_2012_03013.IsNormalFormBlockMatrix`,
  `Papers.arxiv_2012_03013.exists_normalForm_of_isPrefixInjective`: column-generated linear tree
  codes, prefix-injectivity characterization via diagonal blocks, and reduction to normal form.
* `Papers.arxiv_2012_03013.blockFirstNonzero`, `Papers.arxiv_2012_03013.windowNonzeroBlocks`,
  `Papers.arxiv_2012_03013.blockRelWeight`, `Papers.arxiv_2012_03013.treeCodeRate`,
  `Papers.arxiv_2012_03013.treeCodeMinRelDist`: block relative weight, rate, minimum relative
  distance, attainment for nontrivial codes, and invariance under blockwise row permutations.

## Source correspondence

Compiled source `matrices.tex` (`arXiv:2012.03013v1`):
* Section 2.2 (`L76-L90`): block matrices, `M^♭`, pattern consistency, and totally full rank
  triangular block matrices.
* Section 2.3 (`L94-L105`): linear `(s, t)`-tree codes, rate, block relative weight, and minimum
  relative distance.
* Section 4 (`L208-L211`): diagonal full-rank criterion for tree codes and reduction to normal
  form (with `t × t` identity/zero blocks matching `L233, L246`).

## Formalization Notes

`IsNormalFormBlockMatrix` uses `t × t` identity and zero top blocks as in `matrices.tex`
(`L233, L246`) rather than `s × s` written at `L211`; see `Papers/arxiv_2012_03013/Errata.lean`.
-/

public section

namespace Papers.arxiv_2012_03013

open scoped Matrix

/-! ### Block matrices and flattening -/

/-- An `m × n` `(a, b)`-block matrix over `R`, i.e., an `m × n` matrix whose entries are
`a × b` matrices over `R`. -/
abbrev BlockMatrix (m n a b : ℕ) (R : Type*) : Type _ :=
  Matrix (Fin m) (Fin n) (Matrix (Fin a) (Fin b) R)

/-- The flattened `(Fin m × Fin a) × (Fin n × Fin b)` matrix `M^♭` obtained by forgetting the
block structure of an `m × n` `(a, b)`-block matrix `M`. -/
def flattenBlockMatrix {m n a b : ℕ} {R : Type*} (M : BlockMatrix m n a b R) :
    Matrix (Fin m × Fin a) (Fin n × Fin b) R :=
  Matrix.of fun p q ↦ M p.1 q.1 p.2 q.2

theorem flattenBlockMatrix_def {m n a b : ℕ} {R : Type*} (M : BlockMatrix m n a b R) :
    flattenBlockMatrix M = Matrix.of fun p q ↦ M p.1 q.1 p.2 q.2 :=
  (rfl)

@[simp]
theorem flattenBlockMatrix_apply {m n a b : ℕ} {R : Type*} (M : BlockMatrix m n a b R)
    (p : Fin m × Fin a) (q : Fin n × Fin b) :
    flattenBlockMatrix M p q = M p.1 q.1 p.2 q.2 :=
  (rfl)

theorem flattenBlockMatrix_submatrix {m n k l a b : ℕ} {R : Type*}
    (M : BlockMatrix m n a b R) (r : Fin k → Fin m) (c : Fin l → Fin n) :
    flattenBlockMatrix (M.submatrix r c) =
      (flattenBlockMatrix M).submatrix (Prod.map r id) (Prod.map c id) := by
  ext p q
  rfl

@[simp]
theorem flattenBlockMatrix_zero {m n a b : ℕ} {R : Type*} [Zero R] :
    flattenBlockMatrix (0 : BlockMatrix m n a b R) = 0 := by
  ext p q
  rfl

/-- The flattened `ma × nb` matrix `(M^♭).reindex finProdFinEquiv finProdFinEquiv` indexed by
`Fin (m * a)` and `Fin (n * b)`. -/
def flattenBlockMatrixFin {m n a b : ℕ} {R : Type*} (M : BlockMatrix m n a b R) :
    Matrix (Fin (m * a)) (Fin (n * b)) R :=
  (flattenBlockMatrix M).reindex finProdFinEquiv finProdFinEquiv

theorem flattenBlockMatrixFin_def {m n a b : ℕ} {R : Type*} (M : BlockMatrix m n a b R) :
    flattenBlockMatrixFin M = (flattenBlockMatrix M).reindex finProdFinEquiv finProdFinEquiv :=
  (rfl)

theorem flattenBlockMatrixFin_apply {m n a b : ℕ} {R : Type*} (M : BlockMatrix m n a b R)
    (i : Fin m) (r : Fin a) (j : Fin n) (c : Fin b) :
    flattenBlockMatrixFin M (finProdFinEquiv (i, r)) (finProdFinEquiv (j, c)) = M i j r c := by
  simp [flattenBlockMatrixFin_def]

@[simp]
theorem flattenBlockMatrixFin_rank {m n a b : ℕ} {R : Type*} [CommSemiring R]
    (M : BlockMatrix m n a b R) :
    (flattenBlockMatrixFin M).rank = (flattenBlockMatrix M).rank := by
  rw [flattenBlockMatrixFin_def, Matrix.rank_reindex]

private lemma injective_mulVec_reindex_iff {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix m₁ n₁ R) (em : m₁ ≃ m₂) (en : n₁ ≃ n₂) :
    Function.Injective (A.reindex em en).mulVec ↔ Function.Injective A.mulVec := by
  have hEq : ∀ x : n₂ → R, (A.reindex em en) *ᵥ x = (A *ᵥ (x ∘ en)) ∘ em.symm := by
    intro x
    ext i
    simp only [Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply,
      dotProduct]
    exact Fintype.sum_equiv en.symm _ _ fun j ↦ by simp
  constructor
  · intro hInj x y hxy
    have hx : (A.reindex em en) *ᵥ (x ∘ en.symm) = (A.reindex em en) *ᵥ (y ∘ en.symm) := by
      rw [hEq, hEq]
      have hx' : (x ∘ en.symm) ∘ en = x := by ext j; simp
      have hy' : (y ∘ en.symm) ∘ en = y := by ext j; simp
      rw [hx', hy', hxy]
    have hxy' := hInj hx
    ext j
    simpa using congrFun hxy' (en j)
  · intro hInj x y hxy
    rw [hEq, hEq] at hxy
    have hxy' : A *ᵥ (x ∘ en) = A *ᵥ (y ∘ en) := by
      ext i
      simpa using congrFun hxy (em i)
    have hcomp := hInj hxy'
    ext j
    simpa using congrFun hcomp (en.symm j)

theorem injective_mulVec_flattenBlockMatrixFin_iff {m n a b : ℕ} {R : Type*}
    [NonUnitalNonAssocSemiring R] (M : BlockMatrix m n a b R) :
    Function.Injective (flattenBlockMatrixFin M).mulVec ↔
      Function.Injective (flattenBlockMatrix M).mulVec := by
  rw [flattenBlockMatrixFin_def]
  exact injective_mulVec_reindex_iff (flattenBlockMatrix M) finProdFinEquiv finProdFinEquiv

/-- A block matrix `M` is consistent with a pattern `P` if every block at a `0` (`false`) entry
of `P` is the zero block. -/
def IsBlockConsistentWith {m n a b : ℕ} {R : Type*} [Zero R]
    (M : BlockMatrix m n a b R) (P : Pattern m n) : Prop :=
  ∀ i j, P i j = false → M i j = 0

theorem isBlockConsistentWith_def {m n a b : ℕ} {R : Type*} [Zero R]
    (M : BlockMatrix m n a b R) (P : Pattern m n) :
    IsBlockConsistentWith M P ↔ ∀ i j, P i j = false → M i j = 0 :=
  Iff.rfl

theorem isBlockConsistentWith_iff_isConsistentWith {m n a b : ℕ} {R : Type*} [Zero R]
    (M : BlockMatrix m n a b R) (P : Pattern m n) :
    IsBlockConsistentWith M P ↔ IsConsistentWith M P := by
  rw [isBlockConsistentWith_def, isConsistentWith_def]

theorem IsBlockConsistentWith.submatrix {m n k l a b : ℕ} {R : Type*} [Zero R]
    {M : BlockMatrix m n a b R} {P : Pattern m n} (hM : IsBlockConsistentWith M P)
    (r : Fin k → Fin m) (c : Fin l → Fin n) :
    IsBlockConsistentWith (M.submatrix r c) (P.submatrix r c) :=
  fun i j hij ↦ hM (r i) (c j) hij

/-- Bijection between block matrices over `S` consistent with pattern `P` and functions on
`starPositions P × Fin a × Fin b` taking values in `S`, provided `(0 : R) ∈ S`. -/
def blockConsistentFinsetEquiv {m n a b : ℕ} {R : Type*} [Zero R]
    (P : Pattern m n) (S : Finset R) (h0 : (0 : R) ∈ S) :
    {M : BlockMatrix m n a b R // (∀ i j r c, M i j r c ∈ S) ∧ IsBlockConsistentWith M P} ≃
      (starPositions P × Fin a × Fin b → S) where
  toFun M x := ⟨M.1 x.1.1.1 x.1.1.2 x.2.1 x.2.2, M.2.1 x.1.1.1 x.1.1.2 x.2.1 x.2.2⟩
  invFun f :=
    ⟨Matrix.of fun i j ↦
      if h : P i j = true then
        Matrix.of fun r c ↦
          (f (⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩, r, c)).1
      else 0,
      fun i j r c ↦ by
        dsimp only [Matrix.of_apply]
        split_ifs with h
        · exact (f (⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩, r, c)).2
        · simpa using h0,
      fun i j hij ↦ by
        dsimp only [Matrix.of_apply]
        split_ifs with h
        · exact absurd (hij.symm.trans h) Bool.false_ne_true
        · rfl⟩
  left_inv M := by
    ext i j r c
    dsimp only [Subtype.coe_mk, Matrix.of_apply]
    split_ifs with h
    · rfl
    · simp [M.2.2 i j (Bool.eq_false_iff.mpr h)]
  right_inv f := by
    ext x
    have hx : P x.1.1.1 x.1.1.2 = true := (Finset.mem_filter.mp x.1.2).2
    simp [hx]

/-- A lower-triangular `(a, b)`-block matrix `M` of block dimensions `n × n` over a field `F` is
totally full rank if it is consistent with `triangularPattern n` and every admissible block
submatrix `M[r | c]` has injective column-linear map `(M[r | c])^♭.mulVec`. -/
def IsBlockTriangularTotallyFullRank {n a b : ℕ} {F : Type*} [Field F]
    (M : BlockMatrix n n a b F) : Prop :=
  IsBlockConsistentWith M (triangularPattern n) ∧
    ∀ {k : ℕ} {r c : Fin k → Fin n}, StrictMono r → StrictMono c →
      IsAdmissible ((triangularPattern n).submatrix r c) →
      Function.Injective (flattenBlockMatrix (M.submatrix r c)).mulVec

theorem isBlockTriangularTotallyFullRank_def {n a b : ℕ} {F : Type*} [Field F]
    (M : BlockMatrix n n a b F) :
    IsBlockTriangularTotallyFullRank M ↔
      IsBlockConsistentWith M (triangularPattern n) ∧
        ∀ {k : ℕ} {r c : Fin k → Fin n}, StrictMono r → StrictMono c →
          IsAdmissible ((triangularPattern n).submatrix r c) →
          Function.Injective (flattenBlockMatrix (M.submatrix r c)).mulVec :=
  Iff.rfl

theorem IsBlockTriangularTotallyFullRank.isBlockConsistentWith {n a b : ℕ} {F : Type*} [Field F]
    {M : BlockMatrix n n a b F} (hM : IsBlockTriangularTotallyFullRank M) :
    IsBlockConsistentWith M (triangularPattern n) :=
  hM.1

theorem IsBlockTriangularTotallyFullRank.injective_mulVec_of_isAdmissible {n a b k : ℕ}
    {F : Type*} [Field F] {M : BlockMatrix n n a b F} (hM : IsBlockTriangularTotallyFullRank M)
    {r c : Fin k → Fin n} (hr : StrictMono r) (hc : StrictMono c)
    (hAdm : IsAdmissible ((triangularPattern n).submatrix r c)) :
    Function.Injective (flattenBlockMatrix (M.submatrix r c)).mulVec :=
  hM.2 hr hc hAdm

theorem isBlockTriangularTotallyFullRank_iff_rank {n a b : ℕ} {F : Type*} [Field F]
    (M : BlockMatrix n n a b F) :
    IsBlockTriangularTotallyFullRank M ↔
      IsBlockConsistentWith M (triangularPattern n) ∧
        ∀ {k : ℕ} {r c : Fin k → Fin n}, StrictMono r → StrictMono c →
          IsAdmissible ((triangularPattern n).submatrix r c) →
          (flattenBlockMatrix (M.submatrix r c)).rank = k * b := by
  simp only [isBlockTriangularTotallyFullRank_def, ← Matrix.rank_eq_card_iff_mulVec_injective,
    Fintype.card_prod, Fintype.card_fin]

private lemma triangularPattern_submatrix_self {n k : ℕ} {r : Fin k → Fin n}
    (hr : StrictMono r) :
    (triangularPattern n).submatrix r r = triangularPattern k := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, decide_eq_decide]
  exact ⟨fun h ↦ Fin.le_iff_val_le_val.mp (hr.le_iff_le.mp (Fin.le_iff_val_le_val.mpr h)),
    fun h ↦ Fin.le_iff_val_le_val.mp (hr.monotone (Fin.le_iff_val_le_val.mpr h))⟩

theorem IsBlockTriangularTotallyFullRank.submatrix_diag {n k a b : ℕ} {F : Type*} [Field F]
    {M : BlockMatrix n n a b F} (hM : IsBlockTriangularTotallyFullRank M)
    {r : Fin k → Fin n} (hr : StrictMono r) :
    IsBlockTriangularTotallyFullRank (M.submatrix r r) := by
  refine ⟨?_, fun {k'} {r' c'} hr' hc' hAdm ↦ ?_⟩
  · rw [← triangularPattern_submatrix_self hr]
    exact hM.1.submatrix r r
  · have hAdm' : IsAdmissible ((triangularPattern n).submatrix (r ∘ r') (r ∘ c')) := by
      rw [← Matrix.submatrix_submatrix, triangularPattern_submatrix_self hr]
      exact hAdm
    have hInj := hM.2 (hr.comp hr') (hr.comp hc') hAdm'
    simpa [Matrix.submatrix_submatrix] using hInj

/-! ### Linear tree codes, prefix-injectivity, and normal form -/

/-- The linear code over `F` of block length `n` and block size `s` generated by the columns of
the flattened matrix `N^♭`. -/
def blockColCode {n s t : ℕ} {F : Type*} [Field F] (N : BlockMatrix n n s t F) :
    TauCeti.LinearCode F (Fin n × Fin s) :=
  (flattenBlockMatrix N)ᵀ.generatedBy

theorem blockColCode_def {n s t : ℕ} {F : Type*} [Field F] (N : BlockMatrix n n s t F) :
    blockColCode N = (flattenBlockMatrix N)ᵀ.generatedBy :=
  (rfl)

@[simp]
theorem mem_blockColCode_iff {n s t : ℕ} {F : Type*} [Field F]
    {N : BlockMatrix n n s t F} {y : Fin n × Fin s → F} :
    y ∈ blockColCode N ↔ ∃ x : Fin n × Fin t → F, (flattenBlockMatrix N) *ᵥ x = y := by
  rw [blockColCode_def, Matrix.mem_generatedBy_iff]
  simp only [Matrix.vecMul_transpose]

theorem isGeneratorMatrix_blockColCode {n s t : ℕ} {F : Type*} [Field F]
    (N : BlockMatrix n n s t F) :
    (blockColCode N).IsGeneratorMatrix (flattenBlockMatrix N)ᵀ :=
  Matrix.isGeneratorMatrix_generatedBy (flattenBlockMatrix N)ᵀ

/-- Prefix-injectivity of an `(s, t)`-block matrix `N`: for every prefix `0..m`, if the first
`m + 1` output blocks of `N^♭ *ᵥ x` vanish, then the first `m + 1` input blocks of `x` vanish. -/
def IsPrefixInjectiveBlockMatrix {n s t : ℕ} {F : Type*} [Field F]
    (N : BlockMatrix n n s t F) : Prop :=
  ∀ (m : Fin n) (x : Fin n × Fin t → F),
    (∀ i : Fin n, i ≤ m → ∀ r : Fin s, ((flattenBlockMatrix N) *ᵥ x) (i, r) = 0) →
      ∀ j : Fin n, j ≤ m → ∀ c : Fin t, x (j, c) = 0

theorem isPrefixInjectiveBlockMatrix_def {n s t : ℕ} {F : Type*} [Field F]
    (N : BlockMatrix n n s t F) :
    IsPrefixInjectiveBlockMatrix N ↔
      ∀ (m : Fin n) (x : Fin n × Fin t → F),
        (∀ i : Fin n, i ≤ m → ∀ r : Fin s, ((flattenBlockMatrix N) *ᵥ x) (i, r) = 0) →
          ∀ j : Fin n, j ≤ m → ∀ c : Fin t, x (j, c) = 0 :=
  Iff.rfl

private lemma flattenBlockMatrix_mulVec_apply {m n a b : ℕ} {R : Type*} [Semiring R]
    (M : BlockMatrix m n a b R) (x : Fin n × Fin b → R) (i : Fin m) (r : Fin a) :
    ((flattenBlockMatrix M) *ᵥ x) (i, r) =
      ∑ j : Fin n, ((M i j) *ᵥ fun c ↦ x (j, c)) r := by
  simp only [Matrix.mulVec, dotProduct, flattenBlockMatrix_apply]
  rw [Fintype.sum_prod_type]

private lemma flattenBlockMatrix_mulVec_apply_of_triangular {n s t : ℕ} {R : Type*} [Semiring R]
    {N : BlockMatrix n n s t R} (hCons : IsBlockConsistentWith N (triangularPattern n))
    (x : Fin n × Fin t → R) (i : Fin n) (r : Fin s) :
    ((flattenBlockMatrix N) *ᵥ x) (i, r) =
      ((∑ j ∈ Finset.univ.filter (· < i), (N i j) *ᵥ fun c ↦ x (j, c)) +
        (N i i) *ᵥ fun c ↦ x (i, c)) r := by
  rw [flattenBlockMatrix_mulVec_apply]
  have hSplit :
      (∑ j : Fin n, ((N i j) *ᵥ fun c ↦ x (j, c)) r) =
        ∑ j ∈ Finset.univ.filter (· ≤ i), ((N i j) *ᵥ fun c ↦ x (j, c)) r := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ i)]
    have hZero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ j ≤ i),
        ((N i j) *ᵥ fun c ↦ x (j, c)) r = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hlt : i < j := lt_of_not_ge (Finset.mem_filter.mp hj).2
      have hPat : triangularPattern n i j = false := by simpa using hlt
      rw [hCons i j hPat, Matrix.zero_mulVec, Pi.zero_apply]
    rw [hZero, add_zero]
  rw [hSplit]
  have hIic : Finset.univ.filter (· ≤ i) =
      insert i (Finset.univ.filter (· < i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  rw [hIic, Finset.sum_insert (by simp)]
  simp only [Pi.add_apply, Finset.sum_apply, add_comm]

theorem isPrefixInjectiveBlockMatrix_iff_diag {n s t : ℕ} {F : Type*} [Field F]
    {N : BlockMatrix n n s t F} (hCons : IsBlockConsistentWith N (triangularPattern n)) :
    IsPrefixInjectiveBlockMatrix N ↔ ∀ i : Fin n, Function.Injective (N i i).mulVec := by
  constructor
  · intro hPref i v₁ v₂ hv
    let v : Fin t → F := v₁ - v₂
    have hv0 : (N i i) *ᵥ v = 0 := by
      simp [v, Matrix.mulVec_sub, hv]
    let x : Fin n × Fin t → F := fun p ↦ if p.1 = i then v p.2 else 0
    have hxZero : ∀ k : Fin n, k ≤ i → ∀ r : Fin s,
        ((flattenBlockMatrix N) *ᵥ x) (k, r) = 0 := by
      intro k hk r
      rw [flattenBlockMatrix_mulVec_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji
        rcases lt_or_eq_of_le hk with hki | rfl
        · have hPat : triangularPattern n k j = false := by simpa using hki
          rw [hCons k j hPat, Matrix.zero_mulVec, Pi.zero_apply]
        · have hvx : (fun c ↦ x (k, c)) = v := by ext c; simp [x]
          rw [hvx, hv0, Pi.zero_apply]
      · have hvx : (fun c ↦ x (j, c)) = 0 := by ext c; simp [x, hji]
        rw [hvx, Matrix.mulVec_zero, Pi.zero_apply]
    have hRes := hPref i x hxZero i le_rfl
    ext c
    have hc : x (i, c) = 0 := hRes c
    simp only [x, ↓reduceIte, v, Pi.sub_apply, sub_eq_zero] at hc
    exact hc
  · intro hDiag m x hxZero
    suffices hStrong : ∀ (k : ℕ) (hk : k < n), k ≤ m.1 → ∀ c : Fin t, x (⟨k, hk⟩, c) = 0 by
      intro j hj c
      exact hStrong j.1 j.2 hj c
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk hkm c
      let j : Fin n := ⟨k, hk⟩
      have hMul : (N j j) *ᵥ (fun d ↦ x (j, d)) = 0 := by
        ext r
        have hEq := hxZero j hkm r
        rw [flattenBlockMatrix_mulVec_apply_of_triangular hCons] at hEq
        have hPrev : (∑ l ∈ Finset.univ.filter (· < j),
            (N j l) *ᵥ fun d ↦ x (l, d)) r = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hlj : l.1 < k := (Finset.mem_filter.mp hl).2
          have hlm : l.1 ≤ m.1 := le_trans hlj.le hkm
          have hxl : (fun d ↦ x (l, d)) = 0 := by
            ext d
            exact ih l.1 hlj l.2 hlm d
          rw [hxl, Matrix.mulVec_zero, Pi.zero_apply]
        simpa [hPrev] using hEq
      have hInj := hDiag j (hMul.trans (Matrix.mulVec_zero (N j j)).symm)
      exact congrFun hInj c

theorem IsPrefixInjectiveBlockMatrix.injective_mulVec {n s t : ℕ} {F : Type*} [Field F]
    {N : BlockMatrix n n s t F} (hN : IsPrefixInjectiveBlockMatrix N) :
    Function.Injective (flattenBlockMatrix N).mulVec := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro x y _
    ext ⟨i, _⟩
    exact Fin.elim0 i
  · intro x y hxy
    let m : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hDiff : ∀ i : Fin n, i ≤ m → ∀ r : Fin s,
        ((flattenBlockMatrix N) *ᵥ (x - y)) (i, r) = 0 := by
      intro i _ r
      simp [Matrix.mulVec_sub, hxy]
    have hZero := hN m (x - y) hDiff
    ext ⟨j, c⟩
    have hj : j ≤ m := Nat.le_sub_one_of_lt j.isLt
    have hc : (x - y) (j, c) = 0 := hZero j hj c
    exact sub_eq_zero.mp hc

theorem finrank_blockColCode_of_isPrefixInjective {n s t : ℕ} {F : Type*} [Field F]
    {N : BlockMatrix n n s t F} (hN : IsPrefixInjectiveBlockMatrix N) :
    Module.finrank F (blockColCode N) = n * t := by
  rw [blockColCode_def, Matrix.finrank_generatedBy, Matrix.rank_transpose]
  have hRank := (Matrix.rank_eq_card_iff_mulVec_injective (flattenBlockMatrix N)).mpr
    hN.injective_mulVec
  simpa [Fintype.card_prod, Fintype.card_fin] using hRank

/-- A linear code `C` of block length `n` and block size `s` is a linear `(s, t)`-tree code if
it is generated by the columns of `N^♭` for some lower-triangular prefix-injective `(s, t)`-block
matrix `N`. -/
def IsLinearTreeCode (n s t : ℕ) {F : Type*} [Field F]
    (C : TauCeti.LinearCode F (Fin n × Fin s)) : Prop :=
  ∃ N : BlockMatrix n n s t F,
    IsBlockConsistentWith N (triangularPattern n) ∧
      IsPrefixInjectiveBlockMatrix N ∧
      blockColCode N = C

theorem isLinearTreeCode_def (n s t : ℕ) {F : Type*} [Field F]
    (C : TauCeti.LinearCode F (Fin n × Fin s)) :
    IsLinearTreeCode n s t C ↔
      ∃ N : BlockMatrix n n s t F,
        IsBlockConsistentWith N (triangularPattern n) ∧
          IsPrefixInjectiveBlockMatrix N ∧
          blockColCode N = C :=
  Iff.rfl

theorem IsLinearTreeCode.finrank_eq {n s t : ℕ} {F : Type*} [Field F]
    {C : TauCeti.LinearCode F (Fin n × Fin s)} (hC : IsLinearTreeCode n s t C) :
    Module.finrank F C = n * t := by
  obtain ⟨N, _, hPref, rfl⟩ := hC
  exact finrank_blockColCode_of_isPrefixInjective hPref

/-- Normal form for a lower-triangular `(s, t)`-block matrix (`t ≤ s`): each diagonal block starts
with the `t × t` identity matrix `1`, and each strictly lower-triangular block starts with the
`t × t` zero matrix `0`. -/
def IsNormalFormBlockMatrix {n s t : ℕ} {F : Type*} [Field F] (ht : t ≤ s)
    (N : BlockMatrix n n s t F) : Prop :=
  IsBlockConsistentWith N (triangularPattern n) ∧
    (∀ i : Fin n, (N i i).submatrix (Fin.castLE ht) id = 1) ∧
    (∀ i j : Fin n, j < i → (N i j).submatrix (Fin.castLE ht) id = 0)

theorem isNormalFormBlockMatrix_def {n s t : ℕ} {F : Type*} [Field F] (ht : t ≤ s)
    (N : BlockMatrix n n s t F) :
    IsNormalFormBlockMatrix ht N ↔
      IsBlockConsistentWith N (triangularPattern n) ∧
        (∀ i : Fin n, (N i i).submatrix (Fin.castLE ht) id = 1) ∧
        (∀ i j : Fin n, j < i → (N i j).submatrix (Fin.castLE ht) id = 0) :=
  Iff.rfl

theorem IsNormalFormBlockMatrix.isBlockConsistentWith {n s t : ℕ} {F : Type*} [Field F]
    {ht : t ≤ s} {N : BlockMatrix n n s t F} (hN : IsNormalFormBlockMatrix ht N) :
    IsBlockConsistentWith N (triangularPattern n) :=
  hN.1

theorem IsNormalFormBlockMatrix.topSubmatrix_diag {n s t : ℕ} {F : Type*} [Field F]
    {ht : t ≤ s} {N : BlockMatrix n n s t F} (hN : IsNormalFormBlockMatrix ht N) (i : Fin n) :
    (N i i).submatrix (Fin.castLE ht) id = 1 :=
  hN.2.1 i

theorem IsNormalFormBlockMatrix.topSubmatrix_offDiag {n s t : ℕ} {F : Type*} [Field F]
    {ht : t ≤ s} {N : BlockMatrix n n s t F} (hN : IsNormalFormBlockMatrix ht N)
    {i j : Fin n} (hij : i ≠ j) :
    (N i j).submatrix (Fin.castLE ht) id = 0 := by
  rcases lt_trichotomy j i with hji | rfl | hij'
  · exact hN.2.2 i j hji
  · exact absurd rfl hij
  · have hPat : triangularPattern n i j = false := by simpa using hij'
    rw [hN.1 i j hPat]
    ext r c
    rfl

theorem IsNormalFormBlockMatrix.isPrefixInjective {n s t : ℕ} {F : Type*} [Field F]
    {ht : t ≤ s} {N : BlockMatrix n n s t F} (hN : IsNormalFormBlockMatrix ht N) :
    IsPrefixInjectiveBlockMatrix N := by
  rw [isPrefixInjectiveBlockMatrix_iff_diag hN.1]
  intro i v₁ v₂ hv
  have hTop : ∀ (v : Fin t → F) (c : Fin t), ((N i i) *ᵥ v) (Fin.castLE ht c) = v c := by
    intro v c
    simp only [Matrix.mulVec, dotProduct]
    have hSum : ∑ j : Fin t, N i i (Fin.castLE ht c) j * v j =
        ∑ j : Fin t, (1 : Matrix (Fin t) (Fin t) F) c j * v j :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hij := congrFun (congrFun (hN.2.1 i) c) j
        simpa [Matrix.submatrix_apply] using congrArg (· * v j) hij
    rw [hSum]
    simp [Matrix.one_apply]
  ext c
  have hv' := congrFun hv (Fin.castLE ht c)
  rwa [hTop v₁ c, hTop v₂ c] at hv'

private lemma exists_perm_map_embedding {s t : ℕ} (ht : t ≤ s) (r : Fin t ↪ Fin s) :
    ∃ π : Equiv.Perm (Fin s), ∀ j : Fin t, π (r j) = Fin.castLE ht j := by
  classical
  let toImg (f : Fin t ↪ Fin s) : Fin t ≃ {x : Fin s // x ∈ Finset.univ.image f} :=
    Equiv.ofBijective
      (fun j ↦ ⟨f j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h), fun ⟨_, hy⟩ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨j, rfl⟩⟩
  let S₁ := Finset.univ.image r
  let S₂ := Finset.univ.image (Fin.castLEEmb ht)
  have hCardS₁ : S₁.card = t := by
    rw [Finset.card_image_of_injective _ r.injective, Finset.card_univ, Fintype.card_fin]
  have hCardS₂ : S₂.card = t := by
    rw [Finset.card_image_of_injective _ (Fin.castLEEmb ht).injective,
      Finset.card_univ, Fintype.card_fin]
  have hCardCompl : Fintype.card {x : Fin s // x ∉ S₁} = Fintype.card {y : Fin s // y ∉ S₂} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hCardS₁, hCardS₂]
  let π : Equiv.Perm (Fin s) :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans
      ((Equiv.sumCongr ((toImg r).symm.trans (toImg (Fin.castLEEmb ht)))
        (Fintype.equivOfCardEq hCardCompl)).trans (Equiv.sumCompl (· ∈ S₂)))
  refine ⟨π, fun j ↦ ?_⟩
  have hSymm : (Equiv.sumCompl (· ∈ S₁)).symm (r j) = Sum.inl (toImg r j) :=
    (Equiv.sumCompl (· ∈ S₁)).symm_apply_apply (Sum.inl (toImg r j))
  simp only [π, Equiv.trans_apply, hSymm, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.symm_apply_apply]
  rfl

private lemma exists_rowPerm_isUnit_top {s t : ℕ} {F : Type*} [Field F] (ht : t ≤ s)
    {A : Matrix (Fin s) (Fin t) F} (hA : Function.Injective A.mulVec) :
    ∃ π : Equiv.Perm (Fin s), IsUnit ((A.submatrix π.symm id).submatrix (Fin.castLE ht) id) := by
  have hRank : t ≤ A.rank := by
    rw [(Matrix.rank_eq_card_iff_mulVec_injective A).mpr hA, Fintype.card_fin]
  obtain ⟨r, c, hDet⟩ := (Matrix.le_rank_iff_exists_det_submatrix_ne_zero).mp hRank
  let cEquiv : Fin t ≃ Fin t :=
    Equiv.ofBijective c (Finite.injective_iff_bijective.mp c.injective)
  have hRankR : (A.submatrix r id).rank = Fintype.card (Fin t) := by
    have hEq : A.submatrix r c = (A.submatrix r id).submatrix (Equiv.refl _) cEquiv := by
      ext i j; rfl
    rw [← Matrix.rank_submatrix (A.submatrix r id) (Equiv.refl _) cEquiv, ← hEq]
    exact Matrix.rank_of_det_ne_zero hDet
  obtain ⟨π, hπ⟩ := exists_perm_map_embedding ht r
  refine ⟨π, Matrix.mulVec_injective_iff_isUnit.mp ?_⟩
  have hSubEq : (A.submatrix π.symm id).submatrix (Fin.castLE ht) id = A.submatrix r id := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq]
    rw [show π.symm (Fin.castLE ht i) = r i from π.symm_apply_eq.mpr (hπ i).symm]
  rw [hSubEq]
  exact (Matrix.rank_eq_card_iff_mulVec_injective _).mp hRankR

private lemma generatedBy_mul_of_isUnit {ρ ι : Type*} [Fintype ρ] [DecidableEq ρ]
    {F : Type*} [Field F] {U : Matrix ρ ρ F} (hU : IsUnit U) (G : Matrix ρ ι F) :
    (U * G).generatedBy = G.generatedBy := by
  ext x
  simp only [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a ᵥ* U, Matrix.vecMul_vecMul a U G⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨u, rfl⟩ := hU
    refine ⟨b ᵥ* ((u⁻¹ : (Matrix ρ ρ F)ˣ) : Matrix ρ ρ F), ?_⟩
    rw [← Matrix.vecMul_vecMul, Matrix.vecMul_vecMul b, u.inv_mul, Matrix.vecMul_one]

theorem exists_normalForm_of_isPrefixInjective {n s t : ℕ} {F : Type*} [Field F]
    (ht : t ≤ s) {N : BlockMatrix n n s t F}
    (hCons : IsBlockConsistentWith N (triangularPattern n))
    (hPref : IsPrefixInjectiveBlockMatrix N) :
    ∃ (π : Fin n → Equiv.Perm (Fin s)) (N' : BlockMatrix n n s t F),
      IsNormalFormBlockMatrix ht N' ∧
        blockColCode N' = (blockColCode N).map
          (LinearEquiv.funCongrLeft F F
            (Equiv.prodCongrRight fun i ↦ (π i).symm)).toLinearMap := by
  classical
  have hDiag := (isPrefixInjectiveBlockMatrix_iff_diag hCons).mp hPref
  choose π hπUnit using fun i : Fin n ↦ exists_rowPerm_isUnit_top ht (hDiag i)
  let NPerm : BlockMatrix n n s t F := Matrix.of fun i j ↦ (N i j).submatrix (π i).symm id
  have hNPermCons : IsBlockConsistentWith NPerm (triangularPattern n) := by
    intro i j hij; simp only [NPerm, Matrix.of_apply, hCons i j hij]; ext r c; rfl
  let T : BlockMatrix n n t t F := Matrix.of fun i j ↦ (NPerm i j).submatrix (Fin.castLE ht) id
  have hTCons : IsBlockConsistentWith T (triangularPattern n) := by
    intro i j hij; simp only [T, Matrix.of_apply, hNPermCons i j hij]; ext r c; rfl
  let M : Matrix (Fin n × Fin t) (Fin n × Fin t) F := flattenBlockMatrix T
  have hTPref : IsPrefixInjectiveBlockMatrix T :=
    (isPrefixInjectiveBlockMatrix_iff_diag hTCons).mpr fun i ↦
      Matrix.mulVec_injective_iff_isUnit.mpr (hπUnit i)
  have hMUnit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp hTPref.injective_mulVec
  let QFlat : Matrix (Fin n × Fin t) (Fin n × Fin t) F := M⁻¹
  have huMQ : M * QFlat = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hMUnit)
  let Q : BlockMatrix n n t t F := Matrix.of fun i j ↦ Matrix.of fun r c ↦ QFlat (i, r) (j, c)
  have hQCons : IsBlockConsistentWith Q (triangularPattern n) := by
    intro j k hjk
    have hjkLt : j < k := by simpa using hjk
    ext r c
    let x : Fin n × Fin t → F := fun p ↦ QFlat p (k, c)
    have hxZero : ∀ i : Fin n, i ≤ j → ∀ d : Fin t, (flattenBlockMatrix T *ᵥ x) (i, d) = 0 := by
      intro i hij d
      have hEq : (M *ᵥ x) (i, d) = (M * QFlat) (i, d) (k, c) := by
        simp [M, Matrix.mulVec, dotProduct, Matrix.mul_apply, x]
      rw [show flattenBlockMatrix T = M from rfl, hEq, huMQ,
        Matrix.one_apply_ne (fun h ↦ (lt_of_le_of_lt hij hjkLt).ne (congrArg Prod.fst h))]
    simpa [Q, x] using hTPref j x hxZero j le_rfl r
  let N' : BlockMatrix n n s t F := Matrix.of fun i j ↦ ∑ k : Fin n, NPerm i k * Q k j
  have hFlatN' : flattenBlockMatrix N' = flattenBlockMatrix NPerm * QFlat := by
    ext ⟨i, r⟩ ⟨j, c⟩
    simp only [flattenBlockMatrix_apply, N', Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
      Q]
    rw [Fintype.sum_prod_type]
  have hTopMul : ∀ (i j : Fin n) (r c : Fin t),
      ((N' i j).submatrix (Fin.castLE ht) id) r c = (M * QFlat) (i, r) (j, c) := by
    intro i j r c
    simp only [Matrix.submatrix_apply, id_eq, N', Matrix.of_apply, Matrix.sum_apply,
      Matrix.mul_apply, M, T, Q, flattenBlockMatrix_apply]
    rw [Fintype.sum_prod_type]
  have hN'Norm : IsNormalFormBlockMatrix ht N' := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      have hijLt : i < j := by simpa using hij
      simp only [N', Matrix.of_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases lt_or_ge i k with hik | hki
      · rw [hNPermCons i k (by simpa using hik), Matrix.zero_mul]
      · rw [hQCons k j (by simpa using lt_of_le_of_lt hki hijLt), Matrix.mul_zero]
    · intro i; ext r c; rw [hTopMul, huMQ]; simp [Matrix.one_apply]
    · intro i j hji; ext r c
      rw [hTopMul, huMQ, Matrix.one_apply_ne (fun h ↦ hji.ne' (congrArg Prod.fst h)),
        Matrix.zero_apply]
  refine ⟨π, N', hN'Norm, ?_⟩
  have hQUnit : IsUnit QFlat := (Matrix.isUnit_nonsing_inv_iff (A := M)).mpr hMUnit
  have hQTUnit : IsUnit QFlatᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hQUnit
  have hPermFlat : flattenBlockMatrix NPerm =
      (flattenBlockMatrix N).submatrix (Equiv.prodCongrRight fun i ↦ (π i).symm) id := by
    ext ⟨i, r⟩ ⟨j, c⟩; rfl
  have hPermCode : blockColCode NPerm = (blockColCode N).map
      (LinearEquiv.funCongrLeft F F (Equiv.prodCongrRight fun i ↦ (π i).symm)).toLinearMap := by
    rw [blockColCode_def, blockColCode_def, hPermFlat, Matrix.transpose_submatrix]
    exact Matrix.generatedBy_submatrix_equiv (flattenBlockMatrix N)ᵀ
      (Equiv.prodCongrRight fun i ↦ (π i).symm)
  rw [blockColCode_def, hFlatN', Matrix.transpose_mul, generatedBy_mul_of_isUnit hQTUnit,
    ← blockColCode_def, hPermCode]

/-! ### Rate, block relative weight, and minimum relative distance -/

/-- The index of the first nonzero block of a nonzero vector `v : Fin n × Fin s → F`. -/
noncomputable def blockFirstNonzero {n s : ℕ} {F : Type*} [Zero F]
    (v : Fin n × Fin s → F) (hv : v ≠ 0) : Fin n := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ ∃ r : Fin s, v (i, r) ≠ 0).min' (by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    apply hv
    ext ⟨i, r⟩
    by_contra hir
    have hi : i ∈ Finset.univ.filter fun i : Fin n ↦ ∃ r : Fin s, v (i, r) ≠ 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hir⟩
    rw [hEmpty] at hi
    exact Finset.notMem_empty i hi)

theorem blockFirstNonzero_exists_apply_ne_zero {n s : ℕ} {F : Type*} [Zero F]
    (v : Fin n × Fin s → F) (hv : v ≠ 0) :
    ∃ r : Fin s, v (blockFirstNonzero v hv, r) ≠ 0 := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter fun i : Fin n ↦ ∃ r : Fin s, v (i, r) ≠ 0) _)).2

theorem blockFirstNonzero_apply_lt_eq_zero {n s : ℕ} {F : Type*} [Zero F]
    (v : Fin n × Fin s → F) (hv : v ≠ 0) {i : Fin n} (hi : i < blockFirstNonzero v hv)
    (r : Fin s) :
    v (i, r) = 0 := by
  classical
  by_contra hir
  have hMem : i ∈ Finset.univ.filter fun i : Fin n ↦ ∃ r : Fin s, v (i, r) ≠ 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hir⟩
  exact absurd (Finset.min'_le _ i hMem) (not_le_of_gt hi)

theorem blockFirstNonzero_spec {n s : ℕ} {F : Type*} [Zero F]
    (v : Fin n × Fin s → F) (hv : v ≠ 0) :
    (∃ r : Fin s, v (blockFirstNonzero v hv, r) ≠ 0) ∧
      ∀ i : Fin n, i < blockFirstNonzero v hv → ∀ r : Fin s, v (i, r) = 0 :=
  ⟨blockFirstNonzero_exists_apply_ne_zero v hv,
    fun _ hi r ↦ blockFirstNonzero_apply_lt_eq_zero v hv hi r⟩

theorem blockFirstNonzero_le_of_ne_zero {n s : ℕ} {F : Type*} [Zero F]
    {v : Fin n × Fin s → F} (hv : v ≠ 0) {i : Fin n} {r : Fin s} (hir : v (i, r) ≠ 0) :
    blockFirstNonzero v hv ≤ i := by
  by_contra hlt
  exact hir (blockFirstNonzero_apply_lt_eq_zero v hv (lt_of_not_ge hlt) r)

theorem blockFirstNonzero_comp_prodCongrRight {n s : ℕ} {F : Type*} [Zero F]
    {v : Fin n × Fin s → F} (hv : v ≠ 0) (τ : Fin n → Equiv.Perm (Fin s))
    (hv' : v ∘ Equiv.prodCongrRight τ ≠ 0) :
    blockFirstNonzero (v ∘ Equiv.prodCongrRight τ) hv' = blockFirstNonzero v hv := by
  refine le_antisymm ?_ ?_
  · obtain ⟨r, hr⟩ := blockFirstNonzero_exists_apply_ne_zero v hv
    exact blockFirstNonzero_le_of_ne_zero hv' (i := blockFirstNonzero v hv)
      (r := (τ (blockFirstNonzero v hv)).symm r) (by simpa using hr)
  · obtain ⟨r, hr⟩ := blockFirstNonzero_exists_apply_ne_zero (v ∘ Equiv.prodCongrRight τ) hv'
    exact blockFirstNonzero_le_of_ne_zero hv
      (i := blockFirstNonzero (v ∘ Equiv.prodCongrRight τ) hv')
      (r := τ (blockFirstNonzero (v ∘ Equiv.prodCongrRight τ) hv') r)
      (by simpa using hr)

/-- The number of nonzero `s`-blocks of `v` in the window `[k, k + l]`. -/
noncomputable def windowNonzeroBlocks {n s : ℕ} {F : Type*} [Zero F]
    (v : Fin n × Fin s → F) (k l : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n)).filter fun i ↦
    k ≤ i.1 ∧ i.1 ≤ k + l ∧ ∃ r : Fin s, v (i, r) ≠ 0).card

theorem windowNonzeroBlocks_def {n s : ℕ} {F : Type*} [Zero F]
    (v : Fin n × Fin s → F) (k l : ℕ) :
    windowNonzeroBlocks v k l =
      Nat.card {i : Fin n // k ≤ i.1 ∧ i.1 ≤ k + l ∧ ∃ r : Fin s, v (i, r) ≠ 0} := by
  classical
  unfold windowNonzeroBlocks
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem windowNonzeroBlocks_eq_card_filter {n s : ℕ} {F : Type*} [Zero F]
    (v : Fin n × Fin s → F) (k l : ℕ) :
    windowNonzeroBlocks v k l =
      (@Finset.filter (Fin n)
        (fun i ↦ k ≤ i.1 ∧ i.1 ≤ k + l ∧ ∃ r : Fin s, v (i, r) ≠ 0)
        (Classical.decPred _) Finset.univ).card := by
  classical
  unfold windowNonzeroBlocks
  congr 1
  ext i
  simp

theorem windowNonzeroBlocks_le_succ {n s : ℕ} {F : Type*} [Zero F]
    (v : Fin n × Fin s → F) (k l : ℕ) :
    windowNonzeroBlocks v k l ≤ l + 1 := by
  classical
  have hCard : windowNonzeroBlocks v k l ≤ (Finset.Icc k (k + l)).card := by
    refine Finset.card_le_card_of_injOn Fin.val ?_ ?_
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨hik, hik', _⟩
      exact Finset.mem_Icc.mpr ⟨hik, hik'⟩
    · intro i₁ _ i₂ _ hEq
      exact Fin.ext hEq
  rw [Nat.card_Icc] at hCard
  omega

theorem windowNonzeroBlocks_le_n {n s : ℕ} {F : Type*} [Zero F]
    (v : Fin n × Fin s → F) (k l : ℕ) :
    windowNonzeroBlocks v k l ≤ n := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem pos_windowNonzeroBlocks_of_blockFirstNonzero {n s : ℕ} {F : Type*} [Zero F]
    (v : Fin n × Fin s → F) (hv : v ≠ 0) (l : ℕ) :
    1 ≤ windowNonzeroBlocks v (blockFirstNonzero v hv).1 l := by
  classical
  refine Finset.card_pos.mpr ⟨blockFirstNonzero v hv, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_rfl, Nat.le_add_right _ _,
      blockFirstNonzero_exists_apply_ne_zero v hv⟩⟩

theorem windowNonzeroBlocks_comp_prodCongrRight {n s : ℕ} {F : Type*} [Zero F]
    (v : Fin n × Fin s → F) (τ : Fin n → Equiv.Perm (Fin s)) (k l : ℕ) :
    windowNonzeroBlocks (v ∘ Equiv.prodCongrRight τ) k l = windowNonzeroBlocks v k l := by
  classical
  unfold windowNonzeroBlocks
  congr 1
  ext i
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Function.comp_apply, Equiv.prodCongrRight_apply]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨r, hr⟩ ↦ ⟨τ i r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨(τ i).symm r, by simpa using hr⟩⟩

private noncomputable def blockRelWeightSet {n s : ℕ} {F : Type*} [Zero F]
    (v : Fin n × Fin s → F) (hv : v ≠ 0) : Finset ℝ :=
  (Finset.range (n - (blockFirstNonzero v hv).1)).image fun l ↦
    (windowNonzeroBlocks v (blockFirstNonzero v hv).1 l : ℝ) / ((l + 1 : ℕ) : ℝ)

private lemma blockRelWeightSet_nonempty {n s : ℕ} {F : Type*} [Zero F]
    (v : Fin n × Fin s → F) (hv : v ≠ 0) :
    (blockRelWeightSet v hv).Nonempty :=
  (Finset.nonempty_range_iff.mpr
    (Nat.sub_pos_of_lt (blockFirstNonzero v hv).isLt).ne').image _

/-- The block relative weight of a vector `v : Fin n × Fin s → F`, defined for nonzero `v` as the
minimum over `0 ≤ l < n - k` (where `k` is the first nonzero block) of the fraction of nonzero
blocks in `[k, k + l]`, and `0` when `v = 0`. -/
noncomputable def blockRelWeight {n s : ℕ} {F : Type*} [Zero F] (v : Fin n × Fin s → F) : ℝ := by
  classical
  exact if hv : v ≠ 0 then
    (blockRelWeightSet v hv).min' (blockRelWeightSet_nonempty v hv)
  else
    0

@[simp]
theorem blockRelWeight_zero {n s : ℕ} {F : Type*} [Zero F] :
    blockRelWeight (0 : Fin n × Fin s → F) = 0 := by
  unfold blockRelWeight
  split_ifs with h
  · exact absurd rfl h
  · rfl

theorem blockRelWeight_of_ne_zero {n s : ℕ} {F : Type*} [Zero F]
    {v : Fin n × Fin s → F} (hv : v ≠ 0) :
    blockRelWeight v =
      ((Finset.range (n - (blockFirstNonzero v hv).1)).image fun l ↦
        (windowNonzeroBlocks v (blockFirstNonzero v hv).1 l : ℝ) / ((l + 1 : ℕ) : ℝ)).min'
        ((Finset.nonempty_range_iff.mpr
          (Nat.sub_pos_of_lt (blockFirstNonzero v hv).isLt).ne').image _) := by
  unfold blockRelWeight
  split_ifs
  rfl

theorem blockRelWeight_le {n s : ℕ} {F : Type*} [Zero F]
    {v : Fin n × Fin s → F} (hv : v ≠ 0) {l : ℕ} (hl : l < n - (blockFirstNonzero v hv).1) :
    blockRelWeight v ≤
      (windowNonzeroBlocks v (blockFirstNonzero v hv).1 l : ℝ) / ((l + 1 : ℕ) : ℝ) := by
  unfold blockRelWeight
  split_ifs
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hl))

theorem le_blockRelWeight_iff {n s : ℕ} {F : Type*} [Zero F]
    {v : Fin n × Fin s → F} (hv : v ≠ 0) {δ : ℝ} :
    δ ≤ blockRelWeight v ↔
      ∀ l : ℕ, l < n - (blockFirstNonzero v hv).1 →
        δ ≤ (windowNonzeroBlocks v (blockFirstNonzero v hv).1 l : ℝ) / ((l + 1 : ℕ) : ℝ) := by
  unfold blockRelWeight
  split_ifs
  rw [Finset.le_min'_iff]
  simp only [blockRelWeightSet, Finset.mem_image, Finset.mem_range, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

theorem lt_blockRelWeight_iff {n s : ℕ} {F : Type*} [Zero F]
    {v : Fin n × Fin s → F} (hv : v ≠ 0) {δ : ℝ} :
    δ < blockRelWeight v ↔
      ∀ l : ℕ, l < n - (blockFirstNonzero v hv).1 →
        δ < (windowNonzeroBlocks v (blockFirstNonzero v hv).1 l : ℝ) / ((l + 1 : ℕ) : ℝ) := by
  unfold blockRelWeight
  split_ifs
  rw [Finset.lt_min'_iff]
  simp only [blockRelWeightSet, Finset.mem_image, Finset.mem_range, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

theorem exists_eq_blockRelWeight {n s : ℕ} {F : Type*} [Zero F]
    {v : Fin n × Fin s → F} (hv : v ≠ 0) :
    ∃ l : ℕ, l < n - (blockFirstNonzero v hv).1 ∧
      blockRelWeight v =
        (windowNonzeroBlocks v (blockFirstNonzero v hv).1 l : ℝ) / ((l + 1 : ℕ) : ℝ) := by
  unfold blockRelWeight
  split_ifs
  have hMem := Finset.min'_mem (blockRelWeightSet v hv) (blockRelWeightSet_nonempty v hv)
  simp only [blockRelWeightSet, Finset.mem_image, Finset.mem_range] at hMem
  obtain ⟨l, hl, hEq⟩ := hMem
  exact ⟨l, hl, hEq.symm⟩

theorem blockRelWeight_nonneg {n s : ℕ} {F : Type*} [Zero F] (v : Fin n × Fin s → F) :
    0 ≤ blockRelWeight v := by
  by_cases hv : v ≠ 0
  · rw [le_blockRelWeight_iff hv]
    intro l _
    positivity
  · simp [not_not.mp hv]

theorem blockRelWeight_pos {n s : ℕ} {F : Type*} [Zero F]
    {v : Fin n × Fin s → F} (hv : v ≠ 0) :
    0 < blockRelWeight v := by
  rw [lt_blockRelWeight_iff hv]
  intro l _
  have hPos : 0 < windowNonzeroBlocks v (blockFirstNonzero v hv).1 l :=
    pos_windowNonzeroBlocks_of_blockFirstNonzero v hv l
  positivity

theorem blockRelWeight_le_one {n s : ℕ} {F : Type*} [Zero F] (v : Fin n × Fin s → F) :
    blockRelWeight v ≤ 1 := by
  by_cases hv : v ≠ 0
  · have h0 : 0 < n - (blockFirstNonzero v hv).1 :=
      Nat.sub_pos_of_lt (blockFirstNonzero v hv).isLt
    have hLe := blockRelWeight_le hv h0
    have hW : windowNonzeroBlocks v (blockFirstNonzero v hv).1 0 ≤ 1 :=
      windowNonzeroBlocks_le_succ v (blockFirstNonzero v hv).1 0
    have hW' : (windowNonzeroBlocks v (blockFirstNonzero v hv).1 0 : ℝ) / ((0 + 1 : ℕ) : ℝ) ≤ 1 :=
      by simpa using (Nat.cast_le (α := ℝ).mpr hW)
    exact hLe.trans hW'
  · simp [not_not.mp hv]

theorem blockRelWeight_comp_prodCongrRight {n s : ℕ} {F : Type*} [Zero F]
    (v : Fin n × Fin s → F) (τ : Fin n → Equiv.Perm (Fin s)) :
    blockRelWeight (v ∘ Equiv.prodCongrRight τ) = blockRelWeight v := by
  by_cases hv : v ≠ 0
  · have hv' : v ∘ Equiv.prodCongrRight τ ≠ 0 := by
      intro h0
      apply hv
      ext p
      have h := congrFun h0 (p.1, (τ p.1).symm p.2)
      simpa using h
    rw [blockRelWeight_of_ne_zero hv, blockRelWeight_of_ne_zero hv']
    congr 1
    simp only [blockFirstNonzero_comp_prodCongrRight hv τ hv',
      windowNonzeroBlocks_comp_prodCongrRight]
  · have hv0 : v = 0 := not_not.mp hv
    rw [hv0]
    have hComp0 : (0 : Fin n × Fin s → F) ∘ Equiv.prodCongrRight τ = 0 := rfl
    rw [hComp0, blockRelWeight_zero]

theorem blockRelWeight_funCongrLeft_prodCongrRight {n s : ℕ} {F : Type*} [Semiring F]
    (v : Fin n × Fin s → F) (τ : Fin n → Equiv.Perm (Fin s)) :
    blockRelWeight (LinearEquiv.funCongrLeft F F (Equiv.prodCongrRight τ) v) =
      blockRelWeight v :=
  blockRelWeight_comp_prodCongrRight v τ

/-- The rate `dim C / (n * s)` of a linear code `C` of block length `n` and block size `s`. -/
noncomputable def treeCodeRate {n s : ℕ} {F : Type*} [Field F]
    (C : TauCeti.LinearCode F (Fin n × Fin s)) : ℝ :=
  (Module.finrank F C : ℝ) / ((n * s : ℕ) : ℝ)

theorem treeCodeRate_def {n s : ℕ} {F : Type*} [Field F]
    (C : TauCeti.LinearCode F (Fin n × Fin s)) :
    treeCodeRate C = (Module.finrank F C : ℝ) / ((n * s : ℕ) : ℝ) :=
  (rfl)

/-- Any linear `(s, t)`-tree code of block length `n ≥ 1` has rate `t / s`. -/
theorem treeCodeRate_eq_of_isLinearTreeCode {n s t : ℕ} {F : Type*} [Field F]
    (hn : 1 ≤ n) {C : TauCeti.LinearCode F (Fin n × Fin s)}
    (hC : IsLinearTreeCode n s t C) :
    treeCodeRate C = (t : ℝ) / (s : ℝ) := by
  rw [treeCodeRate_def, hC.finrank_eq]
  push_cast
  have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_div_mul_left (t : ℝ) (s : ℝ) hnNe

theorem treeCodeRate_map_prodCongrRight {n s : ℕ} {F : Type*} [Field F]
    (C : TauCeti.LinearCode F (Fin n × Fin s)) (τ : Fin n → Equiv.Perm (Fin s)) :
    treeCodeRate (C.map (LinearEquiv.funCongrLeft F F (Equiv.prodCongrRight τ)).toLinearMap) =
      treeCodeRate C := by
  simp only [treeCodeRate_def, LinearEquiv.finrank_map_eq]

/-- The minimum block relative distance of a linear code `C` of block length `n` and block size
`s`, defined as the infimum of `blockRelWeight v` over all nonzero codewords `v ∈ C`. -/
noncomputable def treeCodeMinRelDist {n s : ℕ} {F : Type*} [Field F]
    (C : TauCeti.LinearCode F (Fin n × Fin s)) : ℝ :=
  sInf {δ : ℝ | ∃ v ∈ C, v ≠ 0 ∧ blockRelWeight v = δ}

theorem treeCodeMinRelDist_def {n s : ℕ} {F : Type*} [Field F]
    (C : TauCeti.LinearCode F (Fin n × Fin s)) :
    treeCodeMinRelDist C = sInf {δ : ℝ | ∃ v ∈ C, v ≠ 0 ∧ blockRelWeight v = δ} :=
  (rfl)

@[simp]
theorem treeCodeMinRelDist_bot {n s : ℕ} {F : Type*} [Field F] :
    treeCodeMinRelDist (⊥ : TauCeti.LinearCode F (Fin n × Fin s)) = 0 := by
  rw [treeCodeMinRelDist_def]
  have hEmpty : {δ : ℝ | ∃ v ∈ (⊥ : TauCeti.LinearCode F (Fin n × Fin s)),
      v ≠ 0 ∧ blockRelWeight v = δ} = ∅ := by
    ext δ
    simp
  rw [hEmpty, Real.sInf_empty]

private lemma bddBelow_blockRelWeightSet {n s : ℕ} {F : Type*} [Field F]
    (C : TauCeti.LinearCode F (Fin n × Fin s)) :
    BddBelow {δ : ℝ | ∃ v ∈ C, v ≠ 0 ∧ blockRelWeight v = δ} :=
  ⟨0, by rintro _ ⟨v, _, _, rfl⟩; exact blockRelWeight_nonneg v⟩

private lemma finite_blockRelWeightSet {n s : ℕ} {F : Type*} [Field F]
    (C : TauCeti.LinearCode F (Fin n × Fin s)) :
    {δ : ℝ | ∃ v ∈ C, v ≠ 0 ∧ blockRelWeight v = δ}.Finite := by
  let ambient : Finset ℝ :=
    ((Finset.range (n + 1)) ×ˢ (Finset.Icc 1 n)).image fun ab ↦ (ab.1 : ℝ) / (ab.2 : ℝ)
  refine ambient.finite_toSet.subset ?_
  rintro δ ⟨v, _, hv, rfl⟩
  obtain ⟨l, _, hEq⟩ := exists_eq_blockRelWeight hv
  rw [hEq]
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(windowNonzeroBlocks v _ l, l + 1), ?_, rfl⟩)
  refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
  · exact Nat.lt_succ_of_le (windowNonzeroBlocks_le_n v _ l)
  · omega
  · have hlt := (blockFirstNonzero v hv).isLt
    omega

theorem exists_blockRelWeight_eq_treeCodeMinRelDist {n s : ℕ} {F : Type*} [Field F]
    {C : TauCeti.LinearCode F (Fin n × Fin s)} (hC : C ≠ ⊥) :
    ∃ v ∈ C, v ≠ 0 ∧ blockRelWeight v = treeCodeMinRelDist C := by
  have hNe : ∃ v ∈ C, v ≠ 0 := by
    by_contra hAll
    push Not at hAll
    exact hC (le_antisymm (fun v hv ↦ by simp [hAll v hv]) bot_le)
  obtain ⟨v₀, hv₀C, hv₀⟩ := hNe
  let S : Set ℝ := {δ : ℝ | ∃ v ∈ C, v ≠ 0 ∧ blockRelWeight v = δ}
  have hSNe : S.Nonempty := ⟨blockRelWeight v₀, v₀, hv₀C, hv₀, rfl⟩
  have hSFin : S.Finite := finite_blockRelWeightSet C
  let FSet : Finset ℝ := hSFin.toFinset
  have hFNe : FSet.Nonempty := by simpa [FSet] using hSNe
  have hMinEq : (FSet.min' hFNe) = sInf S := by
    refine le_antisymm ?_ ?_
    · exact le_csInf hSNe fun x hx ↦ Finset.min'_le FSet x (hSFin.mem_toFinset.mpr hx)
    · exact csInf_le (bddBelow_blockRelWeightSet C)
        (hSFin.mem_toFinset.mp (Finset.min'_mem _ hFNe))
  have hMem : sInf S ∈ S := by
    rw [← hMinEq]
    exact hSFin.mem_toFinset.mp (Finset.min'_mem FSet hFNe)
  simpa [S, treeCodeMinRelDist_def] using hMem

theorem treeCodeMinRelDist_le {n s : ℕ} {F : Type*} [Field F]
    {C : TauCeti.LinearCode F (Fin n × Fin s)} {v : Fin n × Fin s → F}
    (hvC : v ∈ C) (hv : v ≠ 0) :
    treeCodeMinRelDist C ≤ blockRelWeight v :=
  csInf_le (bddBelow_blockRelWeightSet C) ⟨v, hvC, hv, rfl⟩

theorem le_treeCodeMinRelDist_iff {n s : ℕ} {F : Type*} [Field F]
    {C : TauCeti.LinearCode F (Fin n × Fin s)} (hC : C ≠ ⊥) {δ : ℝ} :
    δ ≤ treeCodeMinRelDist C ↔ ∀ v ∈ C, v ≠ 0 → δ ≤ blockRelWeight v := by
  constructor
  · intro h v hvC hv
    exact h.trans (treeCodeMinRelDist_le hvC hv)
  · intro h
    obtain ⟨v₀, hv₀C, hv₀, hEq⟩ := exists_blockRelWeight_eq_treeCodeMinRelDist hC
    rw [← hEq]
    exact h v₀ hv₀C hv₀

theorem lt_treeCodeMinRelDist_iff {n s : ℕ} {F : Type*} [Field F]
    {C : TauCeti.LinearCode F (Fin n × Fin s)} (hC : C ≠ ⊥) {δ : ℝ} :
    δ < treeCodeMinRelDist C ↔ ∀ v ∈ C, v ≠ 0 → δ < blockRelWeight v := by
  constructor
  · intro h v hvC hv
    exact lt_of_lt_of_le h (treeCodeMinRelDist_le hvC hv)
  · intro h
    obtain ⟨v₀, hv₀C, hv₀, hEq⟩ := exists_blockRelWeight_eq_treeCodeMinRelDist hC
    rw [← hEq]
    exact h v₀ hv₀C hv₀

theorem treeCodeMinRelDist_nonneg {n s : ℕ} {F : Type*} [Field F]
    (C : TauCeti.LinearCode F (Fin n × Fin s)) :
    0 ≤ treeCodeMinRelDist C := by
  by_cases hC : C = ⊥
  · subst hC
    simp
  · rw [le_treeCodeMinRelDist_iff hC]
    intro v _ _
    exact blockRelWeight_nonneg v

theorem treeCodeMinRelDist_pos {n s : ℕ} {F : Type*} [Field F]
    {C : TauCeti.LinearCode F (Fin n × Fin s)} (hC : C ≠ ⊥) :
    0 < treeCodeMinRelDist C := by
  rw [lt_treeCodeMinRelDist_iff hC]
  intro v _ hv
  exact blockRelWeight_pos hv

theorem treeCodeMinRelDist_le_one {n s : ℕ} {F : Type*} [Field F]
    (C : TauCeti.LinearCode F (Fin n × Fin s)) :
    treeCodeMinRelDist C ≤ 1 := by
  by_cases hC : C = ⊥
  · subst hC
    simp
  · obtain ⟨v, hvC, hv, hEq⟩ := exists_blockRelWeight_eq_treeCodeMinRelDist hC
    rw [← hEq]
    exact blockRelWeight_le_one v

theorem treeCodeMinRelDist_map_prodCongrRight {n s : ℕ} {F : Type*} [Field F]
    (C : TauCeti.LinearCode F (Fin n × Fin s)) (τ : Fin n → Equiv.Perm (Fin s)) :
    treeCodeMinRelDist
        (C.map (LinearEquiv.funCongrLeft F F (Equiv.prodCongrRight τ)).toLinearMap) =
      treeCodeMinRelDist C := by
  let e := LinearEquiv.funCongrLeft F F (Equiv.prodCongrRight τ)
  rw [treeCodeMinRelDist_def, treeCodeMinRelDist_def]
  congr 1
  ext δ
  constructor
  · rintro ⟨w, hw, hwnz, rfl⟩
    rw [Submodule.mem_map] at hw
    obtain ⟨v, hvC, rfl⟩ := hw
    refine ⟨v, hvC, fun hv0 ↦ hwnz (by simp [hv0]), ?_⟩
    exact (blockRelWeight_funCongrLeft_prodCongrRight v τ).symm
  · rintro ⟨v, hvC, hvnz, rfl⟩
    refine ⟨e v, Submodule.mem_map_of_mem hvC, fun hev0 ↦ hvnz (e.map_eq_zero_iff.mp hev0), ?_⟩
    exact blockRelWeight_funCongrLeft_prodCongrRight v τ

end Papers.arxiv_2012_03013
