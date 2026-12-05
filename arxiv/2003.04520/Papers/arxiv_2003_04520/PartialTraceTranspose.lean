module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, "Extensions of some matrix
   inequalities related to trace and partial traces", arXiv:2003.04520,
   https://arxiv.org/abs/2003.04520v2, DOI: https://doi.org/10.1016/j.laa.2022.01.006. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Partial Traces, Block Swap, Partial Transpose, and Positive Partial Transpose

Formalization of Section 1 of Yongtao Li, *Extensions of some matrix inequalities related to trace
and partial traces* (`arXiv:2003.04520v2`, `main.tex`,
lines 126–278), covering block partitioning, block-swap unitary equivalence, Hilbert–Schmidt
adjoint identities for partial traces, block-sum and block-trace formulas, partial transpose, the
positive partial transpose (PPT) property, and the bipartite counterexamples and positive witnesses.

## Main declarations

* `Papers.arxiv_2003_04520.blockMatrix`, `Papers.arxiv_2003_04520.blockSwap`: block extraction
  `H.submatrix (i, ·) (j, ·)` and coordinate swap `H.submatrix (Equiv.prodComm _ _)
  (Equiv.prodComm _ _)`, with unitary equivalence `blockSwap_eq_unitary_conj`,
  `blockSwap_eq_unitaryGroup_conj`, `det_blockSwap`, `posSemidef_blockSwap`, `trace_blockSwap`,
  `partialTraceLeft_eq_partialTraceRight_blockSwap`, and
  `partialTraceRight_eq_partialTraceLeft_blockSwap`.
* `Papers.arxiv_2003_04520.trace_conjTranspose_one_kronecker_mul`,
  `Papers.arxiv_2003_04520.trace_conjTranspose_kronecker_one_mul`,
  `Papers.arxiv_2003_04520.eq_partialTraceLeft_of_forall_trace_conjTranspose_one_kronecker_mul`,
  `Papers.arxiv_2003_04520.eq_partialTraceRight_of_forall_trace_conjTranspose_kronecker_one_mul`:
  Hilbert–Schmidt adjoint characterization of `tr₁` and `tr₂`.
* `Papers.arxiv_2003_04520.partialTraceLeft_eq_sum_blockMatrix`,
  `Papers.arxiv_2003_04520.partialTraceRight_apply_eq_trace_blockMatrix`: block-sum and
  block-trace formulas.
* `Papers.arxiv_2003_04520.partialTranspose`: `(partialTranspose A) (i, l) (j, m) = A (j, l)
  (i, m)` and its algebraic, Hermitian, trace, partial-trace, Kronecker, and block-swap identities.
* `Papers.arxiv_2003_04520.IsPPT`: `A.PosSemidef ∧ (partialTranspose A).PosSemidef`, with
  `isPPT_one`, `isPPT_kronecker`, `isPPT_partialTranspose`, and `isPPT_blockSwap`.
* `Papers.arxiv_2003_04520.pptCounterexample`, `pptCounterexample_charpoly`,
  `pptCounterexample_partialTranspose_charpoly`, `pptCounterexampleAlt`, `pptWitness`,
  `isPPT_pptWitness`: PSD-but-not-PPT counterexamples, characteristic polynomials, and concrete
  non-diagonal `Fin 2 × Fin 2` PPT witnesses.

## Source correspondence

Corresponds to `main.tex`, Section 1 (,
lines 126–278):
*  (lines 162–168): `trace_conjTranspose_one_kronecker_mul`,
  `trace_conjTranspose_kronecker_one_mul`,
  `eq_partialTraceLeft_of_forall_trace_conjTranspose_one_kronecker_mul`,
  `eq_partialTraceRight_of_forall_trace_conjTranspose_kronecker_one_mul`.
*  (lines 176–182): `partialTraceLeft_eq_sum_blockMatrix`,
  `partialTraceRight_apply_eq_trace_blockMatrix`.
* Partial transpose & block swap (lines 191–211, cf. lines 598–614): `blockMatrix`, `blockSwap`,
  `blockSwap_eq_unitary_conj`, `det_blockSwap`, `posSemidef_blockSwap`, `trace_blockSwap`,
  `partialTraceLeft_eq_partialTraceRight_blockSwap`,
  `partialTraceRight_eq_partialTraceLeft_blockSwap`, `partialTranspose`,
  `trace_partialTranspose`, `partialTraceLeft_partialTranspose`,
  `partialTraceRight_partialTranspose`, `partialTranspose_blockSwap`.
*  & PPT definition (lines 212–245): `IsPPT`, `isPPT_one`, `isPPT_kronecker`,
  `pptCounterexample`, `posSemidef_pptCounterexample`, `not_isPPT_pptCounterexample`,
  `pptCounterexample_charpoly`, `pptCounterexample_partialTranspose_charpoly`,
  `pptCounterexample_charpoly_ne`, `pptCounterexampleAlt`, `posSemidef_pptCounterexampleAlt`,
  `not_isPPT_pptCounterexampleAlt`, `pptWitness`, `isPPT_pptWitness`,
  `exists_nonDiag_isPPT_kronecker_complex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2003_04520

open Matrix
open scoped ComplexOrder Kronecker Polynomial

/-! ### 1. Block extraction and block swap -/

section BlockMatrix

variable {R m n p q : Type*}

/-- The `(i, j)`-block `H.submatrix (i, ·) (j, ·)` of a matrix `H` indexed by product types. -/
@[expose]
def blockMatrix (H : Matrix (m × p) (n × q) R) (i : m) (j : n) : Matrix p q R :=
  H.submatrix (i, ·) (j, ·)

/-- Definitional expansion of `blockMatrix`. -/
theorem blockMatrix_def (H : Matrix (m × p) (n × q) R) (i : m) (j : n) :
    blockMatrix H i j = H.submatrix (i, ·) (j, ·) := rfl

@[simp, grind =]
theorem blockMatrix_apply (H : Matrix (m × p) (n × q) R) (i : m) (j : n) (a : p) (b : q) :
    blockMatrix H i j a b = H (i, a) (j, b) := rfl

@[simp] theorem blockMatrix_zero [Zero R] (i : m) (j : n) :
    blockMatrix (0 : Matrix (m × p) (n × q) R) i j = 0 := rfl
@[simp] theorem blockMatrix_add [Add R] (A B : Matrix (m × p) (n × q) R) (i : m) (j : n) :
    blockMatrix (A + B) i j = blockMatrix A i j + blockMatrix B i j := rfl
@[simp] theorem blockMatrix_sub [Sub R] (A B : Matrix (m × p) (n × q) R) (i : m) (j : n) :
    blockMatrix (A - B) i j = blockMatrix A i j - blockMatrix B i j := rfl
@[simp] theorem blockMatrix_neg [Neg R] (A : Matrix (m × p) (n × q) R) (i : m) (j : n) :
    blockMatrix (-A) i j = -blockMatrix A i j := rfl
@[simp] theorem blockMatrix_smul {S : Type*} [SMul S R] (c : S) (A : Matrix (m × p) (n × q) R)
    (i : m) (j : n) : blockMatrix (c • A) i j = c • blockMatrix A i j := rfl

/-- Transposing a block matrix transposes the block grid and each individual block. -/
theorem blockMatrix_transpose (A : Matrix (m × p) (n × q) R) (i : n) (j : m) :
    blockMatrix Aᵀ i j = (blockMatrix A j i)ᵀ := rfl

/-- Conjugate-transposing a block matrix transposes the block grid and conjugate-transposes each
block. -/
theorem blockMatrix_conjTranspose [Star R] (A : Matrix (m × p) (n × q) R) (i : n) (j : m) :
    blockMatrix Aᴴ i j = (blockMatrix A j i)ᴴ := rfl

/-- The `(i, j)`-block of `A ⊗ₖ B` is `A i j • B`. -/
theorem blockMatrix_kronecker [Monoid R] (A : Matrix m n R) (B : Matrix p q R) (i : m) (j : n) :
    blockMatrix (A ⊗ₖ B) i j = A i j • B := rfl

/-- Multiplication of block matrices computes blocks by block matrix multiplication. -/
theorem blockMatrix_mul {r s : Type*} [Fintype n] [Fintype q] [NonUnitalNonAssocSemiring R]
    (A : Matrix (m × p) (n × q) R) (B : Matrix (n × q) (r × s) R) (i : m) (j : r) :
    blockMatrix (A * B) i j = ∑ k, blockMatrix A i k * blockMatrix B k j := by
  ext a b; simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

end BlockMatrix

section BlockSwap

variable {R m n p q : Type*}

/-- Swap the outer and inner tensor factors of a matrix indexed by product types via
`Equiv.prodComm`. -/
@[expose]
def blockSwap (H : Matrix (m × p) (n × q) R) : Matrix (p × m) (q × n) R :=
  H.submatrix (Equiv.prodComm p m) (Equiv.prodComm q n)

/-- Definitional expansion of `blockSwap`. -/
theorem blockSwap_def (H : Matrix (m × p) (n × q) R) :
    blockSwap H = H.submatrix (Equiv.prodComm p m) (Equiv.prodComm q n) := rfl

@[simp, grind =]
theorem blockSwap_apply (H : Matrix (m × p) (n × q) R) (i : p × m) (j : q × n) :
    blockSwap H i j = H i.swap j.swap := rfl
@[simp, grind =]
theorem blockSwap_blockSwap (H : Matrix (m × p) (n × q) R) : blockSwap (blockSwap H) = H := rfl
@[simp] theorem blockSwap_zero [Zero R] : blockSwap (0 : Matrix (m × p) (n × q) R) = 0 := rfl
@[simp] theorem blockSwap_add [Add R] (A B : Matrix (m × p) (n × q) R) :
    blockSwap (A + B) = blockSwap A + blockSwap B := rfl
@[simp] theorem blockSwap_sub [Sub R] (A B : Matrix (m × p) (n × q) R) :
    blockSwap (A - B) = blockSwap A - blockSwap B := rfl
@[simp] theorem blockSwap_neg [Neg R] (A : Matrix (m × p) (n × q) R) :
    blockSwap (-A) = -blockSwap A := rfl
@[simp] theorem blockSwap_smul {S : Type*} [SMul S R] (c : S) (A : Matrix (m × p) (n × q) R) :
    blockSwap (c • A) = c • blockSwap A := rfl
@[simp] theorem blockSwap_one [Zero R] [One R] [DecidableEq m] [DecidableEq n] :
    blockSwap (1 : Matrix (m × n) (m × n) R) = 1 := by
  ext i j; simp [Matrix.one_apply, Prod.swap_inj]

/-- Block swap commutes with transposition. -/
theorem blockSwap_transpose (A : Matrix (m × p) (n × q) R) :
    blockSwap Aᵀ = (blockSwap A)ᵀ := rfl
@[simp] theorem blockSwap_conjTranspose [Star R] (A : Matrix (m × p) (n × q) R) :
    blockSwap Aᴴ = (blockSwap A)ᴴ := rfl

/-- Block swap is multiplicative on compatible block matrices. -/
theorem blockSwap_mul {r s : Type*} [Fintype n] [Fintype q] [NonUnitalNonAssocSemiring R]
    (A : Matrix (m × p) (n × q) R) (B : Matrix (n × q) (r × s) R) :
    blockSwap (A * B) = blockSwap A * blockSwap B := by
  simpa [blockSwap] using
    (Matrix.submatrix_mul_equiv A B (Equiv.prodComm p m) (Equiv.prodComm q n)
      (Equiv.prodComm s r)).symm

/-- Over a commutative magma, `blockSwap` exchanges the factors of a Kronecker product. -/
theorem blockSwap_kronecker [CommMagma R] (A : Matrix m n R) (B : Matrix p q R) :
    blockSwap (A ⊗ₖ B) = B ⊗ₖ A := by
  ext ⟨ip, im⟩ ⟨jq, jn⟩; exact mul_comm _ _

private def swapPermMatrix (R m n : Type*) [Zero R] [One R] [DecidableEq m] [DecidableEq n] :
    Matrix (n × m) (m × n) R :=
  (1 : Matrix (m × n) (m × n) R).submatrix (Equiv.prodComm n m) id

private lemma swapPermMatrix_apply {R m n : Type*} [Zero R] [One R] [DecidableEq m] [DecidableEq n]
    (a : n × m) (b : m × n) : swapPermMatrix R m n a b = if a.swap = b then 1 else 0 := by
  simp [swapPermMatrix, Matrix.one_apply]

private lemma swapPermMatrix_conjTranspose_apply {R m n : Type*} [NonAssocSemiring R] [StarRing R]
    [DecidableEq m] [DecidableEq n] (b : m × n) (a : n × m) :
    (swapPermMatrix R m n)ᴴ b a = if b = a.swap then 1 else 0 := by
  simp [conjTranspose_apply, swapPermMatrix_apply, apply_ite star, eq_comm]

private lemma swapPermMatrix_mul_conjTranspose {R m n : Type*} [Semiring R] [StarRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    swapPermMatrix R m n * (swapPermMatrix R m n)ᴴ = 1 := by
  ext a₁ a₂
  simp only [Matrix.mul_apply, swapPermMatrix_apply, swapPermMatrix_conjTranspose_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Matrix.one_apply, Prod.swap_inj]

private lemma conjTranspose_mul_swapPermMatrix {R m n : Type*} [Semiring R] [StarRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] :
    (swapPermMatrix R m n)ᴴ * swapPermMatrix R m n = 1 := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, swapPermMatrix_conjTranspose_apply, swapPermMatrix_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single b₁.swap]
  · simp [Matrix.one_apply]
  · intro c _ hc
    by_cases h : b₁ = c.swap
    · exfalso; exact hc (by rw [h, Prod.swap_swap])
    · simp [h]
  · intro hmem; exact absurd (Finset.mem_univ b₁.swap) hmem

private lemma swapPermMatrix_conj {R m n : Type*} [Semiring R] [StarRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (H : Matrix (m × n) (m × n) R) :
    blockSwap H = swapPermMatrix R m n * H * (swapPermMatrix R m n)ᴴ := by
  ext a₁ a₂
  simp only [blockSwap_apply, Matrix.mul_apply, swapPermMatrix_apply,
    swapPermMatrix_conjTranspose_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single a₂.swap]
  · simp
  · intro c _ hc; simp [hc]
  · intro hmem; exact absurd (Finset.mem_univ a₂.swap) hmem

/-- `blockSwap H` is unitarily equivalent to `H` via the coordinate-swap permutation matrix
`U : Matrix (n × m) (m × n) R` satisfying `U * Uᴴ = 1` and `Uᴴ * U = 1`. -/
theorem blockSwap_eq_unitary_conj [Semiring R] [StarRing R] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (H : Matrix (m × n) (m × n) R) :
    ∃ U : Matrix (n × m) (m × n) R,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ blockSwap H = U * H * Uᴴ :=
  ⟨swapPermMatrix R m n, swapPermMatrix_mul_conjTranspose, conjTranspose_mul_swapPermMatrix,
    swapPermMatrix_conj H⟩

/-- When the outer and inner index types coincide, `blockSwap H` is conjugate to `H` by an
element of `Matrix.unitaryGroup (m × m) R`. -/
theorem blockSwap_eq_unitaryGroup_conj [CommRing R] [StarRing R] [Fintype m] [DecidableEq m]
    (H : Matrix (m × m) (m × m) R) :
    ∃ U : Matrix.unitaryGroup (m × m) R,
      blockSwap H = (U : Matrix (m × m) (m × m) R) * H * (U : Matrix (m × m) (m × m) R)ᴴ := by
  have hmem : swapPermMatrix R m m ∈ Matrix.unitaryGroup (m × m) R := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, swapPermMatrix_mul_conjTranspose]
  exact ⟨⟨swapPermMatrix R m m, hmem⟩, swapPermMatrix_conj H⟩

/-- Block swap preserves determinants. -/
theorem det_blockSwap [CommRing R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (H : Matrix (m × n) (m × n) R) : (blockSwap H).det = H.det :=
  det_submatrix_equiv_self (Equiv.prodComm n m) H

@[simp, grind =] theorem posSemidef_blockSwap [Ring R] [PartialOrder R] [StarRing R]
    (H : Matrix (m × n) (m × n) R) : (blockSwap H).PosSemidef ↔ H.PosSemidef :=
  posSemidef_submatrix_equiv (Equiv.prodComm n m)

@[simp, grind =] theorem trace_blockSwap [AddCommMonoid R] [Fintype m] [Fintype n]
    (H : Matrix (m × n) (m × n) R) : (blockSwap H).trace = H.trace := by
  simp only [trace, diag_apply, blockSwap_apply]
  exact Equiv.sum_comp (Equiv.prodComm n m) fun x ↦ H x x

/-- The left partial trace of `H` equals the right partial trace of `blockSwap H`. -/
theorem partialTraceLeft_eq_partialTraceRight_blockSwap [AddCommMonoid R] [Fintype m]
    (H : Matrix (m × n) (m × n) R) : partialTraceLeft H = partialTraceRight (blockSwap H) := by
  ext i j; simp

/-- The right partial trace of `H` equals the left partial trace of `blockSwap H`. -/
theorem partialTraceRight_eq_partialTraceLeft_blockSwap [AddCommMonoid R] [Fintype n]
    (H : Matrix (m × n) (m × n) R) : partialTraceRight H = partialTraceLeft (blockSwap H) := by
  ext i j; simp

end BlockSwap

/-! ### 2. Hilbert–Schmidt adjoint identities and block formulas for partial traces -/

section PartialTraceCharacterization

private lemma conjTranspose_one_kronecker {R m n : Type*} [NonAssocSemiring R] [StarRing R]
    [DecidableEq m] (X : Matrix n n R) :
    ((1 : Matrix m m R) ⊗ₖ X)ᴴ = (1 : Matrix m m R) ⊗ₖ Xᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; by_cases h : i₁ = j₁
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma conjTranspose_kronecker_one {R m n : Type*} [NonAssocSemiring R] [StarRing R]
    [DecidableEq n] (Y : Matrix m m R) :
    (Y ⊗ₖ (1 : Matrix n n R))ᴴ = Yᴴ ⊗ₖ (1 : Matrix n n R) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; by_cases h : i₂ = j₂
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Hilbert–Schmidt adjoint identity for `Matrix.partialTraceLeft`:
`(((1 ⊗ₖ X)ᴴ) * H).trace = (Xᴴ * partialTraceLeft H).trace`. -/
theorem trace_conjTranspose_one_kronecker_mul {R m n : Type*} [Semiring R] [StarRing R]
    [Fintype m] [Fintype n] [DecidableEq m] (X : Matrix n n R) (H : Matrix (m × n) (m × n) R) :
    (((1 : Matrix m m R) ⊗ₖ X)ᴴ * H).trace = (Xᴴ * partialTraceLeft H).trace := by
  rw [conjTranspose_one_kronecker, ← trace_partialTraceLeft, partialTraceLeft_one_kronecker_mul]

/-- Hilbert–Schmidt adjoint identity for `Matrix.partialTraceRight`:
`(((Y ⊗ₖ 1)ᴴ) * H).trace = (Yᴴ * partialTraceRight H).trace`. -/
theorem trace_conjTranspose_kronecker_one_mul {R m n : Type*} [Semiring R] [StarRing R]
    [Fintype m] [Fintype n] [DecidableEq n] (Y : Matrix m m R) (H : Matrix (m × n) (m × n) R) :
    ((Y ⊗ₖ (1 : Matrix n n R))ᴴ * H).trace = (Yᴴ * partialTraceRight H).trace := by
  rw [conjTranspose_kronecker_one, ← trace_partialTraceRight, partialTraceRight_kronecker_one_mul]

private lemma conjTranspose_single_one {R n : Type*} [NonAssocSemiring R] [StarRing R]
    [DecidableEq n] (i j : n) : (Matrix.single j i (1 : R))ᴴ = Matrix.single i j (1 : R) := by
  ext a b; simp [conjTranspose_apply, Matrix.single_apply]; split_ifs <;> simp_all

/-- `Matrix.partialTraceLeft H` is uniquely determined by the Hilbert–Schmidt adjoint identity
`(((1 ⊗ₖ X)ᴴ) * H).trace = (Xᴴ * T).trace` for all `X`. -/
theorem eq_partialTraceLeft_of_forall_trace_conjTranspose_one_kronecker_mul
    {R m n : Type*} [Semiring R] [StarRing R] [Fintype m] [Fintype n] [DecidableEq m]
    {H : Matrix (m × n) (m × n) R} {T : Matrix n n R}
    (hT : ∀ X : Matrix n n R, (((1 : Matrix m m R) ⊗ₖ X)ᴴ * H).trace = (Xᴴ * T).trace) :
    T = partialTraceLeft H := by
  classical
  ext i j
  have h := hT (Matrix.single i j 1)
  rw [trace_conjTranspose_one_kronecker_mul, conjTranspose_single_one] at h
  simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and] using h.symm

/-- `Matrix.partialTraceRight H` is uniquely determined by the Hilbert–Schmidt adjoint identity
`(((Y ⊗ₖ 1)ᴴ) * H).trace = (Yᴴ * T).trace` for all `Y`. -/
theorem eq_partialTraceRight_of_forall_trace_conjTranspose_kronecker_one_mul
    {R m n : Type*} [Semiring R] [StarRing R] [Fintype m] [Fintype n] [DecidableEq n]
    {H : Matrix (m × n) (m × n) R} {T : Matrix m m R}
    (hT : ∀ Y : Matrix m m R, ((Y ⊗ₖ (1 : Matrix n n R))ᴴ * H).trace = (Yᴴ * T).trace) :
    T = partialTraceRight H := by
  classical
  ext i j
  have h := hT (Matrix.single i j 1)
  rw [trace_conjTranspose_kronecker_one_mul, conjTranspose_single_one] at h
  simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and] using h.symm

/-- Explicit block-sum formula for the left partial trace:
`partialTraceLeft H = ∑ i, blockMatrix H i i`. -/
theorem partialTraceLeft_eq_sum_blockMatrix {R m n : Type*} [AddCommMonoid R] [Fintype m]
    (H : Matrix (m × n) (m × n) R) : partialTraceLeft H = ∑ i, blockMatrix H i i := by
  ext a b; simp [Matrix.sum_apply]

/-- Explicit block-trace entry formula for the right partial trace:
`partialTraceRight H i j = (blockMatrix H i j).trace`. -/
theorem partialTraceRight_apply_eq_trace_blockMatrix {R m n : Type*} [AddCommMonoid R] [Fintype n]
    (H : Matrix (m × n) (m × n) R) (i j : m) :
    partialTraceRight H i j = (blockMatrix H i j).trace := by simp [trace]

end PartialTraceCharacterization

/-! ### 3. Partial transpose -/

section PartialTranspose

variable {R m n p q : Type*}

/-- The partial transpose `A^τ` of a block matrix `A : Matrix (m × p) (n × q) R`, obtained by
transposing the outer block grid `[A_{j,i}]` while keeping each block un-transposed:
`(partialTranspose A) (i, l) (j, k) = A (j, l) (i, k)`. -/
@[expose]
def partialTranspose (A : Matrix (m × p) (n × q) R) : Matrix (n × p) (m × q) R :=
  Matrix.of fun i j ↦ A (j.1, i.2) (i.1, j.2)

/-- Definitional expansion of `partialTranspose`. -/
theorem partialTranspose_def (A : Matrix (m × p) (n × q) R) :
    partialTranspose A = Matrix.of fun i j ↦ A (j.1, i.2) (i.1, j.2) := rfl

@[simp, grind =]
theorem partialTranspose_apply (A : Matrix (m × p) (n × q) R) (i : n × p) (j : m × q) :
    partialTranspose A i j = A (j.1, i.2) (i.1, j.2) := rfl
@[simp, grind =]
theorem blockMatrix_partialTranspose (A : Matrix (m × p) (n × q) R) (i : n) (j : m) :
    blockMatrix (partialTranspose A) i j = blockMatrix A j i := rfl
@[simp, grind =] theorem partialTranspose_zero [Zero R] :
    partialTranspose (0 : Matrix (m × p) (n × q) R) = 0 := rfl
@[simp, grind =] theorem partialTranspose_add [Add R] (A B : Matrix (m × p) (n × q) R) :
    partialTranspose (A + B) = partialTranspose A + partialTranspose B := rfl
@[simp, grind =] theorem partialTranspose_sub [Sub R] (A B : Matrix (m × p) (n × q) R) :
    partialTranspose (A - B) = partialTranspose A - partialTranspose B := rfl
@[simp, grind =] theorem partialTranspose_neg [Neg R] (A : Matrix (m × p) (n × q) R) :
    partialTranspose (-A) = -partialTranspose A := rfl
@[simp, grind =] theorem partialTranspose_smul {S : Type*} [SMul S R] (c : S)
    (A : Matrix (m × p) (n × q) R) : partialTranspose (c • A) = c • partialTranspose A := rfl
@[simp, grind =] theorem partialTranspose_one [Zero R] [One R] [DecidableEq m] [DecidableEq n] :
    partialTranspose (1 : Matrix (m × n) (m × n) R) = 1 := by
  ext ⟨i, l⟩ ⟨j, k⟩; simp [Matrix.one_apply, eq_comm]
@[simp, grind =] theorem partialTranspose_partialTranspose (A : Matrix (m × p) (n × q) R) :
    partialTranspose (partialTranspose A) = A := rfl

/-- Partial transposition commutes with full transposition. -/
theorem transpose_partialTranspose (A : Matrix (m × p) (n × q) R) :
    (partialTranspose A)ᵀ = partialTranspose Aᵀ := rfl
@[simp] theorem conjTranspose_partialTranspose [Star R] (A : Matrix (m × p) (n × q) R) :
    (partialTranspose A)ᴴ = partialTranspose Aᴴ := rfl
@[simp] theorem isHermitian_partialTranspose [Star R] (A : Matrix (m × n) (m × n) R) :
    (partialTranspose A).IsHermitian ↔ A.IsHermitian := by
  constructor
  · intro h; simpa [IsHermitian] using congrArg partialTranspose h
  · intro h; rw [IsHermitian, conjTranspose_partialTranspose, h.eq]
/-- A Hermitian matrix remains Hermitian under partial transposition. -/
theorem partialTranspose_isHermitian [Star R] {A : Matrix (m × n) (m × n) R} (hA : A.IsHermitian) :
    (partialTranspose A).IsHermitian := (isHermitian_partialTranspose A).mpr hA
@[simp, grind =] theorem trace_partialTranspose [AddCommMonoid R] [Fintype m] [Fintype n]
    (A : Matrix (m × n) (m × n) R) : (partialTranspose A).trace = A.trace := by simp [trace]
@[simp] theorem partialTraceLeft_partialTranspose [AddCommMonoid R] [Fintype m]
    (A : Matrix (m × n) (m × n) R) :
    partialTraceLeft (partialTranspose A) = partialTraceLeft A := by
  ext i j; simp
@[simp] theorem partialTraceRight_partialTranspose [AddCommMonoid R] [Fintype n]
    (A : Matrix (m × n) (m × n) R) :
    partialTraceRight (partialTranspose A) = (partialTraceRight A)ᵀ := by ext i j; simp

@[simp] theorem partialTranspose_kronecker [Mul R] (A : Matrix m n R) (B : Matrix p q R) :
    partialTranspose (A ⊗ₖ B) = Aᵀ ⊗ₖ B := rfl

/-- Partial transpose of `1 ⊗ₖ B` fixes `1 ⊗ₖ B`. -/
theorem partialTranspose_one_kronecker [MulZeroOneClass R] [DecidableEq m] (B : Matrix p q R) :
    partialTranspose ((1 : Matrix m m R) ⊗ₖ B) = (1 : Matrix m m R) ⊗ₖ B := by
  rw [partialTranspose_kronecker, transpose_one]

/-- Partial transpose of `A ⊗ₖ 1` transposes the first factor: `(A ⊗ₖ 1)^τ = Aᵀ ⊗ₖ 1`. -/
theorem partialTranspose_kronecker_one [MulZeroOneClass R] [DecidableEq p] (A : Matrix m n R) :
    partialTranspose (A ⊗ₖ (1 : Matrix p p R)) = Aᵀ ⊗ₖ (1 : Matrix p p R) :=
  partialTranspose_kronecker A 1

/-- Partial transpose of `blockSwap A` equals `(blockSwap (partialTranspose A))ᵀ`. -/
theorem partialTranspose_blockSwap (A : Matrix (m × p) (n × q) R) :
    partialTranspose (blockSwap A) = (blockSwap (partialTranspose A))ᵀ := rfl

end PartialTranspose

/-! ### 4. Positive partial transpose (PPT) matrices -/

section IsPPT

variable {R m n : Type*}

/-- A bipartite matrix `A : Matrix (m × n) (m × n) R` is positive partial transpose (PPT) if
both `A` and its partial transpose `partialTranspose A` are positive semidefinite. -/
@[expose]
def IsPPT [Ring R] [PartialOrder R] [StarRing R] (A : Matrix (m × n) (m × n) R) : Prop :=
  A.PosSemidef ∧ (partialTranspose A).PosSemidef

/-- Definitional expansion of `IsPPT`. -/
theorem isPPT_def [Ring R] [PartialOrder R] [StarRing R] (A : Matrix (m × n) (m × n) R) :
    IsPPT A = (A.PosSemidef ∧ (partialTranspose A).PosSemidef) := rfl
@[simp, grind =]
theorem isPPT_iff [Ring R] [PartialOrder R] [StarRing R] {A : Matrix (m × n) (m × n) R} :
    IsPPT A ↔ A.PosSemidef ∧ (partialTranspose A).PosSemidef := Iff.rfl
/-- A PPT matrix is positive semidefinite. -/
theorem IsPPT.posSemidef [Ring R] [PartialOrder R] [StarRing R] {A : Matrix (m × n) (m × n) R}
    (hA : IsPPT A) : A.PosSemidef := hA.1
/-- The partial transpose of a PPT matrix is positive semidefinite. -/
theorem IsPPT.partialTranspose_posSemidef [Ring R] [PartialOrder R] [StarRing R]
    {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) : (partialTranspose A).PosSemidef := hA.2
/-- Partial transposition preserves the PPT property. -/
theorem isPPT_partialTranspose [Ring R] [PartialOrder R] [StarRing R]
    (A : Matrix (m × n) (m × n) R) : IsPPT (partialTranspose A) ↔ IsPPT A := by simp [and_comm]
/-- Over a commutative star ordered ring, block swap preserves the PPT property. -/
theorem isPPT_blockSwap [CommRing R] [PartialOrder R] [StarRing R]
    (A : Matrix (m × n) (m × n) R) : IsPPT (blockSwap A) ↔ IsPPT A := by
  simp [partialTranspose_blockSwap]
/-- The zero matrix is PPT. -/
theorem isPPT_zero [Ring R] [PartialOrder R] [StarRing R] :
    IsPPT (0 : Matrix (m × n) (m × n) R) := ⟨PosSemidef.zero, by simp [PosSemidef.zero]⟩
/-- The sum of two PPT matrices is PPT. -/
theorem IsPPT.add [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    {A B : Matrix (m × n) (m × n) R} (hA : IsPPT A) (hB : IsPPT B) : IsPPT (A + B) :=
  ⟨hA.1.add hB.1, by simpa using hA.2.add hB.2⟩
/-- Nonnegative scalar multiples of a PPT matrix are PPT. -/
theorem IsPPT.smul {α : Type*} [CommSemiring α] [PartialOrder α] [StarRing α] [StarOrderedRing α]
    [Ring R] [PartialOrder R] [StarRing R] [Algebra α R] [StarModule α R] [PosSMulMono α R]
    {A : Matrix (m × n) (m × n) R} (hA : IsPPT A) {c : α} (hc : 0 ≤ c) : IsPPT (c • A) :=
  ⟨hA.1.smul hc, by simpa using hA.2.smul hc⟩
/-- The identity matrix is PPT. -/
theorem isPPT_one [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [DecidableEq m] [DecidableEq n] : IsPPT (1 : Matrix (m × n) (m × n) R) :=
  ⟨PosSemidef.one, by simpa using (PosSemidef.one : (1 : Matrix (m × n) (m × n) R).PosSemidef)⟩
/-- Every Kronecker product `A ⊗ₖ B` of positive semidefinite matrices over `ℝ` or `ℂ` is PPT. -/
theorem isPPT_kronecker {𝕜 : Type*} [RCLike 𝕜] [Finite m] [Finite n]
    {A : Matrix m m 𝕜} {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsPPT (A ⊗ₖ B) :=
  ⟨hA.kronecker hB, by simpa using hA.transpose.kronecker hB⟩

end IsPPT

/-! ### 5. Bipartite counterexamples and positive witnesses -/

section Examples

/-- The bipartite `Fin 2 × Fin 2` unnormalized Bell-state matrix `A` with `A (p, q) = 1` when
`p.1 = p.2` and `q.1 = q.2`, and `0` otherwise, which is positive semidefinite without being PPT. -/
def pptCounterexample : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q ↦ if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

/-- Definitional expansion of `pptCounterexample`. -/
theorem pptCounterexample_def :
    pptCounterexample =
      Matrix.of fun p q : Fin 2 × Fin 2 ↦ if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℂ) else 0 := by rfl
@[simp, grind =]
theorem pptCounterexample_apply (p q : Fin 2 × Fin 2) :
    pptCounterexample p q = if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := by rfl

/-- `pptCounterexample` is positive semidefinite (rank-one Gram matrix `vᴴ * v` for the vector
`v (i, l) = δ_{i, l}`). -/
theorem posSemidef_pptCounterexample : pptCounterexample.PosSemidef := by
  let v : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
  have h : pptCounterexample = Matrix.vecMulVec (star v) v := by
    ext p q
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;>
      simp [v, Matrix.vecMulVec_apply, hp, hq]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_star_self v

/-- The principal submatrix of `partialTranspose pptCounterexample` on `{(0, 1), (1, 0)}` is the
`2 × 2` swap matrix `Matrix.of ![![0, 1], ![1, 0]]`. -/
theorem pptCounterexample_partialTranspose_submatrix :
    (partialTranspose pptCounterexample).submatrix ![(0, 1), (1, 0)] ![(0, 1), (1, 0)] =
      Matrix.of ![![(0 : ℂ), 1], ![1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The `2 × 2` swap matrix `Matrix.of ![![0, 1], ![1, 0]]` is not positive semidefinite. -/
theorem not_posSemidef_swapFinTwo : ¬ (Matrix.of ![![(0 : ℂ), 1], ![1, 0]]).PosSemidef := by
  intro h
  have hquad := h.dotProduct_mulVec_nonneg (![1, -1] : Fin 2 → ℂ)
  have hval : star (![1, -1] : Fin 2 → ℂ) ⬝ᵥ
      (Matrix.of ![![(0 : ℂ), 1], ![1, 0]] *ᵥ ![1, -1]) = -2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [hval] at hquad
  have hre := (RCLike.nonneg_iff.mp hquad).1
  norm_num at hre

/-- `partialTranspose pptCounterexample` is not positive semidefinite, as witnessed by its
`{(0, 1), (1, 0)}` principal submatrix. -/
theorem not_posSemidef_pptCounterexample_partialTranspose :
    ¬ (partialTranspose pptCounterexample).PosSemidef := by
  intro h
  have hsub := h.submatrix ![(0, 1), (1, 0)]
  rw [pptCounterexample_partialTranspose_submatrix] at hsub
  exact not_posSemidef_swapFinTwo hsub

/-- `pptCounterexample` is positive semidefinite but not PPT. -/
theorem not_isPPT_pptCounterexample : ¬ IsPPT pptCounterexample :=
  fun h ↦ not_posSemidef_pptCounterexample_partialTranspose h.partialTranspose_posSemidef

/-- The characteristic polynomial of `pptCounterexample` is `(X - 2) * X ^ 3` (eigenvalues
`2, 0, 0, 0`). -/
theorem pptCounterexample_charpoly :
    pptCounterexample.charpoly = (Polynomial.X - 2) * Polynomial.X ^ 3 := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Fin 2 :=
    ⟨Sum.elim ![(0, 0), (1, 1)] ![(0, 1), (1, 0)],
     fun p ↦ if p = (0, 0) then Sum.inl 0 else if p = (1, 1) then Sum.inl 1
       else if p = (0, 1) then Sum.inr 0 else Sum.inr 1,
     fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl,
     fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl⟩
  have hsub : Matrix.reindex e.symm e.symm pptCounterexample =
      fromBlocks (Matrix.of ![![(1 : ℂ), 1], ![1, 1]]) 0 0 0 := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [e]
  rw [← Matrix.charpoly_reindex e.symm pptCounterexample, hsub, charpoly_fromBlocks_zero₁₂,
    charpoly_fin_two, charpoly_zero, Fintype.card_fin]
  norm_num [trace_fin_two, det_fin_two, map_ofNat]
  ring

/-- The characteristic polynomial of `partialTranspose pptCounterexample` is
`(X - 1) ^ 3 * (X + 1)` (eigenvalues `1, 1, 1, -1`). -/
theorem pptCounterexample_partialTranspose_charpoly :
    (partialTranspose pptCounterexample).charpoly =
      (Polynomial.X - 1) ^ 3 * (Polynomial.X + 1) := by
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Fin 2 :=
    ⟨Sum.elim ![(0, 0), (1, 1)] ![(0, 1), (1, 0)],
     fun p ↦ if p = (0, 0) then Sum.inl 0 else if p = (1, 1) then Sum.inl 1
       else if p = (0, 1) then Sum.inr 0 else Sum.inr 1,
     fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl,
     fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl⟩
  have hsub : Matrix.reindex e.symm e.symm (partialTranspose pptCounterexample) =
      fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 (Matrix.of ![![(0 : ℂ), 1], ![1, 0]]) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [e]
  rw [← Matrix.charpoly_reindex e.symm (partialTranspose pptCounterexample), hsub,
    charpoly_fromBlocks_zero₁₂, charpoly_one, Fintype.card_fin, charpoly_fin_two]
  norm_num [trace_fin_two, det_fin_two]
  ring

/-- `pptCounterexample` and `partialTranspose pptCounterexample` have distinct characteristic
polynomials and hence are not similar. -/
theorem pptCounterexample_charpoly_ne :
    pptCounterexample.charpoly ≠ (partialTranspose pptCounterexample).charpoly := by
  intro heq
  have heval := congrArg (Polynomial.eval (-1 : ℂ)) heq
  rw [pptCounterexample_charpoly, pptCounterexample_partialTranspose_charpoly] at heval
  norm_num at heval

/-- The modified bipartite `Fin 2 × Fin 2` matrix obtained from `pptCounterexample` by replacing the
top-left `2 × 2` block `A_{1,1}` with `1 : Matrix (Fin 2) (Fin 2) ℂ` (adding `1` at `((0, 1),
(0, 1))`). -/
def pptCounterexampleAlt : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  pptCounterexample + Matrix.single (0, 1) (0, 1) 1

/-- Definitional expansion of `pptCounterexampleAlt`. -/
theorem pptCounterexampleAlt_def :
    pptCounterexampleAlt = pptCounterexample + Matrix.single (0, 1) (0, 1) 1 := by rfl

/-- The top-left `2 × 2` block of `pptCounterexampleAlt` is the identity matrix. -/
theorem blockMatrix_pptCounterexampleAlt_zero_zero :
    blockMatrix pptCounterexampleAlt 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pptCounterexampleAlt_def]

/-- `pptCounterexampleAlt` is positive semidefinite. -/
theorem posSemidef_pptCounterexampleAlt : pptCounterexampleAlt.PosSemidef := by
  let u : Fin 2 × Fin 2 → ℂ := Pi.single (0, 1) 1
  have hsingle : (Matrix.single (0, 1) (0, 1) (1 : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
      Matrix.vecMulVec (star u) u := by
    ext ⟨i, l⟩ ⟨j, k⟩
    fin_cases i <;> fin_cases l <;> fin_cases j <;> fin_cases k <;>
      simp [u, Matrix.vecMulVec_apply]
  rw [pptCounterexampleAlt_def, hsingle]
  exact posSemidef_pptCounterexample.add (Matrix.posSemidef_vecMulVec_star_self u)

/-- `pptCounterexampleAlt` is not PPT, since the `{(0, 1), (1, 0)}` principal submatrix of its
partial transpose `[[1, 1], [1, 0]]` has negative quadratic form at `![1, -2]`. -/
theorem not_isPPT_pptCounterexampleAlt : ¬ IsPPT pptCounterexampleAlt := by
  intro h
  have hsub := h.partialTranspose_posSemidef.submatrix ![(0, 1), (1, 0)]
  have hquad := hsub.dotProduct_mulVec_nonneg (![1, -2] : Fin 2 → ℂ)
  have hval : star (![1, -2] : Fin 2 → ℂ) ⬝ᵥ
      (((partialTranspose pptCounterexampleAlt).submatrix ![(0, 1), (1, 0)] ![(0, 1), (1, 0)]) *ᵥ
        ![1, -2]) = -3 := by
    norm_num [pptCounterexampleAlt_def, dotProduct, mulVec, Fin.sum_univ_two, Matrix.single_apply,
      map_ofNat]
  rw [hval] at hquad
  have hre := (RCLike.nonneg_iff.mp hquad).1
  norm_num at hre

/-- A non-diagonal `Fin 2 × Fin 2` bipartite positive-semidefinite witness `1 + pptCounterexample`
that is genuinely PPT. -/
def pptWitness : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1 + pptCounterexample
/-- Definitional expansion of `pptWitness`. -/
theorem pptWitness_def : pptWitness = 1 + pptCounterexample := by rfl
/-- `pptWitness` is non-diagonal, having entry `1` at `((0, 0), (1, 1))`. -/
theorem pptWitness_apply_ne_zero : pptWitness (0, 0) (1, 1) ≠ 0 := by simp [pptWitness_def]

/-- `pptWitness` is positive partial transpose: `1 + pptCounterexample` is PSD, and its partial
transpose splits as `diagonal ![2, 0, 0, 2] + wᴴ * w` for `w = (0, 1, 1, 0)`. -/
theorem isPPT_pptWitness : IsPPT pptWitness := by
  refine ⟨PosSemidef.one.add posSemidef_pptCounterexample, ?_⟩
  let d : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = p.2 then 2 else 0
  let w : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = p.2 then 0 else 1
  have hsplit : partialTranspose pptWitness =
      Matrix.diagonal d + Matrix.vecMulVec (star w) w := by
    ext ⟨i, l⟩ ⟨j, k⟩
    fin_cases i <;> fin_cases l <;> fin_cases j <;> fin_cases k <;>
      simp [pptWitness_def, d, w, Matrix.vecMulVec_apply] <;> norm_num
  have hd : ∀ p, (0 : ℂ) ≤ d p := fun p ↦ by
    by_cases hp : p.1 = p.2 <;> simp [d, hp]
  rw [hsplit]
  exact (PosSemidef.diagonal hd).add (Matrix.posSemidef_vecMulVec_star_self w)

/-- Existence of a non-diagonal complex Kronecker PPT witness via `isPPT_kronecker`. -/
theorem exists_nonDiag_isPPT_kronecker_complex :
    ∃ A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsPPT A ∧ A (0, 0) (0, 1) ≠ 0 := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec (star ![1, Complex.I]) ![1, Complex.I]
  have hB : B.PosSemidef := Matrix.posSemidef_vecMulVec_star_self ![1, Complex.I]
  refine ⟨B ⊗ₖ B, isPPT_kronecker hB hB, ?_⟩
  simp [B]

end Examples

end Papers.arxiv_2003_04520
