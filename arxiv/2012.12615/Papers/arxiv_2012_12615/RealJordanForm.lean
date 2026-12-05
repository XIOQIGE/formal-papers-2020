module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Cockayne, Ilse C. F. Ipsen, Chris J.
   Oates, Tim W. Reid, "Probabilistic Iterative Methods for Linear Systems", arXiv:2012.12615
   (v1), https://arxiv.org/abs/2012.12615v1. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Minpoly.Charpoly
public import PaperLib.LinearAlgebra.Matrix.RealJordan
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2012_12615.CoreDecomposition

import PaperLib.LinearAlgebra.Charpoly.Minpoly
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FinCases

/-!
# Real Jordan Canonical Form of Complex-Diagonalizable Matrices

This module formalizes the real Jordan canonical form of complex-diagonalizable (semisimple) real
square matrices from Appendix A of Cockayne, Ipsen, Oates, and Reid (`arXiv:2012.12615v1`,
`supplement_text.tex`, lines 28–42, citing Horn and Johnson
Lemma 3.4.1.10), proved under standard Lean axioms.

## Main declarations

- `IsComplexDiagonalizable`, `isComplexDiagonalizable_iff_isSemisimple`,
  `IsDiagonalizable.isComplexDiagonalizable`, `exists_coreBlockDecomp_of_isComplexDiagonalizable`.
- `realJordanBlock2`, `det_realJordanBlock2`, `isUnit_realJordanBlock2`,
  `charpoly_map_realJordanBlock2`, `finRealJordanEquiv`, `realJordanCore`, `isUnit_realJordanCore`,
  `charpoly_map_realJordanCore`.
- `exists_basis_toMatrix_eq_realJordanCore`, `exists_realJordanForm_of_isComplexDiagonalizable`,
  `exampleRotationFin3`, `example_rank2_rotation_fin3`.

## Source correspondence

- `supplement_text.tex` (`arXiv:2012.12615v1`, Appendix A
  , lines 28–42).
-/

public section

namespace Papers.arxiv_2012_12615

open Matrix Polynomial
open scoped Polynomial

universe u

/-! ### 1. Complex diagonalizability and semisimplicity of real matrices -/

/-- A real square matrix `G : Matrix n n ℝ` is complex-diagonalizable if its complexification
`G.map (algebraMap ℝ ℂ)` is similarity-diagonalizable over `ℂ`. -/
def IsComplexDiagonalizable {n : Type*} [Fintype n] [DecidableEq n] (G : Matrix n n ℝ) : Prop :=
  (G.map (algebraMap ℝ ℂ)).IsDiagonalizable
/-- Definitional unfolding of `IsComplexDiagonalizable`. -/
theorem isComplexDiagonalizable_def {n : Type*} [Fintype n] [DecidableEq n] (G : Matrix n n ℝ) :
    IsComplexDiagonalizable G ↔ (G.map (algebraMap ℝ ℂ)).IsDiagonalizable := by rfl
/-- Simp characterization of `IsComplexDiagonalizable`. -/
@[simp] theorem isComplexDiagonalizable_iff {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} :
    IsComplexDiagonalizable G ↔ (G.map (algebraMap ℝ ℂ)).IsDiagonalizable := by rfl
/-- Every real-diagonalizable matrix `G : Matrix n n ℝ` is complex-diagonalizable. -/
theorem IsDiagonalizable.isComplexDiagonalizable {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.IsDiagonalizable) : IsComplexDiagonalizable G :=
  isComplexDiagonalizable_iff.mpr (hG.map (algebraMap ℝ ℂ))

private lemma map_aeval_complex {n : Type*} [Fintype n] [DecidableEq n]
    (G : Matrix n n ℝ) (p : ℝ[X]) : (Polynomial.aeval G p).map (algebraMap ℝ ℂ) =
      Polynomial.aeval (G.map (algebraMap ℝ ℂ)) (p.map (algebraMap ℝ ℂ)) := by
  let φ : Matrix n n ℝ →+* Matrix n n ℂ := (algebraMap ℝ ℂ).mapMatrix
  induction p using Polynomial.induction_on with
  | C c => ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
  | add p₁ p₂ hp₁ hp₂ =>
    change φ (Polynomial.aeval G (p₁ + p₂)) = _
    rw [map_add, map_add, Polynomial.map_add, map_add]; exact congrArg₂ (· + ·) hp₁ hp₂
  | monomial k c ih =>
    have hEq : C c * X ^ (k + 1) = (C c * X ^ k) * X := by ring
    rw [hEq]; generalize C c * X ^ k = q at ih ⊢
    rw [Polynomial.map_mul, Polynomial.map_X, map_mul, map_mul, aeval_X, aeval_X]
    change φ (Polynomial.aeval G q * G) = _; rw [map_mul]
    exact congrArg (· * G.map (algebraMap ℝ ℂ)) ih

/-- A real square matrix `G` is complex-diagonalizable if and only if its real linear endomorphism
`G.mulVecLin` is semisimple. -/
theorem isComplexDiagonalizable_iff_isSemisimple {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} : IsComplexDiagonalizable G ↔ Module.End.IsSemisimple G.mulVecLin := by
  have htoLin : G.mulVecLin = G.toLin' := rfl
  have hmin_eq : minpoly ℝ G.toLin' = minpoly ℝ G := minpoly.algEquiv_eq Matrix.toLinAlgEquiv' G
  rw [isComplexDiagonalizable_iff, htoLin, Module.End.isSemisimple_iff_squarefree_minpoly, hmin_eq]
  constructor
  · intro hdiag; by_contra hnsq
    rw [Squarefree] at hnsq; push Not at hnsq; obtain ⟨r, ⟨t, ht⟩, hnu⟩ := hnsq
    have hp0 : minpoly ℝ G ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral G)
    have hr0 : r ≠ 0 := fun h ↦ hp0 (by simp [ht, h])
    have ht0 : t ≠ 0 := fun h ↦ hp0 (by simp [ht, h])
    have hr_pos : 0 < r.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
      (Polynomial.degree_pos_of_ne_zero_of_nonunit hr0 hnu)
    let s : ℝ[X] := r * t
    have hs0 : s ≠ 0 := mul_ne_zero hr0 ht0
    have hdeg_lt : s.natDegree < (minpoly ℝ G).natDegree := by
      have h1 : (minpoly ℝ G).natDegree = (r * r).natDegree + t.natDegree := by
        rw [ht, Polynomial.natDegree_mul (mul_ne_zero hr0 hr0) ht0]
      have h2 := Polynomial.natDegree_mul hr0 hr0
      have h3 : s.natDegree = r.natDegree + t.natDegree := Polynomial.natDegree_mul hr0 ht0
      omega
    let M : Matrix n n ℝ := Polynomial.aeval G s
    have hM_ne : M ≠ 0 := fun hM0 ↦
      absurd (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℝ G hM0) hs0) hdeg_lt.not_ge
    have hMC_ne : M.map (algebraMap ℝ ℂ) ≠ 0 := fun h0 ↦ hM_ne <| by
      ext i j; exact (algebraMap ℝ ℂ).injective (by simpa using congr_fun₂ h0 i j)
    have hM_sq : M ^ 2 = 0 := by
      have hss_eq : s ^ 2 = minpoly ℝ G * t := by rw [ht]; ring
      rw [← map_pow (Polynomial.aeval G) s 2, hss_eq, map_mul, minpoly.aeval, zero_mul]
    have hMC_sq : (M.map (algebraMap ℝ ℂ)) ^ 2 = 0 := by
      change (((algebraMap ℝ ℂ).mapMatrix M) ^ 2) = 0; rw [← map_pow, hM_sq, map_zero]
    have hMC_diag : (M.map (algebraMap ℝ ℂ)).IsDiagonalizable := by
      rw [map_aeval_complex]; exact hdiag.aeval (s.map (algebraMap ℝ ℂ))
    have hnilp : IsNilpotent (M.map (algebraMap ℝ ℂ)).toLin' := ⟨2, by
      change Matrix.toLinAlgEquiv' (M.map (algebraMap ℝ ℂ)) ^ 2 = 0
      rw [← map_pow, hMC_sq, map_zero]⟩
    have hzero_lin : (M.map (algebraMap ℝ ℂ)).toLin' = 0 :=
      Module.End.eq_zero_of_isNilpotent_isSemisimple hnilp
        hMC_diag.isDiagonalizable_toLin'.isSemisimple
    exact hMC_ne (Matrix.toLinAlgEquiv'.injective (by simpa using hzero_lin))
  · intro hsq
    have hsepC : ((minpoly ℝ G).map (algebraMap ℝ ℂ)).Separable :=
      (PerfectField.separable_iff_squarefree.mpr hsq).map
    have haevC :
        Polynomial.aeval (G.map (algebraMap ℝ ℂ)) ((minpoly ℝ G).map (algebraMap ℝ ℂ)) = 0 := by
      rw [← map_aeval_complex, minpoly.aeval, Matrix.map_zero _ (map_zero _)]
    exact Matrix.isDiagonalizable_of_squarefree_splits_aeval_eq_zero
      hsepC.squarefree (IsAlgClosed.splits _) haevC

/-- Every complex-diagonalizable real square matrix `G` admits a `CoreBlockDecomp`. -/
theorem exists_coreBlockDecomp_of_isComplexDiagonalizable {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : IsComplexDiagonalizable G) :
    Nonempty (CoreBlockDecomp G (Module.finrank ℝ (LinearMap.range G.mulVecLin))
      (Module.finrank ℝ (LinearMap.ker G.mulVecLin))) :=
  exists_coreBlockDecomp_of_isSemisimple (isComplexDiagonalizable_iff_isSemisimple.mp hG)

/-- Equivalence between `IsComplexDiagonalizable` and canonical
`PaperLib`'s `Matrix.IsComplexificationDiagonalizable`. -/
theorem isComplexDiagonalizable_iff_isComplexificationDiagonalizable
    {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℝ} :
    IsComplexDiagonalizable G ↔ Matrix.IsComplexificationDiagonalizable G :=
  isComplexDiagonalizable_iff_isSemisimple.trans
    (Matrix.isComplexificationDiagonalizable_iff_isSemisimple).symm

/-! ### 2. Two-by-two real Jordan blocks and the nonsingular real Jordan core -/

/-- The $2 \times 2$ real Jordan block $\begin{pmatrix} a & b \\ -b & a \end{pmatrix}$ associated
with a complex-conjugate eigenvalue pair $a \pm i b$. -/
def realJordanBlock2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then -b else a)
/-- Definitional unfolding of `realJordanBlock2`. -/
theorem realJordanBlock2_def (a b : ℝ) : realJordanBlock2 a b = Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then -b else a) := by rfl
/-- Entry formula for `realJordanBlock2`. -/
@[simp] theorem realJordanBlock2_apply (a b : ℝ) (i j : Fin 2) : realJordanBlock2 a b i j =
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then -b else a) := by rfl
/-- Agreement with canonical `PaperLib`'s `Matrix.realJordanTwoBlock a (-b)`. -/
theorem realJordanBlock2_eq_realJordanTwoBlock (a b : ℝ) :
    realJordanBlock2 a b = Matrix.realJordanTwoBlock a (-b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [realJordanBlock2_apply]
/-- Determinant of `realJordanBlock2 a b` equals `a ^ 2 + b ^ 2`. -/
@[simp] theorem det_realJordanBlock2 (a b : ℝ) : (realJordanBlock2 a b).det = a ^ 2 + b ^ 2 := by
  rw [Matrix.det_fin_two]; simp [realJordanBlock2_apply]; ring
/-- Trace of `realJordanBlock2 a b` equals `2 * a`. -/
@[simp] theorem trace_realJordanBlock2 (a b : ℝ) : (realJordanBlock2 a b).trace = 2 * a := by
  simp [Matrix.trace, Fin.sum_univ_two]; ring
/-- `realJordanBlock2 a b` is invertible whenever `b ≠ 0`. -/
theorem isUnit_realJordanBlock2 {a b : ℝ} (hb : b ≠ 0) : IsUnit (realJordanBlock2 a b) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_realJordanBlock2, isUnit_iff_ne_zero]; positivity

/-- Characteristic polynomial of the complexified $2 \times 2$ block `realJordanBlock2 a b`. -/
theorem charpoly_map_realJordanBlock2 (a b : ℝ) :
    ((realJordanBlock2 a b).map (algebraMap ℝ ℂ)).charpoly =
      (X - C (⟨a, b⟩ : ℂ)) * (X - C (⟨a, -b⟩ : ℂ)) := by
  rw [Matrix.charpoly_map, Matrix.charpoly_fin_two, trace_realJordanBlock2, det_realJordanBlock2]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  have hsum : (⟨a, b⟩ : ℂ) + (⟨a, -b⟩ : ℂ) = (algebraMap ℝ ℂ) (2 * a) := by
    rw [map_mul, map_ofNat]; apply Complex.ext <;> simp; ring
  have hprod : (⟨a, b⟩ : ℂ) * (⟨a, -b⟩ : ℂ) = (algebraMap ℝ ℂ) (a ^ 2 + b ^ 2) := by
    rw [map_add, map_pow, map_pow]; apply Complex.ext <;> simp [sq]; ring
  calc
    X ^ 2 - C ((algebraMap ℝ ℂ) (2 * a)) * X + C ((algebraMap ℝ ℂ) (a ^ 2 + b ^ 2))
      = X ^ 2 - C ((⟨a, b⟩ : ℂ) + (⟨a, -b⟩ : ℂ)) * X + C ((⟨a, b⟩ : ℂ) * (⟨a, -b⟩ : ℂ)) := by
        rw [hsum, hprod]
    _ = (X - C (⟨a, b⟩ : ℂ)) * (X - C (⟨a, -b⟩ : ℂ)) := by simp only [map_add, map_mul]; ring

/-- Whenever `b ≠ 0`, `realJordanBlock2 a b` is complex-diagonalizable. -/
theorem isComplexDiagonalizable_realJordanBlock2 {a b : ℝ} (hb : b ≠ 0) :
    IsComplexDiagonalizable (realJordanBlock2 a b) := by
  classical
  rw [isComplexDiagonalizable_iff]
  have hne : (⟨a, b⟩ : ℂ) ≠ ⟨a, -b⟩ := fun h ↦ hb <| by
    have := congrArg Complex.im h; dsimp at this; linarith
  refine Matrix.isDiagonalizable_of_aeval_prod_X_sub_C_eq_zero
    (s := ({(⟨a, b⟩ : ℂ), ⟨a, -b⟩} : Finset ℂ)) ?_
  rw [Finset.prod_pair hne, ← charpoly_map_realJordanBlock2]; exact Matrix.aeval_self_charpoly _

/-- Whenever `b ≠ 0`, `realJordanBlock2 a b` is not diagonalizable over `ℝ`. -/
theorem not_isDiagonalizable_realJordanBlock2 {a b : ℝ} (hb : b ≠ 0) :
    ¬ (realJordanBlock2 a b).IsDiagonalizable := by
  intro hdiag; obtain ⟨b₀, d, hb₀⟩ := Matrix.isDiagonalizable_iff_exists_basis.mp hdiag
  set J : Matrix (Fin 2) (Fin 2) ℝ := realJordanBlock2 a b
  have hJsq : (J - a • 1) * (J - a • 1) = -(b ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hv₁ : (J - a • 1) *ᵥ b₀ 0 = (d 0 - a) • b₀ 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hb₀ 0, sub_smul]
  have hv₂ : ((J - a • 1) * (J - a • 1)) *ᵥ b₀ 0 = ((d 0 - a) ^ 2) • b₀ 0 := by
    rw [← mulVec_mulVec, hv₁, mulVec_smul, hv₁, smul_smul, sq]
  rw [hJsq, smul_mulVec, one_mulVec] at hv₂
  have hzero : ((d 0 - a) ^ 2 + b ^ 2) • b₀ 0 = 0 := by
    rw [add_smul, ← hv₂, neg_smul, neg_add_cancel]
  have hsc : (d 0 - a) ^ 2 + b ^ 2 = 0 := (smul_eq_zero.mp hzero).resolve_right (b₀.ne_zero 0)
  exact hb (by nlinarith [sq_nonneg (d 0 - a), sq_nonneg b])

/-- Canonical index equivalence `(Fin 2 × Fin ℓ) ⊕ Fin s ≃ Fin (2 * ℓ + s)` flattening $\ell$
blocks of size $2$ and $s$ blocks of size $1$. -/
def finRealJordanEquiv (ℓ s : ℕ) : (Fin 2 × Fin ℓ) ⊕ Fin s ≃ Fin (2 * ℓ + s) :=
  (finProdFinEquiv.sumCongr (Equiv.refl (Fin s))).trans finSumFinEquiv
/-- Block-diagonal real Jordan core matrix of size $(2\ell + s) \times (2\ell + s)$ with $\ell$
real $2 \times 2$ blocks `realJordanBlock2 (a p) (b p)` and $s$ real diagonal entries `mu q`. -/
def realJordanCore (ℓ s : ℕ) (a b : Fin ℓ → ℝ) (mu : Fin s → ℝ) :
    Matrix (Fin (2 * ℓ + s)) (Fin (2 * ℓ + s)) ℝ :=
  Matrix.reindex (finRealJordanEquiv ℓ s) (finRealJordanEquiv ℓ s)
    (Matrix.fromBlocks (Matrix.blockDiagonal fun p : Fin ℓ ↦ realJordanBlock2 (a p) (b p))
      0 0 (Matrix.diagonal mu))
/-- Definitional unfolding of `realJordanCore`. -/
theorem realJordanCore_def (ℓ s : ℕ) (a b : Fin ℓ → ℝ) (mu : Fin s → ℝ) :
    realJordanCore ℓ s a b mu = Matrix.reindex (finRealJordanEquiv ℓ s) (finRealJordanEquiv ℓ s)
      (Matrix.fromBlocks (Matrix.blockDiagonal fun p : Fin ℓ ↦ realJordanBlock2 (a p) (b p))
        0 0 (Matrix.diagonal mu)) := by rfl
/-- Determinant of `realJordanCore ℓ s a b mu`. -/
theorem det_realJordanCore (ℓ s : ℕ) (a b : Fin ℓ → ℝ) (mu : Fin s → ℝ) :
    (realJordanCore ℓ s a b mu).det =
      (∏ p : Fin ℓ, (a p ^ 2 + b p ^ 2)) * (∏ q : Fin s, mu q) := by
  simp [realJordanCore, det_blockDiagonal]
/-- `realJordanCore ℓ s a b mu` is invertible whenever `b p > 0` and `mu q ≠ 0` for all blocks. -/
theorem isUnit_realJordanCore {ℓ s : ℕ} {a b : Fin ℓ → ℝ} {mu : Fin s → ℝ}
    (hb : ∀ p, 0 < b p) (hmu : ∀ q, mu q ≠ 0) : IsUnit (realJordanCore ℓ s a b mu) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_realJordanCore, isUnit_iff_ne_zero]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p _ ↦ ?_)
    (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hmu q)
  have hbp := hb p; positivity

/-- Characteristic polynomial of the complexification of `realJordanCore ℓ s a b mu`. -/
theorem charpoly_map_realJordanCore (ℓ s : ℕ) (a b : Fin ℓ → ℝ) (mu : Fin s → ℝ) :
    ((realJordanCore ℓ s a b mu).map (algebraMap ℝ ℂ)).charpoly =
      (∏ p : Fin ℓ, (X - C (⟨a p, b p⟩ : ℂ)) * (X - C (⟨a p, -b p⟩ : ℂ))) *
        (∏ q : Fin s, (X - C (mu q : ℂ))) := by
  have hmap : (realJordanCore ℓ s a b mu).map (algebraMap ℝ ℂ) =
      Matrix.reindex (finRealJordanEquiv ℓ s) (finRealJordanEquiv ℓ s)
        (Matrix.fromBlocks (Matrix.blockDiagonal fun p : Fin ℓ ↦
            (realJordanBlock2 (a p) (b p)).map (algebraMap ℝ ℂ))
          0 0 (Matrix.diagonal fun q : Fin s ↦ (algebraMap ℝ ℂ) (mu q))) := by
    ext i j; simp only [realJordanCore, reindex_apply, submatrix_apply, map_apply]
    rcases (finRealJordanEquiv ℓ s).symm i with ⟨i₁, p₁⟩ | q₁ <;>
      rcases (finRealJordanEquiv ℓ s).symm j with ⟨i₂, p₂⟩ | q₂
    · by_cases hp : p₁ = p₂ <;> simp [blockDiagonal_apply, hp]
    · simp
    · simp
    · by_cases hq : q₁ = q₂ <;> simp [hq]
  rw [hmap, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂,
    Matrix.charpoly_blockDiagonal, Matrix.charpoly_diagonal]
  simp_rw [charpoly_map_realJordanBlock2]; rfl

/-! ### 3. Real Jordan basis for semisimple injective endomorphisms -/

private def sumFin1Equiv (ℓ s : ℕ) :
    Fin 1 ⊕ ((Fin 2 × Fin ℓ) ⊕ Fin s) ≃ (Fin 2 × Fin ℓ) ⊕ Fin (s + 1) where
  toFun | Sum.inl 0 => Sum.inr 0 | Sum.inr (Sum.inl x) => Sum.inl x
        | Sum.inr (Sum.inr q) => Sum.inr q.succ
  invFun | Sum.inl x => Sum.inr (Sum.inl x)
         | Sum.inr j => Fin.cases (Sum.inl 0) (fun q ↦ Sum.inr (Sum.inr q)) j
  left_inv x := by
    rcases x with i | (x | q)
    · fin_cases i; rfl
    · rfl
    · simp
  right_inv y := by
    rcases y with x | j
    · rfl
    · refine Fin.cases ?_ (fun _ ↦ ?_) j <;> rfl

@[simp] private lemma sumFin1Equiv_symm_inl (ℓ s : ℕ) (x : Fin 2 × Fin ℓ) :
    (sumFin1Equiv ℓ s).symm (Sum.inl x) = Sum.inr (Sum.inl x) := rfl
@[simp] private lemma sumFin1Equiv_symm_inr_zero (ℓ s : ℕ) :
    (sumFin1Equiv ℓ s).symm (Sum.inr 0) = Sum.inl 0 := rfl
@[simp] private lemma sumFin1Equiv_symm_inr_succ (ℓ s : ℕ) (q : Fin s) :
    (sumFin1Equiv ℓ s).symm (Sum.inr q.succ) = Sum.inr (Sum.inr q) := by simp [sumFin1Equiv]

private def sumFin2Equiv (ℓ s : ℕ) :
    Fin 2 ⊕ ((Fin 2 × Fin ℓ) ⊕ Fin s) ≃ (Fin 2 × Fin (ℓ + 1)) ⊕ Fin s where
  toFun | Sum.inl k => Sum.inl (k, 0) | Sum.inr (Sum.inl (k, p)) => Sum.inl (k, p.succ)
        | Sum.inr (Sum.inr q) => Sum.inr q
  invFun | Sum.inl (k, j) => Fin.cases (Sum.inl k) (fun p ↦ Sum.inr (Sum.inl (k, p))) j
         | Sum.inr q => Sum.inr (Sum.inr q)
  left_inv x := by rcases x with k | (⟨k, p⟩ | q) <;> simp
  right_inv y := by
    rcases y with ⟨k, j⟩ | q
    · refine Fin.cases ?_ (fun _ ↦ ?_) j <;> rfl
    · rfl

@[simp] private lemma sumFin2Equiv_symm_inl_zero (ℓ s : ℕ) (k : Fin 2) :
    (sumFin2Equiv ℓ s).symm (Sum.inl (k, 0)) = Sum.inl k := rfl
@[simp] private lemma sumFin2Equiv_symm_inl_succ (ℓ s : ℕ) (k : Fin 2) (p : Fin ℓ) :
    (sumFin2Equiv ℓ s).symm (Sum.inl (k, p.succ)) = Sum.inr (Sum.inl (k, p)) := by
  simp [sumFin2Equiv]
@[simp] private lemma sumFin2Equiv_symm_inr (ℓ s : ℕ) (q : Fin s) :
    (sumFin2Equiv ℓ s).symm (Sum.inr q) = Sum.inr (Sum.inr q) := rfl

private lemma toMatrix_eq_fromBlocks_of_action {W : Type u} [AddCommGroup W] [Module ℝ W]
    {ℓ s : ℕ} {a b : Fin ℓ → ℝ} {mu : Fin s → ℝ}
    (b₀ : Module.Basis ((Fin 2 × Fin ℓ) ⊕ Fin s) ℝ W) (S : Module.End ℝ W)
    (h0 : ∀ p, S (b₀ (Sum.inl (0, p))) = a p • b₀ (Sum.inl (0, p)) - b p • b₀ (Sum.inl (1, p)))
    (h1 : ∀ p, S (b₀ (Sum.inl (1, p))) = b p • b₀ (Sum.inl (0, p)) + a p • b₀ (Sum.inl (1, p)))
    (hm : ∀ q, S (b₀ (Sum.inr q)) = mu q • b₀ (Sum.inr q)) :
    LinearMap.toMatrix b₀ b₀ S = Matrix.fromBlocks
      (Matrix.blockDiagonal fun p : Fin ℓ ↦ realJordanBlock2 (a p) (b p))
      0 0 (Matrix.diagonal mu) := by
  ext i j; rw [LinearMap.toMatrix_apply]
  rcases j with ⟨kj, pj⟩ | qj
  · rcases (by omega : kj = 0 ∨ kj = 1) with rfl | rfl
    · rw [h0 pj, map_sub, map_smul, map_smul]
      rcases i with ⟨ki, pi⟩ | qi
      · rcases (by omega : ki = 0 ∨ ki = 1) with rfl | rfl <;> by_cases hp : pi = pj <;>
          simp [blockDiagonal_apply, realJordanBlock2_apply, hp]
      · simp
    · rw [h1 pj, map_add, map_smul, map_smul]
      rcases i with ⟨ki, pi⟩ | qi
      · rcases (by omega : ki = 0 ∨ ki = 1) with rfl | rfl <;> by_cases hp : pi = pj <;>
          simp [blockDiagonal_apply, realJordanBlock2_apply, hp]
      · simp
  · rw [hm qj, map_smul]; rcases i with ⟨ki, pi⟩ | qi
    · simp
    · by_cases hq : qi = qj <;> simp [hq]

private lemma exists_unreindexed_realJordanBasis :
    ∀ (n : ℕ) {W : Type u} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W],
      Module.finrank ℝ W = n → ∀ {S : Module.End ℝ W}, S.IsSemisimple → Function.Injective S →
      ∃ (ℓ s : ℕ) (a b : Fin ℓ → ℝ) (mu : Fin s → ℝ)
        (b₀ : Module.Basis ((Fin 2 × Fin ℓ) ⊕ Fin s) ℝ W),
        (∀ p, 0 < b p) ∧ (∀ q, mu q ≠ 0) ∧
        (∀ p, S (b₀ (Sum.inl (0, p))) = a p • b₀ (Sum.inl (0, p)) - b p • b₀ (Sum.inl (1, p))) ∧
        (∀ p, S (b₀ (Sum.inl (1, p))) = b p • b₀ (Sum.inl (0, p)) + a p • b₀ (Sum.inl (1, p))) ∧
        (∀ q, S (b₀ (Sum.inr q)) = mu q • b₀ (Sum.inr q)) := by
  intro n; induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro W _ _ _ hn S hss hinj
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0,
      (Module.finBasisOfFinrankEq ℝ W hn).reindex (finRealJordanEquiv 0 0).symm,
      fun p ↦ p.elim0, fun q ↦ q.elim0, fun p ↦ p.elim0, fun p ↦ p.elim0, fun q ↦ q.elim0⟩
  · have : Nontrivial W := Module.nontrivial_of_finrank_pos (hn ▸ hn_pos)
    let p : ℝ[X] := minpoly ℝ S
    have hp_monic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral S)
    have hp_deg_pos : 0 < p.natDegree := LinearMap.natDegree_minpoly_pos S
    have hpC_deg : (p.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
      exact Polynomial.degree_ne_of_natDegree_ne hp_deg_pos.ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p.map (algebraMap ℝ ℂ)) hpC_deg
    have hz_aeval : Polynomial.aeval z p = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
    by_cases hz_im : z.im = 0
    · let r₀ : ℝ := z.re; have hz_eq : z = algebraMap ℝ ℂ r₀ := Complex.ext rfl hz_im
      have hp_root : p.IsRoot r₀ := (algebraMap ℝ ℂ).injective <| by
        have h1 : Polynomial.aeval (algebraMap ℝ ℂ r₀) p = 0 := hz_eq ▸ hz_aeval
        rw [Polynomial.aeval_algebraMap_apply] at h1; simpa using h1
      obtain ⟨q, hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hp_root
      have hq_ne : q ≠ 0 := fun h0 ↦ hp_monic.ne_zero (by simp [hq_eq, h0])
      have hq_deg : q.natDegree < p.natDegree := by
        have hd := Polynomial.natDegree_mul (X_sub_C_ne_zero r₀) hq_ne
        rw [← hq_eq, Polynomial.natDegree_X_sub_C] at hd; omega
      have haev_q_ne : Polynomial.aeval S q ≠ 0 := fun h0 ↦
        absurd (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℝ S h0) hq_ne) hq_deg.not_ge
      obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp haev_q_ne
      let v : W := Polynomial.aeval S q w; have hv_ne : v ≠ 0 := hw
      have hSv : S v = r₀ • v := by
        have hX : Polynomial.aeval S (X - C r₀) = S - r₀ • (1 : Module.End ℝ W) := by
          simp [Algebra.algebraMap_eq_smul_one]
        have h0 : (S - r₀ • (1 : Module.End ℝ W)) v = 0 := by
          rw [← hX, ← mul_apply_eq_comp, ← map_mul, ← hq_eq, minpoly.aeval, LinearMap.zero_apply]
        exact sub_eq_zero.mp (by simpa [LinearMap.sub_apply] using h0)
      have hr₀_ne : r₀ ≠ 0 := fun hr0 ↦ hv_ne <| hinj <| by rw [hSv, hr0, zero_smul, map_zero]
      let U₁ : Submodule ℝ W := ℝ ∙ v
      have hU₁_inv : U₁ ∈ S.invtSubmodule := by
        rw [Module.End.mem_invtSubmodule, Submodule.span_singleton_le_iff_mem,
          Submodule.mem_comap, hSv]
        exact Submodule.smul_mem U₁ r₀ (Submodule.mem_span_singleton_self v)
      obtain ⟨W', hW'_inv, hCompl⟩ := (Module.End.isSemisimple_iff.mp hss) U₁ hU₁_inv
      have hfin_W' : Module.finrank ℝ W' < n := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq U₁ W'
        rw [codisjoint_iff.mp hCompl.codisjoint, disjoint_iff.mp hCompl.disjoint,
          finrank_top, finrank_bot, add_zero, hn, finrank_span_singleton hv_ne] at hsup; omega
      have hS'_inj : Function.Injective (S.restrict hW'_inv) := fun x y hxy ↦
        Subtype.ext (hinj (congrArg Subtype.val hxy))
      obtain ⟨ℓ', s', a', b', mu', bas', hb', hmu', h0', h1', hm'⟩ :=
        ih (Module.finrank ℝ W') hfin_W' rfl (hss.restrict hW'_inv) hS'_inj
      let b₁ := (Module.Basis.singleton (Fin 1) ℝ).map
        (LinearEquiv.toSpanNonzeroSingleton ℝ W v hv_ne)
      have hb₁_0 : (b₁ 0 : W) = v := by
        simp only [b₁, Module.Basis.map_apply, Module.Basis.singleton_apply]; exact one_smul ℝ v
      let bsum := (b₁.prod bas').map (Submodule.prodEquivOfIsCompl U₁ W' hCompl)
      have hbsum_inl : bsum (Sum.inl 0) = v := by simp [bsum, hb₁_0]
      have hbsum_inr : ∀ idx, bsum (Sum.inr idx) = (bas' idx : W) := fun idx ↦ by simp [bsum]
      let b₀ := bsum.reindex (sumFin1Equiv ℓ' s')
      refine ⟨ℓ', s' + 1, a', b', Fin.cons r₀ mu', b₀, hb', fun q ↦ Fin.cases hr₀_ne hmu' q,
        ?_, ?_, ?_⟩
      · intro idx; simp only [b₀, Module.Basis.reindex_apply, sumFin1Equiv_symm_inl, hbsum_inr]
        exact congrArg Subtype.val (h0' idx)
      · intro idx; simp only [b₀, Module.Basis.reindex_apply, sumFin1Equiv_symm_inl, hbsum_inr]
        exact congrArg Subtype.val (h1' idx)
      · intro q; refine Fin.cases ?_ (fun q' ↦ ?_) q
        · simp only [b₀, Module.Basis.reindex_apply, sumFin1Equiv_symm_inr_zero, hbsum_inl,
            Fin.cons_zero, hSv]
        · simp only [b₀, Module.Basis.reindex_apply, sumFin1Equiv_symm_inr_succ, hbsum_inr,
            Fin.cons_succ]; exact congrArg Subtype.val (hm' q')
    · let a₀ : ℝ := z.re; let b₀_val : ℝ := |z.im|
      have hb₀_pos : 0 < b₀_val := abs_pos.mpr hz_im; have hb₀_ne : b₀_val ≠ 0 := hb₀_pos.ne'
      let g : ℝ[X] := (X - C a₀) ^ 2 + C (b₀_val ^ 2)
      have hg_eq : g = X ^ 2 + (-(C (2 * a₀) * X) + C (a₀ ^ 2 + b₀_val ^ 2)) := by
        simp only [g, map_add, map_mul, map_pow, map_ofNat]; ring
      have hg_monic : g.Monic := by
        rw [hg_eq]
        refine Polynomial.monic_X_pow_add ((Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_))
        · exact (Polynomial.degree_neg _).trans_lt
            ((Polynomial.degree_C_mul_X_le _).trans_lt (by norm_num))
        · exact Polynomial.degree_C_le.trans_lt (by norm_num)
      have hg_deg : g.natDegree = 2 := by rw [hg_eq]; compute_degree!
      have hg_aeval_z : Polynomial.aeval z g = 0 := by
        simp only [g, map_add, map_pow, map_sub, aeval_X, aeval_C]
        have hsub : z - algebraMap ℝ ℂ a₀ = ⟨0, z.im⟩ := by apply Complex.ext <;> simp [a₀]
        have hsq1 : (⟨0, z.im⟩ : ℂ) ^ 2 = -((algebraMap ℝ ℂ z.im) ^ 2) := by
          apply Complex.ext <;> simp [sq]
        have hsq2 : ((algebraMap ℝ ℂ) b₀_val) ^ 2 = ((algebraMap ℝ ℂ) z.im) ^ 2 := by
          rw [← map_pow, ← map_pow]; congr 1; exact sq_abs z.im
        rw [hsub, hsq1, hsq2, neg_add_cancel]
      have hg_dvd : g ∣ p := by
        rw [← Polynomial.modByMonic_eq_zero_iff_dvd hg_monic]; set r := p %ₘ g; by_contra hr_ne
        have hg_ne1 : g ≠ 1 := fun hg1 ↦ by rw [hg1, Polynomial.natDegree_one] at hg_deg; omega
        have hr_deg : r.natDegree < 2 :=
          hg_deg ▸ Polynomial.natDegree_modByMonic_lt p hg_monic hg_ne1
        have hr_form : r = C (r.coeff 1) * X + C (r.coeff 0) := by
          ext (_ | _ | k); · simp
          · simp
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k + 2)]
        have haev_r : Polynomial.aeval z r = 0 := by
          have h := congrArg (Polynomial.aeval z) (Polynomial.modByMonic_add_div p g)
          rw [map_add, map_mul, hg_aeval_z, zero_mul, add_zero, hz_aeval] at h; exact h
        rw [hr_form, map_add, map_mul, aeval_X, aeval_C, aeval_C] at haev_r
        have him := congrArg Complex.im haev_r; simp at him
        have hc1 : r.coeff 1 = 0 := him.resolve_right hz_im
        rw [hc1, map_zero, zero_mul, zero_add] at haev_r
        have hc0 : r.coeff 0 = 0 := (algebraMap ℝ ℂ).injective (by simpa using haev_r)
        exact hr_ne (by rw [hr_form, hc1, hc0]; simp)
      obtain ⟨q, hq_eq⟩ := hg_dvd
      have hq_ne : q ≠ 0 := fun h0 ↦ hp_monic.ne_zero (by simp [hq_eq, h0])
      have hq_deg : q.natDegree < p.natDegree := by
        have hd := Polynomial.natDegree_mul hg_monic.ne_zero hq_ne
        rw [← hq_eq, hg_deg] at hd; omega
      have haev_q_ne : Polynomial.aeval S q ≠ 0 := fun h0 ↦
        absurd (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℝ S h0) hq_ne) hq_deg.not_ge
      obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp haev_q_ne
      let u₁ : W := Polynomial.aeval S q w; have hu₁_ne : u₁ ≠ 0 := hw
      let A : Module.End ℝ W := S - a₀ • 1
      have hAu₁_sq : (A ^ 2) u₁ + (b₀_val ^ 2) • u₁ = 0 := by
        have hgS : Polynomial.aeval S g = A ^ 2 + (b₀_val ^ 2) • (1 : Module.End ℝ W) := by
          simp only [g, A, map_add, map_pow, map_sub, aeval_X, aeval_C,
            Algebra.algebraMap_eq_smul_one, smul_pow, one_pow]
        have h0 : Polynomial.aeval S g u₁ = 0 := by
          rw [← mul_apply_eq_comp, ← map_mul, ← hq_eq, minpoly.aeval, LinearMap.zero_apply]
        rwa [hgS, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self] at h0
      let u₂ : W := (-b₀_val⁻¹) • (A u₁)
      have hAu₁ : A u₁ = -(b₀_val • u₂) := by simp [u₂, smul_smul, mul_inv_cancel₀ hb₀_ne]
      have hSu₁ : S u₁ = a₀ • u₁ - b₀_val • u₂ := by
        have h : S u₁ - a₀ • u₁ = -(b₀_val • u₂) := by simpa [A, LinearMap.sub_apply] using hAu₁
        rw [sub_eq_iff_eq_add] at h; rw [h, sub_eq_add_neg, add_comm]
      have hAu₂ : A u₂ = b₀_val • u₁ := by
        have hsq : (A ^ 2) u₁ = -((b₀_val ^ 2) • u₁) := eq_neg_of_add_eq_zero_left hAu₁_sq
        have h1 : A u₂ = (-b₀_val⁻¹) • ((A ^ 2) u₁) := by simp [u₂, sq, mul_apply_eq_comp]
        rw [h1, hsq, smul_neg, neg_smul, neg_neg, smul_smul, sq, ← mul_assoc,
          inv_mul_cancel₀ hb₀_ne, one_mul]
      have hSu₂ : S u₂ = b₀_val • u₁ + a₀ • u₂ :=
        sub_eq_iff_eq_add.mp (by simpa [A, LinearMap.sub_apply] using hAu₂)
      let vec2 : Fin 2 → W := ![u₁, u₂]
      have hlin : LinearIndependent ℝ vec2 := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        rw [Fin.sum_univ_two] at hc; dsimp [vec2] at hc
        have hAc : c 0 • u₂ = c 1 • u₁ := by
          have h1 : A (c 0 • u₁ + c 1 • u₂) = 0 := by rw [hc, map_zero]
          rw [map_add, map_smul, map_smul, hAu₁, hAu₂] at h1
          have h2 := congrArg (b₀_val⁻¹ • ·) h1
          simp only [smul_add, smul_neg, smul_smul, smul_zero] at h2
          have h3 : b₀_val⁻¹ * (c 0 * b₀_val) = c 0 := by field_simp [hb₀_ne]
          have h4 : b₀_val⁻¹ * (c 1 * b₀_val) = c 1 := by field_simp [hb₀_ne]
          rw [h3, h4] at h2; exact eq_of_neg_add_eq_zero h2
        have hcomb : (c 0 ^ 2 + c 1 ^ 2) • u₁ = 0 := by
          have h0 := congrArg (c 0 • ·) hc
          rwa [smul_add, smul_zero, smul_comm (c 0) (c 1) u₂, hAc, smul_smul, smul_smul,
            ← sq, ← sq, ← add_smul] at h0
        have hsum_sq : c 0 ^ 2 + c 1 ^ 2 = 0 := (smul_eq_zero.mp hcomb).resolve_right hu₁_ne
        intro i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
      let U₂ : Submodule ℝ W := Submodule.span ℝ (Set.range vec2)
      have hu₁_mem : u₁ ∈ U₂ := Submodule.subset_span ⟨0, rfl⟩
      have hu₂_mem : u₂ ∈ U₂ := Submodule.subset_span ⟨1, rfl⟩
      have hU₂_inv : U₂ ∈ S.invtSubmodule := by
        rw [Module.End.mem_invtSubmodule, Submodule.span_le]; rintro _ ⟨i, rfl⟩
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · change S u₁ ∈ U₂; rw [hSu₁]
          exact U₂.sub_mem (U₂.smul_mem a₀ hu₁_mem) (U₂.smul_mem b₀_val hu₂_mem)
        · change S u₂ ∈ U₂; rw [hSu₂]
          exact U₂.add_mem (U₂.smul_mem b₀_val hu₁_mem) (U₂.smul_mem a₀ hu₂_mem)
      obtain ⟨W', hW'_inv, hCompl⟩ := (Module.End.isSemisimple_iff.mp hss) U₂ hU₂_inv
      let b₂ : Module.Basis (Fin 2) ℝ U₂ := Module.Basis.span hlin
      have hb₂_0 : (b₂ 0 : W) = u₁ := Module.Basis.coe_span_apply hlin 0
      have hb₂_1 : (b₂ 1 : W) = u₂ := Module.Basis.coe_span_apply hlin 1
      have hfin_W' : Module.finrank ℝ W' < n := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq U₂ W'
        rw [codisjoint_iff.mp hCompl.codisjoint, disjoint_iff.mp hCompl.disjoint,
          finrank_top, finrank_bot, add_zero, hn, Module.finrank_eq_card_basis b₂,
          Fintype.card_fin] at hsup; omega
      have hS'_inj : Function.Injective (S.restrict hW'_inv) := fun x y hxy ↦
        Subtype.ext (hinj (congrArg Subtype.val hxy))
      obtain ⟨ℓ', s', a', b', mu', bas', hb', hmu', h0', h1', hm'⟩ :=
        ih (Module.finrank ℝ W') hfin_W' rfl (hss.restrict hW'_inv) hS'_inj
      let bsum := (b₂.prod bas').map (Submodule.prodEquivOfIsCompl U₂ W' hCompl)
      have hbsum_inl0 : bsum (Sum.inl 0) = u₁ := by simp [bsum, hb₂_0]
      have hbsum_inl1 : bsum (Sum.inl 1) = u₂ := by simp [bsum, hb₂_1]
      have hbsum_inr : ∀ idx, bsum (Sum.inr idx) = (bas' idx : W) := fun idx ↦ by simp [bsum]
      let b_out := bsum.reindex (sumFin2Equiv ℓ' s')
      refine ⟨ℓ' + 1, s', Fin.cons a₀ a', Fin.cons b₀_val b', mu', b_out,
        fun idx ↦ Fin.cases hb₀_pos hb' idx, hmu', ?_, ?_, ?_⟩
      · intro idx; refine Fin.cases ?_ (fun p' ↦ ?_) idx
        · simp only [b_out, Module.Basis.reindex_apply, sumFin2Equiv_symm_inl_zero, hbsum_inl0,
            hbsum_inl1, Fin.cons_zero, hSu₁]
        · simp only [b_out, Module.Basis.reindex_apply, sumFin2Equiv_symm_inl_succ, hbsum_inr,
            Fin.cons_succ]; exact congrArg Subtype.val (h0' p')
      · intro idx; refine Fin.cases ?_ (fun p' ↦ ?_) idx
        · simp only [b_out, Module.Basis.reindex_apply, sumFin2Equiv_symm_inl_zero, hbsum_inl0,
            hbsum_inl1, Fin.cons_zero, hSu₂]
        · simp only [b_out, Module.Basis.reindex_apply, sumFin2Equiv_symm_inl_succ, hbsum_inr,
            Fin.cons_succ]; exact congrArg Subtype.val (h1' p')
      · intro q'; simp only [b_out, Module.Basis.reindex_apply, sumFin2Equiv_symm_inr, hbsum_inr]
        exact congrArg Subtype.val (hm' q')

/-- Every finite-dimensional real vector space `W` equipped with a semisimple injective linear
endomorphism `S` admits a basis in which the matrix of `S` is `realJordanCore ℓ s a b mu`. -/
theorem exists_basis_toMatrix_eq_realJordanCore
    {W : Type u} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {S : Module.End ℝ W} (hss : S.IsSemisimple) (hinj : Function.Injective S) :
    ∃ (ℓ s : ℕ) (_ : Module.finrank ℝ W = 2 * ℓ + s) (a b : Fin ℓ → ℝ) (mu : Fin s → ℝ)
      (bW : Module.Basis (Fin (2 * ℓ + s)) ℝ W), (∀ p, 0 < b p) ∧ (∀ q, mu q ≠ 0) ∧
      LinearMap.toMatrix bW bW S = realJordanCore ℓ s a b mu := by
  obtain ⟨ℓ, s, a, b, mu, b₀, hb, hmu, h0, h1, hm⟩ :=
    exists_unreindexed_realJordanBasis (Module.finrank ℝ W) rfl hss hinj
  let bW : Module.Basis (Fin (2 * ℓ + s)) ℝ W := b₀.reindex (finRealJordanEquiv ℓ s)
  have hdim : Module.finrank ℝ W = 2 * ℓ + s := by
    rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
  refine ⟨ℓ, s, hdim, a, b, mu, bW, hb, hmu, ?_⟩
  have hmat₀ := toMatrix_eq_fromBlocks_of_action b₀ S h0 h1 hm
  ext i j; rw [LinearMap.toMatrix_apply, realJordanCore, reindex_apply, submatrix_apply, ← hmat₀,
    LinearMap.toMatrix_apply]
  simp [bW, Module.Basis.repr_reindex]

/-! ### 4. Real Jordan canonical form of complex-diagonalizable matrices and 3x3 witness -/

/-- Real Jordan canonical form of a complex-diagonalizable matrix `G : Matrix (Fin d) (Fin d) ℝ`:
produces nonnegative integers `ℓ, s` with `G.rank = 2 * ℓ + s`, block parameters `a, b : Fin ℓ → ℝ`
(`b p > 0`) and `mu : Fin s → ℝ` (`mu q ≠ 0`), a core block decomposition
`D : CoreBlockDecomp G G.rank (d - G.rank)` whose core block `D.Ω₁₁` is `realJordanCore ℓ s a b mu`
(up to index cast `G.rank = 2 * ℓ + s`), invertible `Y : Matrix (Fin d) (Fin d) ℝ`, and block
matrix `Ω : Matrix (Fin d) (Fin d) ℝ` satisfying `G = Y * Ω * Y⁻¹` together with the complex
characteristic polynomial factorization counting conjugate eigenvalue pairs and real eigenvalues. -/
theorem exists_realJordanForm_of_isComplexDiagonalizable {d : ℕ}
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : IsComplexDiagonalizable G) :
    ∃ (ℓ s : ℕ) (hr : G.rank = 2 * ℓ + s) (a b : Fin ℓ → ℝ) (mu : Fin s → ℝ)
      (D : CoreBlockDecomp G G.rank (d - G.rank)) (Y Ω : Matrix (Fin d) (Fin d) ℝ),
      (∀ p, 0 < b p) ∧ (∀ q, mu q ≠ 0) ∧
      D.Ω₁₁ = Matrix.reindex (finCongr hr.symm) (finCongr hr.symm) (realJordanCore ℓ s a b mu) ∧
      IsUnit Y ∧ Y = (partitionCols D.Y₁ D.Y₂).submatrix id
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le G.rank_le_width))).symm ∧
      Ω = Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le G.rank_le_width)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le G.rank_le_width)))
        (partitionDiag D.Ω₁₁) ∧
      G = Y * Ω * Y⁻¹ ∧
      (G.map (algebraMap ℝ ℂ)).charpoly =
        (∏ p : Fin ℓ, (X - C (⟨a p, b p⟩ : ℂ)) * (X - C (⟨a p, -b p⟩ : ℂ))) *
          (∏ q : Fin s, (X - C (mu q : ℂ))) * X ^ (d - G.rank) := by
  have hss : Module.End.IsSemisimple G.mulVecLin := isComplexDiagonalizable_iff_isSemisimple.mp hG
  have hdisj := disjoint_range_ker_of_isSemisimple hss
  let U : Submodule ℝ (Fin d → ℝ) := LinearMap.range G.mulVecLin
  let K : Submodule ℝ (Fin d → ℝ) := LinearMap.ker G.mulVecLin
  have hfin_add : G.rank + Module.finrank ℝ K = d := by
    simpa [U, K, Matrix.rank] using LinearMap.finrank_range_add_finrank_ker G.mulVecLin
  have hU_inv : U ∈ Module.End.invtSubmodule G.mulVecLin := by
    rw [Module.End.mem_invtSubmodule]; intro x _; exact ⟨x, rfl⟩
  let S : Module.End ℝ U := G.mulVecLin.restrict hU_inv
  have hS_inj : Function.Injective S := by
    intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h; ext1
    have hsub_K : u₁ - u₂ ∈ K := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact congrArg Subtype.val h
    have hbot : U ⊓ K = ⊥ := disjoint_iff.mp hdisj
    exact sub_eq_zero.mp
      ((Submodule.mem_bot ℝ).mp (hbot ▸ Submodule.mem_inf.mpr ⟨U.sub_mem hu₁ hu₂, hsub_K⟩))
  obtain ⟨ℓ, s, hdim, a, b, mu, bU₀, hb, hmu, hmatS⟩ :=
    exists_basis_toMatrix_eq_realJordanCore (hss.restrict hU_inv) hS_inj
  have hr : G.rank = 2 * ℓ + s := hdim
  let bU : Module.Basis (Fin G.rank) ℝ U := bU₀.reindex (finCongr hr.symm)
  let bK : Module.Basis (Fin (d - G.rank)) ℝ K := Module.finBasisOfFinrankEq ℝ K (by omega)
  obtain ⟨D, hD_mat⟩ := exists_coreBlockDecomp_of_basis_range hdisj hU_inv bU bK
  have hΩ₁₁_eq : D.Ω₁₁ = Matrix.reindex (finCongr hr.symm) (finCongr hr.symm)
      (realJordanCore ℓ s a b mu) := by
    rw [hD_mat, ← hmatS]; ext i j; simp [bU, LinearMap.toMatrix_apply, Module.Basis.repr_reindex]
  let e_d : Fin G.rank ⊕ Fin (d - G.rank) ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le G.rank_le_width))
  let Y : Matrix (Fin d) (Fin d) ℝ := (partitionCols D.Y₁ D.Y₂).submatrix id e_d.symm
  let W : Matrix (Fin d) (Fin d) ℝ := (partitionRows D.W₁ D.W₂).submatrix e_d.symm id
  let Ω : Matrix (Fin d) (Fin d) ℝ := Matrix.reindex e_d e_d (partitionDiag D.Ω₁₁)
  have hYW_d : Y * W = 1 := (Matrix.submatrix_mul_equiv _ _ _ e_d.symm _).trans
    (by rw [D.partitionCols_mul_partitionRows]; rfl)
  have hWY_d : W * Y = 1 := (Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _).trans
    (by rw [D.partitionRows_mul_partitionCols, Matrix.submatrix_one_equiv])
  have hY_unit : IsUnit Y := ⟨⟨Y, W, hYW_d, hWY_d⟩, rfl⟩
  have hY_inv : Y⁻¹ = W := Matrix.inv_eq_right_inv hYW_d
  have hG_sim : G = Y * Ω * Y⁻¹ := by
    rw [hY_inv]
    have h1 : Y * Ω = (partitionCols D.Y₁ D.Y₂ * partitionDiag D.Ω₁₁).submatrix id e_d.symm :=
      Matrix.submatrix_mul_equiv _ _ id e_d.symm e_d.symm
    have h2 : Y * Ω * W =
        (partitionCols D.Y₁ D.Y₂ * partitionDiag D.Ω₁₁ * partitionRows D.W₁ D.W₂).submatrix
          id id := by rw [h1]; exact Matrix.submatrix_mul_equiv _ _ id e_d.symm id
    rw [h2, D.partition_eq]; rfl
  have hchar : (G.map (algebraMap ℝ ℂ)).charpoly =
      (∏ p : Fin ℓ, (X - C (⟨a p, b p⟩ : ℂ)) * (X - C (⟨a p, -b p⟩ : ℂ))) *
        (∏ q : Fin s, (X - C (mu q : ℂ))) * X ^ (d - G.rank) := by
    have hG_char : G.charpoly = Ω.charpoly := by
      rw [hG_sim, hY_inv, Matrix.charpoly_mul_comm (Y * Ω) W, ← Matrix.mul_assoc, hWY_d,
        Matrix.one_mul]
    have hΩ_char : Ω.charpoly = (realJordanCore ℓ s a b mu).charpoly * X ^ (d - G.rank) := by
      rw [Matrix.charpoly_reindex, partitionDiag_def, Matrix.charpoly_fromBlocks_zero₁₂,
        Matrix.charpoly_zero, Fintype.card_fin, hΩ₁₁_eq, Matrix.charpoly_reindex]
    rw [Matrix.charpoly_map, hG_char, hΩ_char, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, ← Matrix.charpoly_map, charpoly_map_realJordanCore]
  exact ⟨ℓ, s, hr, a, b, mu, D, Y, Ω, hb, hmu, hΩ₁₁_eq, hY_unit, rfl, rfl, hG_sim, hchar⟩

/-- Concrete $3 \times 3$ singular real rotation-dilation matrix of rank $2$, formed from
`realJordanBlock2 (1 / 2) (1 / 2)` and a $1 \times 1$ zero block. -/
noncomputable def exampleRotationFin3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.reindex (@finSumFinEquiv 2 1) (@finSumFinEquiv 2 1)
    (Matrix.fromBlocks (realJordanBlock2 (1 / 2) (1 / 2)) 0 0 (0 : Matrix (Fin 1) (Fin 1) ℝ))
/-- Definitional unfolding of `exampleRotationFin3`. -/
theorem exampleRotationFin3_def : exampleRotationFin3 =
    Matrix.reindex (@finSumFinEquiv 2 1) (@finSumFinEquiv 2 1)
      (Matrix.fromBlocks (realJordanBlock2 (1 / 2) (1 / 2)) 0 0
        (0 : Matrix (Fin 1) (Fin 1) ℝ)) := by rfl
/-- Concrete non-degenerate $3 \times 3$ witness `exampleRotationFin3` satisfying
`IsComplexDiagonalizable`, `¬ IsDiagonalizable`, and `0 < rank < 3` (`rank = 2`). -/
theorem example_rank2_rotation_fin3 :
    IsComplexDiagonalizable exampleRotationFin3 ∧ ¬ exampleRotationFin3.IsDiagonalizable ∧
      exampleRotationFin3.rank = 2 ∧ 0 < exampleRotationFin3.rank ∧
      exampleRotationFin3.rank < 3 := by
  have hCD : IsComplexDiagonalizable exampleRotationFin3 := by
    rw [isComplexDiagonalizable_iff]
    have hmap : exampleRotationFin3.map (algebraMap ℝ ℂ) =
        Matrix.reindex (@finSumFinEquiv 2 1) (@finSumFinEquiv 2 1)
          (Matrix.fromBlocks ((realJordanBlock2 (1 / 2) (1 / 2)).map (algebraMap ℝ ℂ)) 0 0
            (0 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      ext i j; simp only [exampleRotationFin3, reindex_apply, submatrix_apply, map_apply]
      rcases (@finSumFinEquiv 2 1).symm i with i₁ | i₂ <;>
        rcases (@finSumFinEquiv 2 1).symm j with j₁ | j₂ <;> simp
    rw [hmap, Matrix.isDiagonalizable_reindex_iff, Matrix.isDiagonalizable_fromBlocks_zero_iff]
    exact ⟨isComplexDiagonalizable_iff.mp
      (isComplexDiagonalizable_realJordanBlock2 (by norm_num)), Matrix.isDiagonalizable_zero⟩
  have hnRD : ¬ exampleRotationFin3.IsDiagonalizable := by
    rw [exampleRotationFin3_def, Matrix.isDiagonalizable_reindex_iff,
      Matrix.isDiagonalizable_fromBlocks_zero_iff]
    rintro ⟨hJ, _⟩; exact not_isDiagonalizable_realJordanBlock2 (by norm_num) hJ
  let e₂ : Fin 3 → ℝ := Pi.single (2 : Fin 3) (1 : ℝ)
  have he0 : (@finSumFinEquiv 2 1).symm (0 : Fin 3) = Sum.inl 0 := by decide
  have he1 : (@finSumFinEquiv 2 1).symm (1 : Fin 3) = Sum.inl 1 := by decide
  have he2 : (@finSumFinEquiv 2 1).symm (2 : Fin 3) = Sum.inr 0 := by decide
  have hker : LinearMap.ker exampleRotationFin3.mulVecLin = (ℝ ∙ e₂) := by
    ext x; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]; constructor
    · intro hx; have h0 := congrFun hx 0; have h1 := congrFun hx 1
      simp [exampleRotationFin3, mulVec, dotProduct, Fin.sum_univ_three, he0, he1, he2] at h0 h1
      have hx0 : x 0 = 0 := by linarith
      have hx1 : x 1 = 0 := by linarith
      refine ⟨x 2, ?_⟩; ext i
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp [e₂, hx0, hx1]
    · rintro ⟨c, rfl⟩; rw [map_smul, mulVecLin_apply]
      have hmul0 : exampleRotationFin3 *ᵥ e₂ = 0 := by
        ext i; rw [mulVec_single_one]
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
          simp [exampleRotationFin3, he0, he1, he2]
      rw [hmul0, smul_zero]
  have hrank : exampleRotationFin3.rank = 2 := by
    have hadd := LinearMap.finrank_range_add_finrank_ker exampleRotationFin3.mulVecLin
    have he2_ne : e₂ ≠ 0 := fun h ↦ by have h2 := congrFun h 2; simp [e₂] at h2
    rw [hker, finrank_span_singleton he2_ne, Module.finrank_fin_fun] at hadd
    change exampleRotationFin3.rank + 1 = 3 at hadd; omega
  exact ⟨hCD, hnRD, hrank, by omega, by omega⟩

end Papers.arxiv_2012_12615
