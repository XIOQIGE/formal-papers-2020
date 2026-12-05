module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Khojasteh Salkuyeh, "A new iterative
   method for solving a class of two-by-two block complex linear systems", arXiv:2011.06818v2,
   https://arxiv.org/abs/2011.06818. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Papers.arxiv_2011_06818.Discretization

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Real 2x2-Block Reformulation, PRESB Preconditioner, and 4x4 Real System

Formalization of the real 2x2-block saddle-point reformulation, the PRESB preconditioner and its
`[1 / 2, 1]` spectral inclusion, the equivalent 4x4 real block reformulation, and the Galerkin
finite element specializations and concrete witness from
`ASSS-Rev.tex` (`arXiv:2011.06818v2`), proved under standard Lean axioms.

## Main declarations

- **2x2 real block form and PRESB preconditioner**: `presbE`, `presbF`, `realTwoBlockMatrix`,
  `complexToRealPair`, `realPairToComplex`, `realTwoBlockRhs`, `complexTwoBlock_iff_realTwoBlock`,
  `presbPrecond`, `isUnit_presbPrecond`, `presbPrecond_genEigenvalue_mem_Icc`,
  `presbPrecond_complexEigenvalue_mem_Icc`, `presbPrecond_spectrum_subset`, `presbInnerS`,
  `posDef_presbInnerS`.
- **4x4 real block reformulation**: `asssRealMatrix`, `asssRealVec`, `asssRealRhs`,
  `isSymm_asssRealMatrix`, `asssRealSystem_iff_complexTwoBlock`, `asssRealSystem_iff_realTwoBlock`,
  `isUnit_asssRealMatrix`.
- **Galerkin specializations and witness**: `galerkin_kktSystem_iff_isMinimizer`,
  `galerkin_presbPrecond_spectrum_subset`, `galerkin_asssRealSystem_iff_complexTwoBlock`,
  `exists_galerkin_ocp_witness`.

## Source correspondence

- `ASSS-Rev.tex` (`arXiv:2011.06818v2`), Section 1 (Eqs. (6)–(8)) and Section 2 (Eq. (9)).
-/

@[expose] public section

open Matrix Polynomial
open scoped ComplexOrder

namespace Papers.arxiv_2011_06818

section Helpers

variable {I : Type*}

private lemma coupling_sub_eq_add (M K : Matrix I I ℝ) (ω : ℝ) :
    K.map Complex.ofReal - (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal) =
      K.map Complex.ofReal + (Complex.I * ((-ω : ℝ) : ℂ)) • (M.map Complex.ofReal) := by
  simp [sub_eq_add_neg, neg_smul]

variable [Fintype I]

private lemma map_ofReal_mulVec (A : Matrix I I ℝ) (x : I → ℝ) :
    (A.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ x) = Complex.ofReal ∘ (A *ᵥ x) := by
  ext i; exact (Complex.ofRealHom.map_mulVec A x i).symm

private lemma map_ofReal_mulVec_re (A : Matrix I I ℝ) (z : I → ℂ) (i : I) :
    ((A.map Complex.ofReal *ᵥ z) i).re = (A *ᵥ fun j ↦ (z j).re) i := by simp [mulVec, dotProduct]

private lemma map_ofReal_mulVec_im (A : Matrix I I ℝ) (z : I → ℂ) (i : I) :
    ((A.map Complex.ofReal *ᵥ z) i).im = (A *ᵥ fun j ↦ (z j).im) i := by simp [mulVec, dotProduct]

private lemma coupling_re (M K : Matrix I I ℝ) (s : ℝ) (z : I → ℂ) (i : I) :
    (((K.map Complex.ofReal + (Complex.I * (s : ℂ)) • (M.map Complex.ofReal)) *ᵥ z) i).re =
      (K *ᵥ (fun j ↦ (z j).re) - s • (M *ᵥ (fun j ↦ (z j).im))) i := by
  rw [add_mulVec, smul_mulVec, Pi.add_apply, Complex.add_re, map_ofReal_mulVec_re, Pi.smul_apply,
    smul_eq_mul, Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, map_ofReal_mulVec_im]; simp [sub_eq_add_neg]

private lemma coupling_im (M K : Matrix I I ℝ) (s : ℝ) (z : I → ℂ) (i : I) :
    (((K.map Complex.ofReal + (Complex.I * (s : ℂ)) • (M.map Complex.ofReal)) *ᵥ z) i).im =
      (K *ᵥ (fun j ↦ (z j).im) + s • (M *ᵥ (fun j ↦ (z j).re))) i := by
  rw [add_mulVec, smul_mulVec, Pi.add_apply, Complex.add_im, map_ofReal_mulVec_im, Pi.smul_apply,
    smul_eq_mul, Complex.mul_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, map_ofReal_mulVec_re]; simp

private lemma complexQuadForm_add_smul {A B : Matrix I I ℝ} (c : ℝ) (u : I → ℂ) :
    Matrix.complexQuadForm (A + c • B) u =
      Matrix.complexQuadForm A u + c * Matrix.complexQuadForm B u := by
  rw [Matrix.complexQuadForm_def, Matrix.complexQuadForm_def, Matrix.complexQuadForm_def,
    show (A + c • B).map Complex.ofReal = A.map Complex.ofReal + (c : ℂ) • B.map Complex.ofReal
      from by ext i j; simp, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul]

private lemma inv_mulVec_cancel_left_of_isUnit [DecidableEq I] {A : Matrix I I ℂ} (hA : IsUnit A)
    (v : I → ℂ) : A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]

end Helpers

/-! ### 1. Real 2x2-Block System and PRESB Preconditioner -/

section RealTwoBlockDefs

variable {I : Type*}

/-- The block-diagonal real matrix `E = [[M, 0], [0, M]]` on `I ⊕ I`. -/
def presbE (M : Matrix I I ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ := Matrix.fromBlocks M 0 0 M

theorem presbE_def (M : Matrix I I ℝ) : presbE M = Matrix.fromBlocks M 0 0 M := rfl
@[simp] theorem presbE_apply_inl_inl (M : Matrix I I ℝ) (i j : I) :
    presbE M (Sum.inl i) (Sum.inl j) = M i j := rfl
@[simp] theorem presbE_apply_inl_inr (M : Matrix I I ℝ) (i j : I) :
    presbE M (Sum.inl i) (Sum.inr j) = 0 := rfl
@[simp] theorem presbE_apply_inr_inl (M : Matrix I I ℝ) (i j : I) :
    presbE M (Sum.inr i) (Sum.inl j) = 0 := rfl
@[simp] theorem presbE_apply_inr_inr (M : Matrix I I ℝ) (i j : I) :
    presbE M (Sum.inr i) (Sum.inr j) = M i j := rfl

/-- Symmetry of `presbE M` when `M` is symmetric. -/
theorem isSymm_presbE {M : Matrix I I ℝ} (hM : M.IsSymm) : (presbE M).IsSymm := by
  rw [presbE_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, hM.eq, transpose_zero]

/-- The real off-diagonal coupling block `F = [[√ν K, -(√ν * ω) M], [(√ν * ω) M, √ν K]]`. -/
noncomputable def presbF (M K : Matrix I I ℝ) (ν ω : ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  Matrix.fromBlocks (Real.sqrt ν • K) (-(Real.sqrt ν * ω) • M)
    ((Real.sqrt ν * ω) • M) (Real.sqrt ν • K)

theorem presbF_def (M K : Matrix I I ℝ) (ν ω : ℝ) : presbF M K ν ω = Matrix.fromBlocks
    (Real.sqrt ν • K) (-(Real.sqrt ν * ω) • M) ((Real.sqrt ν * ω) • M) (Real.sqrt ν • K) := rfl
@[simp] theorem presbF_apply_inl_inl (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    presbF M K ν ω (Sum.inl i) (Sum.inl j) = Real.sqrt ν * K i j := rfl
@[simp] theorem presbF_apply_inl_inr (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    presbF M K ν ω (Sum.inl i) (Sum.inr j) = -(Real.sqrt ν * ω) * M i j := rfl
@[simp] theorem presbF_apply_inr_inl (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    presbF M K ν ω (Sum.inr i) (Sum.inl j) = (Real.sqrt ν * ω) * M i j := rfl
@[simp] theorem presbF_apply_inr_inr (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    presbF M K ν ω (Sum.inr i) (Sum.inr j) = Real.sqrt ν * K i j := rfl

/-- The 2x2 real block saddle-point matrix `[[E, Fᵀ], [F, -E]]` on `(I ⊕ I) ⊕ (I ⊕ I)`. -/
noncomputable def realTwoBlockMatrix (M K : Matrix I I ℝ) (ν ω : ℝ) :
    Matrix ((I ⊕ I) ⊕ (I ⊕ I)) ((I ⊕ I) ⊕ (I ⊕ I)) ℝ :=
  Matrix.fromBlocks (presbE M) (presbF M K ν ω)ᵀ (presbF M K ν ω) (-(presbE M))

theorem realTwoBlockMatrix_def (M K : Matrix I I ℝ) (ν ω : ℝ) : realTwoBlockMatrix M K ν ω =
    Matrix.fromBlocks (presbE M) (presbF M K ν ω)ᵀ (presbF M K ν ω) (-(presbE M)) := rfl
@[simp] theorem realTwoBlockMatrix_apply_inl_inl (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I ⊕ I) :
    realTwoBlockMatrix M K ν ω (Sum.inl i) (Sum.inl j) = presbE M i j := rfl
@[simp] theorem realTwoBlockMatrix_apply_inl_inr (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I ⊕ I) :
    realTwoBlockMatrix M K ν ω (Sum.inl i) (Sum.inr j) = (presbF M K ν ω)ᵀ i j := rfl
@[simp] theorem realTwoBlockMatrix_apply_inr_inl (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I ⊕ I) :
    realTwoBlockMatrix M K ν ω (Sum.inr i) (Sum.inl j) = presbF M K ν ω i j := rfl
@[simp] theorem realTwoBlockMatrix_apply_inr_inr (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I ⊕ I) :
    realTwoBlockMatrix M K ν ω (Sum.inr i) (Sum.inr j) = -(presbE M i j) := rfl

/-- Symmetry of `realTwoBlockMatrix` when `M` is symmetric. -/
theorem isSymm_realTwoBlockMatrix {M : Matrix I I ℝ} (hM : M.IsSymm) (K : Matrix I I ℝ)
    (ν ω : ℝ) : (realTwoBlockMatrix M K ν ω).IsSymm := by
  rw [realTwoBlockMatrix_def, Matrix.IsSymm, Matrix.fromBlocks_transpose, (isSymm_presbE hM).eq,
    transpose_transpose, transpose_neg, (isSymm_presbE hM).eq]

/-- Split a complex vector `z : I → ℂ` into `(Re z; Im z) : I ⊕ I → ℝ`. -/
def complexToRealPair (z : I → ℂ) : I ⊕ I → ℝ :=
  Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im)

theorem complexToRealPair_def (z : I → ℂ) :
    complexToRealPair z = Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im) := rfl
@[simp] theorem complexToRealPair_inl (z : I → ℂ) (i : I) :
    complexToRealPair z (Sum.inl i) = (z i).re := rfl
@[simp] theorem complexToRealPair_inr (z : I → ℂ) (i : I) :
    complexToRealPair z (Sum.inr i) = (z i).im := rfl

/-- Assemble a complex vector `I → ℂ` from a real pair `I ⊕ I → ℝ`. -/
def realPairToComplex (v : I ⊕ I → ℝ) : I → ℂ := fun i ↦ ⟨v (Sum.inl i), v (Sum.inr i)⟩

theorem realPairToComplex_def (v : I ⊕ I → ℝ) :
    realPairToComplex v = fun i ↦ ⟨v (Sum.inl i), v (Sum.inr i)⟩ := rfl
@[simp] theorem realPairToComplex_apply (v : I ⊕ I → ℝ) (i : I) :
    realPairToComplex v i = ⟨v (Sum.inl i), v (Sum.inr i)⟩ := rfl
@[simp] theorem realPairToComplex_complexToRealPair (z : I → ℂ) :
    realPairToComplex (complexToRealPair z) = z := by ext i; rfl
@[simp] theorem complexToRealPair_realPairToComplex (v : I ⊕ I → ℝ) :
    complexToRealPair (realPairToComplex v) = v := by ext (i | i) <;> rfl

/-- The PRESB preconditioner `C = [[E + F + Fᵀ, Fᵀ], [F, -E]]` on `(I ⊕ I) ⊕ (I ⊕ I)`. -/
noncomputable def presbPrecond (M K : Matrix I I ℝ) (ν ω : ℝ) :
    Matrix ((I ⊕ I) ⊕ (I ⊕ I)) ((I ⊕ I) ⊕ (I ⊕ I)) ℝ :=
  Matrix.fromBlocks (presbE M + presbF M K ν ω + (presbF M K ν ω)ᵀ)
    (presbF M K ν ω)ᵀ (presbF M K ν ω) (-(presbE M))

theorem presbPrecond_def (M K : Matrix I I ℝ) (ν ω : ℝ) : presbPrecond M K ν ω = Matrix.fromBlocks
    (presbE M + presbF M K ν ω + (presbF M K ν ω)ᵀ) (presbF M K ν ω)ᵀ (presbF M K ν ω)
    (-(presbE M)) := rfl
@[simp] theorem presbPrecond_apply_inl_inl (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I ⊕ I) :
    presbPrecond M K ν ω (Sum.inl i) (Sum.inl j) =
      (presbE M + presbF M K ν ω + (presbF M K ν ω)ᵀ) i j := rfl
@[simp] theorem presbPrecond_apply_inl_inr (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I ⊕ I) :
    presbPrecond M K ν ω (Sum.inl i) (Sum.inr j) = (presbF M K ν ω)ᵀ i j := rfl
@[simp] theorem presbPrecond_apply_inr_inl (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I ⊕ I) :
    presbPrecond M K ν ω (Sum.inr i) (Sum.inl j) = presbF M K ν ω i j := rfl
@[simp] theorem presbPrecond_apply_inr_inr (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I ⊕ I) :
    presbPrecond M K ν ω (Sum.inr i) (Sum.inr j) = -(presbE M i j) := rfl

/-- Inner symmetric positive definite matrix `S = (1 + ω √ν) M + √ν K`. -/
noncomputable def presbInnerS (M K : Matrix I I ℝ) (ν ω : ℝ) : Matrix I I ℝ :=
  (1 + ω * Real.sqrt ν) • M + Real.sqrt ν • K

theorem presbInnerS_def (M K : Matrix I I ℝ) (ν ω : ℝ) :
    presbInnerS M K ν ω = (1 + ω * Real.sqrt ν) • M + Real.sqrt ν • K := rfl
@[simp] theorem presbInnerS_apply (M K : Matrix I I ℝ) (ν ω : ℝ) (i j : I) :
    presbInnerS M K ν ω i j = (1 + ω * Real.sqrt ν) * M i j + Real.sqrt ν * K i j := rfl

/-- Symmetry of `presbInnerS` for symmetric `M` and `K`. -/
theorem isSymm_presbInnerS {M K : Matrix I I ℝ} (hM : M.IsSymm) (hK : K.IsSymm) (ν ω : ℝ) :
    (presbInnerS M K ν ω).IsSymm := by rw [presbInnerS_def]; exact (hM.smul _).add (hK.smul _)

/-- Positive definiteness of `presbInnerS` for positive definite `M`, positive semidefinite `K`,
`0 < ν`, and `0 ≤ ω`. -/
theorem posDef_presbInnerS {M K : Matrix I I ℝ} (hM : M.PosDef) (hK : K.PosSemidef)
    {ν ω : ℝ} (hν : 0 < ν) (hω : 0 ≤ ω) : (presbInnerS M K ν ω).PosDef := by
  rw [presbInnerS_def]
  have h1 : 0 < 1 + ω * Real.sqrt ν := by
    have := mul_nonneg hω (Real.sqrt_pos.mpr hν).le; linarith
  exact (hM.smul h1).add_posSemidef (hK.smul (Real.sqrt_pos.mpr hν).le)

private noncomputable def presbH (K : Matrix I I ℝ) (ν : ℝ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  Real.sqrt ν • Matrix.fromBlocks K 0 0 K

private lemma isSymm_presbH {K : Matrix I I ℝ} (hK : K.IsSymm) (ν : ℝ) : (presbH K ν).IsSymm := by
  rw [presbH, Matrix.IsSymm, transpose_smul, Matrix.fromBlocks_transpose, hK.eq, transpose_zero]

private lemma presbF_add_transpose {M K : Matrix I I ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    (ν ω : ℝ) : presbF M K ν ω + (presbF M K ν ω)ᵀ = (2 : ℝ) • presbH K ν := by
  ext (i | i) (j | j) <;> simp [presbF_def, presbH, hM.apply j i, hK.apply j i] <;> ring

private def presbJ [DecidableEq I] : Matrix (I ⊕ I) (I ⊕ I) ℝ := Matrix.fromBlocks 0 (-1) 1 0

end RealTwoBlockDefs

section RealTwoBlockFinite

variable {I : Type*} [Finite I]

/-- Positive definiteness of `presbE M` when `M` is positive definite. -/
theorem posDef_presbE {M : Matrix I I ℝ} (hM : M.PosDef) : (presbE M).PosDef := by
  have := Fintype.ofFinite I
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_presbE hM.isHermitian.isSymm)) fun x hx ↦ ?_
  let x₁ := fun i ↦ x (Sum.inl i); let x₂ := fun i ↦ x (Sum.inr i)
  have hq : star x ⬝ᵥ (presbE M *ᵥ x) = x₁ ⬝ᵥ (M *ᵥ x₁) + x₂ ⬝ᵥ (M *ᵥ x₂) := by
    simp [dotProduct, mulVec, Fintype.sum_sum_type, presbE_def, x₁, x₂]
  rw [hq]; rcases not_and_or.mp (fun h : x₁ = 0 ∧ x₂ = 0 ↦
      hx (by ext (i | i) <;> [exact congrFun h.1 i; exact congrFun h.2 i])) with h1 | h2
  · exact add_pos_of_pos_of_nonneg (by simpa [star_trivial] using hM.dotProduct_mulVec_pos h1)
      (by simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg x₂)
  · exact add_pos_of_nonneg_of_pos
      (by simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg x₁)
      (by simpa [star_trivial] using hM.dotProduct_mulVec_pos h2)

private lemma posSemidef_presbH {K : Matrix I I ℝ} (hK : K.PosSemidef) (ν : ℝ) :
    (presbH K ν).PosSemidef := by
  have := Fintype.ofFinite I
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_presbH hK.isHermitian.isSymm ν)) fun x ↦ ?_
  let x₁ := fun i ↦ x (Sum.inl i); let x₂ := fun i ↦ x (Sum.inr i)
  have hq : star x ⬝ᵥ (presbH K ν *ᵥ x) = Real.sqrt ν * (x₁ ⬝ᵥ (K *ᵥ x₁) + x₂ ⬝ᵥ (K *ᵥ x₂)) := by
    rw [presbH, smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
    simp [dotProduct, mulVec, Fintype.sum_sum_type, x₁, x₂]
  rw [hq]; exact mul_nonneg (Real.sqrt_nonneg ν) (add_nonneg
    (by simpa [star_trivial] using hK.dotProduct_mulVec_nonneg x₁)
    (by simpa [star_trivial] using hK.dotProduct_mulVec_nonneg x₂))

end RealTwoBlockFinite

section RealTwoBlockFintype

variable {I : Type*} [Fintype I]

/-- Right-hand side vector `(Re(Mℂ *ᵥ y_bar_d), Im(Mℂ *ᵥ y_bar_d); 0)` of the real 2x2-block
system. -/
noncomputable def realTwoBlockRhs (M : Matrix I I ℝ) (y_bar_d : I → ℂ) :
    (I ⊕ I) ⊕ (I ⊕ I) → ℝ :=
  Sum.elim (complexToRealPair ((M.map Complex.ofReal) *ᵥ y_bar_d)) 0

theorem realTwoBlockRhs_def (M : Matrix I I ℝ) (y_bar_d : I → ℂ) : realTwoBlockRhs M y_bar_d =
    Sum.elim (complexToRealPair ((M.map Complex.ofReal) *ᵥ y_bar_d)) 0 := rfl
@[simp] theorem realTwoBlockRhs_inl (M : Matrix I I ℝ) (y_bar_d : I → ℂ) (i : I ⊕ I) :
    realTwoBlockRhs M y_bar_d (Sum.inl i) =
      complexToRealPair ((M.map Complex.ofReal) *ᵥ y_bar_d) i := rfl
@[simp] theorem realTwoBlockRhs_inr (M : Matrix I I ℝ) (y_bar_d : I → ℂ) (i : I ⊕ I) :
    realTwoBlockRhs M y_bar_d (Sum.inr i) = 0 := rfl

private lemma complexToRealPair_coupling_pos (M K : Matrix I I ℝ) (ν ω : ℝ) (z : I → ℂ) :
    complexToRealPair ((Real.sqrt ν : ℂ) •
      (((K.map Complex.ofReal) + (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ z)) =
      presbF M K ν ω *ᵥ complexToRealPair z := by
  rw [presbF_def, Matrix.fromBlocks_mulVec]
  have h1 : complexToRealPair z ∘ Sum.inl = fun i ↦ (z i).re := rfl
  have h2 : complexToRealPair z ∘ Sum.inr = fun i ↦ (z i).im := rfl
  ext (i | i) <;> simp only [complexToRealPair_inl, complexToRealPair_inr, Pi.smul_apply,
    smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, coupling_re, coupling_im,
    Sum.elim_inl, Sum.elim_inr, h1, h2, Pi.sub_apply, Pi.add_apply, smul_mulVec] <;> ring

private lemma complexToRealPair_coupling_neg {M K : Matrix I I ℝ}
    (hM : M.IsSymm) (hK : K.IsSymm) (ν ω : ℝ) (z : I → ℂ) :
    complexToRealPair ((Real.sqrt ν : ℂ) •
      (((K.map Complex.ofReal) - (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ z)) =
      (presbF M K ν ω)ᵀ *ᵥ complexToRealPair z := by
  rw [presbF_def, Matrix.fromBlocks_transpose]; simp only [transpose_smul, hM.eq, hK.eq]
  rw [Matrix.fromBlocks_mulVec, coupling_sub_eq_add]
  have h1 : complexToRealPair z ∘ Sum.inl = fun i ↦ (z i).re := rfl
  have h2 : complexToRealPair z ∘ Sum.inr = fun i ↦ (z i).im := rfl
  ext (i | i) <;> simp only [complexToRealPair_inl, complexToRealPair_inr, Pi.smul_apply,
    smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, coupling_re, coupling_im,
    Sum.elim_inl, Sum.elim_inr, h1, h2, Pi.sub_apply, Pi.add_apply, smul_mulVec] <;> ring

/-- **Equivalence between the 2x2 complex block system and the 2x2 real block system**:
for symmetric `M` and `K`, `(y_bar, q_bar)` solves the 2x2 complex system if and only if
`(Re y_bar, Im y_bar; Re q_bar, Im q_bar)` solves the 2x2 real block system. -/
theorem complexTwoBlock_iff_realTwoBlock {M K : Matrix I I ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    (ν ω : ℝ) (y_bar_d y_bar q_bar : I → ℂ) :
    complexTwoBlockMatrix M K ν ω *ᵥ Sum.elim y_bar q_bar = complexTwoBlockRhs M y_bar_d ↔
      realTwoBlockMatrix M K ν ω *ᵥ
          Sum.elim (complexToRealPair y_bar) (complexToRealPair q_bar) =
        realTwoBlockRhs M y_bar_d := by
  have hE : ∀ z : I → ℂ, complexToRealPair ((M.map Complex.ofReal) *ᵥ z) =
      presbE M *ᵥ complexToRealPair z := fun z ↦ by
    ext (i | i) <;> simp [presbE_def, complexToRealPair_def, map_ofReal_mulVec_re,
      map_ofReal_mulVec_im, Matrix.fromBlocks_mulVec]
  have hp : ∀ u w : I → ℂ, u = w ↔ complexToRealPair u = complexToRealPair w := fun u w ↦
    ⟨fun h ↦ by rw [h], fun h ↦ by
      rw [← realPairToComplex_complexToRealPair u, ← realPairToComplex_complexToRealPair w, h]⟩
  have hp0 : ∀ u : I → ℂ, u = 0 ↔ complexToRealPair u = 0 := fun u ↦ by
    rw [hp u 0, show complexToRealPair (0 : I → ℂ) = 0 from by ext (i | i) <;> rfl]
  rw [complexTwoBlock_mulVec_sumElim_iff, realTwoBlockMatrix_def, realTwoBlockRhs_def,
    Matrix.fromBlocks_mulVec, neg_mulVec, ← sub_eq_add_neg,
    hp ((M.map Complex.ofReal) *ᵥ y_bar + _),
    show ∀ u w : I → ℂ, complexToRealPair (u + w) = complexToRealPair u + complexToRealPair w
      from fun u w ↦ by ext (i | i) <;> simp, hE, hE, complexToRealPair_coupling_neg hM hK,
    hp0 (_ - _), show ∀ u w : I → ℂ, complexToRealPair (u - w) = complexToRealPair u -
      complexToRealPair w from fun u w ↦ by ext (i | i) <;> simp, hE,
    complexToRealPair_coupling_pos]
  refine ⟨fun ⟨a, b⟩ ↦ by ext (i | i) <;> [simpa using congrFun a i; simpa using congrFun b i],
    fun h ↦ ⟨funext fun i ↦ by simpa using congrFun h (Sum.inl i),
      funext fun i ↦ by simpa using congrFun h (Sum.inr i)⟩⟩

end RealTwoBlockFintype

section RealTwoBlockUnitsAndSpec

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Invertibility of `presbE M` when `M` is positive definite. -/
theorem isUnit_presbE {M : Matrix I I ℝ} (hM : M.PosDef) : IsUnit (presbE M) :=
  (posDef_presbE hM).isUnit

/-- Explicit block-diagonal inverse of `presbE M` when `M` is positive definite. -/
theorem presbE_inv {M : Matrix I I ℝ} (hM : M.PosDef) :
    (presbE M)⁻¹ = Matrix.fromBlocks M⁻¹ 0 0 M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_; rw [presbE_def, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM.isUnit), fromBlocks_one]

private lemma presbF_eq_add (M K : Matrix I I ℝ) (ν ω : ℝ) :
    presbF M K ν ω = presbH K ν + (Real.sqrt ν * ω) • (presbJ * presbE M) := by
  rw [presbF_def, presbH, presbJ, presbE_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_smul, Matrix.fromBlocks_add]; simp

private lemma presbF_transpose_mul_inv_mul_presbF {M K : Matrix I I ℝ} (hM : M.PosDef)
    (hK : K.IsSymm) {ν : ℝ} (hν : 0 ≤ ν) (ω : ℝ) :
    (presbF M K ν ω)ᵀ * (presbE M)⁻¹ * presbF M K ν ω =
      presbH K ν * (presbE M)⁻¹ * presbH K ν + (ν * ω ^ 2) • presbE M := by
  have hMs := hM.isHermitian.isSymm
  have hEd := (presbE M).isUnit_iff_isUnit_det.mp (isUnit_presbE hM)
  have hJE : presbJ * presbE M = presbE M * presbJ := by
    rw [presbJ, presbE_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp
  have hc1 : presbH K ν * (presbE M)⁻¹ * (presbJ * presbE M) = presbH K ν * presbJ := by
    rw [hJE, Matrix.mul_assoc (presbH K ν) (presbE M)⁻¹ (presbE M * presbJ),
      ← Matrix.mul_assoc (presbE M)⁻¹ (presbE M) presbJ, Matrix.nonsing_inv_mul _ hEd,
      Matrix.one_mul]
  have hc2 : (presbJ * presbE M) * (presbE M)⁻¹ * presbH K ν = presbH K ν * presbJ := by
    rw [Matrix.mul_assoc presbJ (presbE M) (presbE M)⁻¹, Matrix.mul_nonsing_inv _ hEd,
      Matrix.mul_one, ← show presbJ * presbH K ν = presbH K ν * presbJ from by
        rw [presbJ, presbH, Matrix.mul_smul, Matrix.smul_mul, Matrix.fromBlocks_multiply,
          Matrix.fromBlocks_multiply]; simp]
  have hquad : (presbJ * presbE M) * (presbE M)⁻¹ * (presbJ * presbE M) = -presbE M := by
    calc _ = presbJ * (presbE M * (presbE M)⁻¹) * (presbJ * presbE M) := by simp [Matrix.mul_assoc]
      _ = (presbJ * presbJ) * presbE M := by
            rw [Matrix.mul_nonsing_inv _ hEd, Matrix.mul_one, Matrix.mul_assoc]
      _ = -presbE M := by rw [show (presbJ : Matrix (I ⊕ I) (I ⊕ I) ℝ) * presbJ = -1 from by
            rw [presbJ, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
            simp, Matrix.neg_mul, Matrix.one_mul]
  rw [show (presbF M K ν ω)ᵀ = presbH K ν - (Real.sqrt ν * ω) • (presbJ * presbE M) from by
    rw [presbF_eq_add, transpose_add, transpose_smul, (isSymm_presbH hK ν).eq, transpose_mul,
      (isSymm_presbE hMs).eq, show (presbJ : Matrix (I ⊕ I) (I ⊕ I) ℝ)ᵀ = -presbJ from by
        rw [presbJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]; simp,
      Matrix.mul_neg, smul_neg, ← hJE, sub_eq_add_neg], presbF_eq_add M K ν ω]
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hc1, hc2, hquad,
    smul_neg, smul_sub, smul_smul, show (Real.sqrt ν * ω) * (Real.sqrt ν * ω) = ν * ω ^ 2 from
      by rw [mul_mul_mul_comm, Real.mul_self_sqrt hν, ← sq]]; abel

/-- Invertibility of the PRESB preconditioner for `M.PosDef` and `K.PosSemidef`. -/
theorem isUnit_presbPrecond {M K : Matrix I I ℝ} (hM : M.PosDef) (hK : K.PosSemidef)
    (ν ω : ℝ) : IsUnit (presbPrecond M K ν ω) := by
  have hMs := hM.isHermitian.isSymm; have hKs := hK.isHermitian.isSymm
  have hE := posDef_presbE hM; have hE_det := (presbE M).isUnit_iff_isUnit_det.mp hE.isUnit
  refine Matrix.mulVec_injective_iff_isUnit.mp fun v w hvw ↦ ?_
  have hker : presbPrecond M K ν ω *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  let u := fun i ↦ (v - w) (Sum.inl i); let z := fun i ↦ (v - w) (Sum.inr i)
  have hvw_eq : v - w = Sum.elim u z := by ext (i | i) <;> rfl
  rw [hvw_eq, presbPrecond_def, Matrix.fromBlocks_mulVec, neg_mulVec, ← sub_eq_add_neg] at hker
  have hz_eq : z = (presbE M)⁻¹ *ᵥ (presbF M K ν ω *ᵥ u) := by
    have hr2 : presbF M K ν ω *ᵥ u - presbE M *ᵥ z = 0 :=
      funext fun i ↦ by simpa using congrFun hker (Sum.inr i)
    rw [← one_mulVec z, ← Matrix.nonsing_inv_mul _ hE_det, ← mulVec_mulVec,
      (sub_eq_zero.mp hr2).symm]
  have hq0 : u ⬝ᵥ ((presbE M + (2 : ℝ) • presbH K ν +
      (presbF M K ν ω)ᵀ * (presbE M)⁻¹ * presbF M K ν ω) *ᵥ u) = 0 := by
    have hr1 : (presbE M + presbF M K ν ω + (presbF M K ν ω)ᵀ) *ᵥ u + (presbF M K ν ω)ᵀ *ᵥ z = 0 :=
      funext fun i ↦ by simpa using congrFun hker (Sum.inl i)
    rw [add_assoc (presbE M), presbF_add_transpose hMs hKs ν ω, hz_eq,
      mulVec_mulVec, mulVec_mulVec, ← add_mulVec] at hr1
    rw [hr1, dotProduct_zero]
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u (presbF M K ν ω)ᵀ
      ((presbE M)⁻¹ *ᵥ (presbF M K ν ω *ᵥ u)), vecMul_transpose] at hq0
  have := mul_nonneg zero_le_two (by simpa [star_trivial] using
    (posSemidef_presbH hK ν).dotProduct_mulVec_nonneg u)
  have : 0 ≤ (presbF M K ν ω *ᵥ u) ⬝ᵥ ((presbE M)⁻¹ *ᵥ (presbF M K ν ω *ᵥ u)) := by
    simpa [star_trivial] using hE.inv.posSemidef.dotProduct_mulVec_nonneg (presbF M K ν ω *ᵥ u)
  have hu0 : u = 0 := by
    by_contra hne
    have : 0 < u ⬝ᵥ (presbE M *ᵥ u) := by simpa [star_trivial] using hE.dotProduct_mulVec_pos hne
    linarith
  exact sub_eq_zero.mp <| by
    rw [hvw_eq, hu0, show z = 0 from by rw [hz_eq, hu0, mulVec_zero, mulVec_zero]]
    ext (i | i) <;> rfl

private lemma posSemidef_sub_two_smul_add_inv {M K : Matrix I I ℝ} (hM : M.PosDef)
    (hK : K.IsSymm) (ν : ℝ) :
    (presbE M + presbH K ν * (presbE M)⁻¹ * presbH K ν - (2 : ℝ) • presbH K ν).PosSemidef := by
  let E := presbE M; let H := presbH K ν
  have hE := posDef_presbE hM; have hE_det := E.isUnit_iff_isUnit_det.mp hE.isUnit
  have hpsd : ((E - H)ᴴ * E⁻¹ * (E - H)).PosSemidef := by
    simpa only [Matrix.mul_assoc] using hE.inv.posSemidef.conjTranspose_mul_mul_same (E - H)
  rwa [show (E - H)ᴴ * E⁻¹ * (E - H) = E + H * E⁻¹ * H - (2 : ℝ) • H from by
    rw [show (E - H)ᴴ = E - H from by rw [conjTranspose_eq_transpose_of_trivial, transpose_sub,
      (isSymm_presbE hM.isHermitian.isSymm).eq, (isSymm_presbH hK ν).eq]]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_nonsing_inv E hE_det, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc H E⁻¹ E, Matrix.nonsing_inv_mul E hE_det,
      ← one_add_one_eq_two, add_smul, one_smul]; abel] at hpsd

end RealTwoBlockUnitsAndSpec

section RealTwoBlockSpec

variable {I : Type*} [Fintype I]

private lemma presb_complex_genEigenvalue_spec {M K : Matrix I I ℝ} (hM : M.PosDef)
    (hK : K.PosSemidef) {ν : ℝ} (hν : 0 < ν) (ω : ℝ) {lam : ℂ}
    {v : (I ⊕ I) ⊕ (I ⊕ I) → ℂ} (hv : v ≠ 0)
    (heig : (realTwoBlockMatrix M K ν ω).map Complex.ofReal *ᵥ v =
      lam • ((presbPrecond M K ν ω).map Complex.ofReal *ᵥ v)) :
    lam.im = 0 ∧ (1 / 2 : ℝ) ≤ lam.re ∧ lam.re ≤ 1 := by
  classical
  by_cases h1 : lam = 1; · subst h1; norm_num
  have hMs := hM.isHermitian.isSymm; have hKs := hK.isHermitian.isSymm
  let E := presbE M; let F := presbF M K ν ω; let H := presbH K ν
  have hE := posDef_presbE hM; have hEC_unit := Matrix.isUnit_map_ofReal_iff.mpr hE.isUnit
  let u := fun i ↦ v (Sum.inl i); let w := fun i ↦ v (Sum.inr i)
  have hv_eq : v = Sum.elim u w := by ext (i | i) <;> rfl
  rw [hv_eq, realTwoBlockMatrix_def, presbPrecond_def, add_assoc E F Fᵀ,
    presbF_add_transpose hMs hKs ν ω, Matrix.fromBlocks_map, Matrix.fromBlocks_map,
    show (-E).map Complex.ofReal = -(E.map Complex.ofReal) from by ext i j; simp,
    Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec, neg_mulVec, ← sub_eq_add_neg] at heig
  have hFE : (F.map Complex.ofReal) *ᵥ u = (E.map Complex.ofReal) *ᵥ w := sub_eq_zero.mp <|
    (smul_eq_zero_iff_right (sub_ne_zero.mpr (Ne.symm h1))).mp <| by
      have hr2 : (F.map Complex.ofReal) *ᵥ u - (E.map Complex.ofReal) *ᵥ w =
          lam • ((F.map Complex.ofReal) *ᵥ u - (E.map Complex.ofReal) *ᵥ w) :=
        funext fun i ↦ by simpa using congrFun heig (Sum.inr i)
      rwa [sub_smul, one_smul, sub_eq_zero]
  have hw_eq : w = (E⁻¹.map Complex.ofReal) *ᵥ ((F.map Complex.ofReal) *ᵥ u) := by
    rw [← one_mulVec w, ← Matrix.nonsing_inv_mul _ ((E.map Complex.ofReal).isUnit_iff_isUnit_det.mp
      hEC_unit), ← mulVec_mulVec, ← hFE, Matrix.inv_map_ofReal hE.isUnit]
  have hu_ne : u ≠ 0 := fun hu0 ↦ hv (by rw [hv_eq, hu0, show w = 0 from by
    rw [hw_eq, hu0, mulVec_zero, mulVec_zero]]; ext (i | i) <;> rfl)
  let S₀ := E + Fᵀ * E⁻¹ * F; let S₁ := E + (2 : ℝ) • H + Fᵀ * E⁻¹ * F
  have hFT_symm : (Fᵀ * E⁻¹ * F).IsSymm := by rw [Matrix.IsSymm, transpose_mul, transpose_mul,
    transpose_transpose, (isSymm_presbE hMs).inv.eq, Matrix.mul_assoc]
  have hschur : ∀ A : Matrix (I ⊕ I) (I ⊕ I) ℝ, (A.map Complex.ofReal) *ᵥ u +
      (Fᵀ.map Complex.ofReal) *ᵥ w = ((A + Fᵀ * E⁻¹ * F).map Complex.ofReal) *ᵥ u := fun A ↦ by
    have hm : ∀ X Y : Matrix (I ⊕ I) (I ⊕ I) ℝ, (X * Y).map Complex.ofReal =
        X.map Complex.ofReal * Y.map Complex.ofReal :=
      fun _ _ ↦ Matrix.map_mul (f := Complex.ofRealHom)
    rw [hw_eq, mulVec_mulVec, mulVec_mulVec, ← hm, ← hm, ← add_mulVec,
      show ∀ X Y : Matrix (I ⊕ I) (I ⊕ I) ℝ, (X + Y).map Complex.ofReal =
        X.map Complex.ofReal + Y.map Complex.ofReal from fun X Y ↦ by ext i j; simp]
  have hS_eig : (S₀.map Complex.ofReal) *ᵥ u = lam • ((S₁.map Complex.ofReal) *ᵥ u) := by
    simpa only [hschur E, hschur (E + (2 : ℝ) • H)] using
      (funext fun i ↦ by simpa using congrFun heig (Sum.inl i) :
        (E.map Complex.ofReal) *ᵥ u + (Fᵀ.map Complex.ofReal) *ᵥ w =
          lam • (((E + (2 : ℝ) • H).map Complex.ofReal) *ᵥ u + (Fᵀ.map Complex.ofReal) *ᵥ w))
  have hdot : (Matrix.complexQuadForm S₀ u : ℂ) = lam * (Matrix.complexQuadForm S₁ u : ℂ) := by
    have h := congr_arg (star u ⬝ᵥ ·) hS_eig
    rwa [dotProduct_smul, smul_eq_mul,
      ((isSymm_presbE hMs).add hFT_symm).star_dotProduct_map_ofReal_mulVec_eq_ofReal,
      (((isSymm_presbE hMs).add ((isSymm_presbH hKs ν).smul 2)).add
        hFT_symm).star_dotProduct_map_ofReal_mulVec_eq_ofReal] at h
  have hq0_pos := (hE.add_posSemidef (show (Fᵀ * E⁻¹ * F).PosSemidef from by
    simpa only [Matrix.mul_assoc, conjTranspose_eq_transpose_of_trivial] using
      hE.inv.posSemidef.conjTranspose_mul_mul_same F)).complexQuadForm_pos hu_ne
  have hqS1_eq : Matrix.complexQuadForm S₁ u = Matrix.complexQuadForm S₀ u +
      2 * Matrix.complexQuadForm H u := by rw [show S₁ = S₀ + (2 : ℝ) • H from by
    simp only [S₁, S₀]; abel, complexQuadForm_add_smul]
  have hqH_nn := (posSemidef_presbH hK ν).complexQuadForm_nonneg u
  have hq1_pos : 0 < Matrix.complexQuadForm S₁ u := by linarith
  have hlam_eq : lam = ((Matrix.complexQuadForm S₀ u / Matrix.complexQuadForm S₁ u : ℝ) : ℂ) :=
    mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hq1_pos.ne')
      (by rw [← hdot, ← Complex.ofReal_mul, div_mul_cancel₀ _ hq1_pos.ne'])
  have h2H_le : 2 * Matrix.complexQuadForm H u ≤ Matrix.complexQuadForm S₀ u := by
    have hnn := ((posSemidef_sub_two_smul_add_inv hM hKs ν).add
      (hE.posSemidef.smul (by positivity : 0 ≤ ν * ω ^ 2))).complexQuadForm_nonneg u
    rw [show (presbE M + presbH K ν * (presbE M)⁻¹ * presbH K ν - (2 : ℝ) • presbH K ν) +
        (ν * ω ^ 2) • presbE M = S₀ + (-2 : ℝ) • H from by
      dsimp [S₀, E, H]
      rw [presbF_transpose_mul_inv_mul_presbF hM hKs hν.le ω, sub_eq_add_neg, ← neg_smul]; abel,
      complexQuadForm_add_smul] at hnn; linarith
  exact ⟨by rw [hlam_eq, Complex.ofReal_im],
    by rw [hlam_eq, Complex.ofReal_re, div_le_div_iff₀ (by norm_num) hq1_pos]; linarith,
    by rw [hlam_eq, Complex.ofReal_re, div_le_one hq1_pos]; linarith⟩

/-- **Real generalized eigenvalue inclusion for the PRESB preconditioner**: every real
generalized eigenvalue `lam` of `(realTwoBlockMatrix, presbPrecond)` lies in `[1 / 2, 1]`. -/
theorem presbPrecond_genEigenvalue_mem_Icc {M K : Matrix I I ℝ} (hM : M.PosDef)
    (hK : K.PosSemidef) {ν : ℝ} (hν : 0 < ν) (ω : ℝ) {lam : ℝ}
    {v : (I ⊕ I) ⊕ (I ⊕ I) → ℝ} (hv : v ≠ 0)
    (heig : realTwoBlockMatrix M K ν ω *ᵥ v = lam • (presbPrecond M K ν ω *ᵥ v)) :
    lam ∈ Set.Icc (1 / 2 : ℝ) 1 :=
  (by simpa using (presb_complex_genEigenvalue_spec hM hK hν ω (lam := (lam : ℂ))
    (v := Complex.ofReal ∘ v)
    (fun h0 ↦ hv (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h0 i))) (by
      rw [map_ofReal_mulVec, map_ofReal_mulVec, heig]; ext i; simp)).2)

/-- **Complex eigenvalue inclusion for the PRESB-preconditioned matrix**: every complex
eigenvalue `lam` of `((presbPrecond M K ν ω)⁻¹ * realTwoBlockMatrix M K ν ω).map Complex.ofReal`
is real (`lam.im = 0`) and satisfies `1 / 2 ≤ lam.re ∧ lam.re ≤ 1`. -/
theorem presbPrecond_complexEigenvalue_mem_Icc [DecidableEq I] {M K : Matrix I I ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) {ν : ℝ} (hν : 0 < ν) (ω : ℝ) {lam : ℂ}
    {v : (I ⊕ I) ⊕ (I ⊕ I) → ℂ} (hv : v ≠ 0)
    (heig : (((presbPrecond M K ν ω)⁻¹ * realTwoBlockMatrix M K ν ω).map Complex.ofReal) *ᵥ v =
      lam • v) : lam.im = 0 ∧ (1 / 2 : ℝ) ≤ lam.re ∧ lam.re ≤ 1 := by
  have hC_unit := isUnit_presbPrecond hM hK ν ω
  have hmap : ((presbPrecond M K ν ω)⁻¹ * realTwoBlockMatrix M K ν ω).map Complex.ofReal =
      ((presbPrecond M K ν ω).map Complex.ofReal)⁻¹ *
        (realTwoBlockMatrix M K ν ω).map Complex.ofReal := by
    change Matrix.map ((presbPrecond M K ν ω)⁻¹ * realTwoBlockMatrix M K ν ω) Complex.ofRealHom = _
    rw [Matrix.map_mul]; exact congrArg (· * (realTwoBlockMatrix M K ν ω).map Complex.ofReal)
      (Matrix.inv_map_ofReal hC_unit).symm
  rw [hmap, ← mulVec_mulVec] at heig
  exact presb_complex_genEigenvalue_spec hM hK hν ω hv <| by
    have hmul := congr_arg (((presbPrecond M K ν ω).map Complex.ofReal) *ᵥ ·) heig
    rwa [inv_mulVec_cancel_left_of_isUnit (Matrix.isUnit_map_ofReal_iff.mpr hC_unit),
      mulVec_smul] at hmul

/-- **Spectrum inclusion for the PRESB-preconditioned matrix**: every element of the complex
spectrum of `((presbPrecond M K ν ω)⁻¹ * realTwoBlockMatrix M K ν ω).map Complex.ofReal` is real
and lies in `[1 / 2, 1]`. -/
theorem presbPrecond_spectrum_subset [DecidableEq I] {M K : Matrix I I ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) {ν : ℝ} (hν : 0 < ν) (ω : ℝ) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ
      (((presbPrecond M K ν ω)⁻¹ * realTwoBlockMatrix M K ν ω).map Complex.ofReal)) :
    lam.im = 0 ∧ lam.re ∈ Set.Icc (1 / 2 : ℝ) 1 :=
  let ⟨_, hv, heig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
  presbPrecond_complexEigenvalue_mem_Icc hM hK hν ω hv heig

end RealTwoBlockSpec

/-! ### 2. 4x4 Real Block System -/

section ASSSDefs

variable {I : Type*}

/-- The 4x4 real block matrix `𝒜` on `Fin 4 × I`. -/
noncomputable def asssRealMatrix (M K : Matrix I I ℝ) (ν ω : ℝ) :
    Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  Matrix.of fun (r, i) (c, j) ↦ match r, c with
  | 0, 0 => M i j | 0, 1 => 0 | 0, 2 => Real.sqrt ν * K i j | 0, 3 => (ω * Real.sqrt ν) * M i j
  | 1, 0 => 0 | 1, 1 => M i j | 1, 2 => -(ω * Real.sqrt ν) * M i j | 1, 3 => Real.sqrt ν * K i j
  | 2, 0 => Real.sqrt ν * K i j | 2, 1 => -(ω * Real.sqrt ν) * M i j | 2, 2 => -M i j | 2, 3 => 0
  | 3, 0 => (ω * Real.sqrt ν) * M i j | 3, 1 => Real.sqrt ν * K i j | 3, 2 => 0 | 3, 3 => -M i j

theorem asssRealMatrix_def (M K : Matrix I I ℝ) (ν ω : ℝ) : asssRealMatrix M K ν ω =
    Matrix.of fun (r, i) (c, j) ↦ match r, c with
  | 0, 0 => M i j | 0, 1 => 0 | 0, 2 => Real.sqrt ν * K i j | 0, 3 => (ω * Real.sqrt ν) * M i j
  | 1, 0 => 0 | 1, 1 => M i j | 1, 2 => -(ω * Real.sqrt ν) * M i j | 1, 3 => Real.sqrt ν * K i j
  | 2, 0 => Real.sqrt ν * K i j | 2, 1 => -(ω * Real.sqrt ν) * M i j | 2, 2 => -M i j | 2, 3 => 0
  | 3, 0 => (ω * Real.sqrt ν) * M i j | 3, 1 => Real.sqrt ν * K i j | 3, 2 => 0 | 3, 3 => -M i j :=
  rfl

@[simp] theorem asssRealMatrix_apply (M K : Matrix I I ℝ) (ν ω : ℝ) (r c : Fin 4) (i j : I) :
    asssRealMatrix M K ν ω (r, i) (c, j) = match r, c with
  | 0, 0 => M i j | 0, 1 => 0 | 0, 2 => Real.sqrt ν * K i j | 0, 3 => (ω * Real.sqrt ν) * M i j
  | 1, 0 => 0 | 1, 1 => M i j | 1, 2 => -(ω * Real.sqrt ν) * M i j | 1, 3 => Real.sqrt ν * K i j
  | 2, 0 => Real.sqrt ν * K i j | 2, 1 => -(ω * Real.sqrt ν) * M i j | 2, 2 => -M i j | 2, 3 => 0
  | 3, 0 => (ω * Real.sqrt ν) * M i j | 3, 1 => Real.sqrt ν * K i j | 3, 2 => 0 | 3, 3 => -M i j :=
  rfl

/-- Symmetry of `asssRealMatrix` for symmetric `M` and `K`. -/
theorem isSymm_asssRealMatrix {M K : Matrix I I ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    (ν ω : ℝ) : (asssRealMatrix M K ν ω).IsSymm := by
  ext ⟨r, i⟩ ⟨c, j⟩; fin_cases r <;> fin_cases c <;> simp [hM.apply j i, hK.apply j i]

/-- Concatenate real and imaginary parts of `(y_bar, q_bar)` into `Fin 4 × I → ℝ`. -/
def asssRealVec (y_bar q_bar : I → ℂ) : Fin 4 × I → ℝ
  | (0, i) => (y_bar i).re | (1, i) => (y_bar i).im
  | (2, i) => (q_bar i).re | (3, i) => (q_bar i).im

theorem asssRealVec_def (y_bar q_bar : I → ℂ) : asssRealVec y_bar q_bar = fun (r, i) ↦
    match r with
    | 0 => (y_bar i).re | 1 => (y_bar i).im | 2 => (q_bar i).re | 3 => (q_bar i).im := by
  ext ⟨r, i⟩; fin_cases r <;> rfl

@[simp] theorem asssRealVec_apply_0 (y q : I → ℂ) (i : I) : asssRealVec y q (0, i) = (y i).re := rfl
@[simp] theorem asssRealVec_apply_1 (y q : I → ℂ) (i : I) : asssRealVec y q (1, i) = (y i).im := rfl
@[simp] theorem asssRealVec_apply_2 (y q : I → ℂ) (i : I) : asssRealVec y q (2, i) = (q i).re := rfl
@[simp] theorem asssRealVec_apply_3 (y q : I → ℂ) (i : I) : asssRealVec y q (3, i) = (q i).im := rfl

/-- Every real vector on `Fin 4 × I` decomposes as `asssRealVec` of two complex vectors. -/
theorem asssRealVec_surjective (x : Fin 4 × I → ℝ) :
    asssRealVec (fun i ↦ ⟨x (0, i), x (1, i)⟩) (fun i ↦ ⟨x (2, i), x (3, i)⟩) = x := by
  ext ⟨r, i⟩; fin_cases r <;> rfl

end ASSSDefs

section ASSSFintype

variable {I : Type*} [Fintype I]

/-- Right-hand side vector `(Re(Mℂ *ᵥ y_bar_d); Im(Mℂ *ᵥ y_bar_d); 0; 0)` of the 4x4 system. -/
noncomputable def asssRealRhs (M : Matrix I I ℝ) (y_bar_d : I → ℂ) : Fin 4 × I → ℝ
  | (0, i) => (((M.map Complex.ofReal) *ᵥ y_bar_d) i).re
  | (1, i) => (((M.map Complex.ofReal) *ᵥ y_bar_d) i).im | (2, _) => 0 | (3, _) => 0

theorem asssRealRhs_def (M : Matrix I I ℝ) (y_bar_d : I → ℂ) :
    asssRealRhs M y_bar_d = fun (r, i) ↦ match r with
      | 0 => (((M.map Complex.ofReal) *ᵥ y_bar_d) i).re
      | 1 => (((M.map Complex.ofReal) *ᵥ y_bar_d) i).im | 2 => 0 | 3 => 0 := by
  ext ⟨r, i⟩; fin_cases r <;> rfl

@[simp] theorem asssRealRhs_apply_0 (M : Matrix I I ℝ) (y_bar_d : I → ℂ) (i : I) :
    asssRealRhs M y_bar_d (0, i) = (((M.map Complex.ofReal) *ᵥ y_bar_d) i).re := rfl
@[simp] theorem asssRealRhs_apply_1 (M : Matrix I I ℝ) (y_bar_d : I → ℂ) (i : I) :
    asssRealRhs M y_bar_d (1, i) = (((M.map Complex.ofReal) *ᵥ y_bar_d) i).im := rfl
@[simp] theorem asssRealRhs_apply_2 (M : Matrix I I ℝ) (y_bar_d : I → ℂ) (i : I) :
    asssRealRhs M y_bar_d (2, i) = 0 := rfl
@[simp] theorem asssRealRhs_apply_3 (M : Matrix I I ℝ) (y_bar_d : I → ℂ) (i : I) :
    asssRealRhs M y_bar_d (3, i) = 0 := rfl
@[simp] theorem asssRealRhs_zero (M : Matrix I I ℝ) : asssRealRhs M 0 = 0 := by
  ext ⟨r, i⟩; fin_cases r <;> simp

/-- Blockwise action of `asssRealMatrix` on a `Fin 4 × I → ℝ` vector. -/
theorem asssRealMatrix_mulVec (M K : Matrix I I ℝ) (ν ω : ℝ) (x : Fin 4 × I → ℝ) :
    (∀ i, (asssRealMatrix M K ν ω *ᵥ x) (0, i) = (M *ᵥ (fun j ↦ x (0, j)) +
        Real.sqrt ν • (K *ᵥ (fun j ↦ x (2, j))) +
        (ω * Real.sqrt ν) • (M *ᵥ (fun j ↦ x (3, j)))) i) ∧
    (∀ i, (asssRealMatrix M K ν ω *ᵥ x) (1, i) = (M *ᵥ (fun j ↦ x (1, j)) -
        (ω * Real.sqrt ν) • (M *ᵥ (fun j ↦ x (2, j))) +
        Real.sqrt ν • (K *ᵥ (fun j ↦ x (3, j)))) i) ∧
    (∀ i, (asssRealMatrix M K ν ω *ᵥ x) (2, i) = (Real.sqrt ν • (K *ᵥ (fun j ↦ x (0, j))) -
        (ω * Real.sqrt ν) • (M *ᵥ (fun j ↦ x (1, j))) - M *ᵥ (fun j ↦ x (2, j))) i) ∧
    (∀ i, (asssRealMatrix M K ν ω *ᵥ x) (3, i) = ((ω * Real.sqrt ν) • (M *ᵥ (fun j ↦ x (0, j))) +
        Real.sqrt ν • (K *ᵥ (fun j ↦ x (1, j))) - M *ᵥ (fun j ↦ x (3, j))) i) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four, Finset.mul_sum, mul_assoc,
      ← sub_eq_add_neg]

/-- **Equivalence between the 4x4 real block system and the 2x2 complex block system**:
`(y_bar, q_bar)` solves the 2x2 complex block system if and only if
`asssRealVec y_bar q_bar` solves the 4x4 real block system. -/
theorem asssRealSystem_iff_complexTwoBlock (M K : Matrix I I ℝ) (ν ω : ℝ)
    (y_bar_d y_bar q_bar : I → ℂ) :
    asssRealMatrix M K ν ω *ᵥ asssRealVec y_bar q_bar = asssRealRhs M y_bar_d ↔
      complexTwoBlockMatrix M K ν ω *ᵥ Sum.elim y_bar q_bar = complexTwoBlockRhs M y_bar_d := by
  rw [complexTwoBlock_mulVec_sumElim_iff, funext_iff]
  have hmv := asssRealMatrix_mulVec M K ν ω (asssRealVec y_bar q_bar)
  have h0 : ∀ i, (((M.map Complex.ofReal) *ᵥ y_bar + (Real.sqrt ν : ℂ) •
      (((K.map Complex.ofReal) - (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ q_bar))
        i).re = (asssRealMatrix M K ν ω *ᵥ asssRealVec y_bar q_bar) (0, i) := fun i ↦ by
    rw [hmv.1 i]; simp only [Pi.add_apply, Complex.add_re, map_ofReal_mulVec_re, Pi.smul_apply,
      smul_eq_mul, Complex.re_ofReal_mul, coupling_sub_eq_add, coupling_re, asssRealVec_apply_0,
      asssRealVec_apply_2, asssRealVec_apply_3, Pi.sub_apply]; ring
  have h1 : ∀ i, (((M.map Complex.ofReal) *ᵥ y_bar + (Real.sqrt ν : ℂ) •
      (((K.map Complex.ofReal) - (Complex.I * (ω : ℂ)) • (M.map Complex.ofReal)) *ᵥ q_bar))
        i).im = (asssRealMatrix M K ν ω *ᵥ asssRealVec y_bar q_bar) (1, i) := fun i ↦ by
    rw [hmv.2.1 i]; simp only [Pi.add_apply, Complex.add_im, map_ofReal_mulVec_im, Pi.smul_apply,
      smul_eq_mul, Complex.im_ofReal_mul, coupling_sub_eq_add, coupling_im, asssRealVec_apply_1,
      asssRealVec_apply_2, asssRealVec_apply_3, Pi.sub_apply]; ring
  have h2 : ∀ i, (((Real.sqrt ν : ℂ) • (((K.map Complex.ofReal) + (Complex.I * (ω : ℂ)) •
      (M.map Complex.ofReal)) *ᵥ y_bar) - (M.map Complex.ofReal) *ᵥ q_bar) i).re =
      (asssRealMatrix M K ν ω *ᵥ asssRealVec y_bar q_bar) (2, i) := fun i ↦ by
    rw [hmv.2.2.1 i]; simp only [Pi.sub_apply, Complex.sub_re, Pi.smul_apply, smul_eq_mul,
      Complex.re_ofReal_mul, coupling_re, map_ofReal_mulVec_re, asssRealVec_apply_0,
      asssRealVec_apply_1, asssRealVec_apply_2]; ring
  have h3 : ∀ i, (((Real.sqrt ν : ℂ) • (((K.map Complex.ofReal) + (Complex.I * (ω : ℂ)) •
      (M.map Complex.ofReal)) *ᵥ y_bar) - (M.map Complex.ofReal) *ᵥ q_bar) i).im =
      (asssRealMatrix M K ν ω *ᵥ asssRealVec y_bar q_bar) (3, i) := fun i ↦ by
    rw [hmv.2.2.2 i]; simp only [Pi.sub_apply, Complex.sub_im, Pi.smul_apply, smul_eq_mul,
      Complex.im_ofReal_mul, coupling_im, map_ofReal_mulVec_im, asssRealVec_apply_0,
      asssRealVec_apply_1, asssRealVec_apply_3, Pi.add_apply]; ring
  refine ⟨fun h ↦ ⟨funext fun i ↦ Complex.ext ((h0 i).trans (by simpa using h (0, i)))
      ((h1 i).trans (by simpa using h (1, i))), funext fun i ↦ Complex.ext
      ((h2 i).trans (by simpa using h (2, i))) ((h3 i).trans (by simpa using h (3, i)))⟩,
    fun ⟨ha, hb⟩ ⟨r, i⟩ ↦ by fin_cases r <;> dsimp <;> [rw [← h0 i]; rw [← h1 i]; rw [← h2 i];
      rw [← h3 i]] <;> first | exact congrArg Complex.re (congrFun ha i) |
      exact congrArg Complex.im (congrFun ha i) | exact congrArg Complex.re (congrFun hb i) |
      exact congrArg Complex.im (congrFun hb i)⟩

/-- Equivalence between the 4x4 real block system and the 2x2 real block system when `M` and `K`
are symmetric. -/
theorem asssRealSystem_iff_realTwoBlock {M K : Matrix I I ℝ} (hM : M.IsSymm) (hK : K.IsSymm)
    (ν ω : ℝ) (y_bar_d y_bar q_bar : I → ℂ) :
    asssRealMatrix M K ν ω *ᵥ asssRealVec y_bar q_bar = asssRealRhs M y_bar_d ↔
      realTwoBlockMatrix M K ν ω *ᵥ
          Sum.elim (complexToRealPair y_bar) (complexToRealPair q_bar) =
        realTwoBlockRhs M y_bar_d :=
  (asssRealSystem_iff_complexTwoBlock M K ν ω y_bar_d y_bar q_bar).trans
    (complexTwoBlock_iff_realTwoBlock hM hK ν ω y_bar_d y_bar q_bar)

/-- Invertibility of `asssRealMatrix` for positive definite `M` and symmetric `K`. -/
theorem isUnit_asssRealMatrix [DecidableEq I] {M K : Matrix I I ℝ} (hM : M.PosDef)
    (hK : K.IsSymm) (ν ω : ℝ) : IsUnit (asssRealMatrix M K ν ω) := by
  have h2inj := Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_complexTwoBlockMatrix hM hK ν ω)
  refine Matrix.mulVec_injective_iff_isUnit.mp fun v w hvw ↦ ?_
  have hker : asssRealMatrix M K ν ω *ᵥ (v - w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  let y : I → ℂ := fun i ↦ ⟨(v - w) (0, i), (v - w) (1, i)⟩
  let q : I → ℂ := fun i ↦ ⟨(v - w) (2, i), (v - w) (3, i)⟩
  have hvec : v - w = asssRealVec y q := (asssRealVec_surjective (v - w)).symm
  rw [hvec, ← asssRealRhs_zero M] at hker
  have h0 : Sum.elim y q = 0 := h2inj (by simpa [complexTwoBlockRhs_def] using
    (asssRealSystem_iff_complexTwoBlock M K ν ω 0 y q).mp hker)
  exact sub_eq_zero.mp (by rw [hvec, show y = 0 from funext fun i ↦ congrFun h0 (Sum.inl i),
    show q = 0 from funext fun i ↦ congrFun h0 (Sum.inr i)]; ext ⟨r, i⟩; fin_cases r <;> rfl)

end ASSSFintype

/-! ### 3. Galerkin Finite Element Specialization and Concrete Witness -/

section GalerkinSpecialization

variable {I V H : Type*} [Fintype I]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Variational equivalence between discrete optimal control minimization and the 3x3 KKT system
specialized to Galerkin mass and stiffness matrices. -/
theorem galerkin_kktSystem_iff_isMinimizer (ι : V →ₗ[ℝ] H) (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Φ : I → V)
    (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ w ∈ Submodule.span ℝ (Set.range Φ), α * ‖w‖ ^ 2 ≤ a w w)
    {ν : ℝ} (hν : 0 < ν) (ω : ℝ) (y_bar_d y_bar u_bar : I → ℂ) :
    IsOcpMinimizer (Matrix.gramMass ι Φ) (Matrix.galerkinStiffness a Φ) ν ω y_bar_d y_bar u_bar ↔
      ∃ p_bar : I → ℂ, kktMatrix (Matrix.gramMass ι Φ) (Matrix.galerkinStiffness a Φ) ν ω *ᵥ
          kktVec y_bar u_bar p_bar = kktRhs (Matrix.gramMass ι Φ) y_bar_d :=
  let ⟨hM, hK⟩ := galerkin_posDef_mass_stiffness ι a Φ hli hinj hsym hα hcoer
  isMinimizer_iff_kktSystem hM hK.isHermitian.isSymm hν ω y_bar_d y_bar u_bar

/-- Spectrum inclusion in `[1 / 2, 1]` for the PRESB-preconditioned system specialized to Galerkin
mass and stiffness matrices. -/
theorem galerkin_presbPrecond_spectrum_subset [DecidableEq I]
    (ι : V →ₗ[ℝ] H) (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Φ : I → V) (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.domRestrict (Submodule.span ℝ (Set.range Φ))))
    (hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ w ∈ Submodule.span ℝ (Set.range Φ), α * ‖w‖ ^ 2 ≤ a w w)
    {ν : ℝ} (hν : 0 < ν) (ω : ℝ) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ (((presbPrecond (Matrix.gramMass ι Φ)
      (Matrix.galerkinStiffness a Φ) ν ω)⁻¹ * realTwoBlockMatrix (Matrix.gramMass ι Φ)
        (Matrix.galerkinStiffness a Φ) ν ω).map Complex.ofReal)) :
    lam.im = 0 ∧ lam.re ∈ Set.Icc (1 / 2 : ℝ) 1 :=
  let ⟨hM, hK⟩ := galerkin_posDef_mass_stiffness ι a Φ hli hinj hsym hα hcoer
  presbPrecond_spectrum_subset hM hK.posSemidef hν ω hlam

/-- Equivalence between the 4x4 real block system and the 2x2 complex block system specialized to
Galerkin mass and stiffness matrices. -/
theorem galerkin_asssRealSystem_iff_complexTwoBlock (ι : V →ₗ[ℝ] H) (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (Φ : I → V) (ν ω : ℝ) (y_bar_d y_bar q_bar : I → ℂ) :
    asssRealMatrix (Matrix.gramMass ι Φ) (Matrix.galerkinStiffness a Φ) ν ω *ᵥ
        asssRealVec y_bar q_bar = asssRealRhs (Matrix.gramMass ι Φ) y_bar_d ↔
      complexTwoBlockMatrix (Matrix.gramMass ι Φ) (Matrix.galerkinStiffness a Φ) ν ω *ᵥ
          Sum.elim y_bar q_bar = complexTwoBlockRhs (Matrix.gramMass ι Φ) y_bar_d :=
  asssRealSystem_iff_complexTwoBlock (Matrix.gramMass ι Φ) (Matrix.galerkinStiffness a Φ)
    ν ω y_bar_d y_bar q_bar

end GalerkinSpecialization

/-- Non-degenerate 2-DOF Galerkin finite element witness on `EuclideanSpace ℝ (Fin 2)` with a
non-diagonal SPD mass matrix `M`, anisotropic SPD stiffness matrix `K`, `ν = 1`, `ω = 1`, and
complex target `y_bar_d = ![1, Complex.I]`, jointly witnessing the optimal control minimizer,
the KKT, 2x2 complex, 2x2 real, and 4x4 real systems, the block-diagonal and alternative
indefinite preconditioners, and the PRESB `[1 / 2, 1]` spectral inclusion. -/
theorem exists_galerkin_ocp_witness :
    ∃ (a : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
      (ι : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (Φ : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (y_bar_d y_bar u_bar p_bar q_bar : Fin 2 → ℂ),
      let M := Matrix.gramMass ι Φ; let K := Matrix.galerkinStiffness a Φ
      M.PosDef ∧ K.PosDef ∧ M 0 1 ≠ 0 ∧ IsOcpMinimizer M K 1 1 y_bar_d y_bar u_bar ∧
      kktMatrix M K 1 1 *ᵥ kktVec y_bar u_bar p_bar = kktRhs M y_bar_d ∧
      complexTwoBlockMatrix M K 1 1 *ᵥ Sum.elim y_bar q_bar = complexTwoBlockRhs M y_bar_d ∧
      (blockDiagPrecond M K 1 1).PosDef ∧ IsUnit (altIndefPrecond M K 1 1) ∧
      realTwoBlockMatrix M K 1 1 *ᵥ
        Sum.elim (complexToRealPair y_bar) (complexToRealPair q_bar) = realTwoBlockRhs M y_bar_d ∧
      asssRealMatrix M K 1 1 *ᵥ asssRealVec y_bar q_bar = asssRealRhs M y_bar_d ∧
      (presbInnerS M K 1 1).PosDef ∧ ∃ lam ∈ spectrum ℂ
        (((presbPrecond M K 1 1)⁻¹ * realTwoBlockMatrix M K 1 1).map Complex.ofReal),
        lam.im = 0 ∧ lam.re ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  let a := LinearMap.mk₂ ℝ (fun x y : EuclideanSpace ℝ (Fin 2) ↦ 2 * (x 0 * y 0) + x 1 * y 1)
    (fun _ _ _ ↦ by simp [PiLp.add_apply]; ring) (fun _ _ _ ↦ by simp [PiLp.smul_apply]; ring)
    (fun _ _ _ ↦ by simp [PiLp.add_apply]; ring) (fun _ _ _ ↦ by simp [PiLp.smul_apply]; ring)
  let ι : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
  let Φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]]
  have hli : LinearIndependent ℝ Φ := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp hc) 0; have h1 := congrFun (congrArg WithLp.ofLp hc) 1
    simp only [Φ, Fin.sum_univ_two, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, smul_eq_mul,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, zero_add] at h0 h1
    fin_cases i <;> dsimp <;> linarith
  have ⟨hM, hK⟩ := galerkin_posDef_mass_stiffness ι a Φ hli
    (fun _ _ hxy ↦ Subtype.ext (by simpa [ι] using hxy))
    (fun u _ v _ ↦ by change 2 * (u 0 * v 0) + u 1 * v 1 = 2 * (v 0 * u 0) + v 1 * u 1; ring)
    one_pos fun w _ ↦ by
      change 1 * ‖w‖ ^ 2 ≤ 2 * (w 0 * w 0) + w 1 * w 1
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; nlinarith [sq_nonneg (w 0)]
  let M := Matrix.gramMass ι Φ; let K := Matrix.galerkinStiffness a Φ
  let y_bar_d : Fin 2 → ℂ := ![1, Complex.I]
  obtain ⟨v, hv, -⟩ := existsUnique_kktSystem hM hK.isHermitian.isSymm one_pos 1 y_bar_d
  let y_bar := fun i ↦ v (0, i); let u_bar := fun i ↦ v (1, i); let p_bar := fun i ↦ v (2, i)
  have hkkt : kktMatrix M K 1 1 *ᵥ kktVec y_bar u_bar p_bar = kktRhs M y_bar_d :=
    (kktVec_surjective v).symm ▸ hv
  have h2 := ((kktSystem_iff_complexTwoBlock hM one_pos 1 y_bar_d y_bar u_bar p_bar).mp hkkt).2
  let T := ((presbPrecond M K 1 1)⁻¹ * realTwoBlockMatrix M K 1 1).map Complex.ofReal
  obtain ⟨lam, hlam_root⟩ := (IsAlgClosed.splits T.charpoly).exists_eval_eq_zero <| by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic T).ne_zero,
      Matrix.charpoly_natDegree_eq_dim]; norm_num
  have hlam_mem : lam ∈ spectrum ℂ T := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hlam_root
  exact ⟨a, ι, Φ, y_bar_d, y_bar, u_bar, p_bar, ((Real.sqrt 1 : ℂ)⁻¹) • p_bar, hM, hK,
    by simp [Matrix.gramMass_apply, ι, Φ, PiLp.inner_apply, Fin.sum_univ_two],
    (isMinimizer_iff_kktSystem hM hK.isHermitian.isSymm one_pos 1 y_bar_d y_bar u_bar).mpr
      ⟨p_bar, hkkt⟩, hkkt, h2, posDef_blockDiagPrecond hM hK.posSemidef 1 zero_le_one,
    isUnit_altIndefPrecond hM hK.posSemidef 1 1,
    (complexTwoBlock_iff_realTwoBlock hM.isHermitian.isSymm hK.isHermitian.isSymm 1 1 y_bar_d
      y_bar _).mp h2,
    (asssRealSystem_iff_complexTwoBlock M K 1 1 y_bar_d y_bar _).mpr h2,
    posDef_presbInnerS hM hK.posSemidef one_pos zero_le_one, lam, hlam_mem,
    presbPrecond_spectrum_subset hM hK.posSemidef one_pos 1 hlam_mem⟩

end Papers.arxiv_2011_06818
