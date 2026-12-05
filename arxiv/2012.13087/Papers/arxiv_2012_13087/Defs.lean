module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sarowar Morshed, Sabbir Ahmad, Md
   Noor-E-Alam, "Stochastic Steepest Descent Methods for Linear Systems: Greedy Sampling &
   Momentum", arXiv:2012.13087 (v1), https://arxiv.org/abs/2012.13087. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.CovariancePseudoInverse
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.LinearAlgebra.Matrix.PosSemidef

import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Core Definitions and Stochastic Reformulation for SSD and SSDM

Foundational definitions, variational characterizations, and algebraic identities for Stochastic
Steepest Descent (`SSD`) and Stochastic Steepest Descent with Momentum (`SSDM`) for consistent
linear systems $A x = b$:

1. Weighted inner products and quadratic norms $\|v\|_M^2 = v^\top M v$, congruence helper
   `matInner_congr_mul`, symmetric square root $G^{1/2}$, inverse square root $G^{-1/2}$, and
   symmetric Moore–Penrose pseudoinverse `symmPinv`.
2. Sketching problem structure `SketchProblem`, canonical weighted least-norm solution `optSol`
   minimizing $\|x - t\|_G^2$ over $\{x \mid A x = b\}$, projection matrices $H_i$, sketch Gram
   matrices $Z_i = A^\top H_i A$, symmetrized operators $T_i = G^{-1/2} Z_i G^{-1/2}$, total matrix
   $\mathbf{T} = \sum_i T_i$, and sketch objectives $f_i(x) = \frac{1}{2}\|A x - b\|_{H_i}^2$.
3. Nonzero spectral quantities $\mu_1(i)$, $\mu_1^+(i)$, $\mu_2(i)$, $\sigma_i$, $\mu_1^+$,
   $\mu_2$, and positivity properties under exactness.
4. Exactness of the stochastic reformulation, variational characterization of `spStep`, exact
   line-search optimality of `ssdStepsize`, positive-definite sketch collapse, Chebyshev's
   monotone sum inequality (`skmSeqWeightedSum`), and null-space/range sandwich invariance.

## Main declarations

- `Papers.«arxiv-2012.13087».matInner`, `Papers.«arxiv-2012.13087».matNormSq`,
  `Papers.«arxiv-2012.13087».matInner_congr_mul`, `Papers.«arxiv-2012.13087».matrixHalf`,
  `Papers.«arxiv-2012.13087».matrixInvHalf`, `Papers.«arxiv-2012.13087».symmPinv`,
  `Papers.«arxiv-2012.13087».minPosEigenvalue`
- `Papers.«arxiv-2012.13087».SketchProblem`, `Papers.«arxiv-2012.13087».SketchProblem.optSol`,
  `Papers.«arxiv-2012.13087».SketchProblem.sketchProjH`,
  `Papers.«arxiv-2012.13087».SketchProblem.sketchZ`,
  `Papers.«arxiv-2012.13087».SketchProblem.sketchT`,
  `Papers.«arxiv-2012.13087».SketchProblem.totalT`,
  `Papers.«arxiv-2012.13087».SketchProblem.sketchObj`,
  `Papers.«arxiv-2012.13087».SketchProblem.sketchGradG`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssdStepsize`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssdStep`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssdmStep`,
  `Papers.«arxiv-2012.13087».SketchProblem.spStep`,
  `Papers.«arxiv-2012.13087».SketchProblem.skmStep`
- `Papers.«arxiv-2012.13087».skmSeqWeightedSum`,
  `Papers.«arxiv-2012.13087».null_mul_mul_eq_null`

## Source correspondence

- `sample.tex`:
  - Section 1, eq. `(1)`: `SketchProblem`, `optSol`, `isUniqueMin_optSol`, `eq_optSol_iff`
  - Section 2, eqs. `(2)–(4)`: `spStep`, `spStep_sketched_eq`, `spStep_isUniqueMin_sketched`,
    `skmStep`
  - Section 3, eqs. `(5)–(8)`: `sketchProjH`, `sketchZ`, `sketchObj`, `sketchGrad`, `sketchGradG`,
    `expectedObj`, `exactness_expectedObj_iff`, `exactness_equiv`
  - Section 4, Definition 1 & Subsections 4.1–4.2: `sketchT`, `totalT`, `minPosEigenvalue`,
    `mu1Of`, `mu1PosOf`, `mu2Of`, `sigmaOf`, `globalMu2`, `globalMu1Pos`, `ssdStepsize`, `ssdStep`,
    `sketchObj_ssdStep_one_eq`, `ssdStepsize_isMin_lineSearch`, `ssdmStep`
  - Appendix, Lemma 20 (`lem:skmseq`) & Lemma 22 (`lem:gower`): `skmSeqWeightedSum`,
    `null_mul_mul_eq_null`

## Formalization Notes

None in the scope of this module.
-/

@[expose] public section

namespace Papers.arxiv_2012_13087

open Matrix
open scoped MatrixOrder InnerProductSpace

section LinearAlgebraHelpers

private theorem dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) : x ⬝ᵥ (Aᵀ *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_transpose]

variable {n : Type*} [Fintype n]
/-- Weighted bilinear form `⟪u, v⟫_M = u ⬝ᵥ (M *ᵥ v)` associated with a square matrix `M`. -/
def matInner (M : Matrix n n ℝ) (u v : n → ℝ) : ℝ := u ⬝ᵥ (M *ᵥ v)
/-- Definitional unfolding of `matInner`. -/
theorem matInner_def (M : Matrix n n ℝ) (u v : n → ℝ) : matInner M u v = u ⬝ᵥ (M *ᵥ v) := rfl
/-- Weighted bilinear form with respect to the identity matrix reduces to the dot product. -/
@[simp, grind =]
theorem matInner_one [DecidableEq n] (u v : n → ℝ) : matInner (1 : Matrix n n ℝ) u v = u ⬝ᵥ v := by
  simp [matInner]
/-- Weighted bilinear form with respect to the zero matrix vanishes. -/
@[simp, grind =]
theorem matInner_zero (u v : n → ℝ) : matInner (0 : Matrix n n ℝ) u v = 0 := by simp [matInner]
/-- Weighted quadratic form `‖v‖_M^2 = v ⬝ᵥ (M *ᵥ v)` associated with a square matrix `M`. -/
def matNormSq (M : Matrix n n ℝ) (v : n → ℝ) : ℝ := v ⬝ᵥ (M *ᵥ v)
/-- Definitional unfolding of `matNormSq`. -/
theorem matNormSq_def (M : Matrix n n ℝ) (v : n → ℝ) : matNormSq M v = v ⬝ᵥ (M *ᵥ v) := rfl
/-- The weighted quadratic form vanishes at the zero vector. -/
@[simp, grind =]
theorem matNormSq_zero_vec (M : Matrix n n ℝ) : matNormSq M 0 = 0 := by simp [matNormSq]
/-- The weighted quadratic form of the zero matrix vanishes everywhere. -/
@[simp, grind =]
theorem matNormSq_zero_mat (v : n → ℝ) : matNormSq (0 : Matrix n n ℝ) v = 0 := by simp [matNormSq]
/-- The weighted quadratic form of the identity matrix is the Euclidean squared norm `v ⬝ᵥ v`. -/
@[simp, grind =]
theorem matNormSq_one [DecidableEq n] (v : n → ℝ) : matNormSq (1 : Matrix n n ℝ) v = v ⬝ᵥ v := by
  simp [matNormSq]
/-- Negation invariance of `matNormSq`. -/
theorem matNormSq_neg (M : Matrix n n ℝ) (v : n → ℝ) : matNormSq M (-v) = matNormSq M v := by
  simp [matNormSq, Matrix.mulVec_neg]
/-- Quadratic homogeneity of `matNormSq` under scalar multiplication. -/
theorem matNormSq_smul (M : Matrix n n ℝ) (c : ℝ) (v : n → ℝ) :
    matNormSq M (c • v) = c ^ 2 * matNormSq M v := by
  simp only [matNormSq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
/-- Symmetry of the bilinear form `u ⬝ᵥ (M *ᵥ v)` for a symmetric matrix `M`. -/
theorem symm_dotProduct_mulVec_comm {M : Matrix n n ℝ} (hM : M.IsSymm) (u v : n → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  nth_rw 1 [← hM.eq]; rw [dotProduct_transpose_mulVec, dotProduct_comm]
/-- Polarization expansion of `matNormSq M (u + v)` for symmetric `M`. -/
theorem matNormSq_add {M : Matrix n n ℝ} (hM : M.IsSymm) (u v : n → ℝ) :
    matNormSq M (u + v) = matNormSq M u + 2 * matInner M u v + matNormSq M v := by
  have hcomm := symm_dotProduct_mulVec_comm hM v u
  simp only [matNormSq, matInner, Matrix.mulVec_add, dotProduct_add, add_dotProduct, hcomm]; ring
/-- Polarization expansion of `matNormSq M (u - v)` for symmetric `M`. -/
theorem matNormSq_sub {M : Matrix n n ℝ} (hM : M.IsSymm) (u v : n → ℝ) :
    matNormSq M (u - v) = matNormSq M u - 2 * matInner M u v + matNormSq M v := by
  rw [sub_eq_add_neg, matNormSq_add hM u (-v), matNormSq_neg]
  simp only [matInner, Matrix.mulVec_neg, dotProduct_neg]; ring
/-- Nonnegativity of `matNormSq M v` when `M` is positive semidefinite. -/
theorem matNormSq_nonneg_of_posSemidef {M : Matrix n n ℝ} (hM : M.PosSemidef) (v : n → ℝ) :
    0 ≤ matNormSq M v := by simpa [matNormSq] using hM.dotProduct_mulVec_nonneg v
/-- Strict positivity of `matNormSq M v` for nonzero `v` when `M` is positive definite. -/
theorem matNormSq_pos_of_posDef {M : Matrix n n ℝ} (hM : M.PosDef) {v : n → ℝ} (hv : v ≠ 0) :
    0 < matNormSq M v := by simpa [matNormSq] using hM.dotProduct_mulVec_pos hv
/-- For positive-definite `M`, `matNormSq M v = 0` holds if and only if `v = 0`. -/
theorem matNormSq_eq_zero_iff_of_posDef {M : Matrix n n ℝ} (hM : M.PosDef) (v : n → ℝ) :
    matNormSq M v = 0 ↔ v = 0 :=
  ⟨fun h ↦ by by_contra hv; exact (matNormSq_pos_of_posDef hM hv).ne' h, fun h ↦ by simp [h]⟩
/-- Congruence identity `(A *ᵥ u) ⬝ᵥ (M *ᵥ (A *ᵥ v)) = u ⬝ᵥ ((A * M * A) *ᵥ v)` for symmetric
`A`. -/
theorem matInner_congr_mul {M A : Matrix n n ℝ} (hA : A.IsSymm) (u v : n → ℝ) :
    (A *ᵥ u) ⬝ᵥ (M *ᵥ (A *ᵥ v)) = u ⬝ᵥ ((A * M * A) *ᵥ v) := by
  rw [← dotProduct_transpose_mulVec, hA.eq, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
/-- Symmetric matrix square root `G^{1/2}` via continuous functional calculus. -/
noncomputable def matrixHalf [DecidableEq n] (G : Matrix n n ℝ) : Matrix n n ℝ := CFC.sqrt G
/-- Definitional unfolding of `matrixHalf`. -/
theorem matrixHalf_def [DecidableEq n] (G : Matrix n n ℝ) : matrixHalf G = CFC.sqrt G := rfl
/-- Symmetric inverse matrix square root `G^{-1/2} = (G^{1/2})^{-1}`. -/
noncomputable def matrixInvHalf [DecidableEq n] (G : Matrix n n ℝ) : Matrix n n ℝ := (CFC.sqrt G)⁻¹
/-- Definitional unfolding of `matrixInvHalf`. -/
theorem matrixInvHalf_def [DecidableEq n] (G : Matrix n n ℝ) :
    matrixInvHalf G = (CFC.sqrt G)⁻¹ := rfl
/-- `matrixHalf G` is Hermitian. -/
theorem isHermitian_matrixHalf [DecidableEq n] (G : Matrix n n ℝ) : (matrixHalf G).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
/-- `matrixHalf G` is symmetric. -/
theorem isSymm_matrixHalf [DecidableEq n] (G : Matrix n n ℝ) : (matrixHalf G).IsSymm :=
  (isHermitian_matrixHalf G).isSymm
/-- `matrixHalf G` is positive semidefinite. -/
theorem posSemidef_matrixHalf [DecidableEq n] (G : Matrix n n ℝ) : (matrixHalf G).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
/-- `matrixHalf G` is positive definite whenever `G` is positive definite. -/
theorem posDef_matrixHalf [DecidableEq n] {G : Matrix n n ℝ} (hG : G.PosDef) :
    (matrixHalf G).PosDef :=
  (posSemidef_matrixHalf G).posDef_iff_isUnit.mpr (hG.isStrictlyPositive.isUnit_cfcSqrt G)
/-- `matrixInvHalf G` is positive definite whenever `G` is positive definite. -/
theorem posDef_matrixInvHalf [DecidableEq n] {G : Matrix n n ℝ} (hG : G.PosDef) :
    (matrixInvHalf G).PosDef := (posDef_matrixHalf hG).inv
/-- `matrixInvHalf G` is symmetric whenever `G` is positive definite. -/
theorem isSymm_matrixInvHalf [DecidableEq n] {G : Matrix n n ℝ} (hG : G.PosDef) :
    (matrixInvHalf G).IsSymm := (posDef_matrixInvHalf hG).isHermitian.isSymm
/-- Squaring `matrixHalf G` recovers a positive-semidefinite matrix `G`. -/
theorem matrixHalf_mul_self [DecidableEq n] {G : Matrix n n ℝ} (hG : G.PosSemidef) :
    matrixHalf G * matrixHalf G = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
/-- Right inverse identity `G^{1/2} G^{-1/2} = I` for positive-definite `G`. -/
theorem matrixHalf_mul_matrixInvHalf [DecidableEq n] {G : Matrix n n ℝ} (hG : G.PosDef) :
    matrixHalf G * matrixInvHalf G = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_matrixHalf hG).isUnit)
/-- Left inverse identity `G^{-1/2} G^{1/2} = I` for positive-definite `G`. -/
theorem matrixInvHalf_mul_matrixHalf [DecidableEq n] {G : Matrix n n ℝ} (hG : G.PosDef) :
    matrixInvHalf G * matrixHalf G = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_matrixHalf hG).isUnit)
/-- Squaring `matrixInvHalf G` recovers `G⁻¹` for positive-definite `G`. -/
theorem matrixInvHalf_mul_self [DecidableEq n] {G : Matrix n n ℝ} (hG : G.PosDef) :
    matrixInvHalf G * matrixInvHalf G = G⁻¹ := by
  symm; apply Matrix.inv_eq_right_inv
  calc G * (matrixInvHalf G * matrixInvHalf G)
      = (matrixHalf G * matrixHalf G) * (matrixInvHalf G * matrixInvHalf G) := by
        rw [matrixHalf_mul_self hG.posSemidef]
    _ = matrixHalf G * (matrixHalf G * matrixInvHalf G) * matrixInvHalf G := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [matrixHalf_mul_matrixInvHalf hG, Matrix.mul_one, matrixHalf_mul_matrixInvHalf hG]
/-- Euclidean squared norm of `G^{1/2} v` equals `‖v‖_G^2` for positive-semidefinite `G`. -/
theorem matNormSq_matrixHalf_eq [DecidableEq n] {G : Matrix n n ℝ} (hG : G.PosSemidef)
    (v : n → ℝ) : (matrixHalf G *ᵥ v) ⬝ᵥ (matrixHalf G *ᵥ v) = matNormSq G v := by
  rw [← dotProduct_transpose_mulVec, (isSymm_matrixHalf G).eq, mulVec_mulVec,
    matrixHalf_mul_self hG, matNormSq_def]

private theorem posSemidef_quad_eq_zero_iff {M : Matrix n n ℝ} (hM : M.PosSemidef) (v : n → ℝ) :
    v ⬝ᵥ (M *ᵥ v) = 0 ↔ M *ᵥ v = 0 := by
  classical
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by simp [hv]⟩
  have hhalf : (matrixHalf M *ᵥ v) ⬝ᵥ (matrixHalf M *ᵥ v) = 0 := by
    simpa [matNormSq_def] using (matNormSq_matrixHalf_eq hM v).trans h0
  rw [← matrixHalf_mul_self hM, ← mulVec_mulVec, dotProduct_self_eq_zero.mp hhalf, mulVec_zero]
/-- Real symmetric Moore–Penrose pseudoinverse for positive-semidefinite matrices via
`Matrix.covariancePseudoInverse`. -/
noncomputable def symmPinv [DecidableEq n] (M : Matrix n n ℝ) : Matrix n n ℝ :=
  M.covariancePseudoInverse
/-- Definitional unfolding of `symmPinv`. -/
theorem symmPinv_def [DecidableEq n] (M : Matrix n n ℝ) : symmPinv M = M.covariancePseudoInverse :=
  rfl

end LinearAlgebraHelpers

section SpectralDefinitions

variable {n : Type*} [Fintype n]

/-- Largest real eigenvalue `λ_max(M)` of a symmetric matrix `M` (guarded to `0` when `n` is
empty or `M` is not symmetric). -/
noncomputable def maxEigenvalueReal (M : Matrix n n ℝ) : ℝ := by
  classical
  exact if hM : M.IsHermitian then
    if hn : Nonempty n then have : Nonempty n := hn; hM.maxEigenvalue else 0 else 0
/-- Definitional unfolding of `maxEigenvalueReal`. -/
theorem maxEigenvalueReal_def (M : Matrix n n ℝ) : maxEigenvalueReal M = by
      classical
      exact if hM : M.IsHermitian then
        if hn : Nonempty n then have : Nonempty n := hn; hM.maxEigenvalue else 0 else 0 := rfl
/-- Smallest real eigenvalue `λ_min(M)` of a symmetric matrix `M` (guarded to `0` when `n` is
empty or `M` is not symmetric). -/
noncomputable def minEigenvalueReal (M : Matrix n n ℝ) : ℝ := by
  classical
  exact if hM : M.IsHermitian then
    if hn : Nonempty n then have : Nonempty n := hn; hM.minEigenvalue else 0 else 0
/-- Definitional unfolding of `minEigenvalueReal`. -/
theorem minEigenvalueReal_def (M : Matrix n n ℝ) : minEigenvalueReal M = by
      classical
      exact if hM : M.IsHermitian then
        if hn : Nonempty n then have : Nonempty n := hn; hM.minEigenvalue else 0 else 0 := rfl
/-- Smallest strictly positive eigenvalue `λ_min^+(M)` of a symmetric matrix `M` (guarded to `0`
if `M` has no strictly positive eigenvalues or is not symmetric). -/
noncomputable def minPosEigenvalue (M : Matrix n n ℝ) : ℝ := by
  classical
  exact if hM : M.IsHermitian then sInf {x : ℝ | x ∈ Set.range hM.eigenvalues ∧ 0 < x} else 0
/-- Definitional unfolding of `minPosEigenvalue`. -/
theorem minPosEigenvalue_def (M : Matrix n n ℝ) : minPosEigenvalue M = by
      classical
      exact if hM : M.IsHermitian then sInf {x : ℝ | x ∈ Set.range hM.eigenvalues ∧ 0 < x}
      else 0 := rfl
/-- The smallest strictly positive eigenvalue of the zero matrix is `0`. -/
@[simp, grind =] theorem minPosEigenvalue_zero : minPosEigenvalue (0 : Matrix n n ℝ) = 0 := by
  classical
  have hZ : (0 : Matrix n n ℝ).IsHermitian := isHermitian_zero
  have hset : {x : ℝ | x ∈ Set.range hZ.eigenvalues ∧ 0 < x} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨i, rfl⟩; rw [hZ.eigenvalues_eq_zero_iff.mpr rfl]; simp
  rw [minPosEigenvalue_def, dite_eq_left hZ, hset, Real.sInf_empty]

/-- `minPosEigenvalue M` is always nonnegative. -/
theorem minPosEigenvalue_nonneg {M : Matrix n n ℝ} : 0 ≤ minPosEigenvalue M := by
  classical
  rw [minPosEigenvalue_def]; split_ifs with hM
  · by_cases hne : {x : ℝ | x ∈ Set.range hM.eigenvalues ∧ 0 < x}.Nonempty
    · exact Real.sInf_nonneg fun _ hx ↦ hx.2.le
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
  · exact le_rfl

private theorem nonempty_pos_eig_of_ne_zero [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (hne : M ≠ 0) :
    {x : ℝ | x ∈ Set.range hM.isHermitian.eigenvalues ∧ 0 < x}.Nonempty := by
  by_contra hEmp
  rw [Set.not_nonempty_iff_eq_empty] at hEmp
  have heig0 : ∀ i : n, hM.isHermitian.eigenvalues i = 0 := fun i ↦ by
    by_contra hni
    have hmem : hM.isHermitian.eigenvalues i ∈
        {x : ℝ | x ∈ Set.range hM.isHermitian.eigenvalues ∧ 0 < x} :=
      ⟨⟨i, rfl⟩, lt_of_le_of_ne (hM.eigenvalues_nonneg i) (Ne.symm hni)⟩
    rw [hEmp] at hmem; exact hmem
  exact hne (hM.isHermitian.eigenvalues_eq_zero_iff.mp (funext heig0))

/-- For a positive-semidefinite matrix `M`, `0 < minPosEigenvalue M` holds iff `M ≠ 0`. -/
theorem minPosEigenvalue_pos_iff {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    0 < minPosEigenvalue M ↔ M ≠ 0 := by
  classical
  have hH := hM.isHermitian
  refine ⟨fun hpos h0 ↦ ?_, fun hne ↦ ?_⟩
  · subst h0; rw [minPosEigenvalue_zero] at hpos; exact lt_irrefl 0 hpos
  · rw [minPosEigenvalue_def, dite_eq_left hH]
    have hSfin : {x : ℝ | x ∈ Set.range hH.eigenvalues ∧ 0 < x}.Finite :=
      (Set.finite_range hH.eigenvalues).subset fun _ hx ↦ hx.1
    rw [hSfin.lt_csInf_iff (nonempty_pos_eig_of_ne_zero hM hne)]
    exact fun _ hx ↦ hx.2

/-- For nonzero positive-semidefinite `M`, `minPosEigenvalue M` is the least positive eigenvalue. -/
theorem isLeast_minPosEigenvalue [DecidableEq n] {M : Matrix n n ℝ} (hM : M.PosSemidef)
    (hne : M ≠ 0) :
    IsLeast {x : ℝ | x ∈ Set.range hM.isHermitian.eigenvalues ∧ 0 < x} (minPosEigenvalue M) := by
  classical
  have hH := hM.isHermitian
  rw [minPosEigenvalue_def, dite_eq_left hH]
  set S : Set ℝ := {x : ℝ | x ∈ Set.range hH.eigenvalues ∧ 0 < x}
  have hSfin : S.Finite := (Set.finite_range hH.eigenvalues).subset fun _ hx ↦ hx.1
  have hSne : S.Nonempty := nonempty_pos_eig_of_ne_zero hM hne
  refine ⟨?_, fun _ hx ↦ csInf_le hSfin.bddBelow hx⟩
  let F : Finset ℝ := hSfin.toFinset
  have hFne : F.Nonempty := hSfin.toFinset_nonempty.mpr hSne
  have heq : sInf S = F.min' hFne :=
    le_antisymm (csInf_le hSfin.bddBelow (hSfin.mem_toFinset.mp (Finset.min'_mem F hFne)))
      (le_csInf hSne fun x hx ↦ F.min'_le x (hSfin.mem_toFinset.mpr hx))
  change sInf S ∈ S; rw [heq]; exact hSfin.mem_toFinset.mp (Finset.min'_mem F hFne)

/-- For a positive-definite matrix `M` on a nonempty index type, `minPosEigenvalue M` equals
`minEigenvalueReal M`. -/
theorem minPosEigenvalue_eq_minEigenvalue_of_posDef [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.PosDef) : minPosEigenvalue M = minEigenvalueReal M := by
  classical
  have hH := hM.isHermitian
  have hne_zero : M ≠ 0 := fun h0 ↦ by
    obtain ⟨i⟩ := ‹Nonempty n›
    have hpos := hM.eigenvalues_pos i
    rw [hH.eigenvalues_eq_zero_iff.mpr h0, Pi.zero_apply] at hpos; exact lt_irrefl 0 hpos
  rw [minEigenvalueReal_def, dite_eq_left hH, dite_eq_left ‹Nonempty n›]
  have hleast := isLeast_minPosEigenvalue hM.posSemidef hne_zero
  have hset : {x : ℝ | x ∈ Set.range hH.eigenvalues ∧ 0 < x} = Set.range hH.eigenvalues := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_range, and_iff_left_iff_imp]
    rintro ⟨i, rfl⟩; exact hM.eigenvalues_pos i
  rw [hset] at hleast
  exact hleast.unique (by simpa using hH.isLeast_range_eigenvalues_minEigenvalue)

/-- `minEigenvalueReal M ≤ maxEigenvalueReal M` for any symmetric matrix `M`. -/
theorem minEigenvalueReal_le_maxEigenvalueReal {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    minEigenvalueReal M ≤ maxEigenvalueReal M := by
  classical
  rw [minEigenvalueReal_def, maxEigenvalueReal_def, dite_eq_left hM, dite_eq_left hM]
  split_ifs with hn
  · have : Nonempty n := hn; exact hM.minEigenvalue_le_maxEigenvalue
  · exact le_rfl

/-- `minPosEigenvalue M ≤ maxEigenvalueReal M` for any positive-semidefinite matrix `M`. -/
theorem minPosEigenvalue_le_maxEigenvalueReal {M : Matrix n n ℝ}
    (hM : M.PosSemidef) : minPosEigenvalue M ≤ maxEigenvalueReal M := by
  classical
  by_cases h0 : M = 0
  · subst h0; rw [minPosEigenvalue_zero, maxEigenvalueReal_def, dite_eq_left isHermitian_zero]
    split_ifs with hn
    · have : Nonempty n := hn; simp [IsHermitian.maxEigenvalue_zero]
    · exact le_rfl
  · have hne : Nonempty n := by
      by_contra hE; rw [not_nonempty_iff] at hE; exact h0 (Matrix.ext fun i _ ↦ (hE.false i).elim)
    have : Nonempty n := hne
    rw [maxEigenvalueReal_def, dite_eq_left hM.isHermitian, dite_eq_left hne]
    obtain ⟨⟨i, hi⟩, _⟩ := (isLeast_minPosEigenvalue hM h0).1
    rw [← hi]; exact hM.isHermitian.eigenvalues_le_maxEigenvalue i

/-- Rayleigh lower bound `minEigenvalueReal M * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)` for symmetric `M`. -/
theorem minEigenvalueReal_mul_dotProduct_le {M : Matrix n n ℝ} (hM : M.IsHermitian) (v : n → ℝ) :
    minEigenvalueReal M * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  classical
  rw [minEigenvalueReal_def, dite_eq_left hM]; split_ifs with hn
  · have : Nonempty n := hn; exact hM.minEigenvalue_mul_dotProduct_le v
  · rw [not_nonempty_iff] at hn; have hv0 : v = 0 := funext fun i ↦ (hn.false i).elim; simp [hv0]

/-- Rayleigh upper bound `v ⬝ᵥ (M *ᵥ v) ≤ maxEigenvalueReal M * (v ⬝ᵥ v)` for symmetric `M`. -/
theorem dotProduct_le_maxEigenvalueReal_mul {M : Matrix n n ℝ} (hM : M.IsHermitian) (v : n → ℝ) :
    v ⬝ᵥ (M *ᵥ v) ≤ maxEigenvalueReal M * (v ⬝ᵥ v) := by
  classical
  rw [maxEigenvalueReal_def, dite_eq_left hM]; split_ifs with hn
  · have : Nonempty n := hn; exact hM.dotProduct_le_maxEigenvalue_mul v
  · rw [not_nonempty_iff] at hn; have hv0 : v = 0 := funext fun i ↦ (hn.false i).elim; simp [hv0]

/-- Nonnegativity of `maxEigenvalueReal M` for positive-semidefinite `M`. -/
theorem maxEigenvalueReal_nonneg_of_posSemidef {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    0 ≤ maxEigenvalueReal M := by
  classical
  rw [maxEigenvalueReal_def, dite_eq_left hM.isHermitian]; split_ifs with hn
  · have : Nonempty n := hn; obtain ⟨i⟩ := hn
    exact (hM.eigenvalues_nonneg i).trans (hM.isHermitian.eigenvalues_le_maxEigenvalue i)
  · exact le_rfl

/-- Nonnegativity of `minEigenvalueReal M` for positive-semidefinite `M`. -/
theorem minEigenvalueReal_nonneg_of_posSemidef {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    0 ≤ minEigenvalueReal M := by
  classical
  rw [minEigenvalueReal_def, dite_eq_left hM.isHermitian]; split_ifs with hn
  · have : Nonempty n := hn
    rcases hM.isHermitian.isLeast_range_eigenvalues_minEigenvalue.1 with ⟨i, hi⟩
    exact hi ▸ hM.eigenvalues_nonneg i
  · exact le_rfl

/-- Restricted Rayleigh–Courant–Fischer lower bound on `range(M)`: for positive-semidefinite `M`
and `v ∈ range(M)`, `minPosEigenvalue M * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)`. -/
theorem minPosEigenvalue_mul_dotProduct_le_of_range {M : Matrix n n ℝ}
    (hM : M.PosSemidef) {v : n → ℝ} (hv : v ∈ LinearMap.range M.mulVecLin) :
    minPosEigenvalue M * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
  classical
  rcases eq_or_ne M 0 with rfl | hne
  · simp
  · have hH := hM.isHermitian
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 v
    have hker_orth : ∀ i : n, hH.eigenvalues i = 0 → (hH.eigenvectorBasis.repr x i) = 0 := by
      intro i hi0; obtain ⟨w, hw⟩ := hv
      have hbw : M *ᵥ (hH.eigenvectorBasis i).ofLp = 0 := by
        rw [hH.mulVec_eigenvectorBasis, hi0, zero_smul]
      have hwx : M *ᵥ w = x.ofLp := by change M.mulVecLin w = v at hw; simpa [x] using hw
      have h1 : (hH.eigenvectorBasis i).ofLp ⬝ᵥ x.ofLp = 0 := by
        rw [← hwx, symm_dotProduct_mulVec_comm hH.isSymm (hH.eigenvectorBasis i).ofLp w, hbw,
          dotProduct_zero]
      rw [hH.eigenvectorBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
      simpa only [dotProduct_comm] using h1
    have hnorm : v ⬝ᵥ v = ∑ i : n, (hH.eigenvectorBasis.repr x i) ^ 2 := by
      calc v ⬝ᵥ v = ∑ i, v i ^ 2 := by simp [dotProduct, sq]
        _ = ‖hH.eigenvectorBasis.repr x‖ ^ 2 := by
            rw [← EuclideanSpace.real_norm_sq_eq x, LinearIsometryEquiv.norm_map]
        _ = ∑ i, (hH.eigenvectorBasis.repr x i) ^ 2 :=
            EuclideanSpace.real_norm_sq_eq (hH.eigenvectorBasis.repr x)
    have hquad : v ⬝ᵥ (M *ᵥ v) =
        ∑ i : n, hH.eigenvalues i * (hH.eigenvectorBasis.repr x i) ^ 2 := by
      have hrepr : ∀ i, hH.eigenvectorBasis.repr (WithLp.toLp 2 (M *ᵥ v)) i =
          hH.eigenvalues i * hH.eigenvectorBasis.repr x i := fun i ↦ by
        rw [hH.eigenvectorBasis.repr_apply_apply, hH.eigenvectorBasis.repr_apply_apply]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
        rw [dotProduct_comm (M *ᵥ v) (hH.eigenvectorBasis i).ofLp,
          ← symm_dotProduct_mulVec_comm hH.isSymm v (hH.eigenvectorBasis i).ofLp,
          hH.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, dotProduct_comm]
      calc v ⬝ᵥ (M *ᵥ v) = ⟪x, WithLp.toLp 2 (M *ᵥ v)⟫_ℝ := by
            rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
        _ = ⟪hH.eigenvectorBasis.repr x,
              hH.eigenvectorBasis.repr (WithLp.toLp 2 (M *ᵥ v))⟫_ℝ :=
            (hH.eigenvectorBasis.repr.inner_map_map _ _).symm
        _ = ∑ i, hH.eigenvalues i * (hH.eigenvectorBasis.repr x i) ^ 2 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
            simp only [dotProduct, hrepr]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hnorm, hquad, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi0 : hH.eigenvalues i = 0
    · simp [hker_orth i hi0]
    · exact mul_le_mul_of_nonneg_right
        ((isLeast_minPosEigenvalue hM hne).2
          ⟨⟨i, rfl⟩, lt_of_le_of_ne (hM.eigenvalues_nonneg i) (Ne.symm hi0)⟩) (sq_nonneg _)

end SpectralDefinitions

section AuxiliaryLemmas

/-- Chebyshev sum inequality for finite monotone sequences: if `x` and `y` are monotone on `Fin N`
with `0 < N`, the product of the arithmetic mean of `x` and the sum of `y` does not exceed
`∑ k, x k * y k`. -/
theorem skmSeqWeightedSum {N : ℕ} (hN : 0 < N) {x y : Fin N → ℝ}
    (hx_mono : Monotone x) (hy_mono : Monotone y) :
    ((∑ k : Fin N, x k) / N) * (∑ k : Fin N, y k) ≤ ∑ k : Fin N, x k * y k := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hN)]
  have hsum : (∑ k : Fin N, x k * y k) * (N : ℝ) - (∑ k : Fin N, x k) * (∑ j : Fin N, y j) =
      ∑ k : Fin N, ∑ j : Fin N, (x k - x j) * (y k - y j) / 2 := by
    have h1 : ∑ k : Fin N, ∑ j : Fin N, (x k - x j) * (y k - y j) =
        2 * ((∑ k : Fin N, x k * y k) * (N : ℝ) - (∑ k : Fin N, x k) * (∑ j : Fin N, y j)) := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    simp only [← Finset.sum_div, h1]; ring
  rw [← sub_nonneg, hsum]
  refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ div_nonneg ?_ (by norm_num)
  rcases le_total k j with hkj | hjk
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hx_mono hkj))
      (sub_nonpos.mpr (hy_mono hkj))
  · exact mul_nonneg (sub_nonneg.mpr (hx_mono hjk)) (sub_nonneg.mpr (hy_mono hjk))

/-- Null-space and range invariance under positive-semidefinite sandwiching: if `P` is positive
semidefinite and `ker P ≤ ker Mᵀ`, then `ker M = ker (Mᵀ * P * M)` and
`range Mᵀ = range (Mᵀ * P * M)`. -/
theorem null_mul_mul_eq_null {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m m ℝ} (hP : P.PosSemidef) (M : Matrix m n ℝ)
    (hnull : LinearMap.ker P.mulVecLin ≤ LinearMap.ker Mᵀ.mulVecLin) :
    LinearMap.ker M.mulVecLin = LinearMap.ker (Mᵀ * P * M).mulVecLin ∧
      LinearMap.range Mᵀ.mulVecLin = LinearMap.range (Mᵀ * P * M).mulVecLin := by
  classical
  have hker : LinearMap.ker M.mulVecLin = LinearMap.ker (Mᵀ * P * M).mulVecLin := by
    ext v; simp only [LinearMap.mem_ker, mulVecLin_apply]
    refine ⟨fun hv ↦ by rw [← mulVec_mulVec, ← mulVec_mulVec, hv, mulVec_zero, mulVec_zero],
      fun hv ↦ ?_⟩
    have hquad : (M *ᵥ v) ⬝ᵥ (P *ᵥ (M *ᵥ v)) = 0 := by
      rw [← dotProduct_transpose_mulVec, mulVec_mulVec, mulVec_mulVec, hv, dotProduct_zero]
    have hMTM : Mᵀ *ᵥ (M *ᵥ v) = 0 := hnull ((posSemidef_quad_eq_zero_iff hP (M *ᵥ v)).mp hquad)
    have hMM : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = 0 := by
      rw [← dotProduct_transpose_mulVec, hMTM, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hMM
  refine ⟨hker, ?_⟩
  have hle : LinearMap.range (Mᵀ * P * M).mulVecLin ≤ LinearMap.range Mᵀ.mulVecLin := by
    rintro _ ⟨v, rfl⟩; refine ⟨P *ᵥ (M *ᵥ v), ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc]
  symm; apply Submodule.eq_of_le_of_finrank_le hle
  have h2 : Module.finrank ℝ (LinearMap.range M.mulVecLin) +
      Module.finrank ℝ (LinearMap.ker M.mulVecLin) = Fintype.card n := by
    simpa using LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h3 : Module.finrank ℝ (LinearMap.range (Mᵀ * P * M).mulVecLin) +
      Module.finrank ℝ (LinearMap.ker (Mᵀ * P * M).mulVecLin) = Fintype.card n := by
    simpa using LinearMap.finrank_range_add_finrank_ker (Mᵀ * P * M).mulVecLin
  have hrk1 : Mᵀ.rank = Module.finrank ℝ (LinearMap.range Mᵀ.mulVecLin) :=
    Mᵀ.rank_eq_finrank_range_toLin (Pi.basisFun ℝ n) (Pi.basisFun ℝ m)
  have hrk2 : M.rank = Module.finrank ℝ (LinearMap.range M.mulVecLin) :=
    M.rank_eq_finrank_range_toLin (Pi.basisFun ℝ m) (Pi.basisFun ℝ n)
  have hrk : Module.finrank ℝ (LinearMap.range Mᵀ.mulVecLin) =
      Module.finrank ℝ (LinearMap.range M.mulVecLin) := by
    rw [← hrk1, ← hrk2, Matrix.rank_transpose]
  rw [← hker] at h3; omega

private theorem eq_zero_of_transpose_mul_self_eq_zero {α β : Type*} [Fintype α]
    {D : Matrix α β ℝ} (hD : Dᵀ * D = 0) : D = 0 := by
  ext i j
  have hdiag : ∑ r : α, D r j * D r j = 0 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hD j) j
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun r _ ↦ mul_self_nonneg (D r j)).mp hdiag i (Finset.mem_univ i))

end AuxiliaryLemmas

section CoreFramework

/-- Problem data for solving a consistent linear system `A *ᵥ x = b` via weighted least-norm
minimization `min_x ‖x - t‖_G^2` using a finite dictionary of sketching matrices
`S : Fin q → Matrix (Fin m) (Fin p) ℝ`. -/
@[ext]
structure SketchProblem (m n p q : ℕ) where
  /-- Constraint matrix `A ∈ ℝ^{m × n}`. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Right-hand side vector `b ∈ ℝ^m`. -/
  b : Fin m → ℝ
  /-- Target center vector `t ∈ ℝ^n` for the `G`-weighted least-norm objective. -/
  t : Fin n → ℝ
  /-- Steepest-descent metric matrix `G ∈ ℝ^{n × n}`. -/
  G : Matrix (Fin n) (Fin n) ℝ
  /-- Sketch-and-project metric matrix `B ∈ ℝ^{n × n}`. -/
  B : Matrix (Fin n) (Fin n) ℝ
  /-- Dictionary of `q` sketching matrices `S_i ∈ ℝ^{m × p}`. -/
  S : Fin q → Matrix (Fin m) (Fin p) ℝ
  /-- Positive definiteness of the steepest-descent metric matrix `G`. -/
  G_posDef : G.PosDef
  /-- Positive definiteness of the projection metric matrix `B`. -/
  B_posDef : B.PosDef
  /-- Consistency of the linear system `A *ᵥ x = b`. -/
  consistent : ∃ x : Fin n → ℝ, A *ᵥ x = b
  /-- Every row of `A` is nonzero. -/
  no_zero_rows : ∀ r : Fin m, A.row r ≠ 0

namespace SketchProblem

variable {m n p q : ℕ} (P : SketchProblem m n p q)

/-! ### Canonical Weighted Least-Norm Solution -/

/-- Canonical optimal solution `x* = argmin_{A x = b} ‖x - t‖_G^2`, constructed by orthogonally
projecting `G^{1/2}(x₀ - t)` onto `range(G^{-1/2} Aᵀ)` in Euclidean `n`-space for a feasible point
`x₀` and mapping back via `t + G^{-1/2} u_proj`. -/
noncomputable def optSol : Fin n → ℝ :=
  let u₀ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (matrixHalf P.G *ᵥ (P.consistent.choose - P.t))
  let U := LinearMap.range (matrixInvHalf P.G * P.Aᵀ).toEuclideanLin
  P.t + matrixInvHalf P.G *ᵥ (U.starProjection u₀).ofLp
/-- Definitional unfolding of `optSol`. -/
theorem optSol_def : P.optSol =
      let u₀ : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 (matrixHalf P.G *ᵥ (P.consistent.choose - P.t))
      let U := LinearMap.range (matrixInvHalf P.G * P.Aᵀ).toEuclideanLin
      P.t + matrixInvHalf P.G *ᵥ (U.starProjection u₀).ofLp := rfl
/-- The centered canonical solution `optSol - t` lies in `range(G⁻¹ Aᵀ)`. -/
theorem optSol_sub_t_mem_range : P.optSol - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin := by
  let u₀ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (matrixHalf P.G *ᵥ (P.consistent.choose - P.t))
  let U := LinearMap.range (matrixInvHalf P.G * P.Aᵀ).toEuclideanLin
  have hmem : U.starProjection u₀ ∈ U := by
    rw [Submodule.starProjection_apply]; exact Submodule.coe_mem _
  rcases hmem with ⟨y, hy⟩
  have hy_coord : (matrixInvHalf P.G * P.Aᵀ) *ᵥ y.ofLp = (U.starProjection u₀).ofLp :=
    congrArg WithLp.ofLp hy
  refine ⟨y.ofLp, ?_⟩
  calc (P.G⁻¹ * P.Aᵀ) *ᵥ y.ofLp
      = matrixInvHalf P.G *ᵥ ((matrixInvHalf P.G * P.Aᵀ) *ᵥ y.ofLp) := by
        rw [← matrixInvHalf_mul_self P.G_posDef, Matrix.mul_assoc, mulVec_mulVec]
    _ = P.optSol - P.t := by rw [hy_coord, optSol_def]; dsimp only [u₀, U]; abel

/-- The canonical minimizer `optSol` satisfies the linear system `A *ᵥ optSol = b`. -/
theorem A_mulVec_optSol : P.A *ᵥ P.optSol = P.b := by
  let x₀ := P.consistent.choose
  have hx₀ : P.A *ᵥ x₀ = P.b := P.consistent.choose_spec
  let u₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (matrixHalf P.G *ᵥ (x₀ - P.t))
  let U := LinearMap.range (matrixInvHalf P.G * P.Aᵀ).toEuclideanLin
  set uProj := U.starProjection u₀
  have horth : u₀ - uProj ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal u₀
  have hker : P.A *ᵥ (matrixInvHalf P.G *ᵥ (u₀.ofLp - uProj.ofLp)) = 0 := by
    apply dotProduct_self_eq_zero.mp
    set z := P.A *ᵥ (matrixInvHalf P.G *ᵥ (u₀.ofLp - uProj.ofLp))
    have hinner : ⟪u₀ - uProj, (matrixInvHalf P.G * P.Aᵀ).toEuclideanLin (WithLp.toLp 2 z)⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' U (u₀ - uProj)).mp horth _ ⟨_, rfl⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hinner
    change ((matrixInvHalf P.G * P.Aᵀ) *ᵥ z) ⬝ᵥ (u₀.ofLp - uProj.ofLp) = 0 at hinner
    have hdot : ((matrixInvHalf P.G * P.Aᵀ) *ᵥ z) ⬝ᵥ (u₀.ofLp - uProj.ofLp) = z ⬝ᵥ z := by
      rw [← dotProduct_transpose_mulVec]
      simp only [z, Matrix.transpose_mul, Matrix.transpose_transpose,
        (isSymm_matrixInvHalf P.G_posDef).eq, mulVec_mulVec]
    exact hdot.symm.trans hinner
  have hu₀_inv : matrixInvHalf P.G *ᵥ u₀.ofLp = x₀ - P.t := by
    dsimp only [u₀]; rw [mulVec_mulVec, matrixInvHalf_mul_matrixHalf P.G_posDef, one_mulVec]
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_eq_zero, hu₀_inv] at hker
  rw [optSol_def, Matrix.mulVec_add, ← hker, ← Matrix.mulVec_add, add_sub_cancel, hx₀]

/-- `G`-weighted Pythagorean decomposition around `optSol` for any solution `A *ᵥ x = b`. -/
theorem optSol_pythagoras {x : Fin n → ℝ} (hx : P.A *ᵥ x = P.b) : matNormSq P.G (x - P.t) =
      matNormSq P.G (P.optSol - P.t) + matNormSq P.G (x - P.optSol) := by
  have hdecomp : x - P.t = (P.optSol - P.t) + (x - P.optSol) := by abel
  rw [hdecomp, matNormSq_add P.G_posDef.isHermitian.isSymm]
  suffices horth : matInner P.G (P.optSol - P.t) (x - P.optSol) = 0 by rw [horth]; ring
  rcases P.optSol_sub_t_mem_range with ⟨y, hy⟩
  have hGdet : IsUnit P.G.det := (Matrix.isUnit_iff_isUnit_det _).mp P.G_posDef.isUnit
  have hGy : P.G *ᵥ (P.optSol - P.t) = P.Aᵀ *ᵥ y := by
    rw [← hy, mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv P.G hGdet, Matrix.one_mul]
  rw [matInner_def, symm_dotProduct_mulVec_comm P.G_posDef.isHermitian.isSymm, hGy,
    dotProduct_transpose_mulVec, Matrix.mulVec_sub, hx, P.A_mulVec_optSol, sub_self,
    zero_dotProduct]

/-- Unique optimality of `optSol`: among all `x` satisfying `A *ᵥ x = b`, `optSol` uniquely
minimizes `matNormSq P.G (x - t)`. -/
theorem isUniqueMin_optSol {x : Fin n → ℝ} (hx : P.A *ᵥ x = P.b) :
    matNormSq P.G (P.optSol - P.t) ≤ matNormSq P.G (x - P.t) ∧
      (matNormSq P.G (x - P.t) = matNormSq P.G (P.optSol - P.t) ↔ x = P.optSol) := by
  have hpyth := P.optSol_pythagoras hx
  have hnn := matNormSq_nonneg_of_posSemidef P.G_posDef.posSemidef (x - P.optSol)
  refine ⟨by linarith, ?_⟩
  have hzero : matNormSq P.G (x - P.t) = matNormSq P.G (P.optSol - P.t) ↔
      matNormSq P.G (x - P.optSol) = 0 := by rw [hpyth]; constructor <;> intro h <;> linarith
  rw [hzero, matNormSq_eq_zero_iff_of_posDef P.G_posDef, sub_eq_zero]
/-- KKT / range characterization of `optSol`: `x = optSol` iff `A *ᵥ x = b` and
`x - t ∈ range(G⁻¹ Aᵀ)`. -/
theorem eq_optSol_iff {x : Fin n → ℝ} :
    x = P.optSol ↔ P.A *ᵥ x = P.b ∧ x - P.t ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin := by
  refine ⟨by rintro rfl; exact ⟨P.A_mulVec_optSol, P.optSol_sub_t_mem_range⟩, ?_⟩
  rintro ⟨hx, hr⟩
  have hdiff_mem : x - P.optSol ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin := by
    have hsub : x - P.optSol = (x - P.t) - (P.optSol - P.t) := by abel
    rw [hsub]; exact Submodule.sub_mem _ hr P.optSol_sub_t_mem_range
  rcases hdiff_mem with ⟨y, hy⟩
  have hGdet : IsUnit P.G.det := (Matrix.isUnit_iff_isUnit_det _).mp P.G_posDef.isUnit
  have hGy : P.G *ᵥ (x - P.optSol) = P.Aᵀ *ᵥ y := by
    rw [← hy, mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv P.G hGdet, Matrix.one_mul]
  have hnorm0 : matNormSq P.G (x - P.optSol) = 0 := by
    rw [matNormSq_def, hGy, dotProduct_transpose_mulVec, Matrix.mulVec_sub, hx,
      P.A_mulVec_optSol, sub_self, zero_dotProduct]
  exact sub_eq_zero.mp ((matNormSq_eq_zero_iff_of_posDef P.G_posDef _).mp hnorm0)

/-! ### Sketch Projection, Gram, and Symmetrized Operators -/

/-- Sketch projection matrix `H_i = S_i (S_iᵀ A B⁻¹ Aᵀ S_i)^+ S_iᵀ`. -/
noncomputable def sketchProjH (i : Fin q) : Matrix (Fin m) (Fin m) ℝ :=
  P.S i * symmPinv ((P.S i)ᵀ * P.A * P.B⁻¹ * P.Aᵀ * P.S i) * (P.S i)ᵀ
/-- Definitional unfolding of `sketchProjH`. -/
theorem sketchProjH_def (i : Fin q) : P.sketchProjH i =
      P.S i * symmPinv ((P.S i)ᵀ * P.A * P.B⁻¹ * P.Aᵀ * P.S i) * (P.S i)ᵀ := rfl
/-- The Gram matrix `S_iᵀ A B⁻¹ Aᵀ S_i` inside `H_i` is positive semidefinite. -/
theorem posSemidef_innerGram (i : Fin q) : ((P.S i)ᵀ * P.A * P.B⁻¹ * P.Aᵀ * P.S i).PosSemidef := by
  have hM : ((P.S i)ᵀ * P.A) * P.B⁻¹ * ((P.S i)ᵀ * P.A)ᵀ =
      (P.S i)ᵀ * P.A * P.B⁻¹ * P.Aᵀ * P.S i := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← hM]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    P.B_posDef.inv.posSemidef.mul_mul_conjTranspose_same ((P.S i)ᵀ * P.A)
/-- Each sketch projection matrix `H_i` is positive semidefinite. -/
theorem posSemidef_sketchProjH (i : Fin q) : (P.sketchProjH i).PosSemidef := by
  rw [sketchProjH_def, symmPinv_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_covariancePseudoInverse _).mul_mul_conjTranspose_same (P.S i)
/-- Each sketch projection matrix `H_i` is symmetric. -/
theorem isSymm_sketchProjH (i : Fin q) : (P.sketchProjH i).IsSymm :=
  (P.posSemidef_sketchProjH i).isHermitian.isSymm
/-- Sum `∑ i, H_i` of all sketch projection matrices in the dictionary. -/
noncomputable def sumH : Matrix (Fin m) (Fin m) ℝ := ∑ i : Fin q, P.sketchProjH i
/-- Definitional unfolding of `sumH`. -/
theorem sumH_def : P.sumH = ∑ i : Fin q, P.sketchProjH i := rfl
/-- `sumH` is positive semidefinite. -/
theorem posSemidef_sumH : P.sumH.PosSemidef :=
  posSemidef_sum Finset.univ fun i _ ↦ P.posSemidef_sketchProjH i
/-- Exactness condition on the sketch dictionary: either `∑ i, H_i` is positive definite or its
null space is contained in `ker Aᵀ`. -/
def Exactness : Prop :=
  P.sumH.PosDef ∨ LinearMap.ker P.sumH.mulVecLin ≤ LinearMap.ker P.Aᵀ.mulVecLin
/-- Definitional unfolding of `Exactness`. -/
theorem exactness_def :
    P.Exactness ↔ P.sumH.PosDef ∨ LinearMap.ker P.sumH.mulVecLin ≤ LinearMap.ker P.Aᵀ.mulVecLin :=
  Iff.rfl
/-- Either branch of `Exactness` implies `ker sumH ≤ ker Aᵀ`. -/
theorem exactness_implies_null_le (hEx : P.Exactness) :
    LinearMap.ker P.sumH.mulVecLin ≤ LinearMap.ker P.Aᵀ.mulVecLin := by
  rcases hEx with hpd | hsub
  · intro v hv
    have hv0 : v = 0 := by
      by_contra hne
      have hpos := hpd.dotProduct_mulVec_pos hne
      rw [LinearMap.mem_ker, mulVecLin_apply] at hv; simp [hv] at hpos
    simp [hv0]
  · exact hsub
/-- Sketch Gram matrix `Z_i = Aᵀ H_i A`. -/
noncomputable def sketchZ (i : Fin q) : Matrix (Fin n) (Fin n) ℝ := P.Aᵀ * P.sketchProjH i * P.A
/-- Definitional unfolding of `sketchZ`. -/
theorem sketchZ_def (i : Fin q) : P.sketchZ i = P.Aᵀ * P.sketchProjH i * P.A := rfl
/-- Each `Z_i` is positive semidefinite. -/
theorem posSemidef_sketchZ (i : Fin q) : (P.sketchZ i).PosSemidef := by
  rw [sketchZ_def]
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    (P.posSemidef_sketchProjH i).mul_mul_conjTranspose_same P.Aᵀ
/-- Each `Z_i` is symmetric. -/
theorem isSymm_sketchZ (i : Fin q) : (P.sketchZ i).IsSymm :=
  (P.posSemidef_sketchZ i).isHermitian.isSymm
/-- Generalized idempotence identity `Z_i B⁻¹ Z_i = Z_i`. -/
theorem sketchZ_mul_Binv_mul_sketchZ (i : Fin q) :
    P.sketchZ i * P.B⁻¹ * P.sketchZ i = P.sketchZ i := by
  let Si := P.S i
  let M := Siᵀ * P.A * P.B⁻¹ * P.Aᵀ * Si
  let Y := P.Aᵀ * Si
  have hY : Yᵀ * P.B⁻¹ * Y = M := by simp [Y, M, Matrix.transpose_mul, Matrix.mul_assoc]
  have hZ : P.sketchZ i = Y * symmPinv M * Yᵀ := by
    simp only [sketchZ_def, sketchProjH_def, Y, M, Si, Matrix.transpose_mul, Matrix.mul_assoc,
      Matrix.transpose_transpose]
  calc P.sketchZ i * P.B⁻¹ * P.sketchZ i
      = Y * (symmPinv M * (Yᵀ * P.B⁻¹ * Y) * symmPinv M) * Yᵀ := by
        rw [hZ]; simp only [Matrix.mul_assoc]
    _ = P.sketchZ i := by
        rw [hY, symmPinv_def, covariancePseudoInverse_mul_self_mul M, ← symmPinv_def, hZ]
/-- Symmetrized sketch operator `T_i = G^{-1/2} Z_i G^{-1/2}`. -/
noncomputable def sketchT (i : Fin q) : Matrix (Fin n) (Fin n) ℝ :=
  matrixInvHalf P.G * P.sketchZ i * matrixInvHalf P.G
/-- Definitional unfolding of `sketchT`. -/
theorem sketchT_def (i : Fin q) :
    P.sketchT i = matrixInvHalf P.G * P.sketchZ i * matrixInvHalf P.G := rfl
/-- Inverse congruence identity `G^{1/2} T_i G^{1/2} = Z_i`. -/
theorem matrixHalf_mul_sketchT_mul_matrixHalf (i : Fin q) :
    matrixHalf P.G * P.sketchT i * matrixHalf P.G = P.sketchZ i := by
  calc matrixHalf P.G * P.sketchT i * matrixHalf P.G
      = (matrixHalf P.G * matrixInvHalf P.G) * P.sketchZ i *
          (matrixInvHalf P.G * matrixHalf P.G) := by simp only [sketchT_def, Matrix.mul_assoc]
    _ = P.sketchZ i := by
        rw [matrixHalf_mul_matrixInvHalf P.G_posDef, matrixInvHalf_mul_matrixHalf P.G_posDef,
          Matrix.one_mul, Matrix.mul_one]
/-- Each symmetrized operator `T_i` is positive semidefinite. -/
theorem posSemidef_sketchT (i : Fin q) : (P.sketchT i).PosSemidef := by
  rw [sketchT_def]
  simpa only [conjTranspose_eq_transpose_of_trivial, (isSymm_matrixInvHalf P.G_posDef).eq] using
    (P.posSemidef_sketchZ i).mul_mul_conjTranspose_same (matrixInvHalf P.G)
/-- Each symmetrized operator `T_i` is symmetric. -/
theorem isSymm_sketchT (i : Fin q) : (P.sketchT i).IsSymm :=
  (P.posSemidef_sketchT i).isHermitian.isSymm
/-- When `G = B`, each `T_i` is an orthogonal projector: `T_i * T_i = T_i`. -/
theorem sketchT_sq_of_G_eq_B (hGB : P.G = P.B) (i : Fin q) :
    P.sketchT i * P.sketchT i = P.sketchT i := by
  calc P.sketchT i * P.sketchT i
      = matrixInvHalf P.G * P.sketchZ i * (matrixInvHalf P.G * matrixInvHalf P.G) *
          P.sketchZ i * matrixInvHalf P.G := by simp only [sketchT_def, Matrix.mul_assoc]
    _ = matrixInvHalf P.G * (P.sketchZ i * P.B⁻¹ * P.sketchZ i) * matrixInvHalf P.G := by
        rw [matrixInvHalf_mul_self P.G_posDef, ← hGB]; simp only [Matrix.mul_assoc]
    _ = P.sketchT i := by rw [P.sketchZ_mul_Binv_mul_sketchZ i, sketchT_def]
/-- Positive-definite sketch collapse: if `T_i` is positive definite, then `Z_i = B` and
`T_i = G^{-1/2} B G^{-1/2}`. -/
theorem posDef_sketchT_implies_sketchZ_eq_B (i : Fin q) (hT : (P.sketchT i).PosDef) :
    P.sketchZ i = P.B ∧ P.sketchT i = matrixInvHalf P.G * P.B * matrixInvHalf P.G := by
  have hZ_unit : IsUnit (P.sketchZ i) := by
    rw [← P.matrixHalf_mul_sketchT_mul_matrixHalf i]
    exact ((posDef_matrixHalf P.G_posDef).isUnit.mul hT.isUnit).mul
      (posDef_matrixHalf P.G_posDef).isUnit
  have hZdet : IsUnit (P.sketchZ i).det := (Matrix.isUnit_iff_isUnit_det _).mp hZ_unit
  have hBdet : IsUnit P.B.det := (Matrix.isUnit_iff_isUnit_det _).mp P.B_posDef.isUnit
  have h1 : P.B⁻¹ * P.sketchZ i = 1 := by
    calc P.B⁻¹ * P.sketchZ i
        = (P.sketchZ i)⁻¹ * (P.sketchZ i * P.B⁻¹ * P.sketchZ i) := by
          simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hZdet, Matrix.one_mul]
      _ = 1 := by rw [P.sketchZ_mul_Binv_mul_sketchZ i, Matrix.nonsing_inv_mul _ hZdet]
  have hZB : P.sketchZ i = P.B := by
    rw [← Matrix.one_mul (P.sketchZ i), ← Matrix.mul_nonsing_inv _ hBdet, Matrix.mul_assoc, h1,
      Matrix.mul_one]
  exact ⟨hZB, by rw [sketchT_def, hZB]⟩
/-- Total symmetrized operator `∑ i, T_i`. -/
noncomputable def totalT : Matrix (Fin n) (Fin n) ℝ := ∑ i : Fin q, P.sketchT i
/-- Definitional unfolding of `totalT`. -/
theorem totalT_def : P.totalT = ∑ i : Fin q, P.sketchT i := rfl
/-- `totalT` is positive semidefinite. -/
theorem posSemidef_totalT : P.totalT.PosSemidef :=
  posSemidef_sum Finset.univ fun i _ ↦ P.posSemidef_sketchT i
/-- `totalT` is symmetric. -/
theorem isSymm_totalT : P.totalT.IsSymm := P.posSemidef_totalT.isHermitian.isSymm
/-- Sandwich representation `totalT = G^{-1/2} (Aᵀ sumH A) G^{-1/2}`. -/
theorem totalT_eq_sandwich :
    P.totalT = matrixInvHalf P.G * (P.Aᵀ * P.sumH * P.A) * matrixInvHalf P.G := by
  simp only [totalT_def, sketchT_def, sketchZ_def, sumH_def, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.mul_assoc]

/-! ### Spectral Constants and Exactness Positivity -/

/-- Largest eigenvalue `μ_2(i) = λ_max(T_i)` of the `i`-th symmetrized sketch operator. -/
noncomputable def mu2Of (i : Fin q) : ℝ := maxEigenvalueReal (P.sketchT i)
/-- Definitional unfolding of `mu2Of`. -/
theorem mu2Of_def (i : Fin q) : P.mu2Of i = maxEigenvalueReal (P.sketchT i) := rfl
/-- Smallest eigenvalue `μ_1(i) = λ_min(T_i)` of the `i`-th symmetrized sketch operator. -/
noncomputable def mu1Of (i : Fin q) : ℝ := minEigenvalueReal (P.sketchT i)
/-- Definitional unfolding of `mu1Of`. -/
theorem mu1Of_def (i : Fin q) : P.mu1Of i = minEigenvalueReal (P.sketchT i) := rfl
/-- Smallest positive eigenvalue `μ_1^+(i) = λ_min^+(T_i)` of the `i`-th symmetrized sketch
operator. -/
noncomputable def mu1PosOf (i : Fin q) : ℝ := minPosEigenvalue (P.sketchT i)
/-- Definitional unfolding of `mu1PosOf`. -/
theorem mu1PosOf_def (i : Fin q) : P.mu1PosOf i = minPosEigenvalue (P.sketchT i) := rfl
/-- Spectral condition ratio `σ_i = μ_2(i) / μ_1^+(i)` of the `i`-th symmetrized sketch operator. -/
noncomputable def sigmaOf (i : Fin q) : ℝ := P.mu2Of i / P.mu1PosOf i
/-- Definitional unfolding of `sigmaOf`. -/
theorem sigmaOf_def (i : Fin q) : P.sigmaOf i = P.mu2Of i / P.mu1PosOf i := rfl
/-- Global maximum `μ_2 = max_i μ_2(i)` across the sketch dictionary (guarded to `0` if `q = 0`). -/
noncomputable def globalMu2 : ℝ :=
  if hq : 0 < q then
    have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ P.mu2Of i)
  else 0
/-- Definitional unfolding of `globalMu2`. -/
theorem globalMu2_def : P.globalMu2 = if hq : 0 < q then
      have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ P.mu2Of i) else 0 := rfl
/-- Global minimum `μ_1^+ = min_i μ_1^+(i)` across the sketch dictionary (guarded to `0` if
`q = 0`). -/
noncomputable def globalMu1Pos : ℝ :=
  if hq : 0 < q then
    have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ P.mu1PosOf i)
  else 0
/-- Definitional unfolding of `globalMu1Pos`. -/
theorem globalMu1Pos_def : P.globalMu1Pos = if hq : 0 < q then
      have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp hq
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ P.mu1PosOf i) else 0 := rfl
/-- Each `μ_2(i)` is bounded above by `globalMu2`. -/
theorem mu2Of_le_globalMu2 (i : Fin q) : P.mu2Of i ≤ P.globalMu2 := by
  rw [globalMu2_def, dite_eq_left (Fin.pos i)]
  exact Finset.le_sup' (fun j ↦ P.mu2Of j) (Finset.mem_univ i)
/-- `globalMu1Pos` bounds every `μ_1^+(i)` from below. -/
theorem globalMu1Pos_le_mu1PosOf (i : Fin q) : P.globalMu1Pos ≤ P.mu1PosOf i := by
  rw [globalMu1Pos_def, dite_eq_left (Fin.pos i)]
  exact Finset.inf'_le (fun j ↦ P.mu1PosOf j) (Finset.mem_univ i)
/-- Under `[NeZero m]` and `Exactness`, the total symmetrized operator `totalT` is nonzero. -/
theorem totalT_ne_zero_of_exactness [NeZero m] (hEx : P.Exactness) : P.totalT ≠ 0 := by
  intro hT0
  have hsand : P.Aᵀ * P.sumH * P.A = 0 := by
    calc P.Aᵀ * P.sumH * P.A
        = (matrixHalf P.G * matrixInvHalf P.G) * (P.Aᵀ * P.sumH * P.A) *
            (matrixInvHalf P.G * matrixHalf P.G) := by
          rw [matrixHalf_mul_matrixInvHalf P.G_posDef, matrixInvHalf_mul_matrixHalf P.G_posDef,
            Matrix.one_mul, Matrix.mul_one]
      _ = matrixHalf P.G * P.totalT * matrixHalf P.G := by
          rw [P.totalT_eq_sandwich]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hT0, Matrix.mul_zero, Matrix.zero_mul]
  have hr := (null_mul_mul_eq_null P.posSemidef_sumH P.A (P.exactness_implies_null_le hEx)).2
  rw [hsand] at hr
  have hv_mem : P.Aᵀ *ᵥ Pi.single (0 : Fin m) 1 ∈ LinearMap.range P.Aᵀ.mulVecLin := ⟨_, rfl⟩
  rw [hr] at hv_mem; rcases hv_mem with ⟨u, hu⟩
  exact P.no_zero_rows 0 (funext fun j ↦ by
    simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun hu j).symm)
/-- Under `[NeZero m]` and `Exactness`, the sketch dictionary size `q` is strictly positive. -/
theorem pos_q_of_exactness [NeZero m] (hEx : P.Exactness) : 0 < q := by
  by_contra hq
  have hq0 : q = 0 := Nat.eq_zero_of_not_pos hq
  apply P.totalT_ne_zero_of_exactness hEx; subst hq0; simp [totalT_def]
/-- Under `[NeZero m]` and `Exactness`, `minPosEigenvalue P.totalT` is strictly positive. -/
theorem minPosEigenvalue_totalT_pos [NeZero m] (hEx : P.Exactness) :
    0 < minPosEigenvalue P.totalT :=
  (minPosEigenvalue_pos_iff P.posSemidef_totalT).mpr (P.totalT_ne_zero_of_exactness hEx)
/-- Under `[NeZero m]` and `Exactness`, `globalMu2` is strictly positive. -/
theorem globalMu2_pos_of_exactness [NeZero m] (hEx : P.Exactness) : 0 < P.globalMu2 := by
  have hne : ∃ i : Fin q, P.sketchT i ≠ 0 := by
    by_contra hall; push Not at hall
    exact P.totalT_ne_zero_of_exactness hEx (by simp [totalT_def, hall])
  rcases hne with ⟨i, hi⟩
  have hle := minPosEigenvalue_le_maxEigenvalueReal (P.posSemidef_sketchT i)
  exact ((minPosEigenvalue_pos_iff (P.posSemidef_sketchT i)).mpr hi).trans_le
    (hle.trans (P.mu2Of_le_globalMu2 i))
/-- For nonempty dictionary `[NeZero q]`, `0 < globalMu1Pos` iff every `T_i` is nonzero. -/
theorem globalMu1Pos_pos_iff [NeZero q] : 0 < P.globalMu1Pos ↔ ∀ i : Fin q, P.sketchT i ≠ 0 := by
  rw [globalMu1Pos_def, dite_eq_left (NeZero.pos q), Finset.lt_inf'_iff]
  exact ⟨fun h i ↦ (minPosEigenvalue_pos_iff (P.posSemidef_sketchT i)).mp (h i (Finset.mem_univ i)),
    fun h i _ ↦ (minPosEigenvalue_pos_iff (P.posSemidef_sketchT i)).mpr (h i)⟩

/-! ### Objectives, Gradients, and Stochastic Exactness -/

/-- Transformed error vector `r(x, x*) = G^{1/2} (x - x*)`. -/
noncomputable def errTransform (x xStar : Fin n → ℝ) : Fin n → ℝ := matrixHalf P.G *ᵥ (x - xStar)
/-- Definitional unfolding of `errTransform`. -/
theorem errTransform_def (x xStar : Fin n → ℝ) :
    P.errTransform x xStar = matrixHalf P.G *ᵥ (x - xStar) := rfl
/-- Sketch quadratic objective `f_i(x) = (1 / 2) ‖A x - b‖_{H_i}^2`. -/
noncomputable def sketchObj (i : Fin q) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * matNormSq (P.sketchProjH i) (P.A *ᵥ x - P.b)
/-- Definitional unfolding of `sketchObj`. -/
theorem sketchObj_def (i : Fin q) (x : Fin n → ℝ) :
    P.sketchObj i x = (1 / 2 : ℝ) * matNormSq (P.sketchProjH i) (P.A *ᵥ x - P.b) := rfl
/-- Nonnegativity of `sketchObj i x`. -/
theorem sketchObj_nonneg (i : Fin q) (x : Fin n → ℝ) : 0 ≤ P.sketchObj i x :=
  mul_nonneg (by norm_num) (matNormSq_nonneg_of_posSemidef (P.posSemidef_sketchProjH i) _)
/-- Representation `f_i(x) = (1 / 2) ‖x - x*‖_{Z_i}^2` for any solution `A *ᵥ x* = b`. -/
theorem sketchObj_eq_normSq_Z (i : Fin q) {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b)
    (x : Fin n → ℝ) :
    P.sketchObj i x = (1 / 2 : ℝ) * matNormSq (P.sketchZ i) (x - xStar) := by
  rw [sketchObj_def, sketchZ_def, matNormSq_def, matNormSq_def, ← hxStar, ← Matrix.mulVec_sub]
  congr 1
  rw [← dotProduct_transpose_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
/-- Representation `f_i(x) = (1 / 2) ‖G^{1/2}(x - x*)‖_{T_i}^2` for any solution `A *ᵥ x* = b`. -/
theorem sketchObj_eq_normSq_T (i : Fin q) {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b)
    (x : Fin n → ℝ) :
    P.sketchObj i x = (1 / 2 : ℝ) * matNormSq (P.sketchT i) (P.errTransform x xStar) := by
  rw [P.sketchObj_eq_normSq_Z i hxStar x]
  congr 1
  rw [errTransform_def, matNormSq_def, matNormSq_def, matInner_congr_mul (isSymm_matrixHalf P.G),
    P.matrixHalf_mul_sketchT_mul_matrixHalf i]
/-- Euclidean gradient `∇ f_i(x) = Aᵀ H_i (A x - b)`. -/
noncomputable def sketchGrad (i : Fin q) (x : Fin n → ℝ) : Fin n → ℝ :=
  P.Aᵀ *ᵥ (P.sketchProjH i *ᵥ (P.A *ᵥ x - P.b))
/-- Definitional unfolding of `sketchGrad`. -/
theorem sketchGrad_def (i : Fin q) (x : Fin n → ℝ) :
    P.sketchGrad i x = P.Aᵀ *ᵥ (P.sketchProjH i *ᵥ (P.A *ᵥ x - P.b)) := rfl
/-- Identity `∇ f_i(x) = Z_i (x - x*)` for any solution `A *ᵥ x* = b`. -/
theorem sketchGrad_eq_Z_mulVec (i : Fin q) {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b)
    (x : Fin n → ℝ) : P.sketchGrad i x = P.sketchZ i *ᵥ (x - xStar) := by
  rw [sketchGrad_def, ← hxStar, ← Matrix.mulVec_sub, mulVec_mulVec, mulVec_mulVec, sketchZ_def]
/-- Metric gradient `∇^G f_i(x) = G⁻¹ Aᵀ H_i (A x - b)` with respect to the `G`-inner product. -/
noncomputable def sketchGradG (i : Fin q) (x : Fin n → ℝ) : Fin n → ℝ := P.G⁻¹ *ᵥ P.sketchGrad i x
/-- Definitional unfolding of `sketchGradG`. -/
theorem sketchGradG_def (i : Fin q) (x : Fin n → ℝ) :
    P.sketchGradG i x = P.G⁻¹ *ᵥ P.sketchGrad i x := rfl
/-- Identity `∇^G f_i(x) = G⁻¹ Z_i (x - x*)` for any solution `A *ᵥ x* = b`. -/
theorem sketchGradG_eq_Ginv_Z_mulVec (i : Fin q) {xStar : Fin n → ℝ}
    (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    P.sketchGradG i x = P.G⁻¹ *ᵥ (P.sketchZ i *ᵥ (x - xStar)) := by
  rw [sketchGradG_def, P.sketchGrad_eq_Z_mulVec i hxStar x]

private theorem sketchGradG_eq_invHalf_T_mulVec (i : Fin q) {xStar : Fin n → ℝ}
    (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    P.sketchGradG i x = matrixInvHalf P.G *ᵥ (P.sketchT i *ᵥ P.errTransform x xStar) := by
  rw [P.sketchGradG_eq_Ginv_Z_mulVec i hxStar x, ← P.matrixHalf_mul_sketchT_mul_matrixHalf i,
    errTransform_def, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
  have hinv_half : P.G⁻¹ * (matrixHalf P.G * P.sketchT i * matrixHalf P.G) =
      matrixInvHalf P.G * P.sketchT i * matrixHalf P.G := by
    calc P.G⁻¹ * (matrixHalf P.G * P.sketchT i * matrixHalf P.G)
        = matrixInvHalf P.G * (matrixInvHalf P.G * matrixHalf P.G) *
            P.sketchT i * matrixHalf P.G := by
          rw [← matrixInvHalf_mul_self P.G_posDef]; simp only [Matrix.mul_assoc]
      _ = matrixInvHalf P.G * P.sketchT i * matrixHalf P.G := by
          rw [matrixInvHalf_mul_matrixHalf P.G_posDef, Matrix.mul_one]
  rw [hinv_half, ← mulVec_mulVec]
/-- Convexity inequality `(∇ f_i(x)) ⬝ᵥ (x - y) ≥ f_i(x) - f_i(y)`. -/
theorem sketchObj_convex_subgrad (i : Fin q) (x y : Fin n → ℝ) :
    P.sketchGrad i x ⬝ᵥ (x - y) ≥ P.sketchObj i x - P.sketchObj i y := by
  obtain ⟨xStar, hxStar⟩ := P.consistent
  rw [P.sketchGrad_eq_Z_mulVec i hxStar x, P.sketchObj_eq_normSq_Z i hxStar x,
    P.sketchObj_eq_normSq_Z i hxStar y]
  have hsym := P.isSymm_sketchZ i
  have hdiff : (x - xStar) - (y - xStar) = x - y := by abel
  have hnn := matNormSq_nonneg_of_posSemidef (P.posSemidef_sketchZ i) (x - y)
  have h1 : (P.sketchZ i *ᵥ (x - xStar)) ⬝ᵥ (x - y) =
      (x - xStar) ⬝ᵥ (P.sketchZ i *ᵥ ((x - xStar) - (y - xStar))) := by
    rw [hdiff, dotProduct_comm, symm_dotProduct_mulVec_comm hsym]
  rw [h1, Matrix.mulVec_sub, dotProduct_sub]
  rw [← hdiff, matNormSq_sub hsym (x - xStar) (y - xStar)] at hnn
  simp only [matNormSq_def, matInner_def] at hnn ⊢; linarith
/-- Weighted objective `f(x) = ∑ i, p_i f_i(x)` under sampling weights `p : Fin q → ℝ`. -/
noncomputable def expectedObj (p : Fin q → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin q, p i * P.sketchObj i x
/-- Definitional unfolding of `expectedObj`. -/
theorem expectedObj_def (p : Fin q → ℝ) (x : Fin n → ℝ) :
    P.expectedObj p x = ∑ i : Fin q, p i * P.sketchObj i x := rfl
/-- Weighted sketch projection operator `∑ i, p_i • H_i`. -/
noncomputable def expectedH (p : Fin q → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ i : Fin q, p i • P.sketchProjH i
/-- Definitional unfolding of `expectedH`. -/
theorem expectedH_def (p : Fin q → ℝ) : P.expectedH p = ∑ i : Fin q, p i • P.sketchProjH i := rfl
/-- Weighted sketch Gram operator `∑ i, p_i • Z_i`. -/
noncomputable def expectedZ (p : Fin q → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin q, p i • P.sketchZ i
/-- Definitional unfolding of `expectedZ`. -/
theorem expectedZ_def (p : Fin q → ℝ) : P.expectedZ p = ∑ i : Fin q, p i • P.sketchZ i := rfl
/-- Weighted symmetrized operator `∑ i, p_i • T_i`. -/
noncomputable def expectedT (p : Fin q → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin q, p i • P.sketchT i
/-- Definitional unfolding of `expectedT`. -/
theorem expectedT_def (p : Fin q → ℝ) : P.expectedT p = ∑ i : Fin q, p i • P.sketchT i := rfl
/-- `expectedH p` is positive semidefinite for nonnegative weights `p`. -/
theorem posSemidef_expectedH {p : Fin q → ℝ} (hp : ∀ i, 0 ≤ p i) : (P.expectedH p).PosSemidef :=
  posSemidef_sum Finset.univ fun i _ ↦ (P.posSemidef_sketchProjH i).smul (hp i)
/-- `expectedZ p` is positive semidefinite for nonnegative weights `p`. -/
theorem posSemidef_expectedZ {p : Fin q → ℝ} (hp : ∀ i, 0 ≤ p i) : (P.expectedZ p).PosSemidef :=
  posSemidef_sum Finset.univ fun i _ ↦ (P.posSemidef_sketchZ i).smul (hp i)
/-- `expectedT p` is positive semidefinite for nonnegative weights `p`. -/
theorem posSemidef_expectedT {p : Fin q → ℝ} (hp : ∀ i, 0 ≤ p i) : (P.expectedT p).PosSemidef :=
  posSemidef_sum Finset.univ fun i _ ↦ (P.posSemidef_sketchT i).smul (hp i)
/-- Representation `expectedObj p x = (1 / 2) ‖A x - b‖_{expectedH p}^2`. -/
theorem expectedObj_eq_normSq_H (p : Fin q → ℝ) (x : Fin n → ℝ) :
    P.expectedObj p x = (1 / 2 : ℝ) * matNormSq (P.expectedH p) (P.A *ᵥ x - P.b) := by
  simp only [expectedObj_def, sketchObj_def, expectedH_def, matNormSq_def, Matrix.sum_mulVec,
    Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Representation `expectedObj p x = (1 / 2) ‖x - x*‖_{expectedZ p}^2` for `A *ᵥ x* = b`. -/
theorem expectedObj_eq_normSq_Z (p : Fin q → ℝ) {xStar : Fin n → ℝ}
    (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    P.expectedObj p x = (1 / 2 : ℝ) * matNormSq (P.expectedZ p) (x - xStar) := by
  simp only [expectedObj_def, P.sketchObj_eq_normSq_Z _ hxStar x, expectedZ_def, matNormSq_def,
    Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Representation `expectedObj p x = (1 / 2) ‖r(x, x*)‖_{expectedT p}^2` for `A *ᵥ x* = b`. -/
theorem expectedObj_eq_normSq_T (p : Fin q → ℝ) {xStar : Fin n → ℝ}
    (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    P.expectedObj p x = (1 / 2 : ℝ) * matNormSq (P.expectedT p) (P.errTransform x xStar) := by
  simp only [expectedObj_def, P.sketchObj_eq_normSq_T _ hxStar x, expectedT_def, matNormSq_def,
    Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Exactness of the stochastic reformulation for nonnegative sampling weights `p`: if either
`expectedH p` is positive definite or `ker (expectedH p) ≤ ker Aᵀ`, then
`expectedObj p x = 0 ↔ A *ᵥ x = b`. -/
theorem exactness_expectedObj_iff {p : Fin q → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp : (P.expectedH p).PosDef ∨
      LinearMap.ker (P.expectedH p).mulVecLin ≤ LinearMap.ker P.Aᵀ.mulVecLin)
    (x : Fin n → ℝ) :
    P.expectedObj p x = 0 ↔ P.A *ᵥ x = P.b := by
  rw [P.expectedObj_eq_normSq_H p x]
  refine ⟨fun h0 ↦ ?_, fun hAx ↦ by simp [hAx, matNormSq_def]⟩
  have hquad : (P.A *ᵥ x - P.b) ⬝ᵥ (P.expectedH p *ᵥ (P.A *ᵥ x - P.b)) = 0 := by
    have h0' : matNormSq (P.expectedH p) (P.A *ᵥ x - P.b) = 0 := by linarith
    simpa [matNormSq_def] using h0'
  have hH0 := (posSemidef_quad_eq_zero_iff (P.posSemidef_expectedH hp_nonneg) _).mp hquad
  have hnull : LinearMap.ker (P.expectedH p).mulVecLin ≤ LinearMap.ker P.Aᵀ.mulVecLin := by
    rcases hp with hpd | hsub
    · intro v hv; have hv0 : v = 0 := by
        by_contra hne; have hpos := hpd.dotProduct_mulVec_pos hne
        rw [LinearMap.mem_ker, mulVecLin_apply] at hv; simp [hv] at hpos
      simp [hv0]
    · exact hsub
  have hAT : P.Aᵀ *ᵥ (P.A *ᵥ x - P.b) = 0 := hnull hH0
  obtain ⟨xStar, hxStar⟩ := P.consistent
  have hres_sq : (P.A *ᵥ x - P.b) ⬝ᵥ (P.A *ᵥ x - P.b) = 0 := by
    calc (P.A *ᵥ x - P.b) ⬝ᵥ (P.A *ᵥ x - P.b)
        = (P.A *ᵥ (x - xStar)) ⬝ᵥ (P.A *ᵥ x - P.b) := by rw [Matrix.mulVec_sub, hxStar]
      _ = (x - xStar) ⬝ᵥ (P.Aᵀ *ᵥ (P.A *ᵥ x - P.b)) := by rw [← dotProduct_transpose_mulVec]
      _ = 0 := by rw [hAT, dotProduct_zero]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hres_sq)
/-- Exactness of the unweighted sum objective: under `P.Exactness`,
`expectedObj (fun _ ↦ 1) x = 0 ↔ A *ᵥ x = b`. -/
theorem exactness_equiv (hEx : P.Exactness) (x : Fin n → ℝ) :
    P.expectedObj (fun _ ↦ 1) x = 0 ↔ P.A *ᵥ x = P.b := by
  have hsum_eq : P.expectedH (fun _ ↦ 1) = P.sumH := by simp [expectedH_def, sumH_def]
  exact P.exactness_expectedObj_iff (fun _ ↦ zero_le_one) (by rwa [hsum_eq]) x

/-! ### Vanishing Equivalence, Steepest-Descent Stepsize, and Updates -/

/-- The sketch objective `f_i(x)` vanishes iff its `G`-gradient `∇^G f_i(x)` vanishes. -/
theorem sketchObj_eq_zero_iff_sketchGradG_eq_zero (i : Fin q) (x : Fin n → ℝ) :
    P.sketchObj i x = 0 ↔ P.sketchGradG i x = 0 := by
  obtain ⟨xStar, hxStar⟩ := P.consistent
  rw [P.sketchObj_eq_normSq_T i hxStar x, P.sketchGradG_eq_invHalf_T_mulVec i hxStar x]
  set r := P.errTransform x xStar
  have h1 : (1 / 2 : ℝ) * matNormSq (P.sketchT i) r = 0 ↔ matNormSq (P.sketchT i) r = 0 := by simp
  rw [h1, matNormSq_def, posSemidef_quad_eq_zero_iff (P.posSemidef_sketchT i) r]
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  have h2 := congrArg (matrixHalf P.G *ᵥ ·) h
  rwa [mulVec_mulVec, matrixHalf_mul_matrixInvHalf P.G_posDef, one_mulVec, mulVec_zero] at h2
/-- The denominator `‖∇^G f_i(x)‖_{Z_i}^2` vanishes iff `∇^G f_i(x) = 0`. -/
theorem matNormSq_sketchZ_sketchGradG_eq_zero_iff (i : Fin q) (x : Fin n → ℝ) :
    matNormSq (P.sketchZ i) (P.sketchGradG i x) = 0 ↔ P.sketchGradG i x = 0 := by
  obtain ⟨xStar, hxStar⟩ := P.consistent
  have hg := P.sketchGradG_eq_invHalf_T_mulVec i hxStar x
  set r := P.errTransform x xStar
  set Ti := P.sketchT i
  have hden : matNormSq (P.sketchZ i) (P.sketchGradG i x) = (Ti *ᵥ r) ⬝ᵥ (Ti *ᵥ (Ti *ᵥ r)) := by
    rw [hg, matNormSq_def, matInner_congr_mul (isSymm_matrixInvHalf P.G_posDef)]; rfl
  rw [hden, posSemidef_quad_eq_zero_iff (P.posSemidef_sketchT i) (Ti *ᵥ r)]
  have hTi2 : Ti *ᵥ (Ti *ᵥ r) = 0 ↔ Ti *ᵥ r = 0 := by
    refine ⟨fun h0 ↦ dotProduct_self_eq_zero.mp ?_, fun h0 ↦ by simp [h0]⟩
    rw [symm_dotProduct_mulVec_comm (P.isSymm_sketchT i) (Ti *ᵥ r) r, h0, dotProduct_zero]
  rw [hTi2, hg]
  refine ⟨fun h0 ↦ by simp [h0], fun h0 ↦ ?_⟩
  have h2 := congrArg (matrixHalf P.G *ᵥ ·) h0
  rwa [mulVec_mulVec, matrixHalf_mul_matrixInvHalf P.G_posDef, one_mulVec, mulVec_zero] at h2
/-- The denominator `‖∇^G f_i(x)‖_{Z_i}^2` vanishes iff `f_i(x) = 0`. -/
theorem matNormSq_sketchZ_sketchGradG_eq_zero_iff_sketchObj_eq_zero (i : Fin q) (x : Fin n → ℝ) :
    matNormSq (P.sketchZ i) (P.sketchGradG i x) = 0 ↔ P.sketchObj i x = 0 :=
  (P.matNormSq_sketchZ_sketchGradG_eq_zero_iff i x).trans
    (P.sketchObj_eq_zero_iff_sketchGradG_eq_zero i x).symm
/-- Exact steepest-descent stepsize `α_i(x) = ‖∇^G f_i(x)‖_G^2 / ‖∇^G f_i(x)‖_{Z_i}^2`,
guarded to `1` when `‖∇^G f_i(x)‖_{Z_i}^2 = 0` (at which `∇^G f_i(x) = 0`). -/
noncomputable def ssdStepsize (i : Fin q) (x : Fin n → ℝ) : ℝ :=
  let denom := matNormSq (P.sketchZ i) (P.sketchGradG i x)
  if denom = 0 then 1 else matNormSq P.G (P.sketchGradG i x) / denom
/-- Definitional unfolding of `ssdStepsize`. -/
theorem ssdStepsize_def (i : Fin q) (x : Fin n → ℝ) : P.ssdStepsize i x =
      if matNormSq (P.sketchZ i) (P.sketchGradG i x) = 0 then 1
      else matNormSq P.G (P.sketchGradG i x) / matNormSq (P.sketchZ i) (P.sketchGradG i x) := rfl
/-- Spectral moment representation `α_i(x) = (rᵀ T_i^2 r) / (rᵀ T_i^3 r)` for `r = G^{1/2}(x - x*)`
and any solution `A *ᵥ x* = b`. -/
theorem ssdStepsize_eq_ratio_T (i : Fin q) {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b)
    (x : Fin n → ℝ) :
    let r := P.errTransform x xStar
    let denom := r ⬝ᵥ ((P.sketchT i ^ 3) *ᵥ r)
    P.ssdStepsize i x =
      if denom = 0 then 1 else (r ⬝ᵥ ((P.sketchT i ^ 2) *ᵥ r)) / denom := by
  dsimp only; rw [ssdStepsize_def]
  set r := P.errTransform x xStar
  set Ti := P.sketchT i
  have hg := P.sketchGradG_eq_invHalf_T_mulVec i hxStar x
  have hsymT : Ti.IsSymm := P.isSymm_sketchT i
  have hsymInv : (matrixInvHalf P.G).IsSymm := isSymm_matrixInvHalf P.G_posDef
  have hnum : matNormSq P.G (P.sketchGradG i x) = r ⬝ᵥ ((Ti ^ 2) *ᵥ r) := by
    rw [hg, matNormSq_def, matInner_congr_mul hsymInv]
    have hmid : matrixInvHalf P.G * P.G * matrixInvHalf P.G = 1 := by
      calc matrixInvHalf P.G * P.G * matrixInvHalf P.G
          = matrixInvHalf P.G * (matrixHalf P.G * matrixHalf P.G) * matrixInvHalf P.G := by
            rw [matrixHalf_mul_self P.G_posDef.posSemidef]
        _ = (matrixInvHalf P.G * matrixHalf P.G) * (matrixHalf P.G * matrixInvHalf P.G) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [matrixInvHalf_mul_matrixHalf P.G_posDef,
            matrixHalf_mul_matrixInvHalf P.G_posDef, Matrix.one_mul]
    rw [hmid, matInner_congr_mul hsymT, Matrix.mul_one, sq]
  have hden : matNormSq (P.sketchZ i) (P.sketchGradG i x) = r ⬝ᵥ ((Ti ^ 3) *ᵥ r) := by
    rw [hg, matNormSq_def, matInner_congr_mul hsymInv]
    have hT3 : Ti * Ti * Ti = Ti ^ 3 := by rw [pow_succ, pow_succ, pow_one]
    rw [← sketchT_def P i, matInner_congr_mul hsymT, hT3]
  rw [hnum, hden]
/-- Single Stochastic Steepest Descent update `x - ω α_i(x) ∇^G f_i(x)`. -/
noncomputable def ssdStep (ω : ℝ) (i : Fin q) (x : Fin n → ℝ) : Fin n → ℝ :=
  x - (ω * P.ssdStepsize i x) • P.sketchGradG i x
/-- Definitional unfolding of `ssdStep`. -/
theorem ssdStep_def (ω : ℝ) (i : Fin q) (x : Fin n → ℝ) :
    P.ssdStep ω i x = x - (ω * P.ssdStepsize i x) • P.sketchGradG i x := rfl

private theorem sketchObj_lineSearch_eq (i : Fin q) (x : Fin n → ℝ) (α : ℝ) :
    P.sketchObj i (x - α • P.sketchGradG i x) =
      P.sketchObj i x - α * matNormSq P.G (P.sketchGradG i x) +
        (1 / 2 : ℝ) * α ^ 2 * matNormSq (P.sketchZ i) (P.sketchGradG i x) := by
  obtain ⟨xStar, hxStar⟩ := P.consistent
  set g := P.sketchGradG i x
  have hdiff : x - α • g - xStar = (x - xStar) - α • g := by abel
  rw [P.sketchObj_eq_normSq_Z i hxStar (x - α • g), P.sketchObj_eq_normSq_Z i hxStar x, hdiff,
    matNormSq_sub (P.isSymm_sketchZ i), matNormSq_smul]
  have hGdet : IsUnit P.G.det := (Matrix.isUnit_iff_isUnit_det _).mp P.G_posDef.isUnit
  have hGg : P.G *ᵥ g = P.sketchGrad i x := by
    dsimp only [g]
    rw [sketchGradG_def, mulVec_mulVec, Matrix.mul_nonsing_inv P.G hGdet, one_mulVec]
  have hcross : matInner (P.sketchZ i) (x - xStar) (α • g) = α * matNormSq P.G g := by
    rw [matInner_def, symm_dotProduct_mulVec_comm (P.isSymm_sketchZ i),
      ← P.sketchGrad_eq_Z_mulVec i hxStar x, smul_dotProduct, smul_eq_mul, matNormSq_def, hGg]
  rw [hcross]; ring
/-- Exact objective decrease for unit-relaxation steepest descent: when `f_i(x) ≠ 0`,
`f_i(ssdStep 1 i x) = f_i(x) - ‖∇^G f_i(x)‖_G^4 / (2 ‖∇^G f_i(x)‖_{Z_i}^2) < f_i(x)`. -/
theorem sketchObj_ssdStep_one_eq (i : Fin q) {x : Fin n → ℝ} (hx : P.sketchObj i x ≠ 0) :
    P.sketchObj i (P.ssdStep 1 i x) =
      P.sketchObj i x -
        (matNormSq P.G (P.sketchGradG i x)) ^ 2 /
          (2 * matNormSq (P.sketchZ i) (P.sketchGradG i x)) ∧
    P.sketchObj i (P.ssdStep 1 i x) < P.sketchObj i x := by
  have hg_ne : P.sketchGradG i x ≠ 0 := mt (P.sketchObj_eq_zero_iff_sketchGradG_eq_zero i x).mpr hx
  have hden_ne : matNormSq (P.sketchZ i) (P.sketchGradG i x) ≠ 0 :=
    mt (P.matNormSq_sketchZ_sketchGradG_eq_zero_iff i x).mp hg_ne
  have hden_pos : 0 < matNormSq (P.sketchZ i) (P.sketchGradG i x) :=
    lt_of_le_of_ne (matNormSq_nonneg_of_posSemidef (P.posSemidef_sketchZ i) _) hden_ne.symm
  have hnum_pos : 0 < matNormSq P.G (P.sketchGradG i x) := matNormSq_pos_of_posDef P.G_posDef hg_ne
  set num := matNormSq P.G (P.sketchGradG i x)
  set den := matNormSq (P.sketchZ i) (P.sketchGradG i x)
  have hstep : P.ssdStep 1 i x = x - (num / den) • P.sketchGradG i x := by
    rw [ssdStep_def, one_mul, ssdStepsize_def, ite_eq_right hden_ne]
  have heq : P.sketchObj i (P.ssdStep 1 i x) = P.sketchObj i x - num ^ 2 / (2 * den) := by
    rw [hstep, P.sketchObj_lineSearch_eq i x (num / den)]
    change P.sketchObj i x - num / den * num + 1 / 2 * (num / den) ^ 2 * den = _
    field_simp [hden_ne]; ring
  have hpos_dec : 0 < num ^ 2 / (2 * den) := by positivity
  exact ⟨heq, by linarith⟩
/-- Exact line-search optimality of `ssdStepsize`: `ssdStep 1 i x` minimizes
`α ↦ f_i(x - α • ∇^G f_i(x))` over all `α ∈ ℝ`. -/
theorem ssdStepsize_isMin_lineSearch (i : Fin q) (x : Fin n → ℝ) (α : ℝ) :
    P.sketchObj i (P.ssdStep 1 i x) ≤ P.sketchObj i (x - α • P.sketchGradG i x) := by
  by_cases hx : P.sketchObj i x = 0
  · simp [ssdStep_def, (P.sketchObj_eq_zero_iff_sketchGradG_eq_zero i x).mp hx]
  · have hdec := (P.sketchObj_ssdStep_one_eq i hx).1
    have hden_ne : matNormSq (P.sketchZ i) (P.sketchGradG i x) ≠ 0 :=
      mt (P.matNormSq_sketchZ_sketchGradG_eq_zero_iff_sketchObj_eq_zero i x).mp hx
    have hden_pos : 0 < matNormSq (P.sketchZ i) (P.sketchGradG i x) :=
      lt_of_le_of_ne (matNormSq_nonneg_of_posSemidef (P.posSemidef_sketchZ i) _) hden_ne.symm
    set num := matNormSq P.G (P.sketchGradG i x)
    set den := matNormSq (P.sketchZ i) (P.sketchGradG i x)
    rw [hdec, P.sketchObj_lineSearch_eq i x α]
    change P.sketchObj i x - num ^ 2 / (2 * den) ≤
      P.sketchObj i x - α * num + (1 / 2 : ℝ) * α ^ 2 * den
    have hsq : 0 ≤ (den * α - num) ^ 2 / (2 * den) := by positivity
    have hid : (P.sketchObj i x - α * num + (1 / 2 : ℝ) * α ^ 2 * den) -
        (P.sketchObj i x - num ^ 2 / (2 * den)) = (den * α - num) ^ 2 / (2 * den) := by
      field_simp [hden_ne]; ring
    linarith
/-- Single Stochastic Steepest Descent with Momentum update
`xCurr - ω α_i(xCurr) ∇^G f_i(xCurr) + γ (xCurr - xPrev)`. -/
noncomputable def ssdmStep (ω γ : ℝ) (i : Fin q) (xCurr xPrev : Fin n → ℝ) : Fin n → ℝ :=
  xCurr - (ω * P.ssdStepsize i xCurr) • P.sketchGradG i xCurr + γ • (xCurr - xPrev)
/-- Definitional unfolding of `ssdmStep`. -/
theorem ssdmStep_def (ω γ : ℝ) (i : Fin q) (xCurr xPrev : Fin n → ℝ) :
    P.ssdmStep ω γ i xCurr xPrev =
      xCurr - (ω * P.ssdStepsize i xCurr) • P.sketchGradG i xCurr + γ • (xCurr - xPrev) := rfl

/-! ### Sketched Projection Variational Characterization and SKM Update -/

/-- Closed-form Sketch-and-Project update `x - B⁻¹ Aᵀ H_i (A x - b)`. -/
noncomputable def spStep (i : Fin q) (x : Fin n → ℝ) : Fin n → ℝ :=
  x - P.B⁻¹ *ᵥ (P.Aᵀ *ᵥ (P.sketchProjH i *ᵥ (P.A *ᵥ x - P.b)))
/-- Definitional unfolding of `spStep`. -/
theorem spStep_def (i : Fin q) (x : Fin n → ℝ) :
    P.spStep i x = x - P.B⁻¹ *ᵥ (P.Aᵀ *ᵥ (P.sketchProjH i *ᵥ (P.A *ᵥ x - P.b))) := rfl
/-- When `G = B`, `spStep i x` coincides with `ssdStep 1 i x`. -/
theorem spStep_eq_ssdStep_of_G_eq_B (hGB : P.G = P.B) (i : Fin q) (x : Fin n → ℝ) :
    P.spStep i x = P.ssdStep 1 i x := by
  obtain ⟨xStar, hxStar⟩ := P.consistent
  rw [spStep_def, ssdStep_def, one_mul, ssdStepsize_eq_ratio_T P i hxStar x]
  have hTi_sq : P.sketchT i * P.sketchT i = P.sketchT i := P.sketchT_sq_of_G_eq_B hGB i
  have hTi_2 : P.sketchT i ^ 2 = P.sketchT i := by rw [sq, hTi_sq]
  have hTi_3 : P.sketchT i ^ 3 = P.sketchT i := by rw [pow_succ, hTi_2, hTi_sq]
  rw [hTi_2, hTi_3]
  set denom := P.errTransform x xStar ⬝ᵥ (P.sketchT i *ᵥ P.errTransform x xStar)
  have hgrad_eq : P.B⁻¹ *ᵥ (P.Aᵀ *ᵥ (P.sketchProjH i *ᵥ (P.A *ᵥ x - P.b))) =
      P.sketchGradG i x := by rw [sketchGradG_def, sketchGrad_def, hGB]
  rw [hgrad_eq]
  by_cases h0 : denom = 0
  · rw [ite_eq_left h0, one_smul]
  · rw [ite_eq_right h0, div_self h0, one_smul]
/-- The sketched projection `spStep i x` satisfies `S_iᵀ A (spStep i x) = S_iᵀ b`. -/
theorem spStep_sketched_eq (i : Fin q) (x : Fin n → ℝ) :
    (P.S i)ᵀ *ᵥ (P.A *ᵥ P.spStep i x) = (P.S i)ᵀ *ᵥ P.b := by
  obtain ⟨xStar, hxStar⟩ := P.consistent
  set Si := P.S i
  set X : Matrix (Fin n) (Fin p) ℝ := matrixInvHalf P.B * (P.Aᵀ * Si)
  set M : Matrix (Fin p) (Fin p) ℝ := Siᵀ * P.A * P.B⁻¹ * P.Aᵀ * Si
  have hXT : Xᵀ = Siᵀ * P.A * matrixInvHalf P.B := by
    simp [X, Matrix.transpose_mul, Matrix.mul_assoc, (isSymm_matrixInvHalf P.B_posDef).eq]
  have hXTX : Xᵀ * X = M := by
    calc Xᵀ * X
        = Siᵀ * P.A * (matrixInvHalf P.B * matrixInvHalf P.B) * P.Aᵀ * Si := by
          rw [hXT]; simp only [X, Matrix.mul_assoc]
      _ = M := by rw [matrixInvHalf_mul_self P.B_posDef]
  have hM_psd : M.PosSemidef := P.posSemidef_innerGram i
  have hM_symm : M.IsSymm := hM_psd.isHermitian.isSymm
  have hPM_symm : (symmPinv M).IsSymm := (posSemidef_covariancePseudoInverse M).isHermitian.isSymm
  set D : Matrix (Fin n) (Fin p) ℝ := X - X * symmPinv M * M
  have hDT : Dᵀ = Xᵀ - M * symmPinv M * Xᵀ := by
    simp only [D, Matrix.transpose_sub, Matrix.transpose_mul, hM_symm.eq, hPM_symm.eq,
      Matrix.mul_assoc]
  have hDTD : Dᵀ * D = 0 := by
    have hp1 : M * symmPinv M * M = M := mul_covariancePseudoInverse_mul hM_psd
    have hp2 : symmPinv M * M * symmPinv M = symmPinv M := covariancePseudoInverse_mul_self_mul M
    calc Dᵀ * D
        = Xᵀ * X - (Xᵀ * X) * symmPinv M * M - M * symmPinv M * (Xᵀ * X) +
            M * (symmPinv M * (Xᵀ * X) * symmPinv M) * M := by
          rw [hDT]; simp only [D, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = M - M - M + M * symmPinv M * M := by rw [hXTX, hp2, hp1]
      _ = 0 := by rw [hp1]; abel
  have hD0 : X * symmPinv M * M = X :=
    (sub_eq_zero.mp (eq_zero_of_transpose_mul_self_eq_zero hDTD)).symm
  have hDT0 : M * symmPinv M * Xᵀ = Xᵀ := by
    simpa only [Matrix.transpose_mul, hM_symm.eq, hPM_symm.eq, Matrix.mul_assoc] using
      congrArg Matrix.transpose hD0
  have hXTB : Xᵀ * matrixHalf P.B = Siᵀ * P.A := by
    rw [hXT, Matrix.mul_assoc, matrixInvHalf_mul_matrixHalf P.B_posDef, Matrix.mul_one]
  have hproj_mat : M * symmPinv M * (Siᵀ * P.A) = Siᵀ * P.A := by
    rw [← hXTB, ← Matrix.mul_assoc (M * symmPinv M), hDT0]
  have hsub : Siᵀ *ᵥ (P.A *ᵥ (P.B⁻¹ *ᵥ (P.Aᵀ *ᵥ (P.sketchProjH i *ᵥ (P.A *ᵥ x - P.b))))) =
      Siᵀ *ᵥ (P.A *ᵥ x - P.b) := by
    rw [← hxStar, ← Matrix.mulVec_sub, sketchProjH_def]
    calc Siᵀ *ᵥ (P.A *ᵥ (P.B⁻¹ *ᵥ (P.Aᵀ *ᵥ
            ((Si * symmPinv M * Siᵀ) *ᵥ (P.A *ᵥ (x - xStar))))))
        = ((M * symmPinv M * (Siᵀ * P.A)) *ᵥ (x - xStar)) := by
          simp only [M, Si, mulVec_mulVec, Matrix.mul_assoc]
      _ = Siᵀ *ᵥ (P.A *ᵥ (x - xStar)) := by rw [hproj_mat, mulVec_mulVec]
  rw [spStep_def, Matrix.mulVec_sub, Matrix.mulVec_sub, hsub, Matrix.mulVec_sub, sub_sub_cancel]
/-- `B`-weighted Pythagorean identity for `spStep i x` on `{y | S_iᵀ A y = S_iᵀ b}`. -/
theorem spStep_pythagoras (i : Fin q) (x : Fin n → ℝ) {y : Fin n → ℝ}
    (hy : (P.S i)ᵀ *ᵥ (P.A *ᵥ y) = (P.S i)ᵀ *ᵥ P.b) :
    matNormSq P.B (y - x) =
      matNormSq P.B (P.spStep i x - x) + matNormSq P.B (y - P.spStep i x) := by
  have hdecomp : y - x = (P.spStep i x - x) + (y - P.spStep i x) := by abel
  rw [hdecomp, matNormSq_add P.B_posDef.isHermitian.isSymm]
  suffices horth : matInner P.B (P.spStep i x - x) (y - P.spStep i x) = 0 by rw [horth]; ring
  set w := symmPinv ((P.S i)ᵀ * P.A * P.B⁻¹ * P.Aᵀ * P.S i) *ᵥ ((P.S i)ᵀ *ᵥ (P.A *ᵥ x - P.b))
  have hBdet : IsUnit P.B.det := (Matrix.isUnit_iff_isUnit_det _).mp P.B_posDef.isUnit
  have hBdiff : P.B *ᵥ (P.spStep i x - x) = - (P.Aᵀ *ᵥ (P.S i *ᵥ w)) := by
    have h1 : P.spStep i x - x = - (P.B⁻¹ *ᵥ (P.Aᵀ *ᵥ (P.S i *ᵥ w))) := by
      rw [spStep_def, sketchProjH_def]
      simp only [w, mulVec_mulVec, Matrix.mul_assoc, sub_sub_cancel_left]
    rw [h1, Matrix.mulVec_neg, mulVec_mulVec, Matrix.mul_nonsing_inv P.B hBdet, one_mulVec]
  set u := y - P.spStep i x
  have hker : (P.S i)ᵀ *ᵥ (P.A *ᵥ u) = 0 := by
    dsimp only [u]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, hy, P.spStep_sketched_eq i x, sub_self]
  have hdot : u ⬝ᵥ (P.Aᵀ *ᵥ (P.S i *ᵥ w)) = ((P.S i)ᵀ *ᵥ (P.A *ᵥ u)) ⬝ᵥ w := by
    rw [dotProduct_transpose_mulVec]
    simpa only [Matrix.transpose_transpose] using dotProduct_transpose_mulVec (P.S i)ᵀ (P.A *ᵥ u) w
  rw [matInner_def, symm_dotProduct_mulVec_comm P.B_posDef.isHermitian.isSymm, hBdiff,
    dotProduct_neg, hdot, hker, zero_dotProduct, neg_zero]
/-- Variational characterization of `spStep`: among all `y` satisfying `S_iᵀ A y = S_iᵀ b`,
`spStep i x` satisfies the `B`-norm Pythagorean identity and uniquely minimizes
`matNormSq P.B (y - x)`. -/
theorem spStep_isUniqueMin_sketched (i : Fin q) (x : Fin n → ℝ) {y : Fin n → ℝ}
    (hy : (P.S i)ᵀ *ᵥ (P.A *ᵥ y) = (P.S i)ᵀ *ᵥ P.b) :
    matNormSq P.B (y - x) =
      matNormSq P.B (P.spStep i x - x) + matNormSq P.B (y - P.spStep i x) ∧
    matNormSq P.B (P.spStep i x - x) ≤ matNormSq P.B (y - x) ∧
      (matNormSq P.B (y - x) = matNormSq P.B (P.spStep i x - x) ↔ y = P.spStep i x) := by
  have hpyth := P.spStep_pythagoras i x hy
  have hnn := matNormSq_nonneg_of_posSemidef P.B_posDef.posSemidef (y - P.spStep i x)
  refine ⟨hpyth, by linarith, ?_⟩
  have hzero : matNormSq P.B (y - x) = matNormSq P.B (P.spStep i x - x) ↔
      matNormSq P.B (y - P.spStep i x) = 0 := by rw [hpyth]; constructor <;> intro h <;> linarith
  rw [hzero, matNormSq_eq_zero_iff_of_posDef P.B_posDef, sub_eq_zero]
/-- Sampling Kaczmarz–Motzkin row update `x - (ω * max (a ⬝ᵥ x - bi) 0 / (a ⬝ᵥ a)) • a`. -/
noncomputable def skmStep (ω : ℝ) (a : Fin n → ℝ) (bi : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  x - (ω * max (a ⬝ᵥ x - bi) 0 / (a ⬝ᵥ a)) • a
/-- Definitional unfolding of `skmStep`. -/
theorem skmStep_def (ω : ℝ) (a : Fin n → ℝ) (bi : ℝ) (x : Fin n → ℝ) :
    skmStep ω a bi x = x - (ω * max (a ⬝ᵥ x - bi) 0 / (a ⬝ᵥ a)) • a := rfl

end SketchProblem

end CoreFramework

end Papers.arxiv_2012_13087
