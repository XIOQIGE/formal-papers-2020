module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaowu Pan, Nicholas Arnold-Medabalimi,
   Karthik Duraisamy, "Sparsity-promoting algorithms for the discovery of informative Koopman
   invariant subspaces", arXiv:2002.10637, https://arxiv.org/abs/2002.10637, DOI:
   https://doi.org/10.1017/jfm.2021.271. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.MercerExpansion
public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2002_10637.EDMD
public import Papers.arxiv_2002_10637.KDMD

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Continuous-Time Kernel Dynamic Mode Decomposition and Differentiable Kernels

Formalization of continuous-time Kernel Dynamic Mode Decomposition (KDMD), differentiable
positive-definite kernels (Section 2.2.2, Table 1), Mercer/RKHS bridges, continuous EDMD–KDMD
spectral duality, and the 2D fixed-point Gaussian-kernel witness from Pan, Arnold-Medabalimi,
and Duraisamy (`arXiv:2002.10637`), under standard Lean axioms.

## Main declarations

- **Continuous-time kernel cross-Gram matrix & `contKdmdK`**: `contKernelCrossGramMatrix`,
  `contKernelCrossGramMatrix_def`, `contKernelCrossGramMatrix_apply`, `contKdmdK`, `contKdmdK_def`,
  `contKdmdK_apply`, `contFeatureDerivMatrix_mul_conjTranspose_eq`,
  `contKernelCrossGramMatrix_ofReal_eq_inner_gradient`, `contKernelCrossGramMatrix_eq_sum_partial`,
  `contKdmdK_eq_reduced`.
- **Continuous-time EDMD–KDMD spectral duality & eigenfunctions**:
  `edmdContK_mulVec_rightFactor_eq`, `edmdContK_eigenvector_of_contKdmdK_eigenvector`,
  `contKdmdK_eigenvector_of_edmdContK_eigenvector_ne_zero`, `contKdmdEigenfun_eq_edmdEigenfun`.
- **Table 1 differentiable kernels & exact gradients** (Section 2.2.2, Table 1): `linearKernel`,
  `polyKernel`, `polyKernelNat`, `hasGradientAt_linearKernel`, `gradient_linearKernel`,
  `hasGradientAt_polyKernel`, `gradient_polyKernel`, `hasGradientAt_polyKernelNat`,
  `gradient_polyKernelNat`, `hasGradientAt_gaussianKernel`, `gradient_gaussianKernel`,
  `contKernelCrossGramMatrix_gaussianKernel_apply`.
- **Positive-semidefiniteness, RKHS, & Mercer spectral bridges** (Section 2.2.1):
  `posSemidef_linearKernel`, `isPsdKernel_linearKernel`, `posSemidef_polyKernelNat`,
  `isPsdKernel_polyKernelNat`, `gaussianKernel_rkhs_reproducing`,
  `gaussianKernel_mercer_expansion`.
- **Intended-domain continuous-time KDMD witness**: `continuous_kdmd_fixedPoint_witness`.

## Source correspondence

- **Section 2.2.2, Eqs. (2.26)–(2.27)**: `contKernelCrossGramMatrix`,
  `contFeatureDerivMatrix_mul_conjTranspose_eq`,
  `contKernelCrossGramMatrix_ofReal_eq_inner_gradient`,
  `contKernelCrossGramMatrix_eq_sum_partial`, `contKdmdK`, `contKdmdK_eq_reduced`, and spectral
  duality with `edmdContK`.
- **Section 2.2.2, Table 1**: `linearKernel`, `polyKernel`, `polyKernelNat`,
  `RKHS.gaussianKernel`, and exact Fréchet gradients.
- **Sections 2.2.1 and 2.3.2**: `gaussianKernel_rkhs_reproducing` and
  `gaussianKernel_mercer_expansion`.
- **Section 4.1.2**: `continuous_kdmd_fixedPoint_witness`.

## Formalization notes

Over $\mathbb{R}^N$ in Section 2.2.2, Table 1, the row-vector transpose/conjugate
$\mathbf{x}'^{\mathrm{H}}$ reduces to $\mathbf{x}'$, and real-exponent polynomial gradients
carry the standard domain guard $1 + \langle \mathbf{x}, \mathbf{x}' \rangle \neq 0 \lor 1 \le
\alpha$.
-/

public section

open Dynamics.Semigroup
open scoped Matrix ComplexOrder InnerProductSpace

noncomputable section

namespace Papers.arxiv_2002_10637

/-! ### 1. Continuous-Time Kernel Cross-Gram Matrix and KDMD Operator -/

section ContinuousKDMDCore

/-- Continuous-time kernel derivative cross-Gram matrix
`(Â_cont)_{ij} = fderiv ℝ (fun x ↦ k x (x_pts j)) (x_pts i) (xdot i)` (Section 2.2.2, Eq. (2.27)).
-/
def contKernelCrossGramMatrix {M N : ℕ}
    (k : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun z ↦ k z (x j)) (x i) (xdot i)
lemma contKernelCrossGramMatrix_def {M N : ℕ}
    (k : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) :
    contKernelCrossGramMatrix k x xdot =
      Matrix.of fun i j ↦ fderiv ℝ (fun z ↦ k z (x j)) (x i) (xdot i) := by rfl
@[simp, grind =] lemma contKernelCrossGramMatrix_apply {M N : ℕ}
    (k : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℂ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) (i j : Fin M) :
    contKernelCrossGramMatrix k x xdot i j = fderiv ℝ (fun z ↦ k z (x j)) (x i) (xdot i) := by rfl

/-- Continuous-time reduced KDMD generator matrix `K̂_cont = S_r⁺ * Q_rᴴ * Â_cont * Q_r * S_r⁺`. -/
def contKdmdK {M r : ℕ} (S_r : Matrix (Fin r) (Fin r) ℂ) (Q_r : Matrix (Fin M) (Fin r) ℂ)
    (A_cont : Matrix (Fin M) (Fin M) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  kdmdK S_r Q_r A_cont
lemma contKdmdK_def {M r : ℕ} (S_r : Matrix (Fin r) (Fin r) ℂ) (Q_r : Matrix (Fin M) (Fin r) ℂ)
    (A_cont : Matrix (Fin M) (Fin M) ℂ) :
    contKdmdK S_r Q_r A_cont = S_r.pinv * Q_rᴴ * A_cont * Q_r * S_r.pinv := by
  rw [contKdmdK, kdmdK_def]
@[simp, grind =] lemma contKdmdK_apply {M r : ℕ} (S_r : Matrix (Fin r) (Fin r) ℂ)
    (Q_r : Matrix (Fin M) (Fin r) ℂ) (A_cont : Matrix (Fin M) (Fin M) ℂ) (i j : Fin r) :
    contKdmdK S_r Q_r A_cont i j = (S_r.pinv * Q_rᴴ * A_cont * Q_r * S_r.pinv) i j := by
  rw [contKdmdK, kdmdK_apply]

/-- **Finite feature expansion of the continuous-time kernel derivative cross-Gram matrix**
(Section 2.2.2, Eq. (2.27)): whenever `k x y = ∑ l, ψ l x * star (ψ l y)` and each `ψ l` is
differentiable at every snapshot `x i`, `DΨ_{x, xdot} * Ψ_xᴴ = contKernelCrossGramMatrix k x xdot`.
-/
theorem contFeatureDerivMatrix_mul_conjTranspose_eq {M L N : ℕ}
    {k : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℂ}
    {ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ}
    {x xdot : Fin M → EuclideanSpace ℝ (Fin N)}
    (hk : ∀ y z, k y z = ∑ l : Fin L, ψ l y * star (ψ l z))
    (hdiff : ∀ l m, DifferentiableAt ℝ (ψ l) (x m)) :
    contFeatureDerivMatrix ψ x xdot * (snapshotFeatureMatrix ψ x)ᴴ =
      contKernelCrossGramMatrix k x xdot := by
  ext i j
  rw [Matrix.mul_apply, contKernelCrossGramMatrix_apply]
  have hf : HasFDerivAt (fun z ↦ k z (x j))
      (∑ l : Fin L, star (ψ l (x j)) • fderiv ℝ (ψ l) (x i)) (x i) := by
    have hcongr : (fun z ↦ k z (x j)) = fun z ↦ ∑ l : Fin L, star (ψ l (x j)) • ψ l z := by
      ext z; rw [hk z (x j)]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_eq_mul, mul_comm]
    rw [hcongr]
    exact HasFDerivAt.fun_sum fun l _ ↦ (hdiff l i).hasFDerivAt.const_smul (star (ψ l (x j)))
  rw [hf.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_apply, smul_eq_mul, contFeatureDerivMatrix_apply,
    Matrix.conjTranspose_apply, snapshotFeatureMatrix_apply, mul_comm]

/-- Coordinate partial-derivative expansion for a differentiable real-valued kernel
(Section 2.2.2, Eq. (2.27)):
`fderiv ℝ (fun z ↦ (k z (x j) : ℂ)) (x i) (xdot i) = (⟪∇ (fun z ↦ k z (x j)) (x i), xdot i⟫_ℝ : ℂ)`.
-/
theorem contKernelCrossGramMatrix_ofReal_eq_inner_gradient {M N : ℕ}
    {k : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ}
    {x xdot : Fin M → EuclideanSpace ℝ (Fin N)}
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun z ↦ k z (x j)) (x i)) (i j : Fin M) :
    contKernelCrossGramMatrix (fun y z ↦ (k y z : ℂ)) x xdot i j =
      ((⟪gradient (fun z ↦ k z (x j)) (x i), xdot i⟫_ℝ : ℝ) : ℂ) := by
  rw [contKernelCrossGramMatrix_apply]
  have h1 : HasFDerivAt (fun z ↦ (k z (x j) : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ (fun z ↦ k z (x j)) (x i))) (x i) :=
    Complex.ofRealCLM.hasFDerivAt.comp (x i) (hdiff i j).hasFDerivAt
  rw [h1.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    (hdiff i j).hasGradientAt.fderiv_apply]

/-- Coordinate partial-derivative expansion of `contKernelCrossGramMatrix`
(Section 2.2.2, Eq. (2.27)): interchanging the feature sum `∑ l` with the velocity directional
derivative `∑ q`. -/
theorem contKernelCrossGramMatrix_eq_sum_partial {M L N : ℕ}
    {k : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℂ}
    {ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ}
    {x xdot : Fin M → EuclideanSpace ℝ (Fin N)}
    (hk : ∀ y z, k y z = ∑ l : Fin L, ψ l y * star (ψ l z))
    (hdiff : ∀ l m, DifferentiableAt ℝ (ψ l) (x m)) (i j : Fin M) :
    contKernelCrossGramMatrix k x xdot i j =
      ∑ q : Fin N, (xdot i q : ℂ) *
        ∑ l : Fin L, fderiv ℝ (ψ l) (x i) (EuclideanSpace.single q (1 : ℝ)) * star (ψ l (x j)) := by
  rw [← contFeatureDerivMatrix_mul_conjTranspose_eq hk hdiff, Matrix.mul_apply]
  simp_rw [contFeatureDerivMatrix_apply_eq_sum_partial, Matrix.conjTranspose_apply,
    snapshotFeatureMatrix_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Reduced-factor form of `contKdmdK` matching `S_r⁺ * Q_rᴴ * DΨ_{x, xdot} * Z_r`. -/
theorem contKdmdK_eq_reduced {M L N r : ℕ} {ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ}
    {x xdot : Fin M → EuclideanSpace ℝ (Fin N)}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {Z_r : Matrix (Fin L) (Fin r) ℂ} {σ : Fin r → ℝ}
    (hσ : ∀ i, 0 < σ i) (hQ : Q_rᴴ * Q_r = 1)
    (hΨ : snapshotFeatureMatrix ψ x = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ) :
    contKdmdK (Matrix.diagonal (fun i ↦ (σ i : ℂ))) Q_r
        (contFeatureDerivMatrix ψ x xdot * (snapshotFeatureMatrix ψ x)ᴴ) =
      (Matrix.diagonal (fun i ↦ (σ i : ℂ))).pinv * Q_rᴴ *
        contFeatureDerivMatrix ψ x xdot * Z_r :=
  kdmdK_eq_reduced hσ hQ hΨ

/-- **Continuous-time EDMD–KDMD intertwining identity**: `edmdContK` intertwines with
`contKdmdK` via `Z_r`. -/
theorem edmdContK_mulVec_rightFactor_eq {M L N r : ℕ}
    {ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ} {x xdot : Fin M → EuclideanSpace ℝ (Fin N)}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {Z_r : Matrix (Fin L) (Fin r) ℂ} {σ : Fin r → ℝ}
    (hσ : ∀ i, 0 < σ i) (hQ : Q_rᴴ * Q_r = 1) (hZ : Z_rᴴ * Z_r = 1)
    (hΨ : snapshotFeatureMatrix ψ x = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ)
    (v_hat : Fin r → ℂ) :
    edmdContK ψ x xdot *ᵥ (Z_r *ᵥ v_hat) =
      Z_r *ᵥ (contKdmdK (Matrix.diagonal (fun i ↦ (σ i : ℂ))) Q_r
        (contFeatureDerivMatrix ψ x xdot * (snapshotFeatureMatrix ψ x)ᴴ) *ᵥ v_hat) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, edmdContK_eq_pinv, svd_pinv_eq hσ hQ hZ hΨ,
    contKdmdK_eq_reduced hσ hQ hΨ]; simp only [Matrix.mul_assoc]

/-- **Continuous KDMD-to-EDMD spectral lift**: every eigenvector `v_hat` of `contKdmdK` lifts to
a nonzero eigenvector `Z_r *ᵥ v_hat` of `edmdContK` with the same eigenvalue `μ`. -/
theorem edmdContK_eigenvector_of_contKdmdK_eigenvector {M L N r : ℕ}
    {ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ} {x xdot : Fin M → EuclideanSpace ℝ (Fin N)}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {Z_r : Matrix (Fin L) (Fin r) ℂ} {σ : Fin r → ℝ}
    {v_hat : Fin r → ℂ} {μ : ℂ}
    (hσ : ∀ i, 0 < σ i) (hQ : Q_rᴴ * Q_r = 1) (hZ : Z_rᴴ * Z_r = 1)
    (hΨ : snapshotFeatureMatrix ψ x = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ)
    (hv : contKdmdK (Matrix.diagonal (fun i ↦ (σ i : ℂ))) Q_r
      (contFeatureDerivMatrix ψ x xdot * (snapshotFeatureMatrix ψ x)ᴴ) *ᵥ v_hat = μ • v_hat)
    (hne : v_hat ≠ 0) :
    Z_r *ᵥ v_hat ≠ 0 ∧ edmdContK ψ x xdot *ᵥ (Z_r *ᵥ v_hat) = μ • (Z_r *ᵥ v_hat) := by
  refine ⟨fun h0 ↦ hne ?_, ?_⟩
  · rw [← Matrix.one_mulVec v_hat, ← hZ, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  · rw [edmdContK_mulVec_rightFactor_eq hσ hQ hZ hΨ v_hat, hv, Matrix.mulVec_smul]

/-- **Continuous EDMD-to-KDMD spectral projection for nonzero eigenvalues**: every eigenvector `v`
of `edmdContK` with `μ ≠ 0` satisfies `Z_r *ᵥ (Z_rᴴ *ᵥ v) = v` and projects to `Z_rᴴ *ᵥ v` for
`contKdmdK`. -/
theorem contKdmdK_eigenvector_of_edmdContK_eigenvector_ne_zero {M L N r : ℕ}
    {ψ : Fin L → EuclideanSpace ℝ (Fin N) → ℂ} {x xdot : Fin M → EuclideanSpace ℝ (Fin N)}
    {Q_r : Matrix (Fin M) (Fin r) ℂ} {Z_r : Matrix (Fin L) (Fin r) ℂ} {σ : Fin r → ℝ}
    {v : Fin L → ℂ} {μ : ℂ}
    (hσ : ∀ i, 0 < σ i) (hQ : Q_rᴴ * Q_r = 1) (hZ : Z_rᴴ * Z_r = 1)
    (hΨ : snapshotFeatureMatrix ψ x = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ)
    (hv : edmdContK ψ x xdot *ᵥ v = μ • v) (hμ : μ ≠ 0) (hne : v ≠ 0) :
    Z_rᴴ *ᵥ v ≠ 0 ∧ Z_r *ᵥ (Z_rᴴ *ᵥ v) = v ∧
    contKdmdK (Matrix.diagonal (fun i ↦ (σ i : ℂ))) Q_r
      (contFeatureDerivMatrix ψ x xdot * (snapshotFeatureMatrix ψ x)ᴴ) *ᵥ (Z_rᴴ *ᵥ v) =
      μ • (Z_rᴴ *ᵥ v) := by
  let S_r : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun i ↦ (σ i : ℂ))
  have hedmd : edmdContK ψ x xdot = Z_r * S_r.pinv * Q_rᴴ * contFeatureDerivMatrix ψ x xdot := by
    rw [edmdContK_eq_pinv, svd_pinv_eq hσ hQ hZ hΨ]
  have hproj : Z_r *ᵥ (Z_rᴴ *ᵥ v) = v := by
    refine smul_right_injective (Fin L → ℂ) hμ ?_
    calc μ • (Z_r *ᵥ (Z_rᴴ *ᵥ v))
        = Z_r *ᵥ (Z_rᴴ *ᵥ (edmdContK ψ x xdot *ᵥ v)) := by simp only [Matrix.mulVec_smul, hv]
      _ = (Z_r * (Z_rᴴ * Z_r) * S_r.pinv * Q_rᴴ * contFeatureDerivMatrix ψ x xdot) *ᵥ v := by
            rw [hedmd]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = μ • v := by rw [hZ, Matrix.mul_one, ← hedmd, hv]
  have heig : contKdmdK S_r Q_r
      (contFeatureDerivMatrix ψ x xdot * (snapshotFeatureMatrix ψ x)ᴴ) *ᵥ (Z_rᴴ *ᵥ v) =
      μ • (Z_rᴴ *ᵥ v) := by
    rw [contKdmdK_eq_reduced hσ hQ hΨ, ← Matrix.mulVec_mulVec, hproj,
      ← Matrix.one_mulVec ((S_r.pinv * Q_rᴴ * contFeatureDerivMatrix ψ x xdot) *ᵥ v), ← hZ]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc] at hedmd ⊢
    rw [← hedmd, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  exact ⟨fun h0 ↦ hne (by rw [← hproj, h0, Matrix.mulVec_zero]), hproj, heig⟩

/-- **Continuous-time KDMD–EDMD eigenfunction equivalence**: when `contKdmdK` and `edmdContK`
share an eigenvalue `μ` via the economy SVD lift `v = Z_r *ᵥ v_hat`, the corresponding
`kdmdEigenfun` equals `edmdEigenfun ψ (Z_r *ᵥ v_hat)`. -/
theorem contKdmdEigenfun_eq_edmdEigenfun {X : Type*} {M L r : ℕ} {k : X → X → ℂ}
    {ψ : Fin L → X → ℂ} {x : Fin M → X} {Q_r : Matrix (Fin M) (Fin r) ℂ}
    {Z_r : Matrix (Fin L) (Fin r) ℂ} {σ : Fin r → ℝ}
    (hk : ∀ y z, k y z = ∑ l : Fin L, ψ l y * star (ψ l z))
    (hσ : ∀ i, 0 < σ i) (hQ : Q_rᴴ * Q_r = 1)
    (hΨ : snapshotFeatureMatrix ψ x = Q_r * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * Z_rᴴ)
    (v_hat : Fin r → ℂ) :
    kdmdEigenfun k x Q_r (Matrix.diagonal (fun i ↦ (σ i : ℂ))) v_hat =
      edmdEigenfun ψ (Z_r *ᵥ v_hat) :=
  kdmdEigenfun_eq_edmdEigenfun hk hσ hQ hΨ v_hat

end ContinuousKDMDCore

/-! ### 2. Table 1 Differentiable Kernels, Exact Gradients, and Mercer/RKHS Bridges -/

section Table1Kernels

/-- Linear kernel `k(x, x') = ⟪x, x'⟫_ℝ` on `EuclideanSpace ℝ (Fin N)` (Section 2.2.2, Table 1). -/
def linearKernel {N : ℕ} (x x' : EuclideanSpace ℝ (Fin N)) : ℝ := ⟪x, x'⟫_ℝ
lemma linearKernel_def {N : ℕ} (x x' : EuclideanSpace ℝ (Fin N)) :
    linearKernel x x' = ⟪x, x'⟫_ℝ := by rfl
@[simp, grind =] lemma linearKernel_apply {N : ℕ} (x x' : EuclideanSpace ℝ (Fin N)) :
    linearKernel x x' = ⟪x, x'⟫_ℝ := by rfl

/-- Natural-degree polynomial kernel `k(x, x') = (1 + ⟪x, x'⟫_ℝ) ^ d` (Section 2.2.2, Table 1). -/
def polyKernelNat {N : ℕ} (d : ℕ) (x x' : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 + ⟪x, x'⟫_ℝ) ^ d
lemma polyKernelNat_def {N : ℕ} (d : ℕ) (x x' : EuclideanSpace ℝ (Fin N)) :
    polyKernelNat d x x' = (1 + ⟪x, x'⟫_ℝ) ^ d := by rfl
@[simp, grind =] lemma polyKernelNat_apply {N : ℕ} (d : ℕ) (x x' : EuclideanSpace ℝ (Fin N)) :
    polyKernelNat d x x' = (1 + ⟪x, x'⟫_ℝ) ^ d := by rfl

/-- Real-exponent polynomial kernel `k(x, x') = (1 + ⟪x, x'⟫_ℝ) ^ α` (Section 2.2.2, Table 1). -/
def polyKernel {N : ℕ} (α : ℝ) (x x' : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 + ⟪x, x'⟫_ℝ) ^ α
lemma polyKernel_def {N : ℕ} (α : ℝ) (x x' : EuclideanSpace ℝ (Fin N)) :
    polyKernel α x x' = (1 + ⟪x, x'⟫_ℝ) ^ α := by rfl
@[simp, grind =] lemma polyKernel_apply {N : ℕ} (α : ℝ) (x x' : EuclideanSpace ℝ (Fin N)) :
    polyKernel α x x' = (1 + ⟪x, x'⟫_ℝ) ^ α := by rfl

/-- Exact gradient of the linear kernel `x ↦ ⟪x, x'⟫_ℝ` (Section 2.2.2, Table 1). -/
theorem hasGradientAt_linearKernel {N : ℕ} (x x' : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun z ↦ linearKernel z x') x' x := by
  have hinner : (fun z : EuclideanSpace ℝ (Fin N) ↦ linearKernel z x') =
      fun z ↦ (innerSL ℝ x') z := funext fun z ↦ by
    rw [linearKernel_apply, innerSL_apply_apply, real_inner_comm]
  have hdual : innerSL ℝ x' = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) x' :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [hinner, hasGradientAt_iff_hasFDerivAt, ← hdual]
  exact (innerSL ℝ x').hasFDerivAt

/-- Closed-form gradient `∇_x linearKernel x x' = x'`. -/
theorem gradient_linearKernel {N : ℕ} (x x' : EuclideanSpace ℝ (Fin N)) :
    gradient (fun z ↦ linearKernel z x') x = x' :=
  (hasGradientAt_linearKernel x x').gradient

/-- Exact gradient of the natural-degree polynomial kernel `(1 + ⟪x, x'⟫_ℝ) ^ d`
(Section 2.2.2, Table 1). -/
theorem hasGradientAt_polyKernelNat {N : ℕ} (d : ℕ) (x x' : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun z ↦ polyKernelNat d z x')
      (((d : ℝ) * (1 + ⟪x, x'⟫_ℝ) ^ (d - 1)) • x') x := by
  have hbase : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ 1 + ⟪z, x'⟫_ℝ) (innerSL ℝ x') x := by
    simpa only [show (fun z : EuclideanSpace ℝ (Fin N) ↦ 1 + ⟪z, x'⟫_ℝ) =
        fun z ↦ 1 + (innerSL ℝ x') z from funext fun z ↦ by simp [real_inner_comm]] using
      (innerSL ℝ x').hasFDerivAt.const_add (1 : ℝ)
  have hpow := hbase.pow d
  have hdual : (d • (1 + ⟪x, x'⟫_ℝ) ^ (d - 1)) • innerSL ℝ x' =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        (((d : ℝ) * (1 + ⟪x, x'⟫_ℝ) ^ (d - 1)) • x') := by
    ext y
    rw [smul_apply, smul_eq_mul, nsmul_eq_mul, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, innerSL_apply_apply, real_inner_comm]
  rw [hasGradientAt_iff_hasFDerivAt, ← hdual]
  exact hpow

/-- Closed-form gradient `∇_x polyKernelNat d x x' = (d * (1 + ⟪x, x'⟫_ℝ)^(d - 1)) • x'`. -/
theorem gradient_polyKernelNat {N : ℕ} (d : ℕ) (x x' : EuclideanSpace ℝ (Fin N)) :
    gradient (fun z ↦ polyKernelNat d z x') x = ((d : ℝ) * (1 + ⟪x, x'⟫_ℝ) ^ (d - 1)) • x' :=
  (hasGradientAt_polyKernelNat d x x').gradient

/-- Exact gradient of the real-exponent polynomial kernel `(1 + ⟪x, x'⟫_ℝ) ^ α` away from
`1 + ⟪x, x'⟫_ℝ = 0` (or everywhere when `1 ≤ α`) (Section 2.2.2, Table 1). -/
theorem hasGradientAt_polyKernel {N : ℕ} {α : ℝ} {x x' : EuclideanSpace ℝ (Fin N)}
    (h : 1 + ⟪x, x'⟫_ℝ ≠ 0 ∨ 1 ≤ α) :
    HasGradientAt (fun z ↦ polyKernel α z x')
      ((α * (1 + ⟪x, x'⟫_ℝ) ^ (α - 1)) • x') x := by
  have hbase : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ 1 + ⟪z, x'⟫_ℝ) (innerSL ℝ x') x := by
    simpa only [show (fun z : EuclideanSpace ℝ (Fin N) ↦ 1 + ⟪z, x'⟫_ℝ) =
        fun z ↦ 1 + (innerSL ℝ x') z from funext fun z ↦ by simp [real_inner_comm]] using
      (innerSL ℝ x').hasFDerivAt.const_add (1 : ℝ)
  have hpow := hbase.rpow_const h
  have hdual : (α * (1 + ⟪x, x'⟫_ℝ) ^ (α - 1)) • innerSL ℝ x' =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        ((α * (1 + ⟪x, x'⟫_ℝ) ^ (α - 1)) • x') := by
    ext y
    rw [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, innerSL_apply_apply, real_inner_comm]
  rw [hasGradientAt_iff_hasFDerivAt, ← hdual]
  exact hpow

/-- Closed-form gradient `∇_x polyKernel α x x' = (α * (1 + ⟪x, x'⟫_ℝ)^(α - 1)) • x'`. -/
theorem gradient_polyKernel {N : ℕ} {α : ℝ} {x x' : EuclideanSpace ℝ (Fin N)}
    (h : 1 + ⟪x, x'⟫_ℝ ≠ 0 ∨ 1 ≤ α) :
    gradient (fun z ↦ polyKernel α z x') x = (α * (1 + ⟪x, x'⟫_ℝ) ^ (α - 1)) • x' :=
  (hasGradientAt_polyKernel h).gradient

/-- Exact gradient of the canonical isotropic Gaussian kernel
`RKHS.gaussianKernel σ x x' = exp (-‖x - x'‖^2 / σ^2)` (Section 2.2.2, Table 1). -/
theorem hasGradientAt_gaussianKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (σ : ℝ) (x x' : E) :
    HasGradientAt (fun z ↦ RKHS.gaussianKernel σ z x')
      ((-2 / σ ^ 2 * RKHS.gaussianKernel σ x x') • (x - x')) x := by
  have hdiff : HasFDerivAt (fun z : E ↦ z - x') (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x'
  have hnormSq : HasFDerivAt (fun z : E ↦ ‖z - x'‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ (x - x')) x := by
    simpa only [ContinuousLinearMap.comp_id] using hdiff.norm_sq
  have hexpArg : HasFDerivAt (fun z : E ↦ -(1 / σ ^ 2) * ‖z - x'‖ ^ 2)
      ((-(1 / σ ^ 2)) • ((2 : ℕ) • innerSL ℝ (x - x'))) x :=
    hnormSq.const_mul (-(1 / σ ^ 2))
  have hexp := hexpArg.exp
  have hdual : Real.exp (-(1 / σ ^ 2) * ‖x - x'‖ ^ 2) •
        (-(1 / σ ^ 2) • ((2 : ℕ) • innerSL ℝ (x - x'))) =
      InnerProductSpace.toDual ℝ E ((-2 / σ ^ 2 * RKHS.gaussianKernel σ x x') • (x - x')) := by
    ext y
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, real_inner_smul_left,
      RKHS.gaussianKernel_def]
    ring
  rw [hasGradientAt_iff_hasFDerivAt, ← hdual]
  exact hexp.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ RKHS.gaussianKernel_def σ z x')

/-- Closed-form gradient `∇_x (RKHS.gaussianKernel σ · x') x = (-2 / σ^2 * k(x, x')) • (x - x')`.
-/
theorem gradient_gaussianKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (σ : ℝ) (x x' : E) :
    gradient (fun z ↦ RKHS.gaussianKernel σ z x') x =
      (-2 / σ ^ 2 * RKHS.gaussianKernel σ x x') • (x - x') :=
  (hasGradientAt_gaussianKernel σ x x').gradient

/-- **Exact directional derivative formula for continuous-time Gaussian KDMD**:
`contKernelCrossGramMatrix` for `RKHS.gaussianKernel σ` equals
`(-2 / σ^2) * gaussianKernel σ (x i) (x j) * ⟪x i - x j, xdot i⟫_ℝ`. -/
theorem contKernelCrossGramMatrix_gaussianKernel_apply {M N : ℕ} (σ : ℝ)
    (x xdot : Fin M → EuclideanSpace ℝ (Fin N)) (i j : Fin M) :
    contKernelCrossGramMatrix (fun y z ↦ (RKHS.gaussianKernel σ y z : ℂ)) x xdot i j =
      ((-2 / σ ^ 2 * RKHS.gaussianKernel σ (x i) (x j) * ⟪x i - x j, xdot i⟫_ℝ : ℝ) : ℂ) := by
  rw [contKernelCrossGramMatrix_ofReal_eq_inner_gradient
      (fun a b ↦ (hasGradientAt_gaussianKernel σ (x a) (x b)).differentiableAt),
    gradient_gaussianKernel, real_inner_smul_left, mul_assoc]

/-- Positive semidefiniteness of the linear kernel matrix. -/
theorem posSemidef_linearKernel {N : ℕ} :
    Matrix.PosSemidef (linearKernel : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ) := by
  refine TauCeti.posSemidef_iff_finite_sum.{0, 0, 0}.mpr ⟨fun a b ↦ by simp [real_inner_comm], ?_⟩
  intro ι _ v x
  simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.gram_apply,
    linearKernel_apply, Finset.mul_sum, mul_assoc] using
    (Matrix.posSemidef_gram ℝ v).dotProduct_mulVec_nonneg x

/-- `linearKernel` is a positive-semidefinite scalar kernel in the sense of `RKHS.IsPsdKernel`. -/
theorem isPsdKernel_linearKernel {N : ℕ} :
    RKHS.IsPsdKernel (linearKernel : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ) := by
  refine RKHS.isPsdKernel_iff.mpr ⟨fun x y ↦ ?_, fun T z ↦ ?_⟩
  · simp [real_inner_comm]
  · rw [RKHS.gramMatrix_def]
    have hsub : Matrix.of (fun i j : Fin T ↦ linearKernel (z i) (z j)) =
        Matrix.submatrix linearKernel z z := by ext i j; rfl
    exact hsub ▸ (posSemidef_linearKernel (N := N)).submatrix z

/-- Positive semidefiniteness of the natural-degree polynomial kernel matrix `(1 + ⟪x, y⟫) ^ d`. -/
theorem posSemidef_polyKernelNat {N : ℕ} (d : ℕ) :
    Matrix.PosSemidef (polyKernelNat d :
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ) := by
  have h1 : Matrix.PosSemidef (fun _ _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) :=
    TauCeti.posSemidef_const_one
  have hadd : Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin N) ↦ 1 + linearKernel x y) :=
    h1.add (posSemidef_linearKernel (N := N))
  induction d with
  | zero =>
    have h0 : (polyKernelNat 0 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ) =
        fun _ _ ↦ 1 := by ext a b; simp [polyKernelNat_apply]
    exact h0 ▸ TauCeti.posSemidef_const_one
  | succ n ih =>
    have heq : Matrix.hadamard (Matrix.of (polyKernelNat n :
          EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ))
          (Matrix.of fun x y : EuclideanSpace ℝ (Fin N) ↦ 1 + linearKernel x y) =
        polyKernelNat (n + 1) := by
      ext a b
      simp [linearKernel_apply, pow_succ]
    exact heq ▸ ih.hadamard hadd

/-- `polyKernelNat d` is a positive-semidefinite scalar kernel in the sense of
`RKHS.IsPsdKernel`. -/
theorem isPsdKernel_polyKernelNat {N : ℕ} (d : ℕ) :
    RKHS.IsPsdKernel (polyKernelNat d :
      EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ) := by
  refine RKHS.isPsdKernel_iff.mpr ⟨fun x y ↦ ?_, fun T z ↦ ?_⟩
  · simp [real_inner_comm]
  · rw [RKHS.gramMatrix_def]
    have hsub : Matrix.of (fun i j : Fin T ↦ polyKernelNat d (z i) (z j)) =
        Matrix.submatrix (polyKernelNat d) z z := by ext i j; rfl
    exact hsub ▸ (posSemidef_polyKernelNat (N := N) d).submatrix z

/-- **RKHS reproducing bridge for the isotropic Gaussian kernel (Section 2.2.1)**:
lifting `RKHS.gaussianKernel σ` via `RKHS.toOpKernel` gives a positive-semidefinite kernel on
`EuclideanSpace ℝ (Fin N)` whose canonical Hilbert space `RKHS.OfKernel` reproduces evaluation
and kernel inner products `⟪kerFun _ y 1, kerFun _ x 1⟫_ℝ = RKHS.gaussianKernel σ x y`. -/
theorem gaussianKernel_rkhs_reproducing {N : ℕ} (σ : ℝ) :
    let opK := RKHS.toOpKernel (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin N)) σ)
    opK.PosSemidef ∧
    ∀ [Fact opK.PosSemidef],
      (∀ (f : RKHS.OfKernel opK) (x : EuclideanSpace ℝ (Fin N)),
        ⟪f, RKHS.kerFun (RKHS.OfKernel opK) x 1⟫_ℝ = f x) ∧
      (∀ x y : EuclideanSpace ℝ (Fin N),
        RKHS.kerFun (RKHS.OfKernel opK) y 1 x = RKHS.gaussianKernel σ x y) ∧
      (∀ x y : EuclideanSpace ℝ (Fin N),
        ⟪RKHS.kerFun (RKHS.OfKernel opK) y 1, RKHS.kerFun (RKHS.OfKernel opK) x 1⟫_ℝ =
          RKHS.gaussianKernel σ x y) := by
  intro opK
  refine ⟨(RKHS.isPsdKernel_gaussianKernel (E := EuclideanSpace ℝ (Fin N)) σ).posSemidef_toOpKernel,
    fun {_} ↦ ⟨fun f x ↦ RKHS.inner_kerFun_one f x, fun x y ↦ RKHS.kerFun_one_apply y x,
      fun x y ↦ RKHS.inner_kerFun_one_kerFun_one x y⟩⟩

/-- **Mercer spectral expansion for the Gaussian kernel on compact state manifolds
(Sections 2.2.1 and 2.3.2)**: for any compact metric space `X` embedded continuously
into `EuclideanSpace ℝ (Fin N)` via `φ : C(X, EuclideanSpace ℝ (Fin N))` and finite open-positive
Borel measure `μ`, the pullback Gaussian kernel `K (x, y) = RKHS.gaussianKernel σ (φ x) (φ y)`
admits a nonnegative, antitone, summable Mercer eigenvalue sequence `lam` and continuous orthonormal
eigenfunctions expanding `K` both pointwise (`HasSum`) and uniformly (`TendstoUniformly`). -/
theorem gaussianKernel_mercer_expansion {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : MeasureTheory.Measure X}
    [MeasureTheory.IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {N : ℕ}
    (φ : C(X, EuclideanSpace ℝ (Fin N))) (σ : ℝ) :
    let K : C(X × X, ℝ) :=
      ⟨fun p ↦ RKHS.gaussianKernel σ (φ p.1) (φ p.2), by
        simp_rw [RKHS.gaussianKernel_def]
        exact Real.continuous_exp.comp (continuous_const.mul
          (((φ.continuous.comp continuous_fst).sub
            (φ.continuous.comp continuous_snd)).norm.pow 2))⟩
    ∃ (lam : ℕ → ℝ) (e : ℕ → C(X, ℝ)),
      (∀ k, 0 ≤ lam k) ∧ Antitone lam ∧ Summable lam ∧
      (∑' k, lam k = ∫ x, K (x, x) ∂μ) ∧
      (∀ k, lam k = 0 → e k = 0) ∧
      (∀ j k, j ≠ k → ∫ x, e j x * e k x ∂μ = 0) ∧
      (∀ k, 0 < lam k → ∫ x, (e k x) ^ 2 ∂μ = 1) ∧
      (∀ k x, ∫ y, K (x, y) * e k y ∂μ = lam k * e k x) ∧
      (∀ x y : X, HasSum (fun k ↦ lam k * e k x * e k y) (K (x, y))) ∧
      TendstoUniformly
        (fun n (p : X × X) ↦ ∑ k ∈ Finset.range n, lam k * e k p.1 * e k p.2) K
        Filter.atTop := by
  intro K
  refine MeasureTheory.exists_mercer_expansion (μ := μ) (K := K) fun n x ↦ ?_
  have hgram : Matrix.of (fun i j : Fin n ↦ K (x i, x j)) =
      RKHS.gramMatrix (RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin N)) σ) (φ ∘ x) := by
    ext i j; simp [K, RKHS.gramMatrix_apply]
  exact hgram ▸
    (RKHS.isPsdKernel_gaussianKernel (E := EuclideanSpace ℝ (Fin N)) σ).posSemidef_gramMatrix
      (φ ∘ x)

end Table1Kernels

/-! ### 3. Joint Intended-Domain Continuous-Time KDMD Witness -/

section Witness

/-- **Concrete intended-domain continuous-time KDMD witness** (Sections 2.2.2 and 4.1.2):
1. On `EuclideanSpace ℝ (Fin 2)` with the fixed-point ODE velocity field
   `xdot m = (-1 / 20 * x₀, -(x₁ - x₀²))` of `fixedPointFlow (-1 / 20) (-1)`, the Gaussian kernel
   `k = RKHS.gaussianKernel 2` is strictly positive definite (`gramMatrix k x` is `PosDef` on the
   distinct trajectory points `x`), reproduces in `RKHS.OfKernel (RKHS.toOpKernel k)`, and its
   continuous cross-Gram matrix satisfies the exact closed-form derivative formula from Table 1.
2. On the 3-feature dictionary `ψ = ![x₀, x₁, x₀²]` with rank-2 economy SVD
   `Ψ_x = Q_r * S_r * Z_rᴴ`, `contKernelCrossGramMatrix` equals `DΨ_{x, xdot} * Ψ_xᴴ`,
   `contKdmdK` evaluates to `![![-1, 0], ![4 / 5, -41 / 500]]`, and its eigenvalues `-1` and
   `-41 / 500` lift via `Z_r` to exact eigenvalues and eigenfunctions of `edmdContK`. -/
theorem continuous_kdmd_fixedPoint_witness :
    let Φ := fixedPointFlow (-1 / 20) (-1)
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![4 / 3, 0], WithLp.toLp 2 ![0, 3], WithLp.toLp 2 ![0, 4]]
    let xdot : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      fun m ↦ WithLp.toLp 2 ![(-1 / 20 : ℝ) * x m 0, (-1 : ℝ) * (x m 1 - x m 0 ^ 2)]
    let kG := RKHS.gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 2
    let ψ : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℂ :=
      ![fun z ↦ (z 0 : ℂ), fun z ↦ (z 1 : ℂ), fun z ↦ ((z 0 ^ 2 : ℝ) : ℂ)]
    let kF := fun y z ↦ ∑ l : Fin 3, ψ l y * star (ψ l z)
    let σ : Fin 2 → ℝ := ![5, 20 / 9]
    let S_r : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun i ↦ (σ i : ℂ))
    let Q_r : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![0, 1], ![3 / 5, 0], ![4 / 5, 0]]
    let Z_r : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of ![![0, 3 / 5], ![1, 0], ![0, 4 / 5]]
    let opK := RKHS.toOpKernel kG
    Function.Injective x ∧
    (RKHS.gramMatrix kG x).PosDef ∧
    opK.PosSemidef ∧
    (∀ i j : Fin 3, contKernelCrossGramMatrix (fun y z ↦ (kG y z : ℂ)) x xdot i j =
      (((-1 / 2 : ℝ) * kG (x i) (x j) * ⟪x i - x j, xdot i⟫_ℝ : ℝ) : ℂ)) ∧
    (∀ m : Fin 3, HasDerivWithinAt (fun t : ℝ ↦ Φ t (x m)) (xdot m) (Set.Ici (0 : ℝ)) 0) ∧
    (∀ i, 0 < σ i) ∧ Q_rᴴ * Q_r = 1 ∧ Z_rᴴ * Z_r = 1 ∧
    snapshotFeatureMatrix ψ x = Q_r * S_r * Z_rᴴ ∧ (snapshotFeatureMatrix ψ x).rank = 2 ∧
    contFeatureDerivMatrix ψ x xdot * (snapshotFeatureMatrix ψ x)ᴴ =
      contKernelCrossGramMatrix kF x xdot ∧
    contKdmdK S_r Q_r (contKernelCrossGramMatrix kF x xdot) =
      Matrix.of ![![-1, 0], ![4 / 5, -41 / 500]] ∧
    edmdContK ψ x xdot *ᵥ (Z_r *ᵥ ![459, -400]) = (-1 : ℂ) • (Z_r *ᵥ ![459, -400]) ∧
    edmdContK ψ x xdot *ᵥ (Z_r *ᵥ ![0, 1]) = (-41 / 500 : ℂ) • (Z_r *ᵥ ![0, 1]) ∧
    kdmdEigenfun kF x Q_r S_r ![459, -400] = edmdEigenfun ψ (Z_r *ᵥ ![459, -400]) ∧
    kdmdEigenfun kF x Q_r S_r ![0, 1] = edmdEigenfun ψ (Z_r *ᵥ ![0, 1]) := by
  intro Φ x xdot kG ψ kF σ S_r Q_r Z_r opK
  have hx_inj : Function.Injective x := fun a b hab ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp hab) 0
    have h1 := congrFun (congrArg WithLp.ofLp hab) 1
    fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [x] at h0; done) | norm_num [x] at h1
  have hposDef : (RKHS.gramMatrix kG x).PosDef :=
    (RKHS.isStrictPdKernel_gaussianKernel (E := EuclideanSpace ℝ (Fin 2))
      (by norm_num)).posDef_gramMatrix hx_inj
  have hopK : opK.PosSemidef :=
    (RKHS.isPsdKernel_gaussianKernel (E := EuclideanSpace ℝ (Fin 2)) 2).posSemidef_toOpKernel
  have hcrossG : ∀ i j : Fin 3,
      contKernelCrossGramMatrix (fun y z ↦ (kG y z : ℂ)) x xdot i j =
        (((-1 / 2 : ℝ) * kG (x i) (x j) * ⟪x i - x j, xdot i⟫_ℝ : ℝ) : ℂ) := fun i j ↦ by
    rw [contKernelCrossGramMatrix_gaussianKernel_apply]
    norm_num [kG]
  have hne : (-1 : ℝ) ≠ 2 * (-1 / 20 : ℝ) := by norm_num
  have hsf := isSemiflow_fixedPointFlow hne
  have hflow : ∀ m : Fin 3, HasDerivWithinAt (fun t : ℝ ↦ Φ t (x m)) (xdot m) (Set.Ici (0 : ℝ)) 0 :=
    fun m ↦ by
      have hsf0 : Φ 0 (x m) = x m := hsf.map_zero (x m)
      have h0' : HasFDerivAt (fun t : ℝ ↦ Φ t (x m) 0)
          (ContinuousLinearMap.toSpanSingleton ℝ ((-1 / 20 : ℝ) * x m 0)) 0 := by
        have h0 := (hasDerivAt_fixedPointFlow_zero (-1 / 20) (-1) (x m) 0).hasFDerivAt
        rwa [congrFun (congrArg WithLp.ofLp hsf0) 0] at h0
      have h1' : HasFDerivAt (fun t : ℝ ↦ Φ t (x m) 1)
          (ContinuousLinearMap.toSpanSingleton ℝ ((-1 : ℝ) * (x m 1 - x m 0 ^ 2))) 0 := by
        have h1 := (hasDerivAt_fixedPointFlow_one hne (x m) 0).hasFDerivAt
        rwa [congrFun (congrArg WithLp.ofLp hsf0) 0,
          congrFun (congrArg WithLp.ofLp hsf0) 1] at h1
      have hpi : HasFDerivAt (fun t : ℝ ↦ fun i : Fin 2 ↦ Φ t (x m) i)
          (ContinuousLinearMap.pi fun i : Fin 2 ↦
            ContinuousLinearMap.toSpanSingleton ℝ (xdot m i)) 0 := by
        rw [hasFDerivAt_pi]; intro i; fin_cases i <;> assumption
      refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp 0
        hpi).hasDerivAt.hasDerivWithinAt.congr_deriv ?_
      ext i; fin_cases i <;> simp [xdot]
  have hσ_pos : ∀ i, 0 < σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  have hQ_orth : Q_rᴴ * Q_r = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q_r, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, map_div₀, map_ofNat]
  have hZ_orth : Z_rᴴ * Z_r = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Z_r, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, map_div₀, map_ofNat]
  have hΨ : snapshotFeatureMatrix ψ x = Q_r * S_r * Z_rᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ψ, x, Q_r, S_r, σ, Z_r, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        map_div₀, map_ofNat] <;> norm_num
  have hdiff : ∀ l m, DifferentiableAt ℝ (ψ l) (x m) := fun l m ↦ by
    have hc0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (x m) :=
      (PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
    have hc1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (x m) :=
      (PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
    fin_cases l
    · exact Complex.ofRealCLM.differentiableAt.comp (x m) hc0
    · exact Complex.ofRealCLM.differentiableAt.comp (x m) hc1
    · exact Complex.ofRealCLM.differentiableAt.comp (x m) (hc0.pow 2)
  have hcrossF : contFeatureDerivMatrix ψ x xdot * (snapshotFeatureMatrix ψ x)ᴴ =
      contKernelCrossGramMatrix kF x xdot :=
    contFeatureDerivMatrix_mul_conjTranspose_eq (fun _ _ ↦ rfl) hdiff
  have hfderiv_ψ : ∀ l m,
      fderiv ℝ (ψ l) (x m) (xdot m) =
        (![(((-1 / 20 : ℝ) * x m 0 : ℝ) : ℂ),
           (((-1 : ℝ) * (x m 1 - x m 0 ^ 2) : ℝ) : ℂ),
           (((2 * x m 0 * ((-1 / 20 : ℝ) * x m 0) : ℝ)) : ℂ)] l) := fun l m ↦ by
    have hc0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
        (PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (x m) :=
      (PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    have hc1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
        (PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (x m) :=
      (PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
    fin_cases l
    · have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 : ℂ))
          (Complex.ofRealCLM.comp (PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 0)) (x m) :=
        Complex.ofRealCLM.hasFDerivAt.comp (x m) hc0
      change fderiv ℝ (fun z ↦ (z 0 : ℂ)) (x m) (xdot m) = _
      rw [h0.fderiv]; simp [xdot]
    · have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1 : ℂ))
          (Complex.ofRealCLM.comp (PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 1)) (x m) :=
        Complex.ofRealCLM.hasFDerivAt.comp (x m) hc1
      change fderiv ℝ (fun z ↦ (z 1 : ℂ)) (x m) (xdot m) = _
      rw [h1.fderiv]; simp [xdot]
    · have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ((z 0 ^ 2 : ℝ) : ℂ))
          (Complex.ofRealCLM.comp ((2 • (x m).ofLp 0 ^ (2 - 1)) •
            (PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 0))) (x m) :=
        Complex.ofRealCLM.hasFDerivAt.comp (x m) (hc0.pow 2)
      change fderiv ℝ (fun z ↦ ((z 0 ^ 2 : ℝ) : ℂ)) (x m) (xdot m) = _
      rw [h2.fderiv]
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_apply, nsmul_eq_mul,
        smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, PiLp.proj_apply, xdot,
        Matrix.cons_val_zero]
      push_cast; ring
  have hKval : contKdmdK S_r Q_r (contKernelCrossGramMatrix kF x xdot) =
      Matrix.of ![![-1, 0], ![4 / 5, -41 / 500]] := by
    rw [← hcrossF, contKdmdK_eq_reduced hσ_pos hQ_orth hΨ, diagonal_pinv_eq hσ_pos]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [contFeatureDerivMatrix_apply, hfderiv_ψ, x, Q_r, Z_r, σ, Matrix.of_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
        Fin.sum_univ_three] <;> norm_num
  have heig0 : contKdmdK S_r Q_r (contFeatureDerivMatrix ψ x xdot * (snapshotFeatureMatrix ψ x)ᴴ) *ᵥ
      ![459, -400] = (-1 : ℂ) • ![459, -400] := by
    rw [hcrossF, hKval]; ext i; fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have heig1 : contKdmdK S_r Q_r (contFeatureDerivMatrix ψ x xdot * (snapshotFeatureMatrix ψ x)ᴴ) *ᵥ
      ![0, 1] = (-41 / 500 : ℂ) • ![0, 1] := by
    rw [hcrossF, hKval]; ext i; fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨hx_inj, hposDef, hopK, hcrossG, hflow, hσ_pos, hQ_orth, hZ_orth, hΨ,
    svd_rank_eq hσ_pos hQ_orth hZ_orth hΨ, hcrossF, hKval,
    (edmdContK_eigenvector_of_contKdmdK_eigenvector hσ_pos hQ_orth hZ_orth hΨ heig0
      (fun h ↦ by simpa using congrFun h 0)).2,
    (edmdContK_eigenvector_of_contKdmdK_eigenvector hσ_pos hQ_orth hZ_orth hΨ heig1
      (fun h ↦ by simpa using congrFun h 1)).2,
    contKdmdEigenfun_eq_edmdEigenfun (fun _ _ ↦ rfl) hσ_pos hQ_orth hΨ ![459, -400],
    contKdmdEigenfun_eq_edmdEigenfun (fun _ _ ↦ rfl) hσ_pos hQ_orth hΨ ![0, 1]⟩

end Witness

end Papers.arxiv_2002_10637
