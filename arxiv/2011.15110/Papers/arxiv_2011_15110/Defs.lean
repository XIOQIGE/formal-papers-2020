module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas O'Leary-Roseberry, Umberto Villa,
   Peng Chen, and Omar Ghattas, "Derivative-Informed Projected Neural Networks for High-Dimensional
   Parametric Maps Governed by PDEs", arXiv:2011.15110 (v1), https://arxiv.org/abs/2011.15110.
   Original paper copyright (c) 2020 Thomas O'Leary-Roseberry, Umberto Villa, Peng Chen, and Omar
   Ghattas, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.ModelReduction.GaussianSubspace
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2011_15110.AdjointJacobian

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Core Definitions for Input-Output Projected Ridge Surrogates

Shared definitions and foundational operator identities for Section 1 and Section 2 of
O'Leary-Roseberry, Villa, Chen, and Ghattas (`arXiv:2011.15110v1`) under standard Lean axioms:
expected $L^2(\nu)$ surrogate error, input-output projected ridge function surrogates and the
three-stage encoder-ridge-decoder decomposition, truncated spectral basis prefixes and
Karhunen-Loève projectors, averaged Gauss-Newton Hessians, generalized active-subspace eigenbases
and covariance-orthogonal projectors, Gaussian conditional-expectation ridge functions, and output
Proper Orthogonal Decomposition (POD) correlation matrices.

## Main declarations

- `Papers.arxiv_2011_15110.expectedL2ErrorSq`: expected squared Euclidean error
  $\mathbb{E}_\nu[\lVert q - f \rVert^2]$.
- `Papers.arxiv_2011_15110.inputEncoder`, `Papers.arxiv_2011_15110.outputDecoder`,
  `Papers.arxiv_2011_15110.projectedRidgeSurrogate`,
  `Papers.arxiv_2011_15110.precondProjectedRidgeSurrogate`: input-output projected ridge
  surrogates $f(m) = \Phi_{r_Q} f_r(V_{r_M}^{\mathsf{T}} m) + b_Q$ and covariance-preconditioned
  counterparts.
- `Papers.arxiv_2011_15110.basisPrefix`,
  `Papers.arxiv_2011_15110.IsOrderedOrthonormalEigenbasis`,
  `Papers.arxiv_2011_15110.kleProjector`: ordered orthonormal eigenbases, rank-$r$ column
  prefixes, and Karhunen-Loève projectors.
- `Papers.arxiv_2011_15110.gaussNewtonHessian`,
  `Papers.arxiv_2011_15110.IsActiveSubspaceEigenbasis`,
  `Papers.arxiv_2011_15110.activeSubspaceProjector`,
  `Papers.arxiv_2011_15110.condExpRidge`: averaged Gauss-Newton Hessian
  $H_{\mathrm{GN}} = \mathbb{E}_\nu[\nabla q^{\mathsf{T}} \nabla q]$, generalized active-subspace
  eigenvalue problem $H_{\mathrm{GN}} v_i = \lambda_i C^{-1} v_i$, oblique projector
  $P_r = V_r V_r^{\mathsf{T}} C^{-1}$, and conditional-expectation ridge map.
- `Papers.arxiv_2011_15110.outputCorrelationMatrix`: output second-moment POD operator
  $\mathbb{E}_\nu[q q^{\mathsf{T}}]$.

## Source correspondence

- Section 1, Eq. (`\label{expected_error_bound}`, `dim_reduced_nn.tex`, lines 175–178):
  `expectedL2ErrorSq`.
- Section 2, Eq. (`\label{input_output_ridge_function}`, lines 366–369) and Figure 1
  (`\label{ridge_schematic}`, lines 502–513): `inputEncoder`, `outputDecoder`,
  `projectedRidgeSurrogate`, `projectedRidgeSurrogate_eq_stages`,
  `precondProjectedRidgeSurrogate`.
- Section 2.1 (`dim_reduced_nn.tex`, lines 387–422):
  - KLE eigenbasis & projector (lines 387–391): `basisPrefix`, `IsOrderedOrthonormalEigenbasis`,
    `exists_isOrderedOrthonormalEigenbasis`, `kleProjector`,
    `isCovOrthogonalProj_kleProjector_basisPrefix`.
  - Eq. (`\label{averaged_gn_hess}`, lines 398–400): `gaussNewtonHessian`,
    `dotProduct_gaussNewtonHessian_mulVec`, `posSemidef_gaussNewtonHessian`.
  - Eq. (`\label{generalized_EVP_AS}`, lines 404–406): `IsActiveSubspaceEigenbasis`,
    `exists_isActiveSubspaceEigenbasis`.
  - Eq. (`\label{as_projector_definition}`, lines 412–414): `activeSubspaceProjector`,
    `IsActiveSubspaceEigenbasis.isCovOrthogonalProj_activeSubspaceProjector`,
    `IsActiveSubspaceEigenbasis.activeSubspaceProjector_mul_col`.
  - Eq. (`\label{q_conditional_expectation}`, lines 420–422): `condExpRidge`.
- Section 2.2 (`dim_reduced_nn.tex`, lines 476–480): `outputCorrelationMatrix`,
  `dotProduct_outputCorrelationMatrix_mulVec`, `posSemidef_outputCorrelationMatrix`,
  `trace_outputCorrelationMatrix`.

## Formalization Notes

None in this module (discrepancies in Eq. (2.3) and Appendix A.2 are documented in
`InputOutputBounds.lean`, `AdjointJacobian.lean`, and `README.md#formalization-notes`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2011_15110

/-! ### 1. Expected $L^2(\nu)$ Error and Input-Output Projected Ridge Surrogates -/

/-- Expected squared Euclidean approximation error $\int \lVert q(m) - f(m) \rVert_2^2 \, d\nu(m)$
between a parameter-to-output map $q$ and a surrogate $f$ under $\nu$. -/
noncomputable def expectedL2ErrorSq {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) : ℝ :=
  ∫ m, ‖q m - f m‖ ^ 2 ∂ν

lemma expectedL2ErrorSq_def {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    expectedL2ErrorSq ν q f = ∫ m, ‖q m - f m‖ ^ 2 ∂ν := by rfl

@[simp, grind =] lemma expectedL2ErrorSq_self {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    expectedL2ErrorSq ν q q = 0 := by
  simp [expectedL2ErrorSq_def]

lemma expectedL2ErrorSq_nonneg {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    0 ≤ expectedL2ErrorSq ν q f :=
  integral_nonneg fun _ ↦ sq_nonneg _

lemma expectedL2ErrorSq_comm {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q f : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    expectedL2ErrorSq ν q f = expectedL2ErrorSq ν f q := by
  simp_rw [expectedL2ErrorSq_def, norm_sub_rev]

/-- Linear input-projection stage $m \mapsto V_{r_M}^{\mathsf{T}} m$ mapping $\mathbb{R}^{d_M}$ to
the reduced latent input space $\mathbb{R}^{r_M}$. -/
noncomputable def inputEncoder {d_M r_M : ℕ} (V_r : Matrix (Fin d_M) (Fin r_M) ℝ) :
    EuclideanSpace ℝ (Fin d_M) →L[ℝ] EuclideanSpace ℝ (Fin r_M) :=
  V_rᵀ.toEuclideanLin.toContinuousLinearMap

lemma inputEncoder_def {d_M r_M : ℕ} (V_r : Matrix (Fin d_M) (Fin r_M) ℝ) :
    inputEncoder V_r = V_rᵀ.toEuclideanLin.toContinuousLinearMap := by rfl

@[simp, grind =] lemma inputEncoder_apply {d_M r_M : ℕ} (V_r : Matrix (Fin d_M) (Fin r_M) ℝ)
    (m : EuclideanSpace ℝ (Fin d_M)) :
    inputEncoder V_r m = V_rᵀ.toEuclideanLin m := by rfl

/-- Affine output-lifting stage $z \mapsto \Phi_{r_Q} z + b_Q$ mapping the reduced latent output
space $\mathbb{R}^{r_Q}$ to $\mathbb{R}^{d_Q}$. -/
noncomputable def outputDecoder {r_Q d_Q : ℕ} (Φ_r : Matrix (Fin d_Q) (Fin r_Q) ℝ)
    (b_Q : EuclideanSpace ℝ (Fin d_Q)) (z : EuclideanSpace ℝ (Fin r_Q)) :
    EuclideanSpace ℝ (Fin d_Q) :=
  Φ_r.toEuclideanLin z + b_Q

lemma outputDecoder_def {r_Q d_Q : ℕ} (Φ_r : Matrix (Fin d_Q) (Fin r_Q) ℝ)
    (b_Q : EuclideanSpace ℝ (Fin d_Q)) :
    outputDecoder Φ_r b_Q = fun z ↦ Φ_r.toEuclideanLin z + b_Q := by rfl

@[simp, grind =] lemma outputDecoder_apply {r_Q d_Q : ℕ} (Φ_r : Matrix (Fin d_Q) (Fin r_Q) ℝ)
    (b_Q : EuclideanSpace ℝ (Fin d_Q)) (z : EuclideanSpace ℝ (Fin r_Q)) :
    outputDecoder Φ_r b_Q z = Φ_r.toEuclideanLin z + b_Q := by rfl

/-- Input-output projected ridge function surrogate
$f(m) = \Phi_{r_Q} f_r(V_{r_M}^{\mathsf{T}} m) + b_Q$ with input basis $V_{r_M}$, output basis
$\Phi_{r_Q}$, output shift $b_Q$, and low-dimensional core map
$f_r : \mathbb{R}^{r_M} \to \mathbb{R}^{r_Q}$. -/
noncomputable def projectedRidgeSurrogate {d_M r_M r_Q d_Q : ℕ}
    (V_r : Matrix (Fin d_M) (Fin r_M) ℝ) (Φ_r : Matrix (Fin d_Q) (Fin r_Q) ℝ)
    (b_Q : EuclideanSpace ℝ (Fin d_Q))
    (f_r : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) : EuclideanSpace ℝ (Fin d_Q) :=
  Φ_r.toEuclideanLin (f_r (V_rᵀ.toEuclideanLin m)) + b_Q

lemma projectedRidgeSurrogate_def {d_M r_M r_Q d_Q : ℕ}
    (V_r : Matrix (Fin d_M) (Fin r_M) ℝ) (Φ_r : Matrix (Fin d_Q) (Fin r_Q) ℝ)
    (b_Q : EuclideanSpace ℝ (Fin d_Q))
    (f_r : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q)) :
    projectedRidgeSurrogate V_r Φ_r b_Q f_r =
      fun m ↦ Φ_r.toEuclideanLin (f_r (V_rᵀ.toEuclideanLin m)) + b_Q := by rfl

@[simp, grind =] lemma projectedRidgeSurrogate_apply {d_M r_M r_Q d_Q : ℕ}
    (V_r : Matrix (Fin d_M) (Fin r_M) ℝ) (Φ_r : Matrix (Fin d_Q) (Fin r_Q) ℝ)
    (b_Q : EuclideanSpace ℝ (Fin d_Q))
    (f_r : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    projectedRidgeSurrogate V_r Φ_r b_Q f_r m =
      Φ_r.toEuclideanLin (f_r (V_rᵀ.toEuclideanLin m)) + b_Q := by rfl

/-- Three-stage factorization of `projectedRidgeSurrogate` as
$(\mathbb{R}^{d_M} \to \mathbb{R}^{r_M}) \to (\mathbb{R}^{r_M} \to \mathbb{R}^{r_Q}) \to
(\mathbb{R}^{r_Q} \to \mathbb{R}^{d_Q})$. -/
theorem projectedRidgeSurrogate_eq_stages {d_M r_M r_Q d_Q : ℕ}
    (V_r : Matrix (Fin d_M) (Fin r_M) ℝ) (Φ_r : Matrix (Fin d_Q) (Fin r_Q) ℝ)
    (b_Q : EuclideanSpace ℝ (Fin d_Q))
    (f_r : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q)) :
    projectedRidgeSurrogate V_r Φ_r b_Q f_r =
      outputDecoder Φ_r b_Q ∘ f_r ∘ inputEncoder V_r := by
  funext m; rfl

/-- Covariance-preconditioned input-output projected ridge surrogate
$m \mapsto \Phi_{r_Q} f_r(V_{r_M}^{\mathsf{T}} C^{-1} m) + b_Q$, factoring through the oblique
active-subspace coordinates $V_{r_M}^{\mathsf{T}} C^{-1} m$. -/
noncomputable def precondProjectedRidgeSurrogate {d_M r_M r_Q d_Q : ℕ}
    (C : Matrix (Fin d_M) (Fin d_M) ℝ) (V_r : Matrix (Fin d_M) (Fin r_M) ℝ)
    (Φ_r : Matrix (Fin d_Q) (Fin r_Q) ℝ) (b_Q : EuclideanSpace ℝ (Fin d_Q))
    (f_r : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) : EuclideanSpace ℝ (Fin d_Q) :=
  Φ_r.toEuclideanLin (f_r ((V_rᵀ * C⁻¹).toEuclideanLin m)) + b_Q

lemma precondProjectedRidgeSurrogate_def {d_M r_M r_Q d_Q : ℕ}
    (C : Matrix (Fin d_M) (Fin d_M) ℝ) (V_r : Matrix (Fin d_M) (Fin r_M) ℝ)
    (Φ_r : Matrix (Fin d_Q) (Fin r_Q) ℝ) (b_Q : EuclideanSpace ℝ (Fin d_Q))
    (f_r : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q)) :
    precondProjectedRidgeSurrogate C V_r Φ_r b_Q f_r =
      fun m ↦ Φ_r.toEuclideanLin (f_r ((V_rᵀ * C⁻¹).toEuclideanLin m)) + b_Q := by rfl

@[simp, grind =] lemma precondProjectedRidgeSurrogate_apply {d_M r_M r_Q d_Q : ℕ}
    (C : Matrix (Fin d_M) (Fin d_M) ℝ) (V_r : Matrix (Fin d_M) (Fin r_M) ℝ)
    (Φ_r : Matrix (Fin d_Q) (Fin r_Q) ℝ) (b_Q : EuclideanSpace ℝ (Fin d_Q))
    (f_r : EuclideanSpace ℝ (Fin r_M) → EuclideanSpace ℝ (Fin r_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    precondProjectedRidgeSurrogate C V_r Φ_r b_Q f_r m =
      Φ_r.toEuclideanLin (f_r ((V_rᵀ * C⁻¹).toEuclideanLin m)) + b_Q := by rfl

/-! ### 2. Spectral Basis Prefixes, Orthonormal Eigenbases, and KLE Projectors -/

/-- The $d \times r$ tall matrix formed by the leading $r$ columns ($r \le d$) of $U$. -/
def basisPrefix {d r : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (hr : r ≤ d) :
    Matrix (Fin d) (Fin r) ℝ :=
  U.submatrix id (Fin.castLE hr)

lemma basisPrefix_def {d r : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (hr : r ≤ d) :
    basisPrefix U hr = U.submatrix id (Fin.castLE hr) := by rfl

@[simp, grind =] lemma basisPrefix_apply {d r : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (hr : r ≤ d)
    (i : Fin d) (j : Fin r) :
    basisPrefix U hr i j = U i (Fin.castLE hr j) := by rfl

/-- If $U$ has orthonormal columns ($U^{\mathsf{T}} U = I_d$), then so does its $r$-column prefix
`basisPrefix U hr`. -/
theorem transpose_basisPrefix_mul_self {d r : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : Uᵀ * U = 1) (hr : r ≤ d) :
    (basisPrefix U hr)ᵀ * basisPrefix U hr = 1 := by
  ext i j
  have hij := congr_fun (congr_fun hU (Fin.castLE hr i)) (Fin.castLE hr j)
  simpa [basisPrefix_def, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using hij

/-- Outer-product identity expressing `basisPrefix U hr * (basisPrefix U hr)ᵀ` as
$U \mathrm{diag}(\mathbf{1}_{i < r}) U^{\mathsf{T}}$. -/
theorem basisPrefix_mul_transpose_eq_mul_diagonal {d r : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (hr : r ≤ d) :
    basisPrefix U hr * (basisPrefix U hr)ᵀ =
      U * Matrix.diagonal (fun i : Fin d ↦ if i.1 < r then (1 : ℝ) else 0) * Uᵀ := by
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [basisPrefix_apply, Matrix.transpose_apply, Matrix.mul_diagonal]
  have hrhs : (∑ i : Fin d, (U a i * if i.1 < r then (1 : ℝ) else 0) * U b i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < r), U a i * U b i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hrhs]
  exact Finset.sum_bij (fun j _ ↦ Fin.castLE hr j)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_inj.mp h)
    (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Predicate stating that $U \in \mathbb{R}^{d \times d}$ is an orthonormal eigenbasis of $A$
with nonincreasing eigenvalues $\lambda_0 \ge \lambda_1 \ge \dots \ge \lambda_{d-1}$. -/
def IsOrderedOrthonormalEigenbasis {d : ℕ} (A U : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) : Prop :=
  Uᵀ * U = 1 ∧ Antitone lam ∧ A * U = U * Matrix.diagonal lam

lemma isOrderedOrthonormalEigenbasis_def {d : ℕ} (A U : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) :
    IsOrderedOrthonormalEigenbasis A U lam =
      (Uᵀ * U = 1 ∧ Antitone lam ∧ A * U = U * Matrix.diagonal lam) := by rfl

@[simp, grind =] lemma isOrderedOrthonormalEigenbasis_iff {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ} :
    IsOrderedOrthonormalEigenbasis A U lam ↔
      Uᵀ * U = 1 ∧ Antitone lam ∧ A * U = U * Matrix.diagonal lam := by rfl

/-- Right-orthogonality $U U^{\mathsf{T}} = I_d$ for an ordered orthonormal eigenbasis. -/
theorem IsOrderedOrthonormalEigenbasis.mul_transpose_self {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (h : IsOrderedOrthonormalEigenbasis A U lam) : U * Uᵀ = 1 :=
  mul_eq_one_comm.mp h.1

/-- Spectral factorization $A = U \mathrm{diag}(\lambda) U^{\mathsf{T}}$. -/
theorem IsOrderedOrthonormalEigenbasis.spectral_decomp {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (h : IsOrderedOrthonormalEigenbasis A U lam) :
    U * Matrix.diagonal lam * Uᵀ = A := by
  rw [← h.2.2, Matrix.mul_assoc, h.mul_transpose_self, Matrix.mul_one]

/-- Columnwise eigenvector equation $A u_i = \lambda_i u_i$. -/
theorem IsOrderedOrthonormalEigenbasis.mulVec_col {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (h : IsOrderedOrthonormalEigenbasis A U lam) (i : Fin d) :
    A *ᵥ U.col i = lam i • U.col i := by
  ext k
  have hk := congr_fun (congr_fun h.2.2 k) i
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at hk
  simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm] using hk

/-- Every eigenvalue in an ordered orthonormal eigenbasis of a positive-semidefinite matrix is
nonnegative. -/
theorem IsOrderedOrthonormalEigenbasis.eigenvalues_nonneg_of_posSemidef {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (h : IsOrderedOrthonormalEigenbasis A U lam) (hA : A.PosSemidef) (i : Fin d) :
    0 ≤ lam i := by
  have hcol := h.mulVec_col i
  have hunit : dotProduct (U.col i) (U.col i) = 1 := by
    have hii := congr_fun (congr_fun h.1 i) i
    simpa [Matrix.mul_apply, dotProduct, Matrix.col_apply] using hii
  have hnn : 0 ≤ dotProduct (star (U.col i)) (A *ᵥ U.col i) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (U.col i)
  simpa [star_trivial, hcol, dotProduct_smul, hunit] using hnn

/-- Every real Hermitian (symmetric) matrix $A \in \mathbb{R}^{d \times d}$ admits an ordered
orthonormal eigenbasis with eigenvalues `(finCongr (Fintype.card_fin d)).symm ↦ hA.eigenvalues₀`. -/
theorem exists_isOrderedOrthonormalEigenbasis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin d) (Fin d) ℝ,
      IsOrderedOrthonormalEigenbasis A U
        (fun i : Fin d ↦ hA.eigenvalues₀ ((finCongr (Fintype.card_fin d)).symm i)) := by
  let U₀ : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let σ : Fin d ≃ Fin d :=
    (finCongr (Fintype.card_fin d)).symm.trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))
  have hstar_U₀ : star U₀ = U₀ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hU₀_orth : U₀ᵀ * U₀ = 1 := by
    have hu : star U₀ * U₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
    rwa [hstar_U₀] at hu
  have hU₀_orth_r : U₀ * U₀ᵀ = 1 := mul_eq_one_comm.mp hU₀_orth
  have hdiag₀ : U₀ᵀ * A * U₀ = Matrix.diagonal hA.eigenvalues := by
    have hd : star U₀ * A * U₀ = Matrix.diagonal hA.eigenvalues := by
      simpa [U₀] using hA.conjStarAlgAut_star_eigenvectorUnitary
    rwa [hstar_U₀] at hd
  have hAU₀ : A * U₀ = U₀ * Matrix.diagonal hA.eigenvalues := by
    calc
      A * U₀ = (U₀ * U₀ᵀ) * (A * U₀) := by rw [hU₀_orth_r, Matrix.one_mul]
      _ = U₀ * (U₀ᵀ * A * U₀) := by simp only [Matrix.mul_assoc]
      _ = U₀ * Matrix.diagonal hA.eigenvalues := by rw [hdiag₀]
  refine ⟨U₀.submatrix id σ, ?_, ?_, ?_⟩
  · ext i j
    have hij := congr_fun (congr_fun hU₀_orth (σ i)) (σ j)
    simpa [Matrix.mul_apply, Matrix.one_apply, σ.injective.eq_iff] using hij
  · intro i j hij
    exact hA.eigenvalues₀_antitone hij
  · ext k i
    have hki := congr_fun (congr_fun hAU₀ k) (σ i)
    rw [Matrix.mul_apply, Matrix.mul_diagonal] at hki
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
    rw [hki]
    congr 1
    simp [σ, hA.eigenvalues_apply_equivOfCardEq]

/-- Karhunen-Loève orthogonal projector $\Psi_r \Psi_r^{\mathsf{T}} \in \mathbb{R}^{d_M \times d_M}$
associated with a reduced basis matrix $\Psi_r \in \mathbb{R}^{d_M \times r}$. -/
def kleProjector {d_M r : ℕ} (Ψ_r : Matrix (Fin d_M) (Fin r) ℝ) :
    Matrix (Fin d_M) (Fin d_M) ℝ :=
  Ψ_r * Ψ_rᵀ

lemma kleProjector_def {d_M r : ℕ} (Ψ_r : Matrix (Fin d_M) (Fin r) ℝ) :
    kleProjector Ψ_r = Ψ_r * Ψ_rᵀ := by rfl

/-- Identification of `kleProjector` with the Euclidean weighted projector
`Matrix.qOrthProj 1 Ψ_r`. -/
theorem kleProjector_eq_qOrthProj {d_M r : ℕ} (Ψ_r : Matrix (Fin d_M) (Fin r) ℝ) :
    kleProjector Ψ_r = (1 : Matrix (Fin d_M) (Fin d_M) ℝ).qOrthProj Ψ_r := by
  simp [kleProjector_def, Matrix.qOrthProj_def]

theorem isSymm_kleProjector {d_M r : ℕ} (Ψ_r : Matrix (Fin d_M) (Fin r) ℝ) :
    (kleProjector Ψ_r).IsSymm := by
  simp [Matrix.IsSymm, kleProjector_def, Matrix.transpose_mul]

theorem kleProjector_mul_self {d_M r : ℕ} {Ψ_r : Matrix (Fin d_M) (Fin r) ℝ}
    (hΨ : Ψ_rᵀ * Ψ_r = 1) :
    kleProjector Ψ_r * kleProjector Ψ_r = kleProjector Ψ_r := by
  calc
    (Ψ_r * Ψ_rᵀ) * (Ψ_r * Ψ_rᵀ) = Ψ_r * (Ψ_rᵀ * Ψ_r) * Ψ_rᵀ := by simp only [Matrix.mul_assoc]
    _ = Ψ_r * Ψ_rᵀ := by rw [hΨ, Matrix.mul_one]

/-- The rank-$r$ KLE projector onto the leading $r$ eigenvectors of a symmetric covariance matrix
$C$ is $C$-orthogonal (`ActiveSubspace.IsCovOrthogonalProj`). -/
theorem isCovOrthogonalProj_kleProjector_basisPrefix {d_M r : ℕ}
    {C Ψ : Matrix (Fin d_M) (Fin d_M) ℝ} {c : Fin d_M → ℝ}
    (hΨ : IsOrderedOrthonormalEigenbasis C Ψ c) (hr : r ≤ d_M) :
    ActiveSubspace.IsCovOrthogonalProj C (kleProjector (basisPrefix Ψ hr)) := by
  rw [ActiveSubspace.isCovOrthogonalProj_iff]
  refine ⟨kleProjector_mul_self (transpose_basisPrefix_mul_self hΨ.1 hr), ?_⟩
  let D_r : Matrix (Fin d_M) (Fin d_M) ℝ :=
    Matrix.diagonal fun i : Fin d_M ↦ if i.1 < r then (1 : ℝ) else 0
  have hP : kleProjector (basisPrefix Ψ hr) = Ψ * D_r * Ψᵀ := by
    rw [kleProjector_def, basisPrefix_mul_transpose_eq_mul_diagonal]
  have hPT : (kleProjector (basisPrefix Ψ hr))ᵀ = kleProjector (basisPrefix Ψ hr) :=
    (isSymm_kleProjector _).eq
  rw [hPT, hP, ← hΨ.spectral_decomp]
  have hcomm : D_r * Matrix.diagonal c = Matrix.diagonal c * D_r := by
    simp only [D_r, Matrix.diagonal_mul_diagonal, mul_comm]
  calc
    (Ψ * D_r * Ψᵀ) * (Ψ * Matrix.diagonal c * Ψᵀ)
      = Ψ * D_r * (Ψᵀ * Ψ) * Matrix.diagonal c * Ψᵀ := by simp only [Matrix.mul_assoc]
    _ = Ψ * (D_r * Matrix.diagonal c) * Ψᵀ := by
        rw [hΨ.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Ψ * (Matrix.diagonal c * D_r) * Ψᵀ := by rw [hcomm]
    _ = Ψ * Matrix.diagonal c * (Ψᵀ * Ψ) * D_r * Ψᵀ := by
        rw [hΨ.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Ψ * Matrix.diagonal c * Ψᵀ) * (Ψ * D_r * Ψᵀ) := by simp only [Matrix.mul_assoc]

/-! ### 3. Averaged Gauss-Newton Hessian, Active Subspace EVP, and Output POD Correlation -/

/-- Averaged Gauss-Newton Hessian $H_{\mathrm{GN}} = \mathbb{E}_\nu[\nabla q^{\mathsf{T}} \nabla q]$
of a parameter-to-output mapping $q : \mathbb{R}^{d_M} \to \mathbb{R}^{d_Q}$ under $\nu$. -/
noncomputable def gaussNewtonHessian {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    Matrix (Fin d_M) (Fin d_M) ℝ :=
  Matrix.of fun i j ↦
    ∫ m, ((clmMatrix (fderiv ℝ q m))ᵀ * clmMatrix (fderiv ℝ q m)) i j ∂ν

lemma gaussNewtonHessian_def {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    gaussNewtonHessian ν q = Matrix.of fun i j ↦
      ∫ m, ((clmMatrix (fderiv ℝ q m))ᵀ * clmMatrix (fderiv ℝ q m)) i j ∂ν := by rfl

@[simp, grind =] lemma gaussNewtonHessian_apply {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) (i j : Fin d_M) :
    gaussNewtonHessian ν q i j =
      ∫ m, ((clmMatrix (fderiv ℝ q m))ᵀ * clmMatrix (fderiv ℝ q m)) i j ∂ν := by rfl

/-- Symmetry $H_{\mathrm{GN}}^{\mathsf{T}} = H_{\mathrm{GN}}$ of the averaged Gauss-Newton
Hessian. -/
theorem isSymm_gaussNewtonHessian {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    (gaussNewtonHessian ν q).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gaussNewtonHessian_apply, Matrix.mul_apply]
  congr 1; funext m
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma norm_clmMatrix_entry_le {d_M d_Q : ℕ}
    (L : EuclideanSpace ℝ (Fin d_M) →L[ℝ] EuclideanSpace ℝ (Fin d_Q))
    (k : Fin d_Q) (i : Fin d_M) :
    |clmMatrix L k i| ≤ ‖L‖ := by
  rw [clmMatrix_apply, ← Real.norm_eq_abs]
  have h1 : ‖(L (EuclideanSpace.single i 1)).ofLp k‖ ≤ ‖L (EuclideanSpace.single i 1)‖ :=
    PiLp.norm_apply_le (L (EuclideanSpace.single i 1)) k
  have h2 : ‖L (EuclideanSpace.single i 1)‖ ≤ ‖L‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
    L.le_opNorm _
  have hsingle : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
    rw [← EuclideanSpace.basisFun_apply]
    exact (EuclideanSpace.basisFun (Fin d_M) ℝ).orthonormal.1 i
  linarith [hsingle ▸ h2]

private lemma integrable_gaussNewton_entry {d_M d_Q : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : ContDiff ℝ 1 q) (hdq : MemLp (fun m ↦ ‖fderiv ℝ q m‖) 2 ν)
    (i j : Fin d_M) :
    Integrable (fun m ↦ ((clmMatrix (fderiv ℝ q m))ᵀ * clmMatrix (fderiv ℝ q m)) i j) ν := by
  have hdq_sq : Integrable (fun m ↦ ‖fderiv ℝ q m‖ ^ 2) ν := by
    simpa only [norm_norm] using (memLp_two_iff_integrable_sq_norm
      (hq.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable).mp hdq
  have hexp (m : EuclideanSpace ℝ (Fin d_M)) :
      ((clmMatrix (fderiv ℝ q m))ᵀ * clmMatrix (fderiv ℝ q m)) i j =
        ∑ k : Fin d_Q, clmMatrix (fderiv ℝ q m) k i * clmMatrix (fderiv ℝ q m) k j := by
    simp [Matrix.mul_apply]
  simp_rw [hexp]
  refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
  have hcont_entry (l : Fin d_M) : Continuous (fun m ↦ clmMatrix (fderiv ℝ q m) k l) := by
    simp_rw [clmMatrix_apply]
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp
      ((hq.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  refine hdq_sq.mono' ((hcont_entry i).mul (hcont_entry j)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun m ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul (norm_clmMatrix_entry_le _ k i) (norm_clmMatrix_entry_le _ k j)
    (abs_nonneg _) (norm_nonneg _)

/-- Quadratic-form identity $v^{\mathsf{T}} H_{\mathrm{GN}} v =
\int \lVert Dq(m) v \rVert_2^2 \, d\nu(m)$ for $C^1$ maps with square-integrable derivative. -/
theorem dotProduct_gaussNewtonHessian_mulVec {d_M d_Q : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : ContDiff ℝ 1 q) (hdq : MemLp (fun m ↦ ‖fderiv ℝ q m‖) 2 ν)
    (v : Fin d_M → ℝ) :
    dotProduct v (gaussNewtonHessian ν q *ᵥ v) =
      ∫ m, ‖fderiv ℝ q m (WithLp.toLp 2 v)‖ ^ 2 ∂ν := by
  have hlhs : dotProduct v (gaussNewtonHessian ν q *ᵥ v) =
      ∑ i : Fin d_M, ∑ j : Fin d_M,
        v i * (v j * ∫ m, ((clmMatrix (fderiv ℝ q m))ᵀ * clmMatrix (fderiv ℝ q m)) i j ∂ν) := by
    simp only [dotProduct, Matrix.mulVec, gaussNewtonHessian_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlhs]
  have hint (i j : Fin d_M) : Integrable (fun m ↦ v i * (v j *
      (((clmMatrix (fderiv ℝ q m))ᵀ * clmMatrix (fderiv ℝ q m)) i j))) ν :=
    ((integrable_gaussNewton_entry hq hdq i j).const_mul (v j)).const_mul (v i)
  have hpull (i j : Fin d_M) :
      v i * (v j * ∫ m, ((clmMatrix (fderiv ℝ q m))ᵀ * clmMatrix (fderiv ℝ q m)) i j ∂ν) =
        ∫ m, v i * (v j * (((clmMatrix (fderiv ℝ q m))ᵀ * clmMatrix (fderiv ℝ q m)) i j)) ∂ν := by
    rw [integral_const_mul, integral_const_mul]
  simp_rw [hpull]
  have hsum_j (i : Fin d_M) :
      (∑ j : Fin d_M,
          ∫ m, v i * (v j * (((clmMatrix (fderiv ℝ q m))ᵀ * clmMatrix (fderiv ℝ q m)) i j)) ∂ν) =
        ∫ m, ∑ j : Fin d_M,
          v i * (v j * (((clmMatrix (fderiv ℝ q m))ᵀ * clmMatrix (fderiv ℝ q m)) i j)) ∂ν :=
    (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
  simp_rw [hsum_j]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m ↦ ?_)
  dsimp only
  have hvec : fderiv ℝ q m (WithLp.toLp 2 v) =
      (clmMatrix (fderiv ℝ q m)).toEuclideanLin (WithLp.toLp 2 v) :=
    (toEuclideanLin_clmMatrix_apply (fderiv ℝ q m) (WithLp.toLp 2 v)).symm
  rw [hvec, EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply, sq]
  calc
    ∑ i : Fin d_M, ∑ j : Fin d_M,
        v i * (v j * ∑ k : Fin d_Q, clmMatrix (fderiv ℝ q m) k i * clmMatrix (fderiv ℝ q m) k j)
      = ∑ i : Fin d_M, ∑ j : Fin d_M, ∑ k : Fin d_Q,
          (clmMatrix (fderiv ℝ q m) k i * v i) * (clmMatrix (fderiv ℝ q m) k j * v j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : Fin d_Q, ∑ i : Fin d_M, ∑ j : Fin d_M,
          (clmMatrix (fderiv ℝ q m) k i * v i) * (clmMatrix (fderiv ℝ q m) k j * v j) := by
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
        exact Finset.sum_comm
    _ = ∑ k : Fin d_Q,
          (∑ i : Fin d_M, clmMatrix (fderiv ℝ q m) k i * v i) *
            (∑ j : Fin d_M, clmMatrix (fderiv ℝ q m) k j * v j) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul_sum]

/-- The averaged Gauss-Newton Hessian $H_{\mathrm{GN}}$ is symmetric positive semidefinite. -/
theorem posSemidef_gaussNewtonHessian {d_M d_Q : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d_M))}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hq : ContDiff ℝ 1 q) (hdq : MemLp (fun m ↦ ‖fderiv ℝ q m‖) 2 ν) :
    (gaussNewtonHessian ν q).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian] using (isSymm_gaussNewtonHessian ν q).eq, fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_gaussNewtonHessian_mulVec hq hdq v]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Generalized eigenvalue problem $H_{\mathrm{GN}} v_i = \lambda_i C^{-1} v_i$ with
$C^{-1}$-orthonormal columns $V^{\mathsf{T}} C^{-1} V = I_{d_M}$ and ordered nonnegative
eigenvalues $\lambda_0 \ge \lambda_1 \ge \dots \ge \lambda_{d_M - 1} \ge 0$. -/
def IsActiveSubspaceEigenbasis {d_M : ℕ} (H_GN C V : Matrix (Fin d_M) (Fin d_M) ℝ)
    (lam : Fin d_M → ℝ) : Prop :=
  Vᵀ * C⁻¹ * V = 1 ∧ Antitone lam ∧ (∀ i, 0 ≤ lam i) ∧
    H_GN * V = C⁻¹ * V * Matrix.diagonal lam

lemma isActiveSubspaceEigenbasis_def {d_M : ℕ} (H_GN C V : Matrix (Fin d_M) (Fin d_M) ℝ)
    (lam : Fin d_M → ℝ) :
    IsActiveSubspaceEigenbasis H_GN C V lam =
      (Vᵀ * C⁻¹ * V = 1 ∧ Antitone lam ∧ (∀ i, 0 ≤ lam i) ∧
        H_GN * V = C⁻¹ * V * Matrix.diagonal lam) := by rfl

@[simp, grind =] lemma isActiveSubspaceEigenbasis_iff {d_M : ℕ}
    {H_GN C V : Matrix (Fin d_M) (Fin d_M) ℝ} {lam : Fin d_M → ℝ} :
    IsActiveSubspaceEigenbasis H_GN C V lam ↔
      Vᵀ * C⁻¹ * V = 1 ∧ Antitone lam ∧ (∀ i, 0 ≤ lam i) ∧
        H_GN * V = C⁻¹ * V * Matrix.diagonal lam := by rfl

/-- The columns of an active-subspace generalized eigenbasis $V$ are $C^{-1}$-orthonormal
(`Matrix.IsQOrthonormal C⁻¹ V`). -/
theorem IsActiveSubspaceEigenbasis.isQOrthonormal_inv {d_M : ℕ}
    {H_GN C V : Matrix (Fin d_M) (Fin d_M) ℝ} {lam : Fin d_M → ℝ}
    (h : IsActiveSubspaceEigenbasis H_GN C V lam) : C⁻¹.IsQOrthonormal V :=
  (Matrix.isQOrthonormal_def C⁻¹ V).mpr h.1

/-- Any $C^{-1}$-orthonormal matrix $V$ ($V^{\mathsf{T}} C^{-1} V = I_{d_M}$) for symmetric
positive-definite $C$ factors the covariance as $V V^{\mathsf{T}} = C$. -/
theorem IsActiveSubspaceEigenbasis.mul_transpose_eq_cov {d_M : ℕ}
    {H_GN C V : Matrix (Fin d_M) (Fin d_M) ℝ} {lam : Fin d_M → ℝ}
    (h : IsActiveSubspaceEigenbasis H_GN C V lam) (hC : C.PosDef) :
    V * Vᵀ = C := by
  have hdet : IsUnit C.det := C.isUnit_iff_isUnit_det.mp hC.isUnit
  have h1 : V * (Vᵀ * C⁻¹) = 1 := mul_eq_one_comm.mp (by simpa [Matrix.mul_assoc] using h.1)
  calc
    V * Vᵀ = V * Vᵀ * (C⁻¹ * C) := by rw [C.nonsing_inv_mul hdet, Matrix.mul_one]
    _ = (V * (Vᵀ * C⁻¹)) * C := by simp only [Matrix.mul_assoc]
    _ = C := by rw [h1, Matrix.one_mul]

/-- Columnwise generalized eigenvector equation $H_{\mathrm{GN}} v_i = \lambda_i C^{-1} v_i$. -/
theorem IsActiveSubspaceEigenbasis.mulVec_col {d_M : ℕ}
    {H_GN C V : Matrix (Fin d_M) (Fin d_M) ℝ} {lam : Fin d_M → ℝ}
    (h : IsActiveSubspaceEigenbasis H_GN C V lam) (i : Fin d_M) :
    H_GN *ᵥ V.col i = lam i • (C⁻¹ *ᵥ V.col i) := by
  ext k
  have hki := congr_fun (congr_fun h.2.2.2 k) i
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at hki
  simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, Pi.smul_apply, smul_eq_mul]
  rw [hki, Matrix.mul_apply, mul_comm]

/-- Generalized Rayleigh identity $v_i^{\mathsf{T}} H_{\mathrm{GN}} v_i = \lambda_i$. -/
theorem IsActiveSubspaceEigenbasis.rayleigh_col {d_M : ℕ}
    {H_GN C V : Matrix (Fin d_M) (Fin d_M) ℝ} {lam : Fin d_M → ℝ}
    (h : IsActiveSubspaceEigenbasis H_GN C V lam) (i : Fin d_M) :
    dotProduct (V.col i) (H_GN *ᵥ V.col i) = lam i := by
  rw [h.mulVec_col i, dotProduct_smul]
  have hii := congr_fun (congr_fun h.1 i) i
  have hnorm : dotProduct (V.col i) (C⁻¹ *ᵥ V.col i) = 1 := by
    rw [Matrix.mul_apply] at hii
    simp only [dotProduct, Matrix.mulVec, Matrix.col_apply]
    calc
      ∑ a : Fin d_M, V a i * ∑ b : Fin d_M, C⁻¹ a b * V b i
        = ∑ b : Fin d_M, (∑ a : Fin d_M, V a i * C⁻¹ a b) * V b i := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = 1 := by simpa [Matrix.mul_apply] using hii
  rw [hnorm, smul_eq_mul, mul_one]

/-- Existence and canonical spectral characterization of an ordered $C^{-1}$-orthonormal
generalized eigenbasis for every positive-semidefinite $H_{\mathrm{GN}}$ and positive-definite
$C$, with eigenvalues equal to those of $C^{1/2} H_{\mathrm{GN}} C^{1/2}$. -/
theorem exists_isActiveSubspaceEigenbasis {d_M : ℕ}
    {H_GN C : Matrix (Fin d_M) (Fin d_M) ℝ} (hH : H_GN.PosSemidef) (hC : C.PosDef) :
    let S := CFC.sqrt C
    let M := S * H_GN * S
    ∃ (hM : M.PosSemidef) (V : Matrix (Fin d_M) (Fin d_M) ℝ),
      IsActiveSubspaceEigenbasis H_GN C V
        (fun i : Fin d_M ↦
          hM.isHermitian.eigenvalues₀ ((finCongr (Fintype.card_fin d_M)).symm i)) := by
  intro S M
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)
  have hS_symm : Sᵀ = S := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS_psd.isHermitian
  have hSS : S * S = C := by
    simpa [S, hS_symm] using hC.posSemidef.sqrt_mul_transpose_sqrt
  have hC_det : IsUnit C.det := C.isUnit_iff_isUnit_det.mp hC.isUnit
  have hS_det : IsUnit S.det := by
    have hd : S.det * S.det = C.det := by rw [← Matrix.det_mul, hSS]
    exact isUnit_of_mul_isUnit_left (hd.symm ▸ hC_det)
  have hC_inv : C⁻¹ = S⁻¹ * S⁻¹ := by
    rw [← hSS, Matrix.mul_inv_rev]
  have hM_psd : M.PosSemidef := by
    simpa [M, Matrix.conjTranspose_eq_transpose_of_trivial, hS_symm, Matrix.mul_assoc] using
      hH.mul_mul_conjTranspose_same S
  obtain ⟨U, hU⟩ := exists_isOrderedOrthonormalEigenbasis hM_psd.isHermitian
  let lam : Fin d_M → ℝ := fun i ↦
    hM_psd.isHermitian.eigenvalues₀ ((finCongr (Fintype.card_fin d_M)).symm i)
  refine ⟨hM_psd, S * U, ?_⟩
  rw [isActiveSubspaceEigenbasis_iff]
  refine ⟨?_, hU.2.1, fun i ↦ hU.eigenvalues_nonneg_of_posSemidef hM_psd i, ?_⟩
  · calc
      (S * U)ᵀ * C⁻¹ * (S * U)
        = Uᵀ * (S * S⁻¹) * (S⁻¹ * S) * U := by
            rw [Matrix.transpose_mul, hS_symm, hC_inv]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * U := by
            rw [S.mul_nonsing_inv hS_det, S.nonsing_inv_mul hS_det, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := hU.1
  · have hMU : S * H_GN * S * U = U * Matrix.diagonal lam := hU.2.2
    calc
      H_GN * (S * U)
        = (S⁻¹ * S) * H_GN * S * U := by rw [S.nonsing_inv_mul hS_det, Matrix.one_mul,
            Matrix.mul_assoc]
      _ = S⁻¹ * (S * H_GN * S * U) := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (U * Matrix.diagonal lam) := by rw [hMU]
      _ = S⁻¹ * (S⁻¹ * S) * U * Matrix.diagonal lam := by
            rw [S.nonsing_inv_mul hS_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = C⁻¹ * (S * U) * Matrix.diagonal lam := by
            rw [hC_inv]; simp only [Matrix.mul_assoc]

/-- Active-subspace oblique projector $P_r = V_r V_r^{\mathsf{T}} C^{-1} \in
\mathbb{R}^{d_M \times d_M}$. -/
noncomputable def activeSubspaceProjector {d_M r : ℕ}
    (C : Matrix (Fin d_M) (Fin d_M) ℝ) (V_r : Matrix (Fin d_M) (Fin r) ℝ) :
    Matrix (Fin d_M) (Fin d_M) ℝ :=
  V_r * V_rᵀ * C⁻¹

lemma activeSubspaceProjector_def {d_M r : ℕ}
    (C : Matrix (Fin d_M) (Fin d_M) ℝ) (V_r : Matrix (Fin d_M) (Fin r) ℝ) :
    activeSubspaceProjector C V_r = V_r * V_rᵀ * C⁻¹ := by rfl

/-- Identification of `activeSubspaceProjector C V_r` with the precision-weighted projector
`Matrix.qOrthProj C⁻¹ V_r`. -/
theorem activeSubspaceProjector_eq_qOrthProj {d_M r : ℕ}
    (C : Matrix (Fin d_M) (Fin d_M) ℝ) (V_r : Matrix (Fin d_M) (Fin r) ℝ) :
    activeSubspaceProjector C V_r = C⁻¹.qOrthProj V_r :=
  (Matrix.qOrthProj_def C⁻¹ V_r).symm

/-- For any active-subspace eigenbasis $(V, \lambda)$ and $r \le d_M$, the projector
`activeSubspaceProjector C (basisPrefix V hr)` is $C$-orthogonal. -/
theorem IsActiveSubspaceEigenbasis.isCovOrthogonalProj_activeSubspaceProjector {d_M r : ℕ}
    {H_GN C V : Matrix (Fin d_M) (Fin d_M) ℝ} {lam : Fin d_M → ℝ}
    (h : IsActiveSubspaceEigenbasis H_GN C V lam) (hC : C.PosDef) (hr : r ≤ d_M) :
    ActiveSubspace.IsCovOrthogonalProj C (activeSubspaceProjector C (basisPrefix V hr)) := by
  let V_r := basisPrefix V hr
  have hVr_orth : V_rᵀ * C⁻¹ * V_r = 1 := by
    ext i j
    have hij := congr_fun (congr_fun h.1 (Fin.castLE hr i)) (Fin.castLE hr j)
    simpa [V_r, basisPrefix_def, Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using hij
  have hC_symm : Cᵀ = C := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian
  have hdet : IsUnit C.det := C.isUnit_iff_isUnit_det.mp hC.isUnit
  rw [ActiveSubspace.isCovOrthogonalProj_iff, activeSubspaceProjector_def]
  refine ⟨?_, ?_⟩
  · calc
      (V_r * V_rᵀ * C⁻¹) * (V_r * V_rᵀ * C⁻¹)
        = V_r * (V_rᵀ * C⁻¹ * V_r) * V_rᵀ * C⁻¹ := by simp only [Matrix.mul_assoc]
      _ = V_r * V_rᵀ * C⁻¹ := by rw [hVr_orth, Matrix.mul_one]
  · have hPC : V_r * V_rᵀ * C⁻¹ * C = V_r * V_rᵀ := by
      rw [Matrix.mul_assoc _ C⁻¹, C.nonsing_inv_mul hdet, Matrix.mul_one]
    have hCPt : C * (V_r * V_rᵀ * C⁻¹)ᵀ = V_r * V_rᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_nonsing_inv, hC_symm, ← Matrix.mul_assoc, C.mul_nonsing_inv hdet,
        Matrix.one_mul]
    rw [hPC, hCPt]

/-- Action of `activeSubspaceProjector C (basisPrefix V hr)` on the columns of $V$: it preserves
the leading $r$ generalized eigenvectors and annihilates columns $i \ge r$. -/
theorem IsActiveSubspaceEigenbasis.activeSubspaceProjector_mul_col {d_M r : ℕ}
    {H_GN C V : Matrix (Fin d_M) (Fin d_M) ℝ} {lam : Fin d_M → ℝ}
    (h : IsActiveSubspaceEigenbasis H_GN C V lam) (hr : r ≤ d_M) (i : Fin d_M) :
    (activeSubspaceProjector C (basisPrefix V hr) * V).col i =
      if i.1 < r then V.col i else 0 := by
  let D_r : Matrix (Fin d_M) (Fin d_M) ℝ :=
    Matrix.diagonal fun j : Fin d_M ↦ if j.1 < r then (1 : ℝ) else 0
  have hprod : activeSubspaceProjector C (basisPrefix V hr) * V = V * D_r := by
    rw [activeSubspaceProjector_def, basisPrefix_mul_transpose_eq_mul_diagonal]
    calc
      V * D_r * Vᵀ * C⁻¹ * V = V * D_r * (Vᵀ * C⁻¹ * V) := by simp only [Matrix.mul_assoc]
      _ = V * D_r := by rw [h.1, Matrix.mul_one]
  rw [hprod]
  ext k
  simp only [Matrix.col_apply, D_r, Matrix.mul_diagonal]
  split_ifs <;> simp

/-- Gaussian subspace conditional-expectation ridge map
$q_r(m) = \mathbb{E}_\nu[q \mid \sigma(P)](m) = \int q(P m + (I - P) y)\, d\nu(y)$. -/
noncomputable def condExpRidge {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) (P : Matrix (Fin d_M) (Fin d_M) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q) :=
  ActiveSubspace.gaussianSubspaceCondExp ν P q

lemma condExpRidge_def {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) (P : Matrix (Fin d_M) (Fin d_M) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) :
    condExpRidge ν P q = ActiveSubspace.gaussianSubspaceCondExp ν P q := by rfl

@[simp, grind =] lemma condExpRidge_apply {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) (P : Matrix (Fin d_M) (Fin d_M) ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    condExpRidge ν P q m = ActiveSubspace.gaussianSubspaceCondExp ν P q m := by rfl

/-- Output second-moment POD correlation matrix $\mathbb{E}_\nu[q q^{\mathsf{T}}] =
\int q(m) q(m)^{\mathsf{T}}\, d\nu(m) \in \mathbb{R}^{d_Q \times d_Q}$. -/
noncomputable def outputCorrelationMatrix {α : Type*} [MeasurableSpace α] {d_Q : ℕ}
    (ν : Measure α) (q : α → EuclideanSpace ℝ (Fin d_Q)) :
    Matrix (Fin d_Q) (Fin d_Q) ℝ :=
  Matrix.of fun i j ↦ ∫ m, (q m).ofLp i * (q m).ofLp j ∂ν

lemma outputCorrelationMatrix_def {α : Type*} [MeasurableSpace α] {d_Q : ℕ}
    (ν : Measure α) (q : α → EuclideanSpace ℝ (Fin d_Q)) :
    outputCorrelationMatrix ν q = Matrix.of fun i j ↦ ∫ m, (q m).ofLp i * (q m).ofLp j ∂ν := by rfl

@[simp, grind =] lemma outputCorrelationMatrix_apply {α : Type*} [MeasurableSpace α] {d_Q : ℕ}
    (ν : Measure α) (q : α → EuclideanSpace ℝ (Fin d_Q)) (i j : Fin d_Q) :
    outputCorrelationMatrix ν q i j = ∫ m, (q m).ofLp i * (q m).ofLp j ∂ν := by rfl

/-- Symmetry $\mathbb{E}_\nu[q q^{\mathsf{T}}]^{\mathsf{T}} = \mathbb{E}_\nu[q q^{\mathsf{T}}]$ of
the output correlation matrix. -/
theorem isSymm_outputCorrelationMatrix {α : Type*} [MeasurableSpace α] {d_Q : ℕ}
    (ν : Measure α) (q : α → EuclideanSpace ℝ (Fin d_Q)) :
    (outputCorrelationMatrix ν q).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, outputCorrelationMatrix_apply, mul_comm]

private lemma integrable_coord_mul_of_memLp {α : Type*} [MeasurableSpace α] {d_Q : ℕ}
    {ν : Measure α} {q : α → EuclideanSpace ℝ (Fin d_Q)} (hq : MemLp q 2 ν) (i j : Fin d_Q) :
    Integrable (fun m ↦ (q m).ofLp i * (q m).ofLp j) ν := by
  have hi : MemLp (fun m ↦ (q m).ofLp i) 2 ν := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hq
  have hj : MemLp (fun m ↦ (q m).ofLp j) 2 ν := (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hq
  exact hi.integrable_mul hj

/-- Quadratic-form identity $u^{\mathsf{T}} \mathbb{E}_\nu[q q^{\mathsf{T}}] u =
\int \langle u, q(m) \rangle^2\, d\nu(m)$ for $q \in L^2(\nu; \mathbb{R}^{d_Q})$. -/
theorem dotProduct_outputCorrelationMatrix_mulVec {α : Type*} [MeasurableSpace α] {d_Q : ℕ}
    {ν : Measure α} {q : α → EuclideanSpace ℝ (Fin d_Q)} (hq : MemLp q 2 ν)
    (u : Fin d_Q → ℝ) :
    dotProduct u (outputCorrelationMatrix ν q *ᵥ u) =
      ∫ m, (inner ℝ (WithLp.toLp 2 u) (q m)) ^ 2 ∂ν := by
  have hlhs : dotProduct u (outputCorrelationMatrix ν q *ᵥ u) =
      ∑ i : Fin d_Q, ∑ j : Fin d_Q, u i * ((∫ m, (q m).ofLp i * (q m).ofLp j ∂ν) * u j) := by
    simp only [dotProduct, Matrix.mulVec, outputCorrelationMatrix_apply, Finset.mul_sum]
  rw [hlhs]
  have hint (i j : Fin d_Q) : Integrable (fun m ↦ u i * ((q m).ofLp i * (q m).ofLp j * u j)) ν :=
    ((integrable_coord_mul_of_memLp hq i j).mul_const (u j)).const_mul (u i)
  have hpull (i j : Fin d_Q) :
      u i * ((∫ m, (q m).ofLp i * (q m).ofLp j ∂ν) * u j) =
        ∫ m, u i * ((q m).ofLp i * (q m).ofLp j * u j) ∂ν := by
    rw [← integral_mul_const, integral_const_mul]
  simp_rw [hpull]
  have hsum_j (i : Fin d_Q) :
      (∑ j : Fin d_Q, ∫ m, u i * ((q m).ofLp i * (q m).ofLp j * u j) ∂ν) =
        ∫ m, ∑ j : Fin d_Q, u i * ((q m).ofLp i * (q m).ofLp j * u j) ∂ν :=
    (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
  simp_rw [hsum_j]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m ↦ ?_)
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq]
  calc
    ∑ i : Fin d_Q, ∑ j : Fin d_Q, u i * ((q m).ofLp i * (q m).ofLp j * u j)
      = ∑ i : Fin d_Q, ∑ j : Fin d_Q, ((q m).ofLp i * u i) * ((q m).ofLp j * u j) := by
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : Fin d_Q, (q m).ofLp i * u i) * (∑ j : Fin d_Q, (q m).ofLp j * u j) := by
        rw [Finset.sum_mul_sum]

/-- Positive semidefiniteness of $\mathbb{E}_\nu[q q^{\mathsf{T}}]$ for $q \in L^2(\nu)$. -/
theorem posSemidef_outputCorrelationMatrix {α : Type*} [MeasurableSpace α] {d_Q : ℕ}
    {ν : Measure α} {q : α → EuclideanSpace ℝ (Fin d_Q)} (hq : MemLp q 2 ν) :
    (outputCorrelationMatrix ν q).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian] using (isSymm_outputCorrelationMatrix ν q).eq, fun u ↦ ?_⟩
  rw [star_trivial, dotProduct_outputCorrelationMatrix_mulVec hq u]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Trace identity $\mathrm{tr}(\mathbb{E}_\nu[q q^{\mathsf{T}}]) =
\int \lVert q(m) \rVert_2^2\, d\nu(m)$ for $q \in L^2(\nu)$. -/
theorem trace_outputCorrelationMatrix {α : Type*} [MeasurableSpace α] {d_Q : ℕ}
    {ν : Measure α} {q : α → EuclideanSpace ℝ (Fin d_Q)} (hq : MemLp q 2 ν) :
    (outputCorrelationMatrix ν q).trace = ∫ m, ‖q m‖ ^ 2 ∂ν := by
  simp only [Matrix.trace, Matrix.diag, outputCorrelationMatrix_apply]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ integrable_coord_mul_of_memLp hq i i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m ↦ ?_)
  dsimp only
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm

end Papers.arxiv_2011_15110
