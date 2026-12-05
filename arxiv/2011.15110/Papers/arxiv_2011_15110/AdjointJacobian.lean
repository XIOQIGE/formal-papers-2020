module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas O'Leary-Roseberry, Umberto Villa,
   Peng Chen, and Omar Ghattas, "Derivative-Informed Projected Neural Networks for High-Dimensional
   Parametric Maps Governed by PDEs", arXiv:2011.15110 (v2), https://arxiv.org/abs/2011.15110.
   Original paper copyright (c) 2020 Thomas O'Leary-Roseberry, Umberto Villa, Peng Chen, and Omar
   Ghattas, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Implicit PDE Parameter-to-Output Maps and Adjoint Jacobian Calculus

Formalization of the implicit PDE parameter-to-output mapping and the state-adjoint Lagrangian
Jacobian, forward-action, and transpose-action calculus from Section 1 and Appendix A.2 of
O'Leary-Roseberry, Villa, Chen, and Ghattas (`arXiv:2011.15110v2`).

## Main declarations

- `Papers.arxiv_2011_15110.IsImplicitPDESolution`,
  `Papers.arxiv_2011_15110.parametricOutputMap`: implicit state solution relation
  $R(u(m), m) = 0$ and composite parameter-to-output mapping $m \mapsto q(u(m))$.
- `Papers.arxiv_2011_15110.componentLagrangian`, `Papers.arxiv_2011_15110.pdeLagrangian`:
  componentwise and matrix-valued PDE Lagrangians, coordinatewise agreement, collapse on the state
  manifold, and stationarity with respect to the adjoint matrix $V$.
- `Papers.arxiv_2011_15110.clmMatrix`, `Papers.arxiv_2011_15110.stateJacobian`,
  `Papers.arxiv_2011_15110.paramResidualJacobian`,
  `Papers.arxiv_2011_15110.outputStateJacobian`, `Papers.arxiv_2011_15110.IsAdjointMatrix`:
  Euclidean matrix representations of linearized operators and the state-adjoint equation
  $B + V^{\mathsf{T}} A = 0$ with solution $V^{\mathsf{T}} = -B A^{-1}$.
- `Papers.arxiv_2011_15110.clmMatrix_fderiv_implicit_state`,
  `Papers.arxiv_2011_15110.clmMatrix_fderiv_parametricOutputMap_eq_transpose_mul`,
  `Papers.arxiv_2011_15110.clmMatrix_fderiv_parametricOutputMap`,
  `Papers.arxiv_2011_15110.fderiv_parametricOutputMap_apply`,
  `Papers.arxiv_2011_15110.transpose_fderiv_parametricOutputMap_apply`,
  `Papers.arxiv_2011_15110.gaussNewtonMatrix_parametricOutputMap`: repaired implicit state
  derivative, Lagrangian/adjoint Jacobian formula, forward and transpose actions, and Gauss-Newton
  sign-invariance identity.
- `Papers.arxiv_2011_15110.exists_local_implicit_pde_solution_adjoint_jacobian`: local existence,
  differentiability, and adjoint Jacobian formula via the implicit function theorem.
- `Papers.arxiv_2011_15110.ellipticStiffness2`,
  `Papers.arxiv_2011_15110.erratum_adjoint_jacobian_sign_counterexample`: smooth `2 × 2`
  positive-definite counterexample to the unnegated formula $B A^{-1} C$.

## Source correspondence

- Section 1, Eq. (1.1): `IsImplicitPDESolution`, `parametricOutputMap`.
- Appendix A.2 (`dim_reduced_nn.tex`, lines 1233–1263, `arXiv:2011.15110v2`):
  - Eq. (A.5): `componentLagrangian`.
  - Eq. (A.6): `pdeLagrangian`, `pdeLagrangian_apply`,
    `pdeLagrangian_eq_of_residual_eq_zero`, `pdeLagrangian_eq_parametricOutputMap`.
  - Eq. (A.7): `fderiv_pdeLagrangian_adjoint_eq_zero_iff`.
  - Eq. (A.8): `clmMatrix_eq_toEuclideanLin_symm`, `stateJacobian`,
    `outputStateJacobian`, `fderiv_pdeLagrangian_state`, `IsAdjointMatrix`.
  - Eq. (A.9): `isAdjointMatrix_iff_transpose_eq`, `isAdjointMatrix_iff_eq`.
  - Eqs. (A.10)–(A.13) (lines 1249–1263): `paramResidualJacobian`, `fderiv_pdeLagrangian_param`,
    `clmMatrix_fderiv_implicit_state`,
    `clmMatrix_fderiv_parametricOutputMap_eq_transpose_mul`,
    `clmMatrix_fderiv_parametricOutputMap`, `clmMatrix_fderiv_parametricOutputMap_of_solution`,
    `fderiv_parametricOutputMap_apply`, `transpose_fderiv_parametricOutputMap_apply`,
    `gaussNewtonMatrix_parametricOutputMap`,
    `exists_local_implicit_pde_solution_adjoint_jacobian`.

## Formalization notes

- Appendix A.2, Eqs. (A.10)–(A.13) (`dim_reduced_nn.tex`, lines 1249–1263, `arXiv:2011.15110v2`):
  Eq. (A.10) writes $\nabla_m q + V^{\mathsf{T}} C = 0$ instead of $\nabla_m q = V^{\mathsf{T}} C$.
  Combined with $V^{\mathsf{T}} = -B A^{-1}$ from Eq. (A.9), implicit differentiation of
  $R(u(m), m) = 0$ yields $A (\nabla_m u) + C = 0$, hence $\nabla_m u = -A^{-1} C$ and
  $\nabla_m q(u(m)) = B (\nabla_m u) = -B A^{-1} C = V^{\mathsf{T}} C$, rather than the unnegated
  expressions $B A^{-1} C$, $B A^{-1} C \widehat{m}$, and $C^{\mathsf{T}} A^{-\mathsf{T}}
  B^{\mathsf{T}} \widehat{q}$ printed in Eqs. (A.11)–(A.13). Notably, the minus sign cancels
  identically in the active-subspace Gauss-Newton matrix $(\nabla_m q)^{\mathsf{T}} (\nabla_m q) =
  C^{\mathsf{T}} A^{-\mathsf{T}} B^{\mathsf{T}} B A^{-1} C$
  (`gaussNewtonMatrix_parametricOutputMap`). See `erratum_adjoint_jacobian_sign_counterexample` for
  a smooth positive-definite `2 × 2` counterexample to the unnegated formula, and
  `README.md (## Formalization Notes)` for further discussion.
-/

public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2011_15110

/-! ### 1. Implicit PDE state relation and Lagrangian formulation -/

section ImplicitPDE

variable {d_U d_M d_Q : ℕ}

/-- A parameter-to-state mapping `u` solves the discretized PDE residual relation `R` if
`R (u m) m = 0` for every parameter vector `m`. -/
def IsImplicitPDESolution
    (R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U))
    (u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)) : Prop :=
  ∀ m, R (u m) m = 0

lemma isImplicitPDESolution_def
    (R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U))
    (u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)) :
    IsImplicitPDESolution R u = ∀ m, R (u m) m = 0 := by rfl

@[simp, grind =] lemma isImplicitPDESolution_iff
    {R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)}
    {u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)} :
    IsImplicitPDESolution R u ↔ ∀ m, R (u m) m = 0 := by rfl

/-- The composite parameter-to-output mapping `m ↦ q (u m)` induced by an output functional `q` on
states and a parameter-to-state map `u`. -/
def parametricOutputMap
    (q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q))
    (u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)) :
    EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q) :=
  fun m ↦ q (u m)

lemma parametricOutputMap_def
    (q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q))
    (u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)) :
    parametricOutputMap q u = fun m ↦ q (u m) := by rfl

@[simp, grind =] lemma parametricOutputMap_apply
    (q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q))
    (u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    parametricOutputMap q u m = q (u m) := by rfl

/-- The scalar Lagrangian associated with output coordinate `i`, state `u`, parameter `m`, and
adjoint vector `v`: `(q u) i + inner ℝ v (R u m)`. -/
noncomputable def componentLagrangian
    (q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q))
    (R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U))
    (i : Fin d_Q) (u : EuclideanSpace ℝ (Fin d_U)) (m : EuclideanSpace ℝ (Fin d_M))
    (v : EuclideanSpace ℝ (Fin d_U)) : ℝ :=
  (q u) i + inner ℝ v (R u m)

lemma componentLagrangian_def
    (q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q))
    (R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U))
    (i : Fin d_Q) (u : EuclideanSpace ℝ (Fin d_U)) (m : EuclideanSpace ℝ (Fin d_M))
    (v : EuclideanSpace ℝ (Fin d_U)) :
    componentLagrangian q R i u m v = (q u) i + inner ℝ v (R u m) := by rfl

@[simp, grind =] lemma componentLagrangian_apply
    (q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q))
    (R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U))
    (i : Fin d_Q) (u : EuclideanSpace ℝ (Fin d_U)) (m : EuclideanSpace ℝ (Fin d_M))
    (v : EuclideanSpace ℝ (Fin d_U)) :
    componentLagrangian q R i u m v = (q u) i + inner ℝ v (R u m) := by rfl

/-- The vector-valued PDE Lagrangian `q u + Vᵀ R(u, m)` packaging all `d_Q` output components with
an adjoint variable matrix `V : Matrix (Fin d_U) (Fin d_Q) ℝ`. -/
noncomputable def pdeLagrangian
    (q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q))
    (R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U))
    (u : EuclideanSpace ℝ (Fin d_U)) (m : EuclideanSpace ℝ (Fin d_M))
    (V : Matrix (Fin d_U) (Fin d_Q) ℝ) : EuclideanSpace ℝ (Fin d_Q) :=
  q u + Vᵀ.toEuclideanLin (R u m)

lemma pdeLagrangian_def
    (q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q))
    (R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U))
    (u : EuclideanSpace ℝ (Fin d_U)) (m : EuclideanSpace ℝ (Fin d_M))
    (V : Matrix (Fin d_U) (Fin d_Q) ℝ) :
    pdeLagrangian q R u m V = q u + Vᵀ.toEuclideanLin (R u m) := by rfl

/-- Each coordinate of the vector-valued PDE Lagrangian agrees with the scalar componentwise
Lagrangian evaluated at the corresponding column of the adjoint matrix `V`. -/
@[simp, grind =] theorem pdeLagrangian_apply
    (q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q))
    (R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U))
    (u : EuclideanSpace ℝ (Fin d_U)) (m : EuclideanSpace ℝ (Fin d_M))
    (V : Matrix (Fin d_U) (Fin d_Q) ℝ) (i : Fin d_Q) :
    pdeLagrangian q R u m V i =
      componentLagrangian q R i u m (WithLp.toLp 2 (V.col i)) := by
  simp [pdeLagrangian, componentLagrangian, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    PiLp.inner_apply, mul_comm]

/-- Whenever the state residual vanishes (`R u m = 0`), the PDE Lagrangian collapses identically to
the output `q u` for every adjoint matrix `V`. -/
theorem pdeLagrangian_eq_of_residual_eq_zero
    (q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q))
    {R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)}
    {u : EuclideanSpace ℝ (Fin d_U)} {m : EuclideanSpace ℝ (Fin d_M)}
    (hR : R u m = 0) (V : Matrix (Fin d_U) (Fin d_Q) ℝ) :
    pdeLagrangian q R u m V = q u := by
  simp [pdeLagrangian, hR]

/-- On an implicit PDE solution `u`, the PDE Lagrangian along `(u m, m)` equals the composite
parameter-to-output mapping `parametricOutputMap q u m` for every adjoint matrix `V`. -/
theorem pdeLagrangian_eq_parametricOutputMap
    (q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q))
    {R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)}
    {u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)}
    (hu : IsImplicitPDESolution R u) (m : EuclideanSpace ℝ (Fin d_M))
    (V : Matrix (Fin d_U) (Fin d_Q) ℝ) :
    pdeLagrangian q R (u m) m V = parametricOutputMap q u m :=
  pdeLagrangian_eq_of_residual_eq_zero q (hu m) V

end ImplicitPDE

section AdjointVariation

open scoped Matrix.Norms.Frobenius

private noncomputable def adjointActionCLM {d_U d_Q : ℕ} (r : EuclideanSpace ℝ (Fin d_U)) :
    Matrix (Fin d_U) (Fin d_Q) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d_Q) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W ↦ Wᵀ.toEuclideanLin r
      map_add' := fun W₁ W₂ ↦ by simp [Matrix.transpose_add]
      map_smul' := fun c W ↦ by simp [Matrix.transpose_smul] }

private lemma hasFDerivAt_pdeLagrangian_adjoint {d_U d_M d_Q : ℕ}
    (q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q))
    (R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U))
    (u : EuclideanSpace ℝ (Fin d_U)) (m : EuclideanSpace ℝ (Fin d_M))
    (V : Matrix (Fin d_U) (Fin d_Q) ℝ) :
    HasFDerivAt (fun V' ↦ pdeLagrangian q R u m V') (adjointActionCLM (R u m)) V :=
  (adjointActionCLM (R u m)).hasFDerivAt.const_add (q u)

/-- For a nonempty output space (`0 < d_Q`), stationarity of the PDE Lagrangian with respect to the
adjoint matrix `V` (measured in the Frobenius matrix norm) is equivalent to the PDE state equation
`R u m = 0`. -/
theorem fderiv_pdeLagrangian_adjoint_eq_zero_iff {d_U d_M d_Q : ℕ} [NeZero d_Q]
    (q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q))
    (R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U))
    (u : EuclideanSpace ℝ (Fin d_U)) (m : EuclideanSpace ℝ (Fin d_M))
    (V : Matrix (Fin d_U) (Fin d_Q) ℝ) :
    fderiv ℝ (fun V' ↦ pdeLagrangian q R u m V') V = 0 ↔ R u m = 0 := by
  rw [(hasFDerivAt_pdeLagrangian_adjoint q R u m V).fderiv]
  constructor
  · intro h0
    ext k
    have i₀ : Fin d_Q := ⟨0, NeZero.pos d_Q⟩
    have happ := congr_arg (fun L ↦ L (Matrix.single k i₀ 1) i₀) h0
    simpa [adjointActionCLM, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_single, Matrix.single_apply] using happ
  · intro hR
    ext W i
    simp [adjointActionCLM, hR]

end AdjointVariation

/-! ### 2. Linearized operators and the state-adjoint equation -/

/-- The canonical matrix representation of a continuous linear map between finite-dimensional real
Euclidean spaces with respect to the standard orthonormal bases. -/
noncomputable def clmMatrix {d₁ d₂ : ℕ}
    (L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    Matrix (Fin d₂) (Fin d₁) ℝ :=
  fun i j ↦ L (EuclideanSpace.single j 1) i

lemma clmMatrix_def {d₁ d₂ : ℕ}
    (L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    clmMatrix L = fun i j ↦ L (EuclideanSpace.single j 1) i := by rfl

@[simp, grind =] lemma clmMatrix_apply {d₁ d₂ : ℕ}
    (L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) (i : Fin d₂) (j : Fin d₁) :
    clmMatrix L i j = L (EuclideanSpace.single j 1) i := by rfl

@[simp] lemma toEuclideanLin_clmMatrix {d₁ d₂ : ℕ}
    (L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    (clmMatrix L).toEuclideanLin = L.toLinearMap := by
  ext x i
  have hx : x = ∑ j : Fin d₁, x j • EuclideanSpace.single j 1 := by
    ext j; simp [Finset.sum_apply, PiLp.ofLp_single, Pi.single_apply]
  conv_rhs => rw [hx]
  simp [clmMatrix_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm, map_sum,
    map_smul, Finset.sum_apply]

/-- Identification of `clmMatrix` with `Matrix.toEuclideanLin.symm` on the underlying linear map. -/
theorem clmMatrix_eq_toEuclideanLin_symm {d₁ d₂ : ℕ}
    (L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    clmMatrix L = Matrix.toEuclideanLin.symm L.toLinearMap :=
  Matrix.toEuclideanLin.injective (by simp)

lemma toEuclideanLin_clmMatrix_apply {d₁ d₂ : ℕ}
    (L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂))
    (x : EuclideanSpace ℝ (Fin d₁)) :
    (clmMatrix L).toEuclideanLin x = L x := by rw [toEuclideanLin_clmMatrix]; rfl

@[simp] lemma clmMatrix_toContinuousLinearMap {d₁ d₂ : ℕ} (M : Matrix (Fin d₂) (Fin d₁) ℝ) :
    clmMatrix (LinearMap.toContinuousLinearMap M.toEuclideanLin) = M := by
  simp [clmMatrix_eq_toEuclideanLin_symm]

@[simp] lemma clmMatrix_zero {d₁ d₂ : ℕ} :
    clmMatrix (0 : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) = 0 := by rfl

@[simp] lemma clmMatrix_id {d : ℕ} :
    clmMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) = 1 := by
  simp [clmMatrix_eq_toEuclideanLin_symm]

@[simp] lemma clmMatrix_add {d₁ d₂ : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    clmMatrix (L₁ + L₂) = clmMatrix L₁ + clmMatrix L₂ := by rfl

@[simp] lemma clmMatrix_neg {d₁ d₂ : ℕ}
    (L : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    clmMatrix (-L) = -clmMatrix L := by rfl

@[simp] lemma clmMatrix_sub {d₁ d₂ : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    clmMatrix (L₁ - L₂) = clmMatrix L₁ - clmMatrix L₂ := by rfl

@[simp] lemma clmMatrix_comp {d₁ d₂ d₃ : ℕ}
    (L₂ : EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin d₃))
    (L₁ : EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin d₂)) :
    clmMatrix (L₂.comp L₁) = clmMatrix L₂ * clmMatrix L₁ := by
  simp [clmMatrix_eq_toEuclideanLin_symm, Matrix.toLpLin_symm_comp (q := 2)]

section LinearizedOperators

variable {d_U d_M d_Q : ℕ}

/-- Linearized PDE state operator `A = ∂R/∂u` at `(u, m)`, represented as a `d_U × d_U` matrix. -/
noncomputable def stateJacobian
    (R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U))
    (u : EuclideanSpace ℝ (Fin d_U)) (m : EuclideanSpace ℝ (Fin d_M)) :
    Matrix (Fin d_U) (Fin d_U) ℝ :=
  clmMatrix (fderiv ℝ (fun u' ↦ R u' m) u)

lemma stateJacobian_def
    (R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U))
    (u : EuclideanSpace ℝ (Fin d_U)) (m : EuclideanSpace ℝ (Fin d_M)) :
    stateJacobian R u m = clmMatrix (fderiv ℝ (fun u' ↦ R u' m) u) := by rfl

/-- Linearized PDE parameter-residual operator `C = ∂R/∂m` at `(u, m)`, represented as a
`d_U × d_M` matrix. -/
noncomputable def paramResidualJacobian
    (R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U))
    (u : EuclideanSpace ℝ (Fin d_U)) (m : EuclideanSpace ℝ (Fin d_M)) :
    Matrix (Fin d_U) (Fin d_M) ℝ :=
  clmMatrix (fderiv ℝ (fun m' ↦ R u m') m)

lemma paramResidualJacobian_def
    (R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U))
    (u : EuclideanSpace ℝ (Fin d_U)) (m : EuclideanSpace ℝ (Fin d_M)) :
    paramResidualJacobian R u m = clmMatrix (fderiv ℝ (fun m' ↦ R u m') m) := by rfl

/-- Linearized output-to-state sensitivity operator `B = ∂q/∂u` at `u`, represented as a
`d_Q × d_U` matrix. -/
noncomputable def outputStateJacobian
    (q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q))
    (u : EuclideanSpace ℝ (Fin d_U)) : Matrix (Fin d_Q) (Fin d_U) ℝ :=
  clmMatrix (fderiv ℝ q u)

lemma outputStateJacobian_def
    (q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q))
    (u : EuclideanSpace ℝ (Fin d_U)) :
    outputStateJacobian q u = clmMatrix (fderiv ℝ q u) := by rfl

/-- Fréchet derivative of the PDE Lagrangian with respect to the state variable `u`: its matrix
representation is `B + Vᵀ * A`, where `B = outputStateJacobian q u` and `A = stateJacobian R u m`.
-/
theorem fderiv_pdeLagrangian_state
    {q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q)}
    {R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)}
    {u : EuclideanSpace ℝ (Fin d_U)} {m : EuclideanSpace ℝ (Fin d_M)}
    (hq : DifferentiableAt ℝ q u) (hR : DifferentiableAt ℝ (fun u' ↦ R u' m) u)
    (V : Matrix (Fin d_U) (Fin d_Q) ℝ) :
    (fderiv ℝ (fun u' ↦ pdeLagrangian q R u' m V) u).toLinearMap =
      (outputStateJacobian q u + Vᵀ * stateJacobian R u m).toEuclideanLin ∧
    clmMatrix (fderiv ℝ (fun u' ↦ pdeLagrangian q R u' m V) u) =
      outputStateJacobian q u + Vᵀ * stateJacobian R u m := by
  let LV : EuclideanSpace ℝ (Fin d_U) →L[ℝ] EuclideanSpace ℝ (Fin d_Q) :=
    LinearMap.toContinuousLinearMap Vᵀ.toEuclideanLin
  have hderiv : HasFDerivAt (fun u' ↦ pdeLagrangian q R u' m V)
      (fderiv ℝ q u + LV.comp (fderiv ℝ (fun u' ↦ R u' m) u)) u :=
    hq.hasFDerivAt.add (LV.hasFDerivAt.comp u hR.hasFDerivAt)
  have hmat : clmMatrix (fderiv ℝ (fun u' ↦ pdeLagrangian q R u' m V) u) =
      outputStateJacobian q u + Vᵀ * stateJacobian R u m := by
    rw [hderiv.fderiv, clmMatrix_add, clmMatrix_comp]
    simp [LV, outputStateJacobian, stateJacobian]
  exact ⟨by rw [← toEuclideanLin_clmMatrix, hmat], hmat⟩

/-- Partial Fréchet derivative of the PDE Lagrangian with respect to the parameter variable `m`
(holding `u` and `V` fixed): its matrix representation is `Vᵀ * C`, where
`C = paramResidualJacobian R u m`. -/
theorem fderiv_pdeLagrangian_param
    (q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q))
    {R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)}
    {u : EuclideanSpace ℝ (Fin d_U)} {m : EuclideanSpace ℝ (Fin d_M)}
    (hR : DifferentiableAt ℝ (fun m' ↦ R u m') m) (V : Matrix (Fin d_U) (Fin d_Q) ℝ) :
    (fderiv ℝ (fun m' ↦ pdeLagrangian q R u m' V) m).toLinearMap =
      (Vᵀ * paramResidualJacobian R u m).toEuclideanLin ∧
    clmMatrix (fderiv ℝ (fun m' ↦ pdeLagrangian q R u m' V) m) =
      Vᵀ * paramResidualJacobian R u m := by
  let LV : EuclideanSpace ℝ (Fin d_U) →L[ℝ] EuclideanSpace ℝ (Fin d_Q) :=
    LinearMap.toContinuousLinearMap Vᵀ.toEuclideanLin
  have hderiv : HasFDerivAt (fun m' ↦ pdeLagrangian q R u m' V)
      (LV.comp (fderiv ℝ (fun m' ↦ R u m') m)) m :=
    (LV.hasFDerivAt.comp m hR.hasFDerivAt).const_add (q u)
  have hmat : clmMatrix (fderiv ℝ (fun m' ↦ pdeLagrangian q R u m' V) m) =
      Vᵀ * paramResidualJacobian R u m := by
    rw [hderiv.fderiv, clmMatrix_comp]
    simp [LV, paramResidualJacobian]
  exact ⟨by rw [← toEuclideanLin_clmMatrix, hmat], hmat⟩

/-- The state-adjoint matrix equation `B + Vᵀ * A = 0` annihilating the state variation of the PDE
Lagrangian. -/
def IsAdjointMatrix
    (B : Matrix (Fin d_Q) (Fin d_U) ℝ) (A : Matrix (Fin d_U) (Fin d_U) ℝ)
    (V : Matrix (Fin d_U) (Fin d_Q) ℝ) : Prop :=
  B + Vᵀ * A = 0

lemma isAdjointMatrix_def
    (B : Matrix (Fin d_Q) (Fin d_U) ℝ) (A : Matrix (Fin d_U) (Fin d_U) ℝ)
    (V : Matrix (Fin d_U) (Fin d_Q) ℝ) :
    IsAdjointMatrix B A V = (B + Vᵀ * A = 0) := by rfl

@[simp, grind =]
lemma isAdjointMatrix_iff
    {B : Matrix (Fin d_Q) (Fin d_U) ℝ} {A : Matrix (Fin d_U) (Fin d_U) ℝ}
    {V : Matrix (Fin d_U) (Fin d_Q) ℝ} :
    IsAdjointMatrix B A V ↔ B + Vᵀ * A = 0 := by rfl

/-- When the linearized PDE state operator `A` is invertible (`IsUnit A`), the adjoint matrix
equation `B + Vᵀ * A = 0` holds if and only if `Vᵀ = -(B * A⁻¹)`. -/
theorem isAdjointMatrix_iff_transpose_eq
    {B : Matrix (Fin d_Q) (Fin d_U) ℝ} {A : Matrix (Fin d_U) (Fin d_U) ℝ}
    (hA : IsUnit A) (V : Matrix (Fin d_U) (Fin d_Q) ℝ) :
    IsAdjointMatrix B A V ↔ Vᵀ = -(B * A⁻¹) := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  rw [isAdjointMatrix_iff]
  constructor
  · intro h
    calc
      Vᵀ = Vᵀ * A * A⁻¹ := (Matrix.mul_nonsing_inv_cancel_right A Vᵀ hdet).symm
      _ = (-B) * A⁻¹ := by rw [eq_neg_of_add_eq_zero_right h]
      _ = -(B * A⁻¹) := Matrix.neg_mul B A⁻¹
  · intro hV
    rw [hV, Matrix.neg_mul, Matrix.mul_assoc, A.nonsing_inv_mul hdet, Matrix.mul_one,
      add_neg_cancel]

/-- When `A` is invertible (`IsUnit A`), `IsAdjointMatrix B A V` holds if and only if
`V = -((A⁻¹)ᵀ * Bᵀ)`. -/
theorem isAdjointMatrix_iff_eq
    {B : Matrix (Fin d_Q) (Fin d_U) ℝ} {A : Matrix (Fin d_U) (Fin d_U) ℝ}
    (hA : IsUnit A) (V : Matrix (Fin d_U) (Fin d_Q) ℝ) :
    IsAdjointMatrix B A V ↔ V = -((A⁻¹)ᵀ * Bᵀ) := by
  rw [isAdjointMatrix_iff_transpose_eq hA V]
  constructor
  · intro h
    simpa [Matrix.transpose_neg, Matrix.transpose_mul] using congr_arg Matrix.transpose h
  · intro h
    rw [h, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose]

end LinearizedOperators

/-! ### 3. Implicit adjoint Jacobian, forward/transpose actions, and Gauss-Newton invariance -/

private lemma isInvertible_of_isUnit_clmMatrix {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hA : IsUnit (clmMatrix L)) : L.IsInvertible := by
  have hdet : IsUnit (clmMatrix L).det := (clmMatrix L).isUnit_iff_isUnit_det.mp hA
  let Linv : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap ((clmMatrix L)⁻¹).toEuclideanLin
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := Linv) ?_ ?_
  · apply ContinuousLinearMap.ext; intro x
    have hmul : clmMatrix (L.comp Linv) = 1 := by
      rw [clmMatrix_comp, clmMatrix_toContinuousLinearMap, (clmMatrix L).mul_nonsing_inv hdet]
    have hx := toEuclideanLin_clmMatrix_apply (L.comp Linv) x
    rw [hmul, Matrix.toLpLin_one, LinearMap.id_apply] at hx; exact hx.symm
  · apply ContinuousLinearMap.ext; intro x
    have hmul : clmMatrix (Linv.comp L) = 1 := by
      rw [clmMatrix_comp, clmMatrix_toContinuousLinearMap, (clmMatrix L).nonsing_inv_mul hdet]
    have hx := toEuclideanLin_clmMatrix_apply (Linv.comp L) x
    rw [hmul, Matrix.toLpLin_one, LinearMap.id_apply] at hx; exact hx.symm

section AdjointJacobianCalculus

variable {d_U d_M d_Q : ℕ}
  {q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q)}
  {R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)}
  {u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)}
  {m : EuclideanSpace ℝ (Fin d_M)}

/-- Implicit differentiation of the PDE state relation: if `R (u m') m' = 0` for `m'` near `m`,
`(u', m') ↦ R u' m'` is differentiable at `(u m, m)`, `u` is differentiable at `m`, and the
linearized state operator `A = stateJacobian R (u m) m` is invertible, then the state Jacobian is
`-(A⁻¹ * C)`, where `C = paramResidualJacobian R (u m) m`. -/
theorem clmMatrix_fderiv_implicit_state
    (hsol : (fun m' ↦ R (u m') m') =ᶠ[𝓝 m] 0)
    (hR : DifferentiableAt ℝ (Function.uncurry R) (u m, m))
    (hu : DifferentiableAt ℝ u m)
    (hA : IsUnit (stateJacobian R (u m) m)) :
    clmMatrix (fderiv ℝ u m) = -(stateJacobian R (u m) m)⁻¹ * paramResidualJacobian R (u m) m := by
  let L := fderiv ℝ (Function.uncurry R) (u m, m)
  have hinl : HasFDerivAt (fun u' ↦ (u', m)) (.inl ℝ _ _) (u m) :=
    (hasFDerivAt_id (u m)).prodMk (hasFDerivAt_const m (u m))
  have hRu : HasFDerivAt (fun u' ↦ R u' m) (L.comp (.inl ℝ _ _)) (u m) :=
    HasFDerivAt.comp (u m) (g := Function.uncurry R) hR.hasFDerivAt hinl
  have hinr : HasFDerivAt (fun m' ↦ (u m, m')) (.inr ℝ _ _) m :=
    (hasFDerivAt_const (u m) m).prodMk (hasFDerivAt_id m)
  have hRm : HasFDerivAt (fun m' ↦ R (u m) m') (L.comp (.inr ℝ _ _)) m :=
    HasFDerivAt.comp m (g := Function.uncurry R) hR.hasFDerivAt hinr
  have hcomp : HasFDerivAt (fun m' ↦ R (u m') m')
      (L.comp ((fderiv ℝ u m).prod (ContinuousLinearMap.id ℝ _))) m :=
    HasFDerivAt.comp m (g := Function.uncurry R) (f := fun m' ↦ (u m', m'))
      hR.hasFDerivAt (hu.hasFDerivAt.prodMk (hasFDerivAt_id m))
  have hLeq : L.comp ((fderiv ℝ u m).prod (ContinuousLinearMap.id ℝ _)) = 0 :=
    hcomp.unique ((hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin d_U)) m).congr_of_eventuallyEq hsol)
  have hsum : (L.comp (.inl ℝ _ _)).comp (fderiv ℝ u m) + L.comp (.inr ℝ _ _) = 0 := by
    apply ContinuousLinearMap.ext; intro v
    have hv : L (fderiv ℝ u m v, v) = 0 := by
      simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using
        congr_arg (fun T ↦ T v) hLeq
    have hsplit : (L.comp (.inl ℝ _ _)) (fderiv ℝ u m v) + (L.comp (.inr ℝ _ _)) v =
        L (fderiv ℝ u m v, v) := L.comp_inl_add_comp_inr (fderiv ℝ u m v, v)
    change ((L.comp (.inl ℝ _ _)).comp (fderiv ℝ u m)) v + (L.comp (.inr ℝ _ _)) v = 0
    rw [ContinuousLinearMap.comp_apply, hsplit, hv]
  have hmat_sum : stateJacobian R (u m) m * clmMatrix (fderiv ℝ u m) +
      paramResidualJacobian R (u m) m = 0 := by
    have hcm := congr_arg clmMatrix hsum
    rwa [clmMatrix_add, clmMatrix_comp, clmMatrix_zero, ← hRu.fderiv, ← hRm.fderiv] at hcm
  have hdet : IsUnit (stateJacobian R (u m) m).det :=
    (stateJacobian R (u m) m).isUnit_iff_isUnit_det.mp hA
  calc
    clmMatrix (fderiv ℝ u m)
      = (stateJacobian R (u m) m)⁻¹ * (stateJacobian R (u m) m * clmMatrix (fderiv ℝ u m)) :=
        (Matrix.nonsing_inv_mul_cancel_left (stateJacobian R (u m) m) _ hdet).symm
    _ = (stateJacobian R (u m) m)⁻¹ * (-paramResidualJacobian R (u m) m) := by
        rw [eq_neg_of_add_eq_zero_left hmat_sum]
    _ = -(stateJacobian R (u m) m)⁻¹ * paramResidualJacobian R (u m) m := by
        rw [Matrix.mul_neg, Matrix.neg_mul]

/-- Lagrangian form of the implicit parameter-to-output Jacobian: when `V` solves the adjoint
equation `IsAdjointMatrix (outputStateJacobian q (u m)) (stateJacobian R (u m) m) V`, the Jacobian
of `parametricOutputMap q u` at `m` equals `Vᵀ * paramResidualJacobian R (u m) m`. -/
theorem clmMatrix_fderiv_parametricOutputMap_eq_transpose_mul
    {V : Matrix (Fin d_U) (Fin d_Q) ℝ}
    (hsol : (fun m' ↦ R (u m') m') =ᶠ[𝓝 m] 0)
    (hR : DifferentiableAt ℝ (Function.uncurry R) (u m, m))
    (hu : DifferentiableAt ℝ u m) (hq : DifferentiableAt ℝ q (u m))
    (hA : IsUnit (stateJacobian R (u m) m))
    (hV : IsAdjointMatrix (outputStateJacobian q (u m)) (stateJacobian R (u m) m) V) :
    clmMatrix (fderiv ℝ (parametricOutputMap q u) m) =
      Vᵀ * paramResidualJacobian R (u m) m := by
  have hVT : Vᵀ = -(outputStateJacobian q (u m) * (stateJacobian R (u m) m)⁻¹) :=
    (isAdjointMatrix_iff_transpose_eq hA V).mp hV
  have hchain : fderiv ℝ (parametricOutputMap q u) m = (fderiv ℝ q (u m)).comp (fderiv ℝ u m) :=
    fderiv_comp m hq hu
  rw [hchain, clmMatrix_comp, clmMatrix_fderiv_implicit_state hsol hR hu hA,
    ← outputStateJacobian_def, hVT]
  simp [Matrix.mul_assoc]

/-- Closed-form adjoint representation of the implicit parameter-to-output Jacobian:
`clmMatrix (fderiv ℝ (parametricOutputMap q u) m) = -(B * A⁻¹ * C)`. -/
theorem clmMatrix_fderiv_parametricOutputMap
    (hsol : (fun m' ↦ R (u m') m') =ᶠ[𝓝 m] 0)
    (hR : DifferentiableAt ℝ (Function.uncurry R) (u m, m))
    (hu : DifferentiableAt ℝ u m) (hq : DifferentiableAt ℝ q (u m))
    (hA : IsUnit (stateJacobian R (u m) m)) :
    clmMatrix (fderiv ℝ (parametricOutputMap q u) m) =
      -(outputStateJacobian q (u m) * (stateJacobian R (u m) m)⁻¹ *
        paramResidualJacobian R (u m) m) := by
  let A := stateJacobian R (u m) m
  let B := outputStateJacobian q (u m)
  let V : Matrix (Fin d_U) (Fin d_Q) ℝ := -((A⁻¹)ᵀ * Bᵀ)
  have hV : IsAdjointMatrix B A V := (isAdjointMatrix_iff_eq hA V).mpr rfl
  have hVT : Vᵀ = -(B * A⁻¹) := (isAdjointMatrix_iff_transpose_eq hA V).mp hV
  rw [clmMatrix_fderiv_parametricOutputMap_eq_transpose_mul hsol hR hu hq hA hV, hVT,
    Matrix.neg_mul]

/-- Global specialization of `clmMatrix_fderiv_parametricOutputMap` when `IsImplicitPDESolution R u`
holds everywhere on `EuclideanSpace ℝ (Fin d_M)`. -/
theorem clmMatrix_fderiv_parametricOutputMap_of_solution
    (hsol : IsImplicitPDESolution R u)
    (hR : DifferentiableAt ℝ (Function.uncurry R) (u m, m))
    (hu : DifferentiableAt ℝ u m) (hq : DifferentiableAt ℝ q (u m))
    (hA : IsUnit (stateJacobian R (u m) m)) :
    clmMatrix (fderiv ℝ (parametricOutputMap q u) m) =
      -(outputStateJacobian q (u m) * (stateJacobian R (u m) m)⁻¹ *
        paramResidualJacobian R (u m) m) :=
  clmMatrix_fderiv_parametricOutputMap (Eventually.of_forall hsol) hR hu hq hA

/-- Forward directional action of the implicit parameter-to-output Jacobian on a parameter
perturbation `mHat`: `fderiv ℝ (parametricOutputMap q u) m mHat = (-(B * A⁻¹ * C)) mHat`. -/
theorem fderiv_parametricOutputMap_apply
    (hsol : (fun m' ↦ R (u m') m') =ᶠ[𝓝 m] 0)
    (hR : DifferentiableAt ℝ (Function.uncurry R) (u m, m))
    (hu : DifferentiableAt ℝ u m) (hq : DifferentiableAt ℝ q (u m))
    (hA : IsUnit (stateJacobian R (u m) m))
    (mHat : EuclideanSpace ℝ (Fin d_M)) :
    fderiv ℝ (parametricOutputMap q u) m mHat =
      (-(outputStateJacobian q (u m) * (stateJacobian R (u m) m)⁻¹ *
        paramResidualJacobian R (u m) m)).toEuclideanLin mHat := by
  rw [← toEuclideanLin_clmMatrix_apply, clmMatrix_fderiv_parametricOutputMap hsol hR hu hq hA]

/-- Transpose action of the implicit parameter-to-output Jacobian on an output vector `qHat`:
`(∇_m q)ᵀ qHat = (-(Cᵀ * (A⁻¹)ᵀ * Bᵀ)) qHat`. -/
theorem transpose_fderiv_parametricOutputMap_apply
    (hsol : (fun m' ↦ R (u m') m') =ᶠ[𝓝 m] 0)
    (hR : DifferentiableAt ℝ (Function.uncurry R) (u m, m))
    (hu : DifferentiableAt ℝ u m) (hq : DifferentiableAt ℝ q (u m))
    (hA : IsUnit (stateJacobian R (u m) m))
    (qHat : EuclideanSpace ℝ (Fin d_Q)) :
    (clmMatrix (fderiv ℝ (parametricOutputMap q u) m))ᵀ.toEuclideanLin qHat =
      (-((paramResidualJacobian R (u m) m)ᵀ * ((stateJacobian R (u m) m)⁻¹)ᵀ *
        (outputStateJacobian q (u m))ᵀ)).toEuclideanLin qHat := by
  rw [clmMatrix_fderiv_parametricOutputMap hsol hR hu hq hA]
  congr 2
  simp [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Gauss-Newton sign-invariance identity: in the active-subspace Gram matrix `(∇_m q)ᵀ (∇_m q)`,
the minus sign in `∇_m q = -(B * A⁻¹ * C)` cancels identically, yielding both
`(B * A⁻¹ * C)ᵀ * (B * A⁻¹ * C)` and `Cᵀ * (A⁻¹)ᵀ * Bᵀ * B * A⁻¹ * C`. -/
theorem gaussNewtonMatrix_parametricOutputMap
    (hsol : (fun m' ↦ R (u m') m') =ᶠ[𝓝 m] 0)
    (hR : DifferentiableAt ℝ (Function.uncurry R) (u m, m))
    (hu : DifferentiableAt ℝ u m) (hq : DifferentiableAt ℝ q (u m))
    (hA : IsUnit (stateJacobian R (u m) m)) :
    let J := clmMatrix (fderiv ℝ (parametricOutputMap q u) m)
    let A := stateJacobian R (u m) m
    let B := outputStateJacobian q (u m)
    let C := paramResidualJacobian R (u m) m
    Jᵀ * J = (B * A⁻¹ * C)ᵀ * (B * A⁻¹ * C) ∧
      Jᵀ * J = Cᵀ * (A⁻¹)ᵀ * Bᵀ * B * A⁻¹ * C := by
  dsimp only
  rw [clmMatrix_fderiv_parametricOutputMap hsol hR hu hq hA, Matrix.transpose_neg,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  refine ⟨rfl, ?_⟩
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

end AdjointJacobianCalculus

/-! ### 4. Implicit Function Theorem existence and adjoint Jacobian corollary -/

/-- Local existence, differentiability, and adjoint Jacobian theorem for implicit PDE maps: if
`(u₀, m₀)` satisfies `R u₀ m₀ = 0`, `Function.uncurry R` is `C¹` at `(u₀, m₀)`, and the linearized
PDE state operator `stateJacobian R u₀ m₀` is invertible (`IsUnit`), then there exists a local
solution map `u` near `m₀` with `u m₀ = u₀`, `R (u m) m = 0` for `m` near `m₀`,
`DifferentiableAt ℝ u m₀`, and `clmMatrix (fderiv ℝ (parametricOutputMap q u) m₀) =
-(outputStateJacobian q u₀ * (stateJacobian R u₀ m₀)⁻¹ * paramResidualJacobian R u₀ m₀)` for every
output functional `q` differentiable at `u₀`. -/
theorem exists_local_implicit_pde_solution_adjoint_jacobian {d_U d_M d_Q : ℕ}
    {R : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U)}
    {q : EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_Q)}
    {u₀ : EuclideanSpace ℝ (Fin d_U)} {m₀ : EuclideanSpace ℝ (Fin d_M)}
    (hR₀ : R u₀ m₀ = 0) (hR_smooth : ContDiffAt ℝ 1 (Function.uncurry R) (u₀, m₀))
    (hA : IsUnit (stateJacobian R u₀ m₀)) (hq : DifferentiableAt ℝ q u₀) :
    ∃ u : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_U),
      u m₀ = u₀ ∧ ((fun m ↦ R (u m) m) =ᶠ[𝓝 m₀] 0) ∧ DifferentiableAt ℝ u m₀ ∧
      clmMatrix (fderiv ℝ (parametricOutputMap q u) m₀) =
        -(outputStateJacobian q u₀ * (stateJacobian R u₀ m₀)⁻¹ *
          paramResidualJacobian R u₀ m₀) := by
  let F : EuclideanSpace ℝ (Fin d_M) × EuclideanSpace ℝ (Fin d_U) → EuclideanSpace ℝ (Fin d_U) :=
    fun p ↦ R p.2 p.1
  have hswap : ContDiffAt ℝ 1
      (Prod.swap : EuclideanSpace ℝ (Fin d_M) × EuclideanSpace ℝ (Fin d_U) →
        EuclideanSpace ℝ (Fin d_U) × EuclideanSpace ℝ (Fin d_M)) (m₀, u₀) :=
    (contDiff_snd.prodMk contDiff_fst).contDiffAt
  have hF_smooth : ContDiffAt ℝ 1 F (m₀, u₀) :=
    ContDiffAt.comp (g := Function.uncurry R) (m₀, u₀) hR_smooth hswap
  have hF_strict : HasStrictFDerivAt F (fderiv ℝ F (m₀, u₀)) (m₀, u₀) :=
    hF_smooth.hasStrictFDerivAt_fderiv one_ne_zero
  have hinr : HasFDerivAt (fun u' ↦ (m₀, u')) (.inr ℝ _ _) u₀ :=
    (hasFDerivAt_const m₀ u₀).prodMk (hasFDerivAt_id u₀)
  have hFu : HasFDerivAt (fun u' ↦ R u' m₀) ((fderiv ℝ F (m₀, u₀)).comp (.inr ℝ _ _)) u₀ :=
    HasFDerivAt.comp u₀ (g := F) hF_strict.hasFDerivAt hinr
  have hA_eq : clmMatrix ((fderiv ℝ F (m₀, u₀)).comp (.inr ℝ _ _)) = stateJacobian R u₀ m₀ := by
    rw [stateJacobian_def, hFu.fderiv]
  have hinv : ((fderiv ℝ F (m₀, u₀)).comp (.inr ℝ _ _)).IsInvertible :=
    isInvertible_of_isUnit_clmMatrix (hA_eq.symm ▸ hA)
  let u := hF_strict.implicitFunctionOfProdDomain hinv
  have hu_at : u m₀ = u₀ :=
    (hF_strict.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.mp rfl
  have hu_sol : (fun m ↦ R (u m) m) =ᶠ[𝓝 m₀] 0 := by
    filter_upwards [hF_strict.eventually_apply_implicitFunctionOfProdDomain hinv] with m hm
    simpa [F, hR₀] using hm
  have hu_diff : DifferentiableAt ℝ u m₀ :=
    (hF_strict.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.differentiableAt
  have hR_diff : DifferentiableAt ℝ (Function.uncurry R) (u m₀, m₀) :=
    hu_at.symm ▸ hR_smooth.differentiableAt one_ne_zero
  refine ⟨u, hu_at, hu_sol, hu_diff, ?_⟩
  simpa [hu_at] using
    clmMatrix_fderiv_parametricOutputMap hu_sol hR_diff hu_diff (hu_at.symm ▸ hq) (hu_at.symm ▸ hA)

/-! ### 5. Smooth 2×2 positive-definite counterexample to the unnegated formula `B * A⁻¹ * C` -/

/-- The `2 × 2` discrete 1D Dirichlet Laplacian stiffness matrix `[[2, -1], [-1, 2]]`. -/
def ellipticStiffness2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]

lemma ellipticStiffness2_def : ellipticStiffness2 = Matrix.of ![![2, -1], ![-1, 2]] := by rfl

@[simp, grind =] lemma ellipticStiffness2_apply (i j : Fin 2) :
    ellipticStiffness2 i j = ![![2, -1], ![-1, 2]] i j := by rfl

/-- `ellipticStiffness2` is symmetric positive definite (`Matrix.PosDef`). -/
theorem posDef_ellipticStiffness2 : ellipticStiffness2.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [ellipticStiffness2]
  · intro x hx
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h]
    have hquad : star x ⬝ᵥ (ellipticStiffness2 *ᵥ x) = (x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec, ellipticStiffness2]; ring
    rw [hquad]
    rcases hne with h0 | h1
    · have hsq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0; positivity
    · have hsq : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1; positivity

/-- `ellipticStiffness2` has determinant `3` and is invertible (`IsUnit`). -/
theorem isUnit_ellipticStiffness2 : IsUnit ellipticStiffness2 := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : ellipticStiffness2.det = 3 := by
    simp [Matrix.det_fin_two, ellipticStiffness2]; norm_num
  rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)

private lemma neg_toEuclideanLin_single_zero_ne {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM00 : M 0 0 ≠ 0) :
    (-M).toEuclideanLin (EuclideanSpace.single 0 1) ≠
      M.toEuclideanLin (EuclideanSpace.single 0 1) := by
  intro heq
  let LM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap M.toEuclideanLin
  have hneg : clmMatrix (-LM) 0 0 = -M 0 0 := by simp [LM]
  have hpos : clmMatrix LM 0 0 = M 0 0 := by simp [LM]
  rw [clmMatrix_apply, neg_apply] at hneg; rw [clmMatrix_apply] at hpos
  have heval : (-LM (EuclideanSpace.single 0 1)) 0 = LM (EuclideanSpace.single 0 1) 0 := by
    simpa [LM] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  exact hM00 (by linarith [hneg, hpos, heval])

/-- Smooth `2 × 2` elliptic counterexample showing that the unnegated expression `B * A⁻¹ * C`
differs by a minus sign from the true parameter-to-output Jacobian, as well as in its forward and
transpose actions: for `R u m = A u - m` with `A = ellipticStiffness2`, `u m = A⁻¹ m`, and
`q u = u`, every standing smoothness, residual, and invertibility hypothesis holds, while
`clmMatrix (fderiv ℝ (parametricOutputMap q u) m) = A⁻¹` and
`B * A⁻¹ * C = -A⁻¹ ≠ clmMatrix (fderiv ℝ (parametricOutputMap q u) m)`. -/
theorem erratum_adjoint_jacobian_sign_counterexample (m : EuclideanSpace ℝ (Fin 2)) :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := ellipticStiffness2
    let R : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u m' ↦ A₀.toEuclideanLin u - m'
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun m' ↦ (A₀⁻¹).toEuclideanLin m'
    let q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let A := stateJacobian R (u m) m
    let B := outputStateJacobian q (u m)
    let C := paramResidualJacobian R (u m) m
    A₀.PosDef ∧ IsUnit A ∧ ContDiff ℝ ⊤ (Function.uncurry R) ∧ ContDiff ℝ ⊤ u ∧ ContDiff ℝ ⊤ q ∧
      IsImplicitPDESolution R u ∧
      clmMatrix (fderiv ℝ (parametricOutputMap q u) m) = A₀⁻¹ ∧
      B * A⁻¹ * C = -A₀⁻¹ ∧
      B * A⁻¹ * C ≠ clmMatrix (fderiv ℝ (parametricOutputMap q u) m) ∧
      (∃ mHat : EuclideanSpace ℝ (Fin 2),
        (B * A⁻¹ * C).toEuclideanLin mHat ≠ fderiv ℝ (parametricOutputMap q u) m mHat) ∧
      (∃ qHat : EuclideanSpace ℝ (Fin 2),
        (Cᵀ * (A⁻¹)ᵀ * Bᵀ).toEuclideanLin qHat ≠
          (clmMatrix (fderiv ℝ (parametricOutputMap q u) m))ᵀ.toEuclideanLin qHat) := by
  dsimp only
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := ellipticStiffness2
  let LA : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap A₀.toEuclideanLin
  let LAinv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap (A₀⁻¹).toEuclideanLin
  have hdet : IsUnit A₀.det := A₀.isUnit_iff_isUnit_det.mp isUnit_ellipticStiffness2
  have hsol : IsImplicitPDESolution (fun u m' ↦ A₀.toEuclideanLin u - m')
      (fun m' ↦ (A₀⁻¹).toEuclideanLin m') := by
    rw [isImplicitPDESolution_iff]; intro m'
    have hmul : (A₀ * A₀⁻¹).toEuclideanLin m' = m' := by
      rw [A₀.mul_nonsing_inv hdet, Matrix.toLpLin_one, LinearMap.id_apply]
    have hcomp : A₀.toEuclideanLin ((A₀⁻¹).toEuclideanLin m') = (A₀ * A₀⁻¹).toEuclideanLin m' := by
      simp [Matrix.toLpLin_mul_same]
    exact sub_eq_zero.mpr (hcomp.trans hmul)
  have hR_smooth : ContDiff ℝ ⊤
      (Function.uncurry fun u (m' : EuclideanSpace ℝ (Fin 2)) ↦ A₀.toEuclideanLin u - m') := by
    change ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ LA p.1 - p.2)
    exact (LA.contDiff.comp contDiff_fst).sub contDiff_snd
  have hA_eq : stateJacobian (fun u m' ↦ A₀.toEuclideanLin u - m')
      ((A₀⁻¹).toEuclideanLin m) m = A₀ := by
    have hd : HasFDerivAt (fun u' ↦ A₀.toEuclideanLin u' - m) LA ((A₀⁻¹).toEuclideanLin m) :=
      LA.hasFDerivAt.sub_const m
    rw [stateJacobian_def, hd.fderiv, clmMatrix_toContinuousLinearMap]
  have hC_eq : paramResidualJacobian (fun u m' ↦ A₀.toEuclideanLin u - m')
      ((A₀⁻¹).toEuclideanLin m) m = -1 := by
    have hd : HasFDerivAt (fun m' ↦ A₀.toEuclideanLin ((A₀⁻¹).toEuclideanLin m) - m')
        (-ContinuousLinearMap.id ℝ _) m :=
      (hasFDerivAt_id m).const_sub (A₀.toEuclideanLin ((A₀⁻¹).toEuclideanLin m))
    rw [paramResidualJacobian_def, hd.fderiv, clmMatrix_neg, clmMatrix_id]
  have hB_eq : outputStateJacobian (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      ((A₀⁻¹).toEuclideanLin m) = 1 := by
    rw [outputStateJacobian_def, (hasFDerivAt_id _).fderiv, clmMatrix_id]
  have hJ_eq : clmMatrix (fderiv ℝ (parametricOutputMap id (fun m' ↦ (A₀⁻¹).toEuclideanLin m')) m) =
      A₀⁻¹ := by
    change clmMatrix (fderiv ℝ LAinv m) = A₀⁻¹
    rw [LAinv.fderiv, clmMatrix_toContinuousLinearMap]
  have hBAC : outputStateJacobian id ((A₀⁻¹).toEuclideanLin m) *
      (stateJacobian (fun u m' ↦ A₀.toEuclideanLin u - m') ((A₀⁻¹).toEuclideanLin m) m)⁻¹ *
      paramResidualJacobian (fun u m' ↦ A₀.toEuclideanLin u - m') ((A₀⁻¹).toEuclideanLin m) m =
      -A₀⁻¹ := by rw [hB_eq, hA_eq, hC_eq]; simp
  have hAinv00 : (A₀⁻¹) 0 0 ≠ 0 := by
    intro h00
    have hmul0 : (A₀ * A₀⁻¹) 0 0 = 1 := by rw [A₀.mul_nonsing_inv hdet]; rfl
    have hmul1 : (A₀ * A₀⁻¹) 1 0 = 0 := by rw [A₀.mul_nonsing_inv hdet]; rfl
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hmul0 hmul1
    change 2 * (A₀⁻¹) 0 0 + (-1) * (A₀⁻¹) 1 0 = 1 at hmul0
    change (-1) * (A₀⁻¹) 0 0 + 2 * (A₀⁻¹) 1 0 = 0 at hmul1
    linarith
  refine ⟨posDef_ellipticStiffness2, hA_eq ▸ isUnit_ellipticStiffness2, hR_smooth, LAinv.contDiff,
    contDiff_id, hsol, hJ_eq, hBAC, ?_, ⟨EuclideanSpace.single 0 1, ?_⟩,
    ⟨EuclideanSpace.single 0 1, ?_⟩⟩
  · rw [hBAC, hJ_eq]; intro h
    have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp only [Matrix.neg_apply] at h00; exact hAinv00 (by linarith)
  · rw [hBAC, ← toEuclideanLin_clmMatrix_apply, hJ_eq]
    exact neg_toEuclideanLin_single_zero_ne hAinv00
  · have hC_T : (paramResidualJacobian (fun u m' ↦ A₀.toEuclideanLin u - m')
        ((A₀⁻¹).toEuclideanLin m) m)ᵀ *
        ((stateJacobian (fun u m' ↦ A₀.toEuclideanLin u - m')
          ((A₀⁻¹).toEuclideanLin m) m)⁻¹)ᵀ *
        (outputStateJacobian id ((A₀⁻¹).toEuclideanLin m))ᵀ = -(A₀⁻¹)ᵀ := by
      rw [hC_eq, hA_eq, hB_eq]; simp
    rw [hC_T, hJ_eq]; exact neg_toEuclideanLin_single_zero_ne hAinv00

end Papers.arxiv_2011_15110
