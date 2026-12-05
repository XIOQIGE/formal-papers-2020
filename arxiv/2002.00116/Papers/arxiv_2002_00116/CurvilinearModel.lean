module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy E. Kozdon, Brittany A. Erickson,
   Lucas C. Wilcox, "Hybridized Summation-by-Parts Finite Difference Methods", arXiv:2002.00116,
   https://arxiv.org/abs/2002.00116, DOI: https://doi.org/10.1007/s10915-021-01448-5. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Curvilinear Reference Transformation, Model Problem, and Elliptic Eigenvalues

This module formalizes the curvilinear block coordinate geometry, the anisotropic elliptic model
problem in physical and reference coordinates, and the pointwise and grid-level $2 \times 2$
symmetric positive definite diffusivity eigenvalue theory from Jeremy E. Kozdon, Brittany A.
Erickson, and Lucas C. Wilcox, *Hybridized Summation-by-Parts Finite Difference Methods*
(`arXiv:2002.00116`, Sections 2.1, 3, and Appendix A Assumption 3).

## Main Definitions and Results

* **Reference square, faces, and metric relations** (Section 2.1):
  `refSquare`, `refFace`, `refOutwardNormal`, `euclidJacobianMatrix`, `jacobianDet`,
  `fderiv_comp_eq_id_of_eventually_left_inv`, `metric_relations_of_comp_eq_id`,
  `metric_relations_of_hasFDerivAt`, `surfaceJacobian`, `physNormalVec`, and
  `physOutwardNormal`, together with unit-norm, positivity, and metric-identity theorems.
* **Anisotropic elliptic model problem and reference transformation** (Section 3):
  `interfaceSum`, `interfaceJump`, `transformedDiffusivity`, explicit symmetric entry formulas,
  preservation of positive definiteness (`transformedDiffusivity_posDef`), and exact normal-flux
  transformation across all four reference faces (`transformed_normal_flux`).
* **Elliptic diffusivity coefficients and $2 \times 2$ eigenvalues** (Appendix A, Assumption 3):
  `symMatrix2x2`, `IsEllipticPointCoeff`, `symMatrix2x2_posDef_iff`, `psiMax`, `psiMin`,
  characteristic-polynomial and trace/determinant identities, positive semidefiniteness at the
  exact minimum eigenvalue shift (`symMatrix2x2_sub_psiMin_posSemidef`), strict positive
  definiteness and coercivity at any sub-unit shift $\theta < 1$
  (`quadForm_sub_theta_psiMin_ge`, `isEllipticPointCoeff_sub_theta_psiMin`), and grid-level
  counterparts `IsEllipticGridCoeff`, `gridPsiMin`, and `gridPsiMax`.

All results in this module are proved under standard Lean axioms.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2002_00116

/-! ## 1. Reference Square, Faces, Curvilinear Jacobian, and Metric Relations -/

/-- The unit reference block $\hat{B} = [0, 1] \times [0, 1]$ in $\mathbb{R}^2$. -/
def refSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 0 1}

theorem refSquare_def :
    refSquare = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 0 1} := by rfl

@[simp, grind =]
theorem mem_refSquare_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ refSquare ↔ p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 0 1 := by rfl

theorem refSquare_nonempty : refSquare.Nonempty := ⟨0, by simp⟩

/-- The four boundary faces $\partial \hat{B}_k$ (`k : Fin 4` indexing faces $1, 2, 3, 4$ at
$r = 0$, $r = 1$, $s = 0$, and $s = 1$) of the unit reference square. -/
def refFace (k : Fin 4) : Set (EuclideanSpace ℝ (Fin 2)) :=
  match k with
  | 0 => {p ∈ refSquare | p 0 = 0}
  | 1 => {p ∈ refSquare | p 0 = 1}
  | 2 => {p ∈ refSquare | p 1 = 0}
  | 3 => {p ∈ refSquare | p 1 = 1}

theorem refFace_def (k : Fin 4) :
    refFace k =
      match k with
      | 0 => {p ∈ refSquare | p 0 = 0}
      | 1 => {p ∈ refSquare | p 0 = 1}
      | 2 => {p ∈ refSquare | p 1 = 0}
      | 3 => {p ∈ refSquare | p 1 = 1} := by rfl

@[simp, grind =] theorem mem_refFace_zero_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ refFace 0 ↔ p ∈ refSquare ∧ p 0 = 0 := by rfl

@[simp, grind =] theorem mem_refFace_one_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ refFace 1 ↔ p ∈ refSquare ∧ p 0 = 1 := by rfl

@[simp, grind =] theorem mem_refFace_two_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ refFace 2 ↔ p ∈ refSquare ∧ p 1 = 0 := by rfl

@[simp, grind =] theorem mem_refFace_three_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ refFace 3 ↔ p ∈ refSquare ∧ p 1 = 1 := by rfl

theorem refFace_subset_refSquare (k : Fin 4) : refFace k ⊆ refSquare := by
  intro p hp; fin_cases k <;> exact hp.1

/-- Outward-pointing unit normal vector $\hat{\mathbf{n}}_k$ to face $k$ of the reference
square $\hat{B} = [0, 1]^2$, ordered as $r = 0$, $r = 1$, $s = 0$, $s = 1$. -/
noncomputable def refOutwardNormal (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  match k with
  | 0 => WithLp.toLp 2 ![-1, 0]
  | 1 => WithLp.toLp 2 ![1, 0]
  | 2 => WithLp.toLp 2 ![0, -1]
  | 3 => WithLp.toLp 2 ![0, 1]

theorem refOutwardNormal_def (k : Fin 4) :
    refOutwardNormal k =
      match k with
      | 0 => WithLp.toLp 2 ![-1, 0]
      | 1 => WithLp.toLp 2 ![1, 0]
      | 2 => WithLp.toLp 2 ![0, -1]
      | 3 => WithLp.toLp 2 ![0, 1] := by rfl

@[simp, grind =] theorem refOutwardNormal_zero :
    refOutwardNormal 0 = WithLp.toLp 2 ![-1, 0] := by rfl
@[simp, grind =] theorem refOutwardNormal_one :
    refOutwardNormal 1 = WithLp.toLp 2 ![1, 0] := by rfl
@[simp, grind =] theorem refOutwardNormal_two :
    refOutwardNormal 2 = WithLp.toLp 2 ![0, -1] := by rfl
@[simp, grind =] theorem refOutwardNormal_three :
    refOutwardNormal 3 = WithLp.toLp 2 ![0, 1] := by rfl

private theorem norm_toLp_two (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = √(a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

@[simp]
theorem norm_refOutwardNormal (k : Fin 4) : ‖refOutwardNormal k‖ = 1 := by
  fin_cases k <;> simp [refOutwardNormal_def, norm_toLp_two]

/-- The $2 \times 2$ matrix of a continuous linear endomorphism of $\mathbb{R}^2$ in the
standard orthonormal basis of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclidJacobianMatrix
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    L.toLinearMap

theorem euclidJacobianMatrix_def
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    euclidJacobianMatrix L =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap := by rfl

@[simp, grind =]
theorem euclidJacobianMatrix_apply
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    euclidJacobianMatrix L i j = L (EuclideanSpace.basisFun (Fin 2) ℝ j) i := by
  simp [euclidJacobianMatrix_def, LinearMap.toMatrix_apply]

@[simp]
theorem euclidJacobianMatrix_id :
    euclidJacobianMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) = 1 := by
  ext i j; simp [euclidJacobianMatrix_apply, Matrix.one_apply, EuclideanSpace.basisFun_apply]

theorem euclidJacobianMatrix_comp
    (L₁ L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    euclidJacobianMatrix (L₁.comp L₂) = euclidJacobianMatrix L₁ * euclidJacobianMatrix L₂ := by
  simpa [euclidJacobianMatrix_def] using
    LinearMap.toMatrix_comp (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L₁.toLinearMap L₂.toLinearMap

/-- Explicit $2 \times 2$ Jacobian determinant $x_r y_s - x_s y_r$. -/
def jacobianDet (Jmat : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Jmat 0 0 * Jmat 1 1 - Jmat 0 1 * Jmat 1 0

theorem jacobianDet_def :
    jacobianDet = fun Jmat : Matrix (Fin 2) (Fin 2) ℝ ↦
      Jmat 0 0 * Jmat 1 1 - Jmat 0 1 * Jmat 1 0 := by rfl

theorem jacobianDet_apply (Jmat : Matrix (Fin 2) (Fin 2) ℝ) :
    jacobianDet Jmat = Jmat 0 0 * Jmat 1 1 - Jmat 0 1 * Jmat 1 0 := by rfl

@[simp, grind =]
theorem jacobianDet_eq_det (Jmat : Matrix (Fin 2) (Fin 2) ℝ) :
    jacobianDet Jmat = Jmat.det := (Matrix.det_fin_two Jmat).symm

/-- Chain-rule identity for a local left inverse: if $\psi(\varphi(q)) = q$ on a neighborhood
of $p$, then $D\psi(\varphi(p)) \circ D\varphi(p) = \mathrm{id}$. -/
theorem fderiv_comp_eq_id_of_eventually_left_inv
    {φ ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Dφ Dψ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : HasFDerivAt φ Dφ p)
    (hψ : HasFDerivAt ψ Dψ (φ p))
    (hInv : ∀ᶠ q in 𝓝 p, ψ (φ q) = q) :
    Dψ.comp Dφ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  have hComp : HasFDerivAt (ψ ∘ φ) (Dψ.comp Dφ) p := hψ.comp p hφ
  have hEq : (ψ ∘ φ) =ᶠ[𝓝 p] id := hInv
  have hId : HasFDerivAt (ψ ∘ φ) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) p :=
    hEq.hasFDerivAt_iff.mpr (hasFDerivAt_id p)
  exact hComp.unique hId

/-- Algebraic $2 \times 2$ metric relations for inverse Jacobian matrices $J_\psi J_\varphi = I$:
$J \neq 0$, $J r_x = y_s$, $J s_y = x_r$, $J s_x = -y_r$, and $J r_y = -x_s$. -/
theorem metric_relations_of_mul_eq_one
    {Jψ Jφ : Matrix (Fin 2) (Fin 2) ℝ} (hInv : Jψ * Jφ = 1) :
    Jφ.det ≠ 0 ∧
      Jφ.det * Jψ 0 0 = Jφ 1 1 ∧
      Jφ.det * Jψ 1 1 = Jφ 0 0 ∧
      Jφ.det * Jψ 1 0 = -Jφ 1 0 ∧
      Jφ.det * Jψ 0 1 = -Jφ 0 1 := by
  have hDetProd : Jψ.det * Jφ.det = 1 := by
    simpa [Matrix.det_mul] using congr_arg Matrix.det hInv
  have hDetNe : Jφ.det ≠ 0 := right_ne_zero_of_mul_eq_one hDetProd
  have h00 : Jψ 0 0 * Jφ 0 0 + Jψ 0 1 * Jφ 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hInv 0) 0
  have h01 : Jψ 0 0 * Jφ 0 1 + Jψ 0 1 * Jφ 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hInv 0) 1
  have h10 : Jψ 1 0 * Jφ 0 0 + Jψ 1 1 * Jφ 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hInv 1) 0
  have h11 : Jψ 1 0 * Jφ 0 1 + Jψ 1 1 * Jφ 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hInv 1) 1
  refine ⟨hDetNe, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    linear_combination Jφ 1 1 * h00 - Jφ 1 0 * h01
  · rw [Matrix.det_fin_two]
    linear_combination Jφ 0 0 * h11 - Jφ 0 1 * h10
  · rw [Matrix.det_fin_two]
    linear_combination Jφ 1 1 * h10 - Jφ 1 0 * h11
  · rw [Matrix.det_fin_two]
    linear_combination Jφ 0 0 * h01 - Jφ 0 1 * h00

private theorem mul_eq_one_symm_fin_two
    {Jψ Jφ : Matrix (Fin 2) (Fin 2) ℝ} (hInv : Jψ * Jφ = 1) :
    Jφ * Jψ = 1 := by
  obtain ⟨hDetNe, hM00, hM11, hM10, hM01⟩ := metric_relations_of_mul_eq_one hInv
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
    Fin.zero_eq_one_iff, Nat.succ_succ_ne_one, ↓reduceIte]
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp only [h10, ite_false]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> apply mul_left_cancel₀ hDetNe
  · rw [Matrix.det_fin_two] at hM00 hM10 ⊢
    linear_combination Jφ 0 0 * hM00 + Jφ 0 1 * hM10
  · linear_combination Jφ 0 0 * hM01 + Jφ 0 1 * hM11
  · linear_combination Jφ 1 0 * hM00 + Jφ 1 1 * hM10
  · rw [Matrix.det_fin_two] at hM01 hM11 ⊢
    linear_combination Jφ 1 0 * hM01 + Jφ 1 1 * hM11

/-- Metric relations for continuous linear derivatives satisfying $D\psi \circ D\varphi =
\mathrm{id}$. -/
theorem metric_relations_of_comp_eq_id
    {Dφ Dψ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hComp : Dψ.comp Dφ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) :
    let Jφ := euclidJacobianMatrix Dφ
    let Jψ := euclidJacobianMatrix Dψ
    Jψ * Jφ = 1 ∧
      Jφ.det ≠ 0 ∧
      Jφ.det * Jψ 0 0 = Jφ 1 1 ∧
      Jφ.det * Jψ 1 1 = Jφ 0 0 ∧
      Jφ.det * Jψ 1 0 = -Jφ 1 0 ∧
      Jφ.det * Jψ 0 1 = -Jφ 0 1 := by
  dsimp only
  have hMul : euclidJacobianMatrix Dψ * euclidJacobianMatrix Dφ = 1 := by
    rw [← euclidJacobianMatrix_comp, hComp, euclidJacobianMatrix_id]
  exact ⟨hMul, metric_relations_of_mul_eq_one hMul⟩

/-- Differential-calculus metric relations for mutually inverse coordinate transformations
$\varphi : \hat{B} \to B$ and $\psi : B \to \hat{B}$ with $\psi(\varphi(q)) = q$ near $p$. -/
theorem metric_relations_of_hasFDerivAt
    {φ ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Dφ Dψ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : HasFDerivAt φ Dφ p)
    (hψ : HasFDerivAt ψ Dψ (φ p))
    (hInv : ∀ᶠ q in 𝓝 p, ψ (φ q) = q) :
    let Jφ := euclidJacobianMatrix Dφ
    let Jψ := euclidJacobianMatrix Dψ
    Jψ * Jφ = 1 ∧
      Jφ.det ≠ 0 ∧
      Jφ.det * Jψ 0 0 = Jφ 1 1 ∧
      Jφ.det * Jψ 1 1 = Jφ 0 0 ∧
      Jφ.det * Jψ 1 0 = -Jφ 1 0 ∧
      Jφ.det * Jψ 0 1 = -Jφ 0 1 :=
  metric_relations_of_comp_eq_id (fderiv_comp_eq_id_of_eventually_left_inv hφ hψ hInv)

/-- Surface Jacobian $\mathcal{S}_{J,k}$ along face $k$ (`0, 1` for $r$-faces and `2, 3` for
$s$-faces) associated with a block Jacobian matrix $J_\varphi$. -/
noncomputable def surfaceJacobian (Jφ : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 4) : ℝ :=
  match k with
  | 0 | 1 => √(Jφ 0 1 ^ 2 + Jφ 1 1 ^ 2)
  | 2 | 3 => √(Jφ 0 0 ^ 2 + Jφ 1 0 ^ 2)

theorem surfaceJacobian_def (Jφ : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 4) :
    surfaceJacobian Jφ k =
      match k with
      | 0 | 1 => √(Jφ 0 1 ^ 2 + Jφ 1 1 ^ 2)
      | 2 | 3 => √(Jφ 0 0 ^ 2 + Jφ 1 0 ^ 2) := by rfl

@[simp, grind =] theorem surfaceJacobian_zero (Jφ : Matrix (Fin 2) (Fin 2) ℝ) :
    surfaceJacobian Jφ 0 = √(Jφ 0 1 ^ 2 + Jφ 1 1 ^ 2) := by rfl
@[simp, grind =] theorem surfaceJacobian_one (Jφ : Matrix (Fin 2) (Fin 2) ℝ) :
    surfaceJacobian Jφ 1 = √(Jφ 0 1 ^ 2 + Jφ 1 1 ^ 2) := by rfl
@[simp, grind =] theorem surfaceJacobian_two (Jφ : Matrix (Fin 2) (Fin 2) ℝ) :
    surfaceJacobian Jφ 2 = √(Jφ 0 0 ^ 2 + Jφ 1 0 ^ 2) := by rfl
@[simp, grind =] theorem surfaceJacobian_three (Jφ : Matrix (Fin 2) (Fin 2) ℝ) :
    surfaceJacobian Jφ 3 = √(Jφ 0 0 ^ 2 + Jφ 1 0 ^ 2) := by rfl

theorem surfaceJacobian_nonneg (Jφ : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 4) :
    0 ≤ surfaceJacobian Jφ k := by
  fin_cases k <;> exact Real.sqrt_nonneg _

theorem surfaceJacobian_pos_of_det_ne_zero
    {Jφ : Matrix (Fin 2) (Fin 2) ℝ} (hJ : Jφ.det ≠ 0) (k : Fin 4) :
    0 < surfaceJacobian Jφ k := by
  have hCol1 : 0 < Jφ 0 1 ^ 2 + Jφ 1 1 ^ 2 := by
    by_contra hLe
    have h1 : Jφ 0 1 = 0 := by nlinarith [sq_nonneg (Jφ 0 1), sq_nonneg (Jφ 1 1)]
    have h2 : Jφ 1 1 = 0 := by nlinarith [sq_nonneg (Jφ 0 1), sq_nonneg (Jφ 1 1)]
    exact hJ (by simp [Matrix.det_fin_two, h1, h2])
  have hCol0 : 0 < Jφ 0 0 ^ 2 + Jφ 1 0 ^ 2 := by
    by_contra hLe
    have h1 : Jφ 0 0 = 0 := by nlinarith [sq_nonneg (Jφ 0 0), sq_nonneg (Jφ 1 0)]
    have h2 : Jφ 1 0 = 0 := by nlinarith [sq_nonneg (Jφ 0 0), sq_nonneg (Jφ 1 0)]
    exact hJ (by simp [Matrix.det_fin_two, h1, h2])
  fin_cases k <;> simp [surfaceJacobian_def, Real.sqrt_pos, hCol0, hCol1]

@[simp]
theorem surfaceJacobian_one_mat (k : Fin 4) : surfaceJacobian 1 k = 1 := by
  fin_cases k <;> simp [surfaceJacobian_def]

/-- Unnormalized physical outward normal vector $\mathcal{S}_{J,k} \mathbf{n}_k$ along face $k$
for a block Jacobian matrix $J_\varphi$. -/
noncomputable def physNormalVec
    (Jφ : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  match k with
  | 0 => WithLp.toLp 2 ![-Jφ 1 1, Jφ 0 1]
  | 1 => WithLp.toLp 2 ![Jφ 1 1, -Jφ 0 1]
  | 2 => WithLp.toLp 2 ![Jφ 1 0, -Jφ 0 0]
  | 3 => WithLp.toLp 2 ![-Jφ 1 0, Jφ 0 0]

theorem physNormalVec_def (Jφ : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 4) :
    physNormalVec Jφ k =
      match k with
      | 0 => WithLp.toLp 2 ![-Jφ 1 1, Jφ 0 1]
      | 1 => WithLp.toLp 2 ![Jφ 1 1, -Jφ 0 1]
      | 2 => WithLp.toLp 2 ![Jφ 1 0, -Jφ 0 0]
      | 3 => WithLp.toLp 2 ![-Jφ 1 0, Jφ 0 0] := by rfl

@[simp, grind =] theorem physNormalVec_zero (Jφ : Matrix (Fin 2) (Fin 2) ℝ) :
    physNormalVec Jφ 0 = WithLp.toLp 2 ![-Jφ 1 1, Jφ 0 1] := by rfl
@[simp, grind =] theorem physNormalVec_one (Jφ : Matrix (Fin 2) (Fin 2) ℝ) :
    physNormalVec Jφ 1 = WithLp.toLp 2 ![Jφ 1 1, -Jφ 0 1] := by rfl
@[simp, grind =] theorem physNormalVec_two (Jφ : Matrix (Fin 2) (Fin 2) ℝ) :
    physNormalVec Jφ 2 = WithLp.toLp 2 ![Jφ 1 0, -Jφ 0 0] := by rfl
@[simp, grind =] theorem physNormalVec_three (Jφ : Matrix (Fin 2) (Fin 2) ℝ) :
    physNormalVec Jφ 3 = WithLp.toLp 2 ![-Jφ 1 0, Jφ 0 0] := by rfl

@[simp]
theorem norm_physNormalVec (Jφ : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 4) :
    ‖physNormalVec Jφ k‖ = surfaceJacobian Jφ k := by
  fin_cases k <;> (rw [physNormalVec_def, surfaceJacobian_def, norm_toLp_two]; congr 1; ring)

@[simp]
theorem physNormalVec_one_mat (k : Fin 4) : physNormalVec 1 k = refOutwardNormal k := by
  fin_cases k <;> (ext i; fin_cases i <;> simp [physNormalVec_def, refOutwardNormal_def])

/-- Outward-pointing physical unit normal vector $\mathbf{n}_k$ along face $k$, obtained by
scaling `physNormalVec Jφ k` by `(surfaceJacobian Jφ k)⁻¹`. -/
noncomputable def physOutwardNormal
    (Jφ : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  (surfaceJacobian Jφ k)⁻¹ • physNormalVec Jφ k

theorem physOutwardNormal_def :
    physOutwardNormal = fun (Jφ : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 4) ↦
      (surfaceJacobian Jφ k)⁻¹ • physNormalVec Jφ k := by rfl

@[simp, grind =]
theorem physOutwardNormal_apply (Jφ : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 4) :
    physOutwardNormal Jφ k = (surfaceJacobian Jφ k)⁻¹ • physNormalVec Jφ k := by rfl

theorem surfaceJacobian_smul_physOutwardNormal
    {Jφ : Matrix (Fin 2) (Fin 2) ℝ} {k : Fin 4} (hS : 0 < surfaceJacobian Jφ k) :
    surfaceJacobian Jφ k • physOutwardNormal Jφ k = physNormalVec Jφ k := by
  rw [physOutwardNormal_apply, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]

theorem surfaceJacobian_smul_physOutwardNormal_zero
    {Jφ : Matrix (Fin 2) (Fin 2) ℝ} (hS : 0 < surfaceJacobian Jφ 0) :
    surfaceJacobian Jφ 0 • physOutwardNormal Jφ 0 = WithLp.toLp 2 ![-Jφ 1 1, Jφ 0 1] := by
  rw [surfaceJacobian_smul_physOutwardNormal hS, physNormalVec_zero]

theorem surfaceJacobian_smul_physOutwardNormal_one
    {Jφ : Matrix (Fin 2) (Fin 2) ℝ} (hS : 0 < surfaceJacobian Jφ 1) :
    surfaceJacobian Jφ 1 • physOutwardNormal Jφ 1 = WithLp.toLp 2 ![Jφ 1 1, -Jφ 0 1] := by
  rw [surfaceJacobian_smul_physOutwardNormal hS, physNormalVec_one]

theorem surfaceJacobian_smul_physOutwardNormal_two
    {Jφ : Matrix (Fin 2) (Fin 2) ℝ} (hS : 0 < surfaceJacobian Jφ 2) :
    surfaceJacobian Jφ 2 • physOutwardNormal Jφ 2 = WithLp.toLp 2 ![Jφ 1 0, -Jφ 0 0] := by
  rw [surfaceJacobian_smul_physOutwardNormal hS, physNormalVec_two]

theorem surfaceJacobian_smul_physOutwardNormal_three
    {Jφ : Matrix (Fin 2) (Fin 2) ℝ} (hS : 0 < surfaceJacobian Jφ 3) :
    surfaceJacobian Jφ 3 • physOutwardNormal Jφ 3 = WithLp.toLp 2 ![-Jφ 1 0, Jφ 0 0] := by
  rw [surfaceJacobian_smul_physOutwardNormal hS, physNormalVec_three]

theorem surfaceJacobian_smul_physOutwardNormal_of_det_ne_zero
    {Jφ : Matrix (Fin 2) (Fin 2) ℝ} (hJ : Jφ.det ≠ 0) (k : Fin 4) :
    surfaceJacobian Jφ k • physOutwardNormal Jφ k = physNormalVec Jφ k :=
  surfaceJacobian_smul_physOutwardNormal (surfaceJacobian_pos_of_det_ne_zero hJ k)

theorem norm_physOutwardNormal
    {Jφ : Matrix (Fin 2) (Fin 2) ℝ} {k : Fin 4} (hS : 0 < surfaceJacobian Jφ k) :
    ‖physOutwardNormal Jφ k‖ = 1 := by
  rw [physOutwardNormal_apply, norm_smul, norm_physNormalVec, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hS), inv_mul_cancel₀ hS.ne']

theorem norm_physOutwardNormal_of_det_ne_zero
    {Jφ : Matrix (Fin 2) (Fin 2) ℝ} (hJ : Jφ.det ≠ 0) (k : Fin 4) :
    ‖physOutwardNormal Jφ k‖ = 1 :=
  norm_physOutwardNormal (surfaceJacobian_pos_of_det_ne_zero hJ k)

theorem physOutwardNormal_one_mat (k : Fin 4) : physOutwardNormal 1 k = refOutwardNormal k := by
  simp

/-! ## 2. Model Problem, Transformed Diffusivity Tensor, and Flux Transformation -/

/-- Sum $\langle\langle w \rangle\rangle = w^+ + w^-$ of a scalar trace quantity across an
internal block interface. -/
def interfaceSum (wPlus wMinus : ℝ) : ℝ := wPlus + wMinus

theorem interfaceSum_def : interfaceSum = fun wPlus wMinus : ℝ ↦ wPlus + wMinus := by rfl

@[simp, grind =]
theorem interfaceSum_apply (wPlus wMinus : ℝ) : interfaceSum wPlus wMinus = wPlus + wMinus := by
  rfl

/-- Jump $\llbracket w \rrbracket = w^+ - w^-$ of a scalar trace quantity across an internal
block interface. -/
def interfaceJump (wPlus wMinus : ℝ) : ℝ := wPlus - wMinus

theorem interfaceJump_def : interfaceJump = fun wPlus wMinus : ℝ ↦ wPlus - wMinus := by rfl

@[simp, grind =]
theorem interfaceJump_apply (wPlus wMinus : ℝ) : interfaceJump wPlus wMinus = wPlus - wMinus := by
  rfl

/-- Vanishing interface jump characterizes a locked (continuous-solution) interface. -/
theorem interfaceJump_eq_zero_iff (wPlus wMinus : ℝ) :
    interfaceJump wPlus wMinus = 0 ↔ wPlus = wMinus := by
  rw [interfaceJump_apply, sub_eq_zero]

/-- Transformed $2 \times 2$ reference-space diffusivity tensor
$\mathbf{c} = J \, J_\psi \, \mathbf{b} \, J_\psi^T$. -/
def transformedDiffusivity
    (J : ℝ) (Jψ b : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  J • (Jψ * b * Jψᵀ)

theorem transformedDiffusivity_def :
    transformedDiffusivity =
      fun (J : ℝ) (Jψ b : Matrix (Fin 2) (Fin 2) ℝ) ↦ J • (Jψ * b * Jψᵀ) := by rfl

@[simp, grind =]
theorem transformedDiffusivity_apply (J : ℝ) (Jψ b : Matrix (Fin 2) (Fin 2) ℝ) :
    transformedDiffusivity J Jψ b = J • (Jψ * b * Jψᵀ) := by rfl

theorem transformedDiffusivity_isSymm
    (J : ℝ) (Jψ : Matrix (Fin 2) (Fin 2) ℝ) {b : Matrix (Fin 2) (Fin 2) ℝ} (hb : b.IsSymm) :
    (transformedDiffusivity J Jψ b).IsSymm := by
  rw [Matrix.IsSymm, transformedDiffusivity_apply, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hb.eq, Matrix.mul_assoc]

theorem transformedDiffusivity_zero_zero
    (J : ℝ) (Jψ : Matrix (Fin 2) (Fin 2) ℝ) {b : Matrix (Fin 2) (Fin 2) ℝ} (hb : b.IsSymm) :
    transformedDiffusivity J Jψ b 0 0 =
      J * (b 0 0 * Jψ 0 0 ^ 2 + 2 * b 0 1 * Jψ 0 0 * Jψ 0 1 + b 1 1 * Jψ 0 1 ^ 2) := by
  have hb10 : b 1 0 = b 0 1 := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hb 0) 1
  simp only [transformedDiffusivity_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, smul_eq_mul, hb10]
  ring

theorem transformedDiffusivity_one_one
    (J : ℝ) (Jψ : Matrix (Fin 2) (Fin 2) ℝ) {b : Matrix (Fin 2) (Fin 2) ℝ} (hb : b.IsSymm) :
    transformedDiffusivity J Jψ b 1 1 =
      J * (b 0 0 * Jψ 1 0 ^ 2 + 2 * b 0 1 * Jψ 1 0 * Jψ 1 1 + b 1 1 * Jψ 1 1 ^ 2) := by
  have hb10 : b 1 0 = b 0 1 := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hb 0) 1
  simp only [transformedDiffusivity_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, smul_eq_mul, hb10]
  ring

theorem transformedDiffusivity_zero_one
    (J : ℝ) (Jψ : Matrix (Fin 2) (Fin 2) ℝ) {b : Matrix (Fin 2) (Fin 2) ℝ} (hb : b.IsSymm) :
    transformedDiffusivity J Jψ b 0 1 =
      J * (b 0 0 * Jψ 0 0 * Jψ 1 0 +
        b 0 1 * (Jψ 0 0 * Jψ 1 1 + Jψ 0 1 * Jψ 1 0) +
        b 1 1 * Jψ 0 1 * Jψ 1 1) := by
  have hb10 : b 1 0 = b 0 1 := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hb 0) 1
  simp only [transformedDiffusivity_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, smul_eq_mul, hb10]
  ring

theorem transformedDiffusivity_one_zero
    (J : ℝ) (Jψ : Matrix (Fin 2) (Fin 2) ℝ) {b : Matrix (Fin 2) (Fin 2) ℝ} (hb : b.IsSymm) :
    transformedDiffusivity J Jψ b 1 0 =
      J * (b 0 0 * Jψ 0 0 * Jψ 1 0 +
        b 0 1 * (Jψ 0 0 * Jψ 1 1 + Jψ 0 1 * Jψ 1 0) +
        b 1 1 * Jψ 0 1 * Jψ 1 1) := by
  have hSymm : transformedDiffusivity J Jψ b 1 0 = transformedDiffusivity J Jψ b 0 1 := by
    simpa [Matrix.IsSymm] using congr_fun (congr_fun (transformedDiffusivity_isSymm J Jψ hb) 0) 1
  rw [hSymm]
  exact transformedDiffusivity_zero_one J Jψ hb

/-- If $J > 0$, $\mathbf{b}$ is symmetric positive definite, and $J_\psi$ is invertible, then the
transformed diffusivity tensor $\mathbf{c} = J \, J_\psi \mathbf{b} J_\psi^T$ is symmetric
positive definite. -/
theorem transformedDiffusivity_posDef
    {J : ℝ} {Jψ b : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : 0 < J) (hb : b.PosDef) (hJψ : IsUnit Jψ) :
    (transformedDiffusivity J Jψ b).PosDef := by
  have hbSymm : b.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hb.isHermitian
  have hHerm : (transformedDiffusivity J Jψ b).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact transformedDiffusivity_isSymm J Jψ hbSymm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm ?_
  intro x hx
  rcases hJψ with ⟨u, rfl⟩
  have hTxNe : (↑u : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x ≠ 0 := by
    intro hZero
    apply hx
    have hCancel :
        (↑u⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ ((↑u : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x) = 0 := by
      rw [hZero, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
      Matrix.one_mulVec] at hCancel
    exact hCancel
  have hInnerPos : 0 < ((↑u : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x) ⬝ᵥ
      (b *ᵥ ((↑u : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x)) := by
    simpa [star_trivial] using hb.dotProduct_mulVec_pos hTxNe
  have hQuadEq :
      star x ⬝ᵥ (transformedDiffusivity J (↑u) b *ᵥ x) =
        J * (((↑u : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x) ⬝ᵥ
          (b *ᵥ ((↑u : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ x))) := by
    rw [star_trivial, transformedDiffusivity_apply, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hQuadEq]
  exact mul_pos hJ hInnerPos

/-- Orientation-preserving inverse Jacobian pairs ($J_\psi J_\varphi = I$, $\det J_\varphi > 0$)
preserve positive definiteness of the diffusivity tensor. -/
theorem transformedDiffusivity_posDef_of_mul_eq_one
    {Jψ Jφ b : Matrix (Fin 2) (Fin 2) ℝ}
    (hInv : Jψ * Jφ = 1) (hJ : 0 < Jφ.det) (hb : b.PosDef) :
    (transformedDiffusivity Jφ.det Jψ b).PosDef := by
  have hComm : Jφ * Jψ = 1 := mul_eq_one_symm_fin_two hInv
  have hUnit : IsUnit Jψ := ⟨⟨Jψ, Jφ, hInv, hComm⟩, rfl⟩
  exact transformedDiffusivity_posDef hJ hb hUnit

/-- Exact transformation of the $\mathbf{b}$-weighted normal flux across all four faces of the
reference block: for $\hat{\nabla} u = J_\varphi^T \nabla u$ and $J = \det J_\varphi$,
$\hat{\mathbf{n}}_k \cdot (\mathbf{c} \hat{\nabla} u) =
\mathcal{S}_{J,k} (\mathbf{n}_k \cdot (\mathbf{b} \nabla u))$. -/
theorem transformed_normal_flux
    {Jψ Jφ : Matrix (Fin 2) (Fin 2) ℝ} (hInv : Jψ * Jφ = 1)
    (b : Matrix (Fin 2) (Fin 2) ℝ) (gradU : Fin 2 → ℝ) (k : Fin 4) :
    (fun i ↦ refOutwardNormal k i) ⬝ᵥ
        (transformedDiffusivity Jφ.det Jψ b *ᵥ (Jφᵀ *ᵥ gradU)) =
      surfaceJacobian Jφ k *
        ((fun i ↦ physOutwardNormal Jφ k i) ⬝ᵥ (b *ᵥ gradU)) := by
  obtain ⟨hDetNe, hM00, hM11, hM10, hM01⟩ := metric_relations_of_mul_eq_one hInv
  have hComm : Jφ * Jψ = 1 := mul_eq_one_symm_fin_two hInv
  have hTransInv : Jψᵀ * Jφᵀ = 1 := by
    rw [← Matrix.transpose_mul, hComm, Matrix.transpose_one]
  have hVec :
      transformedDiffusivity Jφ.det Jψ b *ᵥ (Jφᵀ *ᵥ gradU) =
        (Jφ.det • Jψ) *ᵥ (b *ᵥ gradU) := by
    rw [transformedDiffusivity_apply, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc, hTransInv, Matrix.mul_one, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  have hS : 0 < surfaceJacobian Jφ k := surfaceJacobian_pos_of_det_ne_zero hDetNe k
  have hRhs :
      surfaceJacobian Jφ k * ((fun i ↦ physOutwardNormal Jφ k i) ⬝ᵥ (b *ᵥ gradU)) =
        (fun i ↦ physNormalVec Jφ k i) ⬝ᵥ (b *ᵥ gradU) := by
    have hScale := surfaceJacobian_smul_physOutwardNormal hS
    calc
      surfaceJacobian Jφ k * ((fun i ↦ physOutwardNormal Jφ k i) ⬝ᵥ (b *ᵥ gradU))
          = (surfaceJacobian Jφ k • fun i ↦ physOutwardNormal Jφ k i) ⬝ᵥ (b *ᵥ gradU) := by
            rw [smul_dotProduct, smul_eq_mul]
      _ = (fun i ↦ (surfaceJacobian Jφ k • physOutwardNormal Jφ k) i) ⬝ᵥ (b *ᵥ gradU) := rfl
      _ = (fun i ↦ physNormalVec Jφ k i) ⬝ᵥ (b *ᵥ gradU) := by rw [hScale]
  rw [hVec, hRhs]
  set q := b *ᵥ gradU
  fin_cases k <;>
    · rw [refOutwardNormal_def, physNormalVec_def]
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith [congr_arg (· * q 0) hM00, congr_arg (· * q 1) hM01,
        congr_arg (· * q 0) hM10, congr_arg (· * q 1) hM11]

/-- Equivalence between physical Neumann boundary condition $\mathbf{n}_k \cdot \mathbf{b}\nabla u
= g_N$ and reference Neumann boundary condition $\hat{\mathbf{n}}_k \cdot \mathbf{c}\hat{\nabla} u
= \mathcal{S}_{J,k} g_N$. -/
theorem transformed_neumann_bc_iff
    {Jψ Jφ : Matrix (Fin 2) (Fin 2) ℝ} (hInv : Jψ * Jφ = 1)
    (b : Matrix (Fin 2) (Fin 2) ℝ) (gradU : Fin 2 → ℝ) (k : Fin 4) (gN : ℝ) :
    (fun i ↦ physOutwardNormal Jφ k i) ⬝ᵥ (b *ᵥ gradU) = gN ↔
      (fun i ↦ refOutwardNormal k i) ⬝ᵥ
        (transformedDiffusivity Jφ.det Jψ b *ᵥ (Jφᵀ *ᵥ gradU)) =
      surfaceJacobian Jφ k * gN := by
  have hDetNe : Jφ.det ≠ 0 := (metric_relations_of_mul_eq_one hInv).1
  have hSNe : surfaceJacobian Jφ k ≠ 0 := (surfaceJacobian_pos_of_det_ne_zero hDetNe k).ne'
  rw [transformed_normal_flux hInv b gradU k, mul_right_inj' hSNe]

/-! ## 3. Elliptic Diffusivity Coefficients and $2 \times 2$ Eigenvalue Decomposition -/

/-- Symmetric $2 \times 2$ diffusivity matrix
$\begin{bmatrix} c_{rr} & c_{rs} \\ c_{rs} & c_{ss} \end{bmatrix}$. -/
def symMatrix2x2 (cRR cSS cRS : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![cRR, cRS], ![cRS, cSS]]

theorem symMatrix2x2_def :
    symMatrix2x2 = fun cRR cSS cRS : ℝ ↦ Matrix.of ![![cRR, cRS], ![cRS, cSS]] := by rfl

@[simp, grind =] theorem symMatrix2x2_zero_zero (cRR cSS cRS : ℝ) :
    symMatrix2x2 cRR cSS cRS 0 0 = cRR := by rfl
@[simp, grind =] theorem symMatrix2x2_zero_one (cRR cSS cRS : ℝ) :
    symMatrix2x2 cRR cSS cRS 0 1 = cRS := by rfl
@[simp, grind =] theorem symMatrix2x2_one_zero (cRR cSS cRS : ℝ) :
    symMatrix2x2 cRR cSS cRS 1 0 = cRS := by rfl
@[simp, grind =] theorem symMatrix2x2_one_one (cRR cSS cRS : ℝ) :
    symMatrix2x2 cRR cSS cRS 1 1 = cSS := by rfl

theorem symMatrix2x2_isSymm (cRR cSS cRS : ℝ) : (symMatrix2x2 cRR cSS cRS).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symMatrix2x2_def]

theorem symMatrix2x2_isHermitian (cRR cSS cRS : ℝ) : (symMatrix2x2 cRR cSS cRS).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact symMatrix2x2_isSymm cRR cSS cRS

@[simp]
theorem det_symMatrix2x2 (cRR cSS cRS : ℝ) :
    (symMatrix2x2 cRR cSS cRS).det = cRR * cSS - cRS ^ 2 := by
  rw [Matrix.det_fin_two]; simp [sq]

@[simp]
theorem trace_symMatrix2x2 (cRR cSS cRS : ℝ) :
    (symMatrix2x2 cRR cSS cRS).trace = cRR + cSS := by
  simp [Matrix.trace, Fin.sum_univ_two]

theorem dotProduct_symMatrix2x2_mulVec (cRR cSS cRS : ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (symMatrix2x2 cRR cSS cRS *ᵥ v) =
      cRR * v 0 ^ 2 + 2 * cRS * v 0 * v 1 + cSS * v 1 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, symMatrix2x2_zero_zero,
    symMatrix2x2_zero_one, symMatrix2x2_one_zero, symMatrix2x2_one_one]
  ring

theorem eq_symMatrix2x2_of_isSymm
    {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.IsSymm) :
    C = symMatrix2x2 (C 0 0) (C 1 1) (C 0 1) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [symMatrix2x2_def]
  · simp [symMatrix2x2_def]
  · have h10 : C 1 0 = C 0 1 := by simpa [Matrix.IsSymm] using congr_fun (congr_fun hC 0) 1
    simp [symMatrix2x2_def, h10]
  · simp [symMatrix2x2_def]

/-- Pointwise ellipticity condition $c_{rr} > 0$, $c_{ss} > 0$, and $c_{rs}^2 < c_{rr} c_{ss}$ on
the entries of a symmetric $2 \times 2$ diffusivity tensor. -/
def IsEllipticPointCoeff (cRR cSS cRS : ℝ) : Prop :=
  0 < cRR ∧ 0 < cSS ∧ cRS ^ 2 < cRR * cSS

theorem isEllipticPointCoeff_def :
    IsEllipticPointCoeff = fun cRR cSS cRS : ℝ ↦ 0 < cRR ∧ 0 < cSS ∧ cRS ^ 2 < cRR * cSS := by rfl

@[simp, grind =]
theorem isEllipticPointCoeff_iff (cRR cSS cRS : ℝ) :
    IsEllipticPointCoeff cRR cSS cRS ↔ 0 < cRR ∧ 0 < cSS ∧ cRS ^ 2 < cRR * cSS := by rfl

/-- Sylvester's criterion for symmetric $2 \times 2$ real matrices: `symMatrix2x2 cRR cSS cRS` is
positive definite if and only if `IsEllipticPointCoeff cRR cSS cRS`. -/
theorem symMatrix2x2_posDef_iff (cRR cSS cRS : ℝ) :
    (symMatrix2x2 cRR cSS cRS).PosDef ↔ IsEllipticPointCoeff cRR cSS cRS := by
  constructor
  · intro hPD
    have hRR : 0 < cRR := by simpa using hPD.diag_pos (i := 0)
    have hSS : 0 < cSS := by simpa using hPD.diag_pos (i := 1)
    have hDet : 0 < cRR * cSS - cRS ^ 2 := by simpa using hPD.det_pos
    exact ⟨hRR, hSS, by linarith⟩
  · rintro ⟨hRR, _, hDet⟩
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (symMatrix2x2_isHermitian cRR cSS cRS) ?_
    intro x hx
    rw [star_trivial, dotProduct_symMatrix2x2_mulVec]
    have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hZero
      push Not at hZero
      apply hx
      ext i
      fin_cases i
      · exact hZero.1
      · exact hZero.2
    have hIdentity :
        cRR * (cRR * x 0 ^ 2 + 2 * cRS * x 0 * x 1 + cSS * x 1 ^ 2) =
          (cRR * x 0 + cRS * x 1) ^ 2 + (cRR * cSS - cRS ^ 2) * x 1 ^ 2 := by
      ring
    have hScaledPos : 0 < cRR * (cRR * x 0 ^ 2 + 2 * cRS * x 0 * x 1 + cSS * x 1 ^ 2) := by
      rw [hIdentity]
      rcases hx01 with hx0 | hx1
      · by_cases hx1' : x 1 = 0
        · rw [hx1']
          have : 0 < (cRR * x 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hRR.ne' hx0)
          linarith
        · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1'
          nlinarith [sq_nonneg (cRR * x 0 + cRS * x 1)]
      · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hx1
        nlinarith [sq_nonneg (cRR * x 0 + cRS * x 1)]
    nlinarith

/-- Characterization of positive semidefiniteness for `symMatrix2x2 cRR cSS cRS`. -/
theorem symMatrix2x2_posSemidef_iff (cRR cSS cRS : ℝ) :
    (symMatrix2x2 cRR cSS cRS).PosSemidef ↔ 0 ≤ cRR ∧ 0 ≤ cSS ∧ cRS ^ 2 ≤ cRR * cSS := by
  constructor
  · intro hPSD
    have hRR : 0 ≤ cRR := by simpa using hPSD.diag_nonneg (i := 0)
    have hSS : 0 ≤ cSS := by simpa using hPSD.diag_nonneg (i := 1)
    have hDet : 0 ≤ cRR * cSS - cRS ^ 2 := by simpa using Matrix.PosSemidef.det_nonneg hPSD
    exact ⟨hRR, hSS, by linarith⟩
  · rintro ⟨hRR, hSS, hDet⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (symMatrix2x2_isHermitian cRR cSS cRS) ?_
    intro x
    rw [star_trivial, dotProduct_symMatrix2x2_mulVec]
    rcases eq_or_lt_of_le hRR with rfl | hRRPos
    · have hRS : cRS = 0 := by nlinarith [sq_nonneg cRS]
      subst hRS
      nlinarith [sq_nonneg (x 1)]
    · have hScaled :
          0 ≤ cRR * (cRR * x 0 ^ 2 + 2 * cRS * x 0 * x 1 + cSS * x 1 ^ 2) := by
        have hId :
            cRR * (cRR * x 0 ^ 2 + 2 * cRS * x 0 * x 1 + cSS * x 1 ^ 2) =
              (cRR * x 0 + cRS * x 1) ^ 2 + (cRR * cSS - cRS ^ 2) * x 1 ^ 2 := by
          ring
        rw [hId]
        nlinarith [sq_nonneg (cRR * x 0 + cRS * x 1), sq_nonneg (x 1)]
      nlinarith

/-- Entries of a positive definite transformed diffusivity tensor satisfy
`IsEllipticPointCoeff`. -/
theorem isEllipticPointCoeff_transformedDiffusivity
    {J : ℝ} {Jψ b : Matrix (Fin 2) (Fin 2) ℝ}
    (hJ : 0 < J) (hb : b.PosDef) (hJψ : IsUnit Jψ) :
    IsEllipticPointCoeff
      (transformedDiffusivity J Jψ b 0 0)
      (transformedDiffusivity J Jψ b 1 1)
      (transformedDiffusivity J Jψ b 0 1) := by
  have hbSymm : b.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hb.isHermitian
  have hSymm := transformedDiffusivity_isSymm J Jψ hbSymm
  have hPD := transformedDiffusivity_posDef hJ hb hJψ
  rw [eq_symMatrix2x2_of_isSymm hSymm] at hPD
  exact (symMatrix2x2_posDef_iff _ _ _).mp hPD

/-- Maximum eigenvalue $\psi_{\max} = \frac{1}{2}(c_{rr} + c_{ss} +
\sqrt{(c_{rr} - c_{ss})^2 + 4 c_{rs}^2})$ of `symMatrix2x2 cRR cSS cRS`. -/
noncomputable def psiMax (cRR cSS cRS : ℝ) : ℝ :=
  (cRR + cSS + √((cRR - cSS) ^ 2 + 4 * cRS ^ 2)) / 2

theorem psiMax_def :
    psiMax = fun cRR cSS cRS : ℝ ↦ (cRR + cSS + √((cRR - cSS) ^ 2 + 4 * cRS ^ 2)) / 2 := by rfl

theorem psiMax_eq (cRR cSS cRS : ℝ) :
    psiMax cRR cSS cRS = (cRR + cSS + √((cRR - cSS) ^ 2 + 4 * cRS ^ 2)) / 2 := by rfl

/-- Minimum eigenvalue $\psi_{\min} = \frac{1}{2}(c_{rr} + c_{ss} -
\sqrt{(c_{rr} - c_{ss})^2 + 4 c_{rs}^2})$ of `symMatrix2x2 cRR cSS cRS`. -/
noncomputable def psiMin (cRR cSS cRS : ℝ) : ℝ :=
  (cRR + cSS - √((cRR - cSS) ^ 2 + 4 * cRS ^ 2)) / 2

theorem psiMin_def :
    psiMin = fun cRR cSS cRS : ℝ ↦ (cRR + cSS - √((cRR - cSS) ^ 2 + 4 * cRS ^ 2)) / 2 := by rfl

theorem psiMin_eq (cRR cSS cRS : ℝ) :
    psiMin cRR cSS cRS = (cRR + cSS - √((cRR - cSS) ^ 2 + 4 * cRS ^ 2)) / 2 := by rfl

private theorem sq_sqrt_discriminant (cRR cSS cRS : ℝ) :
    √((cRR - cSS) ^ 2 + 4 * cRS ^ 2) ^ 2 = (cRR - cSS) ^ 2 + 4 * cRS ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem psiMin_add_psiMax (cRR cSS cRS : ℝ) :
    psiMin cRR cSS cRS + psiMax cRR cSS cRS = cRR + cSS := by
  rw [psiMin_eq, psiMax_eq]; ring

theorem psiMin_mul_psiMax (cRR cSS cRS : ℝ) :
    psiMin cRR cSS cRS * psiMax cRR cSS cRS = cRR * cSS - cRS ^ 2 := by
  rw [psiMin_eq, psiMax_eq]
  linear_combination -(sq_sqrt_discriminant cRR cSS cRS) / 4

theorem psiMin_le_psiMax (cRR cSS cRS : ℝ) :
    psiMin cRR cSS cRS ≤ psiMax cRR cSS cRS := by
  rw [psiMin_eq, psiMax_eq]
  linarith [Real.sqrt_nonneg ((cRR - cSS) ^ 2 + 4 * cRS ^ 2)]

theorem psiMin_le_left (cRR cSS cRS : ℝ) : psiMin cRR cSS cRS ≤ cRR := by
  rw [psiMin_eq]
  have hAbs : |cRR - cSS| ≤ √((cRR - cSS) ^ 2 + 4 * cRS ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg cRS])
  linarith [le_abs_self (cSS - cRR), abs_sub_comm cRR cSS]

theorem psiMin_le_right (cRR cSS cRS : ℝ) : psiMin cRR cSS cRS ≤ cSS := by
  rw [psiMin_eq]
  have hAbs : |cRR - cSS| ≤ √((cRR - cSS) ^ 2 + 4 * cRS ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg cRS])
  linarith [le_abs_self (cRR - cSS)]

theorem left_le_psiMax (cRR cSS cRS : ℝ) : cRR ≤ psiMax cRR cSS cRS := by
  linarith [psiMin_add_psiMax cRR cSS cRS, psiMin_le_right cRR cSS cRS]

theorem right_le_psiMax (cRR cSS cRS : ℝ) : cSS ≤ psiMax cRR cSS cRS := by
  linarith [psiMin_add_psiMax cRR cSS cRS, psiMin_le_left cRR cSS cRS]

theorem psiMax_pos {cRR cSS cRS : ℝ} (h : IsEllipticPointCoeff cRR cSS cRS) :
    0 < psiMax cRR cSS cRS := by
  linarith [h.1, left_le_psiMax cRR cSS cRS]

theorem psiMin_pos {cRR cSS cRS : ℝ} (h : IsEllipticPointCoeff cRR cSS cRS) :
    0 < psiMin cRR cSS cRS := by
  have hProd : 0 < psiMin cRR cSS cRS * psiMax cRR cSS cRS := by
    rw [psiMin_mul_psiMax]; linarith [h.2.2]
  have hMax : 0 < psiMax cRR cSS cRS := psiMax_pos h
  nlinarith

private theorem shifted_diag_mul_eq_sq (cRR cSS cRS : ℝ) :
    (cRR - psiMin cRR cSS cRS) * (cSS - psiMin cRR cSS cRS) = cRS ^ 2 := by
  rw [psiMin_eq]
  linear_combination (sq_sqrt_discriminant cRR cSS cRS) / 4

theorem det_symMatrix2x2_sub_psiMin (cRR cSS cRS : ℝ) :
    (symMatrix2x2 cRR cSS cRS - psiMin cRR cSS cRS • 1).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.zero_eq_one_iff,
    Nat.succ_succ_ne_one, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, sub_zero,
    symMatrix2x2_zero_zero, symMatrix2x2_zero_one, symMatrix2x2_one_zero, symMatrix2x2_one_one]
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp only [h10, ite_false, mul_zero, sub_zero]
  linarith [shifted_diag_mul_eq_sq cRR cSS cRS]

theorem det_symMatrix2x2_sub_psiMax (cRR cSS cRS : ℝ) :
    (symMatrix2x2 cRR cSS cRS - psiMax cRR cSS cRS • 1).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.zero_eq_one_iff,
    Nat.succ_succ_ne_one, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, sub_zero,
    symMatrix2x2_zero_zero, symMatrix2x2_zero_one, symMatrix2x2_one_zero, symMatrix2x2_one_one]
  have h10 : ((1 : Fin 2) = 0) = False := by decide
  simp only [h10, ite_false, mul_zero, sub_zero]
  rw [psiMax_eq]
  linear_combination (sq_sqrt_discriminant cRR cSS cRS) / 4

/-- Subtracting $\psi_{\min}$ from the diagonal entries yields a symmetric positive semidefinite
$2 \times 2$ matrix. -/
theorem symMatrix2x2_sub_psiMin_posSemidef (cRR cSS cRS : ℝ) :
    (symMatrix2x2 (cRR - psiMin cRR cSS cRS) (cSS - psiMin cRR cSS cRS) cRS).PosSemidef := by
  rw [symMatrix2x2_posSemidef_iff]
  exact ⟨by linarith [psiMin_le_left cRR cSS cRS], by linarith [psiMin_le_right cRR cSS cRS],
    by linarith [shifted_diag_mul_eq_sq cRR cSS cRS]⟩

/-- Pointwise quadratic-form nonnegativity after peeling off $\psi_{\min}$ from $c_{rr}$ and
$c_{ss}$. -/
theorem quadForm_sub_psiMin_nonneg (cRR cSS cRS x y : ℝ) :
    0 ≤ (cRR - psiMin cRR cSS cRS) * x ^ 2 + 2 * cRS * x * y +
      (cSS - psiMin cRR cSS cRS) * y ^ 2 := by
  have hPSD := (symMatrix2x2_sub_psiMin_posSemidef cRR cSS cRS).dotProduct_mulVec_nonneg ![x, y]
  rw [star_trivial, dotProduct_symMatrix2x2_mulVec] at hPSD
  simpa using hPSD

/-- Sharp coercivity bound when peeling off a fraction $\theta \, \psi_{\min}$ from the diagonal
diffusivity entries. -/
theorem quadForm_sub_theta_psiMin_ge (cRR cSS cRS θ x y : ℝ) :
    (1 - θ) * psiMin cRR cSS cRS * (x ^ 2 + y ^ 2) ≤
      (cRR - θ * psiMin cRR cSS cRS) * x ^ 2 + 2 * cRS * x * y +
        (cSS - θ * psiMin cRR cSS cRS) * y ^ 2 := by
  linarith [quadForm_sub_psiMin_nonneg cRR cSS cRS x y]

/-- Peeling off $\theta \, \psi_{\min}$ with $\theta < 1$ preserves strict pointwise ellipticity
under `IsEllipticPointCoeff`. -/
theorem isEllipticPointCoeff_sub_theta_psiMin
    {cRR cSS cRS θ : ℝ} (h : IsEllipticPointCoeff cRR cSS cRS) (hθ : θ < 1) :
    IsEllipticPointCoeff
      (cRR - θ * psiMin cRR cSS cRS)
      (cSS - θ * psiMin cRR cSS cRS)
      cRS := by
  have hPsi : 0 < psiMin cRR cSS cRS := psiMin_pos h
  have hGap : 0 < (1 - θ) * psiMin cRR cSS cRS := mul_pos (by linarith) hPsi
  have hLeL : 0 ≤ cRR - psiMin cRR cSS cRS := sub_nonneg.mpr (psiMin_le_left cRR cSS cRS)
  have hLeR : 0 ≤ cSS - psiMin cRR cSS cRS := sub_nonneg.mpr (psiMin_le_right cRR cSS cRS)
  have hProd := shifted_diag_mul_eq_sq cRR cSS cRS
  refine ⟨by linarith, by linarith, ?_⟩
  have hExpand :
      (cRR - θ * psiMin cRR cSS cRS) * (cSS - θ * psiMin cRR cSS cRS) - cRS ^ 2 =
        ((cRR - psiMin cRR cSS cRS) * (cSS - psiMin cRR cSS cRS) - cRS ^ 2) +
          ((1 - θ) * psiMin cRR cSS cRS) *
            ((cRR - psiMin cRR cSS cRS) + (cSS - psiMin cRR cSS cRS)) +
          ((1 - θ) * psiMin cRR cSS cRS) ^ 2 := by ring
  have hPos : 0 < ((1 - θ) * psiMin cRR cSS cRS) ^ 2 := sq_pos_of_pos hGap
  nlinarith

/-- Strict positive definiteness of the $\theta$-shifted $2 \times 2$ diffusivity matrix for any
$\theta < 1$. -/
theorem symMatrix2x2_sub_theta_psiMin_posDef
    {cRR cSS cRS θ : ℝ} (h : IsEllipticPointCoeff cRR cSS cRS) (hθ : θ < 1) :
    (symMatrix2x2
      (cRR - θ * psiMin cRR cSS cRS)
      (cSS - θ * psiMin cRR cSS cRS)
      cRS).PosDef :=
  (symMatrix2x2_posDef_iff _ _ _).mpr (isEllipticPointCoeff_sub_theta_psiMin h hθ)

/-- Grid-level ellipticity assumption: `IsEllipticPointCoeff` holds at every tensor-product grid
node `(i, j) : Fin (N + 1) × Fin (N + 1)`. -/
def IsEllipticGridCoeff {N : ℕ} (cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ) : Prop :=
  ∀ i j, IsEllipticPointCoeff (cRR i j) (cSS i j) (cRS i j)

theorem isEllipticGridCoeff_def {N : ℕ} :
    IsEllipticGridCoeff (N := N) =
      fun cRR cSS cRS ↦ ∀ i j, IsEllipticPointCoeff (cRR i j) (cSS i j) (cRS i j) := by rfl

@[simp, grind =]
theorem isEllipticGridCoeff_iff {N : ℕ} (cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ) :
    IsEllipticGridCoeff cRR cSS cRS ↔
      ∀ i j, IsEllipticPointCoeff (cRR i j) (cSS i j) (cRS i j) := by rfl

/-- Grid function of pointwise minimum diffusivity eigenvalues $\psi_{\min}^{ij}$. -/
noncomputable def gridPsiMin
    {N : ℕ} (cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ) (i j : Fin (N + 1)) : ℝ :=
  psiMin (cRR i j) (cSS i j) (cRS i j)

theorem gridPsiMin_def {N : ℕ} :
    gridPsiMin (N := N) = fun cRR cSS cRS i j ↦ psiMin (cRR i j) (cSS i j) (cRS i j) := by rfl

@[simp, grind =]
theorem gridPsiMin_apply
    {N : ℕ} (cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    gridPsiMin cRR cSS cRS i j = psiMin (cRR i j) (cSS i j) (cRS i j) := by rfl

/-- Grid function of pointwise maximum diffusivity eigenvalues $\psi_{\max}^{ij}$. -/
noncomputable def gridPsiMax
    {N : ℕ} (cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ) (i j : Fin (N + 1)) : ℝ :=
  psiMax (cRR i j) (cSS i j) (cRS i j)

theorem gridPsiMax_def {N : ℕ} :
    gridPsiMax (N := N) = fun cRR cSS cRS i j ↦ psiMax (cRR i j) (cSS i j) (cRS i j) := by rfl

@[simp, grind =]
theorem gridPsiMax_apply
    {N : ℕ} (cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ) (i j : Fin (N + 1)) :
    gridPsiMax cRR cSS cRS i j = psiMax (cRR i j) (cSS i j) (cRS i j) := by rfl

theorem gridPsiMin_pos
    {N : ℕ} {cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ}
    (h : IsEllipticGridCoeff cRR cSS cRS) (i j : Fin (N + 1)) :
    0 < gridPsiMin cRR cSS cRS i j :=
  psiMin_pos (h i j)

theorem gridPsiMax_pos
    {N : ℕ} {cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ}
    (h : IsEllipticGridCoeff cRR cSS cRS) (i j : Fin (N + 1)) :
    0 < gridPsiMax cRR cSS cRS i j :=
  psiMax_pos (h i j)

theorem isEllipticGridCoeff_sub_theta_gridPsiMin
    {N : ℕ} {cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ} {θ : ℝ}
    (h : IsEllipticGridCoeff cRR cSS cRS) (hθ : θ < 1) :
    IsEllipticGridCoeff
      (fun i j ↦ cRR i j - θ * gridPsiMin cRR cSS cRS i j)
      (fun i j ↦ cSS i j - θ * gridPsiMin cRR cSS cRS i j)
      cRS :=
  fun i j ↦ isEllipticPointCoeff_sub_theta_psiMin (h i j) hθ

end Papers.arxiv_2002_00116
