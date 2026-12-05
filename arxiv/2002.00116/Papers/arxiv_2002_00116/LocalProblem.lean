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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2002_00116.CurvilinearModel
public import Papers.arxiv_2002_00116.Operators

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Hybridized Problem, Boundary Elimination, and Positive Definiteness

This module formalizes the local block hybridized summation-by-parts (SBP) discretization,
symmetric interior-penalty numerical fluxes, Neumann boundary trace elimination, and the symmetric
positive definiteness theory of the local and Neumann-modified local operators from Jeremy E.
Kozdon, Brittany A. Erickson, and Lucas C. Wilcox, *Hybridized Summation-by-Parts Finite
Difference Methods* (`arXiv:2002.00116`, Sections 4.1–4.2 and Appendices A.1–A.2).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2002_00116

open scoped Matrix Kronecker

/-! ## 1. Local Hybridized Discretization and Face Matrices -/

/-- Norm-weighted hybridized symmetric interior-penalty numerical flux
$H \hat{\sigma}_k = G_k u - H \tau_k (L_k u - \lambda_k)$ along a block face. -/
def weightedIPFlux {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) (τ : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (lam : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  G *ᵥ u - (H * Matrix.diagonal τ) *ᵥ (L *ᵥ u - lam)

theorem weightedIPFlux_def {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) (τ : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (lam : Fin (N + 1) → ℝ) :
    weightedIPFlux H L G τ u lam = G *ᵥ u - (H * Matrix.diagonal τ) *ᵥ (L *ᵥ u - lam) := by rfl

@[simp, grind =] theorem weightedIPFlux_apply {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) (τ : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (lam : Fin (N + 1) → ℝ) (m : Fin (N + 1)) :
    weightedIPFlux H L G τ u lam m =
      (G *ᵥ u) m - ((H * Matrix.diagonal τ) *ᵥ (L *ᵥ u - lam)) m := by rfl
/-- Face coupling matrix $F_k = G_k^T - L_k^T H \tau_k$ mapping face traces into volume
vectors. -/
def faceCouplingMatrix {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) (τ : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Gᵀ - Lᵀ * (H * Matrix.diagonal τ)
theorem faceCouplingMatrix_def {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) (τ : Fin (N + 1) → ℝ) :
    faceCouplingMatrix H L G τ = Gᵀ - Lᵀ * (H * Matrix.diagonal τ) := by rfl
@[simp, grind =] theorem faceCouplingMatrix_apply {N : ℕ}
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) (τ : Fin (N + 1) → ℝ)
    (p : Fin (N + 1) × Fin (N + 1)) (m : Fin (N + 1)) :
    faceCouplingMatrix H L G τ p m = G m p - (Lᵀ * (H * Matrix.diagonal τ)) p m := by rfl
/-- Symmetric face penalty matrix $\mathbf{C}_k = -L_k^T G_k - G_k^T L_k + L_k^T H \tau_k L_k$. -/
def facePenaltyMatrix {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) (τ : Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  -Lᵀ * G - Gᵀ * L + Lᵀ * (H * Matrix.diagonal τ) * L
theorem facePenaltyMatrix_def {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) (τ : Fin (N + 1) → ℝ) :
    facePenaltyMatrix H L G τ = -Lᵀ * G - Gᵀ * L + Lᵀ * (H * Matrix.diagonal τ) * L := by rfl
@[simp, grind =] theorem facePenaltyMatrix_apply {N : ℕ}
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) (τ : Fin (N + 1) → ℝ)
    (p q : Fin (N + 1) × Fin (N + 1)) :
    facePenaltyMatrix H L G τ p q =
      (-Lᵀ * G - Gᵀ * L + Lᵀ * (H * Matrix.diagonal τ) * L) p q := by rfl
/-- For any diagonal 1D norm matrix $H = \mathrm{diag}(h_W)$, the face penalty matrix is
symmetric. -/
theorem isSymm_facePenaltyMatrix {N : ℕ} (hW : Fin (N + 1) → ℝ)
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) (τ : Fin (N + 1) → ℝ) :
    (facePenaltyMatrix (Matrix.diagonal hW) L G τ).IsSymm := by
  rw [Matrix.IsSymm, facePenaltyMatrix_def, Matrix.diagonal_mul_diagonal]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.neg_mul, Matrix.mul_assoc]; abel
/-- Simultaneous-approximation-term penalty identity rewriting
$G_k^T (L_k u - \lambda_k) + L_k^T (H \hat{\sigma}_k - G_k u)$ as $F_k (L_k u - \lambda_k)$. -/
theorem sat_penalty_eq_faceCouplingMatrix_mulVec {N : ℕ}
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) (τ : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (lam : Fin (N + 1) → ℝ) :
    Gᵀ *ᵥ (L *ᵥ u - lam) + Lᵀ *ᵥ (weightedIPFlux H L G τ u lam - G *ᵥ u) =
      faceCouplingMatrix H L G τ *ᵥ (L *ᵥ u - lam) := by
  rw [weightedIPFlux_def, faceCouplingMatrix_def, sub_sub_cancel_left, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec, Matrix.sub_mulVec, ← sub_eq_add_neg]
private theorem inv_diagonal_real {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, d i ≠ 0) : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  let u : (n → ℝ)ˣ := ⟨d, fun i ↦ (d i)⁻¹, funext fun i ↦ mul_inv_cancel₀ (hd i),
    funext fun i ↦ inv_mul_cancel₀ (hd i)⟩
  change (Matrix.diagonal (u : n → ℝ))⁻¹ = _; rw [Matrix.inv_diagonal, Ring.inverse_unit]; rfl
private theorem diagonal_mul_inv_eq_one {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℝ}
    (hd : ∀ i, d i ≠ 0) : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := n) (α := ℝ) using 2; ext i; exact mul_inv_cancel₀ (hd i)
/-- Completion-of-squares identity expressing the face penalty matrix via the face coupling matrix
and explicit inverse diagonal weights. -/
theorem facePenaltyMatrix_eq_faceCouplingMatrix_diag {N : ℕ}
    {hW : Fin (N + 1) → ℝ} {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) {τ : Fin (N + 1) → ℝ}
    (hH : H = Matrix.diagonal hW) (hw : ∀ m, hW m ≠ 0) (hτ : ∀ m, τ m ≠ 0) :
    facePenaltyMatrix H L G τ =
      faceCouplingMatrix H L G τ * Matrix.diagonal (fun m ↦ (hW m)⁻¹ * (τ m)⁻¹) *
          (faceCouplingMatrix H L G τ)ᵀ -
        Gᵀ * Matrix.diagonal (fun m ↦ (hW m)⁻¹ * (τ m)⁻¹) * G := by
  subst hH; let d := fun m ↦ hW m * τ m; let dinv := fun m ↦ (hW m)⁻¹ * (τ m)⁻¹
  have hd : Matrix.diagonal hW * Matrix.diagonal τ = Matrix.diagonal d := by
    simp [d, Matrix.diagonal_mul_diagonal]
  have hMulR : Matrix.diagonal d * Matrix.diagonal dinv = 1 := by
    rw [show dinv = fun m ↦ (d m)⁻¹ from funext fun m ↦ by simp [d, dinv, mul_inv_rev, mul_comm]]
    exact diagonal_mul_inv_eq_one fun m ↦ mul_ne_zero (hw m) (hτ m)
  have hMulL : Matrix.diagonal dinv * Matrix.diagonal d = 1 := by
    rwa [Matrix.diagonal_mul_diagonal, funext fun m ↦ mul_comm (d m) (dinv m),
      ← Matrix.diagonal_mul_diagonal] at hMulR
  rw [facePenaltyMatrix_def, faceCouplingMatrix_def, hd,
    show (Gᵀ - Lᵀ * Matrix.diagonal d)ᵀ = G - Matrix.diagonal d * L by
      simp [Matrix.transpose_sub, Matrix.transpose_mul]]
  calc -Lᵀ * G - Gᵀ * L + Lᵀ * Matrix.diagonal d * L
      = Gᵀ * Matrix.diagonal dinv * G - Gᵀ * (Matrix.diagonal dinv * Matrix.diagonal d) * L -
          Lᵀ * (Matrix.diagonal d * Matrix.diagonal dinv) * G +
          Lᵀ * (Matrix.diagonal d * Matrix.diagonal dinv) * Matrix.diagonal d * L -
          Gᵀ * Matrix.diagonal dinv * G := by
        rw [hMulL, hMulR]; simp only [Matrix.mul_one, Matrix.neg_mul]; abel
    _ = _ := by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
/-- Matrix-inverse form of the face penalty completion-of-squares identity:
$\mathbf{C}_k = F_k H^{-1} \tau_k^{-1} F_k^T - G_k^T H^{-1} \tau_k^{-1} G_k$. -/
theorem facePenaltyMatrix_eq_faceCouplingMatrix {N : ℕ}
    {hW : Fin (N + 1) → ℝ} {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (L G : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ) {τ : Fin (N + 1) → ℝ}
    (hH : H = Matrix.diagonal hW) (hw : ∀ m, hW m ≠ 0) (hτ : ∀ m, τ m ≠ 0) :
    facePenaltyMatrix H L G τ =
      faceCouplingMatrix H L G τ * (H⁻¹ * (Matrix.diagonal τ)⁻¹) *
          (faceCouplingMatrix H L G τ)ᵀ -
        Gᵀ * (H⁻¹ * (Matrix.diagonal τ)⁻¹) * G := by
  rw [hH, inv_diagonal_real hw, inv_diagonal_real hτ, Matrix.diagonal_mul_diagonal]
  exact facePenaltyMatrix_eq_faceCouplingMatrix_diag L G rfl hw hτ
/-- Local volume stiffness matrix
$\mathbf{A} = \mathbf{A}_{rr}^{(c_{rr})} + \mathbf{A}_{ss}^{(c_{ss})} +
\mathbf{A}_{rs}^{(c_{rs})} + \mathbf{A}_{sr}^{(c_{sr})}$. -/
def volumeMatrix {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  stiffRR H A1D cRR + stiffSS H A1D cSS + stiffRS Q cRS + stiffSR Q cSR
theorem volumeMatrix_def {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) :
    volumeMatrix H Q A1D cRR cSS cRS cSR =
      stiffRR H A1D cRR + stiffSS H A1D cSS + stiffRS Q cRS + stiffSR Q cSR := by rfl
@[simp, grind =] theorem volumeMatrix_apply {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (p q : Fin (N + 1) × Fin (N + 1)) :
    volumeMatrix H Q A1D cRR cSS cRS cSR p q =
      stiffRR H A1D cRR p q + stiffSS H A1D cSS p q +
        stiffRS Q cRS p q + stiffSR Q cSR p q := by rfl
/-- Local hybridized system matrix $\mathbf{M} = \mathbf{A} + \sum_{k=1}^4 \mathbf{C}_k$. -/
def localMatrix {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d0 dN : Fin (N + 1) → ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin 4 → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  volumeMatrix H Q A1D cRR cSS cRS cSR +
    ∑ k : Fin 4,
      facePenaltyMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k)
theorem localMatrix_def {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN : Fin (N + 1) → ℝ) (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin 4 → Fin (N + 1) → ℝ) :
    localMatrix H Q d0 dN A1D cRR cSS cRS cSR τ =
      volumeMatrix H Q A1D cRR cSS cRS cSR + ∑ k : Fin 4,
        facePenaltyMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) := by
  rfl
@[simp, grind =] theorem localMatrix_apply {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN : Fin (N + 1) → ℝ) (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin 4 → Fin (N + 1) → ℝ)
    (p q : Fin (N + 1) × Fin (N + 1)) :
    localMatrix H Q d0 dN A1D cRR cSS cRS cSR τ p q =
      volumeMatrix H Q A1D cRR cSS cRS cSR p q + ∑ k : Fin 4,
        facePenaltyMatrix H (faceExtract N k)
          (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) p q := by
  simp [localMatrix_def, Matrix.sum_apply]
/-- Local hybridized right-hand side vector
$\mathbf{q} = (H \otimes H) \mathbf{J} \mathbf{f} - \sum_{k=1}^4 F_k \lambda_k$. -/
def localRHS {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d0 dN : Fin (N + 1) → ℝ)
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin 4 → Fin (N + 1) → ℝ)
    (Jdiag : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ)
    (f : Fin (N + 1) × Fin (N + 1) → ℝ) (lam : Fin 4 → Fin (N + 1) → ℝ) :
    Fin (N + 1) × Fin (N + 1) → ℝ :=
  ((H ⊗ₖ H) * Jdiag) *ᵥ f - ∑ k : Fin 4,
    faceCouplingMatrix H (faceExtract N k) (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) *ᵥ lam k
theorem localRHS_def {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN : Fin (N + 1) → ℝ) (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ)
    (τ : Fin 4 → Fin (N + 1) → ℝ)
    (Jdiag : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ)
    (f : Fin (N + 1) × Fin (N + 1) → ℝ) (lam : Fin 4 → Fin (N + 1) → ℝ) :
    localRHS H Q d0 dN cRR cSS cRS cSR τ Jdiag f lam = ((H ⊗ₖ H) * Jdiag) *ᵥ f - ∑ k : Fin 4,
      faceCouplingMatrix H (faceExtract N k)
        (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) *ᵥ lam k := by rfl
@[simp, grind =] theorem localRHS_apply {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (d0 dN : Fin (N + 1) → ℝ) (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ)
    (τ : Fin 4 → Fin (N + 1) → ℝ)
    (Jdiag : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ)
    (f : Fin (N + 1) × Fin (N + 1) → ℝ) (lam : Fin 4 → Fin (N + 1) → ℝ)
    (p : Fin (N + 1) × Fin (N + 1)) :
    localRHS H Q d0 dN cRR cSS cRS cSR τ Jdiag f lam p =
      (((H ⊗ₖ H) * Jdiag) *ᵥ f) p - ∑ k : Fin 4,
        (faceCouplingMatrix H (faceExtract N k)
          (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) *ᵥ lam k) p := by
  simp [localRHS_def]
/-- Equivalence between the strong-form SAT local discretization with IP-H penalty vectors
$(H \otimes H) b_k = F_k (L_k u - \lambda_k)$ and the symmetric matrix system
$\mathbf{M} u = \mathbf{q}$. -/
theorem local_discretization_iff {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {d0 dN : Fin (N + 1) → ℝ}
    {D1D A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin 4 → Fin (N + 1) → ℝ)
    (Jdiag : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ)
    (f u : Fin (N + 1) × Fin (N + 1) → ℝ) (lam : Fin 4 → Fin (N + 1) → ℝ)
    (b : Fin 4 → Fin (N + 1) × Fin (N + 1) → ℝ) (hH : H = Matrix.diagonal hW) (hQ : Q = H * D)
    (hFirst : IsFirstDerivSBP H D)
    (hRR : ∀ j, IsSecondDerivSBP H d0 dN (fun i ↦ cRR i j)
      (D1D (fun i ↦ cRR i j)) (A1D (fun i ↦ cRR i j)))
    (hSS : ∀ i, IsSecondDerivSBP H d0 dN (fun j ↦ cSS i j)
      (D1D (fun j ↦ cSS i j)) (A1D (fun j ↦ cSS i j)))
    (hb : ∀ k : Fin 4, (H ⊗ₖ H) *ᵥ b k = faceCouplingMatrix H (faceExtract N k)
      (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) *ᵥ (faceExtract N k *ᵥ u - lam k)) :
    (-derivRR D1D cRR - derivRS D cRS - derivSR D cSR - derivSS D1D cSS) *ᵥ u =
        Jdiag *ᵥ f + ∑ k : Fin 4, b k ↔
      localMatrix H Q d0 dN A1D cRR cSS cRS cSR τ *ᵥ u =
        localRHS H Q d0 dN cRR cSS cRS cSR τ Jdiag f lam := by
  have hw : ∀ i, 0 < hW i := Matrix.posDef_diagonal_iff.mp (hH ▸ hFirst.posDef)
  have hHH_inj : Function.Injective (H ⊗ₖ H).mulVec :=
    (hH ▸ posDef_kronecker_diagonal hw hw).mulVec_injective
  have hPen (k : Fin 4) : facePenaltyMatrix H (faceExtract N k)
        (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) *ᵥ u =
      -((faceExtract N k)ᵀ * bndDerivOp H Q d0 dN cRR cSS cRS cSR k) *ᵥ u -
        (faceCouplingMatrix H (faceExtract N k)
          (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) * faceExtract N k) *ᵥ u := by
    rw [facePenaltyMatrix_def, faceCouplingMatrix_def, Matrix.sub_mul]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.neg_mul, Matrix.neg_mulVec]; abel
  rw [← hHH_inj.eq_iff, Matrix.mulVec_mulVec,
    volume_surface_splitting cRR cSS cRS cSR hH hQ hFirst hRR hSS,
    show stiffRR H A1D cRR + stiffRS Q cRS + stiffSR Q cSR + stiffSS H A1D cSS =
      volumeMatrix H Q A1D cRR cSS cRS cSR by rw [volumeMatrix_def]; abel,
    Matrix.mulVec_add, Matrix.mulVec_mulVec,
    show (H ⊗ₖ H) *ᵥ ∑ k : Fin 4, b k =
        (∑ k : Fin 4, faceCouplingMatrix H (faceExtract N k)
          (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) * faceExtract N k) *ᵥ u -
        ∑ k : Fin 4, faceCouplingMatrix H (faceExtract N k)
          (bndDerivOp H Q d0 dN cRR cSS cRS cSR k) (τ k) *ᵥ lam k by
      rw [Matrix.mulVec_sum, Matrix.sum_mulVec, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hb k, Matrix.mulVec_sub, Matrix.mulVec_mulVec],
    Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec, localMatrix_def,
    Matrix.add_mulVec, Matrix.sum_mulVec, localRHS_def]
  simp_rw [hPen, Matrix.neg_mulVec]; rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  constructor <;> intro hEq <;> ext p <;> have hp := congrFun hEq p <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hp ⊢ <;> linarith

/-! ## 2. Remainder Compatibility, Borrowing, Linearity, and Volume Splitting -/

/-- Two-dimensional remainder compatibility condition on `(stiffRR, stiffSS)`:
both stiffness operators decompose into the repeated first-derivative Kronecker form plus
symmetric positive semidefinite remainders, and both annihilate `ones2D N`. -/
def IsRemainderCompatible {N : ℕ} (H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS : Fin (N + 1) → Fin (N + 1) → ℝ) : Prop :=
  (∃ Rrr, Rrr.PosSemidef ∧ stiffRR H A1D cRR =
    ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Dᵀ) * gridDiag2D cRR * (H ⊗ₖ H) *
      ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ D) + Rrr) ∧
  (∃ Rss, Rss.PosSemidef ∧ stiffSS H A1D cSS =
    (Dᵀ ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) * gridDiag2D cSS * (H ⊗ₖ H) *
      (D ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) + Rss) ∧
  stiffRR H A1D cRR *ᵥ ones2D N = 0 ∧ stiffSS H A1D cSS *ᵥ ones2D N = 0
theorem isRemainderCompatible_def {N : ℕ} (H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS : Fin (N + 1) → Fin (N + 1) → ℝ) :
    IsRemainderCompatible H D A1D cRR cSS =
      ((∃ Rrr, Rrr.PosSemidef ∧ stiffRR H A1D cRR =
        ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Dᵀ) * gridDiag2D cRR * (H ⊗ₖ H) *
          ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ D) + Rrr) ∧
      (∃ Rss, Rss.PosSemidef ∧ stiffSS H A1D cSS =
        (Dᵀ ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) * gridDiag2D cSS * (H ⊗ₖ H) *
          (D ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) + Rss) ∧
      stiffRR H A1D cRR *ᵥ ones2D N = 0 ∧ stiffSS H A1D cSS *ᵥ ones2D N = 0) := by rfl
@[simp, grind =] theorem isRemainderCompatible_iff {N : ℕ}
    (H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS : Fin (N + 1) → Fin (N + 1) → ℝ) :
    IsRemainderCompatible H D A1D cRR cSS ↔
      (∃ Rrr, Rrr.PosSemidef ∧ stiffRR H A1D cRR =
        ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ Dᵀ) * gridDiag2D cRR * (H ⊗ₖ H) *
          ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ⊗ₖ D) + Rrr) ∧
      (∃ Rss, Rss.PosSemidef ∧ stiffSS H A1D cSS =
        (Dᵀ ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) * gridDiag2D cSS * (H ⊗ₖ H) *
          (D ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) + Rss) ∧
      stiffRR H A1D cRR *ᵥ ones2D N = 0 ∧ stiffSS H A1D cSS *ᵥ ones2D N = 0 := by rfl
/-- Family-level remainder compatibility across all entrywise nonnegative grid functions. -/
def IsRemainderCompatibleFamily {N : ℕ} (H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  ∀ cRR cSS : Fin (N + 1) → Fin (N + 1) → ℝ,
    (∀ i j, 0 ≤ cRR i j) → (∀ i j, 0 ≤ cSS i j) → IsRemainderCompatible H D A1D cRR cSS
theorem isRemainderCompatibleFamily_def {N : ℕ} (H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsRemainderCompatibleFamily H D A1D = (∀ cRR cSS : Fin (N + 1) → Fin (N + 1) → ℝ,
      (∀ i j, 0 ≤ cRR i j) → (∀ i j, 0 ≤ cSS i j) → IsRemainderCompatible H D A1D cRR cSS) := by
  rfl
@[simp, grind =] theorem isRemainderCompatibleFamily_iff {N : ℕ}
    (H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsRemainderCompatibleFamily H D A1D ↔ ∀ cRR cSS : Fin (N + 1) → Fin (N + 1) → ℝ,
      (∀ i j, 0 ≤ cRR i j) → (∀ i j, 0 ≤ cSS i j) → IsRemainderCompatible H D A1D cRR cSS := by
  rfl
/-- One-dimensional slice compatibility and constant-mode annihilation lift to two-dimensional
`IsRemainderCompatibleFamily`. -/
theorem isRemainderCompatibleFamily_of_1d {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 ≤ hW i)
    (hRem : ∀ c : Fin (N + 1) → ℝ, (∀ i, 0 ≤ c i) →
      (A1D c - Dᵀ * Matrix.diagonal c * H * D).PosSemidef)
    (hNull : ∀ c : Fin (N + 1) → ℝ, (∀ i, 0 ≤ c i) → A1D c *ᵥ ones1D N = 0) :
    IsRemainderCompatibleFamily H D A1D :=
  fun _ _ hcRR hcSS ↦
    ⟨⟨_, stiffRR_remainder_posSemidef hH hw fun j ↦ hRem _ fun i ↦ hcRR i j,
        (add_sub_cancel _ _).symm⟩,
      ⟨_, stiffSS_remainder_posSemidef hH hw fun i ↦ hRem _ fun j ↦ hcSS i j,
        (add_sub_cancel _ _).symm⟩,
      stiffRR_mulVec_ones2D H fun j ↦ hNull _ fun i ↦ hcRR i j,
      stiffSS_mulVec_ones2D H fun i ↦ hNull _ fun j ↦ hcSS i j⟩
/-- Boundary-derivative borrowing decomposition for two-dimensional stiffness operators
`(stiffRR, stiffSS)` with stencil width `l`, grid spacing `h`, and borrowing constant `β`. -/
def HasBorrowingEqualities {N : ℕ} (l : ℕ) (h β : ℝ)
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d0 dN : Fin (N + 1) → ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS : Fin (N + 1) → Fin (N + 1) → ℝ) : Prop :=
  ∃ ArrTilde AssTilde : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ,
    ArrTilde.PosSemidef ∧ AssTilde.PosSemidef ∧
    stiffRR H A1D cRR =
      (h * β) • ((kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) d0)ᵀ *
        (H * borrowMinR0 l cRR) * kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) d0) +
      (h * β) • ((kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) dN)ᵀ *
        (H * borrowMinRN l cRR) * kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) dN) +
      ArrTilde ∧
    stiffSS H A1D cSS =
      (h * β) • ((kronLeftRow d0 (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))ᵀ *
        (H * borrowMinS0 l cSS) * kronLeftRow d0 (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) +
      (h * β) • ((kronLeftRow dN (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))ᵀ *
        (H * borrowMinSN l cSS) * kronLeftRow dN (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)) +
      AssTilde
theorem hasBorrowingEqualities_def {N : ℕ} (l : ℕ) (h β : ℝ)
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d0 dN : Fin (N + 1) → ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS : Fin (N + 1) → Fin (N + 1) → ℝ) :
    HasBorrowingEqualities l h β H d0 dN A1D cRR cSS =
      (∃ ArrTilde AssTilde : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ,
        ArrTilde.PosSemidef ∧ AssTilde.PosSemidef ∧ stiffRR H A1D cRR = (h * β) •
          ((kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) d0)ᵀ *
            (H * borrowMinR0 l cRR) * kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) d0)
          + (h * β) • ((kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) dN)ᵀ *
            (H * borrowMinRN l cRR) * kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) dN)
          + ArrTilde ∧ stiffSS H A1D cSS = (h * β) •
          ((kronLeftRow d0 (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))ᵀ *
            (H * borrowMinS0 l cSS) * kronLeftRow d0 (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
          + (h * β) • ((kronLeftRow dN (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))ᵀ *
            (H * borrowMinSN l cSS) * kronLeftRow dN (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
          + AssTilde) := by rfl
@[simp, grind =] theorem hasBorrowingEqualities_iff {N : ℕ} (l : ℕ) (h β : ℝ)
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d0 dN : Fin (N + 1) → ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS : Fin (N + 1) → Fin (N + 1) → ℝ) :
    HasBorrowingEqualities l h β H d0 dN A1D cRR cSS ↔
      ∃ ArrTilde AssTilde : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ,
        ArrTilde.PosSemidef ∧ AssTilde.PosSemidef ∧ stiffRR H A1D cRR = (h * β) •
          ((kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) d0)ᵀ *
            (H * borrowMinR0 l cRR) * kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) d0)
          + (h * β) • ((kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) dN)ᵀ *
            (H * borrowMinRN l cRR) * kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) dN)
          + ArrTilde ∧ stiffSS H A1D cSS = (h * β) •
          ((kronLeftRow d0 (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))ᵀ *
            (H * borrowMinS0 l cSS) * kronLeftRow d0 (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
          + (h * β) • ((kronLeftRow dN (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))ᵀ *
            (H * borrowMinSN l cSS) * kronLeftRow dN (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))
          + AssTilde := by rfl
/-- One-dimensional slice borrowing inequalities lift to `HasBorrowingEqualities`. -/
theorem borrowing_lemma {N : ℕ} {l : ℕ} {h β : ℝ}
    {hW d0 dN : Fin (N + 1) → ℝ} {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 ≤ hW i)
    (hBorrowRR : ∀ j, (A1D (fun i ↦ cRR i j) -
      (h * β * borrowMinR0 l cRR j j) • Matrix.vecMulVec d0 d0 -
      (h * β * borrowMinRN l cRR j j) • Matrix.vecMulVec dN dN).PosSemidef)
    (hBorrowSS : ∀ i, (A1D (fun j ↦ cSS i j) -
      (h * β * borrowMinS0 l cSS i i) • Matrix.vecMulVec d0 d0 -
      (h * β * borrowMinSN l cSS i i) • Matrix.vecMulVec dN dN).PosSemidef) :
    HasBorrowingEqualities l h β H d0 dN A1D cRR cSS := by
  refine ⟨_, _, stiffRR_borrowing_posSemidef hH hw hBorrowRR,
    stiffSS_borrowing_posSemidef hH hw hBorrowSS, ?_, ?_⟩ <;> abel
/-- Family-level borrowing decomposition across all entrywise nonnegative grid functions. -/
def HasBorrowingEqualitiesFamily {N : ℕ} (l : ℕ) (h β : ℝ)
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d0 dN : Fin (N + 1) → ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  ∀ cRR cSS : Fin (N + 1) → Fin (N + 1) → ℝ,
    (∀ i j, 0 ≤ cRR i j) → (∀ i j, 0 ≤ cSS i j) →
      HasBorrowingEqualities l h β H d0 dN A1D cRR cSS
theorem hasBorrowingEqualitiesFamily_def {N : ℕ} (l : ℕ) (h β : ℝ)
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d0 dN : Fin (N + 1) → ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    HasBorrowingEqualitiesFamily l h β H d0 dN A1D = (∀ cRR cSS : Fin (N + 1) → Fin (N + 1) → ℝ,
      (∀ i j, 0 ≤ cRR i j) → (∀ i j, 0 ≤ cSS i j) →
        HasBorrowingEqualities l h β H d0 dN A1D cRR cSS) := by rfl
@[simp, grind =] theorem hasBorrowingEqualitiesFamily_iff {N : ℕ} (l : ℕ) (h β : ℝ)
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d0 dN : Fin (N + 1) → ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    HasBorrowingEqualitiesFamily l h β H d0 dN A1D ↔ ∀ cRR cSS : Fin (N + 1) → Fin (N + 1) → ℝ,
      (∀ i j, 0 ≤ cRR i j) → (∀ i j, 0 ≤ cSS i j) →
        HasBorrowingEqualities l h β H d0 dN A1D cRR cSS := by rfl
/-- Additive coefficient-splitting property of `stiffRR` and `stiffSS`. -/
def IsCoeffLinear2D {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  ∀ c δ : Fin (N + 1) → Fin (N + 1) → ℝ,
    stiffRR H A1D c = stiffRR H A1D (c - δ) + stiffRR H A1D δ ∧
    stiffSS H A1D c = stiffSS H A1D (c - δ) + stiffSS H A1D δ
theorem isCoeffLinear2D_def {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsCoeffLinear2D H A1D = (∀ c δ : Fin (N + 1) → Fin (N + 1) → ℝ,
      stiffRR H A1D c = stiffRR H A1D (c - δ) + stiffRR H A1D δ ∧
      stiffSS H A1D c = stiffSS H A1D (c - δ) + stiffSS H A1D δ) := by rfl
@[simp, grind =] theorem isCoeffLinear2D_iff {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    IsCoeffLinear2D H A1D ↔ ∀ c δ : Fin (N + 1) → Fin (N + 1) → ℝ,
      stiffRR H A1D c = stiffRR H A1D (c - δ) + stiffRR H A1D δ ∧
      stiffSS H A1D c = stiffSS H A1D (c - δ) + stiffSS H A1D δ := by rfl
/-- One-dimensional coefficient additivity of `A1D` implies `IsCoeffLinear2D`. -/
theorem isCoeffLinear2D_of_add {N : ℕ} (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hAdd : ∀ c₁ c₂, A1D (c₁ + c₂) = A1D c₁ + A1D c₂) :
    IsCoeffLinear2D H A1D :=
  fun c δ ↦ ⟨stiffRR_sub_add_cancel H hAdd c δ, stiffSS_sub_add_cancel H hAdd c δ⟩
/-- Shifted volume stiffness matrix
$\mathcal{A}^{(\delta)} = \mathbf{A}_{rr}^{(c_{rr} - \delta)} +
\mathbf{A}_{ss}^{(c_{ss} - \delta)} + \mathbf{A}_{rs}^{(c_{rs})} +
\mathbf{A}_{sr}^{(c_{rs})}$. -/
def shiftedVolumeMatrix {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS cRS δ : Fin (N + 1) → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ :=
  stiffRR H A1D (cRR - δ) + stiffSS H A1D (cSS - δ) + stiffRS Q cRS + stiffSR Q cRS
theorem shiftedVolumeMatrix_def {N : ℕ} (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS cRS δ : Fin (N + 1) → Fin (N + 1) → ℝ) :
    shiftedVolumeMatrix H Q A1D cRR cSS cRS δ =
      stiffRR H A1D (cRR - δ) + stiffSS H A1D (cSS - δ) + stiffRS Q cRS + stiffSR Q cRS := by rfl
@[simp, grind =] theorem shiftedVolumeMatrix_apply {N : ℕ}
    (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (cRR cSS cRS δ : Fin (N + 1) → Fin (N + 1) → ℝ) (p q : Fin (N + 1) × Fin (N + 1)) :
    shiftedVolumeMatrix H Q A1D cRR cSS cRS δ p q =
      stiffRR H A1D (cRR - δ) p q + stiffSS H A1D (cSS - δ) p q +
        stiffRS Q cRS p q + stiffSR Q cRS p q := by rfl
/-- Under `IsCoeffLinear2D`, `volumeMatrix` splits into `shiftedVolumeMatrix` plus the
diagonal-direction stiffness matrices of the shift `δ`. -/
theorem volumeMatrix_eq_shiftedVolumeMatrix_add {N : ℕ}
    (H Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (cRR cSS cRS δ : Fin (N + 1) → Fin (N + 1) → ℝ) (hLin : IsCoeffLinear2D H A1D) :
    volumeMatrix H Q A1D cRR cSS cRS cRS =
      shiftedVolumeMatrix H Q A1D cRR cSS cRS δ + stiffRR H A1D δ + stiffSS H A1D δ := by
  rw [volumeMatrix_def, shiftedVolumeMatrix_def, (hLin cRR δ).1, (hLin cSS δ).2]; abel
private abbrev idMat (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := 1
private theorem conjTranspose_real {m n : Type*} (M : Matrix m n ℝ) : Mᴴ = Mᵀ := by ext i j; simp
private theorem dotProduct_transpose_mul_mul_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (B₁ B₂ : Matrix m n ℝ) (M : Matrix m m ℝ) (u : n → ℝ) :
    u ⬝ᵥ ((B₁ᵀ * M * B₂) *ᵥ u) = (B₁ *ᵥ u) ⬝ᵥ (M *ᵥ (B₂ *ᵥ u)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
private theorem gridDiag2D_mul_kronecker_diag {N : ℕ} (hW : Fin (N + 1) → ℝ)
    (c : Fin (N + 1) → Fin (N + 1) → ℝ) :
    gridDiag2D c * (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW) =
      Matrix.diagonal (fun p : Fin (N + 1) × Fin (N + 1) ↦ hW p.1 * hW p.2 * c p.2 p.1) := by
  rw [gridDiag2D_def, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_mul_diagonal]
  ext p q; simp only [Matrix.diagonal_apply]; split_ifs <;> ring
private theorem one_kron_mulVec_apply {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (j i : Fin (N + 1)) :
    ((idMat N ⊗ₖ D) *ᵥ u) (j, i) = (D *ᵥ fun k ↦ u (j, k)) i := by
  simp only [idMat, Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
    ← Finset.univ_product_univ, Finset.sum_product]
  rw [Finset.sum_eq_single j] <;> simp +contextual [Ne.symm]
private theorem kron_one_mulVec_apply {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (j i : Fin (N + 1)) :
    ((D ⊗ₖ idMat N) *ᵥ u) (j, i) = (D *ᵥ fun k ↦ u (k, i)) j := by
  simp only [idMat, Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
    ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single i] <;> simp +contextual [Ne.symm]
private theorem diag_quadForm_nonneg {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {c : Fin (N + 1) → Fin (N + 1) → ℝ} (hw : ∀ i, 0 ≤ hW i) (hc : ∀ i j, 0 ≤ c i j) :
    (gridDiag2D c * (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW)).PosSemidef := by
  rw [gridDiag2D_mul_kronecker_diag]
  exact Matrix.PosSemidef.diagonal fun p ↦ mul_nonneg (mul_nonneg (hw p.1) (hw p.2)) (hc p.2 p.1)
private theorem stiffRR_posSemidef_of_rem {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS : Fin (N + 1) → Fin (N + 1) → ℝ} (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 ≤ hW i)
    (hcRR : ∀ i j, 0 ≤ cRR i j) (hRem : IsRemainderCompatible H D A1D cRR cSS) :
    (stiffRR H A1D cRR).PosSemidef := by
  obtain ⟨Rrr, hRrr, hEq⟩ := hRem.1; subst hH; rw [hEq]
  have hB : (idMat N ⊗ₖ D)ᴴ = idMat N ⊗ₖ Dᵀ := by
    rw [conjTranspose_real, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  simpa [Matrix.mul_assoc] using (show ((idMat N ⊗ₖ Dᵀ) * (gridDiag2D cRR *
    (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW)) * (idMat N ⊗ₖ D)).PosSemidef by
    rw [← hB]; exact (diag_quadForm_nonneg hw hcRR).conjTranspose_mul_mul_same _).add hRrr
private theorem stiffSS_posSemidef_of_rem {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS : Fin (N + 1) → Fin (N + 1) → ℝ} (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 ≤ hW i)
    (hcSS : ∀ i j, 0 ≤ cSS i j) (hRem : IsRemainderCompatible H D A1D cRR cSS) :
    (stiffSS H A1D cSS).PosSemidef := by
  obtain ⟨Rss, hRss, hEq⟩ := hRem.2.1; subst hH; rw [hEq]
  have hB : (D ⊗ₖ idMat N)ᴴ = Dᵀ ⊗ₖ idMat N := by
    rw [conjTranspose_real, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  simpa [Matrix.mul_assoc] using (show ((Dᵀ ⊗ₖ idMat N) * (gridDiag2D cSS *
    (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW)) * (D ⊗ₖ idMat N)).PosSemidef by
    rw [← hB]; exact (diag_quadForm_nonneg hw hcSS).conjTranspose_mul_mul_same _).add hRss
private theorem isHermitian_shiftedVolumeMatrix {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS cRS δ : Fin (N + 1) → Fin (N + 1) → ℝ} (hH : H = Matrix.diagonal hW)
    (hw : ∀ i, 0 ≤ hW i) (hcRR : ∀ i j, 0 ≤ (cRR - δ) i j) (hcSS : ∀ i j, 0 ≤ (cSS - δ) i j)
    (hRem : IsRemainderCompatible H D A1D (cRR - δ) (cSS - δ)) :
    (shiftedVolumeMatrix H Q A1D cRR cSS cRS δ).IsHermitian := by
  rw [shiftedVolumeMatrix_def, add_assoc (stiffRR H A1D (cRR - δ) + stiffSS H A1D (cSS - δ))]
  exact ((stiffRR_posSemidef_of_rem hH hw hcRR hRem).isHermitian.add
    (stiffSS_posSemidef_of_rem hH hw hcSS hRem).isHermitian).add
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_stiffRS_add_stiffSR Q cRS))
private theorem dotProduct_shiftedVolumeMatrix_ge {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS cRS δ : Fin (N + 1) → Fin (N + 1) → ℝ} (hH : H = Matrix.diagonal hW) (hQ : Q = H * D)
    (hRem : IsRemainderCompatible H D A1D (cRR - δ) (cSS - δ))
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    let ur := (idMat N ⊗ₖ D) *ᵥ u; let us := (D ⊗ₖ idMat N) *ᵥ u
    (∑ p : Fin (N + 1) × Fin (N + 1), hW p.1 * hW p.2 *
      ((cRR p.2 p.1 - δ p.2 p.1) * ur p ^ 2 + 2 * cRS p.2 p.1 * ur p * us p +
        (cSS p.2 p.1 - δ p.2 p.1) * us p ^ 2)) ≤
      u ⬝ᵥ (shiftedVolumeMatrix H Q A1D cRR cSS cRS δ *ᵥ u) := by
  dsimp only; let ur := (idMat N ⊗ₖ D) *ᵥ u; let us := (D ⊗ₖ idMat N) *ᵥ u
  obtain ⟨Rrr, hRrr, hEqRR⟩ := hRem.1; obtain ⟨Rss, hRss, hEqSS⟩ := hRem.2.1; subst hH hQ
  have hTrR : (idMat N ⊗ₖ D)ᵀ = idMat N ⊗ₖ Dᵀ := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  have hTrS : (D ⊗ₖ idMat N)ᵀ = Dᵀ ⊗ₖ idMat N := by
    rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]
  have hDiagDot (c : Fin (N + 1) → Fin (N + 1) → ℝ) (v w : Fin (N + 1) × Fin (N + 1) → ℝ) :
      v ⬝ᵥ ((gridDiag2D c * (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW)) *ᵥ w) =
        ∑ p : Fin (N + 1) × Fin (N + 1), hW p.1 * hW p.2 * c p.2 p.1 * v p * w p := by
    rw [gridDiag2D_mul_kronecker_diag]; simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hDiagB (c : Fin (N + 1) → Fin (N + 1) → ℝ) (B A R : Matrix (Fin (N + 1) × Fin (N + 1))
      (Fin (N + 1) × Fin (N + 1)) ℝ) (hR : R.PosSemidef)
      (hEq : A = Bᵀ * gridDiag2D c * (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW) * B + R) :
      (∑ p, hW p.1 * hW p.2 * c p.2 p.1 * (B *ᵥ u) p ^ 2) ≤ u ⬝ᵥ (A *ᵥ u) := by
    have h0 : 0 ≤ u ⬝ᵥ (R *ᵥ u) := by simpa using hR.dotProduct_mulVec_nonneg u
    rw [hEq, Matrix.add_mulVec, dotProduct_add, Matrix.mul_assoc Bᵀ,
      dotProduct_transpose_mul_mul_mulVec, hDiagDot]
    linarith [Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1)))) rfl
      fun p _ ↦ show hW p.1 * hW p.2 * c p.2 p.1 * (B *ᵥ u) p * (B *ᵥ u) p =
        hW p.1 * hW p.2 * c p.2 p.1 * (B *ᵥ u) p ^ 2 by ring]
  have hRR := hDiagB (cRR - δ) (idMat N ⊗ₖ D) (stiffRR (Matrix.diagonal hW) A1D (cRR - δ)) Rrr
    hRrr (by rw [hEqRR, hTrR])
  have hSS := hDiagB (cSS - δ) (D ⊗ₖ idMat N) (stiffSS (Matrix.diagonal hW) A1D (cSS - δ)) Rss
    hRss (by rw [hEqSS, hTrS])
  have hRS : u ⬝ᵥ (stiffRS (Matrix.diagonal hW * D) cRS *ᵥ u) =
      ∑ p, hW p.1 * hW p.2 * cRS p.2 p.1 * ur p * us p := by
    have hRS_eq : stiffRS (Matrix.diagonal hW * D) cRS = (idMat N ⊗ₖ D)ᵀ *
        (gridDiag2D cRS * (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW)) * (D ⊗ₖ idMat N) := by
      rw [stiffRS_def]
      change (idMat N ⊗ₖ (Matrix.diagonal hW * D)ᵀ) * gridDiag2D cRS *
          ((Matrix.diagonal hW * D) ⊗ₖ idMat N) = _
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose,
        show idMat N ⊗ₖ (Dᵀ * Matrix.diagonal hW) = (idMat N ⊗ₖ Dᵀ) *
          (idMat N ⊗ₖ Matrix.diagonal hW) by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul],
        show (Matrix.diagonal hW * D) ⊗ₖ idMat N = (Matrix.diagonal hW ⊗ₖ idMat N) *
          (D ⊗ₖ idMat N) by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one], hTrR,
        Matrix.mul_assoc ((idMat N ⊗ₖ Dᵀ) * _), Matrix.mul_assoc (idMat N ⊗ₖ Dᵀ),
        ← Matrix.mul_assoc (idMat N ⊗ₖ Matrix.diagonal hW), ← Matrix.mul_assoc _ _ (D ⊗ₖ idMat N),
        show (idMat N ⊗ₖ Matrix.diagonal hW) * gridDiag2D cRS * (Matrix.diagonal hW ⊗ₖ idMat N) =
          gridDiag2D cRS * (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW) by
          rw [show idMat N = Matrix.diagonal (fun _ ↦ 1) from Matrix.diagonal_one.symm,
            Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal,
            gridDiag2D_mul_kronecker_diag, gridDiag2D_def, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal]; congr 1; ext p; ring, ← Matrix.mul_assoc]
    rw [hRS_eq, dotProduct_transpose_mul_mul_mulVec, hDiagDot]
  have hSR : u ⬝ᵥ (stiffSR (Matrix.diagonal hW * D) cRS *ᵥ u) =
      u ⬝ᵥ (stiffRS (Matrix.diagonal hW * D) cRS *ᵥ u) := by
    rw [← stiffRS_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [shiftedVolumeMatrix_def]; simp only [Matrix.add_mulVec, dotProduct_add, hSR, hRS]
  have hSumEq := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1)))) rfl
    fun p _ ↦ show hW p.1 * hW p.2 * ((cRR p.2 p.1 - δ p.2 p.1) * ur p ^ 2 +
        2 * cRS p.2 p.1 * ur p * us p + (cSS p.2 p.1 - δ p.2 p.1) * us p ^ 2) =
      hW p.1 * hW p.2 * (cRR - δ) p.2 p.1 * ur p ^ 2 +
        hW p.1 * hW p.2 * (cSS - δ) p.2 p.1 * us p ^ 2 +
        2 * (hW p.1 * hW p.2 * cRS p.2 p.1 * ur p * us p) by simp; ring
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hSumEq; linarith
/-- Literal minimum-eigenvalue splitting of `volumeMatrix` at `δ = gridPsiMin cRR cSS cRS`. -/
theorem lemma_split_psiMin {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ} (hH : H = Matrix.diagonal hW)
    (hw : ∀ i, 0 ≤ hW i) (hQ : Q = H * D) (hD_ones : D *ᵥ ones1D N = 0)
    (hRem : IsRemainderCompatibleFamily H D A1D) (hLin : IsCoeffLinear2D H A1D)
    (hEll : IsEllipticGridCoeff cRR cSS cRS) :
    let ψ := gridPsiMin cRR cSS cRS
    volumeMatrix H Q A1D cRR cSS cRS cRS =
        shiftedVolumeMatrix H Q A1D cRR cSS cRS ψ + stiffRR H A1D ψ + stiffSS H A1D ψ ∧
      (shiftedVolumeMatrix H Q A1D cRR cSS cRS ψ).PosSemidef ∧
      (stiffRR H A1D ψ).PosSemidef ∧ (stiffSS H A1D ψ).PosSemidef ∧
      shiftedVolumeMatrix H Q A1D cRR cSS cRS ψ *ᵥ ones2D N = 0 := by
  dsimp only; let ψ := gridPsiMin cRR cSS cRS
  have hcRR : ∀ i j, 0 ≤ (cRR - ψ) i j := fun i j ↦ by
    simp only [ψ, Pi.sub_apply, gridPsiMin_apply, sub_nonneg]; exact psiMin_le_left _ _ _
  have hcSS : ∀ i j, 0 ≤ (cSS - ψ) i j := fun i j ↦ by
    simp only [ψ, Pi.sub_apply, gridPsiMin_apply, sub_nonneg]; exact psiMin_le_right _ _ _
  have hψ0 : ∀ i j, 0 ≤ ψ i j := fun i j ↦ (gridPsiMin_pos hEll i j).le
  have hRemShift := hRem (cRR - ψ) (cSS - ψ) hcRR hcSS; have hRemPsi := hRem ψ ψ hψ0 hψ0
  have hQ_ones : Q *ᵥ ones1D N = 0 := by
    rw [hQ, ← Matrix.mulVec_mulVec, hD_ones, Matrix.mulVec_zero]
  refine ⟨volumeMatrix_eq_shiftedVolumeMatrix_add H Q cRR cSS cRS ψ hLin,
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_shiftedVolumeMatrix hH hw hcRR hcSS hRemShift) fun u ↦ ?_,
    stiffRR_posSemidef_of_rem hH hw hψ0 hRemPsi, stiffSS_posSemidef_of_rem hH hw hψ0 hRemPsi, ?_⟩
  · have hNonneg : 0 ≤ ∑ p : Fin (N + 1) × Fin (N + 1), hW p.1 * hW p.2 *
        ((cRR p.2 p.1 - ψ p.2 p.1) * ((idMat N ⊗ₖ D) *ᵥ u) p ^ 2 +
          2 * cRS p.2 p.1 * ((idMat N ⊗ₖ D) *ᵥ u) p * ((D ⊗ₖ idMat N) *ᵥ u) p +
          (cSS p.2 p.1 - ψ p.2 p.1) * ((D ⊗ₖ idMat N) *ᵥ u) p ^ 2) :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (mul_nonneg (hw p.1) (hw p.2)) <| by
        simpa only [ψ, gridPsiMin_apply] using
          quadForm_sub_psiMin_nonneg (cRR p.2 p.1) (cSS p.2 p.1) (cRS p.2 p.1) _ _
    simpa only [star_trivial] using
      le_trans hNonneg (dotProduct_shiftedVolumeMatrix_ge hH hQ hRemShift u)
  · rw [shiftedVolumeMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      hRemShift.2.2.1, hRemShift.2.2.2, stiffRS_mulVec_ones2D cRS hQ_ones,
      stiffSR_mulVec_ones2D cRS hQ_ones]; simp
/-- Repaired sub-unit eigenvalue splitting of `volumeMatrix` at
`ψθ = θ • gridPsiMin cRR cSS cRS` for any `θ ∈ (0, 1)`, with exact constant-mode nullspace. -/
theorem lemma_split_theta_psiMin {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 < hW i) (hQ : Q = H * D)
    (hD_ker : ∀ v, D *ᵥ v = 0 ↔ ∃ α : ℝ, v = α • ones1D N)
    (hRem : IsRemainderCompatibleFamily H D A1D) (hLin : IsCoeffLinear2D H A1D)
    (hEll : IsEllipticGridCoeff cRR cSS cRS) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let ψθ := θ • gridPsiMin cRR cSS cRS
    volumeMatrix H Q A1D cRR cSS cRS cRS =
        shiftedVolumeMatrix H Q A1D cRR cSS cRS ψθ + stiffRR H A1D ψθ + stiffSS H A1D ψθ ∧
      (shiftedVolumeMatrix H Q A1D cRR cSS cRS ψθ).PosSemidef ∧
      (stiffRR H A1D ψθ).PosSemidef ∧ (stiffSS H A1D ψθ).PosSemidef ∧
      ∀ u : Fin (N + 1) × Fin (N + 1) → ℝ,
        shiftedVolumeMatrix H Q A1D cRR cSS cRS ψθ *ᵥ u = 0 ↔ ∃ α : ℝ, u = α • ones2D N := by
  dsimp only; let ψ := gridPsiMin cRR cSS cRS; let ψθ := θ • ψ
  have hw0 : ∀ i, 0 ≤ hW i := fun i ↦ (hw i).le
  have hEllShift := isEllipticGridCoeff_sub_theta_gridPsiMin hEll hθ1
  have hcRR : ∀ i j, 0 ≤ (cRR - ψθ) i j := fun i j ↦ ((isEllipticPointCoeff_iff _ _ _).mp
    ((isEllipticGridCoeff_iff _ _ _).mp hEllShift i j)).1.le
  have hcSS : ∀ i j, 0 ≤ (cSS - ψθ) i j := fun i j ↦ ((isEllipticPointCoeff_iff _ _ _).mp
    ((isEllipticGridCoeff_iff _ _ _).mp hEllShift i j)).2.1.le
  have hψθ0 : ∀ i j, 0 ≤ ψθ i j := fun i j ↦ mul_nonneg hθ0.le (gridPsiMin_pos hEll i j).le
  have hRemShift := hRem (cRR - ψθ) (cSS - ψθ) hcRR hcSS; have hRemPsi := hRem ψθ ψθ hψθ0 hψθ0
  have hD_ones : D *ᵥ ones1D N = 0 := (hD_ker (ones1D N)).mpr ⟨1, (one_smul ℝ _).symm⟩
  have hQ_ones : Q *ᵥ ones1D N = 0 := by
    rw [hQ, ← Matrix.mulVec_mulVec, hD_ones, Matrix.mulVec_zero]
  have hTerm0 (u) (p : Fin (N + 1) × Fin (N + 1)) : 0 ≤ hW p.1 * hW p.2 * (1 - θ) * ψ p.2 p.1 *
      (((idMat N ⊗ₖ D) *ᵥ u) p ^ 2 + ((D ⊗ₖ idMat N) *ᵥ u) p ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hw0 p.1) (hw0 p.2)) (sub_nonneg.mpr hθ1.le))
      (gridPsiMin_pos hEll p.2 p.1).le) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hCoercive (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
      (∑ p : Fin (N + 1) × Fin (N + 1), hW p.1 * hW p.2 * (1 - θ) * ψ p.2 p.1 *
        (((idMat N ⊗ₖ D) *ᵥ u) p ^ 2 + ((D ⊗ₖ idMat N) *ᵥ u) p ^ 2)) ≤
        u ⬝ᵥ (shiftedVolumeMatrix H Q A1D cRR cSS cRS ψθ *ᵥ u) :=
    le_trans (Finset.sum_le_sum fun p _ ↦ by
      simpa only [ψ, ψθ, gridPsiMin_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] using
        mul_le_mul_of_nonneg_left (quadForm_sub_theta_psiMin_ge (cRR p.2 p.1) (cSS p.2 p.1)
          (cRS p.2 p.1) θ (((idMat N ⊗ₖ D) *ᵥ u) p) (((D ⊗ₖ idMat N) *ᵥ u) p))
          (mul_nonneg (hw0 p.1) (hw0 p.2))) (dotProduct_shiftedVolumeMatrix_ge hH hQ hRemShift u)
  refine ⟨volumeMatrix_eq_shiftedVolumeMatrix_add H Q cRR cSS cRS ψθ hLin,
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_shiftedVolumeMatrix hH hw0 hcRR hcSS hRemShift) fun u ↦ by
        simpa only [star_trivial] using
          le_trans (Finset.sum_nonneg fun p _ ↦ hTerm0 u p) (hCoercive u),
    stiffRR_posSemidef_of_rem hH hw0 hψθ0 hRemPsi,
    stiffSS_posSemidef_of_rem hH hw0 hψθ0 hRemPsi, fun u ↦ ⟨fun hu ↦ ?_, ?_⟩⟩
  · have hAllZero := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ hTerm0 u p).mp (le_antisymm
      (by have := hCoercive u; rwa [hu, dotProduct_zero] at this)
      (Finset.sum_nonneg fun p _ ↦ hTerm0 u p))
    have hBothZero (j i) : ((idMat N ⊗ₖ D) *ᵥ u) (j, i) = 0 ∧
        ((D ⊗ₖ idMat N) *ᵥ u) (j, i) = 0 := by
      have hSq := (mul_eq_zero.mp (hAllZero (j, i) (Finset.mem_univ _))).resolve_left (mul_pos
        (mul_pos (mul_pos (hw j) (hw i)) (sub_pos.mpr hθ1)) (gridPsiMin_pos hEll i j)).ne'
      exact ⟨by nlinarith [sq_nonneg (((D ⊗ₖ idMat N) *ᵥ u) (j, i))],
        by nlinarith [sq_nonneg (((idMat N ⊗ₖ D) *ᵥ u) (j, i))]⟩
    have hConstR (j i) : u (j, i) = u (j, 0) := by
      obtain ⟨αj, hαj⟩ := (hD_ker _).mp <|
        funext fun k ↦ (one_kron_mulVec_apply D u j k).symm.trans (hBothZero j k).1
      have hi := congrFun hαj i; have h0 := congrFun hαj 0
      simp only [Pi.smul_apply, ones1D_apply, smul_eq_mul, mul_one] at hi h0
      exact hi.trans h0.symm
    obtain ⟨α, hα⟩ := (hD_ker (fun j ↦ u (j, 0))).mp <|
      funext fun j ↦ (kron_one_mulVec_apply D u j 0).symm.trans (hBothZero j 0).2
    refine ⟨α, ?_⟩; ext ⟨j, i⟩; rw [hConstR j i]
    simpa [ones2D_apply, ones1D_apply] using congrFun hα j
  · rintro ⟨α, rfl⟩
    rw [Matrix.mulVec_smul, shiftedVolumeMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.add_mulVec, hRemShift.2.2.1, hRemShift.2.2.2,
      stiffRS_mulVec_ones2D cRS hQ_ones, stiffSR_mulVec_ones2D cRS hQ_ones]; simp
/-! ## 3. Boundary Derivative Bounds, Rescaled Face Eigenvalues, and Penalty Thresholds -/
/-- Unscaled corner norm weight $\alpha = \min(H_{00}, H_{NN}) / h$. -/
noncomputable def cornerAlpha {N : ℕ} (h : ℝ) (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  min (H 0 0) (H (Fin.last N) (Fin.last N)) / h
theorem cornerAlpha_def {N : ℕ} :
    cornerAlpha (N := N) = fun h H ↦ min (H 0 0) (H (Fin.last N) (Fin.last N)) / h := by rfl
@[simp, grind =] theorem cornerAlpha_apply {N : ℕ} (h : ℝ)
    (H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    cornerAlpha h H = min (H 0 0) (H (Fin.last N) (Fin.last N)) / h := by rfl
theorem cornerAlpha_pos {N : ℕ} {h : ℝ} {hW : Fin (N + 1) → ℝ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hh : 0 < h) (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 < hW i) :
    0 < cornerAlpha h H := by
  rw [cornerAlpha_apply, hH, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  exact div_pos (lt_min (hw 0) (hw (Fin.last N))) hh
/-- Normal $r$-derivative vector $v_r^{0:} = (I \otimes d_0^T) u$ along face $r = 0$. -/
def vr0 {N : ℕ} (d0 : Fin (N + 1) → ℝ) (u : Fin (N + 1) × Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) d0 *ᵥ u
theorem vr0_def {N : ℕ} (d0 : Fin (N + 1) → ℝ) (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    vr0 d0 u = kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) d0 *ᵥ u := by rfl
@[simp, grind =] theorem vr0_apply {N : ℕ} (d0 : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    vr0 d0 u j = d0 ⬝ᵥ fun i ↦ u (j, i) := by rw [vr0_def, kronRightRow_mulVec, Matrix.one_mulVec]
/-- Normal $r$-derivative vector $v_r^{N:} = (I \otimes d_N^T) u$ along face $r = 1$. -/
def vrN {N : ℕ} (dN : Fin (N + 1) → ℝ) (u : Fin (N + 1) × Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) dN *ᵥ u
theorem vrN_def {N : ℕ} (dN : Fin (N + 1) → ℝ) (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    vrN dN u = kronRightRow (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) dN *ᵥ u := by rfl
@[simp, grind =] theorem vrN_apply {N : ℕ} (dN : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    vrN dN u j = dN ⬝ᵥ fun i ↦ u (j, i) := by rw [vrN_def, kronRightRow_mulVec, Matrix.one_mulVec]
/-- Tangential $r$-derivative vector $w_r^{:0} = (e_0^T \otimes D) u$ along face $s = 0$. -/
def wr0 {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  kronLeftRow (eZero N) D *ᵥ u
theorem wr0_def {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) : wr0 D u = kronLeftRow (eZero N) D *ᵥ u := by rfl
@[simp, grind =] theorem wr0_apply {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    wr0 D u i = (D *ᵥ fun k ↦ u (0, k)) i := by
  rw [wr0_def, kronLeftRow_mulVec]; dsimp only
  rw [Finset.sum_eq_single 0] <;> simp +contextual [Ne.symm]
/-- Tangential $r$-derivative vector $w_r^{:N} = (e_N^T \otimes D) u$ along face $s = 1$. -/
def wrN {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  kronLeftRow (eLast N) D *ᵥ u
theorem wrN_def {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) : wrN D u = kronLeftRow (eLast N) D *ᵥ u := by rfl
@[simp, grind =] theorem wrN_apply {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    wrN D u i = (D *ᵥ fun k ↦ u (Fin.last N, k)) i := by
  rw [wrN_def, kronLeftRow_mulVec]; dsimp only
  rw [Finset.sum_eq_single (Fin.last N)] <;> simp +contextual [Ne.symm]
/-- Tangential $s$-derivative vector $w_s^{0:} = (D \otimes e_0^T) u$ along face $r = 0$. -/
def ws0 {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  kronRightRow D (eZero N) *ᵥ u
theorem ws0_def {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) : ws0 D u = kronRightRow D (eZero N) *ᵥ u := by rfl
@[simp, grind =] theorem ws0_apply {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    ws0 D u j = (D *ᵥ fun k ↦ u (k, 0)) j := by rw [ws0_def, kronRightRow_mulVec]; simp
/-- Tangential $s$-derivative vector $w_s^{N:} = (D \otimes e_N^T) u$ along face $r = 1$. -/
def wsN {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  kronRightRow D (eLast N) *ᵥ u
theorem wsN_def {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) : wsN D u = kronRightRow D (eLast N) *ᵥ u := by rfl
@[simp, grind =] theorem wsN_apply {N : ℕ} (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    wsN D u j = (D *ᵥ fun k ↦ u (k, Fin.last N)) j := by rw [wsN_def, kronRightRow_mulVec]; simp
/-- Normal $s$-derivative vector $v_s^{:0} = (d_0^T \otimes I) u$ along face $s = 0$. -/
def vs0 {N : ℕ} (d0 : Fin (N + 1) → ℝ) (u : Fin (N + 1) × Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  kronLeftRow d0 (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) *ᵥ u
theorem vs0_def {N : ℕ} (d0 : Fin (N + 1) → ℝ) (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    vs0 d0 u = kronLeftRow d0 (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) *ᵥ u := by rfl
@[simp, grind =] theorem vs0_apply {N : ℕ} (d0 : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    vs0 d0 u i = d0 ⬝ᵥ fun j ↦ u (j, i) := by rw [vs0_def, kronLeftRow_mulVec]; simp [dotProduct]
/-- Normal $s$-derivative vector $v_s^{:N} = (d_N^T \otimes I) u$ along face $s = 1$. -/
def vsN {N : ℕ} (dN : Fin (N + 1) → ℝ) (u : Fin (N + 1) × Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  kronLeftRow dN (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) *ᵥ u
theorem vsN_def {N : ℕ} (dN : Fin (N + 1) → ℝ) (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    vsN dN u = kronLeftRow dN (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) *ᵥ u := by rfl
@[simp, grind =] theorem vsN_apply {N : ℕ} (dN : Fin (N + 1) → ℝ)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    vsN dN u i = dN ⬝ᵥ fun j ↦ u (j, i) := by rw [vsN_def, kronLeftRow_mulVec]; simp [dotProduct]
private theorem rem_two_endpoint_le {N : ℕ} {h : ℝ} {hW : Fin (N + 1) → ℝ}
    (b0 bN v0 vN w0 wN c0 cN f : Fin (N + 1) → ℝ) (ψ : Fin (N + 1) → Fin (N + 1) → ℝ)
    (K A R : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ)
    (hN : 1 ≤ N) (hh : 0 < h) (hw : ∀ k, 0 < hW k) (hv0 : v0 = w0) (hvN : vN = wN)
    (hb0p : ∀ k, 0 ≤ b0 k) (hbNp : ∀ k, 0 ≤ bN k) (hb0l : ∀ k, b0 k ≤ c0 k)
    (hbNl : ∀ k, bN k ≤ cN k) (hf : ∀ k, 0 ≤ f k)
    (h0_eq : hW 0 * ∑ k, hW k * c0 k * w0 k ^ 2 = f 0)
    (hN_eq : hW (Fin.last N) * ∑ k, hW k * cN k * wN k ^ 2 = f (Fin.last N))
    (hR : R.PosSemidef) (u : Fin (N + 1) × Fin (N + 1) → ℝ)
    (hEq : A = Kᵀ * gridDiag2D ψ * (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW) * K + R)
    (hQuad : (K *ᵥ u) ⬝ᵥ ((gridDiag2D ψ * (Matrix.diagonal hW ⊗ₖ Matrix.diagonal hW)) *ᵥ
      (K *ᵥ u)) = ∑ k, f k) :
    h * cornerAlpha h (Matrix.diagonal hW) *
        (v0 ⬝ᵥ ((Matrix.diagonal hW * Matrix.diagonal b0) *ᵥ v0)) +
      h * cornerAlpha h (Matrix.diagonal hW) *
        (vN ⬝ᵥ ((Matrix.diagonal hW * Matrix.diagonal bN) *ᵥ vN)) ≤ u ⬝ᵥ (A *ᵥ u) := by
  have hAlpha : h * cornerAlpha h (Matrix.diagonal hW) = min (hW 0) (hW (Fin.last N)) := by
    rw [cornerAlpha_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
      mul_div_cancel₀ _ hh.ne']
  have hBound (v w b cS : Fin (N + 1) → ℝ) (wE : ℝ) (hvw : v = w) (hBp : ∀ k, 0 ≤ b k)
      (hBl : ∀ k, b k ≤ cS k) (hwE : min (hW 0) (hW (Fin.last N)) ≤ wE) :
      min (hW 0) (hW (Fin.last N)) * (v ⬝ᵥ ((Matrix.diagonal hW * Matrix.diagonal b) *ᵥ v)) ≤
        wE * ∑ k, hW k * cS k * w k ^ 2 := by
    subst hvw
    have hDot : v ⬝ᵥ ((Matrix.diagonal hW * Matrix.diagonal b) *ᵥ v) =
        ∑ k, hW k * b k * v k ^ 2 := by
      rw [Matrix.diagonal_mul_diagonal]; simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hDot]
    exact mul_le_mul hwE (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hBl k) (hw k).le) (sq_nonneg _))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (hw k).le (hBp k)) (sq_nonneg _))
      (le_trans (le_min (hw 0).le (hw (Fin.last N)).le) hwE)
  have hne : (0 : Fin (N + 1)) ≠ Fin.last N := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have hEnd : f 0 + f (Fin.last N) ≤ ∑ k : Fin (N + 1), f k := by
    calc f 0 + f (Fin.last N) = ∑ k ∈ ({0, Fin.last N} : Finset (Fin (N + 1))), f k :=
          (Finset.sum_pair hne).symm
      _ ≤ ∑ k ∈ Finset.univ, f k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hf k
  have hT0 := hBound v0 w0 b0 c0 (hW 0) hv0 hb0p hb0l (min_le_left _ _)
  have hTN := hBound vN wN bN cN (hW (Fin.last N)) hvN hbNp hbNl (min_le_right _ _)
  have h0 : 0 ≤ u ⬝ᵥ (R *ᵥ u) := by simpa using hR.dotProduct_mulVec_nonneg u
  rw [hEq, Matrix.add_mulVec, dotProduct_add, Matrix.mul_assoc Kᵀ,
    dotProduct_transpose_mul_mul_mulVec, hQuad, hAlpha]; linarith
private theorem borrow_pair_le {N : ℕ} {a : ℝ}
    {K₀ Kₙ : Matrix (Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ}
    {T A : Matrix (Fin (N + 1) × Fin (N + 1)) (Fin (N + 1) × Fin (N + 1)) ℝ}
    {B₀ Bₙ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hPSD : T.PosSemidef)
    (hEq : A = a • (K₀ᵀ * B₀ * K₀) + a • (Kₙᵀ * Bₙ * Kₙ) + T)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    a * ((K₀ *ᵥ u) ⬝ᵥ (B₀ *ᵥ (K₀ *ᵥ u))) + a * ((Kₙ *ᵥ u) ⬝ᵥ (Bₙ *ᵥ (Kₙ *ᵥ u))) ≤
      u ⬝ᵥ (A *ᵥ u) := by
  have h0 : 0 ≤ u ⬝ᵥ (T *ᵥ u) := by simpa using hPSD.dotProduct_mulVec_nonneg u
  rw [hEq, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
    Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
    dotProduct_transpose_mul_mul_mulVec, dotProduct_transpose_mul_mul_mulVec,
    smul_eq_mul, smul_eq_mul]; linarith
/-- Combined borrowing and remainder lower bound on `u ⬝ᵥ (stiffRR H A1D ψ *ᵥ u)` in terms of
normal boundary derivatives `vr0`, `vrN` and tangential boundary derivatives `wr0`, `wrN`. -/
theorem bound_deriv_stiffRR {N : ℕ} {l : ℕ} {h β : ℝ} {hW d0 dN : Fin (N + 1) → ℝ}
    {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {ψ : Fin (N + 1) → Fin (N + 1) → ℝ} (hN : 1 ≤ N) (hh : 0 < h) (_hβ : 0 < β)
    (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 < hW i) (hψ : ∀ i j, 0 < ψ i j)
    (hRem : IsRemainderCompatible H D A1D ψ ψ)
    (hBorrow : HasBorrowingEqualities l h β H d0 dN A1D ψ ψ) (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    (1 / 2 : ℝ) * (h * β * (vr0 d0 u ⬝ᵥ ((H * borrowMinR0 l ψ) *ᵥ vr0 d0 u)) +
        h * β * (vrN dN u ⬝ᵥ ((H * borrowMinRN l ψ) *ᵥ vrN dN u))) +
      (1 / 2 : ℝ) * (h * cornerAlpha h H * (wr0 D u ⬝ᵥ ((H * borrowMinS0 l ψ) *ᵥ wr0 D u)) +
        h * cornerAlpha h H * (wrN D u ⬝ᵥ ((H * borrowMinSN l ψ) *ᵥ wrN D u))) ≤
      u ⬝ᵥ (stiffRR H A1D ψ *ᵥ u) := by
  obtain ⟨ArrTilde, _, hArrPSD, _, hEqB, _⟩ := hBorrow
  have hFirst := borrow_pair_le hArrPSD hEqB u
  obtain ⟨Rrr, hRrrPSD, hEq⟩ := hRem.1; subst hH
  have hSecond := rem_two_endpoint_le (fun i ↦ borrowMinS0 l ψ i i) (fun i ↦ borrowMinSN l ψ i i)
    (wr0 D u) (wrN D u) (fun i ↦ ((idMat N ⊗ₖ D) *ᵥ u) (0, i))
    (fun i ↦ ((idMat N ⊗ₖ D) *ᵥ u) (Fin.last N, i)) (fun i ↦ ψ i 0) (fun i ↦ ψ i (Fin.last N))
    (fun j ↦ hW j * ∑ i, hW i * ψ i j * ((idMat N ⊗ₖ D) *ᵥ u) (j, i) ^ 2) ψ (idMat N ⊗ₖ D)
    (stiffRR (Matrix.diagonal hW) A1D ψ) Rrr hN hh hw
    (funext fun i ↦ (wr0_apply D u i).trans (one_kron_mulVec_apply D u 0 i).symm)
    (funext fun i ↦ (wrN_apply D u i).trans (one_kron_mulVec_apply D u (Fin.last N) i).symm)
    (fun i ↦ (borrowMinS0_diag_pos l hψ i).le) (fun i ↦ (borrowMinSN_diag_pos l hψ i).le)
    (borrowMinS0_diag_le_zero l ψ) (borrowMinSN_diag_le_last l ψ)
    (fun j ↦ mul_nonneg (hw j).le (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (hw i).le (hψ i j).le) (sq_nonneg _))) rfl rfl hRrrPSD u
    (by rw [hEq, show (idMat N ⊗ₖ D)ᵀ = idMat N ⊗ₖ Dᵀ by
      rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]])
    (by
      rw [gridDiag2D_mul_kronecker_diag]; simp only [dotProduct, Matrix.mulVec_diagonal,
        ← Finset.univ_product_univ, Finset.sum_product, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [show Matrix.diagonal (fun i ↦ borrowMinS0 l ψ i i) = borrowMinS0 l ψ by
      ext a b; simp [borrowMinS0_apply, Matrix.diagonal_apply],
    show Matrix.diagonal (fun i ↦ borrowMinSN l ψ i i) = borrowMinSN l ψ by
      ext a b; simp [borrowMinSN_apply, Matrix.diagonal_apply]] at hSecond
  rw [← vr0_def, ← vrN_def] at hFirst; linarith
/-- Combined borrowing and remainder lower bound on `u ⬝ᵥ (stiffSS H A1D ψ *ᵥ u)` in terms of
tangential boundary derivatives `ws0`, `wsN` and normal boundary derivatives `vs0`, `vsN`. -/
theorem bound_deriv_stiffSS {N : ℕ} {l : ℕ} {h β : ℝ} {hW d0 dN : Fin (N + 1) → ℝ}
    {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {ψ : Fin (N + 1) → Fin (N + 1) → ℝ} (hN : 1 ≤ N) (hh : 0 < h) (_hβ : 0 < β)
    (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 < hW i) (hψ : ∀ i j, 0 < ψ i j)
    (hRem : IsRemainderCompatible H D A1D ψ ψ)
    (hBorrow : HasBorrowingEqualities l h β H d0 dN A1D ψ ψ) (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    (1 / 2 : ℝ) * (h * cornerAlpha h H * (ws0 D u ⬝ᵥ ((H * borrowMinR0 l ψ) *ᵥ ws0 D u)) +
        h * cornerAlpha h H * (wsN D u ⬝ᵥ ((H * borrowMinRN l ψ) *ᵥ wsN D u))) +
      (1 / 2 : ℝ) * (h * β * (vs0 d0 u ⬝ᵥ ((H * borrowMinS0 l ψ) *ᵥ vs0 d0 u)) +
        h * β * (vsN dN u ⬝ᵥ ((H * borrowMinSN l ψ) *ᵥ vsN dN u))) ≤
      u ⬝ᵥ (stiffSS H A1D ψ *ᵥ u) := by
  obtain ⟨_, AssTilde, _, hAssPSD, _, hEqB⟩ := hBorrow
  have hFirst := borrow_pair_le hAssPSD hEqB u
  obtain ⟨Rss, hRssPSD, hEq⟩ := hRem.2.1; subst hH
  have hSecond := rem_two_endpoint_le (fun j ↦ borrowMinR0 l ψ j j) (fun j ↦ borrowMinRN l ψ j j)
    (ws0 D u) (wsN D u) (fun j ↦ ((D ⊗ₖ idMat N) *ᵥ u) (j, 0))
    (fun j ↦ ((D ⊗ₖ idMat N) *ᵥ u) (j, Fin.last N)) (fun j ↦ ψ 0 j) (fun j ↦ ψ (Fin.last N) j)
    (fun i ↦ hW i * ∑ j, hW j * ψ i j * ((D ⊗ₖ idMat N) *ᵥ u) (j, i) ^ 2) ψ (D ⊗ₖ idMat N)
    (stiffSS (Matrix.diagonal hW) A1D ψ) Rss hN hh hw
    (funext fun j ↦ (ws0_apply D u j).trans (kron_one_mulVec_apply D u j 0).symm)
    (funext fun j ↦ (wsN_apply D u j).trans (kron_one_mulVec_apply D u j (Fin.last N)).symm)
    (fun j ↦ (borrowMinR0_diag_pos l hψ j).le) (fun j ↦ (borrowMinRN_diag_pos l hψ j).le)
    (borrowMinR0_diag_le_zero l ψ) (borrowMinRN_diag_le_last l ψ)
    (fun i ↦ mul_nonneg (hw i).le (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hw j).le (hψ i j).le) (sq_nonneg _))) rfl rfl hRssPSD u
    (by rw [hEq, show (D ⊗ₖ idMat N)ᵀ = Dᵀ ⊗ₖ idMat N by
      rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one]])
    (by
      rw [gridDiag2D_mul_kronecker_diag]; simp only [dotProduct, Matrix.mulVec_diagonal,
        ← Finset.univ_product_univ, Finset.sum_product]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [show Matrix.diagonal (fun j ↦ borrowMinR0 l ψ j j) = borrowMinR0 l ψ by
      ext a b; simp [borrowMinR0_apply, Matrix.diagonal_apply],
    show Matrix.diagonal (fun j ↦ borrowMinRN l ψ j j) = borrowMinRN l ψ by
      ext a b; simp [borrowMinRN_apply, Matrix.diagonal_apply]] at hSecond
  rw [← vs0_def, ← vsN_def] at hFirst; linarith
/-- Specialization of `bound_deriv_stiffRR` and `bound_deriv_stiffSS` to the pointwise minimum
diffusivity eigenvalue `gridPsiMin cRR cSS cRS`. -/
theorem lemma_bound_deriv {N : ℕ} {l : ℕ} {h β : ℝ} {hW d0 dN : Fin (N + 1) → ℝ}
    {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ} (hN : 1 ≤ N) (hh : 0 < h) (hβ : 0 < β)
    (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 < hW i) (hEll : IsEllipticGridCoeff cRR cSS cRS)
    (hRem : IsRemainderCompatible H D A1D (gridPsiMin cRR cSS cRS) (gridPsiMin cRR cSS cRS))
    (hBorrow : HasBorrowingEqualities l h β H d0 dN A1D
      (gridPsiMin cRR cSS cRS) (gridPsiMin cRR cSS cRS)) (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    let ψ := gridPsiMin cRR cSS cRS
    (1 / 2 : ℝ) * (h * β * (vr0 d0 u ⬝ᵥ ((H * borrowMinR0 l ψ) *ᵥ vr0 d0 u)) +
        h * β * (vrN dN u ⬝ᵥ ((H * borrowMinRN l ψ) *ᵥ vrN dN u))) +
      (1 / 2 : ℝ) * (h * cornerAlpha h H * (wr0 D u ⬝ᵥ ((H * borrowMinS0 l ψ) *ᵥ wr0 D u)) +
        h * cornerAlpha h H * (wrN D u ⬝ᵥ ((H * borrowMinSN l ψ) *ᵥ wrN D u))) ≤
      u ⬝ᵥ (stiffRR H A1D ψ *ᵥ u) ∧
    (1 / 2 : ℝ) * (h * cornerAlpha h H * (ws0 D u ⬝ᵥ ((H * borrowMinR0 l ψ) *ᵥ ws0 D u)) +
        h * cornerAlpha h H * (wsN D u ⬝ᵥ ((H * borrowMinRN l ψ) *ᵥ wsN D u))) +
      (1 / 2 : ℝ) * (h * β * (vs0 d0 u ⬝ᵥ ((H * borrowMinS0 l ψ) *ᵥ vs0 d0 u)) +
        h * β * (vsN dN u ⬝ᵥ ((H * borrowMinSN l ψ) *ᵥ vsN dN u))) ≤
      u ⬝ᵥ (stiffSS H A1D ψ *ᵥ u) :=
  ⟨bound_deriv_stiffRR hN hh hβ hH hw (gridPsiMin_pos hEll) hRem hBorrow u,
    bound_deriv_stiffSS hN hh hβ hH hw (gridPsiMin_pos hEll) hRem hBorrow u⟩
/-- Specialization of `bound_deriv_stiffRR` and `bound_deriv_stiffSS` to a positively scaled
minimum eigenvalue grid function `θ • gridPsiMin cRR cSS cRS`. -/
theorem lemma_bound_deriv_theta {N : ℕ} {l : ℕ} {h β θ : ℝ} {hW d0 dN : Fin (N + 1) → ℝ}
    {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {A1D : (Fin (N + 1) → ℝ) → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ} (hN : 1 ≤ N) (hh : 0 < h) (hβ : 0 < β)
    (hθ : 0 < θ) (hH : H = Matrix.diagonal hW) (hw : ∀ i, 0 < hW i)
    (hEll : IsEllipticGridCoeff cRR cSS cRS)
    (hRem : IsRemainderCompatible H D A1D
      (θ • gridPsiMin cRR cSS cRS) (θ • gridPsiMin cRR cSS cRS))
    (hBorrow : HasBorrowingEqualities l h β H d0 dN A1D
      (θ • gridPsiMin cRR cSS cRS) (θ • gridPsiMin cRR cSS cRS))
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    let ψθ := θ • gridPsiMin cRR cSS cRS
    (1 / 2 : ℝ) * (h * β * (vr0 d0 u ⬝ᵥ ((H * borrowMinR0 l ψθ) *ᵥ vr0 d0 u)) +
        h * β * (vrN dN u ⬝ᵥ ((H * borrowMinRN l ψθ) *ᵥ vrN dN u))) +
      (1 / 2 : ℝ) * (h * cornerAlpha h H * (wr0 D u ⬝ᵥ ((H * borrowMinS0 l ψθ) *ᵥ wr0 D u)) +
        h * cornerAlpha h H * (wrN D u ⬝ᵥ ((H * borrowMinSN l ψθ) *ᵥ wrN D u))) ≤
      u ⬝ᵥ (stiffRR H A1D ψθ *ᵥ u) ∧
    (1 / 2 : ℝ) * (h * cornerAlpha h H * (ws0 D u ⬝ᵥ ((H * borrowMinR0 l ψθ) *ᵥ ws0 D u)) +
        h * cornerAlpha h H * (wsN D u ⬝ᵥ ((H * borrowMinRN l ψθ) *ᵥ wsN D u))) +
      (1 / 2 : ℝ) * (h * β * (vs0 d0 u ⬝ᵥ ((H * borrowMinS0 l ψθ) *ᵥ vs0 d0 u)) +
        h * β * (vsN dN u ⬝ᵥ ((H * borrowMinSN l ψθ) *ᵥ vsN dN u))) ≤
      u ⬝ᵥ (stiffSS H A1D ψθ *ᵥ u) :=
  have hψθ : ∀ i j, 0 < (θ • gridPsiMin cRR cSS cRS) i j := fun i j ↦
    mul_pos hθ (gridPsiMin_pos hEll i j)
  ⟨bound_deriv_stiffRR hN hh hβ hH hw hψθ hRem hBorrow u,
    bound_deriv_stiffSS hN hh hβ hH hw hψθ hRem hBorrow u⟩
private theorem kronRight_mulVec_fac {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hH : H = Matrix.diagonal hW)
    (c1 c2 w1 w2 : Fin (N + 1) → ℝ) (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    (kronRightRow (H * Matrix.diagonal c1) w1 +
      kronRightRow (Matrix.diagonal c2 * (H * D)) w2) *ᵥ u =
      H *ᵥ (Matrix.diagonal c1 *ᵥ (kronRightRow 1 w1 *ᵥ u) +
        Matrix.diagonal c2 *ᵥ (kronRightRow D w2 *ᵥ u)) := by
  have hC : Matrix.diagonal c2 * (H * D) = H * Matrix.diagonal c2 * D := by
    rw [← Matrix.mul_assoc, hH]; simp [Matrix.diagonal_mul_diagonal, mul_comm]
  rw [Matrix.add_mulVec, Matrix.mulVec_add, hC,
    show kronRightRow (H * Matrix.diagonal c1) w1 *ᵥ u =
      H *ᵥ (Matrix.diagonal c1 *ᵥ (kronRightRow 1 w1 *ᵥ u)) by
      rw [← Matrix.mul_one (H * Matrix.diagonal c1), ← mul_kronRightRow, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec],
    show kronRightRow (H * Matrix.diagonal c2 * D) w2 *ᵥ u =
      H *ᵥ (Matrix.diagonal c2 *ᵥ (kronRightRow D w2 *ᵥ u)) by
      rw [Matrix.mul_assoc H, ← mul_kronRightRow, ← mul_kronRightRow, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]]
private theorem kronLeft_mulVec_fac {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hH : H = Matrix.diagonal hW)
    (c1 c2 w1 w2 : Fin (N + 1) → ℝ) (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    (kronLeftRow w1 (H * Matrix.diagonal c1) +
      kronLeftRow w2 (Matrix.diagonal c2 * (H * D))) *ᵥ u =
      H *ᵥ (Matrix.diagonal c1 *ᵥ (kronLeftRow w1 1 *ᵥ u) +
        Matrix.diagonal c2 *ᵥ (kronLeftRow w2 D *ᵥ u)) := by
  have hC : Matrix.diagonal c2 * (H * D) = H * Matrix.diagonal c2 * D := by
    rw [← Matrix.mul_assoc, hH]; simp [Matrix.diagonal_mul_diagonal, mul_comm]
  rw [Matrix.add_mulVec, Matrix.mulVec_add, hC,
    show kronLeftRow w1 (H * Matrix.diagonal c1) *ᵥ u =
      H *ᵥ (Matrix.diagonal c1 *ᵥ (kronLeftRow w1 1 *ᵥ u)) by
      rw [← Matrix.mul_one (H * Matrix.diagonal c1), ← mul_kronLeftRow, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec],
    show kronLeftRow w2 (H * Matrix.diagonal c2 * D) *ᵥ u =
      H *ᵥ (Matrix.diagonal c2 *ᵥ (kronLeftRow w2 D *ᵥ u)) by
      rw [Matrix.mul_assoc H, ← mul_kronLeftRow, ← mul_kronLeftRow, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]]
private theorem diag_quadForm_cancel_H {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (τ : Fin (N + 1) → ℝ)
    (hH : H = Matrix.diagonal hW) (hw : ∀ m, hW m ≠ 0) (z : Fin (N + 1) → ℝ) :
    (H *ᵥ z) ⬝ᵥ ((H⁻¹ * (Matrix.diagonal τ)⁻¹) *ᵥ (H *ᵥ z)) =
      z ⬝ᵥ ((H * (Matrix.diagonal τ)⁻¹) *ᵥ z) := by
  subst hH; simp only [inv_diagonal_real hw, Matrix.inv_diagonal, Matrix.diagonal_mul_diagonal,
    dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  calc hW m * z m * (((hW m)⁻¹ * Ring.inverse τ m) * (hW m * z m))
      = (hW m * (hW m)⁻¹) * (z m * (hW m * Ring.inverse τ m * z m)) := by ring
    _ = z m * (hW m * Ring.inverse τ m * z m) := by rw [mul_inv_cancel₀ (hw m), one_mul]
/-- Face $k = 0$ ($r = 0$) boundary-flux quadratic form identity. -/
theorem bndDerivOp_quadForm_zero {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (d0 dN : Fin (N + 1) → ℝ)
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin (N + 1) → ℝ)
    (hH : H = Matrix.diagonal hW) (hw : ∀ m, hW m ≠ 0) (hQ : Q = H * D)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    u ⬝ᵥ (((bndDerivOp H Q d0 dN cRR cSS cRS cSR 0)ᵀ * (H⁻¹ * (Matrix.diagonal τ)⁻¹) *
        bndDerivOp H Q d0 dN cRR cSS cRS cSR 0) *ᵥ u) =
      (sliceS cRR 0 *ᵥ vr0 d0 u + sliceS cRS 0 *ᵥ ws0 D u) ⬝ᵥ ((H * (Matrix.diagonal τ)⁻¹) *ᵥ
        (sliceS cRR 0 *ᵥ vr0 d0 u + sliceS cRS 0 *ᵥ ws0 D u)) := by
  rw [dotProduct_transpose_mul_mul_mulVec, bndDerivOp_zero, hQ,
    show -kronRightRow (H * sliceS cRR 0) d0 - kronRightRow (sliceS cRS 0 * (H * D)) (eZero N) =
      -(kronRightRow (H * Matrix.diagonal fun j ↦ cRR 0 j) d0 +
        kronRightRow (Matrix.diagonal (fun j ↦ cRS 0 j) * (H * D)) (eZero N)) by
      rw [sliceS_def, sliceS_def, neg_add]; rfl,
    Matrix.neg_mulVec, kronRight_mulVec_fac hH, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct,
    neg_neg, diag_quadForm_cancel_H τ hH hw, sliceS_def, sliceS_def, vr0_def, ws0_def]
/-- Face $k = 1$ ($r = 1$) boundary-flux quadratic form identity. -/
theorem bndDerivOp_quadForm_one {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (d0 dN : Fin (N + 1) → ℝ)
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin (N + 1) → ℝ)
    (hH : H = Matrix.diagonal hW) (hw : ∀ m, hW m ≠ 0) (hQ : Q = H * D)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    u ⬝ᵥ (((bndDerivOp H Q d0 dN cRR cSS cRS cSR 1)ᵀ * (H⁻¹ * (Matrix.diagonal τ)⁻¹) *
        bndDerivOp H Q d0 dN cRR cSS cRS cSR 1) *ᵥ u) =
      (sliceS cRR (Fin.last N) *ᵥ vrN dN u + sliceS cRS (Fin.last N) *ᵥ wsN D u) ⬝ᵥ
        ((H * (Matrix.diagonal τ)⁻¹) *ᵥ
          (sliceS cRR (Fin.last N) *ᵥ vrN dN u + sliceS cRS (Fin.last N) *ᵥ wsN D u)) := by
  rw [dotProduct_transpose_mul_mul_mulVec, bndDerivOp_one, hQ, sliceS_def, sliceS_def,
    kronRight_mulVec_fac hH, diag_quadForm_cancel_H τ hH hw, vrN_def, wsN_def]
/-- Face $k = 2$ ($s = 0$) boundary-flux quadratic form identity. -/
theorem bndDerivOp_quadForm_two {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (d0 dN : Fin (N + 1) → ℝ)
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin (N + 1) → ℝ)
    (hH : H = Matrix.diagonal hW) (hw : ∀ m, hW m ≠ 0) (hQ : Q = H * D)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    u ⬝ᵥ (((bndDerivOp H Q d0 dN cRR cSS cRS cSR 2)ᵀ * (H⁻¹ * (Matrix.diagonal τ)⁻¹) *
        bndDerivOp H Q d0 dN cRR cSS cRS cSR 2) *ᵥ u) =
      (sliceR cSS 0 *ᵥ vs0 d0 u + sliceR cSR 0 *ᵥ wr0 D u) ⬝ᵥ ((H * (Matrix.diagonal τ)⁻¹) *ᵥ
        (sliceR cSS 0 *ᵥ vs0 d0 u + sliceR cSR 0 *ᵥ wr0 D u)) := by
  rw [dotProduct_transpose_mul_mul_mulVec, bndDerivOp_two, hQ,
    show -kronLeftRow d0 (H * sliceR cSS 0) - kronLeftRow (eZero N) (sliceR cSR 0 * (H * D)) =
      -(kronLeftRow d0 (H * Matrix.diagonal fun i ↦ cSS i 0) +
        kronLeftRow (eZero N) (Matrix.diagonal (fun i ↦ cSR i 0) * (H * D))) by
      rw [sliceR_def, sliceR_def, neg_add]; rfl,
    Matrix.neg_mulVec, kronLeft_mulVec_fac hH, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct,
    neg_neg, diag_quadForm_cancel_H τ hH hw, sliceR_def, sliceR_def, vs0_def, wr0_def]
/-- Face $k = 3$ ($s = 1$) boundary-flux quadratic form identity. -/
theorem bndDerivOp_quadForm_three {N : ℕ} {hW : Fin (N + 1) → ℝ}
    {H D Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (d0 dN : Fin (N + 1) → ℝ)
    (cRR cSS cRS cSR : Fin (N + 1) → Fin (N + 1) → ℝ) (τ : Fin (N + 1) → ℝ)
    (hH : H = Matrix.diagonal hW) (hw : ∀ m, hW m ≠ 0) (hQ : Q = H * D)
    (u : Fin (N + 1) × Fin (N + 1) → ℝ) :
    u ⬝ᵥ (((bndDerivOp H Q d0 dN cRR cSS cRS cSR 3)ᵀ * (H⁻¹ * (Matrix.diagonal τ)⁻¹) *
        bndDerivOp H Q d0 dN cRR cSS cRS cSR 3) *ᵥ u) =
      (sliceR cSS (Fin.last N) *ᵥ vsN dN u + sliceR cSR (Fin.last N) *ᵥ wrN D u) ⬝ᵥ
        ((H * (Matrix.diagonal τ)⁻¹) *ᵥ
          (sliceR cSS (Fin.last N) *ᵥ vsN dN u + sliceR cSR (Fin.last N) *ᵥ wrN D u)) := by
  rw [dotProduct_transpose_mul_mul_mulVec, bndDerivOp_three, hQ, sliceR_def, sliceR_def,
    kronLeft_mulVec_fac hH, diag_quadForm_cancel_H τ hH hw, vsN_def, wrN_def]
/-- Nodewise rescaled $2 \times 2$ face matrix
$\begin{bmatrix} 1 - \hat{c}_1^2 / \tau & -\hat{c}_1 \hat{c}_2 / \tau \\
-\hat{c}_2 \hat{c}_1 / \tau & 1 - \hat{c}_2^2 / \tau \end{bmatrix}$ with eigenvalues
$\mu_1 = 1$ and $\mu_2 = 1 - (\hat{c}_1^2 + \hat{c}_2^2) / \tau$. -/
noncomputable def rescaledFaceMatrix (c1Hat c2Hat τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - c1Hat ^ 2 / τ, -c1Hat * c2Hat / τ], ![-c2Hat * c1Hat / τ, 1 - c2Hat ^ 2 / τ]]
theorem rescaledFaceMatrix_def : rescaledFaceMatrix = fun c1Hat c2Hat τ : ℝ ↦ Matrix.of
    ![![1 - c1Hat ^ 2 / τ, -c1Hat * c2Hat / τ], ![-c2Hat * c1Hat / τ, 1 - c2Hat ^ 2 / τ]] :=
  by rfl
@[simp, grind =] theorem rescaledFaceMatrix_zero_zero (c1Hat c2Hat τ : ℝ) :
    rescaledFaceMatrix c1Hat c2Hat τ 0 0 = 1 - c1Hat ^ 2 / τ := by rfl
@[simp, grind =] theorem rescaledFaceMatrix_zero_one (c1Hat c2Hat τ : ℝ) :
    rescaledFaceMatrix c1Hat c2Hat τ 0 1 = -c1Hat * c2Hat / τ := by rfl
@[simp, grind =] theorem rescaledFaceMatrix_one_zero (c1Hat c2Hat τ : ℝ) :
    rescaledFaceMatrix c1Hat c2Hat τ 1 0 = -c2Hat * c1Hat / τ := by rfl
@[simp, grind =] theorem rescaledFaceMatrix_one_one (c1Hat c2Hat τ : ℝ) :
    rescaledFaceMatrix c1Hat c2Hat τ 1 1 = 1 - c2Hat ^ 2 / τ := by rfl
theorem rescaledFaceMatrix_eq_symMatrix2x2 (c1Hat c2Hat τ : ℝ) :
    rescaledFaceMatrix c1Hat c2Hat τ =
      symMatrix2x2 (1 - c1Hat ^ 2 / τ) (1 - c2Hat ^ 2 / τ) (-c1Hat * c2Hat / τ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
theorem isSymm_rescaledFaceMatrix (c1Hat c2Hat τ : ℝ) :
    (rescaledFaceMatrix c1Hat c2Hat τ).IsSymm := by
  rw [rescaledFaceMatrix_eq_symMatrix2x2]; exact symMatrix2x2_isSymm _ _ _
theorem det_rescaledFaceMatrix (c1Hat c2Hat τ : ℝ) :
    (rescaledFaceMatrix c1Hat c2Hat τ).det = 1 - (c1Hat ^ 2 + c2Hat ^ 2) / τ := by
  rw [Matrix.det_fin_two]; simp; ring
theorem trace_rescaledFaceMatrix (c1Hat c2Hat τ : ℝ) :
    (rescaledFaceMatrix c1Hat c2Hat τ).trace = 1 + (1 - (c1Hat ^ 2 + c2Hat ^ 2) / τ) := by
  rw [rescaledFaceMatrix_eq_symMatrix2x2, trace_symMatrix2x2]; ring
/-- Characteristic-polynomial root $\mu_1 = 1$ of `rescaledFaceMatrix`. -/
theorem det_rescaledFaceMatrix_sub_one (c1Hat c2Hat τ : ℝ) :
    (rescaledFaceMatrix c1Hat c2Hat τ - (1 : ℝ) • 1).det = 0 := by
  rw [Matrix.det_fin_two]; simp; ring
/-- Characteristic-polynomial root $\mu_2 = 1 - (\hat{c}_1^2 + \hat{c}_2^2) / \tau$ of
`rescaledFaceMatrix`. -/
theorem det_rescaledFaceMatrix_sub_second_eig (c1Hat c2Hat τ : ℝ) :
    (rescaledFaceMatrix c1Hat c2Hat τ -
      (1 - (c1Hat ^ 2 + c2Hat ^ 2) / τ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  rw [Matrix.det_fin_two]; simp; ring
/-- For $\tau > 0$, `rescaledFaceMatrix c1Hat c2Hat τ` is positive definite if and only if
$\hat{c}_1^2 + \hat{c}_2^2 < \tau$. -/
theorem rescaledFaceMatrix_posDef_iff {c1Hat c2Hat τ : ℝ} (hτ : 0 < τ) :
    (rescaledFaceMatrix c1Hat c2Hat τ).PosDef ↔ c1Hat ^ 2 + c2Hat ^ 2 < τ := by
  rw [rescaledFaceMatrix_eq_symMatrix2x2, symMatrix2x2_posDef_iff, isEllipticPointCoeff_iff]
  have hAlg : (1 - c1Hat ^ 2 / τ) * (1 - c2Hat ^ 2 / τ) - (-c1Hat * c2Hat / τ) ^ 2 =
      (τ - (c1Hat ^ 2 + c2Hat ^ 2)) / τ := by field_simp; ring
  refine ⟨fun ⟨_, _, h3⟩ ↦ ?_, fun hlt ↦ ⟨?_, ?_, ?_⟩⟩
  · have hPos : 0 < (τ - (c1Hat ^ 2 + c2Hat ^ 2)) / τ := by linarith
    linarith [(div_pos_iff_of_pos_right hτ).mp hPos]
  · rw [sub_pos, div_lt_one hτ]; nlinarith [sq_nonneg c2Hat]
  · rw [sub_pos, div_lt_one hτ]; nlinarith [sq_nonneg c1Hat]
  · have := div_pos (by linarith : 0 < τ - (c1Hat ^ 2 + c2Hat ^ 2)) hτ; linarith
/-- For $\tau > 0$, `rescaledFaceMatrix c1Hat c2Hat τ` is positive semidefinite if and only if
$\hat{c}_1^2 + \hat{c}_2^2 \le \tau$. -/
theorem rescaledFaceMatrix_posSemidef_iff {c1Hat c2Hat τ : ℝ} (hτ : 0 < τ) :
    (rescaledFaceMatrix c1Hat c2Hat τ).PosSemidef ↔ c1Hat ^ 2 + c2Hat ^ 2 ≤ τ := by
  rw [rescaledFaceMatrix_eq_symMatrix2x2, symMatrix2x2_posSemidef_iff]
  have hAlg : (1 - c1Hat ^ 2 / τ) * (1 - c2Hat ^ 2 / τ) - (-c1Hat * c2Hat / τ) ^ 2 =
      (τ - (c1Hat ^ 2 + c2Hat ^ 2)) / τ := by field_simp; ring
  refine ⟨fun ⟨_, _, h3⟩ ↦ ?_, fun hle ↦ ⟨?_, ?_, ?_⟩⟩
  · have hMul := mul_nonneg (by linarith : 0 ≤ (τ - (c1Hat ^ 2 + c2Hat ^ 2)) / τ) hτ.le
    rw [div_mul_cancel₀ _ hτ.ne'] at hMul; linarith
  · rw [sub_nonneg, div_le_one hτ]; nlinarith [sq_nonneg c2Hat]
  · rw [sub_nonneg, div_le_one hτ]; nlinarith [sq_nonneg c1Hat]
  · have := div_nonneg (by linarith : 0 ≤ τ - (c1Hat ^ 2 + c2Hat ^ 2)) hτ.le; linarith
/-- Nodewise rescaled quadratic-form identity connecting the borrowed boundary energy minus the
penalty flux energy to `rescaledFaceMatrix`. -/
theorem rescaledFaceMatrix_quadForm_eq {h g1 g2 ψm τ c1 c2 v w : ℝ}
    (hh : 0 < h) (hg1 : 0 < g1) (hg2 : 0 < g2) (hψ : 0 < ψm) :
    let vHat := v * √((1 / 2 : ℝ) * h * g1 * ψm); let wHat := w * √((1 / 2 : ℝ) * h * g2 * ψm)
    let c1Hat := c1 * √(2 / (h * g1 * ψm)); let c2Hat := c2 * √(2 / (h * g2 * ψm))
    (1 / 2 : ℝ) * (h * g1 * ψm * v ^ 2 + h * g2 * ψm * w ^ 2) - τ⁻¹ * (c1 * v + c2 * w) ^ 2 =
      ![vHat, wHat] ⬝ᵥ (rescaledFaceMatrix c1Hat c2Hat τ *ᵥ ![vHat, wHat]) ∧
    c1Hat ^ 2 + c2Hat ^ 2 = 2 * c1 ^ 2 / (h * g1 * ψm) + 2 * c2 ^ 2 / (h * g2 * ψm) := by
  dsimp only
  have hm (g : ℝ) (hg : 0 < g) : √(2 / (h * g * ψm)) * √((1 / 2 : ℝ) * h * g * ψm) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 / (h * g * ψm) * ((1 / 2 : ℝ) * h * g * ψm) = 1 by field_simp, Real.sqrt_one]
  refine ⟨?_, by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]; ring⟩
  rw [rescaledFaceMatrix_eq_symMatrix2x2, dotProduct_symMatrix2x2_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show ∀ a b x y : ℝ, (1 - a ^ 2 / τ) * x ^ 2 + 2 * (-a * b / τ) * x * y +
      (1 - b ^ 2 / τ) * y ^ 2 = x ^ 2 + y ^ 2 - τ⁻¹ * (a * x + b * y) ^ 2 by
    intro a b x y; simp only [div_eq_mul_inv]; ring,
    mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    show c1 * √(2 / (h * g1 * ψm)) * (v * √((1 / 2 : ℝ) * h * g1 * ψm)) = c1 * v by
      rw [mul_mul_mul_comm, hm g1 hg1, mul_one],
    show c2 * √(2 / (h * g2 * ψm)) * (w * √((1 / 2 : ℝ) * h * g2 * ψm)) = c2 * w by
      rw [mul_mul_mul_comm, hm g2 hg2, mul_one]]; ring
/-- Explicit penalty parameter threshold $\tau_{k,m}^*$ along face `k : Fin 4` and node
`m : Fin (N + 1)` ensuring positive definiteness of the local operator. -/
noncomputable def tauLowerBound {N : ℕ} (l : ℕ) (h β α : ℝ)
    (cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ) (k : Fin 4) (m : Fin (N + 1)) : ℝ :=
  let ψ := gridPsiMin cRR cSS cRS
  match k with
  | 0 => 2 * (cRR 0 m) ^ 2 / (h * β * borrowMinR0 l ψ m m) +
      2 * (cRS 0 m) ^ 2 / (h * α * borrowMinR0 l ψ m m)
  | 1 => 2 * (cRR (Fin.last N) m) ^ 2 / (h * β * borrowMinRN l ψ m m) +
      2 * (cRS (Fin.last N) m) ^ 2 / (h * α * borrowMinRN l ψ m m)
  | 2 => 2 * (cRS m 0) ^ 2 / (h * α * borrowMinS0 l ψ m m) +
      2 * (cSS m 0) ^ 2 / (h * β * borrowMinS0 l ψ m m)
  | 3 => 2 * (cRS m (Fin.last N)) ^ 2 / (h * α * borrowMinSN l ψ m m) +
      2 * (cSS m (Fin.last N)) ^ 2 / (h * β * borrowMinSN l ψ m m)
theorem tauLowerBound_def {N : ℕ} (l : ℕ) (h β α : ℝ)
    (cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ) (k : Fin 4) (m : Fin (N + 1)) :
    tauLowerBound l h β α cRR cSS cRS k m =
      let ψ := gridPsiMin cRR cSS cRS
      match k with
      | 0 => 2 * (cRR 0 m) ^ 2 / (h * β * borrowMinR0 l ψ m m) +
          2 * (cRS 0 m) ^ 2 / (h * α * borrowMinR0 l ψ m m)
      | 1 => 2 * (cRR (Fin.last N) m) ^ 2 / (h * β * borrowMinRN l ψ m m) +
          2 * (cRS (Fin.last N) m) ^ 2 / (h * α * borrowMinRN l ψ m m)
      | 2 => 2 * (cRS m 0) ^ 2 / (h * α * borrowMinS0 l ψ m m) +
          2 * (cSS m 0) ^ 2 / (h * β * borrowMinS0 l ψ m m)
      | 3 => 2 * (cRS m (Fin.last N)) ^ 2 / (h * α * borrowMinSN l ψ m m) +
          2 * (cSS m (Fin.last N)) ^ 2 / (h * β * borrowMinSN l ψ m m) := by rfl
@[simp, grind =] theorem tauLowerBound_zero {N : ℕ} (l : ℕ) (h β α : ℝ)
    (cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ) (m : Fin (N + 1)) :
    tauLowerBound l h β α cRR cSS cRS 0 m =
      2 * (cRR 0 m) ^ 2 / (h * β * borrowMinR0 l (gridPsiMin cRR cSS cRS) m m) +
        2 * (cRS 0 m) ^ 2 / (h * α * borrowMinR0 l (gridPsiMin cRR cSS cRS) m m) := by rfl
@[simp, grind =] theorem tauLowerBound_one {N : ℕ} (l : ℕ) (h β α : ℝ)
    (cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ) (m : Fin (N + 1)) :
    tauLowerBound l h β α cRR cSS cRS 1 m =
      2 * (cRR (Fin.last N) m) ^ 2 / (h * β * borrowMinRN l (gridPsiMin cRR cSS cRS) m m) +
        2 * (cRS (Fin.last N) m) ^ 2 / (h * α * borrowMinRN l (gridPsiMin cRR cSS cRS) m m) := by
  rfl
@[simp, grind =] theorem tauLowerBound_two {N : ℕ} (l : ℕ) (h β α : ℝ)
    (cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ) (m : Fin (N + 1)) :
    tauLowerBound l h β α cRR cSS cRS 2 m =
      2 * (cRS m 0) ^ 2 / (h * α * borrowMinS0 l (gridPsiMin cRR cSS cRS) m m) +
        2 * (cSS m 0) ^ 2 / (h * β * borrowMinS0 l (gridPsiMin cRR cSS cRS) m m) := by rfl
@[simp, grind =] theorem tauLowerBound_three {N : ℕ} (l : ℕ) (h β α : ℝ)
    (cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ) (m : Fin (N + 1)) :
    tauLowerBound l h β α cRR cSS cRS 3 m =
      2 * (cRS m (Fin.last N)) ^ 2 / (h * α * borrowMinSN l (gridPsiMin cRR cSS cRS) m m) +
        2 * (cSS m (Fin.last N)) ^ 2 / (h * β * borrowMinSN l (gridPsiMin cRR cSS cRS) m m) := by
  rfl
/-- Strict positivity of `tauLowerBound` for elliptic variable coefficients and positive grid/SBP
parameters. -/
theorem tauLowerBound_pos {N : ℕ} {l : ℕ} {h β α : ℝ}
    {cRR cSS cRS : Fin (N + 1) → Fin (N + 1) → ℝ}
    (hh : 0 < h) (hβ : 0 < β) (hα : 0 < α) (hEll : IsEllipticGridCoeff cRR cSS cRS)
    (k : Fin 4) (m : Fin (N + 1)) :
    0 < tauLowerBound l h β α cRR cSS cRS k m := by
  have hψ := gridPsiMin_pos hEll
  have hPt : ∀ i j, 0 < cRR i j ∧ 0 < cSS i j := fun i j ↦
    let h := (isEllipticPointCoeff_iff _ _ _).mp ((isEllipticGridCoeff_iff _ _ _).mp hEll i j)
    ⟨h.1, h.2.1⟩
  fin_cases k <;> dsimp
  · rw [tauLowerBound_zero]
    have hB := borrowMinR0_diag_pos l hψ m; have hc := (hPt 0 m).1; positivity
  · rw [tauLowerBound_one]
    have hB := borrowMinRN_diag_pos l hψ m; have hc := (hPt (Fin.last N) m).1; positivity
  · rw [tauLowerBound_two]
    have hB := borrowMinS0_diag_pos l hψ m; have hc := (hPt m 0).2; positivity
  · rw [tauLowerBound_three]
    have hB := borrowMinSN_diag_pos l hψ m; have hc := (hPt m (Fin.last N)).2; positivity

end Papers.arxiv_2002_00116
