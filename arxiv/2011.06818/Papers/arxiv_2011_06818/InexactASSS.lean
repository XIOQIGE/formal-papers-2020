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

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.MultitermSylvester
public import Papers.arxiv_2011_06818.ASSS
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Inexact ASSS Residual-Update Reformulation and Shift Conditioning Improvement

Formalization of the residual-update and multi-right-hand-side analysis of the inexact ASSS
(`IASSS`) method and the diagonal-shift condition number improvement from Section 3 of Davod
Khojasteh Salkuyeh, *"A new iterative method for solving a class of two-by-two block complex
linear systems"* (`arXiv:2011.06818v2`, Calcolo 2021), proved under standard Lean axioms:

1. **Inexact ASSS (`IASSS`) and multi-RHS block reduction**: residual-update equivalences,
   reduction of `(α I + ℳ) δ = r` and `(α I + 𝒦) δ = s` to `m × 4` multi-RHS systems,
   `iasssHalfStep`, `iasssStep`, exact recovery, inner-residual perturbation identity, and
   `(α I + 𝒦)`-norm single-step contraction.
2. **Shift conditioning improvement**: spectral characterization of `l2CondNumber` for SPD
   matrices, shift equivariance of `minEigenvalue` and `maxEigenvalue`, monotonicity of
   `κ₂(α I + A)`, non-strict and strict conditioning improvements `κ₂(α I + A) < κ₂(A)`, and
   the SPSD regularization bound `κ₂(α I + A) ≤ 1 + λ_max(A) / α`.

## Main declarations

- `Papers.arxiv_2011_06818.asssResidual`, `asssHalfStep_sub_eq`,
  `asssHalfStep_eq_add_inv_mulVec`, `asssStep_rhs_identity`, `asssStep_eq_add_inv_mulVec`,
  `alpha_add_matM_eq_one_kronecker`, `alpha_add_matK_eq_one_kronecker`, `one_kronecker_mulVec_vec`,
  `alpha_add_matM_mulVec_iff_matMul`, `alpha_add_matK_mulVec_iff_matMul`, `iasssHalfStep`,
  `iasssStep`, `iasssStep_eq_asssStep_of_exact`, `iasssStep_sub_asssStep_eq`,
  `l2_norm_alpha_add_matK_iasssStep_sub_le`.
- `l2CondNumber_eq_maxEigenvalue_div_minEigenvalue`, `minEigenvalue_maxEigenvalue_smul_one_add`,
  `l2CondNumber_smul_one_add_mono`, `l2CondNumber_smul_one_add_le`,
  `l2CondNumber_smul_one_add_lt`, `l2CondNumber_smul_one_add_posSemidef_le`.

## Source correspondence

- `ASSS-Rev.tex` (`arXiv:2011.06818v2`), Section 3 (`ASSS-Rev.tex:518-568`, `598-599`):
  residual-update reformulation, Algorithm 1 (`IASSS`), multi-RHS Kronecker equivalence, and
  diagonal-shift conditioning improvement.
-/

@[expose] public section

namespace Papers.arxiv_2011_06818

noncomputable section InexactASSSSection

open Matrix
open scoped Kronecker Matrix Matrix.Norms.L2Operator

section Helpers

private lemma inv_mulVec_cancel_left {J : Type*} [Fintype J] [DecidableEq J] {A : Matrix J J ℝ}
    (hA : IsUnit A) (v : J → ℝ) : A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]

private lemma mulVec_inv_cancel_left {J : Type*} [Fintype J] [DecidableEq J] {A : Matrix J J ℝ}
    (hA : IsUnit A) (v : J → ℝ) : A⁻¹ *ᵥ (A *ᵥ v) = v := by
  rw [mulVec_mulVec, Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]

end Helpers

/-! ### 1. Residual-Update Reformulation, Multi-RHS Equivalence, and Inexact ASSS -/

section InexactASSS

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Residual `r(x) = b - ℬ x` of the transformed real block system. -/
def asssResidual (M K : Matrix I I ℝ) (ν ω : ℝ) (b x : Fin 4 × I → ℝ) : Fin 4 × I → ℝ :=
  b - matB M K ν ω *ᵥ x

/-- Definitional expansion of `asssResidual`. -/
theorem asssResidual_def (M K : Matrix I I ℝ) (ν ω : ℝ) (b x : Fin 4 × I → ℝ) :
    asssResidual M K ν ω b x = b - matB M K ν ω *ᵥ x := rfl

/-- Zero-residual characterization `asssResidual = 0 ↔ ℬ x = b`. -/
@[simp] theorem asssResidual_eq_zero_iff (M K : Matrix I I ℝ) (ν ω : ℝ) (b x : Fin 4 × I → ℝ) :
    asssResidual M K ν ω b x = 0 ↔ matB M K ν ω *ᵥ x = b := by
  rw [asssResidual_def, sub_eq_zero, eq_comm]

/-- First half-step residual equation `(α I + ℳ)(x^{(k+1/2)} - x^{(k)}) = r^{(k)}`. -/
theorem asssHalfStep_sub_eq (M K : Matrix I I ℝ) (ν ω α : ℝ)
    (hunit : IsUnit (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M)) (b x : Fin 4 × I → ℝ) :
    (α • 1 + matM M) *ᵥ (asssHalfStep M K ν ω α b x - x) = asssResidual M K ν ω b x := by
  rw [asssHalfStep_def, mulVec_sub, inv_mulVec_cancel_left hunit, sub_mulVec, smul_mulVec,
    one_mulVec, add_mulVec, smul_mulVec, one_mulVec, asssResidual_def, matB_def, add_mulVec]; abel

/-- Residual-update form of `asssHalfStep`. -/
theorem asssHalfStep_eq_add_inv_mulVec {M : Matrix I I ℝ} (hM : M.PosSemidef) (K : Matrix I I ℝ)
    (ν ω : ℝ) {α : ℝ} (hα : 0 < α) (b x : Fin 4 × I → ℝ) :
    asssHalfStep M K ν ω α b x = x + (α • 1 + matM M)⁻¹ *ᵥ asssResidual M K ν ω b x := by
  have hunit := isUnit_alpha_add_matM hM hα
  have h := congr_arg ((α • 1 + matM M)⁻¹ *ᵥ ·) (asssHalfStep_sub_eq M K ν ω α hunit b x)
  rw [mulVec_inv_cancel_left hunit] at h; exact eq_add_of_sub_eq' h

/-- Second half-step RHS identity in residual-update form. -/
theorem asssStep_rhs_identity (M K : Matrix I I ℝ) {ν : ℝ} (hν : 0 < ν) (ω : ℝ)
    (b y : Fin 4 × I → ℝ) :
    -(matK K ν ω *ᵥ y) + (matG ν ω * matM M) *ᵥ y - matG ν ω *ᵥ b =
      -(matG ν ω *ᵥ asssResidual M K ν ω b y) := by
  have hG2K : (matG ν ω * matG ν ω * matK K ν ω) *ᵥ y = -(matK K ν ω *ᵥ y) := by
    rw [matG_mul_self hν, neg_one_mul, neg_mulVec]
  rw [asssResidual_def, matB_def, add_mulVec, mulVec_sub, mulVec_add, mulVec_mulVec,
    mulVec_mulVec, ← Matrix.mul_assoc, hG2K]; abel

private lemma asssStep_from_half {M K : Matrix I I ℝ} (hK : K.PosSemidef) {ν α : ℝ} (hν : 0 < ν)
    (hα : 0 < α) (ω : ℝ) (b y : Fin 4 × I → ℝ) :
    y + (α • 1 + matK K ν ω)⁻¹ *ᵥ (-(matG ν ω *ᵥ asssResidual M K ν ω b y)) =
      (α • 1 + matK K ν ω)⁻¹ *ᵥ ((α • 1 + matG ν ω * matM M) *ᵥ y - matG ν ω *ᵥ b) := by
  rw [← asssStep_rhs_identity M K hν ω b y]
  have hy_add : (α • 1 + matK K ν ω) *ᵥ y +
      (-(matK K ν ω *ᵥ y) + (matG ν ω * matM M) *ᵥ y - matG ν ω *ᵥ b) =
      (α • 1 + matG ν ω * matM M) *ᵥ y - matG ν ω *ᵥ b := by
    funext i; simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [← hy_add, mulVec_add, mulVec_inv_cancel_left (isUnit_alpha_add_matK hK hα ν ω)]

/-- Two-step residual-update reformulation of `asssStep`. -/
theorem asssStep_eq_add_inv_mulVec {M K : Matrix I I ℝ} (hM : M.PosSemidef) (hK : K.PosSemidef)
    {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) (b x : Fin 4 × I → ℝ) :
    let xHalf := x + (α • 1 + matM M)⁻¹ *ᵥ asssResidual M K ν ω b x
    asssStep M K ν ω α b x =
      xHalf + (α • 1 + matK K ν ω)⁻¹ *ᵥ (-(matG ν ω *ᵥ asssResidual M K ν ω b xHalf)) := by
  intro xHalf; rw [asssStep_def, asssHalfStep_eq_add_inv_mulVec hM K ν ω hα b x]
  exact (asssStep_from_half hK hν hα ω b xHalf).symm

omit [Fintype I] in
/-- Kronecker block structure `α I + ℳ = I_4 ⊗ (α I + M)`. -/
theorem alpha_add_matM_eq_one_kronecker (M : Matrix I I ℝ) (α : ℝ) :
    α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (α • (1 : Matrix I I ℝ) + M) := by
  symm; rw [kronecker_add, kronecker_smul, one_kronecker_one, matM_def]

omit [Fintype I] in
/-- Kronecker block structure `α I + 𝒦 = I_4 ⊗ (α I + η K)`. -/
theorem alpha_add_matK_eq_one_kronecker (K : Matrix I I ℝ) (ν ω α : ℝ) :
    α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matK K ν ω =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ (α • (1 : Matrix I I ℝ) + etaParam ν ω • K) := by
  symm; rw [kronecker_add, kronecker_smul, one_kronecker_one, matK_eq_one_kronecker]

omit [DecidableEq I] in
/-- Action of `(I ⊗ₖ A)` on vectorization equals vectorization of `A * X`. -/
theorem one_kronecker_mulVec_vec {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix I I ℝ) (X : Matrix I J ℝ) : ((1 : Matrix J J ℝ) ⊗ₖ A) *ᵥ X.vec = (A * X).vec := by
  ext ⟨j, i⟩; simp only [mulVec, dotProduct, Matrix.vec, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, ite_mul, zero_mul, one_mul, Matrix.mul_apply]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Equivalence between `(α I + ℳ) δ = r` and `(α I + M) Δ = R`. -/
theorem alpha_add_matM_mulVec_iff_matMul (M : Matrix I I ℝ) (α : ℝ) (δ r : Fin 4 × I → ℝ) :
    (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M) *ᵥ δ = r ↔
      (α • (1 : Matrix I I ℝ) + M) * (vecLinearEquiv ℝ I (Fin 4)).symm δ =
        (vecLinearEquiv ℝ I (Fin 4)).symm r := by
  let e := vecLinearEquiv ℝ I (Fin 4)
  have hδ : (e.symm δ).vec = δ := by rw [← coe_vecLinearEquiv]; exact e.apply_symm_apply δ
  have hr : (e.symm r).vec = r := by rw [← coe_vecLinearEquiv]; exact e.apply_symm_apply r
  rw [alpha_add_matM_eq_one_kronecker]; conv_lhs => rw [← hδ, ← hr, one_kronecker_mulVec_vec]
  exact ⟨fun h ↦ vec_inj.mp h, fun h ↦ congrArg Matrix.vec h⟩

/-- Equivalence between `(α I + 𝒦) δ = s` and `(α I + η K) Δ = S`. -/
theorem alpha_add_matK_mulVec_iff_matMul (K : Matrix I I ℝ) (ν ω α : ℝ) (δ s : Fin 4 × I → ℝ) :
    (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matK K ν ω) *ᵥ δ = s ↔
      (α • (1 : Matrix I I ℝ) + etaParam ν ω • K) * (vecLinearEquiv ℝ I (Fin 4)).symm δ =
        (vecLinearEquiv ℝ I (Fin 4)).symm s := by
  let e := vecLinearEquiv ℝ I (Fin 4)
  have hδ : (e.symm δ).vec = δ := by rw [← coe_vecLinearEquiv]; exact e.apply_symm_apply δ
  have hs : (e.symm s).vec = s := by rw [← coe_vecLinearEquiv]; exact e.apply_symm_apply s
  rw [alpha_add_matK_eq_one_kronecker]; conv_lhs => rw [← hδ, ← hs, one_kronecker_mulVec_vec]
  exact ⟨fun h ↦ vec_inj.mp h, fun h ↦ congrArg Matrix.vec h⟩

/-- First half-step of inexact ASSS using an arbitrary inner solver `solveM`. -/
def iasssHalfStep (M K : Matrix I I ℝ) (ν ω : ℝ)
    (solveM : (Fin 4 × I → ℝ) → Fin 4 × I → ℝ) (b x : Fin 4 × I → ℝ) : Fin 4 × I → ℝ :=
  x + solveM (asssResidual M K ν ω b x)

/-- Definitional expansion of `iasssHalfStep`. -/
theorem iasssHalfStep_def (M K : Matrix I I ℝ) (ν ω : ℝ)
    (solveM : (Fin 4 × I → ℝ) → Fin 4 × I → ℝ) (b x : Fin 4 × I → ℝ) :
    iasssHalfStep M K ν ω solveM b x = x + solveM (asssResidual M K ν ω b x) := rfl

/-- One full step of inexact ASSS (`IASSS`) with inner solvers `solveM`, `solveK`. -/
def iasssStep (M K : Matrix I I ℝ) (ν ω : ℝ) (solveM solveK : (Fin 4 × I → ℝ) → Fin 4 × I → ℝ)
    (b x : Fin 4 × I → ℝ) : Fin 4 × I → ℝ :=
  let xHalf := iasssHalfStep M K ν ω solveM b x
  xHalf + solveK (-(matG ν ω *ᵥ asssResidual M K ν ω b xHalf))

/-- Definitional expansion of `iasssStep`. -/
theorem iasssStep_def (M K : Matrix I I ℝ) (ν ω : ℝ)
    (solveM solveK : (Fin 4 × I → ℝ) → Fin 4 × I → ℝ) (b x : Fin 4 × I → ℝ) :
    iasssStep M K ν ω solveM solveK b x =
      let xHalf := iasssHalfStep M K ν ω solveM b x
      xHalf + solveK (-(matG ν ω *ᵥ asssResidual M K ν ω b xHalf)) := rfl

/-- Exact recovery: `iasssStep` agrees with `asssStep` when both inner solvers are exact. -/
theorem iasssStep_eq_asssStep_of_exact {M K : Matrix I I ℝ} (hM : M.PosSemidef)
    (hK : K.PosSemidef) {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) (b x : Fin 4 × I → ℝ) :
    iasssStep M K ν ω (fun r ↦ (α • 1 + matM M)⁻¹ *ᵥ r)
      (fun r ↦ (α • 1 + matK K ν ω)⁻¹ *ᵥ r) b x = asssStep M K ν ω α b x := by
  rw [iasssStep_def, iasssHalfStep_def, asssStep_eq_add_inv_mulVec hM hK hν hα ω b x]

/-- Perturbation identity `x_inexact^{(k+1)} - x_exact^{(k+1)} = -(α I + 𝒦)⁻¹ (ℛ_α e₁ + e₂)`. -/
theorem iasssStep_sub_asssStep_eq {M K : Matrix I I ℝ} (hM : M.PosSemidef) (hK : K.PosSemidef)
    {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ)
    (solveM solveK : (Fin 4 × I → ℝ) → Fin 4 × I → ℝ) (b x : Fin 4 × I → ℝ) :
    let r₁ := asssResidual M K ν ω b x; let xHalf := iasssHalfStep M K ν ω solveM b x
    let r₂ := asssResidual M K ν ω b xHalf; let e₁ := r₁ - (α • 1 + matM M) *ᵥ solveM r₁
    let e₂ := -(matG ν ω *ᵥ r₂) - (α • 1 + matK K ν ω) *ᵥ solveK (-(matG ν ω *ᵥ r₂))
    iasssStep M K ν ω solveM solveK b x - asssStep M K ν ω α b x =
      -((α • 1 + matK K ν ω)⁻¹ *ᵥ (asssR M ν ω α *ᵥ e₁ + e₂)) := by
  intro r₁ xHalf r₂ e₁ e₂
  have hunitM := isUnit_alpha_add_matM hM hα; have hunitK := isUnit_alpha_add_matK hK hα ν ω
  have hδ₁ : solveM r₁ = (α • 1 + matM M)⁻¹ *ᵥ r₁ - (α • 1 + matM M)⁻¹ *ᵥ e₁ := by
    have h := congr_arg ((α • 1 + matM M)⁻¹ *ᵥ ·)
      (show (α • 1 + matM M) *ᵥ solveM r₁ = r₁ - e₁ by funext i; simp [e₁])
    rwa [mulVec_inv_cancel_left hunitM, mulVec_sub] at h
  have hxHalf_sub : xHalf = asssHalfStep M K ν ω α b x - (α • 1 + matM M)⁻¹ *ᵥ e₁ := by
    rw [show xHalf = x + solveM r₁ from rfl, hδ₁, asssHalfStep_eq_add_inv_mulVec hM K ν ω hα b x]
    funext i; simp; ring
  have hδ₂ : solveK (-(matG ν ω *ᵥ r₂)) =
      (α • 1 + matK K ν ω)⁻¹ *ᵥ (-(matG ν ω *ᵥ r₂)) - (α • 1 + matK K ν ω)⁻¹ *ᵥ e₂ := by
    have h := congr_arg ((α • 1 + matK K ν ω)⁻¹ *ᵥ ·)
      (show (α • 1 + matK K ν ω) *ᵥ solveK (-(matG ν ω *ᵥ r₂)) = -(matG ν ω *ᵥ r₂) - e₂ by
        funext i; simp [e₂])
    rwa [mulVec_inv_cancel_left hunitK, mulVec_sub] at h
  have hsplit : iasssStep M K ν ω solveM solveK b x =
      (xHalf + (α • 1 + matK K ν ω)⁻¹ *ᵥ (-(matG ν ω *ᵥ asssResidual M K ν ω b xHalf))) -
        (α • 1 + matK K ν ω)⁻¹ *ᵥ e₂ := by
    rw [iasssStep_def]; dsimp only; change xHalf + solveK (-(matG ν ω *ᵥ r₂)) = _
    rw [hδ₂]; funext i; simp; ring
  rw [hsplit, asssStep_from_half hK hν hα ω b xHalf, hxHalf_sub,
    mulVec_sub (α • 1 + matG ν ω * matM M),
    show (α • 1 + matG ν ω * matM M) *ᵥ ((α • 1 + matM M)⁻¹ *ᵥ e₁) = asssR M ν ω α *ᵥ e₁ by
      rw [asssR_def, mulVec_mulVec],
    sub_right_comm _ (asssR M ν ω α *ᵥ e₁) (matG ν ω *ᵥ b), mulVec_sub ((α • 1 + matK K ν ω)⁻¹),
    ← asssStep_def, mulVec_add]
  funext i; simp; ring

section WeightedBound

private lemma l2_norm_toLp_mulVec {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J J ℝ) (v : J → ℝ) : ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 v‖ :=
  A.l2_opNorm_mulVec (WithLp.toLp 2 v)

/-- Weighted `(α I + 𝒦)`-norm single-step error bound for inexact ASSS:
`‖(α I + 𝒦)(x^{(k+1)} - x_*)‖₂ ≤ ζ(M, α) ‖(α I + 𝒦)(x^{(k)} - x_*)‖₂ + ζ(M, α) ‖e₁‖₂ + ‖e₂‖₂`. -/
theorem l2_norm_alpha_add_matK_iasssStep_sub_le {M K : Matrix I I ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ)
    (solveM solveK : (Fin 4 × I → ℝ) → Fin 4 × I → ℝ) (b x : Fin 4 × I → ℝ) :
    let AK := α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matK K ν ω
    let xStar := (matB M K ν ω)⁻¹ *ᵥ b; let r₁ := asssResidual M K ν ω b x
    let xHalf := iasssHalfStep M K ν ω solveM b x; let r₂ := asssResidual M K ν ω b xHalf
    let e₁ := r₁ - (α • 1 + matM M) *ᵥ solveM r₁
    let e₂ := -(matG ν ω *ᵥ r₂) - AK *ᵥ solveK (-(matG ν ω *ᵥ r₂))
    let xNext := iasssStep M K ν ω solveM solveK b x
    ‖WithLp.toLp 2 (AK *ᵥ (xNext - xStar))‖ ≤
      asssZeta M α * ‖WithLp.toLp 2 (AK *ᵥ (x - xStar))‖ +
        asssZeta M α * ‖WithLp.toLp 2 e₁‖ + ‖WithLp.toLp 2 e₂‖ := by
  intro AK xStar r₁ xHalf r₂ e₁ e₂ xNext
  have hunitK := isUnit_alpha_add_matK hK hα ν ω
  have hexact : asssStep M K ν ω α b x - xStar = asssIterMatrix M K ν ω α *ᵥ (x - xStar) := by
    simpa [xStar] using asssStep_iterate_sub_eq hM hK hν hα ω b x 1
  have hmul_ak : AK *ᵥ (asssIterMatrix M K ν ω α *ᵥ (x - xStar)) =
      (asssR M ν ω α * asssS K ν ω α) *ᵥ (AK *ᵥ (x - xStar)) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← asssIterMatrix_conj M hK ν ω hα, Matrix.mul_assoc,
      Matrix.mul_assoc AK, Matrix.nonsing_inv_mul AK (AK.isUnit_iff_isUnit_det.mp hunitK),
      Matrix.mul_one]
  have hdiff_ak : AK *ᵥ (xNext - asssStep M K ν ω α b x) = -(asssR M ν ω α *ᵥ e₁ + e₂) := by
    have hd := iasssStep_sub_asssStep_eq hM.posSemidef hK hν hα ω solveM solveK b x
    change xNext - asssStep M K ν ω α b x = -(AK⁻¹ *ᵥ (asssR M ν ω α *ᵥ e₁ + e₂)) at hd
    rw [hd, mulVec_neg, inv_mulVec_cancel_left hunitK]
  have hsplit : AK *ᵥ (xNext - xStar) =
      (asssR M ν ω α * asssS K ν ω α) *ᵥ (AK *ᵥ (x - xStar)) - (asssR M ν ω α *ᵥ e₁ + e₂) := by
    rw [show xNext - xStar = (asssStep M K ν ω α b x - xStar) +
        (xNext - asssStep M K ν ω α b x) by funext i; simp,
      mulVec_add, hexact, hmul_ak, hdiff_ak, ← sub_eq_add_neg]
  have htri : ‖WithLp.toLp 2 (AK *ᵥ (xNext - xStar))‖ ≤
      ‖WithLp.toLp 2 ((asssR M ν ω α * asssS K ν ω α) *ᵥ (AK *ᵥ (x - xStar)))‖ +
        ‖WithLp.toLp 2 (asssR M ν ω α *ᵥ e₁)‖ + ‖WithLp.toLp 2 e₂‖ := by
    rw [hsplit]
    let u₁ := WithLp.toLp 2 ((asssR M ν ω α * asssS K ν ω α) *ᵥ (AK *ᵥ (x - xStar)))
    let u₂ := WithLp.toLp 2 (asssR M ν ω α *ᵥ e₁)
    change ‖u₁ - (u₂ + WithLp.toLp 2 e₂)‖ ≤ ‖u₁‖ + ‖u₂‖ + ‖WithLp.toLp 2 e₂‖
    linarith [norm_sub_le u₁ (u₂ + WithLp.toLp 2 e₂), norm_add_le u₂ (WithLp.toLp 2 e₂)]
  have hR_norm : ‖asssR M ν ω α‖ = asssZeta M α := l2_opNorm_asssR_eq hM.posSemidef hν hα ω
  have hRS_norm : ‖asssR M ν ω α * asssS K ν ω α‖ ≤ asssZeta M α :=
    (norm_mul_le _ _).trans (by
      rw [hR_norm, l2_opNorm_asssS_eq hK hν hα ω]
      exact (mul_le_mul_of_nonneg_left (asssZeta_smul_posSemidef_le_one hK hα ν ω)
        (asssZeta_nonneg hM.posSemidef hα)).trans (le_of_eq (mul_one _)))
  have hterm1 := (l2_norm_toLp_mulVec (asssR M ν ω α * asssS K ν ω α) (AK *ᵥ (x - xStar))).trans
    (mul_le_mul_of_nonneg_right hRS_norm (norm_nonneg _))
  have hterm2 : ‖WithLp.toLp 2 (asssR M ν ω α *ᵥ e₁)‖ ≤ asssZeta M α * ‖WithLp.toLp 2 e₁‖ :=
    hR_norm ▸ l2_norm_toLp_mulVec (asssR M ν ω α) e₁
  linarith

end WeightedBound

end InexactASSS

/-! ### 2. Shift Conditioning Improvement -/

section ConditioningImprovement

/-- For SPD `A` on `[Nonempty I]`, `A.l2CondNumber = λ_max(A) / λ_min(A)`. -/
theorem l2CondNumber_eq_maxEigenvalue_div_minEigenvalue {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    A.l2CondNumber = hA.isHermitian.isSymm.maxEigenvalue / hA.isHermitian.isSymm.minEigenvalue := by
  classical
  let hS := hA.isHermitian.isSymm
  have hmin_pos : 0 < hS.minEigenvalue := hA.isSymm_minEigenvalue_pos
  have hnorm : ‖A‖ = hS.maxEigenvalue := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hA.isHermitian]
      refine (pi_norm_le_iff_of_nonneg hA.maxEigenvalue_pos.le).mpr fun i ↦ ?_
      rw [Real.norm_of_nonneg (hA.posSemidef.eigenvalues_nonneg i)]
      exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
    · obtain ⟨v, hv1, heig⟩ := hS.exists_unit_eigenvector_maxEigenvalue
      let x : EuclideanSpace ℝ I := WithLp.toLp 2 v
      have hx2 : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simpa [dotProduct, sq] using hv1
      have hdot : hS.maxEigenvalue = inner ℝ x (A.toEuclideanLin x) := by
        have hd := congrArg (v ⬝ᵥ ·) heig; rw [dotProduct_smul, smul_eq_mul, hv1, mul_one] at hd
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; exact hd.symm
      rw [hdot]
      calc inner ℝ x (A.toEuclideanLin x) ≤ ‖inner ℝ x (A.toEuclideanLin x)‖ := le_abs_self _
        _ ≤ ‖x‖ * ‖A.toEuclideanLin x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.l2_opNorm_mulVec x) (norm_nonneg _)
        _ = ‖A‖ := by rw [show ‖x‖ * (‖A‖ * ‖x‖) = ‖A‖ * ‖x‖ ^ 2 by ring, hx2, mul_one]
  have hinv_norm : ‖A⁻¹‖ = hS.minEigenvalue⁻¹ := by
    let hH := isHermitian_iff_isSymm.mpr hS; let U := hH.eigenvectorUnitary
    let lam := hH.eigenvalues
    have hspec : A = (U : Matrix I I ℝ) * diagonal lam *
        ((star U : unitaryGroup I ℝ) : Matrix I I ℝ) := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, Unitary.coe_star] using hH.spectral_theorem
    have hAinv : A⁻¹ = (U : Matrix I I ℝ) * diagonal (fun i ↦ (lam i)⁻¹) *
        ((star U : unitaryGroup I ℝ) : Matrix I I ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      have hd1 : diagonal (fun i ↦ lam i * (lam i)⁻¹) = (1 : Matrix I I ℝ) := by
        rw [← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hA.eigenvalues_pos i).ne'
      rw [hspec]; simp only [Unitary.coe_star, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star (U : Matrix I I ℝ)) (U : Matrix I I ℝ),
        Unitary.coe_star_mul_self U, Matrix.one_mul, ← Matrix.mul_assoc (diagonal lam),
        diagonal_mul_diagonal, hd1, Matrix.one_mul, Unitary.mul_star_self_of_mem U.2]
    rw [hAinv, CStarRing.norm_mul_coe_unitary _ (star U), CStarRing.norm_coe_unitary_mul U,
      l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hmin_pos.le)).mpr fun i ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (hA.posSemidef.eigenvalues_nonneg i))]
      exact inv_anti₀ hmin_pos (csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩)
    · obtain ⟨j, hj⟩ := IsCompact.sInf_mem (Set.finite_range lam).isCompact (Set.range_nonempty _)
      rw [show hS.minEigenvalue = lam j from hj.symm,
        ← Real.norm_of_nonneg (inv_nonneg.mpr (hA.posSemidef.eigenvalues_nonneg j))]
      exact norm_le_pi_norm (fun i ↦ (lam i)⁻¹) j
  rw [l2CondNumber_def, hnorm, hinv_norm, div_eq_mul_inv]

/-- Shift equivariance: `λ_min(α I + A) = α + λ_min(A)` and `λ_max(α I + A) = α + λ_max(A)`. -/
theorem minEigenvalue_maxEigenvalue_smul_one_add {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.IsSymm) (α : ℝ) :
    let hS : (α • (1 : Matrix I I ℝ) + A).IsSymm := (isSymm_one.smul α).add hA
    hS.minEigenvalue = α + hA.minEigenvalue ∧ hS.maxEigenvalue = α + hA.maxEigenvalue := by
  intro hS
  have hquad : ∀ c : I → ℝ, c ⬝ᵥ ((α • (1 : Matrix I I ℝ) + A) *ᵥ c) =
      α * (c ⬝ᵥ c) + c ⬝ᵥ (A *ᵥ c) := fun c ↦ by
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, zero_dotProduct] at hv1; exact zero_ne_one hv1
    exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv0
      (by rw [add_mulVec, smul_mulVec, one_mulVec, heig, add_smul])).1
  · exact hS.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
      rw [hquad c, add_mul]; linarith [hA.minEigenvalue_mul_dotProduct_le c]
  · exact hS.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
      rw [hquad c, add_mul]; linarith [hA.dotProduct_mulVec_le_maxEigenvalue_mul c]
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
    have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, zero_dotProduct] at hv1; exact zero_ne_one hv1
    exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv0
      (by rw [add_mulVec, smul_mulVec, one_mulVec, heig, add_smul])).2

/-- Monotonicity of `κ₂(α I + A)` for SPD `A` and `0 ≤ α₁ ≤ α₂`. -/
theorem l2CondNumber_smul_one_add_mono {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) :
    (α₂ • (1 : Matrix I I ℝ) + A).l2CondNumber ≤ (α₁ • (1 : Matrix I I ℝ) + A).l2CondNumber := by
  have hpd : ∀ α : ℝ, 0 ≤ α → (α • (1 : Matrix I I ℝ) + A).PosDef := fun α hnn ↦ by
    rcases eq_or_lt_of_le hnn with rfl | hpos
    · simpa using hA
    · exact (PosDef.one.smul hpos).add_posSemidef hA.posSemidef
  rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue (hpd α₁ hα₁),
    l2CondNumber_eq_maxEigenvalue_div_minEigenvalue (hpd α₂ (hα₁.trans hα))]
  have hS1 := minEigenvalue_maxEigenvalue_smul_one_add hA.isHermitian.isSymm α₁
  have hS2 := minEigenvalue_maxEigenvalue_smul_one_add hA.isHermitian.isSymm α₂
  have hmin := hA.isSymm_minEigenvalue_pos
  have hle := hA.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
  rw [hS1.1, hS1.2, hS2.1, hS2.2, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Non-strict diagonal shift conditioning bound `κ₂(α I + A) ≤ κ₂(A)` for `α ≥ 0`. -/
theorem l2CondNumber_smul_one_add_le {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {α : ℝ} (hα : 0 ≤ α) :
    (α • (1 : Matrix I I ℝ) + A).l2CondNumber ≤ A.l2CondNumber := by
  simpa using l2CondNumber_smul_one_add_mono hA le_rfl hα

/-- Strict diagonal shift conditioning improvement `κ₂(α I + A) < κ₂(A)` when `λ_min < λ_max`. -/
theorem l2CondNumber_smul_one_add_lt {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef)
    (hlt : hA.isHermitian.isSymm.minEigenvalue < hA.isHermitian.isSymm.maxEigenvalue)
    {α : ℝ} (hα : 0 < α) : (α • (1 : Matrix I I ℝ) + A).l2CondNumber < A.l2CondNumber := by
  have hpd : (α • (1 : Matrix I I ℝ) + A).PosDef :=
    (PosDef.one.smul hα).add_posSemidef hA.posSemidef
  rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA,
    l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hpd]
  have hS := minEigenvalue_maxEigenvalue_smul_one_add hA.isHermitian.isSymm α
  rw [hS.1, hS.2, div_lt_div_iff₀ (by linarith [hA.isSymm_minEigenvalue_pos])
    hA.isSymm_minEigenvalue_pos]; nlinarith

/-- Regularization bound `κ₂(α I + A) ≤ 1 + λ_max(A) / α` for SPSD `A` and `α > 0`. -/
theorem l2CondNumber_smul_one_add_posSemidef_le {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] {A : Matrix I I ℝ} (hA : A.PosSemidef) {α : ℝ} (hα : 0 < α) :
    (α • (1 : Matrix I I ℝ) + A).PosDef ∧
      (α • (1 : Matrix I I ℝ) + A).l2CondNumber ≤
        1 + hA.isHermitian.isSymm.maxEigenvalue / α := by
  have hpd : (α • (1 : Matrix I I ℝ) + A).PosDef := (PosDef.one.smul hα).add_posSemidef hA
  refine ⟨hpd, ?_⟩; rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hpd]
  have hS := minEigenvalue_maxEigenvalue_smul_one_add hA.isHermitian.isSymm α
  have hmin_nn : 0 ≤ hA.isHermitian.isSymm.minEigenvalue := by
    obtain ⟨v, hv1, heig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
    have hdot := congrArg (v ⬝ᵥ ·) heig; rw [dotProduct_smul, smul_eq_mul, hv1, mul_one] at hdot
    rw [← hdot]; simpa [star_trivial] using hA.dotProduct_mulVec_nonneg v
  rw [hS.1, hS.2]
  calc (α + hA.isHermitian.isSymm.maxEigenvalue) / (α + hA.isHermitian.isSymm.minEigenvalue)
      ≤ (α + hA.isHermitian.isSymm.maxEigenvalue) / α :=
        div_le_div_of_nonneg_left
          (by linarith [hA.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue]) hα (by linarith)
    _ = 1 + hA.isHermitian.isSymm.maxEigenvalue / α := by field_simp [hα.ne']

end ConditioningImprovement

end InexactASSSSection

end Papers.arxiv_2011_06818
