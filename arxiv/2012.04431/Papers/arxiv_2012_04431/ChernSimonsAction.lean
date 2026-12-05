module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Caudrelier, Matteo Stoppato, Benoît
   Vicedo, "On the Zakharov–Mikhailov action: 4d Chern–Simons origin and covariant
   Poisson algebra of the Lax connection", arXiv:2012.04431, https://arxiv.org/abs/2012.04431,
   DOI: https://doi.org/10.1007/s11005-021-01425-x. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04431.ZeroCurvatureHamiltonian
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import TauCeti.Analysis.Calculus.DifferentialForm.Wedge
public import TauCeti.Analysis.Calculus.DifferentialForm.Integral
public import TauCeti.Analysis.Complex.Pompeiu.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity

/-!
# Regularised 4d Chern–Simons Action and $dz$-Shift Invariance

This module develops the 4-dimensional spacetime coordinates, matrix-valued differential forms on
$X = \Sigma \times \mathbb{C}$, the Chern–Simons 3-form $\mathrm{CS}(A)$, the regularised 4d
Chern–Simons action $S_{4d}(A)$, and its invariance under shifts $A \mapsto A + \chi\,dz$
(Section 2.1 of Caudrelier, Stoppato, and Vicedo) under standard Lean axioms.

## Main declarations

- **Spacetime, coordinates, and matrix-valued differential forms**:
  `Papers.«arxiv-2012.04431».Spacetime`, `Papers.«arxiv-2012.04431».Worldsheet`,
  `Papers.«arxiv-2012.04431».ηIdx` (`ηIdx_def`), `Papers.«arxiv-2012.04431».ξIdx` (`ξIdx_def`),
  `Papers.«arxiv-2012.04431».xIdx`, `Papers.«arxiv-2012.04431».yIdx`,
  `Papers.«arxiv-2012.04431».zOf`, `Papers.«arxiv-2012.04431».dEtaForm`,
  `Papers.«arxiv-2012.04431».dXiForm`, `Papers.«arxiv-2012.04431».dzForm`,
  `Papers.«arxiv-2012.04431».dzBarForm`, `Papers.«arxiv-2012.04431».matWedge`,
  `Papers.«arxiv-2012.04431».scalarMatWedge`, `Papers.«arxiv-2012.04431».matScalarWedge`,
  `Papers.«arxiv-2012.04431».complexWedge`, `Papers.«arxiv-2012.04431».traceForm`,
  `Papers.«arxiv-2012.04431».traceForm_matWedge_comm`,
  `Papers.«arxiv-2012.04431».traceForm_matWedge_quad_eq_zero`,
  `Papers.«arxiv-2012.04431».extDeriv_matWedge`,
    `Papers.«arxiv-2012.04431».extDeriv_scalarMatWedge`.
- **Regularised 4d Chern–Simons action and $dz$-shift invariance** (Section 2.1):
  `Papers.«arxiv-2012.04431».chernSimons3Form`, `Papers.«arxiv-2012.04431».unregChernSimons4Form`,
  `Papers.«arxiv-2012.04431».matCurvature`, `Papers.«arxiv-2012.04431».extDeriv_chernSimons3Form`,
  `Papers.«arxiv-2012.04431».bianchi_matCurvature`,
    `Papers.«arxiv-2012.04431».unregChernSimons4Form_eq_sub`,
  `Papers.«arxiv-2012.04431».regChernSimons4Form`, `Papers.«arxiv-2012.04431».regChernSimonsAction`,
  `Papers.«arxiv-2012.04431».matCurvature_add_dz`,
    `Papers.«arxiv-2012.04431».regChernSimonsAction_add_dz`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Matrix.Norms.Elementwise

namespace Papers.arxiv_2012_04431

/-- Elementwise normed `AddCommGroup` structure on matrix-valued alternating maps. -/
@[instance_reducible]
noncomputable def matAltNormed (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (N k : ℕ) :
    NormedAddCommGroup (E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :=
  @ContinuousAlternatingMap.instNormedAddCommGroup ℝ E (Matrix (Fin N) (Fin N) ℂ) (Fin k)
    _ _ _ _ Matrix.normedAddCommGroup Matrix.normedSpace

attribute [local instance] matAltNormed

/-- Elementwise `NormedSpace` structure on matrix-valued alternating maps. -/
@[instance_reducible]
noncomputable def matAltSpace (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (N k : ℕ) :
    NormedSpace ℝ (E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :=
  @ContinuousAlternatingMap.instNormedSpace ℝ E (Matrix (Fin N) (Fin N) ℂ) (Fin k)
    _ _ _ Matrix.normedAddCommGroup.toSeminormedAddCommGroup Matrix.normedSpace
    inferInstance ℝ _ Matrix.normedSpace inferInstance

attribute [local instance] matAltSpace

/-! ### 1. Spacetime Coordinates and Matrix-Valued Differential Forms -/
section SpacetimeForms
/-- Four-dimensional spacetime $X = \Sigma \times \mathbb{C}$ with coordinates $(\eta, \xi, x,
  y)$. -/
abbrev Spacetime := Fin 4 → ℝ
/-- Two-dimensional worldsheet $\Sigma = \mathbb{R}^2$ with light-cone coordinates $(\eta, \xi)$. -/
abbrev Worldsheet := Fin 2 → ℝ
/-- Coordinate index for $\eta$ on `Spacetime`. -/
def ηIdx : Fin 4 := 0
theorem ηIdx_def : ηIdx = 0 := rfl
/-- Coordinate index for $\xi$ on `Spacetime`. -/
def ξIdx : Fin 4 := 1
theorem ξIdx_def : ξIdx = 1 := rfl
/-- Coordinate index for $x = \mathrm{Re}(z)$ on `Spacetime`. -/
def xIdx : Fin 4 := 2
theorem xIdx_def : xIdx = 2 := rfl
/-- Coordinate index for $y = \mathrm{Im}(z)$ on `Spacetime`. -/
def yIdx : Fin 4 := 3
theorem yIdx_def : yIdx = 3 := rfl
/-- Canonical basis of `Spacetime` (`Pi.basisFun ℝ (Fin 4)`). -/
def spacetimeBasis : Module.Basis (Fin 4) ℝ Spacetime := Pi.basisFun ℝ (Fin 4)
/-- Canonical basis of `Worldsheet` (`Pi.basisFun ℝ (Fin 2)`). -/
def worldsheetBasis : Module.Basis (Fin 2) ℝ Worldsheet := Pi.basisFun ℝ (Fin 2)
theorem worldsheetBasis_def : worldsheetBasis = Pi.basisFun ℝ (Fin 2) := rfl
@[simp] theorem worldsheetBasis_apply (i : Fin 2) : worldsheetBasis i = Pi.single i 1 :=
  Pi.basisFun_apply ℝ (Fin 2) i
/-- Complex spectral coordinate $z = x + i y$ on `Spacetime`. -/
def zOf (p : Spacetime) : ℂ := ⟨p xIdx, p yIdx⟩
/-- Definitional unfolding of `zOf`. -/
theorem zOf_def (p : Spacetime) : zOf p = ⟨p xIdx, p yIdx⟩ := rfl
@[simp, grind =] theorem zOf_re (p : Spacetime) : (zOf p).re = p xIdx := rfl
@[simp, grind =] theorem zOf_im (p : Spacetime) : (zOf p).im = p yIdx := rfl
/-- Real-linear continuous map $p \mapsto z(p)$ from `Spacetime` to $\mathbb{C}$. -/
def zOfCLM : Spacetime →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) xIdx).smulRight (1 : ℂ) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) yIdx).smulRight Complex.I
@[simp, grind =] theorem zOfCLM_apply (p : Spacetime) : zOfCLM p = zOf p := by
  apply Complex.ext <;> simp [zOfCLM, zOf]
/-- Real coordinate 1-form $dx^i$ on `Spacetime`. -/
def coordForm (i : Fin 4) : Spacetime [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Spacetime ℝ (0 : Fin 1)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i)
@[simp, grind =] theorem coordForm_apply (i : Fin 4) (v : Fin 1 → Spacetime) : coordForm i v = v 0
  i := rfl
/-- Complex-valued coordinate 1-form $d\eta$ on `Spacetime`. -/
def dEtaForm : Spacetime [⋀^Fin 1]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousAlternatingMap (coordForm ηIdx)
@[simp, grind =] theorem dEtaForm_apply (v : Fin 1 → Spacetime) : dEtaForm v = (v 0 ηIdx : ℂ) := rfl
/-- Complex-valued coordinate 1-form $d\xi$ on `Spacetime`. -/
def dXiForm : Spacetime [⋀^Fin 1]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousAlternatingMap (coordForm ξIdx)
@[simp, grind =] theorem dXiForm_apply (v : Fin 1 → Spacetime) : dXiForm v = (v 0 ξIdx : ℂ) := rfl
/-- Complex-valued coordinate 1-form $dx$ on `Spacetime`. -/
def dxForm : Spacetime [⋀^Fin 1]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousAlternatingMap (coordForm xIdx)
@[simp, grind =] theorem dxForm_apply (v : Fin 1 → Spacetime) : dxForm v = (v 0 xIdx : ℂ) := rfl
/-- Complex-valued coordinate 1-form $dy$ on `Spacetime`. -/
def dyForm : Spacetime [⋀^Fin 1]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousAlternatingMap (coordForm yIdx)
@[simp, grind =] theorem dyForm_apply (v : Fin 1 → Spacetime) : dyForm v = (v 0 yIdx : ℂ) := rfl
/-- Holomorphic spectral 1-form $dz = dx + i\,dy$ on `Spacetime`. -/
def dzForm : Spacetime [⋀^Fin 1]→L[ℝ] ℂ := dxForm + Complex.I • dyForm

/-- Definitional unfolding of `dzForm`. -/
theorem dzForm_def : dzForm = dxForm + Complex.I • dyForm := rfl
@[simp, grind =]
theorem dzForm_apply (v : Fin 1 → Spacetime) :
    dzForm v = (v 0 xIdx : ℂ) + Complex.I * (v 0 yIdx : ℂ) := rfl

theorem dzForm_apply_eq_zOf (v : Fin 1 → Spacetime) : dzForm v = zOf (v 0) := by
  apply Complex.ext <;> simp [dzForm_apply, zOf]

/-- Anti-holomorphic spectral 1-form $d\bar{z} = dx - i\,dy$ on `Spacetime`. -/
def dzBarForm : Spacetime [⋀^Fin 1]→L[ℝ] ℂ := dxForm - Complex.I • dyForm

/-- Definitional unfolding of `dzBarForm`. -/
theorem dzBarForm_def : dzBarForm = dxForm - Complex.I • dyForm := rfl
@[simp, grind =]
theorem dzBarForm_apply (v : Fin 1 → Spacetime) :
    dzBarForm v = (v 0 xIdx : ℂ) - Complex.I * (v 0 yIdx : ℂ) := rfl

/-- Continuous $\mathbb{R}$-bilinear matrix multiplication pairing on
  $\mathfrak{gl}_N(\mathbb{C})$. -/
def matMulCLM (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  (LinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ)).mkContinuous₂ (N : ℝ) fun A B ↦ by
    rw [Matrix.norm_le_iff (by positivity)]
    intro i j
    simp only [LinearMap.mul_apply', Matrix.mul_apply]
    calc
      ‖∑ k : Fin N, A i k * B k j‖ ≤ ∑ k : Fin N, ‖A i k * B k j‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin N, ‖A‖ * ‖B‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (Matrix.norm_apply_le_norm A)
            (Matrix.norm_apply_le_norm B) (norm_nonneg _) (norm_nonneg _)
      _ = (N : ℝ) * ‖A‖ * ‖B‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
@[simp, grind =]
theorem matMulCLM_apply (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℂ) : matMulCLM N A B = A * B := rfl

/-- Continuous $\mathbb{R}$-bilinear scalar-matrix multiplication $(c, M) \mapsto c \cdot M$. -/
def scalarMatMulCLM (N : ℕ) :
    ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  (LinearMap.mk₂ ℝ (fun (c : ℂ) (M : Matrix (Fin N) (Fin N) ℂ) ↦ c • M)
    (fun c₁ c₂ M ↦ add_smul c₁ c₂ M)
    (fun r c M ↦ by simp [Complex.real_smul, mul_smul])
    (fun c M₁ M₂ ↦ smul_add c M₁ M₂)
    (fun r c M ↦ (smul_comm r c M).symm)).mkContinuous₂ 1 fun c M ↦ by
      simp [LinearMap.mk₂_apply, norm_smul]
@[simp, grind =]
theorem scalarMatMulCLM_apply (N : ℕ) (c : ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    scalarMatMulCLM N c M = c • M := rfl

/-- Continuous $\mathbb{R}$-bilinear matrix-scalar multiplication $(M, c) \mapsto c \cdot M$. -/
def matScalarMulCLM (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  (LinearMap.mk₂ ℝ (fun (M : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) ↦ c • M)
    (fun M₁ M₂ c ↦ smul_add c M₁ M₂)
    (fun r M c ↦ (smul_comm r c M).symm)
    (fun M c₁ c₂ ↦ add_smul c₁ c₂ M)
    (fun r M c ↦ by simp [Complex.real_smul, mul_smul])).mkContinuous₂ 1 fun M c ↦ by
      simp [LinearMap.mk₂_apply, norm_smul, mul_comm]
@[simp, grind =]
theorem matScalarMulCLM_apply (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) :
    matScalarMulCLM N M c = c • M :=
  rfl

/-- Continuous $\mathbb{R}$-bilinear multiplication on $\mathbb{C}$. -/
def complexMulCLM : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ
@[simp, grind =] theorem complexMulCLM_apply (a b : ℂ) : complexMulCLM a b = a * b := rfl

/-- Matrix trace as a continuous $\mathbb{R}$-linear map $\mathfrak{gl}_N(\mathbb{C}) \to
  \mathbb{C}$. -/
def traceCLM (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  ((Matrix.traceLinearMap (Fin N) ℝ ℂ).restrictScalars ℝ).mkContinuous (N : ℝ) fun M ↦ by
    simp only [LinearMap.coe_restrictScalars, Matrix.traceLinearMap_apply, Matrix.trace]
    calc
      ‖∑ i : Fin N, M i i‖ ≤ ∑ i : Fin N, ‖M i i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, ‖M‖ := Finset.sum_le_sum fun _ _ ↦ Matrix.norm_apply_le_norm M
      _ = (N : ℝ) * ‖M‖ := by simp [Finset.sum_const, nsmul_eq_mul]
@[simp, grind =]
theorem traceCLM_apply (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : traceCLM N M = Matrix.trace M := rfl

/-- Matrix-valued wedge product $\alpha \wedge \beta$ using matrix multiplication. -/
def matWedge {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k l : ℕ}
    (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (β : E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    E [⋀^Fin (k + l)]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  ContinuousAlternatingMap.pairedWedge (matMulCLM N) (matMulCLM N).continuous₂ α β

/-- Definitional unfolding of `matWedge`. -/
theorem matWedge_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k l : ℕ}
    (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (β : E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    matWedge α β =
      ContinuousAlternatingMap.pairedWedge (matMulCLM N) (matMulCLM N).continuous₂ α β := rfl

/-- Pointwise evaluation of `matWedge`. -/
theorem matWedge_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k l : ℕ}
    (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (β : E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (v : Fin (k + l) → E) :
    matWedge α β v =
      ((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹ •
        ∑ σ : Equiv.Perm (Fin (k + l)), Equiv.Perm.sign σ •
          matMulCLM N (α fun i ↦ v (σ (Fin.castAdd l i)))
            (β fun j ↦ v (σ (Fin.natAdd k j))) :=
  ContinuousAlternatingMap.pairedWedge_apply _ _ α β v

/-- Scalar-matrix wedge product $\omega \wedge \alpha$ of a $\mathbb{C}$-valued $k$-form with a
$\mathfrak{gl}_N(\mathbb{C})$-valued $l$-form. -/
def scalarMatWedge {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k l : ℕ}
    (ω : E [⋀^Fin k]→L[ℝ] ℂ) (α : E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    E [⋀^Fin (k + l)]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  ContinuousAlternatingMap.pairedWedge (scalarMatMulCLM N) (scalarMatMulCLM N).continuous₂ ω α

/-- Definitional unfolding of `scalarMatWedge`. -/
theorem scalarMatWedge_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k l : ℕ}
    (ω : E [⋀^Fin k]→L[ℝ] ℂ) (α : E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    scalarMatWedge ω α =
      ContinuousAlternatingMap.pairedWedge (scalarMatMulCLM N)
        (scalarMatMulCLM N).continuous₂ ω α := rfl

/-- Matrix-scalar wedge product $\alpha \wedge \omega$ of a $\mathfrak{gl}_N(\mathbb{C})$-valued
$k$-form with a $\mathbb{C}$-valued $l$-form. -/
def matScalarWedge {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k l : ℕ}
    (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (ω : E [⋀^Fin l]→L[ℝ] ℂ) :
    E [⋀^Fin (k + l)]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  ContinuousAlternatingMap.pairedWedge (matScalarMulCLM N) (matScalarMulCLM N).continuous₂ α ω

/-- Definitional unfolding of `matScalarWedge`. -/
theorem matScalarWedge_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k l : ℕ}
    (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (ω : E [⋀^Fin l]→L[ℝ] ℂ) :
    matScalarWedge α ω =
      ContinuousAlternatingMap.pairedWedge (matScalarMulCLM N)
        (matScalarMulCLM N).continuous₂ α ω := rfl

/-- Complex-valued wedge product $\omega \wedge \eta$ of $\mathbb{C}$-valued forms. -/
def complexWedge {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {k l : ℕ}
    (ω : E [⋀^Fin k]→L[ℝ] ℂ) (η : E [⋀^Fin l]→L[ℝ] ℂ) :
    E [⋀^Fin (k + l)]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.pairedWedge complexMulCLM complexMulCLM.continuous₂ ω η

/-- Definitional unfolding of `complexWedge`. -/
theorem complexWedge_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {k l : ℕ}
    (ω : E [⋀^Fin k]→L[ℝ] ℂ) (η : E [⋀^Fin l]→L[ℝ] ℂ) :
    complexWedge ω η =
      ContinuousAlternatingMap.pairedWedge complexMulCLM complexMulCLM.continuous₂ ω η := rfl

/-- Entrywise matrix trace $\mathrm{Tr}(\alpha)$ of a $\mathfrak{gl}_N(\mathbb{C})$-valued
$k$-form. -/
def traceForm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k : ℕ}
    (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) : E [⋀^Fin k]→L[ℝ] ℂ :=
  (traceCLM N).compContinuousAlternatingMap α

/-- Definitional unfolding of `traceForm`. -/
theorem traceForm_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k : ℕ}
    (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    traceForm α = (traceCLM N).compContinuousAlternatingMap α := rfl
@[simp, grind =]
theorem traceForm_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k : ℕ}
    (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (v : Fin k → E) :
    traceForm α v = Matrix.trace (α v) := by
  simp [traceForm]
@[simp] theorem traceForm_add {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k : ℕ}
    (α β : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    traceForm (α + β) = traceForm α + traceForm β := by ext v; simp [Matrix.trace_add]
@[simp] theorem traceForm_sub {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k : ℕ}
    (α β : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    traceForm (α - β) = traceForm α - traceForm β := by ext v; simp [Matrix.trace_sub]
@[simp] theorem traceForm_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k : ℕ}
    (c : ℂ) (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    traceForm (c • α) = c • traceForm α := by ext v; simp [Matrix.trace_smul]
@[simp] theorem matWedge_add_left {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k l
  : ℕ}
    (α α' : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (β : E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    matWedge (α + α') β = matWedge α β + matWedge α' β :=
  ContinuousAlternatingMap.pairedWedge_add_left _ _ _ _ _
@[simp] theorem matWedge_add_right {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k l
  : ℕ}
    (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (β β' : E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    matWedge α (β + β') = matWedge α β + matWedge α β' :=
  ContinuousAlternatingMap.pairedWedge_add_right _ _ _ _ _
@[simp] theorem matWedge_sub_left {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k l
  : ℕ}
    (α α' : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (β : E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    matWedge (α - α') β = matWedge α β - matWedge α' β := by
  ext v i j
  simp [matWedge_apply, Matrix.sum_apply, Matrix.sub_apply, Units.smul_def, mul_sub,
    Finset.sum_sub_distrib]

@[simp] theorem matWedge_sub_right {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k l
  : ℕ}
    (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (β β' : E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    matWedge α (β - β') = matWedge α β - matWedge α β' := by
  ext v i j
  simp [matWedge_apply, Matrix.sum_apply, Matrix.sub_apply, Units.smul_def, mul_sub,
    Finset.sum_sub_distrib]

@[simp] theorem matWedge_smul_left {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k l
  : ℕ}
    (c : ℂ) (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (β : E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    matWedge (c • α) β = c • matWedge α β :=
  ContinuousAlternatingMap.pairedWedge_smul_left_of_map_smul _ _ (fun a b ↦ by simp) α β
@[simp] theorem matWedge_smul_right {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k
  l : ℕ}
    (c : ℂ) (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (β : E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    matWedge α (c • β) = c • matWedge α β :=
  ContinuousAlternatingMap.pairedWedge_smul_right_of_map_smul _ _ (fun a b ↦ by simp) α β
@[simp] theorem matWedge_zero_right {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k
  l : ℕ}
    (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    matWedge α (0 : E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) = 0 :=
  ContinuousAlternatingMap.pairedWedge_zero_right _ _ α

theorem matScalarWedge_apply_one_one {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (α : E [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (ω : E [⋀^Fin 1]→L[ℝ] ℂ) (u₀ u₁ : E) :
    matScalarWedge α ω ![u₀, u₁] = ω ![u₁] • α ![u₀] - ω ![u₀] • α ![u₁] := by
  rw [matScalarWedge_def]
  refine (ContinuousAlternatingMap.pairedWedge_apply (matScalarMulCLM N)
    (matScalarMulCLM N).continuous₂ α ω ![u₀, u₁]).trans ?_
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  simp only [Nat.factorial_one, mul_one, Nat.cast_one, inv_one, one_smul, map_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.neg_smul, Equiv.Perm.coe_one,
    id_eq, matScalarMulCLM_apply]
  have h1 : (fun i : Fin 1 ↦ ![u₀, u₁] (Fin.castAdd 1 i)) = ![u₀] := by
    funext i; fin_cases i; rfl
  have h2 : (fun j : Fin 1 ↦ ![u₀, u₁] (Fin.natAdd 1 j)) = ![u₁] := by
    funext j; fin_cases j; rfl
  have h3 : (fun i : Fin 1 ↦ ![u₀, u₁] ((Equiv.swap 0 1) (Fin.castAdd 1 i))) = ![u₁] := by
    funext i; fin_cases i; rfl
  have h4 : (fun j : Fin 1 ↦ ![u₀, u₁] ((Equiv.swap 0 1) (Fin.natAdd 1 j))) = ![u₀] := by
    funext j; fin_cases j; rfl
  rw [h1, h2, h3, h4, sub_eq_add_neg, add_comm]

/-- Associativity of the matrix wedge product up to canonical degree reassociation. -/
theorem matWedge_assoc {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k l m : ℕ}
    (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (β : E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (γ : E [⋀^Fin m]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (v : Fin (k + l + m) → E) :
    matWedge (matWedge α β) γ v =
      matWedge α (matWedge β γ) (v ∘ Fin.cast (Nat.add_assoc k l m).symm) :=
  ContinuousAlternatingMap.pairedWedge_assoc _ _ _ _ _ _ _ _
    (fun a b c ↦ by simp [Matrix.mul_assoc]) α β γ v

/-- Graded cyclicity of the trace of a matrix wedge product:
$\mathrm{Tr}(\alpha \wedge \beta) = (-1)^{kl} \mathrm{Tr}(\beta \wedge \alpha)$. -/
theorem traceForm_matWedge_comm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {N k l : ℕ} (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (β : E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (v : Fin (k + l) → E) :
    traceForm (matWedge α β) v =
      (-1 : ℝ) ^ (k * l) • traceForm (matWedge β α) (v ∘ Fin.cast (Nat.add_comm l k)) := by
  let μ : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.postcomp (Matrix (Fin N) (Fin N) ℂ) (traceCLM N)).comp (matMulCLM N)
  have hμ : Continuous (Function.uncurry fun x y ↦ μ x y) := by
    have hcomp : (Function.uncurry fun x y ↦ μ x y) =
        (traceCLM N) ∘ (Function.uncurry fun x y ↦ matMulCLM N x y) := rfl
    rw [hcomp]
    exact (traceCLM N).continuous.comp (matMulCLM N).continuous₂
  have h1 : traceForm (matWedge α β) = ContinuousAlternatingMap.pairedWedge μ hμ α β :=
    (ContinuousAlternatingMap.pairedWedge_postcomp (traceCLM N) (matMulCLM N)
      (matMulCLM N).continuous₂ α β).symm
  have h2 : traceForm (matWedge β α) = ContinuousAlternatingMap.pairedWedge μ hμ β α :=
    (ContinuousAlternatingMap.pairedWedge_postcomp (traceCLM N) (matMulCLM N)
      (matMulCLM N).continuous₂ β α).symm
  rw [h1, h2]
  exact ContinuousAlternatingMap.pairedWedge_comm hμ
    (fun a b ↦ by simpa [μ] using Matrix.trace_mul_comm a b) α β v

/-- Vanishing of the traced fourth power $\mathrm{Tr}(\alpha \wedge \alpha \wedge \alpha \wedge
\alpha) = 0$ for any matrix-valued 1-form $\alpha$. -/
theorem traceForm_matWedge_quad_eq_zero {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (α : E [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    traceForm (matWedge (matWedge (matWedge α α) α) α) = 0 := by
  ext v
  have hassoc1 : matWedge (matWedge α α) α = matWedge α (matWedge α α) := by
    ext w i j
    have h := matWedge_assoc α α α w
    have hw : w ∘ Fin.cast (Nat.add_assoc 1 1 1).symm = w := by ext k; rfl
    rw [hw] at h
    exact congrFun (congrFun h i) j
  have hassoc2 :
      matWedge α (matWedge (matWedge α α) α) = matWedge (matWedge (matWedge α α) α) α := by
    calc
      matWedge α (matWedge (matWedge α α) α)
          = matWedge α (matWedge α (matWedge α α)) := by rw [hassoc1]
      _ = matWedge (matWedge α α) (matWedge α α) := by
          ext w i j
          have h := (matWedge_assoc α α (matWedge α α) w).symm
          have hw : w ∘ Fin.cast (Nat.add_assoc 1 1 (1 + 1)).symm = w := by ext k; rfl
          rw [hw] at h
          exact congrFun (congrFun h i) j
      _ = matWedge (matWedge (matWedge α α) α) α := by
          ext w i j
          have h := (matWedge_assoc (matWedge α α) α α w).symm
          have hw : w ∘ Fin.cast (Nat.add_assoc (1 + 1) 1 1).symm = w := by ext k; rfl
          rw [hw] at h
          exact congrFun (congrFun h i) j
  have hcomm := traceForm_matWedge_comm (matWedge (matWedge α α) α) α v
  have hcast : v ∘ Fin.cast (Nat.add_comm 1 3) = v := by ext i; rfl
  rw [hcast, hassoc2] at hcomm
  have hneg : (-1 : ℝ) ^ (3 * 1) = -1 := by norm_num
  rw [hneg, neg_one_smul] at hcomm
  simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  linear_combination (1 / 2 : ℂ) * hcomm

/-- Graded commutativity of the complex wedge product:
$\omega \wedge \eta = (-1)^{kl} \eta \wedge \omega$. -/
theorem complexWedge_comm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {k l : ℕ}
    (ω : E [⋀^Fin k]→L[ℝ] ℂ) (η : E [⋀^Fin l]→L[ℝ] ℂ) (v : Fin (k + l) → E) :
    complexWedge ω η v =
      (-1 : ℝ) ^ (k * l) • complexWedge η ω (v ∘ Fin.cast (Nat.add_comm l k)) :=
  ContinuousAlternatingMap.pairedWedge_comm complexMulCLM.continuous₂
    (fun a b ↦ by simp [mul_comm]) ω η v

/-- Self-wedge of any $\mathbb{C}$-valued 1-form vanishes: $\omega \wedge \omega = 0$. -/
@[simp]
theorem complexWedge_self_one {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : E [⋀^Fin 1]→L[ℝ] ℂ) :
    complexWedge ω ω = 0 := by
  ext v
  have h := complexWedge_comm ω ω v
  have hcast : v ∘ Fin.cast (Nat.add_comm 1 1) = v := by ext i; rfl
  rw [hcast] at h
  norm_num at h
  simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  linear_combination (1 / 2 : ℂ) * h

/-- Graded anticommutation between a $\mathbb{C}$-valued $k$-form and a matrix-valued $l$-form:
$\omega \wedge \alpha = (-1)^{kl} \alpha \wedge \omega$. -/
theorem scalarMatWedge_comm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {N k l : ℕ}
    (ω : E [⋀^Fin k]→L[ℝ] ℂ) (α : E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (v : Fin (k + l) → E) :
    scalarMatWedge ω α v =
      (-1 : ℝ) ^ (k * l) • matScalarWedge α ω (v ∘ Fin.cast (Nat.add_comm l k)) :=
  ContinuousAlternatingMap.pairedWedge_flip_of_forall_apply_eq
    (scalarMatMulCLM N) (scalarMatMulCLM N).continuous₂
    (matScalarMulCLM N) (matScalarMulCLM N).continuous₂
    (fun _ _ ↦ by simp) ω α v
private def postcompAltCLM {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    {k : ℕ} (L : F →L[ℝ] G) :
    (E [⋀^Fin k]→L[ℝ] F) →L[ℝ] (E [⋀^Fin k]→L[ℝ] G) :=
  LinearMap.mkContinuous
    { toFun := fun ω ↦ L.compContinuousAlternatingMap ω
      map_add' := fun ω₁ ω₂ ↦ by ext v; simp
      map_smul' := fun c ω ↦ by ext v; simp }
    ‖L‖ fun ω ↦ by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      calc
        ‖L (ω v)‖ ≤ ‖L‖ * ‖ω v‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (‖ω‖ * ∏ i, ‖v i‖) := by gcongr; exact ω.le_opNorm v
        _ = ‖L‖ * ‖ω‖ * ∏ i, ‖v i‖ := by ring
private def constOfIsEmptyCLM (E F : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] :
    F →L[ℝ] (E [⋀^Fin 0]→L[ℝ] F) :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E F
    (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap
@[simp]
private lemma constOfIsEmptyCLM_apply {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (y : F) :
    constOfIsEmptyCLM E F y = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) y :=
  rfl

/-- Exterior derivative commutes with `traceForm`. -/
theorem extDeriv_traceForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N k : ℕ}
    {α : E → E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {x : E} (hα : DifferentiableAt ℝ α x) :
    extDeriv (fun y ↦ traceForm (α y)) x = traceForm (extDeriv α x) :=
  (traceCLM N).extDeriv_compContinuousAlternatingMap hα

/-- Graded Leibniz rule for the matrix wedge product `matWedge`. -/
theorem extDeriv_matWedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N k l : ℕ}
    {α : E → E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {β : E → E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {x : E} (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x)
    (v : Fin (k + l + 1) → E) :
    extDeriv (fun y ↦ matWedge (α y) (β y)) x v =
      matWedge (extDeriv α x) (β x) (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) +
        (-1 : ℝ) ^ k • matWedge (α x) (extDeriv β x)
          (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) :=
  TauCeti.extDeriv_pairedWedge (matMulCLM N) hα hβ v

/-- Graded Leibniz rule for the scalar-matrix wedge product `scalarMatWedge`. -/
theorem extDeriv_scalarMatWedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N k l : ℕ}
    {ω : E → E [⋀^Fin k]→L[ℝ] ℂ}
    {α : E → E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {x : E} (hω : DifferentiableAt ℝ ω x) (hα : DifferentiableAt ℝ α x)
    (v : Fin (k + l + 1) → E) :
    extDeriv (fun y ↦ scalarMatWedge (ω y) (α y)) x v =
      scalarMatWedge (extDeriv ω x) (α x) (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) +
        (-1 : ℝ) ^ k • scalarMatWedge (ω x) (extDeriv α x)
          (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) :=
  TauCeti.extDeriv_pairedWedge (scalarMatMulCLM N) hω hα v

/-- Graded Leibniz rule for the matrix-scalar wedge product `matScalarWedge`. -/
theorem extDeriv_matScalarWedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N k l : ℕ}
    {α : E → E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {ω : E → E [⋀^Fin l]→L[ℝ] ℂ}
    {x : E} (hα : DifferentiableAt ℝ α x) (hω : DifferentiableAt ℝ ω x)
    (v : Fin (k + l + 1) → E) :
    extDeriv (fun y ↦ matScalarWedge (α y) (ω y)) x v =
      matScalarWedge (extDeriv α x) (ω x) (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) +
        (-1 : ℝ) ^ k • matScalarWedge (α x) (extDeriv ω x)
          (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) :=
  TauCeti.extDeriv_pairedWedge (matScalarMulCLM N) hα hω v

/-- Graded Leibniz rule for the complex wedge product `complexWedge`. -/
theorem extDeriv_complexWedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k l : ℕ}
    {ω : E → E [⋀^Fin k]→L[ℝ] ℂ} {η : E → E [⋀^Fin l]→L[ℝ] ℂ}
    {x : E} (hω : DifferentiableAt ℝ ω x) (hη : DifferentiableAt ℝ η x)
    (v : Fin (k + l + 1) → E) :
    extDeriv (fun y ↦ complexWedge (ω y) (η y)) x v =
      complexWedge (extDeriv ω x) (η x) (v ∘ Fin.cast (show k + 1 + l = k + l + 1 by omega)) +
        (-1 : ℝ) ^ k • complexWedge (ω x) (extDeriv η x)
          (v ∘ Fin.cast (show k + (l + 1) = k + l + 1 by omega)) :=
  TauCeti.extDeriv_pairedWedge complexMulCLM hω hη v

/-- Exterior derivative of the spectral coordinate 0-form $z$ is $dz$. -/
@[simp]
theorem extDeriv_zOf_zeroForm (p : Spacetime) :
    extDeriv (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (zOf q)) p =
      dzForm := by
  ext v
  have hf : fderiv ℝ zOf p = zOfCLM := by
    have heq : zOf = (zOfCLM : Spacetime → ℂ) := funext fun q ↦ (zOfCLM_apply q).symm
    rw [heq, zOfCLM.fderiv]
  rw [extDeriv_constOfIsEmpty, hf]
  apply Complex.ext <;> simp [dzForm_def, zOf]
end SpacetimeForms

/-! ### 2. Regularised 4d Chern–Simons Action, $dz$-Shift & $GL_N(\mathbb{C})$ Gauge Invariance -/
section RegularisedCS

/-- Exterior derivative of a $\mathfrak{gl}_N(\mathbb{C})$-valued $k$-form on `Spacetime`. -/
def extDerivMat {N k : ℕ}
    (α : Spacetime → Spacetime [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    Spacetime [⋀^Fin (k + 1)]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  extDeriv α p

theorem extDerivMat_def {N k : ℕ}
    (α : Spacetime → Spacetime [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    extDerivMat α p = extDeriv α p := rfl

/-- Chern–Simons 3-form
$\mathrm{CS}(A) = \mathrm{Tr}(A \wedge dA + \frac{2}{3} A \wedge A \wedge A)$
for a $\mathfrak{gl}_N(\mathbb{C})$-valued 1-form $A$ on `Spacetime`. -/
def chernSimons3Form {N : ℕ}
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    Spacetime [⋀^Fin 3]→L[ℝ] ℂ :=
  traceForm (matWedge (A p) (extDeriv A p) +
    ((2 : ℂ) / 3) • matWedge (matWedge (A p) (A p)) (A p))

/-- Definitional unfolding of `chernSimons3Form`. -/
theorem chernSimons3Form_def {N : ℕ}
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    chernSimons3Form A p = traceForm (matWedge (A p) (extDeriv A p) +
      ((2 : ℂ) / 3) • matWedge (matWedge (A p) (A p)) (A p)) := rfl

/-- Unregularised 4d Chern–Simons Lagrangian 4-form
$L_{\mathrm{CS}} = \frac{i}{4\pi} dz \wedge \mathrm{CS}(A)$. -/
def unregChernSimons4Form {N : ℕ}
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    Spacetime [⋀^Fin 4]→L[ℝ] ℂ :=
  (Complex.I / (4 * Real.pi)) • complexWedge dzForm (chernSimons3Form A p)

/-- Definitional unfolding of `unregChernSimons4Form`. -/
theorem unregChernSimons4Form_def {N : ℕ}
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    unregChernSimons4Form A p =
      (Complex.I / (4 * Real.pi)) • complexWedge dzForm (chernSimons3Form A p) := rfl

/-- Curvature 2-form $F(A) = dA + A \wedge A$ of a $\mathfrak{gl}_N(\mathbb{C})$-valued 1-form $A$.
-/
def matCurvature {N : ℕ}
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    Spacetime [⋀^Fin 2]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  extDerivMat A p + matWedge (A p) (A p)

/-- Definitional unfolding of `matCurvature`. -/
theorem matCurvature_def {N : ℕ}
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    matCurvature A p = extDerivMat A p + matWedge (A p) (A p) := rfl

/-- Regularity ($C^n$) of a $\mathfrak{gl}_N(\mathbb{C})$-valued $k$-form on `Spacetime`. -/
abbrev MatFormContDiff {N k : ℕ} (n : WithTop ℕ∞)
    (A : Spacetime → Spacetime [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ContDiff ℝ n A

private lemma contDiff_matWedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N k l : ℕ} {n : WithTop ℕ∞}
    {α : E → E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {β : E → E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (hα : ContDiff ℝ n α) (hβ : ContDiff ℝ n β) :
    ContDiff ℝ n (fun y ↦ matWedge (α y) (β y)) :=
  contDiff_const.pairedWedge hα hβ

private lemma contDiff_complexWedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k l : ℕ} {n : WithTop ℕ∞}
    {ω : E → E [⋀^Fin k]→L[ℝ] ℂ} {η : E → E [⋀^Fin l]→L[ℝ] ℂ}
    (hω : ContDiff ℝ n ω) (hη : ContDiff ℝ n η) :
    ContDiff ℝ n (fun y ↦ complexWedge (ω y) (η y)) :=
  contDiff_const.pairedWedge hω hη

private lemma contDiff_traceForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N k : ℕ} {n : WithTop ℕ∞}
    {α : E → E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (hα : ContDiff ℝ n α) :
    ContDiff ℝ n (fun y ↦ traceForm (α y)) :=
  (postcompAltCLM (traceCLM N)).contDiff.comp hα

private lemma contDiff_extDeriv_mat {N k : ℕ}
    {α : Spacetime → Spacetime [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (hα : MatFormContDiff 2 α) :
    MatFormContDiff 1 (extDerivMat α) :=
  TauCeti.contDiff_extDeriv hα le_rfl

private def matrixEntryRCLM {N : ℕ} (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun c A ↦ by simp [Complex.real_smul] }
    1 fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_norm A

private lemma extDeriv_extDeriv_mat {N k : ℕ}
    {α : Spacetime → Spacetime [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (hα : MatFormContDiff 2 α) (p : Spacetime) : extDerivMat (extDerivMat α) p = 0 := by
  ext v i j
  let α_ij : Spacetime → Spacetime [⋀^Fin k]→L[ℝ] ℂ :=
    fun q ↦ (matrixEntryRCLM i j).compContinuousAlternatingMap (α q)
  have hα_ij : ContDiff ℝ 2 α_ij :=
    (postcompAltCLM (matrixEntryRCLM i j)).contDiff.comp hα
  have hα1 : Differentiable ℝ α := (hα.of_le one_le_two).differentiable one_ne_zero
  have hd1 : Differentiable ℝ (extDerivMat α) :=
    (contDiff_extDeriv_mat hα).differentiable one_ne_zero
  have h0 := congrFun (extDeriv_extDeriv hα_ij (by simp)) p
  have hcomm1 : extDeriv α_ij =
      fun q ↦ (matrixEntryRCLM i j).compContinuousAlternatingMap (extDerivMat α q) :=
    funext fun q ↦ (matrixEntryRCLM i j).extDeriv_compContinuousAlternatingMap (hα1 q)
  have hcomm2 :
      extDeriv (fun q ↦ (matrixEntryRCLM i j).compContinuousAlternatingMap (extDerivMat α q)) p =
        (matrixEntryRCLM i j).compContinuousAlternatingMap (extDerivMat (extDerivMat α) p) :=
    (matrixEntryRCLM i j).extDeriv_compContinuousAlternatingMap (hd1 p)
  rw [hcomm1, hcomm2] at h0
  exact congrFun (congrArg DFunLike.coe h0) v

private lemma MatFormContDiff.of_le {N k : ℕ} {m n : WithTop ℕ∞}
    {A : Spacetime → Spacetime [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (hA : MatFormContDiff n A) (hmn : m ≤ n) : MatFormContDiff m A :=
  ContDiff.of_le hA hmn

private lemma MatFormContDiff.differentiableAt {N k : ℕ}
    {A : Spacetime → Spacetime [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (hA : MatFormContDiff 1 A) (p : Spacetime) :
    DifferentiableAt ℝ A p :=
  (hA.differentiable one_ne_zero) p

private lemma MatFormContDiff.wedge {N k l : ℕ} {n : WithTop ℕ∞}
    {α : Spacetime → Spacetime [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {β : Spacetime → Spacetime [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (hα : MatFormContDiff n α) (hβ : MatFormContDiff n β) :
    MatFormContDiff n (fun y ↦ matWedge (α y) (β y)) :=
  contDiff_matWedge hα hβ

private lemma MatFormContDiff.add {N k : ℕ} {n : WithTop ℕ∞}
    {α β : Spacetime → Spacetime [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (hα : MatFormContDiff n α) (hβ : MatFormContDiff n β) :
    MatFormContDiff n (fun y ↦ α y + β y) :=
  ContDiff.add hα hβ

private lemma MatFormContDiff.const_smul {N k : ℕ} {n : WithTop ℕ∞} (c : ℂ)
    {α : Spacetime → Spacetime [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (hα : MatFormContDiff n α) :
    MatFormContDiff n (fun y ↦ c • α y) :=
  (postcompAltCLM ((ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ)).contDiff.comp hα

private lemma extDeriv_add_mat {N k : ℕ}
    {α β : Spacetime → Spacetime [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {p : Spacetime} (hα : DifferentiableAt ℝ α p) (hβ : DifferentiableAt ℝ β p) :
    extDeriv (fun q ↦ α q + β q) p = extDeriv α p + extDeriv β p :=
  extDeriv_add hα hβ

private lemma extDeriv_smul_mat {N k : ℕ} (c : ℂ)
    (α : Spacetime → Spacetime [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    extDeriv (fun q ↦ c • α q) p = c • extDeriv α p :=
  TauCeti.extDeriv_smul_field c α (x := p)

/-- Exterior derivative of the Chern–Simons 3-form equals $\mathrm{Tr}(F(A) \wedge F(A))$:
$d\,\mathrm{CS}(A) = \mathrm{Tr}(F(A) \wedge F(A))$. -/
theorem extDeriv_chernSimons3Form {N : ℕ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (hA : MatFormContDiff 2 A) (p : Spacetime) :
    extDeriv (chernSimons3Form A) p =
      traceForm (matWedge (matCurvature A p) (matCurvature A p)) := by
  have hA1 : MatFormContDiff 1 A := MatFormContDiff.of_le hA one_le_two
  have hdA1 : MatFormContDiff 1 (extDerivMat A) := contDiff_extDeriv_mat hA
  have hAdiff := MatFormContDiff.differentiableAt hA1 p
  have hdAdiff := MatFormContDiff.differentiableAt hdA1 p
  have hAA : MatFormContDiff 1 (fun q ↦ matWedge (A q) (A q)) := MatFormContDiff.wedge hA1 hA1
  have hAAdiff := MatFormContDiff.differentiableAt hAA p
  have hd2A : extDerivMat (extDerivMat A) p = 0 := extDeriv_extDeriv_mat hA p
  have ht1_cd := MatFormContDiff.wedge hA1 hdA1
  have ht2_cd :
      MatFormContDiff 1 (fun q ↦ ((2 : ℂ) / 3) • matWedge (matWedge (A q) (A q)) (A q)) :=
    MatFormContDiff.const_smul ((2 : ℂ) / 3) (MatFormContDiff.wedge hAA hA1)
  have ht1diff := MatFormContDiff.differentiableAt ht1_cd p
  have ht2diff := MatFormContDiff.differentiableAt ht2_cd p
  have hsumdiff := MatFormContDiff.differentiableAt (MatFormContDiff.add ht1_cd ht2_cd) p
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  change extDeriv (fun q ↦ traceForm (matWedge (A q) (extDerivMat A q) +
    ((2 : ℂ) / 3) • matWedge (matWedge (A q) (A q)) (A q))) p v = _
  rw [extDeriv_traceForm hsumdiff, extDeriv_add_mat ht1diff ht2diff, extDeriv_smul_mat]
  simp only [traceForm_apply]
  change Matrix.trace ((extDeriv (fun y ↦ matWedge (A y) (extDerivMat A y)) p) v +
      ((2 : ℂ) / 3) • (extDeriv (fun q ↦ matWedge (matWedge (A q) (A q)) (A q)) p) v) =
    Matrix.trace ((matWedge (matCurvature A p) (matCurvature A p)) v)
  rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hterm1 :
      extDerivMat (fun q ↦ matWedge (A q) (extDerivMat A q)) p v =
        matWedge (extDerivMat A p) (extDerivMat A p) v := by
    change extDeriv (fun q ↦ matWedge (A q) (extDerivMat A q)) p v = _
    rw [extDeriv_matWedge hAdiff hdAdiff v]
    change matWedge (extDerivMat A p) (extDerivMat A p) _ +
      (-1 : ℝ) ^ 1 • matWedge (A p) (extDerivMat (extDerivMat A) p) _ = _
    rw [hd2A]; simp
  have hterm2 :
      traceForm (extDerivMat (fun q ↦ matWedge (matWedge (A q) (A q)) (A q)) p) v =
        (3 : ℂ) * traceForm (matWedge (matWedge (A p) (A p)) (extDerivMat A p)) v := by
    have hw := extDeriv_matWedge hAAdiff hAdiff v
    simp only [traceForm_apply, extDerivMat]
    refine (congrArg Matrix.trace hw).trans ?_
    change Matrix.trace ((matWedge (extDerivMat (fun q ↦ matWedge (A q) (A q)) p) (A p)) v +
      (-1 : ℝ) ^ 2 • (matWedge (matWedge (A p) (A p)) (extDerivMat A p)) v) = _
    rw [Matrix.trace_add, Matrix.trace_smul]
    have h1 :
        traceForm (matWedge (extDerivMat (fun q ↦ matWedge (A q) (A q)) p) (A p)) v =
          (2 : ℂ) * traceForm (matWedge (matWedge (A p) (A p)) (extDerivMat A p)) v := by
      have hdAA :
          extDerivMat (fun q ↦ matWedge (A q) (A q)) p =
            matWedge (extDerivMat A p) (A p) - matWedge (A p) (extDerivMat A p) := by
        refine ContinuousAlternatingMap.ext fun w ↦ ?_
        change extDeriv (fun q ↦ matWedge (A q) (A q)) p w = _
        rw [extDeriv_matWedge hAdiff hAdiff w]
        norm_num [sub_eq_add_neg, extDerivMat]
      rw [hdAA, matWedge_sub_left, traceForm_sub, ContinuousAlternatingMap.sub_apply]
      have ha :
          traceForm (matWedge (matWedge (extDerivMat A p) (A p)) (A p)) v =
            traceForm (matWedge (matWedge (A p) (A p)) (extDerivMat A p)) v := by
        have hassoc :
            matWedge (matWedge (extDerivMat A p) (A p)) (A p) =
              matWedge (extDerivMat A p) (matWedge (A p) (A p)) := by
          refine ContinuousAlternatingMap.ext fun w ↦ ?_
          have h := matWedge_assoc (extDerivMat A p) (A p) (A p) w
          have hw : w ∘ Fin.cast (Nat.add_assoc 2 1 1).symm = w := by ext i; rfl
          rwa [hw] at h
        rw [hassoc, traceForm_matWedge_comm]
        have hcastc : v ∘ Fin.cast (Nat.add_comm 2 2) = v := by ext i; rfl
        rw [hcastc]; norm_num
      have hb :
          traceForm (matWedge (matWedge (A p) (extDerivMat A p)) (A p)) v =
            -traceForm (matWedge (matWedge (A p) (A p)) (extDerivMat A p)) v := by
        rw [traceForm_matWedge_comm (matWedge (A p) (extDerivMat A p)) (A p) v]
        have hcastc : v ∘ Fin.cast (Nat.add_comm 1 3) = v := by ext i; rfl
        have hassoc :
            matWedge (A p) (matWedge (A p) (extDerivMat A p)) =
              matWedge (matWedge (A p) (A p)) (extDerivMat A p) := by
          refine ContinuousAlternatingMap.ext fun w ↦ ?_
          have h := (matWedge_assoc (A p) (A p) (extDerivMat A p) w).symm
          have hw : w ∘ Fin.cast (Nat.add_assoc 1 1 2).symm = w := by ext i; rfl
          rwa [hw] at h
        rw [hcastc, hassoc]; norm_num
      rw [ha, hb]; ring
    simp only [traceForm_apply] at h1
    rw [h1]; norm_num [extDerivMat]; ring
  have h1' : Matrix.trace ((extDeriv (fun y ↦ matWedge (A y) (extDerivMat A y)) p) v) =
      Matrix.trace ((matWedge (extDerivMat A p) (extDerivMat A p)) v) :=
    congrArg Matrix.trace hterm1
  have hterm2' :
      ((extDeriv (fun q ↦ matWedge (matWedge (A q) (A q)) (A q)) p) v).trace =
        (3 : ℂ) * ((matWedge (matWedge (A p) (A p)) (extDerivMat A p)) v).trace :=
    hterm2
  rw [h1', hterm2']
  have hquad0 : ((matWedge (matWedge (A p) (A p)) (matWedge (A p) (A p))) v).trace = 0 := by
    have hassoc4 :
        matWedge (matWedge (A p) (A p)) (matWedge (A p) (A p)) v =
          matWedge (matWedge (matWedge (A p) (A p)) (A p)) (A p)
            (v ∘ Fin.cast (Nat.add_assoc (1 + 1) 1 1)) :=
      (matWedge_assoc (matWedge (A p) (A p)) (A p) (A p)
        (v ∘ Fin.cast (Nat.add_assoc (1 + 1) 1 1))).symm
    rw [hassoc4]
    exact congrFun (congrArg DFunLike.coe (traceForm_matWedge_quad_eq_zero (A p))) _
  have hRHS :
      ((matWedge (matCurvature A p) (matCurvature A p)) v).trace =
        ((matWedge (extDerivMat A p) (extDerivMat A p)) v).trace +
          (2 : ℂ) * ((matWedge (matWedge (A p) (A p)) (extDerivMat A p)) v).trace := by
    rw [matCurvature_def, matWedge_add_left, matWedge_add_right, matWedge_add_right]
    simp only [ContinuousAlternatingMap.add_apply, Matrix.trace_add, hquad0]
    have hcomm22 :
        ((matWedge (extDerivMat A p) (matWedge (A p) (A p))) v).trace =
          ((matWedge (matWedge (A p) (A p)) (extDerivMat A p)) v).trace := by
      have hc := traceForm_matWedge_comm (extDerivMat A p) (matWedge (A p) (A p)) v
      have hcastc : v ∘ Fin.cast (Nat.add_comm 2 2) = v := by ext i; rfl
      rw [hcastc] at hc; norm_num at hc; exact hc
    rw [hcomm22]; ring
  rw [hRHS]; ring

/-- Bianchi identity $dF(A) = F(A) \wedge A - A \wedge F(A)$ for the curvature 2-form $F(A)$. -/
theorem bianchi_matCurvature {N : ℕ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (hA : MatFormContDiff 2 A) (p : Spacetime) :
    extDeriv (matCurvature A) p =
      matWedge (matCurvature A p) (A p) - matWedge (A p) (matCurvature A p) := by
  have hA1 : MatFormContDiff 1 A := MatFormContDiff.of_le hA one_le_two
  have hdA1 : MatFormContDiff 1 (extDerivMat A) := contDiff_extDeriv_mat hA
  have hAdiff := MatFormContDiff.differentiableAt hA1 p
  have hdAdiff := MatFormContDiff.differentiableAt hdA1 p
  have hAA : MatFormContDiff 1 (fun q ↦ matWedge (A q) (A q)) := MatFormContDiff.wedge hA1 hA1
  have hAAdiff := MatFormContDiff.differentiableAt hAA p
  have hd2A : extDerivMat (extDerivMat A) p = 0 := extDeriv_extDeriv_mat hA p
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  change extDeriv (fun q ↦ extDerivMat A q + matWedge (A q) (A q)) p v = _
  rw [extDeriv_add_mat hdAdiff hAAdiff]
  change extDerivMat (extDerivMat A) p v + extDeriv (fun q ↦ matWedge (A q) (A q)) p v = _
  rw [hd2A, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, zero_add,
    extDeriv_matWedge hAdiff hAdiff v]
  change (matWedge (extDerivMat A p) (A p)) v +
    (-1 : ℝ) ^ 1 • (matWedge (A p) (extDerivMat A p)) v = _
  simp only [matCurvature_def, matWedge_add_left, matWedge_add_right]
  change (matWedge (extDerivMat A p) (A p)) v +
    (-1 : ℝ) ^ 1 • (matWedge (A p) (extDerivMat A p)) v =
    matWedge (extDerivMat A p) (A p) v + matWedge (matWedge (A p) (A p)) (A p) v -
      (matWedge (A p) (extDerivMat A p) v + matWedge (A p) (matWedge (A p) (A p)) v)
  have hassoc :
      matWedge (matWedge (A p) (A p)) (A p) v = matWedge (A p) (matWedge (A p) (A p)) v := by
    have h := matWedge_assoc (A p) (A p) (A p) v
    have hw : v ∘ Fin.cast (Nat.add_assoc 1 1 1).symm = v := by ext i; rfl
    rwa [hw] at h
  rw [hassoc]; norm_num [sub_eq_add_neg, extDerivMat]

/-- Decomposition of the unregularised 4d Chern–Simons Lagrangian into an exact boundary 4-form
minus the regularised bulk integrand:
$L_{\mathrm{CS}} = \frac{i}{4\pi} d(z\,\mathrm{CS}(A)) - \frac{i}{4\pi} z\,\mathrm{Tr}(F(A) \wedge
F(A))$. -/
theorem unregChernSimons4Form_eq_sub {N : ℕ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (hA : MatFormContDiff 2 A) (p : Spacetime) :
    unregChernSimons4Form A p =
      (Complex.I / (4 * Real.pi)) •
          extDeriv (fun q ↦ zOf q • chernSimons3Form A q) p -
        (Complex.I / (4 * Real.pi)) •
          (zOf p • traceForm (matWedge (matCurvature A p) (matCurvature A p))) := by
  have hA1 : MatFormContDiff 1 A := MatFormContDiff.of_le hA one_le_two
  have hdA1 : MatFormContDiff 1 (extDerivMat A) := contDiff_extDeriv_mat hA
  have hterm3 :
      MatFormContDiff 1 (fun q ↦ ((2 : ℂ) / 3) • matWedge (matWedge (A q) (A q)) (A q)) :=
    MatFormContDiff.const_smul ((2 : ℂ) / 3)
      (MatFormContDiff.wedge (MatFormContDiff.wedge hA1 hA1) hA1)
  have hCS : ContDiff ℝ 1 (chernSimons3Form A) :=
    contDiff_traceForm (MatFormContDiff.add (MatFormContDiff.wedge hA1 hdA1) hterm3)
  have hz0 : ContDiff ℝ 1 (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0)
    (zOf q)) := by
    have heq : zOf = (zOfCLM : Spacetime → ℂ) := funext fun q ↦ (zOfCLM_apply q).symm
    rw [heq]; exact (constOfIsEmptyCLM Spacetime ℂ).contDiff.comp zOfCLM.contDiff
  have hprod : (fun q ↦ zOf q • chernSimons3Form A q) = fun q ↦ complexWedge
      (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (zOf q)) (chernSimons3Form A q)
        := by
    ext q v; rw [complexWedge_def, ContinuousAlternatingMap.pairedWedge_apply_zero_left]; simp
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hd := extDeriv_complexWedge ((hz0.differentiable one_ne_zero) p) ((hCS.differentiable
    one_ne_zero) p) (v ∘ Fin.cast (show 0 + 3 + 1 = 4 by omega))
  have hcast0 : v ∘ Fin.cast (show 0 + 3 + 1 = 4 by omega) = v := rfl
  rw [hcast0, extDeriv_zOf_zeroForm] at hd
  simp only [pow_zero, one_smul, complexWedge_def,
    ContinuousAlternatingMap.pairedWedge_apply_zero_left,
    ContinuousAlternatingMap.constOfIsEmpty_apply, complexMulCLM_apply, extDeriv_chernSimons3Form
      hA p] at hd
  have hcast_eq (h : 4 = 4) : v ∘ Fin.cast h = v := rfl
  simp only [hcast_eq] at hd
  rw [unregChernSimons4Form_def, hprod]
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    complexWedge_def, smul_eq_mul]
  rw [hd, mul_add, add_sub_cancel_right]

/-- Regularised 4d Chern–Simons 4-form $L_{\mathrm{reg}}(A) = -\frac{i}{4\pi} z\,\mathrm{Tr}(F(A)
  \wedge F(A))$. -/
def regChernSimons4Form {N : ℕ}
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    Spacetime [⋀^Fin 4]→L[ℝ] ℂ :=
  -(Complex.I / (4 * Real.pi)) • (zOf p • traceForm (matWedge (matCurvature A p) (matCurvature A
    p)))

/-- Definitional unfolding of `regChernSimons4Form`. -/
theorem regChernSimons4Form_def {N : ℕ}
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    regChernSimons4Form A p =
      -(Complex.I / (4 * Real.pi)) • (zOf p • traceForm (matWedge (matCurvature A p) (matCurvature
        A p))) := rfl

/-- Regularised 4d Chern–Simons action $S_{4d}(A) = -\frac{i}{4\pi} \int_X z\,\mathrm{Tr}(F(A)
  \wedge F(A))$. -/
def regChernSimonsAction {N : ℕ}
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∫ p : Spacetime, regChernSimons4Form A p spacetimeBasis

/-- Definitional unfolding of `regChernSimonsAction`. -/
theorem regChernSimonsAction_def {N : ℕ}
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    regChernSimonsAction A = ∫ p : Spacetime, regChernSimons4Form A p spacetimeBasis := rfl

/-- Integral of the exterior derivative of a compactly supported $C^1$ complex-valued 3-form on
`Spacetime` vanishes. -/
theorem integral_extDeriv_spacetime_eq_zero
    {ω : Spacetime → Spacetime [⋀^Fin 3]→L[ℝ] ℂ}
    (hω : ContDiff ℝ 1 ω) (hc : HasCompactSupport ω) :
    Integrable (fun p ↦ extDeriv ω p spacetimeBasis) ∧
      (∫ p : Spacetime, extDeriv ω p spacetimeBasis) = 0 := by
  let ωRe : Spacetime → Spacetime [⋀^Fin 3]→L[ℝ] ℝ := fun p ↦
    Complex.reCLM.compContinuousAlternatingMap (ω p)
  let ωIm : Spacetime → Spacetime [⋀^Fin 3]→L[ℝ] ℝ := fun p ↦
    Complex.imCLM.compContinuousAlternatingMap (ω p)
  have hReCD : ContDiff ℝ 1 ωRe := (postcompAltCLM Complex.reCLM).contDiff.comp hω
  have hImCD : ContDiff ℝ 1 ωIm := (postcompAltCLM Complex.imCLM).contDiff.comp hω
  have hReCS : HasCompactSupport ωRe := hc.comp_left (postcompAltCLM Complex.reCLM).map_zero
  have hImCS : HasCompactSupport ωIm := hc.comp_left (postcompAltCLM Complex.imCLM).map_zero
  have hrRe := spacetimeBasis.integral_extDeriv_eq_zero hReCD hReCS
  have hrIm := spacetimeBasis.integral_extDeriv_eq_zero hImCD hImCS
  have hhaar : spacetimeBasis.addHaar = (volume : Measure Spacetime) :=
    Module.Basis.addHaar_basisFun (Fin 4)
  rw [hhaar] at hrRe hrIm
  have hdRe (p : Spacetime) (hωp : DifferentiableAt ℝ ω p) :
      extDeriv ωRe p spacetimeBasis = (extDeriv ω p spacetimeBasis).re :=
    DFunLike.congr_fun (Complex.reCLM.extDeriv_compContinuousAlternatingMap hωp) (⇑spacetimeBasis)
  have hdIm (p : Spacetime) (hωp : DifferentiableAt ℝ ω p) :
      extDeriv ωIm p spacetimeBasis = (extDeriv ω p spacetimeBasis).im :=
    DFunLike.congr_fun (Complex.imCLM.extDeriv_compContinuousAlternatingMap hωp) (⇑spacetimeBasis)
  have hdiff : ∀ p : Spacetime, DifferentiableAt ℝ ω p := hω.differentiable one_ne_zero
  have hintRe : Integrable (fun p ↦ (extDeriv ω p spacetimeBasis).re) :=
    hrRe.1.congr (Filter.Eventually.of_forall fun p ↦ hdRe p (hdiff p))
  have hintIm : Integrable (fun p ↦ (extDeriv ω p spacetimeBasis).im) :=
    hrIm.1.congr (Filter.Eventually.of_forall fun p ↦ hdIm p (hdiff p))
  refine ⟨(hintRe.ofReal.add (hintIm.ofReal.mul_const Complex.I)).congr
    (Filter.Eventually.of_forall fun p ↦ Complex.re_add_im _), ?_⟩
  apply Complex.ext
  · have hre := integral_re (hintRe.ofReal.add (hintIm.ofReal.mul_const Complex.I) |>.congr
      (Filter.Eventually.of_forall fun p ↦ Complex.re_add_im _))
    simp only [RCLike.re_to_complex, ← hdRe _ (hdiff _)] at hre
    rw [← hre, Complex.zero_re]; exact hrRe.2
  · have him := integral_im (hintRe.ofReal.add (hintIm.ofReal.mul_const Complex.I) |>.congr
      (Filter.Eventually.of_forall fun p ↦ Complex.re_add_im _))
    simp only [RCLike.im_to_complex, ← hdIm _ (hdiff _)] at him
    rw [← him, Complex.zero_im]; exact hrIm.2

/-- Matrix-valued 1-form $\chi\,dz$ representing a shift along $dz$. -/
def chiDzForm {N : ℕ} (χ : Spacetime → Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  scalarMatWedge dzForm (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ p))

/-- Definitional unfolding of `chiDzForm`. -/
theorem chiDzForm_def {N : ℕ} (χ : Spacetime → Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    chiDzForm χ p =
      scalarMatWedge dzForm (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ p)) :=
  rfl

@[simp, grind =]
theorem chiDzForm_apply {N : ℕ} (χ : Spacetime → Matrix (Fin N) (Fin N) ℂ) (p : Spacetime)
    (v : Fin 1 → Spacetime) :
    chiDzForm χ p v = dzForm v • χ p := by
  rw [chiDzForm_def, scalarMatWedge,
    ContinuousAlternatingMap.pairedWedge_apply_zero_right
      (scalarMatMulCLM N) (scalarMatMulCLM N).continuous₂ dzForm
      (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ p)) v]
  simp [dzForm_def, add_smul, mul_smul]

/-- Continuous $\mathbb{R}$-linear right matrix multiplication $A \mapsto A B$. -/
def rightMulMatCLM {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  (LinearMap.mulRight ℝ B).mkContinuous ((N : ℝ) * ‖B‖) fun A ↦ by
    rw [Matrix.norm_le_iff (by positivity)]
    intro i j
    simp only [LinearMap.mulRight_apply, Matrix.mul_apply]
    calc
      ‖∑ k : Fin N, A i k * B k j‖ ≤ ∑ k : Fin N, ‖A i k * B k j‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin N, ‖A‖ * ‖B‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (Matrix.norm_apply_le_norm A)
            (Matrix.norm_apply_le_norm B) (norm_nonneg _) (norm_nonneg _)
      _ = (N : ℝ) * ‖B‖ * ‖A‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

@[simp, grind =]
theorem rightMulMatCLM_apply {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    rightMulMatCLM B A = A * B := rfl

/-- Covariant exterior derivative $d\chi + [A, \chi]$ of a matrix-valued 0-form $\chi$. -/
def covDerivZeroForm {N : ℕ}
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (χ : Spacetime → Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  let dχ : Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    extDerivMat (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ q)) p
  let aχ : Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    (rightMulMatCLM (χ p)).compContinuousAlternatingMap (A p)
  let χa : Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    (matMulCLM N (χ p)).compContinuousAlternatingMap (A p)
  dχ + aχ - χa

@[simp, grind =]
theorem covDerivZeroForm_apply {N : ℕ}
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (χ : Spacetime → Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) (v : Fin 1 → Spacetime) :
    covDerivZeroForm A χ p v =
      fderiv ℝ χ p (v 0) + (A p v * χ p - χ p * A p v) := by
  rw [covDerivZeroForm, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply]
  change extDeriv (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ q)) p v +
    _ - _ = _
  rw [extDeriv_constOfIsEmpty]
  simp only [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    rightMulMatCLM_apply, matMulCLM_apply]
  exact add_sub_assoc _ _ _

private lemma contDiff_matCurvature {N : ℕ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (hA : MatFormContDiff 2 A) :
    MatFormContDiff 1 (matCurvature A) :=
  MatFormContDiff.add (contDiff_extDeriv_mat hA)
    (MatFormContDiff.wedge (MatFormContDiff.of_le hA one_le_two)
      (MatFormContDiff.of_le hA one_le_two))

private lemma contDiff_constOfIsEmpty_mat {N : ℕ} {χ : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    (hχ1 : ContDiff ℝ 1 χ) :
    MatFormContDiff 1
      (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ q)) :=
  ((constOfIsEmptyCLM Spacetime (Matrix (Fin N) (Fin N) ℂ)).contDiff.comp hχ1 :
    ContDiff ℝ 1 _)

private lemma matWedge_apply_one_one {N : ℕ}
    (α β : Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (u₀ u₁ : Spacetime) :
    matWedge α β ![u₀, u₁] = α ![u₀] * β ![u₁] - α ![u₁] * β ![u₀] := by
  rw [matWedge_def, ContinuousAlternatingMap.pairedWedge_apply (matMulCLM N)
    (matMulCLM N).continuous₂ α β ![u₀, u₁]]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  simp only [Nat.factorial_one, mul_one, Nat.cast_one, inv_one, one_smul, map_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.neg_smul, Equiv.Perm.coe_one,
    id_eq, matMulCLM_apply]
  have h1 : (fun i : Fin 1 ↦ ![u₀, u₁] (Fin.castAdd 1 i)) = ![u₀] := by ext i; fin_cases i; rfl
  have h2 : (fun j : Fin 1 ↦ ![u₀, u₁] (Fin.natAdd 1 j)) = ![u₁] := by ext j; fin_cases j; rfl
  have h3 : (fun i : Fin 1 ↦ ![u₀, u₁] ((Equiv.swap 0 1) (Fin.castAdd 1 i))) = ![u₁] := by
    ext i; fin_cases i; rfl
  have h4 : (fun j : Fin 1 ↦ ![u₀, u₁] ((Equiv.swap 0 1) (Fin.natAdd 1 j))) = ![u₀] := by
    ext j; fin_cases j; rfl
  rw [h1, h2, h3, h4, sub_eq_add_neg]

/-- Curvature transformation $F(A + \chi\,dz) = F(A) + (d\chi + [A, \chi]) \wedge dz$ under the
shift $A \mapsto A + \chi\,dz$. -/
theorem matCurvature_add_dz {N : ℕ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {χ : Spacetime → Matrix (Fin N) (Fin N) ℂ} {p : Spacetime}
    (hA : DifferentiableAt ℝ A p) (hχ : DifferentiableAt ℝ χ p) :
    matCurvature (A + chiDzForm χ) p =
      matCurvature A p + matScalarWedge (covDerivZeroForm A χ p) dzForm := by
  have hχ0 : DifferentiableAt ℝ
      (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ q)) p :=
    (constOfIsEmptyCLM Spacetime (Matrix (Fin N) (Fin N) ℂ)).differentiableAt.comp p hχ
  have hchiDz : DifferentiableAt ℝ (chiDzForm χ) p :=
    DifferentiableAt.pairedWedge (differentiableAt_const (c := scalarMatMulCLM N))
      (differentiableAt_const (c := dzForm)) hχ0
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  change extDeriv (fun q ↦ A q + chiDzForm χ q) p v +
    matWedge (A p + chiDzForm χ p) (A p + chiDzForm χ p) v = _
  rw [extDeriv_add_mat hA hchiDz, ContinuousAlternatingMap.add_apply]
  have hdchi :
      extDeriv (chiDzForm χ) p v =
        matScalarWedge
          (extDerivMat
            (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ q)) p)
          dzForm v := by
    have h1 := extDeriv_scalarMatWedge (differentiableAt_const dzForm) hχ0 v
    have hdz0 : extDeriv (fun _ : Spacetime ↦ dzForm) p = 0 := by
      ext u; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rw [hdz0] at h1
    have hcast1 : v ∘ Fin.cast (show 1 + (0 + 1) = 1 + 0 + 1 by omega) = v := by ext k; rfl
    rw [hcast1] at h1
    have hcomm := scalarMatWedge_comm dzForm
      (extDeriv (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ q)) p) v
    have hcastc : v ∘ Fin.cast (Nat.add_comm 1 1) = v := by ext k; rfl
    rw [hcastc] at hcomm; norm_num at hcomm
    rw [scalarMatWedge_def, ContinuousAlternatingMap.pairedWedge_apply (scalarMatMulCLM N)
      (scalarMatMulCLM N).continuous₂] at h1
    simp only [scalarMatMulCLM_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      zero_smul, Finset.sum_const_zero, smul_zero, zero_add, pow_one, neg_one_smul] at h1
    have hcomm' :
        -(scalarMatWedge dzForm
          (extDeriv (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ q)) p))
          v =
          matScalarWedge
            (extDeriv (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ q)) p)
            dzForm v := by
      rw [hcomm, neg_neg]
    exact h1.trans hcomm'
  have hquad :
      (matWedge (A p + chiDzForm χ p) (A p + chiDzForm χ p)) v =
        matWedge (A p) (A p) v +
          matScalarWedge
            ((rightMulMatCLM (χ p)).compContinuousAlternatingMap (A p) -
              (matMulCLM N (χ p)).compContinuousAlternatingMap (A p))
            dzForm v := by
    rw [matWedge_add_left, matWedge_add_right, matWedge_add_right]
    simp only [ContinuousAlternatingMap.add_apply]
    have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv]
    simp only [matWedge_apply_one_one, matScalarWedge_apply_one_one,
      ContinuousAlternatingMap.sub_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
      Function.comp_apply, rightMulMatCLM_apply, matMulCLM_apply, chiDzForm_apply,
      Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul]
    rw [mul_comm (dzForm ![v 1]) (dzForm ![v 0])]
    abel
  change extDerivMat A p v + extDeriv (chiDzForm χ) p v +
    (matWedge (A p + chiDzForm χ p) (A p + chiDzForm χ p)) v = _
  rw [hdchi, hquad]
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  simp only [matCurvature_def, covDerivZeroForm, matScalarWedge_apply_one_one,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply, smul_add, smul_sub]
  abel

/-- Pointwise change of $z\,\mathrm{Tr}(F(A) \wedge F(A))$ under $A \mapsto A + \chi\,dz$ is an
exact 4-form:
$z\,\mathrm{Tr}(F(A+\chi\,dz) \wedge F(A+\chi\,dz)) = z\,\mathrm{Tr}(F(A) \wedge F(A)) +
2\,d(z\,dz \wedge \mathrm{Tr}(F(A)\chi))$. -/
theorem trace_matCurvature_sq_add_dz {N : ℕ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {χ : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    (hA : MatFormContDiff 2 A) (hχ : ContDiff ℝ 2 χ) (p : Spacetime) :
    zOf p • traceForm
        (matWedge (matCurvature (A + chiDzForm χ) p) (matCurvature (A + chiDzForm χ) p)) =
      zOf p • traceForm (matWedge (matCurvature A p) (matCurvature A p)) +
        (2 : ℂ) • extDeriv (fun q ↦ zOf q • complexWedge dzForm
          (traceForm (matWedge (matCurvature A q)
            (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ q))))) p := by
  have hA1 : MatFormContDiff 1 A := MatFormContDiff.of_le hA one_le_two
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le one_le_two
  have hF1 : MatFormContDiff 1 (matCurvature A) := contDiff_matCurvature hA
  have hχ0 := contDiff_constOfIsEmpty_mat hχ1
  have hAdiff : DifferentiableAt ℝ A p := MatFormContDiff.differentiableAt hA1 p
  have hχdiff : DifferentiableAt ℝ χ p := (hχ1.differentiable one_ne_zero) p
  have hFdiff : DifferentiableAt ℝ (matCurvature A) p := MatFormContDiff.differentiableAt hF1 p
  have hχ0diff : DifferentiableAt ℝ
      (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ q)) p :=
    MatFormContDiff.differentiableAt hχ0 p
  have hFchi1 : ContDiff ℝ 1 (fun q ↦ traceForm (matWedge (matCurvature A q)
      (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ q)))) :=
    contDiff_traceForm (MatFormContDiff.wedge hF1 hχ0)
  have hz0 : ContDiff ℝ 1
      (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (zOf q)) := by
    have heq : zOf = (zOfCLM : Spacetime → ℂ) := funext fun q ↦ (zOfCLM_apply q).symm
    rw [heq]; exact (constOfIsEmptyCLM Spacetime ℂ).contDiff.comp zOfCLM.contDiff
  have hCurv := matCurvature_add_dz hAdiff hχdiff
  let Dχ := covDerivZeroForm A χ p
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hcross :
      traceForm (matWedge (matCurvature (A + chiDzForm χ) p)
        (matCurvature (A + chiDzForm χ) p)) v =
      traceForm (matWedge (matCurvature A p) (matCurvature A p)) v +
        (2 : ℂ) * traceForm (matWedge (matCurvature A p) (matScalarWedge Dχ dzForm)) v := by
    rw [hCurv, matWedge_add_left, matWedge_add_right, matWedge_add_right,
      traceForm_add, traceForm_add, traceForm_add]
    simp only [ContinuousAlternatingMap.add_apply]
    have hcomm :
        traceForm (matWedge (matScalarWedge Dχ dzForm) (matCurvature A p)) v =
          traceForm (matWedge (matCurvature A p) (matScalarWedge Dχ dzForm)) v := by
      rw [traceForm_matWedge_comm]
      have hcast : v ∘ Fin.cast (Nat.add_comm 2 2) = v := by ext i; rfl
      rw [hcast]; norm_num
    have hzero :
        traceForm (matWedge (matScalarWedge Dχ dzForm) (matScalarWedge Dχ dzForm)) v = 0 := by
      let M (u₀ u₁ : Spacetime) : Matrix (Fin N) (Fin N) ℂ :=
        dzForm ![u₁] • Dχ ![u₀] - dzForm ![u₀] • Dχ ![u₁]
      have hM (u₀ u₁ : Spacetime) : matScalarWedge Dχ dzForm ![u₀, u₁] = M u₀ u₁ :=
        matScalarWedge_apply_one_one Dχ dzForm u₀ u₁
      have hskew_sum {i j : Fin (2 + 2)} (hij : i ≠ j) (g : Equiv.Perm (Fin (2 + 2)) → ℂ)
          (hg : ∀ σ, g (σ * Equiv.swap i j) = g σ) :
          (∑ σ : Equiv.Perm (Fin (2 + 2)),
            (Equiv.Perm.sign σ : ℂ) * dzForm ![v (σ i)] * dzForm ![v (σ j)] * g σ) = 0 := by
        have h1 : (∑ σ : Equiv.Perm (Fin (2 + 2)),
            (Equiv.Perm.sign σ : ℂ) * dzForm ![v (σ i)] * dzForm ![v (σ j)] * g σ) =
            -(∑ σ : Equiv.Perm (Fin (2 + 2)),
              (Equiv.Perm.sign σ : ℂ) * dzForm ![v (σ i)] * dzForm ![v (σ j)] * g σ) := by
          conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j))]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_right, map_mul, Equiv.Perm.sign_swap hij, mul_neg_one, Units.val_neg,
            Int.cast_neg, hg σ]
          ring
        have h2 : (∑ σ : Equiv.Perm (Fin (2 + 2)),
            (Equiv.Perm.sign σ : ℂ) * dzForm ![v (σ i)] * dzForm ![v (σ j)] * g σ) +
            (∑ σ : Equiv.Perm (Fin (2 + 2)),
              (Equiv.Perm.sign σ : ℂ) * dzForm ![v (σ i)] * dzForm ![v (σ j)] * g σ) = 0 := by
          nth_rw 2 [h1]; exact add_neg_cancel _
        rw [← two_smul ℂ] at h2
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
      rw [traceForm_apply, matWedge_apply, Matrix.trace_smul, Matrix.trace_sum, smul_eq_zero]
      right
      have hterm (σ : Equiv.Perm (Fin (2 + 2))) :
          Matrix.trace (Equiv.Perm.sign σ •
            matMulCLM N (matScalarWedge Dχ dzForm fun i ↦ v (σ (Fin.castAdd 2 i)))
              (matScalarWedge Dχ dzForm fun j ↦ v (σ (Fin.natAdd 2 j)))) =
          (Equiv.Perm.sign σ : ℂ) * dzForm ![v (σ (Fin.castAdd 2 1))] *
              dzForm ![v (σ (Fin.natAdd 2 1))] *
              Matrix.trace (Dχ ![v (σ (Fin.castAdd 2 0))] * Dχ ![v (σ (Fin.natAdd 2 0))]) -
            (Equiv.Perm.sign σ : ℂ) * dzForm ![v (σ (Fin.castAdd 2 1))] *
              dzForm ![v (σ (Fin.natAdd 2 0))] *
              Matrix.trace (Dχ ![v (σ (Fin.castAdd 2 0))] * Dχ ![v (σ (Fin.natAdd 2 1))]) -
            (Equiv.Perm.sign σ : ℂ) * dzForm ![v (σ (Fin.castAdd 2 0))] *
              dzForm ![v (σ (Fin.natAdd 2 1))] *
              Matrix.trace (Dχ ![v (σ (Fin.castAdd 2 1))] * Dχ ![v (σ (Fin.natAdd 2 0))]) +
            (Equiv.Perm.sign σ : ℂ) * dzForm ![v (σ (Fin.castAdd 2 0))] *
              dzForm ![v (σ (Fin.natAdd 2 0))] *
              Matrix.trace (Dχ ![v (σ (Fin.castAdd 2 1))] * Dχ ![v (σ (Fin.natAdd 2 1))]) := by
        have h1' : (fun i : Fin 2 ↦ v (σ (Fin.castAdd 2 i))) =
            ![v (σ (Fin.castAdd 2 0)), v (σ (Fin.castAdd 2 1))] := by funext i; fin_cases i <;> rfl
        have h2' : (fun j : Fin 2 ↦ v (σ (Fin.natAdd 2 j))) =
            ![v (σ (Fin.natAdd 2 0)), v (σ (Fin.natAdd 2 1))] := by funext j; fin_cases j <;> rfl
        rw [h1', h2', hM, hM]
        simp only [M, sub_apply, matMulCLM_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
          smul_smul, map_sub, Matrix.trace_sub, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ,
          Matrix.trace_smul, smul_eq_mul, ← mul_assoc]
        dsimp only [Dχ]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hskew_sum (by decide) _ (fun _ ↦ rfl), hskew_sum (by decide) _ (fun _ ↦ rfl),
        hskew_sum (by decide) _ (fun _ ↦ rfl), hskew_sum (by decide) _ (fun _ ↦ rfl)]
      ring
    rw [hcomm, hzero, add_zero]; ring
  have hexact :
      extDeriv (fun q ↦ zOf q • complexWedge dzForm
          (traceForm (matWedge (matCurvature A q)
            (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ q))))) p v =
        zOf p * traceForm (matWedge (matCurvature A p) (matScalarWedge Dχ dzForm)) v := by
    let α : Spacetime → Spacetime [⋀^Fin 2]→L[ℝ] ℂ :=
      fun q ↦ traceForm (matWedge (matCurvature A q)
        (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ q)))
    have h1 (q : Spacetime) : complexWedge
        (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (zOf q)) dzForm =
        zOf q • dzForm := by
      ext u; rw [complexWedge_def, ContinuousAlternatingMap.pairedWedge_apply_zero_left]; simp
    have hprod : (fun q ↦ zOf q • complexWedge dzForm (α q)) =
        fun q ↦ complexWedge (complexWedge
          (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (zOf q)) dzForm) (α q) := by
      ext q w
      have h2 : complexWedge (zOf q • dzForm) (α q) = zOf q • complexWedge dzForm (α q) :=
        ContinuousAlternatingMap.pairedWedge_smul_left_of_map_smul _ _
          (fun a b ↦ by simp [mul_assoc]) dzForm (α q)
      rw [h1 q, h2]
    have hzdz : DifferentiableAt ℝ (fun q ↦ complexWedge
        (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (zOf q)) dzForm) p :=
      (contDiff_complexWedge hz0 contDiff_const).differentiable one_ne_zero p
    have hαdiff : DifferentiableAt ℝ α p := (hFchi1.differentiable one_ne_zero) p
    have hdzdz : extDeriv (fun q ↦ complexWedge
        (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (zOf q)) dzForm) p = 0 := by
      ext w
      rw [extDeriv_complexWedge ((hz0.differentiable one_ne_zero) p)
        (differentiableAt_const dzForm) w, extDeriv_zOf_zeroForm]
      have hdz0 : extDeriv (fun _ : Spacetime ↦ dzForm) p = 0 := by
        ext u; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      rw [hdz0, complexWedge_self_one, complexWedge_def,
        ContinuousAlternatingMap.pairedWedge_zero_right]; simp
    rw [hprod, extDeriv_complexWedge hzdz hαdiff v, hdzdz]
    have h2p : complexWedge (zOf p • dzForm) (extDeriv α p) =
        zOf p • complexWedge dzForm (extDeriv α p) :=
      ContinuousAlternatingMap.pairedWedge_smul_left_of_map_smul _ _
        (fun a b ↦ by simp [mul_assoc]) dzForm (extDeriv α p)
    rw [h1 p, h2p, complexWedge_def, ContinuousAlternatingMap.pairedWedge_zero_left]
    simp only [zero_add, pow_one, neg_one_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hdα : extDeriv α p = traceForm (matWedge (matCurvature A p) Dχ) := by
      ext w
      have hwedge := congrArg Matrix.trace (extDeriv_matWedge hFdiff hχ0diff w)
      rw [extDeriv_traceForm (MatFormContDiff.differentiableAt (MatFormContDiff.wedge hF1 hχ0) p)]
      change Matrix.trace ((extDeriv (fun y ↦ matWedge (matCurvature A y)
        (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ y))) p) w) = _
      rw [hwedge]
      have hbianchi : extDeriv (matCurvature A) p =
          matWedge (matCurvature A p) (A p) - matWedge (A p) (matCurvature A p) := by
        ext u i j; exact congrFun (congrFun (DFunLike.congr_fun (bianchi_matCurvature hA p) u) i) j
      rw [hbianchi]
      simp only [pow_two, neg_one_mul, neg_neg, one_smul, matWedge_sub_left,
        ContinuousAlternatingMap.sub_apply, Matrix.trace_add, Matrix.trace_sub]
      have hcast_lhs (ω : Spacetime [⋀^Fin (2 + 0 + 1)]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
          ω (w ∘ Fin.cast (show 2 + 1 = 2 + 0 + 1 by omega)) = ω w :=
        congrArg ω (funext fun _ ↦ rfl)
      rw [hcast_lhs, hcast_lhs, hcast_lhs]
      have hcyc1 :
          Matrix.trace ((matWedge (matWedge (matCurvature A p) (A p))
            (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ p))) w) =
          Matrix.trace ((matWedge (matCurvature A p) (matWedge (A p)
            (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ p)))) w) := by
        have h := congrArg Matrix.trace (matWedge_assoc (matCurvature A p) (A p)
          (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ p)) w)
        have hw : w ∘ Fin.cast (Nat.add_assoc 2 1 0).symm = w := by ext i; rfl
        rwa [hw] at h
      have hcyc2 :
          Matrix.trace ((matWedge (matWedge (A p) (matCurvature A p))
            (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ p))) w) =
          Matrix.trace ((matWedge (matCurvature A p) (matWedge
            (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ p)) (A p))) w) := by
        have hstep1 := congrArg Matrix.trace (matWedge_assoc (A p) (matCurvature A p)
          (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ p)) w)
        have hw1 : w ∘ Fin.cast (Nat.add_assoc 1 2 0).symm = w := by ext i; rfl
        rw [hw1] at hstep1
        have hstep2 := traceForm_matWedge_comm (A p) (matWedge (matCurvature A p)
          (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ p))) w
        have hcastw : w ∘ Fin.cast (Nat.add_comm 2 1) = w := by ext i; rfl
        rw [hcastw] at hstep2; norm_num at hstep2
        have hstep3 := congrArg Matrix.trace (matWedge_assoc (matCurvature A p)
          (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ p)) (A p) w)
        have hw3 : w ∘ Fin.cast (Nat.add_assoc 2 0 1).symm = w := by ext i; rfl
        rw [hw3] at hstep3
        rw [hstep1]; simpa [traceForm_apply, hstep3] using hstep2
      have haχ : (rightMulMatCLM (χ p)).compContinuousAlternatingMap (A p) =
          matWedge (A p) (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ p)) := by
        refine ContinuousAlternatingMap.ext fun u ↦ ?_
        erw [matWedge_def, ContinuousAlternatingMap.pairedWedge_apply_zero_right]
        simp
      have hχa : (matMulCLM N (χ p)).compContinuousAlternatingMap (A p) =
          matWedge (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ p)) (A p) := by
        refine ContinuousAlternatingMap.ext fun u ↦ ?_
        erw [matWedge_def, ContinuousAlternatingMap.pairedWedge_apply_zero_left]
        simp
      have hrhs :
          Matrix.trace (matWedge (matCurvature A p) Dχ w) =
            Matrix.trace (matWedge (matCurvature A p)
              (extDeriv (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ q))
                p) w) +
            Matrix.trace (matWedge (matCurvature A p)
              (matWedge (A p)
                (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ p))) w) -
            Matrix.trace (matWedge (matCurvature A p)
              (matWedge
                (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ p)) (A p)) w) := by
        dsimp only [Dχ, covDerivZeroForm, extDerivMat]
        rw [haχ, hχa]
        erw [matWedge_sub_right, matWedge_add_right]
        simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
          Matrix.trace_add, Matrix.trace_sub]
        rfl
      rw [traceForm_apply, hcyc1, hcyc2, hrhs]; abel
    rw [hdα, complexWedge_def]
    have hdz_move :
        ContinuousAlternatingMap.pairedWedge complexMulCLM complexMulCLM.continuous₂
          dzForm (traceForm (matWedge (matCurvature A p) Dχ)) v =
        -traceForm (matWedge (matCurvature A p) (matScalarWedge Dχ dzForm)) v := by
      have h1 :
          ContinuousAlternatingMap.pairedWedge complexMulCLM complexMulCLM.continuous₂
            dzForm (traceForm (matWedge (matCurvature A p) Dχ)) v =
          traceForm (scalarMatWedge dzForm (matWedge (matCurvature A p) Dχ)) v := by
        symm
        exact congrFun (congrArg DFunLike.coe
          (ContinuousAlternatingMap.compContinuousAlternatingMap_pairedWedge
            (scalarMatMulCLM N) (scalarMatMulCLM N).continuous₂
            complexMulCLM complexMulCLM.continuous₂
            (ContinuousLinearMap.id ℝ ℂ) (traceCLM N) (traceCLM N)
            (fun c M ↦ by simp [Matrix.trace_smul]) dzForm (matWedge (matCurvature A p) Dχ))) v
      have h2 := scalarMatWedge_comm dzForm (matWedge (matCurvature A p) Dχ) v
      have hcast2 : v ∘ Fin.cast (Nat.add_comm 3 1) = v := by ext i; rfl
      rw [hcast2] at h2; norm_num at h2
      have h3 :
          matScalarWedge (matWedge (matCurvature A p) Dχ) dzForm v =
            matWedge (matCurvature A p) (matScalarWedge Dχ dzForm) v := by
        have h := ContinuousAlternatingMap.pairedWedge_assoc
          (matMulCLM N) (matScalarMulCLM N) (matScalarMulCLM N) (matMulCLM N)
          (matMulCLM N).continuous₂ (matScalarMulCLM N).continuous₂
          (matScalarMulCLM N).continuous₂ (matMulCLM N).continuous₂
          (fun a b c ↦ by simp) (matCurvature A p) Dχ dzForm v
        have hv : v ∘ Fin.cast (Nat.add_assoc 2 1 1).symm = v := by ext i; rfl
        rwa [hv] at h
      rw [h1, traceForm_apply, h2, Matrix.trace_neg, h3, traceForm_apply]
    have hvcast : v ∘ Fin.cast (show 0 + 1 + 2 + 1 = 2 + 2 by omega) = v := by ext i; rfl
    rw [hvcast, hdz_move]; simp
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply, smul_eq_mul]
  rw [hcross, hexact]; ring

/-- Invariance of the regularised 4d Chern–Simons action under shifts $A \mapsto A + \chi\,dz$
for any compactly supported $C^2$ matrix field $\chi : X \to \mathfrak{gl}_N(\mathbb{C})$. -/
theorem regChernSimonsAction_add_dz {N : ℕ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {χ : Spacetime → Matrix (Fin N) (Fin N) ℂ}
    (hA : MatFormContDiff 2 A) (hχ : ContDiff ℝ 2 χ) (hcχ : HasCompactSupport χ)
    (hintA : Integrable (fun p ↦ zOf p *
      traceForm (matWedge (matCurvature A p) (matCurvature A p)) spacetimeBasis)) :
    regChernSimonsAction (A + chiDzForm χ) = regChernSimonsAction A := by
  have hF1 := contDiff_matCurvature hA
  have hχ0 := contDiff_constOfIsEmpty_mat (hχ.of_le one_le_two)
  let ω : Spacetime → Spacetime [⋀^Fin 3]→L[ℝ] ℂ := fun q ↦ zOf q • complexWedge dzForm
    (traceForm (matWedge (matCurvature A q)
      (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ q))))
  have hωCD : ContDiff ℝ 1 ω := by
    have heq : zOf = (zOfCLM : Spacetime → ℂ) := funext fun q ↦ (zOfCLM_apply q).symm
    have hz : ContDiff ℝ 1 zOf := by rw [heq]; exact zOfCLM.contDiff
    exact hz.smul (contDiff_complexWedge (E := Spacetime) (contDiff_const (c := dzForm))
      (contDiff_traceForm (MatFormContDiff.wedge hF1 hχ0)))
  have hωCS : HasCompactSupport ω := by
    refine hcχ.mono fun q hq hq0 ↦ hq ?_
    have h0 : ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (χ q) = 0 := by
      ext u; simp [hq0]
    have ht0 : traceForm (0 : Spacetime [⋀^Fin (2 + 0)]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) = 0 := by
      ext u; simp
    simp [ω, h0, matWedge_zero_right, ht0, complexWedge_def,
      ContinuousAlternatingMap.pairedWedge_zero_right]
  have hint_exact := integral_extDeriv_spacetime_eq_zero hωCD hωCS
  have hpt (p : Spacetime) : regChernSimons4Form (A + chiDzForm χ) p spacetimeBasis =
      regChernSimons4Form A p spacetimeBasis -
        (Complex.I / (2 * Real.pi)) * extDeriv ω p spacetimeBasis := by
    have h := congrFun (congrArg DFunLike.coe (trace_matCurvature_sq_add_dz hA hχ p))
      (⇑spacetimeBasis)
    simp only [regChernSimons4Form_def, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.add_apply, smul_eq_mul, ω] at h ⊢
    rw [h]; ring
  simp_rw [regChernSimonsAction_def, hpt]
  have hreg_int : Integrable (fun p ↦ regChernSimons4Form A p spacetimeBasis) := by
    simpa [regChernSimons4Form_def, smul_eq_mul] using
      hintA.const_mul (-(Complex.I / (4 * Real.pi)))
  rw [integral_sub hreg_int (hint_exact.1.const_mul _), integral_const_mul, hint_exact.2]; ring
end RegularisedCS
end Papers.arxiv_2012_04431
end
