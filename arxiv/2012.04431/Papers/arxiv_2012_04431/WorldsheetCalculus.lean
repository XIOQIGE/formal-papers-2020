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

public import Papers.arxiv_2012_04431.ChernSimonsAction
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Worldsheet Differential Calculus, Matrix Inverse Derivatives, and Zakharov–Mikhailov Lagrangian

This module provides matrix calculus lemmas for $\mathfrak{gl}_N(\mathbb{C})$ and
$GL_N(\mathbb{C})$, light-cone worldsheet coordinates $(\eta, \xi)$ and coordinate forms
$d\eta, d\xi, d\eta \wedge d\xi$ on $\Sigma = \mathbb{R}^2$, and the 2d Zakharov–Mikhailov
Lagrangian density and volume 2-form $L_{\mathrm{ZM}}$ (Sections 2.6 and 3.1 of Caudrelier,
Stoppato, and Vicedo) under standard Lean axioms.

## Main declarations

- **Matrix calculus on $\mathfrak{gl}_N(\mathbb{C})$ and $GL_N(\mathbb{C})$**:
  `Papers.«arxiv-2012.04431».matrixMulBL`, `Papers.«arxiv-2012.04431».matrixMulRightCLM`,
  `Papers.«arxiv-2012.04431».matrixTraceRCLM`, `Papers.«arxiv-2012.04431».matrixEntryRCLM`,
  `Papers.«arxiv-2012.04431».differentiableAt_matrix_ringInverse`,
  `Papers.«arxiv-2012.04431».fderiv_matrix_ringInverse_apply`,
  `Papers.«arxiv-2012.04431».differentiableAt_matrix_mul`,
  `Papers.«arxiv-2012.04431».fderiv_matrix_mul_apply`,
  `Papers.«arxiv-2012.04431».fderiv_matrix_trace_apply`,
  `Papers.«arxiv-2012.04431».fderiv_matrix_entry_apply`.
- **Worldsheet coordinates, 1-forms, 2-forms, and partial derivatives**:
  `Papers.«arxiv-2012.04431».worldsheetEta`, `Papers.«arxiv-2012.04431».worldsheetXi`,
  `Papers.«arxiv-2012.04431».horizDEta`, `Papers.«arxiv-2012.04431».horizDXi`,
  `Papers.«arxiv-2012.04431».horizDEtaWedgeDXi`,
  `Papers.«arxiv-2012.04431».partialEta`, `Papers.«arxiv-2012.04431».partialXi`,
  `Papers.«arxiv-2012.04431».extDeriv_smul_horizDEta`,
  `Papers.«arxiv-2012.04431».extDeriv_smul_horizDXi`.
- **Zakharov–Mikhailov 2d Lagrangian**:
  `Papers.«arxiv-2012.04431».lagrangianDensityZM`, `Papers.«arxiv-2012.04431».lagrangianZM`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2012_04431

open scoped Matrix.Norms.Elementwise

/-! ### 1. Matrix Calculus Helpers -/

section MatrixHelpers

/-- Continuous $\mathbb{R}$-bilinear matrix multiplication on $\mathfrak{gl}_N(\mathbb{C})$. -/
def matrixMulBL {N : ℕ} :
    Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  matMulCLM N

@[simp]
theorem matrixMulBL_apply {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    matrixMulBL A B = A * B := rfl

/-- Continuous $\mathbb{R}$-linear right multiplication $A \mapsto A B$ on
$\mathfrak{gl}_N(\mathbb{C})$. -/
def matrixMulRightCLM {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) :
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
            exact mul_le_mul (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm B)
              (norm_nonneg _) (norm_nonneg _)
      _ = ((N : ℝ) * ‖B‖) * ‖A‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring

@[simp]
theorem matrixMulRightCLM_apply {N : ℕ} (B A : Matrix (Fin N) (Fin N) ℂ) :
    matrixMulRightCLM B A = A * B := rfl

/-- Matrix trace as a continuous $\mathbb{R}$-linear map $\mathfrak{gl}_N(\mathbb{C}) \to
\mathbb{C}$. -/
def matrixTraceRCLM {N : ℕ} : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  traceCLM N

@[simp, grind =]
theorem matrixTraceRCLM_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    matrixTraceRCLM A = Matrix.trace A := rfl

/-- Matrix entry extraction $A \mapsto A_{ij}$ as a continuous $\mathbb{R}$-linear map. -/
def matrixEntryRCLM {N : ℕ} (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c A ↦ by simp [Complex.real_smul] }
    1
    (fun A ↦ by
      rw [one_mul]
      exact Matrix.norm_apply_le_norm A)

@[simp]
theorem matrixEntryRCLM_apply {N : ℕ} (i j : Fin N) (A : Matrix (Fin N) (Fin N) ℂ) :
    matrixEntryRCLM i j A = A i j := rfl

theorem differentiableAt_matrix_mul {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → Matrix (Fin N) (Fin N) ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    DifferentiableAt ℝ (fun y ↦ A y * B y) x :=
  ((matrixMulBL (N := N)).differentiableAt.comp x hA).clm_apply hB

theorem fderiv_matrix_mul_apply {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : E → Matrix (Fin N) (Fin N) ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (v : E) :
    fderiv ℝ (fun y ↦ A y * B y) x v = A x * fderiv ℝ B x v + fderiv ℝ A x v * B x := by
  have hd := (((matrixMulBL (N := N)).hasFDerivAt.comp x hA.hasFDerivAt).clm_apply
    hB.hasFDerivAt).fderiv
  exact DFunLike.congr_fun hd v

theorem fderiv_matrix_trace_apply {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin N) (Fin N) ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) (v : E) :
    fderiv ℝ (fun y ↦ Matrix.trace (A y)) x v = Matrix.trace (fderiv ℝ A x v) := by
  have hd := (matrixTraceRCLM.hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  exact DFunLike.congr_fun hd v

theorem fderiv_matrix_entry_apply {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Matrix (Fin N) (Fin N) ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) (i j : Fin N) (v : E) :
    fderiv ℝ (fun y ↦ A y i j) x v = fderiv ℝ A x v i j := by
  have hd := ((matrixEntryRCLM i j).hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  exact DFunLike.congr_fun hd v

private def matrixSingleRCLM {N : ℕ} (i j : Fin N) : ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ Matrix.of fun p q ↦ if p = i ∧ q = j then c else 0
      map_add' := fun a b ↦ by ext p q; simp; split_ifs <;> simp
      map_smul' := fun r c ↦ by ext p q; simp [Complex.real_smul] }
    1
    (fun c ↦ by
      rw [one_mul, Matrix.norm_le_iff (norm_nonneg c)]
      intro p q
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      split_ifs
      · exact le_rfl
      · simp)

private lemma matrixSingleRCLM_apply {N : ℕ} (i j p q : Fin N) (c : ℂ) :
    matrixSingleRCLM i j c p q = if p = i ∧ q = j then c else 0 := rfl

private lemma differentiable_matrix_of_entries {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ i j : Fin N, Differentiable ℝ (fun x ↦ A x i j)) :
    Differentiable ℝ A := by
  have heq : A = fun x ↦ ∑ i : Fin N, ∑ j : Fin N, matrixSingleRCLM i j (A x i j) := by
    ext x p q
    have hsum1 : (∑ i : Fin N, ∑ j : Fin N, matrixSingleRCLM i j (A x i j)) p q =
        ∑ i : Fin N, ∑ j : Fin N, matrixSingleRCLM i j (A x i j) p q := by
      simp [Matrix.sum_apply]
    rw [hsum1, Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp [matrixSingleRCLM_apply]
      · intro j _ hjq
        simp [matrixSingleRCLM_apply, Ne.symm hjq]
      · simp
    · intro i _ hip
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [matrixSingleRCLM_apply, Ne.symm hip]
    · simp
  rw [heq]
  exact Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦
    (matrixSingleRCLM i j).differentiable.comp (h i j)

private lemma differentiable_matrix_det {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → Matrix (Fin N) (Fin N) ℂ}
    (hA : Differentiable ℝ A) :
    Differentiable ℝ (fun x ↦ (A x).det) := by
  have hdet_eq : (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ • ∏ i : Fin N, A x (σ i) i :=
    funext fun x ↦ Matrix.det_apply (A x)
  rw [hdet_eq]
  refine Differentiable.fun_sum fun σ _ ↦ ?_
  have hprod : ∀ s : Finset (Fin N), Differentiable ℝ (fun x ↦ ∏ i ∈ s, A x (σ i) i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact differentiable_const 1
    | insert k s hks ih =>
      have hins : (fun x ↦ ∏ i ∈ insert k s, A x (σ i) i) =
          fun x ↦ A x (σ k) k * ∏ i ∈ s, A x (σ i) i :=
        funext fun _ ↦ Finset.prod_insert hks
      rw [hins]
      exact ((matrixEntryRCLM (σ k) k).differentiable.comp hA).mul ih
  simpa [Units.smul_def, zsmul_eq_mul] using
    (hprod Finset.univ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)

private lemma differentiable_matrix_adjugate {N : ℕ} :
    Differentiable ℝ (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.adjugate) := by
  refine differentiable_matrix_of_entries fun i j ↦ ?_
  have hadj : (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.adjugate i j) =
      fun M ↦ (M.updateRow j (Pi.single i 1)).det :=
    funext fun M ↦ Matrix.adjugate_apply M i j
  rw [hadj]
  refine differentiable_matrix_det (differentiable_matrix_of_entries fun r c ↦ ?_)
  by_cases hr : r = j
  · subst hr
    have hself : (fun M : Matrix (Fin N) (Fin N) ℂ ↦
        M.updateRow r (Pi.single i 1) r c) =
        fun _ ↦ (Pi.single i (1 : ℂ) : Fin N → ℂ) c :=
      funext fun M ↦
        congrFun (Matrix.updateRow_self (M := M) (i := r) (b := Pi.single i 1)) c
    rw [hself]
    exact differentiable_const _
  · have hne : (fun M : Matrix (Fin N) (Fin N) ℂ ↦
        M.updateRow j (Pi.single i 1) r c) = fun M ↦ M r c :=
      funext fun M ↦ congrFun (Matrix.updateRow_ne (M := M) (b := Pi.single i 1) hr) c
    rw [hne]
    exact (matrixEntryRCLM r c).differentiable

theorem differentiableAt_matrix_ringInverse {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) ℂ) :
    DifferentiableAt ℝ
      (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) g.1 := by
  have heq : (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) =
      fun M ↦ (M.det)⁻¹ • M.adjugate := by
    ext M i j
    rw [← Matrix.nonsing_inv_eq_ringInverse, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  have hdet_ne : (g.1).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  have hdet_diff : DifferentiableAt ℝ (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.det) g.1 :=
    differentiable_matrix_det differentiable_id g.1
  exact (hdet_diff.inv hdet_ne).smul (differentiable_matrix_adjugate g.1)

theorem fderiv_matrix_ringInverse_apply {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) ℂ) (V : Matrix (Fin N) (Fin N) ℂ) :
    fderiv ℝ (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ) g.1 V =
      -((g⁻¹).1 * V * (g⁻¹).1) := by
  have hdet_ne : (g.1).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  have hev : (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M * Ring.inverse M) =ᶠ[nhds g.1]
      fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℂ) := by
    have hopen : IsOpen {M : Matrix (Fin N) (Fin N) ℂ | M.det ≠ 0} :=
      isOpen_ne.preimage continuous_id.matrix_det
    filter_upwards [hopen.mem_nhds hdet_ne] with M hM
    rw [← Matrix.nonsing_inv_eq_ringInverse]
    exact Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
  have hzero0 : fderiv ℝ (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M * Ring.inverse M) g.1 V = 0 := by
    rw [hev.fderiv_eq]
    simp
  have hmul_d := fderiv_matrix_mul_apply (E := Matrix (Fin N) (Fin N) ℂ)
    differentiableAt_fun_id (differentiableAt_matrix_ringInverse g) V
  have hzero : g.1 * fderiv ℝ Ring.inverse g.1 V +
      fderiv ℝ (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M) g.1 V * Ring.inverse g.1 = 0 :=
    hmul_d.symm.trans hzero0
  rw [fderiv_fun_id, ContinuousLinearMap.id_apply] at hzero
  have hinv_eq : Ring.inverse g.1 = (g⁻¹).1 :=
    Ring.inverse_unit (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)
  rw [hinv_eq] at hzero
  have hmul := congrArg ((g⁻¹).1 * ·) hzero
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc, Units.inv_mul,
    Matrix.one_mul] at hmul
  exact eq_neg_of_add_eq_zero_left hmul

end MatrixHelpers

/-! ### 2. Worldsheet Coordinates, Forms, and Partial Derivatives -/

section WorldsheetCoordinates

/-- Coordinate basis vector $\partial_\eta$ on `Worldsheet`. -/
def worldsheetEta : Worldsheet := Pi.single 0 1

/-- Definitional unfolding of `worldsheetEta`. -/
theorem worldsheetEta_def : worldsheetEta = Pi.single 0 1 := rfl

@[simp, grind =]
theorem worldsheetEta_apply (k : Fin 2) :
    worldsheetEta k = if k = 0 then 1 else 0 := by
  fin_cases k <;> rfl

/-- Coordinate basis vector $\partial_\xi$ on `Worldsheet`. -/
def worldsheetXi : Worldsheet := Pi.single 1 1

/-- Definitional unfolding of `worldsheetXi`. -/
theorem worldsheetXi_def : worldsheetXi = Pi.single 1 1 := rfl

@[simp, grind =]
theorem worldsheetXi_apply (k : Fin 2) :
    worldsheetXi k = if k = 1 then 1 else 0 := by
  fin_cases k <;> rfl

/-- Horizontal coordinate 1-form $d\eta$ on `Worldsheet`. -/
def horizDEta : Worldsheet [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Worldsheet ℂ (0 : Fin 1)
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0))

/-- Horizontal coordinate 1-form $d\xi$ on `Worldsheet`. -/
def horizDXi : Worldsheet [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Worldsheet ℂ (0 : Fin 1)
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1))

@[simp, grind =]
theorem horizDEta_apply (v : Fin 1 → Worldsheet) :
    horizDEta v = (v 0 0 : ℂ) :=
  rfl

@[simp, grind =]
theorem horizDXi_apply (v : Fin 1 → Worldsheet) :
    horizDXi v = (v 0 1 : ℂ) :=
  rfl

/-- Horizontal volume 2-form $d\eta \wedge d\xi$ on `Worldsheet`. -/
def horizDEtaWedgeDXi : Worldsheet [⋀^Fin 2]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.wedgeMul horizDEta horizDXi

@[simp, grind =]
theorem horizDEtaWedgeDXi_apply (v w : Worldsheet) :
    horizDEtaWedgeDXi ![v, w] = (v 0 : ℂ) * (w 1 : ℂ) - (w 0 : ℂ) * (v 1 : ℂ) := by
  simp [horizDEtaWedgeDXi]

theorem horizDEtaWedgeDXi_eta_xi :
    horizDEtaWedgeDXi ![worldsheetEta, worldsheetXi] = 1 := by
  simp

theorem horizDEtaWedgeDXi_xi_eta :
    horizDEtaWedgeDXi ![worldsheetXi, worldsheetEta] = -1 := by
  simp

/-- Partial derivative $\partial_\eta f(x) = Df(x)(\partial_\eta)$ along the first worldsheet
coordinate. -/
def partialEta {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Worldsheet → F) (x : Worldsheet) : F :=
  fderiv ℝ f x worldsheetEta

/-- Definitional unfolding of `partialEta`. -/
theorem partialEta_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Worldsheet → F) (x : Worldsheet) :
    partialEta f x = fderiv ℝ f x worldsheetEta := rfl

/-- Partial derivative $\partial_\xi f(x) = Df(x)(\partial_\xi)$ along the second worldsheet
coordinate. -/
def partialXi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Worldsheet → F) (x : Worldsheet) : F :=
  fderiv ℝ f x worldsheetXi

/-- Definitional unfolding of `partialXi`. -/
theorem partialXi_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Worldsheet → F) (x : Worldsheet) :
    partialXi f x = fderiv ℝ f x worldsheetXi := rfl

private lemma worldsheet_twoForm_eq_smul (ω : Worldsheet [⋀^Fin 2]→L[ℝ] ℂ) :
    ω = ω ![worldsheetEta, worldsheetXi] • horizDEtaWedgeDXi := by
  ext p
  have hp : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  rw [hp]
  have hv (u : Worldsheet) : u = u 0 • worldsheetEta + u 1 • worldsheetXi := by
    ext k; fin_cases k <;> simp
  have h1 : ![p 0, p 1] =
      Function.update ![p 0, p 1] 0 ((p 0) 0 • worldsheetEta + (p 0) 1 • worldsheetXi) := by
    funext i
    fin_cases i
    · exact hv (p 0)
    · rfl
  have h2 (a : Worldsheet) : ![a, p 1] =
      Function.update ![a, p 1] 1 ((p 1) 0 • worldsheetEta + (p 1) 1 • worldsheetXi) := by
    funext i
    fin_cases i
    · rfl
    · exact hv (p 1)
  have hup0 (x : Worldsheet) : Function.update ![p 0, p 1] 0 x = ![x, p 1] := by
    funext i; fin_cases i <;> rfl
  have hup1 (a x : Worldsheet) : Function.update ![a, p 1] 1 x = ![a, x] := by
    funext i; fin_cases i <;> rfl
  conv_lhs =>
    rw [h1, ω.map_update_add, ω.map_update_smul, ω.map_update_smul, hup0, hup0,
      h2 worldsheetEta, h2 worldsheetXi,
      ω.map_update_add, ω.map_update_smul, ω.map_update_smul,
      ω.map_update_add, ω.map_update_smul, ω.map_update_smul,
      hup1, hup1, hup1, hup1]
  have h00 : ω ![worldsheetEta, worldsheetEta] = 0 :=
    ω.map_eq_zero_of_eq (v := ![worldsheetEta, worldsheetEta]) (i := 0) (j := 1) rfl (by decide)
  have h11 : ω ![worldsheetXi, worldsheetXi] = 0 :=
    ω.map_eq_zero_of_eq (v := ![worldsheetXi, worldsheetXi]) (i := 0) (j := 1) rfl (by decide)
  have h10 : ω ![worldsheetXi, worldsheetEta] = -ω ![worldsheetEta, worldsheetXi] := by
    have hs := AlternatingMap.map_swap ω.toAlternatingMap ![worldsheetEta, worldsheetXi]
      (by decide : (0 : Fin 2) ≠ 1)
    have hsw : ![worldsheetEta, worldsheetXi] ∘ Equiv.swap 0 1 =
        ![worldsheetXi, worldsheetEta] := by
      ext i
      fin_cases i <;> rfl
    rw [hsw] at hs
    exact hs
  rw [h00, h11, h10]
  simp only [ContinuousAlternatingMap.smul_apply, horizDEtaWedgeDXi_apply, Complex.real_smul,
    smul_zero, add_zero, zero_add]
  ring

/-- Horizontal exterior derivative $d(f\,d\eta) = -\partial_\xi f\,d\eta \wedge d\xi$. -/
theorem extDeriv_smul_horizDEta {f : Worldsheet → ℂ} {x : Worldsheet}
    (hf : DifferentiableAt ℝ f x) :
    extDeriv (fun y ↦ f y • horizDEta) x = (-partialXi f x) • horizDEtaWedgeDXi := by
  rw [worldsheet_twoForm_eq_smul (extDeriv (fun y ↦ f y • horizDEta) x)]
  congr 1
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt (hf.smul_const horizDEta)]
  simp [partialXi, worldsheetEta, worldsheetXi]

/-- Horizontal exterior derivative $d(f\,d\xi) = \partial_\eta f\,d\eta \wedge d\xi$. -/
theorem extDeriv_smul_horizDXi {f : Worldsheet → ℂ} {x : Worldsheet}
    (hf : DifferentiableAt ℝ f x) :
    extDeriv (fun y ↦ f y • horizDXi) x = (partialEta f x) • horizDEtaWedgeDXi := by
  rw [worldsheet_twoForm_eq_smul (extDeriv (fun y ↦ f y • horizDXi) x)]
  congr 1
  rw [TauCeti.extDeriv_apply_pair_of_differentiableAt (hf.smul_const horizDXi)]
  simp [partialEta, worldsheetEta, worldsheetXi]

end WorldsheetCoordinates

/-! ### 3. Zakharov–Mikhailov 2d Lagrangian Density and Volume 2-Form -/

section LagrangianZM

/-- Scalar density of the 2d Zakharov–Mikhailov Lagrangian (eq. (2.18)) in the gauge
$U_0 = V_0 = 0$:
$$\mathrm{Tr}\Big( \sum_{m=1}^{N_1} \phi_m^{-1} \partial_\eta \phi_m U_m^{(0)}
  - \sum_{n=1}^{N_2} \psi_n^{-1} \partial_\xi \psi_n V_n^{(0)}
  - \sum_{m=1}^{N_1} \sum_{n=1}^{N_2} \frac{U_m V_n}{a_m - b_n} \Big).$$ -/
def lagrangianDensityZM {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (φ : Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (ψ : Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (dEtaPhi : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (dXiPsi : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  Matrix.trace (
    (∑ m : Fin N₁, (φ m)⁻¹.1 * dEtaPhi m * U₀_orb m) -
    (∑ n : Fin N₂, (ψ n)⁻¹.1 * dXiPsi n * V₀_orb n) -
    (∑ m : Fin N₁, ∑ n : Fin N₂,
      (a m - b n)⁻¹ • (dressedU U₀_orb φ m * dressedV V₀_orb ψ n)))

/-- Definitional unfolding of `lagrangianDensityZM`. -/
theorem lagrangianDensityZM_def {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (φ : Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (ψ : Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (dEtaPhi : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (dXiPsi : Fin N₂ → Matrix (Fin N) (Fin N) ℂ) :
    lagrangianDensityZM a b U₀_orb V₀_orb φ ψ dEtaPhi dXiPsi =
      Matrix.trace ((∑ m : Fin N₁, (φ m)⁻¹.1 * dEtaPhi m * U₀_orb m) -
        (∑ n : Fin N₂, (ψ n)⁻¹.1 * dXiPsi n * V₀_orb n) -
        ∑ m : Fin N₁, ∑ n : Fin N₂,
          (a m - b n)⁻¹ • (dressedU U₀_orb φ m * dressedV V₀_orb ψ n)) := rfl

/-- Zakharov–Mikhailov Lagrangian volume 2-form $L_{\mathrm{ZM}}$ in the gauge $U_0 = V_0 = 0$
for smooth group-valued field configurations $(\Phi, \Psi)$ on `Worldsheet`. -/
def lagrangianZM {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ)
    (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (Φ : Worldsheet → Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (Ψ : Worldsheet → Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (x : Worldsheet) : Worldsheet [⋀^Fin 2]→L[ℝ] ℂ :=
  lagrangianDensityZM a b U₀_orb V₀_orb (Φ x) (Ψ x)
    (fun m ↦ partialEta (fun y ↦ (Φ y m).1) x)
    (fun n ↦ partialXi (fun y ↦ (Ψ y n).1) x) • horizDEtaWedgeDXi

/-- Definitional unfolding of `lagrangianZM`. -/
theorem lagrangianZM_def {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀_orb : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀_orb : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (Φ : Worldsheet → Fin N₁ → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (Ψ : Worldsheet → Fin N₂ → Matrix.GeneralLinearGroup (Fin N) ℂ) (x : Worldsheet) :
    lagrangianZM a b U₀_orb V₀_orb Φ Ψ x =
      lagrangianDensityZM a b U₀_orb V₀_orb (Φ x) (Ψ x)
        (fun m ↦ partialEta (fun y ↦ (Φ y m).1) x)
        (fun n ↦ partialXi (fun y ↦ (Ψ y n).1) x) • horizDEtaWedgeDXi := rfl

end LagrangianZM

end Papers.arxiv_2012_04431

end
