module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Caudrelier, Matteo Stoppato, Benoît
   Vicedo, "On the Zakharov–Mikhailov action: $$4\hbox {d}$$ Chern–Simons origin and covariant
   Poisson algebra of the Lax connection", arXiv:2012.04431, https://arxiv.org/abs/2012.04431,
   DOI: https://doi.org/10.1007/s11005-021-01425-x. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04431.ChernSimonsDefect
public import Papers.arxiv_2012_04431.WorldsheetCalculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Calculus.DifferentialForm.Basic

/-!
# Surface Defect Field Variations and Defect Equations of Motion

This module formalizes Section 2.5 of Caudrelier, Stoppato, and Vicedo under standard Lean axioms:
first-order variation of the surface defect action $S_{\mathrm{defect}}$ under $\phi_m \mapsto
\exp(\epsilon \alpha_m)\phi_m$ and $\psi_n \mapsto \exp(\epsilon \beta_n)\psi_n$, and derivation
of the Zakharov–Mikhailov residue equations (`\eqref{res ZC}`) on the meromorphic Lax connection.

## Main declarations

- `Papers.«arxiv-2012.04431».expGL`: matrix exponential map $\mathfrak{gl}_N(\mathbb{C}) \to
  GL_N(\mathbb{C})$.
- `Papers.«arxiv-2012.04431».hasDerivAt_expGL_smul`: derivative
  $\frac{d}{d\epsilon}\big|_{\epsilon=0} \exp(\epsilon X) = X$.
- `Papers.«arxiv-2012.04431».defectFormU_worldsheetBasis_eq`,
  `Papers.«arxiv-2012.04431».defectFormV_worldsheetBasis_eq`: evaluation of the defect 2-forms
  on `worldsheetBasis`.
- `Papers.«arxiv-2012.04431».firstVariation_defectAction`: first variation of $S_{\mathrm{defect}}$
  under exponential variations of $\phi_m$ and $\psi_n$.
- `Papers.«arxiv-2012.04431».defectVariation_on_laxConnection`: equivalence of defect stationarity
  with the Zakharov–Mikhailov residue equations `zmResU = 0` and `zmResV = 0` (`\eqref{res ZC}`).

## Source correspondence

- Section 2.5 (`\label{res ZC}`): defect field variations $\delta_{(\alpha_m, \beta_n)} S$ and
  Zakharov–Mikhailov residue equations of motion.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2012_04431

/-- Matrix exponential $\exp : \mathfrak{gl}_N(\mathbb{C}) \to GL_N(\mathbb{C})$ defined using the
topological algebra exponential on $N \times N$ complex matrices. -/
def expGL {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : Matrix.GeneralLinearGroup (Fin N) ℂ :=
  { val := NormedSpace.exp X
    inv := NormedSpace.exp (-X)
    val_inv := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl X)),
        add_neg_cancel, NormedSpace.exp_zero]
    inv_val := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl X)),
        neg_add_cancel, NormedSpace.exp_zero] }

@[simp]
theorem expGL_zero (N : ℕ) : expGL (0 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  ext i j
  change (NormedSpace.exp (0 : Matrix (Fin N) (Fin N) ℂ)) i j =
    (1 : Matrix (Fin N) (Fin N) ℂ) i j
  rw [NormedSpace.exp_zero]

section MatrixOpExpHelpers

open scoped Matrix.Norms.Operator

private def entryOpCLM (N : ℕ) (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c A ↦ by simp [Complex.real_smul] }
    1
    (fun A ↦ by
      change ‖A i j‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm A i j)

private def singleOpCLM (N : ℕ) (i j : Fin N) : ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ Matrix.of fun p q ↦ if p = i ∧ q = j then c else 0
      map_add' := fun a b ↦ by ext p q; simp; split_ifs <;> simp
      map_smul' := fun r c ↦ by ext p q; simp [Complex.real_smul] }
    1
    (fun c ↦ by
      change ‖Matrix.of fun p q ↦ if p = i ∧ q = j then c else 0‖ ≤ 1 * ‖c‖
      rw [one_mul, Matrix.linfty_opNorm_def]
      have hle : ((Finset.univ : Finset (Fin N)).sup fun p : Fin N ↦
          ∑ q : Fin N, ‖(if p = i ∧ q = j then c else 0 : ℂ)‖₊) ≤ ‖c‖₊ := by
        rw [Finset.sup_le_iff]
        intro p _
        by_cases hp : p = i
        · subst hp
          rw [Finset.sum_eq_single j]
          · simp
          · intro q _ hqj
            simp [hqj]
          · simp
        · simp [hp]
      exact mod_cast hle)

private lemma singleOpCLM_apply (N : ℕ) (i j p q : Fin N) (c : ℂ) :
    singleOpCLM N i j c p q = if p = i ∧ q = j then c else 0 := rfl

private lemma hasDerivAt_exp_smul_entry {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ)
    (ε : ℝ) (i j : Fin N) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X) i j)
      ((X * NormedSpace.exp (ε • X)) i j) ε := by
  have : CompleteSpace (Matrix (Fin N) (Fin N) ℂ) := FiniteDimensional.completeSpace ℝ _
  exact (entryOpCLM N i j).hasFDerivAt.comp_hasDerivAt ε
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X ε)

private lemma contDiff_exp_entry {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix (Fin N) (Fin N) ℂ}
    (hf : ∀ i j : Fin N, ContDiff ℝ 2 (fun x ↦ f x i j)) (i j : Fin N) :
    ContDiff ℝ 2 (fun x ↦ NormedSpace.exp (f x) i j) := by
  have : CompleteSpace (Matrix (Fin N) (Fin N) ℂ) := FiniteDimensional.completeSpace ℝ _
  have hf_op : ContDiff ℝ 2 f := by
    have heq : f = fun x ↦ ∑ r : Fin N, ∑ c : Fin N, singleOpCLM N r c (f x r c) := by
      funext x
      ext p q
      have hsum : (∑ r : Fin N, ∑ c : Fin N, singleOpCLM N r c (f x r c)) p q =
          ∑ r : Fin N, ∑ c : Fin N, singleOpCLM N r c (f x r c) p q := by
        simp [Matrix.sum_apply]
      rw [hsum, Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · simp [singleOpCLM_apply]
        · intro c _ hcq
          simp [singleOpCLM_apply, Ne.symm hcq]
        · simp
      · intro r _ hrp
        exact Finset.sum_eq_zero fun c _ ↦ by simp [singleOpCLM_apply, Ne.symm hrp]
      · simp
    rw [heq]
    exact ContDiff.sum fun r _ ↦ ContDiff.sum fun c _ ↦
      (singleOpCLM N r c).contDiff.comp (hf r c)
  have hexp_cd : ContDiff ℝ 2 (fun x ↦ NormedSpace.exp (f x)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have ha : AnalyticAt ℝ (NormedSpace.exp : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
        (f x) := NormedSpace.exp_analytic (f x)
    exact (AnalyticAt.contDiffAt ha).comp x hf_op.contDiffAt
  exact (entryOpCLM N i j).contDiff.comp hexp_cd

end MatrixOpExpHelpers

open scoped Matrix.Norms.Elementwise

/-! ### 1. Defect Field Variations and Defect Equations of Motion (Section 2.5) -/

section DefectEquationsOfMotion

attribute [local instance] matAltNormed
attribute [local instance] matAltSpace

private lemma matWedge_constOfIsEmpty_right_2d {N k : ℕ}
    (α : Worldsheet [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) (v : Fin (k + 0) → Worldsheet) :
    matWedge α (ContinuousAlternatingMap.constOfIsEmpty ℝ Worldsheet (Fin 0) M) v = α v * M := by
  simpa [matWedge_def, matMulCLM_apply] using
    ContinuousAlternatingMap.pairedWedge_apply_zero_right (matMulCLM N) (matMulCLM N).continuous₂
      α (ContinuousAlternatingMap.constOfIsEmpty ℝ Worldsheet (Fin 0) M) v

private lemma hasDerivAt_matMul {N : ℕ} {A B : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {A' B' : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}
    (hA : HasDerivAt A A' ε) (hB : HasDerivAt B B' ε) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B ε + A ε * B') ε := by
  have hdiff := differentiableAt_matrix_mul hA.differentiableAt hB.differentiableAt
  refine hdiff.hasDerivAt.congr_deriv ?_
  change fderiv ℝ (fun t ↦ A t * B t) ε 1 = A' * B ε + A ε * B'
  rw [fderiv_matrix_mul_apply hA.differentiableAt hB.differentiableAt 1,
    hA.hasFDerivAt.fderiv, hB.hasFDerivAt.fderiv]
  simp [add_comm]

private lemma hasDerivAt_matMul_const {N : ℕ} {A : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {A' : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}
    (hA : HasDerivAt A A' ε) (C : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun t ↦ A t * C) (A' * C) ε :=
  (matrixMulRightCLM C).hasFDerivAt.comp_hasDerivAt ε hA

private lemma hasDerivAt_const_matMul {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ)
    {B : ℝ → Matrix (Fin N) (Fin N) ℂ} {B' : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ}
    (hB : HasDerivAt B B' ε) :
    HasDerivAt (fun t ↦ C * B t) (C * B') ε :=
  (matMulCLM N C).hasFDerivAt.comp_hasDerivAt ε hB

private lemma hasDerivAt_matrix_trace {N : ℕ} {A : ℝ → Matrix (Fin N) (Fin N) ℂ}
    {A' : Matrix (Fin N) (Fin N) ℂ} {ε : ℝ} (hA : HasDerivAt A A' ε) :
    HasDerivAt (fun t ↦ Matrix.trace (A t)) (Matrix.trace A') ε := by
  have h : HasDerivAt (fun t ↦ matrixTraceRCLM (A t)) (matrixTraceRCLM A') ε :=
    matrixTraceRCLM.hasFDerivAt.comp_hasDerivAt ε hA
  simpa only [matrixTraceRCLM_apply] using h

private lemma continuous_matMul {N : ℕ} {X : Type*} [TopologicalSpace X]
    {A B : X → Matrix (Fin N) (Fin N) ℂ} (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x ↦ A x * B x) :=
  (matrixMulBL (N := N)).continuous₂.comp (hA.prodMk hB)

private def matrixSingleElemCLM (N : ℕ) (i j : Fin N) : ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ Matrix.of fun p q ↦ if p = i ∧ q = j then c else 0
      map_add' := fun a b ↦ by ext p q; simp; split_ifs <;> simp
      map_smul' := fun r c ↦ by ext p q; simp [Complex.real_smul] }
    1
    (fun c ↦ by
      change ‖Matrix.of fun p q ↦ if p = i ∧ q = j then c else 0‖ ≤ 1 * ‖c‖
      rw [one_mul, Matrix.norm_le_iff (norm_nonneg c)]
      intro p q
      simp only [Matrix.of_apply]
      split_ifs
      · exact le_rfl
      · simp)

private lemma matrixSingleElemCLM_apply (N : ℕ) (i j p q : Fin N) (c : ℂ) :
    matrixSingleElemCLM N i j c p q = if p = i ∧ q = j then c else 0 := rfl

private lemma matrix_eq_sum_singleElemCLM (N : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    M = ∑ i : Fin N, ∑ j : Fin N, matrixSingleElemCLM N i j (M i j) := by
  ext p q
  have hsum : (∑ i : Fin N, ∑ j : Fin N, matrixSingleElemCLM N i j (M i j)) p q =
      ∑ i : Fin N, ∑ j : Fin N, matrixSingleElemCLM N i j (M i j) p q := by
    simp [Matrix.sum_apply]
  rw [hsum, Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]
    · simp [matrixSingleElemCLM_apply]
    · intro j _ hjq
      simp [matrixSingleElemCLM_apply, Ne.symm hjq]
    · simp
  · intro i _ hip
    exact Finset.sum_eq_zero fun j _ ↦ by simp [matrixSingleElemCLM_apply, Ne.symm hip]
  · simp

private def matrixEntryElemCLM (N : ℕ) (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℂ :=
  matrixEntryRCLM i j

private lemma contDiff_matMul {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {A B : E → Matrix (Fin N) (Fin N) ℂ}
    (hA : ContDiff ℝ n A) (hB : ContDiff ℝ n B) :
    ContDiff ℝ n (fun x ↦ A x * B x) := by
  have heq : (fun x ↦ A x * B x) =
      fun x ↦ ∑ i : Fin N, ∑ j : Fin N, matrixSingleElemCLM N i j
        (∑ k : Fin N, matrixEntryElemCLM N i k (A x) * matrixEntryElemCLM N k j (B x)) := by
    funext x
    simpa [Matrix.mul_apply, matrixEntryElemCLM] using
      matrix_eq_sum_singleElemCLM N (A x * B x)
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (matrixSingleElemCLM N i j).contDiff.comp (ContDiff.sum fun k _ ↦
      ((matrixEntryElemCLM N i k).contDiff.comp hA).mul
        ((matrixEntryElemCLM N k j).contDiff.comp hB))

private lemma hasDerivAt_expGL_smul_at {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (expGL (t • X)).1) (X * (expGL (ε • X)).1) ε := by
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin N, ∑ j : Fin N,
        matrixSingleElemCLM N i j (NormedSpace.exp (t • X) i j))
      (∑ i : Fin N, ∑ j : Fin N,
        matrixSingleElemCLM N i j ((X * NormedSpace.exp (ε • X)) i j)) ε :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (matrixSingleElemCLM N i j).hasFDerivAt.comp_hasDerivAt ε
        (hasDerivAt_exp_smul_entry X ε i j)
  have heq : (fun t : ℝ ↦ ∑ i : Fin N, ∑ j : Fin N,
      matrixSingleElemCLM N i j (NormedSpace.exp (t • X) i j)) =
      fun t : ℝ ↦ (expGL (t • X)).1 :=
    funext fun t ↦ (matrix_eq_sum_singleElemCLM N (NormedSpace.exp (t • X))).symm
  rw [heq, ← matrix_eq_sum_singleElemCLM N (X * NormedSpace.exp (ε • X))] at hsum
  exact hsum

/-- First-order derivative $\frac{d}{d\epsilon}\big|_{\epsilon=0} \exp(\epsilon X) = X$ in
$\mathfrak{gl}_N(\mathbb{C})$. -/
theorem hasDerivAt_expGL_smul {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun ε : ℝ ↦ (expGL (ε • X)).1) X 0 := by
  simpa [expGL, zero_smul, NormedSpace.exp_zero] using hasDerivAt_expGL_smul_at X 0

private lemma contDiff_expGL {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Matrix (Fin N) (Fin N) ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2 (fun x ↦ (expGL (f x)).1) := by
  have hf_ent (i j : Fin N) : ContDiff ℝ 2 (fun x ↦ f x i j) :=
    (matrixEntryElemCLM N i j).contDiff.comp hf
  have heq : (fun x ↦ (expGL (f x)).1) =
      fun x ↦ ∑ i : Fin N, ∑ j : Fin N,
        matrixSingleElemCLM N i j (NormedSpace.exp (f x) i j) := by
    funext x
    exact matrix_eq_sum_singleElemCLM N (NormedSpace.exp (f x))
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (matrixSingleElemCLM N i j).contDiff.comp (contDiff_exp_entry hf_ent i j)

/-- Evaluation of the $m$-th surface defect 2-form on `worldsheetBasis`:
$$\mathrm{Tr}(\phi_m^{-1}(d_\Sigma + \iota_{a_m}^* A)\phi_m U_m^{(0)}) \wedge d\xi\,(e_\eta, e_\xi)
  = \mathrm{Tr}\big(\phi_m^{-1}(\partial_\eta \phi_m + A_\eta(\cdot, a_m)\phi_m) U_m^{(0)}\big).$$
-/
theorem defectFormU_worldsheetBasis_eq {N : ℕ} (x : ℂ) (U₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) (s : Worldsheet) :
    defectFormU x U₀ A φ s worldsheetBasis =
      Matrix.trace ((φ s)⁻¹.1 *
        (partialEta (fun t ↦ (φ t).1) s + A (defectEmbed x s) ![Pi.single ηIdx 1] * (φ s).1) *
        U₀) := by
  have hb : (⇑worldsheetBasis : Fin 2 → Worldsheet) = ![worldsheetEta, worldsheetXi] := by
    ext i; fin_cases i <;> simp [worldsheetEta_def, worldsheetXi_def]
  rw [hb, defectFormU_def]
  simp only [complexWedge_def, ContinuousAlternatingMap.pairedWedge_apply_one_one,
    complexMulCLM_apply, traceForm_apply, matWedge_constOfIsEmpty_right_2d,
    defectCovDeriv_apply, dXi2d_apply, Matrix.cons_val_zero]
  have h10 : (![1, 0, 0, 0] : Spacetime) = Pi.single ηIdx 1 := by
    ext i; fin_cases i <;> simp [ηIdx_def]
  simp [partialEta_def, worldsheetEta_def, worldsheetXi_def, h10]
  rfl

/-- Evaluation of the $n$-th surface defect 2-form on `worldsheetBasis`:
$$\mathrm{Tr}(\psi_n^{-1}(d_\Sigma + \iota_{b_n}^* A)\psi_n V_n^{(0)}) \wedge d\eta\,(e_\eta, e_\xi)
  = -\mathrm{Tr}\big(\psi_n^{-1}(\partial_\xi \psi_n + A_\xi(\cdot, b_n)\psi_n) V_n^{(0)}\big).$$ -/
theorem defectFormV_worldsheetBasis_eq {N : ℕ} (x : ℂ) (V₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (ψ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) (s : Worldsheet) :
    defectFormV x V₀ A ψ s worldsheetBasis =
      -Matrix.trace ((ψ s)⁻¹.1 *
        (partialXi (fun t ↦ (ψ t).1) s + A (defectEmbed x s) ![Pi.single ξIdx 1] * (ψ s).1) *
        V₀) := by
  have hb : (⇑worldsheetBasis : Fin 2 → Worldsheet) = ![worldsheetEta, worldsheetXi] := by
    ext i; fin_cases i <;> simp [worldsheetEta_def, worldsheetXi_def]
  rw [hb, defectFormV_def]
  simp only [complexWedge_def, ContinuousAlternatingMap.pairedWedge_apply_one_one,
    complexMulCLM_apply, traceForm_apply, matWedge_constOfIsEmpty_right_2d,
    defectCovDeriv_apply, dEta2d_apply, Matrix.cons_val_zero]
  have h01 : (![0, 1, 0, 0] : Spacetime) = Pi.single ξIdx 1 := by
    ext i; fin_cases i <;> simp [ξIdx_def]
  simp [partialXi_def, worldsheetEta_def, worldsheetXi_def, h01]
  rfl

private lemma continuous_matrix_trace {N : ℕ} {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin N) (Fin N) ℂ} (hA : Continuous A) :
    Continuous (fun x ↦ Matrix.trace (A x)) :=
  (matrixTraceRCLM (N := N)).continuous.comp hA

private lemma contDiff_matrix_trace {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {A : E → Matrix (Fin N) (Fin N) ℂ} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (fun x ↦ Matrix.trace (A x)) :=
  (matrixTraceRCLM (N := N)).contDiff.comp hA

private lemma hasDerivAt_fderiv_prod_snd {G : ℝ × Worldsheet → ℂ} {D : Worldsheet → ℂ}
    (hG : ContDiff ℝ 2 G) (s v : Worldsheet)
    (h0 : ∀ t : Worldsheet, HasDerivAt (fun ε : ℝ ↦ G (ε, t)) (D t) 0) :
    HasDerivAt (fun ε : ℝ ↦ fderiv ℝ (fun t ↦ G (ε, t)) s v) (fderiv ℝ D s v) 0 := by
  have hsymm : IsSymmSndFDerivAt ℝ G (0, s) := (hG.contDiffAt).isSymmSndFDerivAt (by simp)
  have hG_diff (p : ℝ × Worldsheet) : DifferentiableAt ℝ G p :=
    (hG.differentiable two_ne_zero) p
  have hG_fd : DifferentiableAt ℝ (fderiv ℝ G) (0, s) :=
    ((hG.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) (0, s)
  have heq_eps : (fun ε : ℝ ↦ fderiv ℝ (fun t ↦ G (ε, t)) s v) =
      fun ε : ℝ ↦ fderiv ℝ G (ε, s) (0, v) := by
    funext ε
    let g : Worldsheet → ℝ × Worldsheet := fun t ↦ (ε, t)
    have hg : HasFDerivAt g
        ((0 : Worldsheet →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Worldsheet)) s :=
      (hasFDerivAt_const (𝕜 := ℝ) ε s).prodMk (hasFDerivAt_id (𝕜 := ℝ) s)
    have hc := (hG_diff (ε, s)).hasFDerivAt.comp s hg
    exact (DFunLike.congr_fun hc.fderiv v).trans (by simp [ContinuousLinearMap.prod_apply])
  have hderiv1 : HasDerivAt (fun ε : ℝ ↦ fderiv ℝ (fun t ↦ G (ε, t)) s v)
      (fderiv ℝ (fderiv ℝ G) (0, s) (1, 0) (0, v)) 0 := by
    rw [heq_eps]
    let g₁ : ℝ → ℝ × Worldsheet := fun ε ↦ (ε, s)
    have hg₁ : HasFDerivAt g₁
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Worldsheet)) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk (hasFDerivAt_const (𝕜 := ℝ) s (0 : ℝ))
    have hL := (ContinuousLinearMap.apply ℝ ℂ (0, v)).hasFDerivAt.comp (0, s) hG_fd.hasFDerivAt
    have hc := (hL.comp (0 : ℝ) hg₁).hasDerivAt
    exact hc.congr_deriv (by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, _root_.zero_apply, ContinuousLinearMap.apply_apply])
  have h2 : fderiv ℝ (fun t ↦ fderiv ℝ G (0, t) (1, 0)) s v =
      fderiv ℝ (fderiv ℝ G) (0, s) (0, v) (1, 0) := by
    let g₂ : Worldsheet → ℝ × Worldsheet := fun t ↦ (0, t)
    have hg₂ : HasFDerivAt g₂
        ((0 : Worldsheet →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Worldsheet)) s :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) s).prodMk (hasFDerivAt_id (𝕜 := ℝ) s)
    have hL := (ContinuousLinearMap.apply ℝ ℂ (1, 0)).hasFDerivAt.comp (0, s) hG_fd.hasFDerivAt
    have hc := hL.comp s hg₂
    exact (DFunLike.congr_fun hc.fderiv v).trans (by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        _root_.zero_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.apply_apply])
  have h0_eval : (fun t ↦ fderiv ℝ G (0, t) (1, 0)) = D := by
    funext t
    let g₁ : ℝ → ℝ × Worldsheet := fun ε ↦ (ε, t)
    have hg₁ : HasFDerivAt g₁
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Worldsheet)) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk (hasFDerivAt_const (𝕜 := ℝ) t (0 : ℝ))
    have hc := (hG_diff (0, t)).hasFDerivAt.comp (0 : ℝ) hg₁
    have hfeq : fderiv ℝ (fun ε : ℝ ↦ G (ε, t)) 0 1 = fderiv ℝ G (0, t) (1, 0) :=
      (DFunLike.congr_fun hc.fderiv 1).trans (by simp [ContinuousLinearMap.prod_apply])
    rw [← hfeq, ← (h0 t).deriv]
    rfl
  refine hderiv1.congr_deriv ?_
  rw [hsymm.eq (1, 0) (0, v), ← h2, h0_eval]

private lemma hasDerivAt_expGL_mul_partial_at_zero_entry {N : ℕ}
    {φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {α : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hφ : ContDiff ℝ 2 (fun t ↦ (φ t).1))
    (hα : ContDiff ℝ 2 α) (s v : Worldsheet) (i j : Fin N) :
    HasDerivAt (fun ε : ℝ ↦ fderiv ℝ (fun t ↦ (expGL (ε • α t) * φ t).1 i j) s v)
      ((fderiv ℝ α s v * (φ s).1 + α s * fderiv ℝ (fun t ↦ (φ t).1) s v) i j) 0 := by
  let G : ℝ × Worldsheet → ℂ := fun p ↦ (expGL (p.1 • α p.2) * φ p.2).1 i j
  let D : Worldsheet → ℂ := fun t ↦ (α t * (φ t).1) i j
  have hG : ContDiff ℝ 2 G :=
    (matrixEntryElemCLM N i j).contDiff.comp
      (contDiff_matMul (contDiff_expGL (contDiff_fst.smul (hα.comp contDiff_snd)))
        (hφ.comp contDiff_snd))
  have h0 (t : Worldsheet) : HasDerivAt (fun ε : ℝ ↦ G (ε, t)) (D t) 0 := by
    have hmul := hasDerivAt_matMul_const (hasDerivAt_expGL_smul (α t)) (φ t).1
    exact (matrixEntryElemCLM N i j).hasFDerivAt.comp_hasDerivAt 0 hmul
  have hmain := hasDerivAt_fderiv_prod_snd hG s v h0
  have h0_deriv : fderiv ℝ D s v =
      (fderiv ℝ α s v * (φ s).1 + α s * fderiv ℝ (fun t ↦ (φ t).1) s v) i j := by
    have hα1 := (hα.of_le one_le_two).differentiable one_ne_zero s
    have hφ1 := (hφ.of_le one_le_two).differentiable one_ne_zero s
    rw [fderiv_matrix_entry_apply (differentiableAt_matrix_mul hα1 hφ1) i j v,
      fderiv_matrix_mul_apply hα1 hφ1 v, add_comm]
  exact h0_deriv ▸ hmain

private lemma differentiableAt_expGL_mul {N : ℕ}
    {φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {α : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hφ : ContDiff ℝ 2 (fun t ↦ (φ t).1))
    (hα : ContDiff ℝ 2 α) (ε : ℝ) (s : Worldsheet) :
    DifferentiableAt ℝ (fun t ↦ (expGL (ε • α t) * φ t).1) s :=
  differentiableAt_matrix_mul
    (((contDiff_expGL ((contDiff_const (c := ε)).smul hα)).differentiable two_ne_zero) s)
    ((hφ.differentiable two_ne_zero) s)

private lemma hasDerivAt_expGL_mul_partial_at_zero {N : ℕ}
    {φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {α : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hφ : ContDiff ℝ 2 (fun t ↦ (φ t).1))
    (hα : ContDiff ℝ 2 α) (s v : Worldsheet) :
    HasDerivAt (fun ε : ℝ ↦ fderiv ℝ (fun t ↦ (expGL (ε • α t) * φ t).1) s v)
      (fderiv ℝ α s v * (φ s).1 + α s * fderiv ℝ (fun t ↦ (φ t).1) s v) 0 := by
  let D : Matrix (Fin N) (Fin N) ℂ :=
    fderiv ℝ α s v * (φ s).1 + α s * fderiv ℝ (fun t ↦ (φ t).1) s v
  have hsum : HasDerivAt
      (fun ε : ℝ ↦ ∑ i : Fin N, ∑ j : Fin N,
        matrixSingleElemCLM N i j (fderiv ℝ (fun t ↦ (expGL (ε • α t) * φ t).1 i j) s v))
      (∑ i : Fin N, ∑ j : Fin N, matrixSingleElemCLM N i j (D i j)) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (matrixSingleElemCLM N i j).hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_expGL_mul_partial_at_zero_entry hφ hα s v i j)
  have heq : (fun ε : ℝ ↦ ∑ i : Fin N, ∑ j : Fin N,
      matrixSingleElemCLM N i j (fderiv ℝ (fun t ↦ (expGL (ε • α t) * φ t).1 i j) s v)) =
      fun ε : ℝ ↦ fderiv ℝ (fun t ↦ (expGL (ε • α t) * φ t).1) s v := by
    funext ε
    have hdiff := differentiableAt_expGL_mul hφ hα ε s
    have hsum' : (∑ i : Fin N, ∑ j : Fin N,
        matrixSingleElemCLM N i j (fderiv ℝ (fun t ↦ (expGL (ε • α t) * φ t).1 i j) s v)) =
        ∑ i : Fin N, ∑ j : Fin N,
          matrixSingleElemCLM N i j (fderiv ℝ (fun t ↦ (expGL (ε • α t) * φ t).1) s v i j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_matrix_entry_apply hdiff i j v]
    rw [hsum']
    exact (matrix_eq_sum_singleElemCLM N _).symm
  rw [heq, ← matrix_eq_sum_singleElemCLM N D] at hsum
  exact hsum

/-- Pointwise $\epsilon = 0$ variational identity for the $m$-th defect term under
$\phi_m \mapsto \exp(\epsilon \alpha_m)\phi_m$:
$$-\frac{d}{d\epsilon}\Big|_{\epsilon=0}
  \text{defectFormU}_{a_m, U_m^{(0)}}(A, e^{\epsilon\alpha_m}\phi_m)
  = -\partial_\eta \mathrm{Tr}(\alpha_m U_m)
    + \mathrm{Tr}\big(\alpha_m (\partial_\eta U_m - [U_m, A_\eta(\cdot, a_m)])\big).$$
-/
theorem deriv_defectFormU_exp_at_zero {N : ℕ} (x : ℂ) (U₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    {φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {α : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hφ : ContDiff ℝ 2 (fun t ↦ (φ t).1))
    (hφinv : Differentiable ℝ (fun t ↦ (φ t)⁻¹.1))
    (hα : ContDiff ℝ 2 α) (s : Worldsheet) :
    HasDerivAt
      (fun ε : ℝ ↦ -defectFormU x U₀ A (fun t ↦ expGL (ε • α t) * φ t) s worldsheetBasis)
      (-partialEta (fun t ↦ Matrix.trace (α t * adjointOrbit (φ t) U₀)) s +
        Matrix.trace (α s *
          (partialEta (fun t ↦ adjointOrbit (φ t) U₀) s -
            (adjointOrbit (φ s) U₀ * A (defectEmbed x s) ![Pi.single ηIdx 1] -
              A (defectEmbed x s) ![Pi.single ηIdx 1] * adjointOrbit (φ s) U₀)))) 0 := by
  let Aη := A (defectEmbed x s) ![Pi.single ηIdx 1]
  let U (t : Worldsheet) := adjointOrbit (φ t) U₀
  have hφ1 : Differentiable ℝ (fun t ↦ (φ t).1) := (hφ.of_le one_le_two).differentiable one_ne_zero
  have hα1 : Differentiable ℝ α := (hα.of_le one_le_two).differentiable one_ne_zero
  have hd_inv : HasDerivAt (fun ε : ℝ ↦ (expGL (ε • α s) * φ s)⁻¹.1) (-(φ s)⁻¹.1 * α s) 0 := by
    have heq : (fun ε : ℝ ↦ (expGL (ε • α s) * φ s)⁻¹.1) =
        fun ε : ℝ ↦ (φ s)⁻¹.1 * (expGL ((-ε) • α s)).1 := by
      ext ε i j
      simp only [mul_inv_rev, Units.val_mul]
      have hneg : (expGL (ε • α s))⁻¹.1 = (expGL ((-ε) • α s)).1 := by
        simp [expGL, neg_smul]
      rw [hneg]
    rw [heq]
    have hneg_d := (hasDerivAt_expGL_smul (α s)).scomp_of_eq (0 : ℝ)
      (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
    have h1 := hasDerivAt_const_matMul (φ s)⁻¹.1 hneg_d
    simpa [Matrix.mul_neg, Matrix.neg_mul] using h1
  have hd_val : HasDerivAt (fun ε : ℝ ↦ (expGL (ε • α s) * φ s).1) (α s * (φ s).1) 0 := by
    simpa using hasDerivAt_matMul_const (hasDerivAt_expGL_smul (α s)) (φ s).1
  have hd_part : HasDerivAt
      (fun ε : ℝ ↦ partialEta (fun t ↦ (expGL (ε • α t) * φ t).1) s)
      (partialEta α s * (φ s).1 + α s * partialEta (fun t ↦ (φ t).1) s) 0 :=
    hasDerivAt_expGL_mul_partial_at_zero hφ hα s worldsheetEta
  have hd_inner : HasDerivAt
      (fun ε : ℝ ↦ partialEta (fun t ↦ (expGL (ε • α t) * φ t).1) s +
        Aη * (expGL (ε • α s) * φ s).1)
      ((partialEta α s * (φ s).1 + α s * partialEta (fun t ↦ (φ t).1) s) +
        Aη * (α s * (φ s).1)) 0 :=
    hd_part.add (hasDerivAt_const_matMul Aη hd_val)
  have hd_prod := (hasDerivAt_matMul_const (hasDerivAt_matMul hd_inv hd_inner) U₀).neg
  have hd_tr := hasDerivAt_matrix_trace hd_prod
  have hfn_eq :
      (fun ε : ℝ ↦ -defectFormU x U₀ A (fun t ↦ expGL (ε • α t) * φ t) s worldsheetBasis) =
      fun ε : ℝ ↦ Matrix.trace (-((expGL (ε • α s) * φ s)⁻¹.1 *
        (partialEta (fun t ↦ (expGL (ε • α t) * φ t).1) s +
          Aη * (expGL (ε • α s) * φ s).1) * U₀)) := by
    funext ε
    rw [defectFormU_worldsheetBasis_eq]
    simp [Aη, Matrix.trace_neg]
  rw [hfn_eq]
  have hd_U (t : Worldsheet) : DifferentiableAt ℝ U t :=
    differentiableAt_matrix_mul
      (differentiableAt_matrix_mul (hφ1 t) (differentiableAt_const U₀)) (hφinv t)
  have hpart_tr : partialEta (fun t ↦ Matrix.trace (α t * U t)) s =
      Matrix.trace (partialEta α s * U s + α s * partialEta U s) := by
    simp only [partialEta_def]
    rw [fderiv_matrix_trace_apply (differentiableAt_matrix_mul (hα1 s) (hd_U s)) worldsheetEta,
      fderiv_matrix_mul_apply (hα1 s) (hd_U s) worldsheetEta, add_comm]
    rfl
  refine hd_tr.congr_deriv ?_
  rw [hpart_tr]
  simp only [zero_smul, expGL_zero, one_mul, U, adjointOrbit_def]
  have h1' : Matrix.trace (-(φ s)⁻¹.1 * α s *
      (partialEta (fun t ↦ (φ t).1) s + Aη * (φ s).1) * U₀) =
      -(Matrix.trace (α s * (partialEta (fun t ↦ (φ t).1) s * U₀ * (φ s)⁻¹.1)) +
        Matrix.trace (α s * (Aη * ((φ s).1 * U₀ * (φ s)⁻¹.1)))) := by
    have htmp :
        -(φ s)⁻¹.1 * α s * (partialEta (fun t ↦ (φ t).1) s + Aη * (φ s).1) * U₀ =
          -((φ s)⁻¹.1 * (α s * (partialEta (fun t ↦ (φ t).1) s + Aη * (φ s).1) * U₀)) := by
      simp [Matrix.mul_assoc]
    rw [htmp, Matrix.trace_neg, Matrix.trace_mul_comm]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc]
  have h2 : Matrix.trace ((φ s)⁻¹.1 *
      (partialEta α s * (φ s).1 + α s * partialEta (fun t ↦ (φ t).1) s +
        Aη * (α s * (φ s).1)) * U₀) =
      Matrix.trace (partialEta α s * ((φ s).1 * U₀ * (φ s)⁻¹.1)) +
        Matrix.trace (α s * (partialEta (fun t ↦ (φ t).1) s * U₀ * (φ s)⁻¹.1)) +
        Matrix.trace (α s * (((φ s).1 * U₀ * (φ s)⁻¹.1) * Aη)) := by
    have hc1 : Matrix.trace ((φ s)⁻¹.1 * (partialEta α s * (φ s).1 * U₀)) =
        Matrix.trace (partialEta α s * ((φ s).1 * U₀ * (φ s)⁻¹.1)) := by
      rw [Matrix.trace_mul_comm]; congr 1; simp [Matrix.mul_assoc]
    have hc2 : Matrix.trace ((φ s)⁻¹.1 * (α s * partialEta (fun t ↦ (φ t).1) s * U₀)) =
        Matrix.trace (α s * (partialEta (fun t ↦ (φ t).1) s * U₀ * (φ s)⁻¹.1)) := by
      rw [Matrix.trace_mul_comm]; congr 1; simp [Matrix.mul_assoc]
    have hc3 : Matrix.trace ((φ s)⁻¹.1 * (Aη * (α s * (φ s).1) * U₀)) =
        Matrix.trace (α s * (((φ s).1 * U₀ * (φ s)⁻¹.1) * Aη)) := by
      calc
        Matrix.trace ((φ s)⁻¹.1 * (Aη * (α s * (φ s).1) * U₀))
            = Matrix.trace (((φ s)⁻¹.1 * Aη) * (α s * ((φ s).1 * U₀))) := by
              congr 1; simp [Matrix.mul_assoc]
        _ = Matrix.trace ((α s * ((φ s).1 * U₀)) * ((φ s)⁻¹.1 * Aη)) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (α s * (((φ s).1 * U₀ * (φ s)⁻¹.1) * Aη)) := by
              congr 1; simp [Matrix.mul_assoc]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc] at hc1 hc2 hc3 ⊢
    rw [hc1, hc2, hc3]
  rw [Matrix.trace_neg, Matrix.add_mul, Matrix.trace_add, h1', h2]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.mul_sub, Matrix.mul_assoc]
  abel

/-- Pointwise $\epsilon = 0$ variational identity for the $n$-th defect term under
$\psi_n \mapsto \exp(\epsilon \beta_n)\psi_n$:
$$-\frac{d}{d\epsilon}\Big|_{\epsilon=0}
  \text{defectFormV}_{b_n, V_n^{(0)}}(A, e^{\epsilon\beta_n}\psi_n)
  = \partial_\xi \mathrm{Tr}(\beta_n V_n)
    - \mathrm{Tr}\big(\beta_n (\partial_\xi V_n - [V_n, A_\xi(\cdot, b_n)])\big).$$
-/
theorem deriv_defectFormV_exp_at_zero {N : ℕ} (x : ℂ) (V₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    {ψ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {β : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hψ : ContDiff ℝ 2 (fun t ↦ (ψ t).1))
    (hψinv : Differentiable ℝ (fun t ↦ (ψ t)⁻¹.1))
    (hβ : ContDiff ℝ 2 β) (s : Worldsheet) :
    HasDerivAt
      (fun ε : ℝ ↦ -defectFormV x V₀ A (fun t ↦ expGL (ε • β t) * ψ t) s worldsheetBasis)
      (partialXi (fun t ↦ Matrix.trace (β t * adjointOrbit (ψ t) V₀)) s -
        Matrix.trace (β s *
          (partialXi (fun t ↦ adjointOrbit (ψ t) V₀) s -
            (adjointOrbit (ψ s) V₀ * A (defectEmbed x s) ![Pi.single ξIdx 1] -
              A (defectEmbed x s) ![Pi.single ξIdx 1] * adjointOrbit (ψ s) V₀)))) 0 := by
  let Aξ := A (defectEmbed x s) ![Pi.single ξIdx 1]
  let V (t : Worldsheet) := adjointOrbit (ψ t) V₀
  have hψ1 : Differentiable ℝ (fun t ↦ (ψ t).1) := (hψ.of_le one_le_two).differentiable one_ne_zero
  have hβ1 : Differentiable ℝ β := (hβ.of_le one_le_two).differentiable one_ne_zero
  have hd_inv : HasDerivAt (fun ε : ℝ ↦ (expGL (ε • β s) * ψ s)⁻¹.1) (-(ψ s)⁻¹.1 * β s) 0 := by
    have heq : (fun ε : ℝ ↦ (expGL (ε • β s) * ψ s)⁻¹.1) =
        fun ε : ℝ ↦ (ψ s)⁻¹.1 * (expGL ((-ε) • β s)).1 := by
      ext ε i j
      simp only [mul_inv_rev, Units.val_mul]
      have hneg : (expGL (ε • β s))⁻¹.1 = (expGL ((-ε) • β s)).1 := by
        simp [expGL, neg_smul]
      rw [hneg]
    rw [heq]
    have hneg_d := (hasDerivAt_expGL_smul (β s)).scomp_of_eq (0 : ℝ)
      (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
    have h1 := hasDerivAt_const_matMul (ψ s)⁻¹.1 hneg_d
    simpa [Matrix.mul_neg, Matrix.neg_mul] using h1
  have hd_val : HasDerivAt (fun ε : ℝ ↦ (expGL (ε • β s) * ψ s).1) (β s * (ψ s).1) 0 := by
    simpa using hasDerivAt_matMul_const (hasDerivAt_expGL_smul (β s)) (ψ s).1
  have hd_part : HasDerivAt
      (fun ε : ℝ ↦ partialXi (fun t ↦ (expGL (ε • β t) * ψ t).1) s)
      (partialXi β s * (ψ s).1 + β s * partialXi (fun t ↦ (ψ t).1) s) 0 :=
    hasDerivAt_expGL_mul_partial_at_zero hψ hβ s worldsheetXi
  have hd_inner : HasDerivAt
      (fun ε : ℝ ↦ partialXi (fun t ↦ (expGL (ε • β t) * ψ t).1) s +
        Aξ * (expGL (ε • β s) * ψ s).1)
      ((partialXi β s * (ψ s).1 + β s * partialXi (fun t ↦ (ψ t).1) s) +
        Aξ * (β s * (ψ s).1)) 0 :=
    hd_part.add (hasDerivAt_const_matMul Aξ hd_val)
  have hd_prod := hasDerivAt_matMul_const (hasDerivAt_matMul hd_inv hd_inner) V₀
  have hd_tr := hasDerivAt_matrix_trace hd_prod
  have hfn_eq :
      (fun ε : ℝ ↦ -defectFormV x V₀ A (fun t ↦ expGL (ε • β t) * ψ t) s worldsheetBasis) =
      fun ε : ℝ ↦ Matrix.trace ((expGL (ε • β s) * ψ s)⁻¹.1 *
        (partialXi (fun t ↦ (expGL (ε • β t) * ψ t).1) s +
          Aξ * (expGL (ε • β s) * ψ s).1) * V₀) := by
    funext ε
    rw [defectFormV_worldsheetBasis_eq]
    simp [Aξ]
  rw [hfn_eq]
  have hd_V (t : Worldsheet) : DifferentiableAt ℝ V t :=
    differentiableAt_matrix_mul
      (differentiableAt_matrix_mul (hψ1 t) (differentiableAt_const V₀)) (hψinv t)
  have hpart_tr : partialXi (fun t ↦ Matrix.trace (β t * V t)) s =
      Matrix.trace (partialXi β s * V s + β s * partialXi V s) := by
    simp only [partialXi_def]
    rw [fderiv_matrix_trace_apply (differentiableAt_matrix_mul (hβ1 s) (hd_V s)) worldsheetXi,
      fderiv_matrix_mul_apply (hβ1 s) (hd_V s) worldsheetXi, add_comm]
    rfl
  refine hd_tr.congr_deriv ?_
  rw [hpart_tr]
  simp only [zero_smul, expGL_zero, one_mul, V, adjointOrbit_def]
  have h1' : Matrix.trace (-(ψ s)⁻¹.1 * β s *
      (partialXi (fun t ↦ (ψ t).1) s + Aξ * (ψ s).1) * V₀) =
      -(Matrix.trace (β s * (partialXi (fun t ↦ (ψ t).1) s * V₀ * (ψ s)⁻¹.1)) +
        Matrix.trace (β s * (Aξ * ((ψ s).1 * V₀ * (ψ s)⁻¹.1)))) := by
    have htmp :
        -(ψ s)⁻¹.1 * β s * (partialXi (fun t ↦ (ψ t).1) s + Aξ * (ψ s).1) * V₀ =
          -((ψ s)⁻¹.1 * (β s * (partialXi (fun t ↦ (ψ t).1) s + Aξ * (ψ s).1) * V₀)) := by
      simp [Matrix.mul_assoc]
    rw [htmp, Matrix.trace_neg, Matrix.trace_mul_comm]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc]
  have h2 : Matrix.trace ((ψ s)⁻¹.1 *
      (partialXi β s * (ψ s).1 + β s * partialXi (fun t ↦ (ψ t).1) s +
        Aξ * (β s * (ψ s).1)) * V₀) =
      Matrix.trace (partialXi β s * ((ψ s).1 * V₀ * (ψ s)⁻¹.1)) +
        Matrix.trace (β s * (partialXi (fun t ↦ (ψ t).1) s * V₀ * (ψ s)⁻¹.1)) +
        Matrix.trace (β s * (((ψ s).1 * V₀ * (ψ s)⁻¹.1) * Aξ)) := by
    have hc1 : Matrix.trace ((ψ s)⁻¹.1 * (partialXi β s * (ψ s).1 * V₀)) =
        Matrix.trace (partialXi β s * ((ψ s).1 * V₀ * (ψ s)⁻¹.1)) := by
      rw [Matrix.trace_mul_comm]; congr 1; simp [Matrix.mul_assoc]
    have hc2 : Matrix.trace ((ψ s)⁻¹.1 * (β s * partialXi (fun t ↦ (ψ t).1) s * V₀)) =
        Matrix.trace (β s * (partialXi (fun t ↦ (ψ t).1) s * V₀ * (ψ s)⁻¹.1)) := by
      rw [Matrix.trace_mul_comm]; congr 1; simp [Matrix.mul_assoc]
    have hc3 : Matrix.trace ((ψ s)⁻¹.1 * (Aξ * (β s * (ψ s).1) * V₀)) =
        Matrix.trace (β s * (((ψ s).1 * V₀ * (ψ s)⁻¹.1) * Aξ)) := by
      calc
        Matrix.trace ((ψ s)⁻¹.1 * (Aξ * (β s * (ψ s).1) * V₀))
            = Matrix.trace (((ψ s)⁻¹.1 * Aξ) * (β s * ((ψ s).1 * V₀))) := by
              congr 1; simp [Matrix.mul_assoc]
        _ = Matrix.trace ((β s * ((ψ s).1 * V₀)) * ((ψ s)⁻¹.1 * Aξ)) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (β s * (((ψ s).1 * V₀ * (ψ s)⁻¹.1) * Aξ)) := by
              congr 1; simp [Matrix.mul_assoc]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc] at hc1 hc2 hc3 ⊢
    rw [hc1, hc2, hc3]
  rw [Matrix.add_mul, Matrix.trace_add, h1', h2]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.mul_sub, Matrix.mul_assoc]
  abel

private lemma integral_worldsheet_partial_real {f : Worldsheet → ℝ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin 2) :
    Integrable (fun s : Worldsheet ↦ fderiv ℝ f s (worldsheetBasis i)) ∧
      (∫ s : Worldsheet, fderiv ℝ f s (worldsheetBasis i)) = 0 := by
  let j : Fin 2 := if i = 0 then 1 else 0
  let sgn : ℝ := if i = 0 then 1 else -1
  let e_j : Worldsheet [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ Worldsheet ℝ (0 : Fin 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j)
  let ω : Worldsheet → Worldsheet [⋀^Fin 1]→L[ℝ] ℝ := fun s ↦ f s • e_j
  have hωCD : ContDiff ℝ 1 ω := hf.smul contDiff_const
  have hωCS : HasCompactSupport ω := hc.mono fun s hs h0 ↦ hs (by simp [ω, h0])
  have hr := worldsheetBasis.integral_extDeriv_eq_zero hωCD hωCS
  have hhaar : worldsheetBasis.addHaar = (volume : Measure Worldsheet) :=
    Module.Basis.addHaar_basisFun (Fin 2)
  rw [hhaar] at hr
  have hext (s : Worldsheet) : extDeriv ω s worldsheetBasis =
      sgn * fderiv ℝ f s (worldsheetBasis i) := by
    have hb : (⇑worldsheetBasis : Fin 2 → Worldsheet) = ![worldsheetEta, worldsheetXi] := by
      ext k; fin_cases k <;> simp [worldsheetEta_def, worldsheetXi_def]
    have hfd : fderiv ℝ ω s = (fderiv ℝ f s).smulRight e_j :=
      (hf.differentiable one_ne_zero s).hasFDerivAt.smul_const e_j |>.fderiv
    have hej (v : Fin 1 → Worldsheet) : e_j v = v 0 j := rfl
    rw [hb]
    fin_cases i
    · have hj : j = 1 := rfl
      have hsgn : sgn = 1 := rfl
      simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hfd,
        Fin.sum_univ_two, hej, hj, hsgn, worldsheetEta_def, worldsheetXi_def, Fin.removeNth]
    · have hj : j = 0 := rfl
      have hsgn : sgn = -1 := rfl
      simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hfd,
        Fin.sum_univ_two, hej, hj, hsgn, worldsheetEta_def, worldsheetXi_def, Fin.removeNth]
  have hsgn_ne : sgn ≠ 0 := by fin_cases i <;> norm_num [sgn]
  have hint : Integrable (fun s : Worldsheet ↦ fderiv ℝ f s (worldsheetBasis i)) := by
    have h1 := (hr.1.congr (Filter.Eventually.of_forall hext)).const_mul sgn⁻¹
    refine h1.congr (Filter.Eventually.of_forall fun s ↦ ?_)
    simp [hsgn_ne]
  refine ⟨hint, ?_⟩
  have h0 : (∫ s : Worldsheet, sgn * fderiv ℝ f s (worldsheetBasis i)) = 0 := by
    simpa [hext] using hr.2
  rw [integral_const_mul, mul_eq_zero] at h0
  exact h0.resolve_left hsgn_ne

/-- Worldsheet divergence theorem along $\partial_\eta$ and $\partial_\xi$: for any $C^1$
compactly supported function $f : \Sigma \to \mathbb{C}$, $\int_\Sigma \partial_\eta f = 0$ and
$\int_\Sigma \partial_\xi f = 0$. -/
theorem integral_worldsheet_partial_eq_zero {f : Worldsheet → ℂ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (Integrable (partialEta f) ∧ (∫ s : Worldsheet, partialEta f s) = 0) ∧
    (Integrable (partialXi f) ∧ (∫ s : Worldsheet, partialXi f s) = 0) := by
  let fRe : Worldsheet → ℝ := fun s ↦ (f s).re
  let fIm : Worldsheet → ℝ := fun s ↦ (f s).im
  have hReCD : ContDiff ℝ 1 fRe := Complex.reCLM.contDiff.comp hf
  have hImCD : ContDiff ℝ 1 fIm := Complex.imCLM.contDiff.comp hf
  have hReCS : HasCompactSupport fRe := hc.comp_left Complex.zero_re
  have hImCS : HasCompactSupport fIm := hc.comp_left Complex.zero_im
  have hdiff : ∀ s : Worldsheet, DifferentiableAt ℝ f s := hf.differentiable one_ne_zero
  have hdRe (s : Worldsheet) (v : Worldsheet) :
      fderiv ℝ fRe s v = (fderiv ℝ f s v).re :=
    ((Complex.reCLM.hasFDerivAt.comp s (hdiff s).hasFDerivAt).fderiv) ▸ rfl
  have hdIm (s : Worldsheet) (v : Worldsheet) :
      fderiv ℝ fIm s v = (fderiv ℝ f s v).im :=
    ((Complex.imCLM.hasFDerivAt.comp s (hdiff s).hasFDerivAt).fderiv) ▸ rfl
  have haxis (i : Fin 2) :
      Integrable (fun s : Worldsheet ↦ fderiv ℝ f s (worldsheetBasis i)) ∧
        (∫ s : Worldsheet, fderiv ℝ f s (worldsheetBasis i)) = 0 := by
    obtain ⟨h1, h2⟩ := integral_worldsheet_partial_real hReCD hReCS i
    obtain ⟨h3, h4⟩ := integral_worldsheet_partial_real hImCD hImCS i
    have hint : Integrable (fun s : Worldsheet ↦ fderiv ℝ f s (worldsheetBasis i)) := by
      have hsum := (h1.ofReal).add ((h3.ofReal).mul_const Complex.I)
      refine hsum.congr (Filter.Eventually.of_forall fun s ↦ ?_)
      change ((fderiv ℝ fRe s (worldsheetBasis i) : ℝ) : ℂ) +
          ((fderiv ℝ fIm s (worldsheetBasis i) : ℝ) : ℂ) * Complex.I =
        fderiv ℝ f s (worldsheetBasis i)
      rw [hdRe, hdIm]
      exact Complex.re_add_im _
    refine ⟨hint, ?_⟩
    apply Complex.ext
    · have hre_eq : (fun s : Worldsheet ↦ RCLike.re (fderiv ℝ f s (worldsheetBasis i))) =
          fun s ↦ fderiv ℝ fRe s (worldsheetBasis i) := funext fun s ↦ (hdRe s _).symm
      change RCLike.re (∫ s : Worldsheet, fderiv ℝ f s (worldsheetBasis i)) = 0
      rw [← integral_re hint, hre_eq, h2]
    · have him_eq : (fun s : Worldsheet ↦ RCLike.im (fderiv ℝ f s (worldsheetBasis i))) =
          fun s ↦ fderiv ℝ fIm s (worldsheetBasis i) := funext fun s ↦ (hdIm s _).symm
      change RCLike.im (∫ s : Worldsheet, fderiv ℝ f s (worldsheetBasis i)) = 0
      rw [← integral_im hint, him_eq, h4]
  have hb0 : worldsheetBasis 0 = worldsheetEta := by
    ext k; fin_cases k <;> simp [worldsheetEta_def]
  have hb1 : worldsheetBasis 1 = worldsheetXi := by
    ext k; fin_cases k <;> simp [worldsheetXi_def]
  have h0 := haxis 0
  have h1 := haxis 1
  simp only [hb0] at h0
  simp only [hb1] at h1
  exact ⟨h0, h1⟩

private lemma hasDerivAt_expGL_mul_partial_at {N : ℕ}
    {φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {α : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hφ : ContDiff ℝ 2 (fun t ↦ (φ t).1))
    (hα : ContDiff ℝ 2 α) (ε : ℝ) (s v : Worldsheet) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ (fun y ↦ (expGL (t • α y) * φ y).1) s v)
      (fderiv ℝ α s v * (expGL (ε • α s) * φ s).1 +
        α s * fderiv ℝ (fun y ↦ (expGL (ε • α y) * φ y).1) s v) ε := by
  let φ_ε : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ :=
    fun y ↦ expGL (ε • α y) * φ y
  have hφ_ε : ContDiff ℝ 2 (fun y ↦ (φ_ε y).1) :=
    contDiff_matMul (contDiff_expGL ((contDiff_const (c := ε)).smul hα)) hφ
  have hshift : (fun t : ℝ ↦ fderiv ℝ (fun y ↦ (expGL (t • α y) * φ y).1) s v) =
      fun t : ℝ ↦ fderiv ℝ (fun y ↦ (expGL ((t - ε) • α y) * φ_ε y).1) s v := by
    funext t
    have hfn : (fun y ↦ (expGL (t • α y) * φ y).1) =
        fun y ↦ (expGL ((t - ε) • α y) * φ_ε y).1 := by
      funext y
      have hcomm : Commute ((t - ε) • α y) (ε • α y) :=
        (Commute.refl (α y)).smul_left _ |>.smul_right _
      have hexp := Matrix.exp_add_of_commute ((t - ε) • α y) (ε • α y) hcomm
      have hadd : (t - ε) • α y + ε • α y = t • α y := by rw [← add_smul, sub_add_cancel]
      rw [hadd] at hexp
      simp only [φ_ε, Units.val_mul, ← Matrix.mul_assoc]
      exact congrArg (· * (φ y).1) hexp
    rw [hfn]
  rw [hshift]
  have hd0 := (hasDerivAt_expGL_mul_partial_at_zero hφ_ε hα s v).scomp_of_eq ε
    ((hasDerivAt_id ε).sub_const ε) (sub_self ε).symm
  refine hd0.congr_deriv ?_
  change (1 : ℝ) • (fderiv ℝ α s v * (φ_ε s).1 + α s * fderiv ℝ (fun y ↦ (φ_ε y).1) s v) = _
  rw [one_smul]

private lemma hasDerivAt_integral_compact_perturbation
    {f : ℝ → Worldsheet → ℂ} {f' : ℝ → Worldsheet → ℂ}
    {K : Set Worldsheet} (hK : IsCompact K)
    (hf0 : Integrable (f 0))
    (hf_cont : Continuous (Function.uncurry f))
    (hf'_supp : ∀ ε : ℝ, ∀ s ∉ K, f' ε s = 0)
    (hf'_cont : Continuous (Function.uncurry f'))
    (hderiv : ∀ ε ∈ Metric.ball (0 : ℝ) 1, ∀ s : Worldsheet,
      HasDerivAt (fun t ↦ f t s) (f' ε s) ε) :
    HasDerivAt (fun ε : ℝ ↦ ∫ s : Worldsheet, f ε s) (∫ s : Worldsheet, f' 0 s) 0 := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ))).prod hK).bddAbove_image
    (continuous_norm.comp hf'_cont).continuousOn
  let bound : Worldsheet → ℝ := K.indicator (fun _ ↦ max M 0)
  have hbound_int : Integrable bound :=
    (integrable_indicator_iff hK.measurableSet).mpr (continuousOn_const.integrableOn_compact hK)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := f') (bound := bound)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Filter.Eventually.of_forall fun ε ↦
      (hf_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    hf0
    (hf'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ε hε ↦ ?_)
    hbound_int
    (Filter.Eventually.of_forall fun s ε hε ↦ hderiv ε hε s)).2
  by_cases hs : s ∈ K
  · have habs : |ε| ≤ 1 := le_of_lt (by simpa [Real.dist_eq] using hε)
    have hεIcc : ε ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [abs_le.mp habs], by linarith [abs_le.mp habs]⟩
    have hle : ‖f' ε s‖ ≤ M := hM ⟨(ε, s), ⟨hεIcc, hs⟩, rfl⟩
    dsimp [bound]
    rw [Set.indicator_of_mem hs]
    exact le_max_of_le_left hle
  · simp [bound, hs, hf'_supp ε s hs]

private noncomputable def defectVariationIntegrandU {N : ℕ}
    (a_pt : ℂ) (U₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (α : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (ε : ℝ) (s : Worldsheet) : ℂ :=
  -defectFormU a_pt U₀ A (fun t ↦ expGL (ε • α t) * φ t) s worldsheetBasis

private noncomputable def defectVariationDerivU {N : ℕ}
    (a_pt : ℂ) (U₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (α : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (ε : ℝ) (s : Worldsheet) : ℂ :=
  Matrix.trace (-((-(expGL (ε • α s) * φ s)⁻¹.1 * α s) *
    (partialEta (fun t ↦ (expGL (ε • α t) * φ t).1) s +
      A (defectEmbed a_pt s) ![Pi.single ηIdx 1] * (expGL (ε • α s) * φ s).1) * U₀ +
    (expGL (ε • α s) * φ s)⁻¹.1 *
      ((partialEta α s * (expGL (ε • α s) * φ s).1 +
          α s * partialEta (fun t ↦ (expGL (ε • α t) * φ t).1) s) +
        A (defectEmbed a_pt s) ![Pi.single ηIdx 1] * (α s * (expGL (ε • α s) * φ s).1)) * U₀))

private noncomputable def defectVariationIntegrandV {N : ℕ}
    (b_pt : ℂ) (V₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (ψ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (β : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (ε : ℝ) (s : Worldsheet) : ℂ :=
  -defectFormV b_pt V₀ A (fun t ↦ expGL (ε • β t) * ψ t) s worldsheetBasis

private noncomputable def defectVariationDerivV {N : ℕ}
    (b_pt : ℂ) (V₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (ψ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (β : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (ε : ℝ) (s : Worldsheet) : ℂ :=
  Matrix.trace ((-(expGL (ε • β s) * ψ s)⁻¹.1 * β s) *
    (partialXi (fun t ↦ (expGL (ε • β t) * ψ t).1) s +
      A (defectEmbed b_pt s) ![Pi.single ξIdx 1] * (expGL (ε • β s) * ψ s).1) * V₀ +
    (expGL (ε • β s) * ψ s)⁻¹.1 *
      ((partialXi β s * (expGL (ε • β s) * ψ s).1 +
          β s * partialXi (fun t ↦ (expGL (ε • β t) * ψ t).1) s) +
        A (defectEmbed b_pt s) ![Pi.single ξIdx 1] * (β s * (expGL (ε • β s) * ψ s).1)) * V₀)

private lemma hasDerivAt_defectVariationIntegrandU {N : ℕ}
    (a_pt : ℂ) (U₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (α : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (hφ : ContDiff ℝ 2 (fun s ↦ (φ s).1)) (hα : ContDiff ℝ 2 α)
    (ε : ℝ) (s : Worldsheet) :
    HasDerivAt (fun t ↦ defectVariationIntegrandU a_pt U₀ A φ α t s)
      (defectVariationDerivU a_pt U₀ A φ α ε s) ε := by
  let Aη := A (defectEmbed a_pt s) ![Pi.single ηIdx 1]
  have hd_inv : HasDerivAt (fun t : ℝ ↦ (expGL (t • α s) * φ s)⁻¹.1)
      (-(expGL (ε • α s) * φ s)⁻¹.1 * α s) ε := by
    have heq : (fun t : ℝ ↦ (expGL (t • α s) * φ s)⁻¹.1) =
        fun t : ℝ ↦ (φ s)⁻¹.1 * (expGL ((-t) • α s)).1 := by
      funext t
      simp only [mul_inv_rev, Units.val_mul]
      have hneg : (expGL (t • α s))⁻¹.1 = (expGL ((-t) • α s)).1 := by simp [expGL, neg_smul]
      rw [hneg]
    rw [heq]
    have h1 := hasDerivAt_const_matMul (φ s)⁻¹.1
      ((hasDerivAt_expGL_smul_at (α s) (-ε)).scomp ε (hasDerivAt_neg ε))
    refine h1.congr_deriv ?_
    have hneg : (expGL (ε • α s))⁻¹.1 = (expGL ((-ε) • α s)).1 := by simp [expGL, neg_smul]
    have hcomm : α s * (expGL ((-ε) • α s)).1 = (expGL ((-ε) • α s)).1 * α s :=
      ((Commute.refl (α s)).smul_right (-ε)).exp_right
    change (φ s)⁻¹.1 * ((-1 : ℝ) • (α s * (expGL ((-ε) • α s)).1)) =
      -(expGL (ε • α s) * φ s)⁻¹.1 * α s
    rw [neg_one_smul, Matrix.mul_neg, hcomm]
    simp only [mul_inv_rev, Units.val_mul, hneg, Matrix.neg_mul, Matrix.mul_assoc]
  have hd_val : HasDerivAt (fun t : ℝ ↦ (expGL (t • α s) * φ s).1)
      (α s * (expGL (ε • α s) * φ s).1) ε := by
    simpa [Units.val_mul, Matrix.mul_assoc] using
      hasDerivAt_matMul_const (hasDerivAt_expGL_smul_at (α s) ε) (φ s).1
  have hd_part : HasDerivAt
      (fun t : ℝ ↦ partialEta (fun y ↦ (expGL (t • α y) * φ y).1) s)
      (partialEta α s * (expGL (ε • α s) * φ s).1 +
        α s * partialEta (fun y ↦ (expGL (ε • α y) * φ y).1) s) ε :=
    hasDerivAt_expGL_mul_partial_at hφ hα ε s worldsheetEta
  have hd_prod := (hasDerivAt_matMul_const
    (hasDerivAt_matMul hd_inv (hd_part.add (hasDerivAt_const_matMul Aη hd_val))) U₀).neg
  have hd_tr := hasDerivAt_matrix_trace hd_prod
  have hfeq : (fun t ↦ defectVariationIntegrandU a_pt U₀ A φ α t s) = fun t ↦ Matrix.trace
      (-((expGL (t • α s) * φ s)⁻¹.1 *
        (partialEta (fun y ↦ (expGL (t • α y) * φ y).1) s +
          Aη * (expGL (t • α s) * φ s).1) * U₀)) := by
    funext t
    simp [defectVariationIntegrandU, defectFormU_worldsheetBasis_eq, Aη, Matrix.trace_neg]
  rw [hfeq]
  refine hd_tr.congr_deriv ?_
  dsimp only [defectVariationDerivU, Aη]
  simp only [Pi.add_apply, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc]

private lemma hasDerivAt_defectVariationIntegrandV {N : ℕ}
    (b_pt : ℂ) (V₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (ψ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (β : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (hψ : ContDiff ℝ 2 (fun s ↦ (ψ s).1)) (hβ : ContDiff ℝ 2 β)
    (ε : ℝ) (s : Worldsheet) :
    HasDerivAt (fun t ↦ defectVariationIntegrandV b_pt V₀ A ψ β t s)
      (defectVariationDerivV b_pt V₀ A ψ β ε s) ε := by
  let Aξ := A (defectEmbed b_pt s) ![Pi.single ξIdx 1]
  have hd_inv : HasDerivAt (fun t : ℝ ↦ (expGL (t • β s) * ψ s)⁻¹.1)
      (-(expGL (ε • β s) * ψ s)⁻¹.1 * β s) ε := by
    have heq : (fun t : ℝ ↦ (expGL (t • β s) * ψ s)⁻¹.1) =
        fun t : ℝ ↦ (ψ s)⁻¹.1 * (expGL ((-t) • β s)).1 := by
      funext t
      simp only [mul_inv_rev, Units.val_mul]
      have hneg : (expGL (t • β s))⁻¹.1 = (expGL ((-t) • β s)).1 := by simp [expGL, neg_smul]
      rw [hneg]
    rw [heq]
    have h1 := hasDerivAt_const_matMul (ψ s)⁻¹.1
      ((hasDerivAt_expGL_smul_at (β s) (-ε)).scomp ε (hasDerivAt_neg ε))
    refine h1.congr_deriv ?_
    have hneg : (expGL (ε • β s))⁻¹.1 = (expGL ((-ε) • β s)).1 := by simp [expGL, neg_smul]
    have hcomm : β s * (expGL ((-ε) • β s)).1 = (expGL ((-ε) • β s)).1 * β s :=
      ((Commute.refl (β s)).smul_right (-ε)).exp_right
    change (ψ s)⁻¹.1 * ((-1 : ℝ) • (β s * (expGL ((-ε) • β s)).1)) =
      -(expGL (ε • β s) * ψ s)⁻¹.1 * β s
    rw [neg_one_smul, Matrix.mul_neg, hcomm]
    simp only [mul_inv_rev, Units.val_mul, hneg, Matrix.neg_mul, Matrix.mul_assoc]
  have hd_val : HasDerivAt (fun t : ℝ ↦ (expGL (t • β s) * ψ s).1)
      (β s * (expGL (ε • β s) * ψ s).1) ε := by
    simpa [Units.val_mul, Matrix.mul_assoc] using
      hasDerivAt_matMul_const (hasDerivAt_expGL_smul_at (β s) ε) (ψ s).1
  have hd_part : HasDerivAt
      (fun t : ℝ ↦ partialXi (fun y ↦ (expGL (t • β y) * ψ y).1) s)
      (partialXi β s * (expGL (ε • β s) * ψ s).1 +
        β s * partialXi (fun y ↦ (expGL (ε • β y) * ψ y).1) s) ε :=
    hasDerivAt_expGL_mul_partial_at hψ hβ ε s worldsheetXi
  have hd_prod := hasDerivAt_matMul_const
    (hasDerivAt_matMul hd_inv (hd_part.add (hasDerivAt_const_matMul Aξ hd_val))) V₀
  have hd_tr := hasDerivAt_matrix_trace hd_prod
  have hfeq : (fun t ↦ defectVariationIntegrandV b_pt V₀ A ψ β t s) = fun t ↦ Matrix.trace
      ((expGL (t • β s) * ψ s)⁻¹.1 *
        (partialXi (fun y ↦ (expGL (t • β y) * ψ y).1) s +
          Aξ * (expGL (t • β s) * ψ s).1) * V₀) := by
    funext t
    simp [defectVariationIntegrandV, defectFormV_worldsheetBasis_eq, Aξ]
  rw [hfeq]
  refine hd_tr.congr_deriv ?_
  dsimp only [defectVariationDerivV, Aξ]
  simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_assoc]

private lemma integral_defectVariationDerivU_at_zero {N : ℕ}
    (a_pt : ℂ) (U₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (α : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (hφ : ContDiff ℝ 2 (fun s ↦ (φ s).1))
    (hφinv : ContDiff ℝ 1 (fun s ↦ (φ s)⁻¹.1))
    (hα : ContDiff ℝ 2 α) (hcα : HasCompactSupport α)
    (hf'0_cont : Continuous (defectVariationDerivU a_pt U₀ A φ α 0))
    (hf'0_supp : ∀ s ∉ tsupport α, defectVariationDerivU a_pt U₀ A φ α 0 s = 0) :
    (∫ s : Worldsheet, defectVariationDerivU a_pt U₀ A φ α 0 s) =
      ∫ s : Worldsheet,
        Matrix.trace (α s *
          (partialEta (fun t ↦ adjointOrbit (φ t) U₀) s -
            (adjointOrbit (φ s) U₀ * A (defectEmbed a_pt s) ![Pi.single ηIdx 1] -
              A (defectEmbed a_pt s) ![Pi.single ηIdx 1] * adjointOrbit (φ s) U₀))) := by
  let tot := partialEta (fun t ↦ Matrix.trace (α t * adjointOrbit (φ t) U₀))
  let rhs : Worldsheet → ℂ := fun s ↦ Matrix.trace (α s *
    (partialEta (fun t ↦ adjointOrbit (φ t) U₀) s -
      (adjointOrbit (φ s) U₀ * A (defectEmbed a_pt s) ![Pi.single ηIdx 1] -
        A (defectEmbed a_pt s) ![Pi.single ηIdx 1] * adjointOrbit (φ s) U₀)))
  have hpt (s : Worldsheet) : defectVariationDerivU a_pt U₀ A φ α 0 s = (-tot + rhs) s :=
    (hasDerivAt_defectVariationIntegrandU a_pt U₀ A φ α hφ hα 0 s).unique
      (deriv_defectFormU_exp_at_zero a_pt U₀ A hφ (hφinv.differentiable one_ne_zero) hα s)
  have htot_cd : ContDiff ℝ 1
      (fun t : Worldsheet ↦ Matrix.trace (α t * adjointOrbit (φ t) U₀)) :=
    contDiff_matrix_trace (contDiff_matMul (hα.of_le one_le_two)
      (contDiff_matMul (contDiff_matMul (hφ.of_le one_le_two) contDiff_const) hφinv))
  have htot_cs : HasCompactSupport
      (fun t : Worldsheet ↦ Matrix.trace (α t * adjointOrbit (φ t) U₀)) :=
    hcα.mono fun t ↦ mt fun (ht : α t = 0) ↦ by simp [ht]
  obtain ⟨⟨hint_tot, hzero_tot⟩, _⟩ := integral_worldsheet_partial_eq_zero htot_cd htot_cs
  have hint_f'0 : Integrable (defectVariationDerivU a_pt U₀ A φ α 0) :=
    hf'0_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcα fun s hs ↦
        by_contra fun hns ↦ hs (hf'0_supp s hns))
  have hint_rhs : Integrable rhs := by
    refine (hint_f'0.add hint_tot).congr (Filter.Eventually.of_forall fun s ↦ ?_)
    change defectVariationDerivU a_pt U₀ A φ α 0 s + tot s = rhs s
    rw [hpt s]; simp [Pi.add_apply]
  have hneg_zero : (∫ s : Worldsheet, (-tot) s) = 0 := by
    change (∫ s : Worldsheet, -(tot s)) = 0
    rw [integral_neg, hzero_tot, neg_zero]
  calc
    (∫ s : Worldsheet, defectVariationDerivU a_pt U₀ A φ α 0 s)
      = ∫ s : Worldsheet, (-tot + rhs) s := integral_congr_ae (ae_of_all _ hpt)
    _ = (∫ s : Worldsheet, (-tot) s) + ∫ s : Worldsheet, rhs s :=
          integral_add hint_tot.neg hint_rhs
    _ = 0 + ∫ s : Worldsheet, rhs s := by rw [hneg_zero]
    _ = ∫ s : Worldsheet, rhs s := zero_add _

private lemma integral_defectVariationDerivV_at_zero {N : ℕ}
    (b_pt : ℂ) (V₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (ψ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (β : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (hψ : ContDiff ℝ 2 (fun s ↦ (ψ s).1))
    (hψinv : ContDiff ℝ 1 (fun s ↦ (ψ s)⁻¹.1))
    (hβ : ContDiff ℝ 2 β) (hcβ : HasCompactSupport β)
    (hf'0_cont : Continuous (defectVariationDerivV b_pt V₀ A ψ β 0))
    (hf'0_supp : ∀ s ∉ tsupport β, defectVariationDerivV b_pt V₀ A ψ β 0 s = 0) :
    (∫ s : Worldsheet, defectVariationDerivV b_pt V₀ A ψ β 0 s) =
      -∫ s : Worldsheet,
        Matrix.trace (β s *
          (partialXi (fun t ↦ adjointOrbit (ψ t) V₀) s -
            (adjointOrbit (ψ s) V₀ * A (defectEmbed b_pt s) ![Pi.single ξIdx 1] -
              A (defectEmbed b_pt s) ![Pi.single ξIdx 1] * adjointOrbit (ψ s) V₀))) := by
  let tot := partialXi (fun t ↦ Matrix.trace (β t * adjointOrbit (ψ t) V₀))
  let rhs : Worldsheet → ℂ := fun s ↦ Matrix.trace (β s *
    (partialXi (fun t ↦ adjointOrbit (ψ t) V₀) s -
      (adjointOrbit (ψ s) V₀ * A (defectEmbed b_pt s) ![Pi.single ξIdx 1] -
        A (defectEmbed b_pt s) ![Pi.single ξIdx 1] * adjointOrbit (ψ s) V₀)))
  have hpt (s : Worldsheet) : defectVariationDerivV b_pt V₀ A ψ β 0 s = (tot - rhs) s :=
    (hasDerivAt_defectVariationIntegrandV b_pt V₀ A ψ β hψ hβ 0 s).unique
      (deriv_defectFormV_exp_at_zero b_pt V₀ A hψ (hψinv.differentiable one_ne_zero) hβ s)
  have htot_cd : ContDiff ℝ 1
      (fun t : Worldsheet ↦ Matrix.trace (β t * adjointOrbit (ψ t) V₀)) :=
    contDiff_matrix_trace (contDiff_matMul (hβ.of_le one_le_two)
      (contDiff_matMul (contDiff_matMul (hψ.of_le one_le_two) contDiff_const) hψinv))
  have htot_cs : HasCompactSupport
      (fun t : Worldsheet ↦ Matrix.trace (β t * adjointOrbit (ψ t) V₀)) :=
    hcβ.mono fun t ↦ mt fun (ht : β t = 0) ↦ by simp [ht]
  obtain ⟨_, ⟨hint_tot, hzero_tot⟩⟩ := integral_worldsheet_partial_eq_zero htot_cd htot_cs
  have hint_f'0 : Integrable (defectVariationDerivV b_pt V₀ A ψ β 0) :=
    hf'0_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hcβ fun s hs ↦
        by_contra fun hns ↦ hs (hf'0_supp s hns))
  have hint_rhs : Integrable rhs := by
    refine (hint_tot.sub hint_f'0).congr (Filter.Eventually.of_forall fun s ↦ ?_)
    change tot s - defectVariationDerivV b_pt V₀ A ψ β 0 s = rhs s
    rw [hpt s]; simp [Pi.sub_apply]
  calc
    (∫ s : Worldsheet, defectVariationDerivV b_pt V₀ A ψ β 0 s)
      = ∫ s : Worldsheet, (tot - rhs) s := integral_congr_ae (ae_of_all _ hpt)
    _ = (∫ s : Worldsheet, tot s) - ∫ s : Worldsheet, rhs s :=
          integral_sub hint_tot hint_rhs
    _ = 0 - ∫ s : Worldsheet, rhs s := by rw [hzero_tot]
    _ = -∫ s : Worldsheet, rhs s := zero_sub _

private lemma continuous_fderiv_snd_prod {N : ℕ}
    {F : ℝ × Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hF : ContDiff ℝ 2 F) (w : Worldsheet) :
    Continuous (fun p : ℝ × Worldsheet ↦ fderiv ℝ (fun t ↦ F (p.1, t)) p.2 w) := by
  have heq : (fun p : ℝ × Worldsheet ↦ fderiv ℝ (fun t ↦ F (p.1, t)) p.2 w) =
      fun p : ℝ × Worldsheet ↦ fderiv ℝ F p (0, w) := by
    funext p
    let g : Worldsheet → ℝ × Worldsheet := fun t ↦ (p.1, t)
    have hg : HasFDerivAt g
        ((0 : Worldsheet →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Worldsheet)) p.2 :=
      (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2)
    have hc := ((hF.differentiable two_ne_zero) p).hasFDerivAt.comp p.2 hg
    have hcongr := DFunLike.congr_fun hc.fderiv w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      _root_.zero_apply, ContinuousLinearMap.id_apply] at hcongr
    exact hcongr
  rw [heq]
  exact ((hF.fderiv_right (m := 1) le_rfl).continuous.eval_const (0, w))

private lemma contDiff_expGL_mul_prod {N : ℕ}
    (φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (α : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (hφ : ContDiff ℝ 2 (fun s ↦ (φ s).1)) (hα : ContDiff ℝ 2 α) :
    ContDiff ℝ 2 (fun p : ℝ × Worldsheet ↦ (expGL (p.1 • α p.2) * φ p.2).1) :=
  contDiff_matMul (contDiff_expGL (contDiff_fst.smul (hα.comp contDiff_snd)))
    (hφ.comp contDiff_snd)

private lemma continuous_expGL_mul_inv_prod {N : ℕ}
    (φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (α : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (hφinv : ContDiff ℝ 1 (fun s ↦ (φ s)⁻¹.1)) (hα : ContDiff ℝ 2 α) :
    Continuous (fun p : ℝ × Worldsheet ↦ (expGL (p.1 • α p.2) * φ p.2)⁻¹.1) := by
  have hinv_eq : (fun p : ℝ × Worldsheet ↦ (expGL (p.1 • α p.2) * φ p.2)⁻¹.1) =
      fun p : ℝ × Worldsheet ↦ (φ p.2)⁻¹.1 * (expGL ((-p.1) • α p.2)).1 := by
    funext p; ext i j
    simp only [mul_inv_rev, Units.val_mul]
    have hneg : (expGL (p.1 • α p.2))⁻¹.1 = (expGL ((-p.1) • α p.2)).1 := by simp [expGL, neg_smul]
    rw [hneg]
  rw [hinv_eq]
  exact continuous_matMul (hφinv.continuous.comp continuous_snd)
    (contDiff_expGL (contDiff_fst.neg.smul (hα.comp contDiff_snd))).continuous

private lemma continuous_defectVariationDerivU {N : ℕ}
    (U₀ : Matrix (Fin N) (Fin N) ℂ)
    {g invg dgp A_w αw dαw : ℝ × Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hg : Continuous g) (hinvg : Continuous invg) (hdgp : Continuous dgp)
    (hA : Continuous A_w) (hα : Continuous αw) (hdα : Continuous dαw) :
    Continuous (fun p : ℝ × Worldsheet ↦ Matrix.trace (-((-invg p * αw p) *
      (dgp p + A_w p * g p) * U₀ + invg p *
      ((dαw p * g p + αw p * dgp p) + A_w p * (αw p * g p)) * U₀))) :=
  continuous_matrix_trace
    ((continuous_matMul (continuous_matMul (continuous_matMul hinvg.neg hα)
      (hdgp.add (continuous_matMul hA hg))) continuous_const).add
      (continuous_matMul (continuous_matMul hinvg
        (((continuous_matMul hdα hg).add (continuous_matMul hα hdgp)).add
          (continuous_matMul hA (continuous_matMul hα hg))))
        continuous_const)).neg

private lemma continuous_defectVariationDerivV {N : ℕ}
    (V₀ : Matrix (Fin N) (Fin N) ℂ)
    {g invg dgp A_w βw dβw : ℝ × Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hg : Continuous g) (hinvg : Continuous invg) (hdgp : Continuous dgp)
    (hA : Continuous A_w) (hβ : Continuous βw) (hdβ : Continuous dβw) :
    Continuous (fun p : ℝ × Worldsheet ↦ Matrix.trace ((-invg p * βw p) *
      (dgp p + A_w p * g p) * V₀ + invg p *
      ((dβw p * g p + βw p * dgp p) + A_w p * (βw p * g p)) * V₀)) :=
  continuous_matrix_trace
    ((continuous_matMul (continuous_matMul (continuous_matMul hinvg.neg hβ)
      (hdgp.add (continuous_matMul hA hg))) continuous_const).add
      (continuous_matMul (continuous_matMul hinvg
        (((continuous_matMul hdβ hg).add (continuous_matMul hβ hdgp)).add
          (continuous_matMul hA (continuous_matMul hβ hg))))
        continuous_const))

private lemma continuous_defectVariation_U {N : ℕ}
    (a_pt : ℂ) (U₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (α : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (hA_U : Continuous (fun s : Worldsheet ↦ A (defectEmbed a_pt s) ![Pi.single ηIdx 1]))
    (hφ : ContDiff ℝ 2 (fun s ↦ (φ s).1))
    (hφinv : ContDiff ℝ 1 (fun s ↦ (φ s)⁻¹.1))
    (hα : ContDiff ℝ 2 α) :
    Continuous (Function.uncurry (defectVariationIntegrandU a_pt U₀ A φ α)) ∧
      Continuous (Function.uncurry (defectVariationDerivU a_pt U₀ A φ α)) := by
  let Aη (s : Worldsheet) := A (defectEmbed a_pt s) ![Pi.single ηIdx 1]
  have hval_cd := contDiff_expGL_mul_prod φ α hφ hα
  have hinv_cont := continuous_expGL_mul_inv_prod φ α hφinv hα
  have hpart_cont := continuous_fderiv_snd_prod hval_cd worldsheetEta
  have hA_cont : Continuous (fun p : ℝ × Worldsheet ↦ Aη p.2) := hA_U.comp continuous_snd
  have hα_cont : Continuous (fun p : ℝ × Worldsheet ↦ α p.2) := hα.continuous.comp continuous_snd
  have hpα_cont : Continuous (fun p : ℝ × Worldsheet ↦ partialEta α p.2) :=
    ((hα.fderiv_right (m := 1) le_rfl).continuous.eval_const worldsheetEta).comp continuous_snd
  refine ⟨?_, ?_⟩
  · change Continuous (fun p : ℝ × Worldsheet ↦ defectVariationIntegrandU a_pt U₀ A φ α p.1 p.2)
    have hf_eq : (fun p : ℝ × Worldsheet ↦ defectVariationIntegrandU a_pt U₀ A φ α p.1 p.2) =
        fun p : ℝ × Worldsheet ↦ Matrix.trace (-((expGL (p.1 • α p.2) * φ p.2)⁻¹.1 *
          (partialEta (fun t ↦ (expGL (p.1 • α t) * φ t).1) p.2 +
            Aη p.2 * (expGL (p.1 • α p.2) * φ p.2).1) * U₀)) := by
      funext p
      simp [defectVariationIntegrandU, defectFormU_worldsheetBasis_eq, Aη, Matrix.trace_neg]
    rw [hf_eq]
    exact continuous_matrix_trace (continuous_matMul (continuous_matMul hinv_cont
      (hpart_cont.add (continuous_matMul hA_cont hval_cd.continuous))) continuous_const).neg
  · exact continuous_defectVariationDerivU U₀ hval_cd.continuous hinv_cont hpart_cont hA_cont
      hα_cont hpα_cont

private lemma continuous_defectVariation_V {N : ℕ}
    (b_pt : ℂ) (V₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (ψ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (β : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (hA_V : Continuous (fun s : Worldsheet ↦ A (defectEmbed b_pt s) ![Pi.single ξIdx 1]))
    (hψ : ContDiff ℝ 2 (fun s ↦ (ψ s).1))
    (hψinv : ContDiff ℝ 1 (fun s ↦ (ψ s)⁻¹.1))
    (hβ : ContDiff ℝ 2 β) :
    Continuous (Function.uncurry (defectVariationIntegrandV b_pt V₀ A ψ β)) ∧
      Continuous (Function.uncurry (defectVariationDerivV b_pt V₀ A ψ β)) := by
  let Aξ (s : Worldsheet) := A (defectEmbed b_pt s) ![Pi.single ξIdx 1]
  have hval_cd := contDiff_expGL_mul_prod ψ β hψ hβ
  have hinv_cont := continuous_expGL_mul_inv_prod ψ β hψinv hβ
  have hpart_cont := continuous_fderiv_snd_prod hval_cd worldsheetXi
  have hA_cont : Continuous (fun p : ℝ × Worldsheet ↦ Aξ p.2) := hA_V.comp continuous_snd
  have hβ_cont : Continuous (fun p : ℝ × Worldsheet ↦ β p.2) := hβ.continuous.comp continuous_snd
  have hpβ_cont : Continuous (fun p : ℝ × Worldsheet ↦ partialXi β p.2) :=
    ((hβ.fderiv_right (m := 1) le_rfl).continuous.eval_const worldsheetXi).comp continuous_snd
  refine ⟨?_, ?_⟩
  · change Continuous (fun p : ℝ × Worldsheet ↦ defectVariationIntegrandV b_pt V₀ A ψ β p.1 p.2)
    have hf_eq : (fun p : ℝ × Worldsheet ↦ defectVariationIntegrandV b_pt V₀ A ψ β p.1 p.2) =
        fun p : ℝ × Worldsheet ↦ Matrix.trace ((expGL (p.1 • β p.2) * ψ p.2)⁻¹.1 *
          (partialXi (fun t ↦ (expGL (p.1 • β t) * ψ t).1) p.2 +
            Aξ p.2 * (expGL (p.1 • β p.2) * ψ p.2).1) * V₀) := by
      funext p; simp [defectVariationIntegrandV, defectFormV_worldsheetBasis_eq, Aξ]
    rw [hf_eq]
    exact continuous_matrix_trace (continuous_matMul (continuous_matMul hinv_cont
      (hpart_cont.add (continuous_matMul hA_cont hval_cd.continuous))) continuous_const)
  · exact continuous_defectVariationDerivV V₀ hval_cd.continuous hinv_cont hpart_cont hA_cont
      hβ_cont hpβ_cont

private lemma supp_fderiv_eq_zero {N : ℕ} {α : Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    {s : Worldsheet} (hs : s ∉ tsupport α) :
    α s = 0 ∧ partialEta α s = 0 ∧ partialXi α s = 0 := by
  have hev : α =ᶠ[𝓝 s] 0 :=
    Filter.eventuallyEq_of_mem ((isClosed_tsupport α).isOpen_compl.mem_nhds hs)
      fun t ht ↦ image_eq_zero_of_notMem_tsupport ht
  have hfd : fderiv ℝ α s = 0 := by
    have h0 : fderiv ℝ α s = fderiv ℝ (fun _ : Worldsheet ↦ (0 : Matrix (Fin N) (Fin N) ℂ)) s :=
      hev.fderiv_eq
    rw [h0]
    exact fderiv_const_apply (0 : Matrix (Fin N) (Fin N) ℂ)
  refine ⟨image_eq_zero_of_notMem_tsupport hs, ?_, ?_⟩
  · change fderiv ℝ α s worldsheetEta = 0; rw [hfd, _root_.zero_apply]
  · change fderiv ℝ α s worldsheetXi = 0; rw [hfd, _root_.zero_apply]

private lemma defectVariationDerivU_eq_zero_of_notMem {N : ℕ}
    (a_pt : ℂ) (U₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (α : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (ε : ℝ) {s : Worldsheet} (hs : s ∉ tsupport α) :
    defectVariationDerivU a_pt U₀ A φ α ε s = 0 := by
  obtain ⟨h1, h2, _⟩ := supp_fderiv_eq_zero hs
  simp [defectVariationDerivU, h1, h2]

private lemma defectVariationDerivV_eq_zero_of_notMem {N : ℕ}
    (b_pt : ℂ) (V₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (ψ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (β : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (ε : ℝ) {s : Worldsheet} (hs : s ∉ tsupport β) :
    defectVariationDerivV b_pt V₀ A ψ β ε s = 0 := by
  obtain ⟨h1, _, h2⟩ := supp_fderiv_eq_zero hs
  simp [defectVariationDerivV, h1, h2]

private lemma integrable_neg_defectFormU {N : ℕ}
    (a_pt : ℂ) (U₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (α : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (hintU : Integrable (fun s ↦ defectFormU a_pt U₀ A φ s worldsheetBasis)) :
    Integrable (defectVariationIntegrandU a_pt U₀ A φ α 0) :=
  hintU.neg.congr (Filter.Eventually.of_forall fun s ↦ by simp [defectVariationIntegrandU])

private lemma integrable_neg_defectFormV {N : ℕ}
    (b_pt : ℂ) (V₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (ψ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (β : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (hintV : Integrable (fun s ↦ defectFormV b_pt V₀ A ψ s worldsheetBasis)) :
    Integrable (defectVariationIntegrandV b_pt V₀ A ψ β 0) :=
  hintV.neg.congr (Filter.Eventually.of_forall fun s ↦ by simp [defectVariationIntegrandV])

private lemma continuous_at_zero_of_uncurry {f : ℝ → Worldsheet → ℂ}
    (hf : Continuous (Function.uncurry f)) : Continuous (f 0) :=
  hf.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)

private lemma firstVariation_defectAction_U_term {N : ℕ}
    (a_pt : ℂ) (U₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (α : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (hA_U : Continuous (fun s : Worldsheet ↦ A (defectEmbed a_pt s) ![Pi.single ηIdx 1]))
    (hφ : ContDiff ℝ 2 (fun s ↦ (φ s).1)) (hφinv : ContDiff ℝ 1 (fun s ↦ (φ s)⁻¹.1))
    (hα : ContDiff ℝ 2 α) (hcα : HasCompactSupport α)
    (hintU : Integrable (fun s ↦ defectFormU a_pt U₀ A φ s worldsheetBasis)) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ s : Worldsheet, defectVariationIntegrandU a_pt U₀ A φ α ε s)
      (∫ s : Worldsheet,
        Matrix.trace (α s *
          (partialEta (fun t ↦ adjointOrbit (φ t) U₀) s -
            (adjointOrbit (φ s) U₀ * A (defectEmbed a_pt s) ![Pi.single ηIdx 1] -
              A (defectEmbed a_pt s) ![Pi.single ηIdx 1] * adjointOrbit (φ s) U₀)))) 0 := by
  obtain ⟨hf_cont, hf'_cont⟩ :=
    continuous_defectVariation_U a_pt U₀ A φ α hA_U hφ hφinv hα
  have hmain := hasDerivAt_integral_compact_perturbation
    (f := defectVariationIntegrandU a_pt U₀ A φ α)
    (f' := defectVariationDerivU a_pt U₀ A φ α)
    hcα (integrable_neg_defectFormU a_pt U₀ A φ α hintU) hf_cont
    (fun ε _ hs ↦ defectVariationDerivU_eq_zero_of_notMem a_pt U₀ A φ α ε hs)
    hf'_cont
    (fun ε _ s ↦ hasDerivAt_defectVariationIntegrandU a_pt U₀ A φ α hφ hα ε s)
  exact hmain.congr_deriv
    (integral_defectVariationDerivU_at_zero a_pt U₀ A φ α hφ hφinv hα hcα
      (continuous_at_zero_of_uncurry hf'_cont)
      (fun _ hs ↦ defectVariationDerivU_eq_zero_of_notMem a_pt U₀ A φ α 0 hs))

private lemma firstVariation_defectAction_V_term {N : ℕ}
    (b_pt : ℂ) (V₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (ψ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (β : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (hA_V : Continuous (fun s : Worldsheet ↦ A (defectEmbed b_pt s) ![Pi.single ξIdx 1]))
    (hψ : ContDiff ℝ 2 (fun s ↦ (ψ s).1)) (hψinv : ContDiff ℝ 1 (fun s ↦ (ψ s)⁻¹.1))
    (hβ : ContDiff ℝ 2 β) (hcβ : HasCompactSupport β)
    (hintV : Integrable (fun s ↦ defectFormV b_pt V₀ A ψ s worldsheetBasis)) :
    HasDerivAt (fun ε : ℝ ↦ ∫ s : Worldsheet, defectVariationIntegrandV b_pt V₀ A ψ β ε s)
      (-∫ s : Worldsheet, Matrix.trace (β s *
        (partialXi (fun t ↦ adjointOrbit (ψ t) V₀) s -
          (adjointOrbit (ψ s) V₀ * A (defectEmbed b_pt s) ![Pi.single ξIdx 1] -
            A (defectEmbed b_pt s) ![Pi.single ξIdx 1] * adjointOrbit (ψ s) V₀)))) 0 := by
  obtain ⟨hf_cont, hf'_cont⟩ :=
    continuous_defectVariation_V b_pt V₀ A ψ β hA_V hψ hψinv hβ
  have hmain := hasDerivAt_integral_compact_perturbation
    (f := defectVariationIntegrandV b_pt V₀ A ψ β)
    (f' := defectVariationDerivV b_pt V₀ A ψ β)
    hcβ (integrable_neg_defectFormV b_pt V₀ A ψ β hintV) hf_cont
    (fun ε _ hs ↦ defectVariationDerivV_eq_zero_of_notMem b_pt V₀ A ψ β ε hs)
    hf'_cont
    (fun ε _ s ↦ hasDerivAt_defectVariationIntegrandV b_pt V₀ A ψ β hψ hβ ε s)
  exact hmain.congr_deriv
    (integral_defectVariationDerivV_at_zero b_pt V₀ A ψ β hψ hψinv hβ hcβ
      (continuous_at_zero_of_uncurry hf'_cont)
      (fun _ hs ↦ defectVariationDerivV_eq_zero_of_notMem b_pt V₀ A ψ β 0 hs))

/-- First-order variation of the surface defect action $S_{\mathrm{defect}}$ under compactly
supported $C^2$ variations $\phi_m \mapsto \exp(\epsilon \alpha_m)\phi_m$ and
$\psi_n \mapsto \exp(\epsilon \beta_n)\psi_n$ (`\eqref{res ZC}`, Section 2.5):
$$\frac{d}{d\epsilon}\Big|_{\epsilon=0} S_{\mathrm{defect}}(A, \{e^{\epsilon\alpha_m}\phi_m\},
  \{e^{\epsilon\beta_n}\psi_n\}) = \sum_{m=1}^{N_1} \int_\Sigma \mathrm{Tr}\big(\alpha_m
  (\partial_\eta U_m - [U_m, A_\eta(\cdot, a_m)])\big) - \sum_{n=1}^{N_2} \int_\Sigma
  \mathrm{Tr}\big(\beta_n (\partial_\xi V_n - [V_n, A_\xi(\cdot, b_n)])\big).$$ -/
theorem firstVariation_defectAction {N N₁ N₂ : ℕ}
    (a_pts : Fin N₁ → ℂ) (b_pts : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {α : Fin N₁ → Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    {β : Fin N₂ → Worldsheet → Matrix (Fin N) (Fin N) ℂ}
    (hA_U : ∀ m : Fin N₁, Continuous (fun s ↦ A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1]))
    (hA_V : ∀ n : Fin N₂, Continuous (fun s ↦ A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1]))
    (hφ : ∀ m : Fin N₁, ContDiff ℝ 2 (fun s ↦ (φ m s).1))
    (hφinv : ∀ m : Fin N₁, ContDiff ℝ 1 (fun s ↦ (φ m s)⁻¹.1))
    (hψ : ∀ n : Fin N₂, ContDiff ℝ 2 (fun s ↦ (ψ n s).1))
    (hψinv : ∀ n : Fin N₂, ContDiff ℝ 1 (fun s ↦ (ψ n s)⁻¹.1))
    (hα : ∀ m : Fin N₁, ContDiff ℝ 2 (α m)) (hcα : ∀ m : Fin N₁, HasCompactSupport (α m))
    (hβ : ∀ n : Fin N₂, ContDiff ℝ 2 (β n)) (hcβ : ∀ n : Fin N₂, HasCompactSupport (β n))
    (hintU : ∀ m : Fin N₁,
      Integrable (fun s ↦ defectFormU (a_pts m) (U₀ m) A (φ m) s worldsheetBasis))
    (hintV : ∀ n : Fin N₂,
      Integrable (fun s ↦ defectFormV (b_pts n) (V₀ n) A (ψ n) s worldsheetBasis)) :
    HasDerivAt (fun ε : ℝ ↦ defectAction a_pts b_pts U₀ V₀ A
        (fun m s ↦ expGL (ε • α m s) * φ m s) (fun n s ↦ expGL (ε • β n s) * ψ n s))
      ((∑ m : Fin N₁, ∫ s : Worldsheet, Matrix.trace (α m s *
          (partialEta (fun t ↦ dressedU U₀ (fun k ↦ φ k t) m) s -
            (dressedU U₀ (fun k ↦ φ k s) m * A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] -
              A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] *
                dressedU U₀ (fun k ↦ φ k s) m)))) -
        (∑ n : Fin N₂, ∫ s : Worldsheet, Matrix.trace (β n s *
          (partialXi (fun t ↦ dressedV V₀ (fun k ↦ ψ k t) n) s -
            (dressedV V₀ (fun k ↦ ψ k s) n * A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] -
              A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] *
                dressedV V₀ (fun k ↦ ψ k s) n))))) 0 := by
  have hd_U (m : Fin N₁) := firstVariation_defectAction_U_term (a_pts m) (U₀ m) A (φ m)
    (α m) (hA_U m) (hφ m) (hφinv m) (hα m) (hcα m) (hintU m)
  have hd_V (n : Fin N₂) := firstVariation_defectAction_V_term (b_pts n) (V₀ n) A (ψ n)
    (β n) (hA_V n) (hψ n) (hψinv n) (hβ n) (hcβ n) (hintV n)
  have hact_eq : (fun ε : ℝ ↦ defectAction a_pts b_pts U₀ V₀ A
        (fun m s ↦ expGL (ε • α m s) * φ m s) (fun n s ↦ expGL (ε • β n s) * ψ n s)) =
      fun ε : ℝ ↦
        (∑ m : Fin N₁, ∫ s : Worldsheet,
          defectVariationIntegrandU (a_pts m) (U₀ m) A (φ m) (α m) ε s) +
        (∑ n : Fin N₂, ∫ s : Worldsheet,
          defectVariationIntegrandV (b_pts n) (V₀ n) A (ψ n) (β n) ε s) := by
    funext ε
    simp only [defectAction_def, defectVariationIntegrandU, defectVariationIntegrandV,
      integral_neg, Finset.sum_neg_distrib]
    ring
  rw [hact_eq]
  have hsum_U := HasDerivAt.fun_sum fun m (_ : m ∈ (Finset.univ : Finset (Fin N₁))) ↦ hd_U m
  have hsum_V := HasDerivAt.fun_sum fun n (_ : n ∈ (Finset.univ : Finset (Fin N₂))) ↦ hd_V n
  refine (hsum_U.add hsum_V).congr_deriv ?_
  rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
  simp only [dressedU_def, dressedV_def, adjointOrbit_def]

/-- Defect equations of motion (`\eqref{res ZC}`, Section 2.5): when
$A_\eta(\cdot, a_m) = \mathcal{L}_\eta(a_m)$ and $A_\xi(\cdot, b_n) = \mathcal{L}_\xi(b_n)$ on
the surface defects, the first variation of $S_{\mathrm{defect}}$ under
$\phi_m \mapsto \exp(\epsilon \alpha_m)\phi_m$ and $\psi_n \mapsto \exp(\epsilon \beta_n)\psi_n$
reproduces the Zakharov–Mikhailov residue equations `zmResU = 0` and `zmResV = 0`. -/
theorem defectVariation_on_laxConnection {N N₁ N₂ : ℕ}
    {a_pts : Fin N₁ → ℂ} {b_pts : Fin N₂ → ℂ}
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (U₀_bg V₀_bg : Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (α : Fin N₁ → Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (β : Fin N₂ → Worldsheet → Matrix (Fin N) (Fin N) ℂ)
    (hA_U : ∀ m, Continuous (fun s ↦ A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1]))
    (hA_V : ∀ n, Continuous (fun s ↦ A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1]))
    (hφ : ∀ m, ContDiff ℝ 2 (fun s ↦ (φ m s).1)) (hφinv : ∀ m, ContDiff ℝ 1 (fun s ↦ (φ m s)⁻¹.1))
    (hψ : ∀ n, ContDiff ℝ 2 (fun s ↦ (ψ n s).1)) (hψinv : ∀ n, ContDiff ℝ 1 (fun s ↦ (ψ n s)⁻¹.1))
    (hα : ∀ m, ContDiff ℝ 2 (α m)) (hcα : ∀ m, HasCompactSupport (α m))
    (hβ : ∀ n, ContDiff ℝ 2 (β n)) (hcβ : ∀ n, HasCompactSupport (β n))
    (hintU : ∀ m, Integrable (fun s ↦ defectFormU (a_pts m) (U₀ m) A (φ m) s worldsheetBasis))
    (hintV : ∀ n, Integrable (fun s ↦ defectFormV (b_pts n) (V₀ n) A (ψ n) s worldsheetBasis))
    (hA_eta : ∀ m s, A (defectEmbed (a_pts m) s) ![Pi.single ηIdx 1] =
      laxEta (V₀_bg s) b_pts (fun n ↦ dressedV V₀ (fun k ↦ ψ k s) n) (a_pts m))
    (hA_xi : ∀ n s, A (defectEmbed (b_pts n) s) ![Pi.single ξIdx 1] =
      laxXi (U₀_bg s) a_pts (fun m ↦ dressedU U₀ (fun k ↦ φ k s) m) (b_pts n)) :
    HasDerivAt (fun ε : ℝ ↦ defectAction a_pts b_pts U₀ V₀ A
        (fun m s ↦ expGL (ε • α m s) * φ m s) (fun n s ↦ expGL (ε • β n s) * ψ n s))
      ((∑ m : Fin N₁, ∫ s : Worldsheet, Matrix.trace (α m s * zmResU (V₀_bg s) a_pts b_pts
          (fun k ↦ dressedU U₀ (fun j ↦ φ j s) k) (fun k ↦ dressedV V₀ (fun j ↦ ψ j s) k)
          (fun k ↦ partialEta (fun t ↦ dressedU U₀ (fun j ↦ φ j t) k) s) m)) -
        (∑ n : Fin N₂, ∫ s : Worldsheet, Matrix.trace (β n s * zmResV (U₀_bg s) a_pts b_pts
          (fun k ↦ dressedU U₀ (fun j ↦ φ j s) k) (fun k ↦ dressedV V₀ (fun j ↦ ψ j s) k)
          (fun k ↦ partialXi (fun t ↦ dressedV V₀ (fun j ↦ ψ j t) k) s) n))) 0 := by
  refine (firstVariation_defectAction a_pts b_pts U₀ V₀ hA_U hA_V hφ hφinv hψ hψinv
    hα hcα hβ hcβ hintU hintV).congr_deriv ?_
  congr 1
  · refine Finset.sum_congr rfl fun m _ ↦ integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    refine congrArg (fun M ↦ Matrix.trace (α m s * M)) ?_
    rw [hA_eta m s, laxEta_def, zmResU_def]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, sub_eq_add_neg]; abel
  · refine Finset.sum_congr rfl fun n _ ↦ integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    refine congrArg (fun M ↦ Matrix.trace (β n s * M)) ?_
    rw [hA_xi n s, laxXi_def, zmResV_def]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul, sub_eq_add_neg]; abel

end DefectEquationsOfMotion
end Papers.arxiv_2012_04431
end
