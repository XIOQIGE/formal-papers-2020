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
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity

/-!
# Surface Defects, Coupled Action Gauge Invariance, and Curvature Components

This module formalizes Sections 2.1 (gauge invariance) and 2.2–2.3 (surface defect couplings and
component curvature decomposition) of Caudrelier, Stoppato, and Vicedo under standard Lean axioms:
$GL_N(\mathbb{C})$ gauge invariance of the regularised 4d Chern–Simons action, surface defect
embeddings along $\Sigma \times \{a_m\}$ and $\Sigma \times \{b_n\}$, gauge invariance of the
coupled action $S = S_{4d} + S_{\mathrm{defect}}$, and the spacetime component decomposition
$F_{\eta\xi}, F_{\bar{z}\xi}, F_{\bar{z}\eta}$. Bulk first variation and Cauchy–Pompeiu
localization are formalized in `Papers.arxiv-2012.04431.ChernSimonsBulkEOM`.

## Main declarations

- **Gauge invariance & surface defect coupling**:
  `Papers.«arxiv-2012.04431».gaugeTransformConn`,
  `Papers.«arxiv-2012.04431».matCurvature_gaugeTransform`,
  `Papers.«arxiv-2012.04431».regChernSimons4Form_gaugeTransform`,
  `Papers.«arxiv-2012.04431».regChernSimonsAction_gaugeTransform`,
  `Papers.«arxiv-2012.04431».defectEmbed`, `Papers.«arxiv-2012.04431».pullbackDefect`,
  `Papers.«arxiv-2012.04431».dEta2d`, `Papers.«arxiv-2012.04431».dXi2d`,
  `Papers.«arxiv-2012.04431».defectCovDeriv`,
  `Papers.«arxiv-2012.04431».defectCovDeriv_gaugeTransform`,
  `Papers.«arxiv-2012.04431».defectFormU`, `Papers.«arxiv-2012.04431».defectFormV`,
  `Papers.«arxiv-2012.04431».defectAction`, `Papers.«arxiv-2012.04431».coupledCSAction`,
  `Papers.«arxiv-2012.04431».coupledCSAction_gaugeTransform`.
- **Component decomposition & curvature components**:
  `Papers.«arxiv-2012.04431».connOfComponents`,
  `Papers.«arxiv-2012.04431».spacetimePartialEta`,
  `Papers.«arxiv-2012.04431».spacetimePartialXi`,
  `Papers.«arxiv-2012.04431».partialZ`,
  `Papers.«arxiv-2012.04431».partialZBar`,
  `Papers.«arxiv-2012.04431».curvatureEtaXi`,
  `Papers.«arxiv-2012.04431».curvatureZBarXi`,
  `Papers.«arxiv-2012.04431».curvatureZBarEta`,
  `Papers.«arxiv-2012.04431».matCurvature_connOfComponents_eta_xi`,
  `Papers.«arxiv-2012.04431».matCurvature_connOfComponents_zbar_xi`,
  `Papers.«arxiv-2012.04431».matCurvature_connOfComponents_zbar_eta`.

## Source correspondence

- Section 2.1 (`\label{gauge transformation}`): $GL_N(\mathbb{C})$ gauge invariance of
  $S_{4d}(A)$.
- Section 2.2 (`\label{defect 4d action}`–`\label{gauge transf phi psi}`): surface defect
  embeddings $\iota_x : \Sigma \times \{x\} \hookrightarrow X$, coupled action, and full gauge
  invariance.
- Section 2.3 (curvature component definitions): component decomposition $A = A_\eta d\eta +
  A_\xi d\xi + A_{\bar{z}} d\bar{z}$ and curvature components
  $F_{\eta\xi}, F_{\bar{z}\xi}, F_{\bar{z}\eta}$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Matrix.Norms.Elementwise

namespace Papers.arxiv_2012_04431

attribute [local instance] matAltNormed
attribute [local instance] matAltSpace

private lemma continuous_matMul {X : Type*} [TopologicalSpace X] {N : ℕ}
    {A B : X → Matrix (Fin N) (Fin N) ℂ} (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x ↦ A x * B x) :=
  (matMulCLM N).continuous₂.comp (hA.prodMk hB)

private lemma diffAt_matMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {A B : E → Matrix (Fin N) (Fin N) ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    DifferentiableAt ℝ (fun y ↦ A y * B y) x :=
  ((matMulCLM N).differentiableAt.comp x hA).clm_apply hB

private lemma fderiv_matMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {A B : E → Matrix (Fin N) (Fin N) ℂ} {x : E}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (v : E) :
    fderiv ℝ (fun y ↦ A y * B y) x v = fderiv ℝ A x v * B x + A x * fderiv ℝ B x v :=
  (DFunLike.congr_fun
    ((((matMulCLM N).hasFDerivAt.comp x hA.hasFDerivAt).clm_apply hB.hasFDerivAt).fderiv) v).trans
    (add_comm (A x * fderiv ℝ B x v) (fderiv ℝ A x v * B x))

private lemma extDerivMat_apply_pair {N : ℕ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ} {p : Spacetime}
    (hA : DifferentiableAt ℝ A p) (u w : Spacetime) :
    extDerivMat A p ![u, w] =
      fderiv ℝ (fun q ↦ A q (fun _ ↦ w)) p u - fderiv ℝ (fun q ↦ A q (fun _ ↦ u)) p w :=
  TauCeti.extDeriv_apply_pair_of_differentiableAt hA u w

private lemma extDerivMat_add {N k : ℕ}
    {α β : Spacetime → Spacetime [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ} {p : Spacetime}
    (hα : DifferentiableAt ℝ α p) (hβ : DifferentiableAt ℝ β p) :
    extDerivMat (α + β) p = extDerivMat α p + extDerivMat β p :=
  extDeriv_add hα hβ

private lemma extDerivMat_smul {N k : ℕ} (c : ℂ)
    (α : Spacetime → Spacetime [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    extDerivMat (c • α) p = c • extDerivMat α p :=
  TauCeti.extDeriv_smul_field c α (x := p)

private lemma matWedge_zero_left_local {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {N k l : ℕ} (β : E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) :
    matWedge (0 : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) β = 0 :=
  ContinuousAlternatingMap.pairedWedge_zero_left _ _ β

private lemma complexWedge_zero_right_local {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {k l : ℕ} (ω : E [⋀^Fin k]→L[ℝ] ℂ) :
    complexWedge ω (0 : E [⋀^Fin l]→L[ℝ] ℂ) = 0 :=
  ContinuousAlternatingMap.pairedWedge_zero_right _ _ ω

private lemma traceForm_zero_local {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {N k : ℕ} :
    traceForm (0 : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) = 0 := by ext v; simp

private lemma matWedge_constOfIsEmpty_left {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {N l : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (β : E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (v : Fin (0 + l) → E) :
    matWedge (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) M) β v =
      M * β (v ∘ Fin.cast (Nat.zero_add l).symm) := by
  simpa [matWedge_def, matMulCLM_apply] using
    ContinuousAlternatingMap.pairedWedge_apply_zero_left (matMulCLM N) (matMulCLM N).continuous₂
      (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) M) β v

private lemma matWedge_constOfIsEmpty_right {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {N k : ℕ} (α : E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) (v : Fin (k + 0) → E) :
    matWedge α (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) M) v = α v * M := by
  simpa [matWedge_def, matMulCLM_apply] using
    ContinuousAlternatingMap.pairedWedge_apply_zero_right (matMulCLM N) (matMulCLM N).continuous₂
      α (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) M) v

private lemma scalarMatWedge_constOfIsEmpty_right {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {N k : ℕ} (ω : E [⋀^Fin k]→L[ℝ] ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) (v : Fin (k + 0) → E) :
    scalarMatWedge ω (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) M) v = ω v • M := by
  simpa [scalarMatWedge_def, scalarMatMulCLM_apply] using
    ContinuousAlternatingMap.pairedWedge_apply_zero_right (scalarMatMulCLM N)
      (scalarMatMulCLM N).continuous₂ ω (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) M) v

private lemma complexWedge_constOfIsEmpty_left {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {l : ℕ} (c : ℂ) (η : E [⋀^Fin l]→L[ℝ] ℂ) (v : Fin (0 + l) → E) :
    complexWedge (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c) η v =
      c * η (v ∘ Fin.cast (Nat.zero_add l).symm) := by
  simp [complexWedge_def]

private lemma matWedge_one_one_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (α β : E [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (u w : E) :
    matWedge α β ![u, w] = α ![u] * β ![w] - α ![w] * β ![u] :=
  ContinuousAlternatingMap.pairedWedge_apply_one_one (matMulCLM N).continuous₂ α β u w

private lemma complexWedge_one_one_apply {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ω η : E [⋀^Fin 1]→L[ℝ] ℂ) (u w : E) :
    complexWedge ω η ![u, w] = ω ![u] * η ![w] - ω ![w] * η ![u] := by
  simp [complexWedge_def]

private lemma differentiableAt_constOfIsEmpty {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f y)) x :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E F
    (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp x hf

private lemma differentiableAt_matWedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N k l : ℕ} {α : E → E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {β : E → E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ} {x : E}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) :
    DifferentiableAt ℝ (fun y ↦ matWedge (α y) (β y)) x :=
  (differentiableAt_const _).pairedWedge hα hβ

private lemma differentiableAt_scalarMatWedge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N k l : ℕ} {ω : E → E [⋀^Fin k]→L[ℝ] ℂ}
    {α : E → E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ} {x : E}
    (hω : DifferentiableAt ℝ ω x) (hα : DifferentiableAt ℝ α x) :
    DifferentiableAt ℝ (fun y ↦ scalarMatWedge (ω y) (α y)) x :=
  (differentiableAt_const _).pairedWedge hω hα

private lemma contDiff_matWedge_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N k l : ℕ} {n : WithTop ℕ∞}
    {α : E → E [⋀^Fin k]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {β : E → E [⋀^Fin l]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (hα : ContDiff ℝ n α) (hβ : ContDiff ℝ n β) :
    ContDiff ℝ n (fun y ↦ matWedge (α y) (β y)) :=
  contDiff_const.pairedWedge hα hβ

section GaugeInvariance

/-- $GL_N(\mathbb{C})$ gauge transformation ${}^g A = -dg\,g^{-1} + g A g^{-1}$ of a
$\mathfrak{gl}_N(\mathbb{C})$-valued 1-form $A$ by $g : X \to GL_N(\mathbb{C})$. -/
def gaugeTransformConn {N : ℕ}
    (g : Spacetime → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  -(matWedge
      (extDeriv (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (g q).1) p)
      (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (g p)⁻¹.1)) +
    matWedge
      (matWedge (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (g p).1) (A p))
      (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (g p)⁻¹.1)

/-- Definitional unfolding of `gaugeTransformConn`. -/
theorem gaugeTransformConn_def {N : ℕ}
    (g : Spacetime → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    gaugeTransformConn g A p =
      -(matWedge
          (extDeriv (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (g q).1) p)
          (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (g p)⁻¹.1)) +
        matWedge
          (matWedge (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (g p).1) (A p))
          (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (g p)⁻¹.1) :=
  rfl

@[simp, grind =]
theorem gaugeTransformConn_apply {N : ℕ}
    (g : Spacetime → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ) (p : Spacetime)
    (v : Fin 1 → Spacetime) :
    gaugeTransformConn g A p v =
      -(fderiv ℝ (fun q ↦ (g q).1) p (v 0) * (g p)⁻¹.1) + adjointOrbit (g p) (A p v) := by
  have hv : v ∘ Fin.cast (Nat.zero_add 1).symm = v := by ext i; rfl
  have h1 : matWedge
      (extDeriv (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (g q).1) p)
      (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (g p)⁻¹.1) v =
      fderiv ℝ (fun q ↦ (g q).1) p (v 0) * (g p)⁻¹.1 :=
    (matWedge_constOfIsEmpty_right _ _ v).trans (by rw [extDeriv_constOfIsEmpty]; rfl)
  have h2 : matWedge
      (matWedge (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (g p).1) (A p))
      (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (g p)⁻¹.1) v =
      adjointOrbit (g p) (A p v) :=
    (matWedge_constOfIsEmpty_right _ _ v).trans
      (by rw [matWedge_constOfIsEmpty_left, hv, adjointOrbit_def])
  exact congrArg₂ (fun x y ↦ -x + y) h1 h2

private lemma fderiv_gl_inv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {g : E → Matrix.GeneralLinearGroup (Fin N) ℂ} {x : E}
    (hg : DifferentiableAt ℝ (fun q ↦ (g q).1) x)
    (hginv : DifferentiableAt ℝ (fun q ↦ (g q)⁻¹.1) x) (v : E) :
    fderiv ℝ (fun q ↦ (g q)⁻¹.1) x v =
      -(g x)⁻¹.1 * fderiv ℝ (fun q ↦ (g q).1) x v * (g x)⁻¹.1 := by
  have hprod : (fun q ↦ (g q).1 * (g q)⁻¹.1) = fun _ ↦ (1 : Matrix (Fin N) (Fin N) ℂ) :=
    funext fun q ↦ Units.mul_inv (g q)
  have hd : fderiv ℝ (fun q ↦ (g q).1 * (g q)⁻¹.1) x v = 0 := by rw [hprod]; simp
  rw [fderiv_matMul hg hginv v] at hd
  have h1 : fderiv ℝ (fun q ↦ (g q)⁻¹.1) x v =
      (g x)⁻¹.1 * ((g x).1 * fderiv ℝ (fun q ↦ (g q)⁻¹.1) x v) := by
    rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [h1, eq_neg_of_add_eq_zero_right hd, Matrix.mul_neg, Matrix.mul_assoc, Matrix.neg_mul]

/-- Covariant transformation $F({}^g A) = g F(A) g^{-1}$ of the curvature 2-form under a
$GL_N(\mathbb{C})$ gauge transformation. -/
theorem matCurvature_gaugeTransform {N : ℕ}
    {g : Spacetime → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {p : Spacetime} (hg : ContDiff ℝ 2 (fun q ↦ (g q).1))
    (hginv : Differentiable ℝ (fun q ↦ (g q)⁻¹.1)) (hA : DifferentiableAt ℝ A p)
    (v : Fin 2 → Spacetime) :
    matCurvature (gaugeTransformConn g A) p v = adjointOrbit (g p) (matCurvature A p v) := by
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  have hg1 : ContDiff ℝ 1 (fun q ↦ (g q).1) := hg.of_le one_le_two
  have hgdiff (q : Spacetime) : DifferentiableAt ℝ (fun r ↦ (g r).1) q :=
    (hg1.differentiable one_ne_zero) q
  have hdg : DifferentiableAt ℝ (fderiv ℝ (fun q ↦ (g q).1)) p :=
    ((hg.fderiv_right le_rfl).differentiable one_ne_zero) p
  have hsymm : fderiv ℝ (fderiv ℝ (fun q ↦ (g q).1)) p (v 0) (v 1) =
      fderiv ℝ (fderiv ℝ (fun q ↦ (g q).1)) p (v 1) (v 0) :=
    (hg.contDiffAt.isSymmSndFDerivAt (by simp)).eq (v 0) (v 1)
  have hterm_fderiv (u w : Spacetime) :
      fderiv ℝ (fun q ↦ -(fderiv ℝ (fun r ↦ (g r).1) q u * (g q)⁻¹.1) +
        (g q).1 * A q ![u] * (g q)⁻¹.1) p w =
      -(fderiv ℝ (fderiv ℝ (fun r ↦ (g r).1)) p w u * (g p)⁻¹.1) +
        fderiv ℝ (fun r ↦ (g r).1) p u * ((g p)⁻¹.1 * fderiv ℝ (fun r ↦ (g r).1) p w * (g p)⁻¹.1) +
        (fderiv ℝ (fun r ↦ (g r).1) p w * A p ![u] + (g p).1 * fderiv ℝ (fun q ↦ A q ![u]) p w) *
          (g p)⁻¹.1 -
        (g p).1 * A p ![u] * ((g p)⁻¹.1 * fderiv ℝ (fun r ↦ (g r).1) p w * (g p)⁻¹.1) := by
    have h1 : DifferentiableAt ℝ (fun q ↦ fderiv ℝ (fun r ↦ (g r).1) q u) p :=
      hdg.clm_apply (differentiableAt_const u)
    have h1_fd : fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ (g r).1) q u) p w =
        fderiv ℝ (fderiv ℝ (fun r ↦ (g r).1)) p w u :=
      (DFunLike.congr_fun (hdg.hasFDerivAt.clm_apply (hasFDerivAt_const u p)).fderiv w).trans <| by
        change (fderiv ℝ (fun r ↦ (g r).1) p) 0 +
          fderiv ℝ (fderiv ℝ (fun r ↦ (g r).1)) p w u = _
        rw [map_zero, zero_add]
    have h2 : DifferentiableAt ℝ (fun q ↦ A q ![u]) p :=
      hA.continuousAlternatingMap_apply_const ![u]
    have hf1 : DifferentiableAt ℝ (fun q ↦ fderiv ℝ (fun r ↦ (g r).1) q u * (g q)⁻¹.1) p :=
      diffAt_matMul h1 (hginv p)
    have hf2 : DifferentiableAt ℝ (fun q ↦ (g q).1 * A q ![u] * (g q)⁻¹.1) p :=
      diffAt_matMul (diffAt_matMul (hgdiff p) h2) (hginv p)
    refine (DFunLike.congr_fun (hf1.hasFDerivAt.neg.add hf2.hasFDerivAt).fderiv w).trans ?_
    change -(fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ (g r).1) q u * (g q)⁻¹.1) p w) +
      fderiv ℝ (fun q ↦ (g q).1 * A q ![u] * (g q)⁻¹.1) p w = _
    rw [fderiv_matMul h1 (hginv p) w, fderiv_matMul (diffAt_matMul (hgdiff p) h2) (hginv p) w,
      fderiv_matMul (hgdiff p) h2 w, h1_fd, fderiv_gl_inv_apply (hgdiff p) (hginv p) w]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
    abel
  have hv1 : (fun _ : Fin 1 ↦ v 1) = ![v 1] := by ext i; fin_cases i; rfl
  have hv0 : (fun _ : Fin 1 ↦ v 0) = ![v 0] := by ext i; fin_cases i; rfl
  have h1 : (fun q ↦ gaugeTransformConn g A q (fun _ ↦ v 1)) =
      fun q ↦ -(fderiv ℝ (fun r ↦ (g r).1) q (v 1) * (g q)⁻¹.1) +
        (g q).1 * A q ![v 1] * (g q)⁻¹.1 := by
    funext q; simp [gaugeTransformConn_apply, adjointOrbit_def, hv1]
  have h0 : (fun q ↦ gaugeTransformConn g A q (fun _ ↦ v 0)) =
      fun q ↦ -(fderiv ℝ (fun r ↦ (g r).1) q (v 0) * (g q)⁻¹.1) +
        (g q).1 * A q ![v 0] * (g q)⁻¹.1 := by
    funext q; simp [gaugeTransformConn_apply, adjointOrbit_def, hv0]
  have hGA : DifferentiableAt ℝ (gaugeTransformConn g A) p := by
    have hg0 : ContDiff ℝ 2
        (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (g q).1) :=
      (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ Spacetime (Matrix (Fin N) (Fin N) ℂ)
        (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hg
    have hdg0 : DifferentiableAt ℝ
        (extDeriv (fun q ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (g q).1))
        p := ((TauCeti.contDiff_extDeriv hg0 le_rfl).differentiable one_ne_zero) p
    exact (differentiableAt_matWedge hdg0 (differentiableAt_constOfIsEmpty (hginv p))).neg.add
      (differentiableAt_matWedge
        (differentiableAt_matWedge (differentiableAt_constOfIsEmpty (hgdiff p)) hA)
        (differentiableAt_constOfIsEmpty (hginv p)))
  rw [matCurvature_def, matCurvature_def, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.add_apply, extDerivMat_apply_pair hGA, extDerivMat_apply_pair hA,
    h1, h0, hv1, hv0, hterm_fderiv (v 1) (v 0), hterm_fderiv (v 0) (v 1), hsymm]
  simp only [matWedge_one_one_apply, gaugeTransformConn_apply, adjointOrbit_def,
    Matrix.cons_val_zero, Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc, Units.inv_mul_cancel_left, sub_eq_add_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply]
  ring

/-- Pointwise invariance of the regularised 4d Chern–Simons 4-form under $GL_N(\mathbb{C})$ gauge
transformations. -/
theorem regChernSimons4Form_gaugeTransform {N : ℕ}
    {g : Spacetime → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {p : Spacetime} (hg : ContDiff ℝ 2 (fun q ↦ (g q).1))
    (hginv : Differentiable ℝ (fun q ↦ (g q)⁻¹.1)) (hA : DifferentiableAt ℝ A p) :
    regChernSimons4Form (gaugeTransformConn g A) p = regChernSimons4Form A p := by
  ext v
  simp only [regChernSimons4Form_def, ContinuousAlternatingMap.smul_apply, traceForm_apply,
    matWedge_apply, matMulCLM_apply]
  congr 2
  rw [Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, Matrix.trace_smul]
  congr 1
  rw [matCurvature_gaugeTransform hg hginv hA, matCurvature_gaugeTransform hg hginv hA,
    ← adjointOrbit_matrix_mul, trace_adjointOrbit]

/-- Gauge invariance $S_{4d}({}^g A) = S_{4d}(A)$ of the regularised 4d Chern–Simons action. -/
theorem regChernSimonsAction_gaugeTransform {N : ℕ}
    {g : Spacetime → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    (hg : ContDiff ℝ 2 (fun q ↦ (g q).1))
    (hginv : Differentiable ℝ (fun q ↦ (g q)⁻¹.1)) (hA : Differentiable ℝ A)
    (hintA : Integrable (fun p ↦ regChernSimons4Form A p spacetimeBasis)) :
    Integrable (fun p ↦ regChernSimons4Form (gaugeTransformConn g A) p spacetimeBasis) ∧
      regChernSimonsAction (gaugeTransformConn g A) = regChernSimonsAction A := by
  have hpt : (fun p ↦ regChernSimons4Form (gaugeTransformConn g A) p spacetimeBasis) =
      fun p ↦ regChernSimons4Form A p spacetimeBasis :=
    funext fun p ↦ congrFun (congrArg DFunLike.coe
      (regChernSimons4Form_gaugeTransform hg hginv (hA p))) (⇑spacetimeBasis)
  refine ⟨hintA.congr (ae_of_all _ fun p ↦ congrFun hpt p |>.symm), ?_⟩
  simp only [regChernSimonsAction_def, hpt]

end GaugeInvariance

/-! ### 2. Surface Defects and Coupled 4d–2d Action -/

section SurfaceDefects

/-- Surface defect embedding $\iota_x : \Sigma \times \{x\} \hookrightarrow X$ sending
$(\eta, \xi) \mapsto (\eta, \xi, \mathrm{Re}(x), \mathrm{Im}(x))$. -/
def defectEmbed (x : ℂ) (s : Worldsheet) : Spacetime :=
  ![s 0, s 1, x.re, x.im]

/-- Definitional unfolding of `defectEmbed`. -/
theorem defectEmbed_def (x : ℂ) (s : Worldsheet) :
    defectEmbed x s = ![s 0, s 1, x.re, x.im] :=
  rfl

/-- Linear differential $d\iota_x : \mathbb{R}^2 \to_L \mathbb{R}^4$ of the surface defect
embedding. -/
def defectEmbedCLM : Worldsheet →L[ℝ] Spacetime :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight (Pi.single ηIdx 1) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight (Pi.single ξIdx 1)

theorem defectEmbedCLM_def : defectEmbedCLM =
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight (Pi.single ηIdx 1) +
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight (Pi.single ξIdx 1) :=
  rfl

@[simp, grind =]
theorem defectEmbedCLM_apply (v : Worldsheet) :
    defectEmbedCLM v = ![v 0, v 1, 0, 0] := by
  ext i
  fin_cases i <;> simp [defectEmbedCLM, ηIdx_def, ξIdx_def]

theorem hasFDerivAt_defectEmbed (x : ℂ) (s : Worldsheet) :
    HasFDerivAt (defectEmbed x) defectEmbedCLM s := by
  have heq : defectEmbed x = fun t ↦ defectEmbedCLM t + ![0, 0, x.re, x.im] := by
    ext t i
    fin_cases i <;> simp [defectEmbed, defectEmbedCLM_apply]
  rw [heq]
  exact defectEmbedCLM.hasFDerivAt.add_const _

/-- Pullback $\iota_x^* \omega$ of a $k$-form on `Spacetime` along `defectEmbed x`. -/
def pullbackDefect (x : ℂ) {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (ω : Spacetime → Spacetime [⋀^Fin k]→L[ℝ] F) (s : Worldsheet) :
    Worldsheet [⋀^Fin k]→L[ℝ] F :=
  (ω (defectEmbed x s)).compContinuousLinearMap defectEmbedCLM

@[simp, grind =]
theorem pullbackDefect_apply (x : ℂ) {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (ω : Spacetime → Spacetime [⋀^Fin k]→L[ℝ] F) (s : Worldsheet)
    (v : Fin k → Worldsheet) :
    pullbackDefect x ω s v = ω (defectEmbed x s) (fun i ↦ defectEmbedCLM (v i)) :=
  rfl

/-- Complex-valued coordinate 1-form $d\eta$ on `Worldsheet`. -/
def dEta2d : Worldsheet [⋀^Fin 1]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousAlternatingMap
    (ContinuousAlternatingMap.ofSubsingleton ℝ Worldsheet ℝ (0 : Fin 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0))

theorem dEta2d_def : dEta2d =
    Complex.ofRealCLM.compContinuousAlternatingMap
      (ContinuousAlternatingMap.ofSubsingleton ℝ Worldsheet ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)) := rfl

@[simp, grind =]
theorem dEta2d_apply (v : Fin 1 → Worldsheet) : dEta2d v = (v 0 0 : ℂ) := rfl

/-- Complex-valued coordinate 1-form $d\xi$ on `Worldsheet`. -/
def dXi2d : Worldsheet [⋀^Fin 1]→L[ℝ] ℂ :=
  Complex.ofRealCLM.compContinuousAlternatingMap
    (ContinuousAlternatingMap.ofSubsingleton ℝ Worldsheet ℝ (0 : Fin 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1))

theorem dXi2d_def : dXi2d =
    Complex.ofRealCLM.compContinuousAlternatingMap
      (ContinuousAlternatingMap.ofSubsingleton ℝ Worldsheet ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) := rfl

@[simp, grind =]
theorem dXi2d_apply (v : Fin 1 → Worldsheet) : dXi2d v = (v 0 1 : ℂ) := rfl

@[simp]
theorem pullbackDefect_dzForm (x : ℂ) (s : Worldsheet) :
    pullbackDefect x (fun _ ↦ dzForm) s = 0 := by
  ext v; simp [pullbackDefect, dzForm_apply, xIdx_def, yIdx_def]

@[simp]
theorem pullbackDefect_dzBarForm (x : ℂ) (s : Worldsheet) :
    pullbackDefect x (fun _ ↦ dzBarForm) s = 0 := by
  ext v; simp [pullbackDefect, dzBarForm_apply, xIdx_def, yIdx_def]

/-- Defect covariant derivative 1-form $\phi^{-1}(d_\Sigma + \iota_x^* A)\phi$ on `Worldsheet`. -/
def defectCovDeriv {N : ℕ} (x : ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) (s : Worldsheet) :
    Worldsheet [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  let dφ : Worldsheet [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    extDeriv (fun t ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Worldsheet (Fin 0) (φ t).1) s
  let Aφ : Worldsheet [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    matWedge (pullbackDefect x A s)
      (ContinuousAlternatingMap.constOfIsEmpty ℝ Worldsheet (Fin 0) (φ s).1)
  matWedge (ContinuousAlternatingMap.constOfIsEmpty ℝ Worldsheet (Fin 0) (φ s)⁻¹.1) (dφ + Aφ)

@[simp, grind =]
theorem defectCovDeriv_apply {N : ℕ} (x : ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) (s : Worldsheet)
    (v : Fin 1 → Worldsheet) :
    defectCovDeriv x A φ s v =
      (φ s)⁻¹.1 *
        (fderiv ℝ (fun t ↦ (φ t).1) s (v 0) +
          A (defectEmbed x s) ![defectEmbedCLM (v 0)] * (φ s).1) := by
  let dφ : Worldsheet [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    extDeriv (fun t ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Worldsheet (Fin 0) (φ t).1) s
  let Aφ : Worldsheet [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    matWedge (pullbackDefect x A s)
      (ContinuousAlternatingMap.constOfIsEmpty ℝ Worldsheet (Fin 0) (φ s).1)
  have h0 : defectCovDeriv x A φ s v =
      matWedge (ContinuousAlternatingMap.constOfIsEmpty ℝ Worldsheet (Fin 0) (φ s)⁻¹.1)
        (dφ + Aφ) v := rfl
  have hv : v ∘ Fin.cast (Nat.zero_add 1).symm = v := by ext i; rfl
  have hd : dφ v = fderiv ℝ (fun t ↦ (φ t).1) s (v 0) := by
    have hd0 : dφ v =
        (extDeriv (fun t ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ Worldsheet (Fin 0) (φ t).1)
          s) v := rfl
    rw [hd0, extDeriv_constOfIsEmpty]; rfl
  have hA : Aφ v = A (defectEmbed x s) ![defectEmbedCLM (v 0)] * (φ s).1 :=
    (matWedge_constOfIsEmpty_right (pullbackDefect x A s) (φ s).1 v).trans <|
      congrArg (· * (φ s).1) <| (pullbackDefect_apply x A s v).trans <| by
        have h1 : (fun i : Fin 1 ↦ defectEmbedCLM (v i)) = ![defectEmbedCLM (v 0)] := by
          ext i; fin_cases i; rfl
        rw [h1]; rfl
  rw [h0, matWedge_constOfIsEmpty_left, hv, ContinuousAlternatingMap.add_apply, hd, hA]

/-- Gauge invariance of the defect covariant derivative 1-form
$\phi^{-1}(d_\Sigma + \iota_x^* A)\phi$ under $(A, \phi) \mapsto ({}^g A, (g \circ \iota_x)\phi)$.
-/
theorem defectCovDeriv_gaugeTransform {N : ℕ} (x : ℂ)
    {g : Spacetime → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {s : Worldsheet} (hg : DifferentiableAt ℝ (fun q ↦ (g q).1) (defectEmbed x s))
    (hφ : DifferentiableAt ℝ (fun t ↦ (φ t).1) s) :
    defectCovDeriv x (gaugeTransformConn g A) (fun t ↦ g (defectEmbed x t) * φ t) s =
      defectCovDeriv x A φ s := by
  ext v i j
  have hg_emb : DifferentiableAt ℝ (fun t ↦ (g (defectEmbed x t)).1) s :=
    hg.comp s (hasFDerivAt_defectEmbed x s).differentiableAt
  have hmul : fderiv ℝ (fun t ↦ (g (defectEmbed x t)).1 * (φ t).1) s (v 0) =
      fderiv ℝ (fun q ↦ (g q).1) (defectEmbed x s) (defectEmbedCLM (v 0)) * (φ s).1 +
        (g (defectEmbed x s)).1 * fderiv ℝ (fun t ↦ (φ t).1) s (v 0) := by
    rw [fderiv_matMul hg_emb hφ (v 0)]
    have hcomp : fderiv ℝ (fun t ↦ (g (defectEmbed x t)).1) s (v 0) =
        fderiv ℝ (fun q ↦ (g q).1) (defectEmbed x s) (defectEmbedCLM (v 0)) :=
      DFunLike.congr_fun ((hg.hasFDerivAt.comp s (hasFDerivAt_defectEmbed x s)).fderiv) (v 0)
    rw [hcomp]
  simp only [defectCovDeriv_apply, gaugeTransformConn_apply, adjointOrbit_def, mul_inv_rev,
    Units.val_mul, hmul, Matrix.cons_val_zero, Matrix.mul_add, Matrix.add_mul, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.mul_assoc, Units.inv_mul_cancel_left, Matrix.add_apply, Matrix.neg_apply]
  ring

/-- Surface defect 2-form $-\mathrm{Tr}(\phi_m^{-1}(d_\Sigma + \iota_{a_m}^* A)\phi_m U_m^{(0)})
\wedge d\xi$ on `Worldsheet`. -/
def defectFormU {N : ℕ} (x : ℂ) (U₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) (s : Worldsheet) :
    Worldsheet [⋀^Fin 2]→L[ℝ] ℂ :=
  complexWedge
    (traceForm (matWedge (defectCovDeriv x A φ s)
      (ContinuousAlternatingMap.constOfIsEmpty ℝ Worldsheet (Fin 0) U₀)))
    dXi2d

theorem defectFormU_def {N : ℕ} (x : ℂ) (U₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) (s : Worldsheet) :
    defectFormU x U₀ A φ s =
      complexWedge
        (traceForm (matWedge (defectCovDeriv x A φ s)
          (ContinuousAlternatingMap.constOfIsEmpty ℝ Worldsheet (Fin 0) U₀)))
        dXi2d := rfl

/-- Surface defect 2-form $-\mathrm{Tr}(\psi_n^{-1}(d_\Sigma + \iota_{b_n}^* A)\psi_n V_n^{(0)})
\wedge d\eta$ on `Worldsheet`. -/
def defectFormV {N : ℕ} (x : ℂ) (V₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (ψ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) (s : Worldsheet) :
    Worldsheet [⋀^Fin 2]→L[ℝ] ℂ :=
  complexWedge
    (traceForm (matWedge (defectCovDeriv x A ψ s)
      (ContinuousAlternatingMap.constOfIsEmpty ℝ Worldsheet (Fin 0) V₀)))
    dEta2d

theorem defectFormV_def {N : ℕ} (x : ℂ) (V₀ : Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (ψ : Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) (s : Worldsheet) :
    defectFormV x V₀ A ψ s =
      complexWedge
        (traceForm (matWedge (defectCovDeriv x A ψ s)
          (ContinuousAlternatingMap.constOfIsEmpty ℝ Worldsheet (Fin 0) V₀)))
        dEta2d := rfl

/-- Surface defect action $S_{\mathrm{defect}}(A, \{\phi_m\}, \{\psi_n\})$. -/
def defectAction {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) : ℂ :=
  -(∑ m : Fin N₁, ∫ s : Worldsheet, defectFormU (a m) (U₀ m) A (φ m) s worldsheetBasis) -
    (∑ n : Fin N₂, ∫ s : Worldsheet, defectFormV (b n) (V₀ n) A (ψ n) s worldsheetBasis)

theorem defectAction_def {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) :
    defectAction a b U₀ V₀ A φ ψ =
      -(∑ m : Fin N₁, ∫ s : Worldsheet, defectFormU (a m) (U₀ m) A (φ m) s worldsheetBasis) -
        (∑ n : Fin N₂, ∫ s : Worldsheet, defectFormV (b n) (V₀ n) A (ψ n) s worldsheetBasis) := rfl

/-- Coupled 4d Chern–Simons + surface defect action $S = S_{4d} + S_{\mathrm{defect}}$. -/
def coupledCSAction {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    (A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ)
    (ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ) : ℂ :=
  regChernSimonsAction A + defectAction a b U₀ V₀ A φ ψ

/-- Full $GL_N(\mathbb{C})$ gauge invariance of the coupled action
$S = S_{4d} + S_{\mathrm{defect}}$ under
$(A, \phi_m, \psi_n) \mapsto ({}^g A, (g \circ \iota_{a_m})\phi_m,
(g \circ \iota_{b_n})\psi_n)$. -/
theorem coupledCSAction_gaugeTransform {N N₁ N₂ : ℕ} (a : Fin N₁ → ℂ) (b : Fin N₂ → ℂ)
    (U₀ : Fin N₁ → Matrix (Fin N) (Fin N) ℂ) (V₀ : Fin N₂ → Matrix (Fin N) (Fin N) ℂ)
    {g : Spacetime → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {A : Spacetime → Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ}
    {φ : Fin N₁ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    {ψ : Fin N₂ → Worldsheet → Matrix.GeneralLinearGroup (Fin N) ℂ}
    (hg : ContDiff ℝ 2 (fun q ↦ (g q).1))
    (hginv : Differentiable ℝ (fun q ↦ (g q)⁻¹.1)) (hA : Differentiable ℝ A)
    (hφ : ∀ m : Fin N₁, Differentiable ℝ (fun t ↦ (φ m t).1))
    (hψ : ∀ n : Fin N₂, Differentiable ℝ (fun t ↦ (ψ n t).1))
    (hintA : Integrable (fun p ↦ regChernSimons4Form A p spacetimeBasis))
    (hintU : ∀ m : Fin N₁,
      Integrable (fun s ↦ defectFormU (a m) (U₀ m) A (φ m) s worldsheetBasis))
    (hintV : ∀ n : Fin N₂,
      Integrable (fun s ↦ defectFormV (b n) (V₀ n) A (ψ n) s worldsheetBasis)) :
    (Integrable (fun p ↦ regChernSimons4Form (gaugeTransformConn g A) p spacetimeBasis) ∧
      (∀ m : Fin N₁, Integrable (fun s ↦ defectFormU (a m) (U₀ m) (gaugeTransformConn g A)
        (fun t ↦ g (defectEmbed (a m) t) * φ m t) s worldsheetBasis)) ∧
      (∀ n : Fin N₂, Integrable (fun s ↦ defectFormV (b n) (V₀ n) (gaugeTransformConn g A)
        (fun t ↦ g (defectEmbed (b n) t) * ψ n t) s worldsheetBasis))) ∧
      coupledCSAction a b U₀ V₀ (gaugeTransformConn g A)
        (fun m s ↦ g (defectEmbed (a m) s) * φ m s)
        (fun n s ↦ g (defectEmbed (b n) s) * ψ n s) =
        coupledCSAction a b U₀ V₀ A φ ψ := by
  have hgdiff : Differentiable ℝ (fun q ↦ (g q).1) :=
    (hg.of_le one_le_two).differentiable one_ne_zero
  obtain ⟨hintA', h4d⟩ := regChernSimonsAction_gaugeTransform hg hginv hA hintA
  have hU_pt (m : Fin N₁) :
      (fun s ↦ defectFormU (a m) (U₀ m) (gaugeTransformConn g A)
        (fun t ↦ g (defectEmbed (a m) t) * φ m t) s worldsheetBasis) =
      fun s ↦ defectFormU (a m) (U₀ m) A (φ m) s worldsheetBasis := funext fun s ↦ by
    simp only [defectFormU_def, defectCovDeriv_gaugeTransform _ (hgdiff _) (hφ m s)]
  have hV_pt (n : Fin N₂) :
      (fun s ↦ defectFormV (b n) (V₀ n) (gaugeTransformConn g A)
        (fun t ↦ g (defectEmbed (b n) t) * ψ n t) s worldsheetBasis) =
      fun s ↦ defectFormV (b n) (V₀ n) A (ψ n) s worldsheetBasis := funext fun s ↦ by
    simp only [defectFormV_def, defectCovDeriv_gaugeTransform _ (hgdiff _) (hψ n s)]
  refine ⟨⟨hintA', fun m ↦ (hintU m).congr (ae_of_all _ fun s ↦ (congrFun (hU_pt m) s).symm),
    fun n ↦ (hintV n).congr (ae_of_all _ fun s ↦ (congrFun (hV_pt n) s).symm)⟩, ?_⟩
  have hU_int (m : Fin N₁) :
      (∫ s, defectFormU (a m) (U₀ m) (gaugeTransformConn g A)
        (fun s ↦ g (defectEmbed (a m) s) * φ m s) s worldsheetBasis) =
      ∫ s, defectFormU (a m) (U₀ m) A (φ m) s worldsheetBasis := by
    simp only [hU_pt m]
  have hV_int (n : Fin N₂) :
      (∫ s, defectFormV (b n) (V₀ n) (gaugeTransformConn g A)
        (fun s ↦ g (defectEmbed (b n) s) * ψ n s) s worldsheetBasis) =
      ∫ s, defectFormV (b n) (V₀ n) A (ψ n) s worldsheetBasis := by
    simp only [hV_pt n]
  simp only [coupledCSAction, defectAction_def, h4d, hU_int, hV_int]

/-- Reconstruct a $\mathfrak{gl}_N(\mathbb{C})$-valued 1-form $A = A_\eta d\eta + A_\xi d\xi +
A_{\bar{z}} d\bar{z}$ on `Spacetime` from its components. -/
def connOfComponents {N : ℕ}
    (A_eta A_xi A_zbar : Spacetime → Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    Spacetime [⋀^Fin 1]→L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
  scalarMatWedge dEtaForm (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (A_eta p)) +
    scalarMatWedge dXiForm (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (A_xi p)) +
    scalarMatWedge dzBarForm
      (ContinuousAlternatingMap.constOfIsEmpty ℝ Spacetime (Fin 0) (A_zbar p))

@[simp, grind =]
theorem connOfComponents_apply {N : ℕ}
    (A_eta A_xi A_zbar : Spacetime → Matrix (Fin N) (Fin N) ℂ) (p : Spacetime)
    (v : Fin 1 → Spacetime) :
    connOfComponents A_eta A_xi A_zbar p v =
      (v 0 ηIdx : ℂ) • A_eta p + (v 0 ξIdx : ℂ) • A_xi p +
        ((v 0 xIdx : ℂ) - Complex.I * (v 0 yIdx : ℂ)) • A_zbar p := by
  simp [connOfComponents, scalarMatWedge_constOfIsEmpty_right]

/-- Partial derivative $\partial_\eta f$ along `ηIdx` on `Spacetime`. -/
def spacetimePartialEta {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Spacetime → F) (p : Spacetime) : F :=
  fderiv ℝ f p (Pi.single ηIdx 1)

/-- Partial derivative $\partial_\xi f$ along `ξIdx` on `Spacetime`. -/
def spacetimePartialXi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Spacetime → F) (p : Spacetime) : F :=
  fderiv ℝ f p (Pi.single ξIdx 1)

/-- Holomorphic Wirtinger partial derivative $\partial_z f = \frac{1}{2}(\partial_x - i\partial_y)f$
on `Spacetime`. -/
def partialZ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℂ F]
    (f : Spacetime → F) (p : Spacetime) : F :=
  (2 : ℂ)⁻¹ • (fderiv ℝ f p (Pi.single xIdx 1) - Complex.I • fderiv ℝ f p (Pi.single yIdx 1))

theorem partialZ_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℂ F]
    (f : Spacetime → F) (p : Spacetime) :
    partialZ f p =
      (2 : ℂ)⁻¹ •
        (fderiv ℝ f p (Pi.single xIdx 1) - Complex.I • fderiv ℝ f p (Pi.single yIdx 1)) := rfl

/-- Anti-holomorphic Wirtinger partial derivative
$\partial_{\bar{z}} f = \frac{1}{2}(\partial_x + i\partial_y)f$ on `Spacetime`. -/
def partialZBar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℂ F]
    (f : Spacetime → F) (p : Spacetime) : F :=
  (2 : ℂ)⁻¹ • (fderiv ℝ f p (Pi.single xIdx 1) + Complex.I • fderiv ℝ f p (Pi.single yIdx 1))

theorem partialZBar_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℂ F]
    (f : Spacetime → F) (p : Spacetime) :
    partialZBar f p =
      (2 : ℂ)⁻¹ •
        (fderiv ℝ f p (Pi.single xIdx 1) + Complex.I • fderiv ℝ f p (Pi.single yIdx 1)) := rfl

/-- Curvature component $F_{\eta\xi} = \partial_\eta A_\xi - \partial_\xi A_\eta +
[A_\eta, A_\xi]$. -/
def curvatureEtaXi {N : ℕ}
    (A_eta A_xi : Spacetime → Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    Matrix (Fin N) (Fin N) ℂ :=
  spacetimePartialEta A_xi p - spacetimePartialXi A_eta p + (A_eta p * A_xi p - A_xi p * A_eta p)

/-- Curvature component $F_{\bar{z}\xi} = \partial_{\bar{z}} A_\xi - \partial_\xi A_{\bar{z}} +
[A_{\bar{z}}, A_\xi]$. -/
def curvatureZBarXi {N : ℕ}
    (A_xi A_zbar : Spacetime → Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    Matrix (Fin N) (Fin N) ℂ :=
  partialZBar A_xi p - spacetimePartialXi A_zbar p + (A_zbar p * A_xi p - A_xi p * A_zbar p)

/-- Curvature component $F_{\bar{z}\eta} = \partial_{\bar{z}} A_\eta - \partial_\eta A_{\bar{z}} +
[A_{\bar{z}}, A_\eta]$. -/
def curvatureZBarEta {N : ℕ}
    (A_eta A_zbar : Spacetime → Matrix (Fin N) (Fin N) ℂ) (p : Spacetime) :
    Matrix (Fin N) (Fin N) ℂ :=
  partialZBar A_eta p - spacetimePartialEta A_zbar p + (A_zbar p * A_eta p - A_eta p * A_zbar p)

private lemma diffAt_connOfComponents {N : ℕ}
    {A_eta A_xi A_zbar : Spacetime → Matrix (Fin N) (Fin N) ℂ} {p : Spacetime}
    (hη : DifferentiableAt ℝ A_eta p) (hξ : DifferentiableAt ℝ A_xi p)
    (hzb : DifferentiableAt ℝ A_zbar p) :
    DifferentiableAt ℝ (connOfComponents A_eta A_xi A_zbar) p :=
  ((differentiableAt_scalarMatWedge (differentiableAt_const _)
      (differentiableAt_constOfIsEmpty hη)).add
    (differentiableAt_scalarMatWedge (differentiableAt_const _)
      (differentiableAt_constOfIsEmpty hξ))).add
    (differentiableAt_scalarMatWedge (differentiableAt_const _)
      (differentiableAt_constOfIsEmpty hzb))

/-- Evaluation of $F(A)$ on $(\partial_\eta, \partial_\xi)$ recovers $F_{\eta\xi}$. -/
theorem matCurvature_connOfComponents_eta_xi {N : ℕ}
    {A_eta A_xi A_zbar : Spacetime → Matrix (Fin N) (Fin N) ℂ} {p : Spacetime}
    (hη : DifferentiableAt ℝ A_eta p) (hξ : DifferentiableAt ℝ A_xi p)
    (hzb : DifferentiableAt ℝ A_zbar p) :
    matCurvature (connOfComponents A_eta A_xi A_zbar) p
        ![Pi.single ηIdx 1, Pi.single ξIdx 1] =
      curvatureEtaXi A_eta A_xi p := by
  rw [matCurvature_def, ContinuousAlternatingMap.add_apply,
    extDerivMat_apply_pair (diffAt_connOfComponents hη hξ hzb)]
  have h1 : (fun q ↦ connOfComponents A_eta A_xi A_zbar q (fun _ ↦ Pi.single ξIdx 1)) = A_xi := by
    funext q; simp [ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have h0 : (fun q ↦ connOfComponents A_eta A_xi A_zbar q (fun _ ↦ Pi.single ηIdx 1)) = A_eta := by
    funext q; simp [ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  rw [h1, h0]
  simp [matWedge_one_one_apply, curvatureEtaXi, spacetimePartialEta, spacetimePartialXi,
    ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  rfl

/-- Complexified evaluation of $F(A)$ along $(\partial_{\bar{z}}, \partial_\xi) =
\frac{1}{2}(\partial_x + i\partial_y, \partial_\xi)$ recovers $F_{\bar{z}\xi}$. -/
theorem matCurvature_connOfComponents_zbar_xi {N : ℕ}
    {A_eta A_xi A_zbar : Spacetime → Matrix (Fin N) (Fin N) ℂ} {p : Spacetime}
    (hη : DifferentiableAt ℝ A_eta p) (hξ : DifferentiableAt ℝ A_xi p)
    (hzb : DifferentiableAt ℝ A_zbar p) :
    (2 : ℂ)⁻¹ •
        (matCurvature (connOfComponents A_eta A_xi A_zbar) p
            ![Pi.single xIdx 1, Pi.single ξIdx 1] +
          Complex.I • matCurvature (connOfComponents A_eta A_xi A_zbar) p
            ![Pi.single yIdx 1, Pi.single ξIdx 1]) =
      curvatureZBarXi A_xi A_zbar p := by
  have hA := diffAt_connOfComponents hη hξ hzb
  have h_xi :
      (fun q ↦ connOfComponents A_eta A_xi A_zbar q (fun _ ↦ Pi.single ξIdx 1)) = A_xi := by
    funext q; simp [ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have h_x :
      (fun q ↦ connOfComponents A_eta A_xi A_zbar q (fun _ ↦ Pi.single xIdx 1)) = A_zbar := by
    funext q; simp [ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have h_y : (fun q ↦ connOfComponents A_eta A_xi A_zbar q (fun _ ↦ Pi.single yIdx 1)) =
      fun q ↦ (-Complex.I) • A_zbar q := by
    funext q; simp [ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have hfd_y : fderiv ℝ (fun q ↦ (-Complex.I) • A_zbar q) p (Pi.single ξIdx 1) =
      (-Complex.I) • fderiv ℝ A_zbar p (Pi.single ξIdx 1) :=
    DFunLike.congr_fun (((scalarMatMulCLM N (-Complex.I)).hasFDerivAt.comp p
      hzb.hasFDerivAt).fderiv) (Pi.single ξIdx 1)
  rw [matCurvature_def, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.add_apply, extDerivMat_apply_pair hA, extDerivMat_apply_pair hA,
    h_xi, h_x, h_y, hfd_y]
  change _ = (2 : ℂ)⁻¹ • (fderiv ℝ A_xi p (Pi.single xIdx 1) +
      Complex.I • fderiv ℝ A_xi p (Pi.single yIdx 1)) -
    fderiv ℝ A_zbar p (Pi.single ξIdx 1) + (A_zbar p * A_xi p - A_xi p * A_zbar p)
  ext i j
  simp only [matWedge_one_one_apply, connOfComponents_apply, Matrix.cons_val_zero,
    Pi.single_apply, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num
  ring_nf; simp only [Complex.I_sq]; ring

/-- Complexified evaluation of $F(A)$ along $(\partial_{\bar{z}}, \partial_\eta) =
\frac{1}{2}(\partial_x + i\partial_y, \partial_\eta)$ recovers $F_{\bar{z}\eta}$. -/
theorem matCurvature_connOfComponents_zbar_eta {N : ℕ}
    {A_eta A_xi A_zbar : Spacetime → Matrix (Fin N) (Fin N) ℂ} {p : Spacetime}
    (hη : DifferentiableAt ℝ A_eta p) (hξ : DifferentiableAt ℝ A_xi p)
    (hzb : DifferentiableAt ℝ A_zbar p) :
    (2 : ℂ)⁻¹ •
        (matCurvature (connOfComponents A_eta A_xi A_zbar) p
            ![Pi.single xIdx 1, Pi.single ηIdx 1] +
          Complex.I • matCurvature (connOfComponents A_eta A_xi A_zbar) p
            ![Pi.single yIdx 1, Pi.single ηIdx 1]) =
      curvatureZBarEta A_eta A_zbar p := by
  have hA := diffAt_connOfComponents hη hξ hzb
  have h_eta :
      (fun q ↦ connOfComponents A_eta A_xi A_zbar q (fun _ ↦ Pi.single ηIdx 1)) = A_eta := by
    funext q; simp [ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have h_x :
      (fun q ↦ connOfComponents A_eta A_xi A_zbar q (fun _ ↦ Pi.single xIdx 1)) = A_zbar := by
    funext q; simp [ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have h_y : (fun q ↦ connOfComponents A_eta A_xi A_zbar q (fun _ ↦ Pi.single yIdx 1)) =
      fun q ↦ (-Complex.I) • A_zbar q := by
    funext q; simp [ηIdx_def, ξIdx_def, xIdx_def, yIdx_def]
  have hfd_y : fderiv ℝ (fun q ↦ (-Complex.I) • A_zbar q) p (Pi.single ηIdx 1) =
      (-Complex.I) • fderiv ℝ A_zbar p (Pi.single ηIdx 1) :=
    DFunLike.congr_fun (((scalarMatMulCLM N (-Complex.I)).hasFDerivAt.comp p
      hzb.hasFDerivAt).fderiv) (Pi.single ηIdx 1)
  rw [matCurvature_def, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.add_apply, extDerivMat_apply_pair hA, extDerivMat_apply_pair hA,
    h_eta, h_x, h_y, hfd_y]
  change _ = (2 : ℂ)⁻¹ • (fderiv ℝ A_eta p (Pi.single xIdx 1) +
      Complex.I • fderiv ℝ A_eta p (Pi.single yIdx 1)) -
    fderiv ℝ A_zbar p (Pi.single ηIdx 1) + (A_zbar p * A_eta p - A_eta p * A_zbar p)
  ext i j
  simp only [matWedge_one_one_apply, connOfComponents_apply, Matrix.cons_val_zero,
    Pi.single_apply, ηIdx_def, ξIdx_def, xIdx_def, yIdx_def,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  norm_num
  ring_nf; simp only [Complex.I_sq]; ring

end SurfaceDefects

end Papers.arxiv_2012_04431

end
