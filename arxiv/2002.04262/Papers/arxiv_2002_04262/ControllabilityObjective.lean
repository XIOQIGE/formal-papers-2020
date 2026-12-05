module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuhiro Sato, Akiko Takeda,
   "Controllability maximization of large-scale systems using projected gradient method",
   arXiv:2002.04262v1, https://arxiv.org/abs/2002.04262. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See the accompanying README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Continuous-Time Controllability Gramian and Strictly Concave Trace Objective

This module formalizes the continuous-time controllability Gramian $\mathcal{C}_T(B)$,
minimum-energy steering, Rayleigh–Ritz and trace-inverse bounds, the controllability objective
$h(B) := -\mathrm{tr}(\mathcal{C}_T(B))$, its unboundedness under $\|B\|_0 \le s$, the Gramian
kernel $H(A, T)$, strict concavity and Frobenius gradient/Lipschitz regularity of $h$, and Metzler
positivity and strict entrywise monotonicity from Kazuhiro Sato and Akiko Takeda,
*"Controllability maximization of large-scale systems using projected gradient method"*
(`arXiv:2002.04262v1`).

## Main declarations (`namespace Papers.arxiv_2002_04262`)

- **Gramian & steering**: `ctsControllabilityGramian`, `ctsMinEnergyInput`,
  `isControllable_iff_posDef_ctsControllabilityGramian`,
  `isControllable_iff_forall_exists_ctsInput`,
  `min_energy_le_integral_dotProduct_of_steers`.
- **Spectral bounds & unboundedness**: `gramianMinEigenvalue`, `gramianMaxEigenvalue`,
  `rayleigh_ritz_ctsControllabilityGramian_inv`,
  `card_sq_div_trace_le_trace_inv_ctsControllabilityGramian`,
  `card_div_trace_lt_trace_inv_ctsControllabilityGramian`,
  `exists_controllable_fin_one_trace_inv_eq_div_trace`, `controllabilityObj`,
  `tendsto_controllabilityObj_smul_atBot`, `not_bddBelow_controllabilityObj_nnz_le`.
- **Kernel, calculus, concavity, Lipschitz & Metzler theory**: `gramianKernel`,
  `posDef_neg_gramianKernel`, `controllabilityGrad`, `controllabilityFDeriv`,
  `hasFDerivAt_controllabilityObj`, `hasGradientAt_controllabilityObj`,
  `strictConcaveOn_controllabilityObj`, `controllabilityLipschitzConst`,
  `norm_controllabilityGrad_sub_le`, `lipschitzWith_controllabilityGrad`,
  `isEntrywiseNonneg_neg_gramianKernel`, `neg_gramianKernel_diag_pos`,
  `isEntrywiseNonneg_neg_controllabilityGrad`, `controllabilityObj_lt_of_entrywise_le_of_ne`.

## Source correspondence

Corresponds to `arXiv:2002.04262v1`, `\label{system}`, `\label{Sec2}`, `\label{Rayleigh}`,
`\label{problem0}`, `\label{lem_h}`, `\label{thm1}`, `\label{nabla_h}`, `\label{cor1}`,
`\label{LAT}`, `\label{Lipschitz}` (lines 614–798 and 1151–1156).

## Formalization Notes

- **Section II, p. 2, line 643 (`arXiv:2002.04262v1`)**: The motivating inequality
  $\mathrm{tr}(\mathcal{C}_T^{-1}(B)) > n / \mathrm{tr}(\mathcal{C}_T(B))$ omits $n \ge 2$.
  Cauchy–Schwarz gives $\mathrm{tr}(\mathcal{C}_T^{-1}(B)) \ge n^2 / \mathrm{tr}(\mathcal{C}_T(B))$
  for all $n \ge 1$ (`card_sq_div_trace_le_trace_inv_ctsControllabilityGramian`), hence strict
  inequality for $n \ge 2$ (`card_div_trace_lt_trace_inv_ctsControllabilityGramian`), while equality
  holds identically for $n = 1$ (`exists_controllable_fin_one_trace_inv_eq_div_trace`).
-/

@[expose] public section
namespace Papers.arxiv_2002_04262
open MeasureTheory Matrix

private lemma exp_neg_smul_mul_exp_smul_any {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (s : ℝ) : NormedSpace.exp ((-s) • M) * NormedSpace.exp (s • M) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl M).smul_left (-s)).smul_right s),
    ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

/-! ### 1. Continuous-Time Controllability Gramian -/

section L2GramianTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

section GramianAndSteering
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private lemma continuous_exp_smul_l2 (M : Matrix n n ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • M) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const M t).continuousAt

private lemma continuous_ctsGramianIntegrand (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) :
    Continuous fun t : ℝ ↦
      NormedSpace.exp ((T - t) • A) * B * Bᵀ * NormedSpace.exp ((T - t) • Aᵀ) := by
  have heq : (fun t : ℝ ↦
      NormedSpace.exp ((T - t) • A) * B * Bᵀ * NormedSpace.exp ((T - t) • Aᵀ)) =
      fun t : ℝ ↦ NormedSpace.exp ((T - t) • A) * (B * Bᵀ) * NormedSpace.exp ((T - t) • Aᵀ) := by
    funext t; rw [Matrix.mul_assoc (NormedSpace.exp ((T - t) • A)) B Bᵀ]
  rw [heq]
  exact (((continuous_exp_smul_l2 A).comp (continuous_const.sub continuous_id)).mul
    continuous_const).mul ((continuous_exp_smul_l2 Aᵀ).comp (continuous_const.sub continuous_id))

/-- Continuous-time controllability Gramian
$\mathcal{C}_T(B) = \int_0^T e^{(T - t) A} B B^\top e^{(T - t) A^\top}\,dt$. -/
noncomputable def ctsControllabilityGramian (A : Matrix n n ℝ) (T : ℝ)
    (B : Matrix n m ℝ) : Matrix n n ℝ :=
  ∫ t in (0 : ℝ)..T, NormedSpace.exp ((T - t) • A) * B * Bᵀ * NormedSpace.exp ((T - t) • Aᵀ)

/-- Defining integral formula for `Matrix.ctsControllabilityGramian`. -/
theorem ctsControllabilityGramian_def (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) :
    ctsControllabilityGramian A T B = ∫ t in (0 : ℝ)..T,
      NormedSpace.exp ((T - t) • A) * B * Bᵀ * NormedSpace.exp ((T - t) • Aᵀ) := rfl

@[simp, grind =] lemma ctsControllabilityGramian_zero_horizon (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) : ctsControllabilityGramian A 0 B = 0 := by
  simp [ctsControllabilityGramian_def]

@[simp] lemma ctsControllabilityGramian_zero_input (A : Matrix n n ℝ) (T : ℝ) :
    ctsControllabilityGramian A T (0 : Matrix n m ℝ) = 0 := by simp [ctsControllabilityGramian_def]

/-- Quadratic scaling $\mathcal{C}_T(\beta B) = \beta^2 \mathcal{C}_T(B)$. -/
theorem ctsControllabilityGramian_smul (A : Matrix n n ℝ) (T : ℝ) (β : ℝ) (B : Matrix n m ℝ) :
    ctsControllabilityGramian A T (β • B) = β ^ 2 • ctsControllabilityGramian A T B := by
  rw [ctsControllabilityGramian_def, ctsControllabilityGramian_def,
    ← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr fun _ _ ↦ by
    rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, smul_smul, sq]

/-- Exact change-of-variables bridge to `Matrix.weightedControllabilityGramian` on $[-T, 0]$. -/
theorem ctsControllabilityGramian_eq_weightedControllabilityGramian (A : Matrix n n ℝ) (T : ℝ)
    (B : Matrix n m ℝ) :
    ctsControllabilityGramian A T B = weightedControllabilityGramian A B (fun _ ↦ 1) (-T) 0 := by
  let g : ℝ → Matrix n n ℝ := fun u ↦ NormedSpace.exp (u • A) * B * Bᵀ * NormedSpace.exp (u • Aᵀ)
  have h1 : ctsControllabilityGramian A T B = ∫ u in (0 : ℝ)..T, g u := by
    simpa only [ctsControllabilityGramian_def, g, sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := T) g T
  have h2 : weightedControllabilityGramian A B (fun _ ↦ 1) (-T) 0 = ∫ u in (0 : ℝ)..T, g u := by
    simpa only [weightedControllabilityGramian_def, g, one_smul, neg_zero, neg_neg] using
      intervalIntegral.integral_comp_neg (a := -T) (b := 0) g
  exact h1.trans h2.symm

@[simp] lemma transpose_ctsControllabilityGramian (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) :
    (ctsControllabilityGramian A T B)ᵀ = ctsControllabilityGramian A T B := by
  rw [ctsControllabilityGramian_eq_weightedControllabilityGramian,
    transpose_weightedControllabilityGramian]

/-- The continuous-time controllability Gramian $\mathcal{C}_T(B)$ is symmetric. -/
theorem isSymm_ctsControllabilityGramian (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) :
    (ctsControllabilityGramian A T B).IsSymm := transpose_ctsControllabilityGramian A T B

/-- The continuous-time controllability Gramian $\mathcal{C}_T(B)$ is real Hermitian. -/
theorem isHermitian_ctsControllabilityGramian (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) :
    (ctsControllabilityGramian A T B).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_ctsControllabilityGramian A T B)

/-- Quadratic-form integral identity for `Matrix.ctsControllabilityGramian` when $0 \le T$. -/
theorem dotProduct_ctsControllabilityGramian_mulVec (A : Matrix n n ℝ) {T : ℝ} (B : Matrix n m ℝ)
    (hT : 0 ≤ T) (x : n → ℝ) : x ⬝ᵥ (ctsControllabilityGramian A T B *ᵥ x) =
      ∫ t in (0 : ℝ)..T, (Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ x)) ⬝ᵥ
        (Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ x)) := by
  let q : ℝ → ℝ := fun u ↦
    (Bᵀ *ᵥ (NormedSpace.exp (u • Aᵀ) *ᵥ x)) ⬝ᵥ (Bᵀ *ᵥ (NormedSpace.exp (u • Aᵀ) *ᵥ x))
  rw [ctsControllabilityGramian_eq_weightedControllabilityGramian,
    dotProduct_weightedControllabilityGramian_mulVec A B (by linarith : -T ≤ 0)
      continuousOn_const x]
  have h1 : (∫ s in (-T)..(0 : ℝ), 1 * q (-s)) = ∫ u in (0 : ℝ)..T, q u := by
    simpa only [one_mul, neg_zero, neg_neg] using
      intervalIntegral.integral_comp_neg (a := -T) (b := 0) q
  have h2 : (∫ t in (0 : ℝ)..T, q (T - t)) = ∫ u in (0 : ℝ)..T, q u := by
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := T) q T
  exact h1.trans h2.symm

/-- For $0 \le T$, $\mathcal{C}_T(B)$ is positive semidefinite. -/
theorem posSemidef_ctsControllabilityGramian (A : Matrix n n ℝ) {T : ℝ} (B : Matrix n m ℝ)
    (hT : 0 ≤ T) : (ctsControllabilityGramian A T B).PosSemidef := by
  rw [ctsControllabilityGramian_eq_weightedControllabilityGramian]
  exact posSemidef_weightedControllabilityGramian A B (by linarith) continuousOn_const
    fun _ _ ↦ zero_le_one

/-- For $0 < T$, $(A, B)$ is controllable if and only if $\mathcal{C}_T(B)$ is positive definite. -/
theorem isControllable_iff_posDef_ctsControllabilityGramian {A : Matrix n n ℝ} {T : ℝ}
    {B : Matrix n m ℝ} (hT : 0 < T) :
    IsControllable A B ↔ (ctsControllabilityGramian A T B).PosDef := by
  rw [ctsControllabilityGramian_eq_weightedControllabilityGramian]
  exact isControllable_iff_posDef_weightedControllabilityGramian (by linarith : -T < 0)
    continuousOn_const (fun _ _ ↦ zero_le_one) ⟨-T / 2, ⟨by linarith, by linarith⟩, zero_lt_one⟩

/-- For $0 < T$, controllability of $(A, B)$ implies invertibility of $\mathcal{C}_T(B)$. -/
theorem isUnit_ctsControllabilityGramian_of_isControllable {A : Matrix n n ℝ} {T : ℝ}
    {B : Matrix n m ℝ} (hctrl : IsControllable A B) (hT : 0 < T) :
    IsUnit (ctsControllabilityGramian A T B) :=
  ((isControllable_iff_posDef_ctsControllabilityGramian hT).mp hctrl).isUnit

private lemma trace_ctsControllabilityGramian (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) :
    (ctsControllabilityGramian A T B).trace = ∫ t in (0 : ℝ)..T,
      (NormedSpace.exp ((T - t) • A) * B * Bᵀ * NormedSpace.exp ((T - t) • Aᵀ)).trace := by
  let trCLM : Matrix n n ℝ →L[ℝ] ℝ := (Matrix.traceLinearMap n ℝ ℝ).toContinuousLinearMap
  have hint : IntervalIntegrable _ volume 0 T :=
    (continuous_ctsGramianIntegrand A T B).intervalIntegrable 0 T
  change trCLM (ctsControllabilityGramian A T B) = _
  rw [ctsControllabilityGramian_def, ← trCLM.intervalIntegral_comp_comm hint]; rfl

/-! ### 2. Continuous-Time Reachability and Minimum-Energy Control -/

private noncomputable def mulVecRightCLM (z : n → ℝ) : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
  ((LinearMap.mk₂ ℝ (fun (M : Matrix n n ℝ) (w : n → ℝ) ↦ M *ᵥ w)
    (fun _ _ _ ↦ add_mulVec _ _ _) (fun _ _ _ ↦ smul_mulVec _ _ _)
    (fun _ _ _ ↦ mulVec_add _ _ _) (fun _ _ _ ↦ mulVec_smul _ _ _)).flip z).toContinuousLinearMap

private noncomputable def dotLeftCLM (z : n → ℝ) : (n → ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun y ↦ z ⬝ᵥ y, map_add' := fun y₁ y₂ ↦ dotProduct_add z y₁ y₂
     map_smul' := fun c y ↦ by simp [dotProduct_smul] } : (n → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- Minimum-energy continuous-time steering control
$u^*(t) = B^\top e^{(T - t) A^\top} \mathcal{C}_T(B)^{-1} x_T$. -/
noncomputable def ctsMinEnergyInput (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ)
    (xT : n → ℝ) (t : ℝ) : m → ℝ :=
  Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ ((ctsControllabilityGramian A T B)⁻¹ *ᵥ xT))

/-- Defining formula for `Matrix.ctsMinEnergyInput`. -/
theorem ctsMinEnergyInput_def (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) (xT : n → ℝ)
    (t : ℝ) : ctsMinEnergyInput A T B xT t =
      Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ ((ctsControllabilityGramian A T B)⁻¹ *ᵥ xT)) := rfl

/-- Continuity of `Matrix.ctsMinEnergyInput`. -/
theorem continuous_ctsMinEnergyInput (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ)
    (xT : n → ℝ) : Continuous (ctsMinEnergyInput A T B xT) :=
  (Bᵀ.mulVecLin.toContinuousLinearMap.comp
    (mulVecRightCLM ((ctsControllabilityGramian A T B)⁻¹ *ᵥ xT))).continuous.comp
    ((continuous_exp_smul_l2 Aᵀ).comp (continuous_const.sub continuous_id))

private lemma dotProduct_exp_mulVec_mulVec (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ)
    (z : n → ℝ) (w : m → ℝ) (t : ℝ) :
    (Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ z)) ⬝ᵥ w =
      z ⬝ᵥ (NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ w)) := by
  have hexpT : (NormedSpace.exp ((T - t) • A))ᵀ = NormedSpace.exp ((T - t) • Aᵀ) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  rw [dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← mulVec_transpose, hexpT]

private lemma intervalIntegrable_exp_mulVec_mulVec (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {T : ℝ} {u : ℝ → m → ℝ} (hu : IntervalIntegrable u volume 0 T) :
    IntervalIntegrable (fun t ↦ NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ u t)) volume 0 T := by
  have hBu : IntervalIntegrable (fun t ↦ B *ᵥ u t) volume 0 T :=
    ⟨B.mulVecLin.toContinuousLinearMap.integrable_comp hu.1,
      B.mulVecLin.toContinuousLinearMap.integrable_comp hu.2⟩
  have heq : (fun t ↦ NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ u t)) = ∑ i : n, ∑ j : n,
      fun t ↦ NormedSpace.exp ((T - t) • A) i j • Pi.single i ((B *ᵥ u t) j) := by
    ext t i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦
    IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  let P : (n → ℝ) →L[ℝ] (n → ℝ) := (LinearMap.single ℝ (fun _ : n ↦ ℝ) i).toContinuousLinearMap.comp
    (ContinuousLinearMap.proj (R := ℝ) j)
  exact IntervalIntegrable.continuousOn_smul ⟨P.integrable_comp hBu.1, P.integrable_comp hBu.2⟩
    ((((continuous_apply j).comp (continuous_apply i : Continuous fun N : Matrix n n ℝ ↦ N i)).comp
      ((continuous_exp_smul_l2 A).comp (continuous_const.sub continuous_id))).continuousOn)

private lemma integral_adjoint_dotProduct (A : Matrix n n ℝ) {T : ℝ} (B : Matrix n m ℝ)
    (z : n → ℝ) {u : ℝ → m → ℝ} (hu : IntervalIntegrable u volume 0 T) :
    (∫ t in (0 : ℝ)..T, (Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ z)) ⬝ᵥ u t) =
      z ⬝ᵥ linearVariationOfConstants A (fun t ↦ B *ᵥ u t) 0 0 T := by
  have hcongr : (∫ t in (0 : ℝ)..T, (Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ z)) ⬝ᵥ u t) =
      ∫ t in (0 : ℝ)..T, dotLeftCLM z (NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ u t)) :=
    intervalIntegral.integral_congr fun t _ ↦ dotProduct_exp_mulVec_mulVec A T B z (u t) t
  rw [hcongr, (dotLeftCLM z).intervalIntegral_comp_comm
    (intervalIntegrable_exp_mulVec_mulVec A B hu), linearVariationOfConstants_def, mulVec_zero,
    zero_add]; rfl

/-- Under controllability and $0 < T$, `Matrix.ctsMinEnergyInput` steers $0$ to $x_T$. -/
theorem linearVariationOfConstants_ctsMinEnergyInput {A : Matrix n n ℝ} {T : ℝ}
    {B : Matrix n m ℝ} (hctrl : IsControllable A B) (hT : 0 < T) (xT : n → ℝ) :
    linearVariationOfConstants A (fun t ↦ B *ᵥ ctsMinEnergyInput A T B xT t) 0 0 T = xT := by
  set C := ctsControllabilityGramian A T B; set z : n → ℝ := C⁻¹ *ᵥ xT
  rw [linearVariationOfConstants_def, mulVec_zero, zero_add]
  have hcongr : (∫ s in (0 : ℝ)..T,
      NormedSpace.exp ((T - s) • A) *ᵥ (B *ᵥ ctsMinEnergyInput A T B xT s)) =
      ∫ s in (0 : ℝ)..T, mulVecRightCLM z
        (NormedSpace.exp ((T - s) • A) * B * Bᵀ * NormedSpace.exp ((T - s) • Aᵀ)) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      change _ = (NormedSpace.exp ((T - s) • A) * B * Bᵀ * NormedSpace.exp ((T - s) • Aᵀ)) *ᵥ z
      simp only [ctsMinEnergyInput_def, mulVec_mulVec, Matrix.mul_assoc, C, z]
  have hdet :=
    C.isUnit_iff_isUnit_det.mp (isUnit_ctsControllabilityGramian_of_isControllable hctrl hT)
  have hint : IntervalIntegrable _ volume 0 T :=
    (continuous_ctsGramianIntegrand A T B).intervalIntegrable 0 T
  rw [hcongr, (mulVecRightCLM z).intervalIntegral_comp_comm hint]
  change C *ᵥ (C⁻¹ *ᵥ xT) = xT; rw [mulVec_mulVec, Matrix.mul_nonsing_inv C hdet, one_mulVec]

/-- Continuous-time steering characterization of controllability (`\label{Sec2}`, lines 614–616). -/
theorem isControllable_iff_forall_exists_ctsInput {A : Matrix n n ℝ} {T : ℝ} {B : Matrix n m ℝ}
    (hT : 0 < T) : IsControllable A B ↔ ∀ xT : n → ℝ, ∃ u : ℝ → m → ℝ,
      ContinuousOn u (Set.Icc 0 T) ∧
        linearVariationOfConstants A (fun t ↦ B *ᵥ u t) 0 0 T = xT := by
  refine ⟨fun hctrl xT ↦ ⟨ctsMinEnergyInput A T B xT,
    (continuous_ctsMinEnergyInput A T B xT).continuousOn,
    linearVariationOfConstants_ctsMinEnergyInput hctrl hT xT⟩, fun hreach ↦ ?_⟩
  rw [isControllable_iff_posDef_ctsControllabilityGramian hT]
  refine posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_ctsControllabilityGramian A T B, fun x hx ↦ ?_⟩
  rw [star_trivial]
  have hnonneg : 0 ≤ x ⬝ᵥ (ctsControllabilityGramian A T B *ᵥ x) := by
    simpa [star_trivial] using
      (posSemidef_ctsControllabilityGramian A B hT.le).dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hx ?_
  set v : ℝ → m → ℝ := fun t ↦ Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ x)
  have hv_cont : Continuous v :=
    (Bᵀ.mulVecLin.toContinuousLinearMap.comp (mulVecRightCLM x)).continuous.comp
      ((continuous_exp_smul_l2 Aᵀ).comp (continuous_const.sub continuous_id))
  have hsq_cont : Continuous fun t : ℝ ↦ v t ⬝ᵥ v t := by
    change Continuous fun t : ℝ ↦ ∑ j : m, v t j * v t j; fun_prop
  have hv_ae : (fun t ↦ v t ⬝ᵥ v t) =ᵐ[volume.restrict (Set.Ioc 0 T)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
      (Filter.Eventually.of_forall fun t ↦ dotProduct_self_nonneg (v t))
      (hsq_cont.intervalIntegrable 0 T)).mp
      ((dotProduct_ctsControllabilityGramian_mulVec A B hT.le x).symm.trans hzero.symm)
  obtain ⟨u, hu_cont, hu_steer⟩ := hreach x
  have hxx : x ⬝ᵥ x = ∫ t in (0 : ℝ)..T, v t ⬝ᵥ u t := by
    rw [integral_adjoint_dotProduct A B x (hu_cont.intervalIntegrable_of_Icc hT.le), hu_steer]
  have hvu_zero : ∫ t in (0 : ℝ)..T, v t ⬝ᵥ u t = 0 := by
    rw [intervalIntegral.integral_of_le hT.le]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hv_ae] with t ht; simp [dotProduct_self_eq_zero.mp ht]
  exact dotProduct_self_eq_zero.mp (hxx.trans hvu_zero)

/-- Exact $L^2$ control energy of `Matrix.ctsMinEnergyInput` (`\label{Sec2}`, line 635). -/
theorem integral_dotProduct_ctsMinEnergyInput {A : Matrix n n ℝ} {T : ℝ} {B : Matrix n m ℝ}
    (hctrl : IsControllable A B) (hT : 0 < T) (xT : n → ℝ) :
    (∫ t in (0 : ℝ)..T, ctsMinEnergyInput A T B xT t ⬝ᵥ ctsMinEnergyInput A T B xT t) =
      xT ⬝ᵥ ((ctsControllabilityGramian A T B)⁻¹ *ᵥ xT) := by
  change (∫ t in (0 : ℝ)..T,
    (Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ ((ctsControllabilityGramian A T B)⁻¹ *ᵥ xT))) ⬝ᵥ
      ctsMinEnergyInput A T B xT t) = _
  rw [integral_adjoint_dotProduct A B _
      ((continuous_ctsMinEnergyInput A T B xT).intervalIntegrable 0 T),
    linearVariationOfConstants_ctsMinEnergyInput hctrl hT xT, dotProduct_comm]

/-- Pythagorean energy decomposition and global minimum-energy optimality (`\label{Sec2}`, lines
629–636) for any interval-integrable square-integrable steering control $u$. -/
theorem min_energy_le_integral_dotProduct_of_steers {A : Matrix n n ℝ} {T : ℝ}
    {B : Matrix n m ℝ} {xT : n → ℝ} {u : ℝ → m → ℝ} (hctrl : IsControllable A B) (hT : 0 < T)
    (hu : IntervalIntegrable u volume 0 T)
    (hu_sq : IntervalIntegrable (fun t ↦ u t ⬝ᵥ u t) volume 0 T)
    (hsteer : linearVariationOfConstants A (fun t ↦ B *ᵥ u t) 0 0 T = xT) :
    (∫ t in (0 : ℝ)..T, u t ⬝ᵥ u t) = xT ⬝ᵥ ((ctsControllabilityGramian A T B)⁻¹ *ᵥ xT) +
        (∫ t in (0 : ℝ)..T,
          (u t - ctsMinEnergyInput A T B xT t) ⬝ᵥ (u t - ctsMinEnergyInput A T B xT t)) ∧
      xT ⬝ᵥ ((ctsControllabilityGramian A T B)⁻¹ *ᵥ xT) ≤ ∫ t in (0 : ℝ)..T, u t ⬝ᵥ u t := by
  set uStar := ctsMinEnergyInput A T B xT
  have hcross_int : IntervalIntegrable (fun t ↦ uStar t ⬝ᵥ u t) volume 0 T := by
    set z : n → ℝ := (ctsControllabilityGramian A T B)⁻¹ *ᵥ xT
    have hint := intervalIntegrable_exp_mulVec_mulVec A B hu
    have heq : (fun t ↦ uStar t ⬝ᵥ u t) =
        fun t ↦ dotLeftCLM z (NormedSpace.exp ((T - t) • A) *ᵥ (B *ᵥ u t)) :=
      funext fun t ↦ dotProduct_exp_mulVec_mulVec A T B z (u t) t
    rw [heq]; exact ⟨(dotLeftCLM z).integrable_comp hint.1, (dotLeftCLM z).integrable_comp hint.2⟩
  have hstar_sq_int : IntervalIntegrable (fun t ↦ uStar t ⬝ᵥ uStar t) volume 0 T := by
    have hc := continuous_ctsMinEnergyInput A T B xT
    have hsq : Continuous fun t : ℝ ↦ ∑ j : m, uStar t j * uStar t j := by fun_prop
    exact hsq.intervalIntegrable 0 T
  have hcross_val : (∫ t in (0 : ℝ)..T, uStar t ⬝ᵥ u t) =
      xT ⬝ᵥ ((ctsControllabilityGramian A T B)⁻¹ *ᵥ xT) := by
    change (∫ t in (0 : ℝ)..T,
      (Bᵀ *ᵥ (NormedSpace.exp ((T - t) • Aᵀ) *ᵥ ((ctsControllabilityGramian A T B)⁻¹ *ᵥ xT))) ⬝ᵥ
        u t) = _
    rw [integral_adjoint_dotProduct A B _ hu, hsteer, dotProduct_comm]
  have hstar_val := integral_dotProduct_ctsMinEnergyInput hctrl hT xT
  have hexpand : (fun t ↦ (u t - uStar t) ⬝ᵥ (u t - uStar t)) =
      fun t ↦ (u t ⬝ᵥ u t - 2 * (uStar t ⬝ᵥ u t)) + uStar t ⬝ᵥ uStar t := funext fun t ↦ by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (u t) (uStar t)]; ring
  have hpyth : (∫ t in (0 : ℝ)..T, (u t - uStar t) ⬝ᵥ (u t - uStar t)) =
      (∫ t in (0 : ℝ)..T, u t ⬝ᵥ u t) - xT ⬝ᵥ ((ctsControllabilityGramian A T B)⁻¹ *ᵥ xT) := by
    rw [hexpand, intervalIntegral.integral_add (hu_sq.sub (hcross_int.const_mul 2)) hstar_sq_int,
      intervalIntegral.integral_sub hu_sq (hcross_int.const_mul 2),
      intervalIntegral.integral_const_mul, hcross_val, hstar_val]; ring
  have hdiff_nonneg : 0 ≤ ∫ t in (0 : ℝ)..T, (u t - uStar t) ⬝ᵥ (u t - uStar t) :=
    intervalIntegral.integral_nonneg hT.le fun t _ ↦ dotProduct_self_nonneg _
  exact ⟨by linarith, by linarith⟩

/-- Continuous-input specialization of `Matrix.min_energy_le_integral_dotProduct_of_steers`. -/
theorem min_energy_le_integral_dotProduct_of_continuousOn_steers {A : Matrix n n ℝ} {T : ℝ}
    {B : Matrix n m ℝ} {xT : n → ℝ} {u : ℝ → m → ℝ} (hctrl : IsControllable A B) (hT : 0 < T)
    (hu : ContinuousOn u (Set.Icc 0 T))
    (hsteer : linearVariationOfConstants A (fun t ↦ B *ᵥ u t) 0 0 T = xT) :
    (∫ t in (0 : ℝ)..T, u t ⬝ᵥ u t) = xT ⬝ᵥ ((ctsControllabilityGramian A T B)⁻¹ *ᵥ xT) +
        (∫ t in (0 : ℝ)..T,
          (u t - ctsMinEnergyInput A T B xT t) ⬝ᵥ (u t - ctsMinEnergyInput A T B xT t)) ∧
      xT ⬝ᵥ ((ctsControllabilityGramian A T B)⁻¹ *ᵥ xT) ≤ ∫ t in (0 : ℝ)..T, u t ⬝ᵥ u t := by
  have hdot : Continuous fun v : m → ℝ ↦ v ⬝ᵥ v := by
    change Continuous fun v : m → ℝ ↦ ∑ j : m, v j * v j; fun_prop
  exact min_energy_le_integral_dotProduct_of_steers hctrl hT
    (hu.intervalIntegrable_of_Icc hT.le)
    ((hdot.comp_continuousOn hu).intervalIntegrable_of_Icc hT.le) hsteer

/-! ### 3. Rayleigh–Ritz Bounds and Trace-Inverse Inequalities -/

section NonemptyState
variable [Nonempty n]

/-- Minimum eigenvalue $\lambda_{\min}(\mathcal{C}_T(B))$ on a nonempty state space. -/
noncomputable def gramianMinEigenvalue (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (isHermitian_ctsControllabilityGramian A T B).eigenvalues

/-- Defining formula for `Matrix.gramianMinEigenvalue`. -/
theorem gramianMinEigenvalue_def (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) :
    gramianMinEigenvalue A T B = Finset.univ.inf' Finset.univ_nonempty
      (isHermitian_ctsControllabilityGramian A T B).eigenvalues := rfl

/-- Maximum eigenvalue $\lambda_{\max}(\mathcal{C}_T(B))$ on a nonempty state space. -/
noncomputable def gramianMaxEigenvalue (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (isHermitian_ctsControllabilityGramian A T B).eigenvalues

/-- Defining formula for `Matrix.gramianMaxEigenvalue`. -/
theorem gramianMaxEigenvalue_def (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) :
    gramianMaxEigenvalue A T B = Finset.univ.sup' Finset.univ_nonempty
      (isHermitian_ctsControllabilityGramian A T B).eigenvalues := rfl

/-- Under controllability and $0 < T$, $\lambda_{\min}(\mathcal{C}_T(B)) > 0$. -/
theorem gramianMinEigenvalue_pos {A : Matrix n n ℝ} {T : ℝ} {B : Matrix n m ℝ}
    (hctrl : IsControllable A B) (hT : 0 < T) : 0 < gramianMinEigenvalue A T B :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    ((isControllable_iff_posDef_ctsControllabilityGramian hT).mp hctrl).eigenvalues_pos i

/-- $\lambda_{\min}(\mathcal{C}_T(B)) \le \lambda_{\max}(\mathcal{C}_T(B))$. -/
theorem gramianMinEigenvalue_le_gramianMaxEigenvalue (A : Matrix n n ℝ) (T : ℝ)
    (B : Matrix n m ℝ) : gramianMinEigenvalue A T B ≤ gramianMaxEigenvalue A T B :=
  let i₀ : n := Classical.arbitrary n
  (Finset.inf'_le _ (Finset.mem_univ i₀)).trans (Finset.le_sup' _ (Finset.mem_univ i₀))

/-- **Rayleigh–Ritz inequality for $\mathcal{C}_T(B)^{-1}$** (`\label{Rayleigh}`, lines 637–640). -/
theorem rayleigh_ritz_ctsControllabilityGramian_inv {A : Matrix n n ℝ} {T : ℝ} {B : Matrix n m ℝ}
    {xT : n → ℝ} (hctrl : IsControllable A B) (hT : 0 < T) (hxT : xT ≠ 0) :
    1 / gramianMaxEigenvalue A T B ≤
        (xT ⬝ᵥ ((ctsControllabilityGramian A T B)⁻¹ *ᵥ xT)) / (xT ⬝ᵥ xT) ∧
      (xT ⬝ᵥ ((ctsControllabilityGramian A T B)⁻¹ *ᵥ xT)) / (xT ⬝ᵥ xT) ≤
        1 / gramianMinEigenvalue A T B := by
  set C := ctsControllabilityGramian A T B
  have hC := isHermitian_ctsControllabilityGramian A T B
  have hpos : C.PosDef := (isControllable_iff_posDef_ctsControllabilityGramian hT).mp hctrl
  have hdet : IsUnit C.det := C.isUnit_iff_isUnit_det.mp hpos.isUnit
  set b := hC.eigenvectorBasis; set u : EuclideanSpace ℝ n := WithLp.toLp 2 xT
  set c : n → ℝ := fun i ↦ b.repr u i
  have hnorm_eq : xT ⬝ᵥ xT = ∑ i : n, c i ^ 2 := by
    have hinner : ⟪u, u⟫_ℝ = xT ⬝ᵥ xT := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hparseval := b.sum_sq_norm_inner_right u
    simp_rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] at hparseval
    rw [← hinner, real_inner_self_eq_norm_sq, ← hparseval]
  have hxT_pos :=
    lt_of_le_of_ne (dotProduct_self_nonneg xT) (Ne.symm (dotProduct_self_eq_zero.not.mpr hxT))
  have heig_inv : ∀ i : n, C⁻¹ *ᵥ ⇑(b i) = (hC.eigenvalues i)⁻¹ • ⇑(b i) := fun i ↦ by
    have hmul : C⁻¹ *ᵥ (C *ᵥ ⇑(b i)) = ⇑(b i) := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul C hdet, one_mulVec]
    rw [hC.mulVec_eigenvectorBasis i, mulVec_smul] at hmul
    exact ((inv_smul_eq_iff₀ (hpos.eigenvalues_pos i).ne').mpr hmul.symm).symm
  have hxT_sum : xT = ∑ i : n, c i • (⇑(b i) : n → ℝ) := by
    ext k; simpa [c, u] using congrArg (fun v : EuclideanSpace ℝ n ↦ v k) (b.sum_repr u).symm
  have hCinv_xT : WithLp.toLp 2 (C⁻¹ *ᵥ xT) = ∑ i : n, (c i * (hC.eigenvalues i)⁻¹) • b i := by
    have hvec : C⁻¹ *ᵥ xT = ∑ i : n, (c i * (hC.eigenvalues i)⁻¹) • (⇑(b i) : n → ℝ) := by
      conv_lhs => rw [hxT_sum]
      rw [mulVec_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_smul, heig_inv i, smul_smul]
    ext k; simp [hvec]
  have hquad_eq : xT ⬝ᵥ (C⁻¹ *ᵥ xT) = ∑ i : n, (hC.eigenvalues i)⁻¹ * c i ^ 2 := by
    have hinner : ⟪u, WithLp.toLp 2 (C⁻¹ *ᵥ xT)⟫_ℝ = xT ⬝ᵥ (C⁻¹ *ᵥ xT) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [← hinner, hCinv_xT, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm, ← b.repr_apply_apply]
    change (c i * (hC.eigenvalues i)⁻¹) * c i = (hC.eigenvalues i)⁻¹ * c i ^ 2; ring
  have hlow_sum : (1 / gramianMaxEigenvalue A T B) * ∑ i : n, c i ^ 2 ≤
      ∑ i : n, (hC.eigenvalues i)⁻¹ * c i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [gramianMaxEigenvalue_def, ← one_div (hC.eigenvalues i)]
    exact one_div_le_one_div_of_le (hpos.eigenvalues_pos i) (Finset.le_sup' _ (Finset.mem_univ i))
  have hhigh_sum : (∑ i : n, (hC.eigenvalues i)⁻¹ * c i ^ 2) ≤
      (1 / gramianMinEigenvalue A T B) * ∑ i : n, c i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hmin_pos := gramianMinEigenvalue_pos hctrl hT
    rw [gramianMinEigenvalue_def, ← one_div (hC.eigenvalues i)]
    exact one_div_le_one_div_of_le hmin_pos (Finset.inf'_le _ (Finset.mem_univ i))
  rw [← hnorm_eq, ← hquad_eq] at hlow_sum hhigh_sum
  exact ⟨(le_div_iff₀ hxT_pos).mpr hlow_sum, (div_le_iff₀ hxT_pos).mpr hhigh_sum⟩

/-- Sharp Cauchy–Schwarz trace-inverse bound
$n^2 / \mathrm{tr}(\mathcal{C}_T(B)) \le \mathrm{tr}(\mathcal{C}_T(B)^{-1})$ (line 643). -/
theorem card_sq_div_trace_le_trace_inv_ctsControllabilityGramian {A : Matrix n n ℝ} {T : ℝ}
    {B : Matrix n m ℝ} (hctrl : IsControllable A B) (hT : 0 < T) :
    0 < (ctsControllabilityGramian A T B).trace ∧
      (Fintype.card n : ℝ) ^ 2 / (ctsControllabilityGramian A T B).trace ≤
        (ctsControllabilityGramian A T B)⁻¹.trace := by
  set C := ctsControllabilityGramian A T B
  have hC := isHermitian_ctsControllabilityGramian A T B
  have hpos : C.PosDef := (isControllable_iff_posDef_ctsControllabilityGramian hT).mp hctrl
  refine ⟨hpos.trace_pos, ?_⟩
  let U : Matrix n n ℝ := hC.eigenvectorUnitary
  let Ustar : Matrix n n ℝ := star (hC.eigenvectorUnitary : Matrix n n ℝ)
  have hUU : U * Ustar = 1 := Unitary.coe_mul_star_self hC.eigenvectorUnitary
  have hUstarU : Ustar * U = 1 := Unitary.coe_star_mul_self hC.eigenvectorUnitary
  have hinv_spec : C⁻¹ = U * diagonal (fun i ↦ (hC.eigenvalues i)⁻¹) * Ustar := by
    refine Matrix.inv_eq_right_inv ?_
    have hdiag : diagonal hC.eigenvalues * diagonal (fun i ↦ (hC.eigenvalues i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal]
      convert diagonal_one (n := n) (α := ℝ) with i
      exact mul_inv_cancel₀ (hpos.eigenvalues_pos i).ne'
    have hspec : C = U * diagonal hC.eigenvalues * Ustar := by
      simpa [U, Ustar, Unitary.conjStarAlgAut_apply] using hC.spectral_theorem
    calc C * (U * diagonal (fun i ↦ (hC.eigenvalues i)⁻¹) * Ustar)
        = U * (diagonal hC.eigenvalues * (Ustar * U) *
            diagonal (fun i ↦ (hC.eigenvalues i)⁻¹)) * Ustar := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUstarU, Matrix.mul_one, hdiag, Matrix.mul_one, hUU]
  have htr_eq : C.trace = ∑ i : n, hC.eigenvalues i := by simpa using hC.trace_eq_sum_eigenvalues
  have htr_inv_eq : C⁻¹.trace = ∑ i : n, (1 : ℝ) ^ 2 / hC.eigenvalues i := by
    rw [hinv_spec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUstarU, Matrix.one_mul,
      trace_diagonal]; simp [one_div]
  rw [htr_eq, htr_inv_eq]
  simpa using Finset.sq_sum_div_le_sum_sq_div Finset.univ (fun _ : n ↦ (1 : ℝ))
    fun i _ ↦ hpos.eigenvalues_pos i

end NonemptyState

/-- Strict paper trace-inverse inequality $n / \mathrm{tr}(\mathcal{C}_T(B)) <
\mathrm{tr}(\mathcal{C}_T(B)^{-1})$ for $n \ge 2$ (line 643). -/
theorem card_div_trace_lt_trace_inv_ctsControllabilityGramian {A : Matrix n n ℝ} {T : ℝ}
    {B : Matrix n m ℝ} (hcard : 1 < Fintype.card n) (hctrl : IsControllable A B) (hT : 0 < T) :
    (Fintype.card n : ℝ) / (ctsControllabilityGramian A T B).trace <
      (ctsControllabilityGramian A T B)⁻¹.trace := by
  have _ : Nonempty n := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hcard)
  obtain ⟨htr_pos, hcs⟩ := card_sq_div_trace_le_trace_inv_ctsControllabilityGramian hctrl hT
  have hc1 : (1 : ℝ) < (Fintype.card n : ℝ) := Nat.one_lt_cast.mpr hcard
  exact (div_lt_div_of_pos_right (by nlinarith : (Fintype.card n : ℝ) < (Fintype.card n : ℝ) ^ 2)
    htr_pos).trans_le hcs

/-! ### 4. Controllability Objective $h(B)$ and Unboundedness of `\label{problem0}` -/

/-- Controllability objective $h(B) := -\mathrm{tr}(\mathcal{C}_T(B))$ (`\label{problem0}`). -/
noncomputable def controllabilityObj (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) : ℝ :=
  -(ctsControllabilityGramian A T B).trace

/-- Defining formula for `Matrix.controllabilityObj`. -/
theorem controllabilityObj_def (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) :
    controllabilityObj A T B = -(ctsControllabilityGramian A T B).trace := rfl

@[simp, grind =] lemma controllabilityObj_zero (A : Matrix n n ℝ) (T : ℝ) :
    controllabilityObj A T (0 : Matrix n m ℝ) = 0 := by simp [controllabilityObj_def]

/-- Quadratic scaling $h(\beta B) = \beta^2 h(B)$ (line 667). -/
theorem controllabilityObj_smul (A : Matrix n n ℝ) (T : ℝ) (β : ℝ) (B : Matrix n m ℝ) :
    controllabilityObj A T (β • B) = β ^ 2 * controllabilityObj A T B := by
  rw [controllabilityObj_def, controllabilityObj_def, ctsControllabilityGramian_smul,
    Matrix.trace_smul, smul_eq_mul, mul_neg]

@[simp] lemma controllabilityObj_neg (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) :
    controllabilityObj A T (-B) = controllabilityObj A T B := by
  simpa using controllabilityObj_smul A T (-1 : ℝ) B

/-- For $0 \le T$, $h(B) \le 0$. -/
theorem controllabilityObj_nonpos (A : Matrix n n ℝ) {T : ℝ} (B : Matrix n m ℝ) (hT : 0 ≤ T) :
    controllabilityObj A T B ≤ 0 :=
  neg_nonpos.mpr (posSemidef_ctsControllabilityGramian A B hT).trace_nonneg

/-- Ray-scaling unboundedness for `\label{problem0}` (lines 666–668). -/
theorem tendsto_controllabilityObj_smul_atBot {A : Matrix n n ℝ} {T : ℝ} {B : Matrix n m ℝ}
    {s : ℕ} (hneg : controllabilityObj A T B < 0) (hs : B.nnz ≤ s) :
    (∀ β : ℝ, 0 < β → (β • B).nnz = B.nnz ∧ (β • B).nnz ≤ s) ∧
      Filter.Tendsto (fun β : ℝ ↦ controllabilityObj A T (β • B)) Filter.atTop Filter.atBot := by
  refine ⟨fun β hβ ↦ ?_, Filter.tendsto_atBot.mpr fun M ↦ ?_⟩
  · have heq : (β • B).nnz = B.nnz := by
      rw [nnz_def, nnz_def]; congr 1; ext ⟨i, j⟩; simp [mem_supportPattern_iff, hβ.ne']
    exact ⟨heq, heq.le.trans hs⟩
  · refine Filter.eventually_atTop.mpr ⟨max 1 (M / controllabilityObj A T B), fun β hβ ↦ ?_⟩
    have hβ1 : 1 ≤ β := (le_max_left _ _).trans hβ
    have hβ2 : M / controllabilityObj A T B ≤ β := (le_max_right _ _).trans hβ
    rw [controllabilityObj_smul]
    exact ((mul_le_mul_of_nonpos_right (by nlinarith : β ≤ β ^ 2) hneg.le).trans
      (mul_le_mul_of_nonpos_right hβ2 hneg.le)).trans_eq (div_mul_cancel₀ M hneg.ne)

/-- For $0 < T$ and $B \ne 0$, $h(B) < 0$. -/
theorem controllabilityObj_lt_zero_of_ne_zero (A : Matrix n n ℝ) {T : ℝ} {B : Matrix n m ℝ}
    (hT : 0 < T) (hB : B ≠ 0) : controllabilityObj A T B < 0 := by
  rw [controllabilityObj_def, neg_lt_zero, trace_ctsControllabilityGramian]
  let trCLM : Matrix n n ℝ →L[ℝ] ℝ := (Matrix.traceLinearMap n ℝ ℝ).toContinuousLinearMap
  have hf_cont := trCLM.continuous.comp (continuous_ctsGramianIntegrand A T B)
  refine intervalIntegral.intervalIntegral_pos_of_pos (hf_cont.intervalIntegrable 0 T)
    (fun t ↦ ?_) hT
  set M : Matrix n m ℝ := NormedSpace.exp ((T - t) • A) * B
  have hM_ne : M ≠ 0 := fun hM0 ↦ hB <| by
    calc B = (NormedSpace.exp ((-(T - t)) • A) * NormedSpace.exp ((T - t) • A)) * B := by
          rw [exp_neg_smul_mul_exp_smul_any, Matrix.one_mul]
      _ = NormedSpace.exp ((-(T - t)) • A) * M := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hM0, Matrix.mul_zero]
  have hexpT : (NormedSpace.exp ((T - t) • A))ᵀ = NormedSpace.exp ((T - t) • Aᵀ) := by
    rw [← Matrix.exp_transpose, Matrix.transpose_smul]
  have hf_eq : (NormedSpace.exp ((T - t) • A) * B * Bᵀ * NormedSpace.exp ((T - t) • Aᵀ)).trace =
      ∑ i : n, ∑ j : m, M i j ^ 2 := by
    calc (NormedSpace.exp ((T - t) • A) * B * Bᵀ * NormedSpace.exp ((T - t) • Aᵀ)).trace
        = (M * (Bᵀ * (NormedSpace.exp ((T - t) • A))ᵀ)).trace := by
          dsimp only [M]; rw [← hexpT, Matrix.mul_assoc]
      _ = (M * Mᵀ).trace := by dsimp only [M]; rw [Matrix.transpose_mul]
      _ = ∑ i : n, ∑ j : m, M i j ^ 2 := by simp [Matrix.trace, Matrix.mul_apply, sq]
  rw [hf_eq]
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, M i j ≠ 0 := by by_contra! hall; exact hM_ne (Matrix.ext hall)
  exact Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j))
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ sq_nonneg (M i₀ j))
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hij₀⟩⟩

/-- Under controllability on a nonempty state space and $0 < T$, $h(B) < 0$ (line 668). -/
theorem controllabilityObj_lt_zero_of_isControllable [Nonempty n] {A : Matrix n n ℝ} {T : ℝ}
    {B : Matrix n m ℝ} (hctrl : IsControllable A B) (hT : 0 < T) :
    controllabilityObj A T B < 0 :=
  neg_lt_zero.mpr ((isControllable_iff_posDef_ctsControllabilityGramian hT).mp hctrl).trace_pos

/-- Unboundedness below of `\label{problem0}` on $\{B \mid \|B\|_0 \le s\}$ when $0 < T$ and
$1 \le s$ (lines 664–669). -/
theorem not_bddBelow_controllabilityObj_nnz_le [Nonempty n] [Nonempty m] (A : Matrix n n ℝ)
    {T : ℝ} {s : ℕ} (hT : 0 < T) (hs : 1 ≤ s) :
    ¬ BddBelow (controllabilityObj A T '' {B : Matrix n m ℝ | B.nnz ≤ s}) := by
  classical
  let i₀ : n := Classical.arbitrary n; let j₀ : m := Classical.arbitrary m
  let B₀ : Matrix n m ℝ := Matrix.single i₀ j₀ 1
  have hB₀_ne : B₀ ≠ 0 := fun h0 ↦ by
    have h1 : B₀ i₀ j₀ = 0 := by simp [h0]
    simp [B₀] at h1
  have hB₀_nnz : B₀.nnz ≤ s := by
    have hsub : B₀.supportPattern ⊆ {(i₀, j₀)} := by
      rintro ⟨i, j⟩ hij; rw [mem_supportPattern_iff] at hij
      by_cases hi : i₀ = i <;> by_cases hj : j₀ = j <;> simp_all [B₀]
    exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq
      (Set.ncard_singleton (i₀, j₀))).trans hs
  obtain ⟨hfeas, htend⟩ := tendsto_controllabilityObj_smul_atBot
    (controllabilityObj_lt_zero_of_ne_zero A hT hB₀_ne) hB₀_nnz
  rintro ⟨L, hL⟩
  obtain ⟨β, hβ_le, hβ_pos⟩ :=
    ((Filter.tendsto_atBot.mp htend (L - 1)).and (Filter.eventually_gt_atTop (0 : ℝ))).exists
  exact (by linarith [hL ⟨β • B₀, (hfeas β hβ_pos).2, rfl⟩] : False)

end GramianAndSteering

/-- Genuine `Fin 1` boundary counterexample showing that strict `>` in Section II, line 643 fails
when $n = 1$: on $A = 0$, $B = 1$, $T = 1$, equality $\mathrm{tr}(\mathcal{C}_T(B)^{-1}) =
1 / \mathrm{tr}(\mathcal{C}_T(B))$ holds. -/
theorem exists_controllable_fin_one_trace_inv_eq_div_trace :
    ∃ (A B : Matrix (Fin 1) (Fin 1) ℝ) (T : ℝ),
      0 < T ∧ IsControllable A B ∧ B.nnz = 1 ∧ (∀ i j, -1 ≤ B i j ∧ B i j ≤ 1) ∧
        (ctsControllabilityGramian A T B)⁻¹.trace =
          (Fintype.card (Fin 1) : ℝ) / (ctsControllabilityGramian A T B).trace := by
  refine ⟨0, 1, 1, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · rw [isControllable_iff, Submodule.eq_top_iff']; intro x
    simpa only [one_mulVec] using mulVec_mem_reachableSubmodule
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) x
  · rw [nnz_def, supportPattern_one]
    have hset : diagSparsity (Fin 1) = {(0, 0)} := by ext ⟨i, j⟩; fin_cases i; fin_cases j; simp
    rw [hset, Set.ncard_singleton]
  · intro i j; fin_cases i; fin_cases j; norm_num
  · have hgram : ctsControllabilityGramian (0 : Matrix (Fin 1) (Fin 1) ℝ) 1
        (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
      rw [ctsControllabilityGramian_def]; simp [NormedSpace.exp_zero]
    rw [hgram, Matrix.inv_eq_right_inv (Matrix.mul_one 1)]; norm_num

/-! ### 5. Gramian Kernel $H(A, T)$ and Metzler Positivity -/

section GramianKernel
variable {n m : Type*} [Fintype n] [DecidableEq n]

private noncomputable def transposeL2LI : Matrix n n ℝ →ₗᵢ[ℝ] Matrix n n ℝ where
  toLinearMap := (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap
  norm_map' M := by
    change ‖Mᵀ‖ = ‖M‖
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M

private lemma continuous_gramianKernelIntegrand (A : Matrix n n ℝ) (T : ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp ((T - t) • Aᵀ) * NormedSpace.exp ((T - t) • A) :=
  ((continuous_exp_smul_l2 Aᵀ).comp (continuous_const.sub continuous_id)).mul
    ((continuous_exp_smul_l2 A).comp (continuous_const.sub continuous_id))

/-- Gramian kernel matrix $H(A, T) := -\int_0^T e^{(T - t) A^\top} e^{(T - t) A}\,dt$ (line 762). -/
noncomputable def gramianKernel (A : Matrix n n ℝ) (T : ℝ) : Matrix n n ℝ :=
  -∫ t in (0 : ℝ)..T, NormedSpace.exp ((T - t) • Aᵀ) * NormedSpace.exp ((T - t) • A)

/-- Defining integral formula for `Matrix.gramianKernel`. -/
theorem gramianKernel_def (A : Matrix n n ℝ) (T : ℝ) : gramianKernel A T =
    -∫ t in (0 : ℝ)..T, NormedSpace.exp ((T - t) • Aᵀ) * NormedSpace.exp ((T - t) • A) := rfl

@[simp] lemma gramianKernel_zero_horizon (A : Matrix n n ℝ) : gramianKernel A 0 = 0 := by
  simp [gramianKernel_def]

@[simp] lemma transpose_gramianKernel (A : Matrix n n ℝ) (T : ℝ) :
    (gramianKernel A T)ᵀ = gramianKernel A T := by
  change transposeL2LI (gramianKernel A T) = gramianKernel A T
  rw [gramianKernel_def, map_neg, ← transposeL2LI.intervalIntegral_comp_comm]; congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change (NormedSpace.exp ((T - t) • Aᵀ) * NormedSpace.exp ((T - t) • A))ᵀ = _
  rw [Matrix.transpose_mul, ← Matrix.exp_transpose, ← Matrix.exp_transpose,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_transpose]

/-- The Gramian kernel matrix $H(A, T)$ is symmetric. -/
theorem isSymm_gramianKernel (A : Matrix n n ℝ) (T : ℝ) : (gramianKernel A T).IsSymm :=
  transpose_gramianKernel A T

private lemma gramianKernel_apply (A : Matrix n n ℝ) (T : ℝ) (i j : n) :
    gramianKernel A T i j = -∫ t in (0 : ℝ)..T,
      (NormedSpace.exp ((T - t) • Aᵀ) * NormedSpace.exp ((T - t) • A)) i j := by
  let evalIJ : Matrix n n ℝ →L[ℝ] ℝ :=
    ((LinearMap.proj j).comp (LinearMap.proj i : Matrix n n ℝ →ₗ[ℝ] (n → ℝ))).toContinuousLinearMap
  change evalIJ (gramianKernel A T) = _
  rw [gramianKernel_def, map_neg, ← evalIJ.intervalIntegral_comp_comm
    ((continuous_gramianKernelIntegrand A T).intervalIntegrable 0 T)]; rfl

/-- For $0 < T$, $-H(A, T)$ is positive definite (line 779). -/
theorem posDef_neg_gramianKernel (A : Matrix n n ℝ) {T : ℝ} (hT : 0 < T) :
    (-gramianKernel A T).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_iff_isSymm.mpr (isSymm_gramianKernel A T).neg, fun x hx ↦ ?_⟩
  rw [star_trivial, gramianKernel_def, neg_neg]
  let q : Matrix n n ℝ →L[ℝ] ℝ := (dotLeftCLM x).comp (mulVecRightCLM x)
  change 0 < q (∫ t in (0 : ℝ)..T, NormedSpace.exp ((T - t) • Aᵀ) * NormedSpace.exp ((T - t) • A))
  rw [← q.intervalIntegral_comp_comm
    ((continuous_gramianKernelIntegrand A T).intervalIntegrable 0 T)]
  let f : ℝ → ℝ := fun t ↦
    (NormedSpace.exp ((T - t) • A) *ᵥ x) ⬝ᵥ (NormedSpace.exp ((T - t) • A) *ᵥ x)
  have hf_eq : (fun t : ℝ ↦
      q (NormedSpace.exp ((T - t) • Aᵀ) * NormedSpace.exp ((T - t) • A))) = f := funext fun t ↦ by
    change x ⬝ᵥ ((NormedSpace.exp ((T - t) • Aᵀ) * NormedSpace.exp ((T - t) • A)) *ᵥ x) = _
    have hexpT : (NormedSpace.exp ((T - t) • A))ᵀ = NormedSpace.exp ((T - t) • Aᵀ) := by
      rw [← Matrix.exp_transpose, Matrix.transpose_smul]
    rw [← mulVec_mulVec, ← hexpT, dotProduct_mulVec, ← mulVec_transpose, Matrix.transpose_transpose]
  rw [hf_eq]
  have hf_cont := (q.continuous.comp (continuous_gramianKernelIntegrand A T)).congr (congrFun hf_eq)
  refine intervalIntegral.intervalIntegral_pos_of_pos (hf_cont.intervalIntegrable 0 T)
    (fun t ↦ ?_) hT
  have hexp_ne : NormedSpace.exp ((T - t) • A) *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    calc x = (NormedSpace.exp ((-(T - t)) • A) * NormedSpace.exp ((T - t) • A)) *ᵥ x := by
          rw [exp_neg_smul_mul_exp_smul_any, one_mulVec]
      _ = 0 := by rw [← mulVec_mulVec, h0, mulVec_zero]
  exact lt_of_le_of_ne (dotProduct_self_nonneg _)
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hexp_ne))

/-- Trace-kernel identity $h(B) = \mathrm{tr}(B B^\top H(A, T))$ (`\label{lem_h}`, line 758). -/
theorem controllabilityObj_eq_trace_mul_gramianKernel [Fintype m] (A : Matrix n n ℝ) (T : ℝ)
    (B : Matrix n m ℝ) : controllabilityObj A T B = (B * Bᵀ * gramianKernel A T).trace := by
  let L : Matrix n n ℝ →L[ℝ] ℝ :=
    ((Matrix.traceLinearMap n ℝ ℝ).comp (LinearMap.mulLeft ℝ (B * Bᵀ))).toContinuousLinearMap
  rw [controllabilityObj_def, trace_ctsControllabilityGramian]
  change -_ = L (gramianKernel A T)
  rw [gramianKernel_def, map_neg, ← L.intervalIntegral_comp_comm
    ((continuous_gramianKernelIntegrand A T).intervalIntegrable 0 T), neg_inj]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  change (NormedSpace.exp ((T - t) • A) * B * Bᵀ * NormedSpace.exp ((T - t) • Aᵀ)).trace =
    (B * Bᵀ * (NormedSpace.exp ((T - t) • Aᵀ) * NormedSpace.exp ((T - t) • A))).trace
  rw [Matrix.mul_assoc (NormedSpace.exp ((T - t) • A)) B Bᵀ,
    Matrix.trace_mul_comm (NormedSpace.exp ((T - t) • A) * (B * Bᵀ)),
    ← Matrix.mul_assoc (NormedSpace.exp ((T - t) • Aᵀ)) _ (B * Bᵀ),
    Matrix.trace_mul_comm _ (B * Bᵀ)]

/-- Entrywise nonnegativity of $-H(A, T)$ for Metzler matrices $A$ and $0 \le T$. -/
theorem isEntrywiseNonneg_neg_gramianKernel {A : Matrix n n ℝ} {T : ℝ} (hA : A.IsMetzler)
    (hT : 0 ≤ T) : (-gramianKernel A T).IsEntrywiseNonneg := by
  rw [isEntrywiseNonneg_iff]; intro i j; rw [Matrix.neg_apply, gramianKernel_apply, neg_neg]
  refine intervalIntegral.integral_nonneg hT fun t ht ↦ ?_
  have hsub : 0 ≤ T - t := sub_nonneg.mpr ht.2
  exact (((isMetzler_iff_forall_exp_nonneg Aᵀ).mp hA.transpose (T - t) hsub).mul
    ((isMetzler_iff_forall_exp_nonneg A).mp hA (T - t) hsub)).apply i j

/-- Strict positivity of every diagonal entry of $-H(A, T)$ when $0 < T$. -/
theorem neg_gramianKernel_diag_pos (A : Matrix n n ℝ) {T : ℝ} (hT : 0 < T) (i : n) :
    0 < (-gramianKernel A T) i i := (posDef_neg_gramianKernel A hT).diag_pos

/-- Gradient map $\nabla h(B) := 2 H(A, T) B$ (`\label{nabla_h}`, line 769). -/
noncomputable def controllabilityGrad (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) :
    Matrix n m ℝ := (2 : ℝ) • (gramianKernel A T * B)

/-- Defining formula for `Matrix.controllabilityGrad`. -/
theorem controllabilityGrad_def (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) :
    controllabilityGrad A T B = (2 : ℝ) • (gramianKernel A T * B) := rfl

@[simp] lemma controllabilityGrad_zero (A : Matrix n n ℝ) (T : ℝ) :
    controllabilityGrad A T (0 : Matrix n m ℝ) = 0 := by simp [controllabilityGrad_def]

/-- Subtraction linearity of `Matrix.controllabilityGrad`. -/
theorem controllabilityGrad_sub (A : Matrix n n ℝ) (T : ℝ) (B₁ B₂ : Matrix n m ℝ) :
    controllabilityGrad A T B₁ - controllabilityGrad A T B₂ =
      (2 : ℝ) • (gramianKernel A T * (B₁ - B₂)) := by
  rw [controllabilityGrad_def, controllabilityGrad_def, ← smul_sub, Matrix.mul_sub]

/-- Entrywise nonnegativity of $-\nabla h(B) = 2 (-H(A, T)) B$ when $A$ is Metzler, $0 \le T$, and
$B$ is entrywise nonnegative (Problem 2, lines 695–710 and 1154). -/
theorem isEntrywiseNonneg_neg_controllabilityGrad {A : Matrix n n ℝ} {T : ℝ}
    {B : Matrix n m ℝ} (hA : A.IsMetzler) (hT : 0 ≤ T) (hB : B.IsEntrywiseNonneg) :
    (-controllabilityGrad A T B).IsEntrywiseNonneg := by
  have heq : -controllabilityGrad A T B = (2 : ℝ) • ((-gramianKernel A T) * B) := by
    rw [controllabilityGrad_def, ← smul_neg, Matrix.neg_mul]
  rw [heq]; exact ((isEntrywiseNonneg_neg_gramianKernel hA hT).mul hB).smul zero_le_two

/-- Strict positivity of $(-\nabla h(B))_{ij}$ at every positive entry $B_{ij} > 0$ when $A$ is
Metzler, $0 < T$, and $B$ is entrywise nonnegative. -/
theorem neg_controllabilityGrad_pos_of_pos {A : Matrix n n ℝ} {T : ℝ} {B : Matrix n m ℝ}
    {i : n} {j : m} (hA : A.IsMetzler) (hT : 0 < T) (hB : B.IsEntrywiseNonneg)
    (hBij : 0 < B i j) : 0 < (-controllabilityGrad A T B) i j := by
  have hK := isEntrywiseNonneg_neg_gramianKernel hA hT.le
  have heq : (-controllabilityGrad A T B) i j =
      2 * ∑ k : n, (-gramianKernel A T) i k * B k j := by
    simp [controllabilityGrad_def, Matrix.mul_apply]
  rw [heq]
  exact mul_pos zero_lt_two <| Finset.sum_pos' (fun k _ ↦ mul_nonneg (hK i k) (hB k j))
    ⟨i, Finset.mem_univ i, mul_pos (neg_gramianKernel_diag_pos A hT i) hBij⟩

end GramianKernel
end L2GramianTheory

/-! ### 6. Fréchet Derivative, Frobenius Calculus, Strict Concavity, and Lipschitz Gradient -/

section TVSFréchetDeriv
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Directional-derivative continuous linear functional
$\mathrm{D}h(B)[B'] = 2\,\mathrm{tr}(B'^\top H(A, T) B)$ (Theorem 1, line 775). -/
noncomputable def controllabilityFDeriv (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) :
    Matrix n m ℝ →L[ℝ] ℝ where
  toFun B' := 2 * (B'ᵀ * gramianKernel A T * B).trace
  map_add' B₁ B₂ := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, mul_add]
  map_smul' c B' := by
    rw [RingHom.id_apply, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]
  cont := by
    change Continuous fun B' : Matrix n m ℝ ↦
      2 * ∑ j : m, ∑ k : n, (∑ i : n, B' i j * gramianKernel A T i k) * B k j; fun_prop

@[simp] lemma controllabilityFDeriv_apply (A : Matrix n n ℝ) (T : ℝ) (B B' : Matrix n m ℝ) :
    controllabilityFDeriv A T B B' = 2 * (B'ᵀ * gramianKernel A T * B).trace := rfl

/-- Fréchet derivative of `Matrix.controllabilityObj` (`\label{thm1}`, lines 774–776). -/
theorem hasFDerivAt_controllabilityObj (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) :
    HasFDerivAt (controllabilityObj A T) (controllabilityFDeriv A T B) B := by
  let e : Matrix n m ℝ →L[ℝ] (n → m → ℝ) :=
    { toFun := fun M i j ↦ M i j, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl, cont := continuous_id }
  let p : n → m → ((n → m → ℝ) →L[ℝ] ℝ) := fun i j ↦
    { toFun := fun X ↦ X i j, map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl, cont := (continuous_apply j).comp (continuous_apply i) }
  let g : (n → m → ℝ) → ℝ :=
    ∑ i : n, ∑ l : n, ∑ j : m, fun X ↦ (p i j X * p l j X) * gramianKernel A T l i
  let g' : (n → m → ℝ) →L[ℝ] ℝ :=
    ∑ i : n, ∑ l : n, ∑ j : m, gramianKernel A T l i • (p i j (e B) • p l j + p l j (e B) • p i j)
  have hg : HasFDerivAt g g' (e B) :=
    HasFDerivAt.sum fun i _ ↦ HasFDerivAt.sum fun l _ ↦ HasFDerivAt.sum fun j _ ↦
      ((p i j).hasFDerivAt.mul (p l j).hasFDerivAt).mul_const (gramianKernel A T l i)
  have he : ∀ (M : Matrix n m ℝ) (i : n) (j : m), e M i j = M i j := fun _ _ _ ↦ rfl
  have hp : ∀ (X : n → m → ℝ) (i : n) (j : m), p i j X = X i j := fun _ _ _ ↦ rfl
  have hge : ∀ M : Matrix n m ℝ, g (e M) = controllabilityObj A T M := fun M ↦ by
    simp only [g, Finset.sum_apply, hp, he, controllabilityObj_eq_trace_mul_gramianKernel,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  have hg'e : ∀ B' : Matrix n m ℝ, g' (e B') = controllabilityFDeriv A T B B' := fun B' ↦ by
    simp only [g', sum_apply, smul_apply, add_apply, smul_eq_mul, hp, he,
      controllabilityFDeriv_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    have hsymm : ∀ i l : n, gramianKernel A T l i = gramianKernel A T i l := fun i l ↦ by
      simpa using congrFun (congrFun (transpose_gramianKernel A T) i) l
    have hsplit : (∑ i : n, ∑ l : n, ∑ j : m,
        gramianKernel A T l i * (B i j * B' l j + B l j * B' i j)) =
        (∑ i : n, ∑ l : n, ∑ j : m, B' l j * gramianKernel A T l i * B i j) +
        (∑ i : n, ∑ l : n, ∑ j : m, B' i j * gramianKernel A T i l * B l j) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun j _ ↦ by rw [hsymm i l]; ring
    have hrhs : (∑ j : m, ∑ l : n, (∑ i : n, B' i j * gramianKernel A T i l) * B l j) =
        ∑ i : n, ∑ l : n, ∑ j : m, B' i j * gramianKernel A T i l * B l j := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm.trans <| (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
        Finset.sum_comm
    rw [hsplit, Finset.sum_comm (f := fun i l ↦ ∑ j : m, B' l j * gramianKernel A T l i * B i j),
      hrhs]; ring
  refine HasFDerivAt.of_isLittleOTVS ?_
  have hbig : (fun M : Matrix n m ℝ ↦ e M - e B) =O[ℝ; nhds B] fun M ↦ M - B :=
    (e.isBigOTVS_fun_comp (f := fun M : Matrix n m ℝ ↦ M - B)).congr_left fun M ↦
      (e.map_sub M B).symm
  exact ((hg.isLittleOTVS.comp_tendsto e.continuous.continuousAt.tendsto).trans_isBigOTVS
    hbig).congr_left fun M ↦ by
      dsimp only [Function.comp_apply]; rw [← e.map_sub, hge M, hge B, hg'e (M - B)]

/-- Directional derivative evaluation $\mathrm{D}h(B)[B'] = 2\,\mathrm{tr}(B'^\top H(A, T) B)$
(Theorem 1, line 775). -/
theorem fderiv_controllabilityObj_apply (A : Matrix n n ℝ) (T : ℝ) (B B' : Matrix n m ℝ) :
    fderiv ℝ (controllabilityObj A T) B B' = 2 * (B'ᵀ * gramianKernel A T * B).trace := by
  rw [(hasFDerivAt_controllabilityObj A T B).fderiv, controllabilityFDeriv_apply]

end TVSFréchetDeriv

section FrobeniusCalculus
open scoped Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

private lemma continuous_exp_smul_frob (M : Matrix n n ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • M) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const M t).continuousAt

private noncomputable def kernelMulLeftCLM (A : Matrix n n ℝ) (T : ℝ) :
    Matrix n m ℝ →L[ℝ] Matrix n m ℝ where
  toFun X := gramianKernel A T * X
  map_add' X₁ X₂ := Matrix.mul_add (gramianKernel A T) X₁ X₂
  map_smul' c X := by
    ext i j; change (gramianKernel A T * (c • X)) i j = c * (gramianKernel A T * X) i j
    simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
  cont := continuous_matrix fun i j ↦ by
    change Continuous fun X : Matrix n m ℝ ↦ ∑ l : n, gramianKernel A T i l * X l j; fun_prop

/-- Frobenius inner-product representation $h(B) = \langle B, H(A, T) B \rangle_F$. -/
theorem controllabilityObj_eq_frobenius_inner (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) :
    controllabilityObj A T B = ⟪B, gramianKernel A T * B⟫_ℝ := by
  rw [controllabilityObj_eq_trace_mul_gramianKernel, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm (B * Bᵀ) (gramianKernel A T),
    Matrix.trace_mul_comm Bᵀ (gramianKernel A T * B), Matrix.mul_assoc]

/-- Self-adjointness of left multiplication by $H(A, T)$ in the Frobenius inner product. -/
theorem gramianKernel_mul_selfAdjoint (A : Matrix n n ℝ) (T : ℝ) (B₁ B₂ : Matrix n m ℝ) :
    ⟪gramianKernel A T * B₁, B₂⟫_ℝ = ⟪B₁, gramianKernel A T * B₂⟫_ℝ := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, transpose_gramianKernel, Matrix.mul_assoc]

/-- Evaluation of the Riesz dual of `Matrix.controllabilityGrad` along $B'$ equals
$2\,\mathrm{tr}(B'^\top H(A, T) B)$ (line 775). -/
theorem toDual_controllabilityGrad_apply (A : Matrix n n ℝ) (T : ℝ) (B B' : Matrix n m ℝ) :
    InnerProductSpace.toDual ℝ (Matrix n m ℝ) (controllabilityGrad A T B) B' =
      2 * (B'ᵀ * gramianKernel A T * B).trace := by
  rw [InnerProductSpace.toDual_apply_apply, controllabilityGrad_def, frobenius_inner_smul_left,
    conj_trivial, real_inner_comm, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

/-- Smoothness (`ContDiff ℝ k` for every $k$) of `Matrix.controllabilityObj`. -/
theorem contDiff_controllabilityObj (A : Matrix n n ℝ) (T : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (controllabilityObj A T : Matrix n m ℝ → ℝ) := by
  let Φ : Matrix n m ℝ →L[ℝ] Matrix n m ℝ := kernelMulLeftCLM A T (m := m)
  rw [show (controllabilityObj A T : Matrix n m ℝ → ℝ) = fun X ↦ ⟪X, Φ X⟫_ℝ from
    funext (controllabilityObj_eq_frobenius_inner A T)]
  exact contDiff_id.inner ℝ Φ.contDiff

/-- Frobenius gradient formula $\nabla h(B) = 2 H(A, T) B$ (`\label{thm1}`, `\label{nabla_h}`). -/
theorem hasGradientAt_controllabilityObj (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) :
    HasGradientAt (controllabilityObj A T) (controllabilityGrad A T B) B := by
  rw [hasGradientAt_iff_isLittleO]
  have hquad : ∀ X : Matrix n m ℝ, controllabilityObj A T X - controllabilityObj A T B -
      ⟪controllabilityGrad A T B, X - B⟫_ℝ = ⟪X - B, gramianKernel A T * (X - B)⟫_ℝ := fun X ↦ by
    conv_lhs => enter [1, 1]; rw [(add_sub_cancel B X).symm]
    simp only [controllabilityObj_eq_frobenius_inner, controllabilityGrad_def, Matrix.mul_add,
      inner_add_left, inner_add_right, frobenius_inner_smul_left, conj_trivial]
    rw [← gramianKernel_mul_selfAdjoint A T B (X - B),
      real_inner_comm (X - B) (gramianKernel A T * B)]; ring
  simp_rw [hquad]; rw [Asymptotics.isLittleO_iff]; intro c hc
  set K := gramianKernel A T; have hK1 : 0 < ‖K‖ + 1 := by positivity
  refine Metric.eventually_nhds_iff.mpr ⟨c / (‖K‖ + 1), div_pos hc hK1, fun X hX ↦ ?_⟩
  rw [dist_eq_norm] at hX
  have h1 : ‖K‖ * ‖X - B‖ ≤ (‖K‖ + 1) * (c / (‖K‖ + 1)) :=
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hX.le hK1.le)
  calc ‖⟪X - B, K * (X - B)⟫_ℝ‖ ≤ (‖K‖ * ‖X - B‖) * ‖X - B‖ := by
        rw [mul_comm ‖K‖, mul_assoc]
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (frobenius_norm_mul K (X - B)) (norm_nonneg _))
    _ ≤ ((‖K‖ + 1) * (c / (‖K‖ + 1))) * ‖X - B‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = c * ‖X - B‖ := by rw [mul_div_cancel₀ c hK1.ne']

@[simp] theorem gradient_controllabilityObj (A : Matrix n n ℝ) (T : ℝ) (B : Matrix n m ℝ) :
    gradient (controllabilityObj A T) B = controllabilityGrad A T B :=
  (hasGradientAt_controllabilityObj A T B).gradient

/-- Negative definiteness of the Hessian quadratic form $\langle B', 2 H(A, T) B' \rangle_F < 0$
for $0 < T$ and $B' \ne 0$ (`\label{thm1}`, lines 777–781). -/
theorem frobenius_inner_hessian_controllabilityObj_neg (A : Matrix n n ℝ) {T : ℝ}
    {B' : Matrix n m ℝ} (hT : 0 < T) (hB' : B' ≠ 0) :
    ⟪B', (2 : ℝ) • (gramianKernel A T * B')⟫_ℝ < 0 := by
  have hpos : (-gramianKernel A T).PosDef := posDef_neg_gramianKernel A hT
  obtain ⟨j₀, hj₀⟩ : ∃ j : m, B'.col j ≠ 0 := by
    by_contra! hall; exact hB' (Matrix.ext fun i j ↦ congrFun (hall j) i)
  have hsum_pos : 0 < ∑ j : m, B'.col j ⬝ᵥ ((-gramianKernel A T) *ᵥ B'.col j) :=
    Finset.sum_pos'
      (fun j _ ↦ by simpa [star_trivial] using hpos.posSemidef.dotProduct_mulVec_nonneg (B'.col j))
      ⟨j₀, Finset.mem_univ j₀, by simpa [star_trivial] using hpos.dotProduct_mulVec_pos hj₀⟩
  have hinner_eq : ⟪B', gramianKernel A T * B'⟫_ℝ =
      -∑ j : m, B'.col j ⬝ᵥ ((-gramianKernel A T) *ᵥ B'.col j) := by
    rw [frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.col_apply, Matrix.neg_apply,
      neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg]
  rw [real_inner_comm, frobenius_inner_smul_left, conj_trivial, real_inner_comm, hinner_eq]
  linarith

/-- **Strict concavity of `Matrix.controllabilityObj`** (`\label{thm1}`, Theorem 1). -/
theorem strictConcaveOn_controllabilityObj (A : Matrix n n ℝ) {T : ℝ} (hT : 0 < T) :
    StrictConcaveOn ℝ Set.univ (controllabilityObj A T : Matrix n m ℝ → ℝ) := by
  refine ⟨convex_univ, fun B₁ _ B₂ _ hne a b ha hb hab ↦ ?_⟩
  have hhess := frobenius_inner_hessian_controllabilityObj_neg A hT (sub_ne_zero.mpr hne)
  rw [real_inner_comm, frobenius_inner_smul_left, conj_trivial, real_inner_comm] at hhess
  have hsr : ∀ (r : ℝ) (X Y : Matrix n m ℝ), ⟪X, r • Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := fun r X Y ↦ by
    rw [real_inner_comm, frobenius_inner_smul_left, conj_trivial, real_inner_comm]
  have hident : controllabilityObj A T (a • B₁ + b • B₂) -
      (a + b) * (a • controllabilityObj A T B₁ + b • controllabilityObj A T B₂) =
      -(a * b * ⟪B₁ - B₂, gramianKernel A T * (B₁ - B₂)⟫_ℝ) := by
    simp only [controllabilityObj_eq_frobenius_inner, smul_eq_mul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      frobenius_inner_smul_left, conj_trivial, hsr]
    rw [← gramianKernel_mul_selfAdjoint A T B₂ B₁, real_inner_comm (gramianKernel A T * B₂) B₁]
    ring
  rw [hab, one_mul] at hident
  have hab_pos : 0 < a * b := mul_pos ha hb
  nlinarith

private lemma controllabilityObj_sub_eq_frobenius_inner (A : Matrix n n ℝ) (T : ℝ)
    (B₁ B₂ : Matrix n m ℝ) : controllabilityObj A T B₁ - controllabilityObj A T B₂ =
      ⟪B₂ - B₁, (-gramianKernel A T) * (B₁ + B₂)⟫_ℝ := by
  simp only [controllabilityObj_eq_frobenius_inner, Matrix.neg_mul, Matrix.mul_add,
    inner_sub_left, inner_add_right, inner_neg_right]
  rw [← gramianKernel_mul_selfAdjoint A T B₁ B₂, real_inner_comm B₂ (gramianKernel A T * B₁)]
  ring

/-- Entrywise monotonicity $h(B_2) \le h(B_1)$ for $0 \le B_1 \le B_2$ when $A$ is Metzler and
$0 \le T$ (Problem 2, lines 695–710 and 1154). -/
theorem controllabilityObj_le_of_entrywise_le {A : Matrix n n ℝ} {T : ℝ}
    {B₁ B₂ : Matrix n m ℝ} (hA : A.IsMetzler) (hT : 0 ≤ T)
    (hB₁ : B₁.IsEntrywiseNonneg) (hle : (B₂ - B₁).IsEntrywiseNonneg) :
    controllabilityObj A T B₂ ≤ controllabilityObj A T B₁ := by
  have hB₂ : B₂.IsEntrywiseNonneg := by simpa only [add_sub_cancel] using hB₁.add hle
  have hdiff := controllabilityObj_sub_eq_frobenius_inner A T B₁ B₂
  have hprod := (isEntrywiseNonneg_neg_gramianKernel hA hT).mul (hB₁.add hB₂)
  have hnn : 0 ≤ ⟪B₂ - B₁, (-gramianKernel A T) * (B₁ + B₂)⟫_ℝ := by
    rw [frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hle i j) (hprod i j)
  linarith

/-- Strict entrywise decrease $h(B_2) < h(B_1)$ for $0 \le B_1 \le B_2$ with $B_1 \ne B_2$ when $A$
is Metzler and $0 < T$ (theoretical basis for binary $\{0, 1\}$-valued minimizers in Problem 2,
line 1154). -/
theorem controllabilityObj_lt_of_entrywise_le_of_ne {A : Matrix n n ℝ} {T : ℝ}
    {B₁ B₂ : Matrix n m ℝ} (hA : A.IsMetzler) (hT : 0 < T)
    (hB₁ : B₁.IsEntrywiseNonneg) (hle : (B₂ - B₁).IsEntrywiseNonneg) (hne : B₁ ≠ B₂) :
    controllabilityObj A T B₂ < controllabilityObj A T B₁ := by
  have hB₂ : B₂.IsEntrywiseNonneg := by simpa only [add_sub_cancel] using hB₁.add hle
  have hdiff := controllabilityObj_sub_eq_frobenius_inner A T B₁ B₂
  have hK := isEntrywiseNonneg_neg_gramianKernel hA hT.le; have hsumB := hB₁.add hB₂
  have hprod := hK.mul hsumB
  obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, (B₂ - B₁) i j ≠ 0 := by
    by_contra! hall; exact hne.symm (sub_eq_zero.mp (Matrix.ext hall))
  have hD_pos : 0 < (B₂ - B₁) i₀ j₀ := lt_of_le_of_ne (hle i₀ j₀) (Ne.symm hij₀)
  have hS_pos : 0 < (B₁ + B₂) i₀ j₀ := by
    have := hB₁ i₀ j₀; have : 0 < B₂ i₀ j₀ - B₁ i₀ j₀ := hD_pos
    change 0 < B₁ i₀ j₀ + B₂ i₀ j₀; linarith
  have hprod_pos : 0 < ((-gramianKernel A T) * (B₁ + B₂)) i₀ j₀ :=
    Finset.sum_pos' (fun k _ ↦ mul_nonneg (hK i₀ k) (hsumB k j₀))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (neg_gramianKernel_diag_pos A hT i₀) hS_pos⟩
  have hinner_pos : 0 < ⟪B₂ - B₁, (-gramianKernel A T) * (B₁ + B₂)⟫_ℝ := by
    rw [frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hle i j) (hprod i j))
      ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun j _ ↦ mul_nonneg (hle i₀ j) (hprod i₀ j))
        ⟨j₀, Finset.mem_univ j₀, mul_pos hD_pos hprod_pos⟩⟩
  linarith

/-- Frobenius Lipschitz constant $L(A, T) := 2 \int_0^T \|e^{(T - t) A}\|_F^2\,dt$
(`\label{LAT}`). -/
noncomputable def controllabilityLipschitzConst (A : Matrix n n ℝ) (T : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..T, ‖NormedSpace.exp ((T - t) • A)‖ ^ 2

/-- Defining formula for `Matrix.controllabilityLipschitzConst`. -/
theorem controllabilityLipschitzConst_def (A : Matrix n n ℝ) (T : ℝ) :
    controllabilityLipschitzConst A T =
      2 * ∫ t in (0 : ℝ)..T, ‖NormedSpace.exp ((T - t) • A)‖ ^ 2 := rfl

/-- For $0 \le T$, $0 \le L(A, T)$. -/
theorem controllabilityLipschitzConst_nonneg (A : Matrix n n ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ controllabilityLipschitzConst A T :=
  mul_nonneg zero_le_two (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)

/-- For nonempty $n$ and $0 < T$, $0 < L(A, T)$. -/
theorem controllabilityLipschitzConst_pos [Nonempty n] (A : Matrix n n ℝ) {T : ℝ} (hT : 0 < T) :
    0 < controllabilityLipschitzConst A T := by
  rw [controllabilityLipschitzConst_def]
  have hcont : Continuous fun t : ℝ ↦ ‖NormedSpace.exp ((T - t) • A)‖ ^ 2 :=
    (((continuous_exp_smul_frob A).comp (continuous_const.sub continuous_id)).norm).pow 2
  refine mul_pos zero_lt_two
    (intervalIntegral.intervalIntegral_pos_of_pos (hcont.intervalIntegrable 0 T) (fun t ↦ ?_) hT)
  have hne : NormedSpace.exp ((T - t) • A) ≠ 0 := fun h0 ↦ by
    let i₀ : n := Classical.arbitrary n
    have h1 : (1 : Matrix n n ℝ) = 0 := by
      rw [← exp_neg_smul_mul_exp_smul_any A (T - t), h0, mul_zero]
    have hi₀ := congrFun (congrFun h1 i₀) i₀; simp at hi₀
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- **Frobenius Lipschitz bound for $\nabla h$** (`\label{cor1}`, `\label{Lipschitz}`, lines
787–798). -/
theorem norm_controllabilityGrad_sub_le (A : Matrix n n ℝ) {T : ℝ} (hT : 0 ≤ T)
    (B₁ B₂ : Matrix n m ℝ) :
    ‖controllabilityGrad A T B₁ - controllabilityGrad A T B₂‖ ≤
      controllabilityLipschitzConst A T * ‖B₁ - B₂‖ := by
  let E : ℝ → Matrix n n ℝ := fun t ↦ NormedSpace.exp ((T - t) • A)
  let P : ℝ → Matrix n n ℝ := fun t ↦ NormedSpace.exp ((T - t) • Aᵀ) * E t
  have hE_cont : Continuous E := (continuous_exp_smul_frob A).comp
    (continuous_const.sub continuous_id)
  have hP_cont : Continuous P := ((continuous_exp_smul_frob Aᵀ).comp
    (continuous_const.sub continuous_id)).mul hE_cont
  have hK_le : ‖gramianKernel A T‖ ≤ ∫ t in (0 : ℝ)..T, ‖E t‖ ^ 2 := by
    by_cases hK0 : ‖gramianKernel A T‖ = 0
    · rw [hK0]; exact intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
    · have hK_pos : 0 < ‖gramianKernel A T‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hK0)
      have hint_ij : ∀ i j : n,
          IntervalIntegrable (fun t ↦ (-gramianKernel A T i j) * P t i j) volume 0 T :=
        fun i j ↦ (continuous_const.mul (((continuous_apply j).comp
          (continuous_apply i : Continuous fun N : Matrix n n ℝ ↦ N i)).comp
          hP_cont)).intervalIntegrable 0 T
      have hsq : ‖gramianKernel A T‖ * ‖gramianKernel A T‖ =
          ∫ t in (0 : ℝ)..T, ⟪-gramianKernel A T, P t⟫_ℝ := by
        have h1 : ‖gramianKernel A T‖ * ‖gramianKernel A T‖ =
            ∑ i : n, ∑ j : n, gramianKernel A T i j * gramianKernel A T i j := by
          rw [← sq, ← real_inner_self_eq_norm_sq (gramianKernel A T),
            frobenius_real_inner_eq_sum_mul]
        have hterm : ∀ i j : n, gramianKernel A T i j * gramianKernel A T i j =
            ∫ t in (0 : ℝ)..T, (-gramianKernel A T i j) * P t i j := fun i j ↦ by
          conv_lhs => enter [2]; rw [gramianKernel_apply A T i j]
          rw [mul_neg, ← neg_mul, ← intervalIntegral.integral_const_mul]
        have hsum_j : ∀ i : n, (∑ j : n, ∫ t in (0 : ℝ)..T, (-gramianKernel A T i j) * P t i j) =
            ∫ t in (0 : ℝ)..T, ∑ j : n, (-gramianKernel A T i j) * P t i j :=
          fun i ↦ (intervalIntegral.integral_finsetSum fun j _ ↦ hint_ij i j).symm
        have hint_i : ∀ i : n, IntervalIntegrable
            (fun t ↦ ∑ j : n, (-gramianKernel A T i j) * P t i j) volume 0 T := fun i ↦ by
          have hc : Continuous fun t ↦ ∑ j : n, (-gramianKernel A T i j) * P t i j := by fun_prop
          exact hc.intervalIntegrable 0 T
        rw [h1]; simp_rw [hterm, hsum_j]
        rw [(intervalIntegral.integral_finsetSum fun i _ ↦ hint_i i).symm]
        exact intervalIntegral.integral_congr fun t _ ↦
          (frobenius_real_inner_eq_sum_mul (-gramianKernel A T) (P t)).symm
      have hpt : ∀ t : ℝ, ⟪-gramianKernel A T, P t⟫_ℝ ≤ ‖gramianKernel A T‖ * ‖E t‖ ^ 2 :=
        fun t ↦ by
          have hPE : P t = (E t)ᵀ * E t := by
            dsimp only [P, E]; rw [← Matrix.exp_transpose, Matrix.transpose_smul]
          calc ⟪-gramianKernel A T, P t⟫_ℝ ≤ ‖-gramianKernel A T‖ * ‖P t‖ :=
                real_inner_le_norm (-gramianKernel A T) (P t)
            _ ≤ ‖gramianKernel A T‖ * (‖(E t)ᵀ‖ * ‖E t‖) := by
                rw [norm_neg, hPE]
                exact mul_le_mul_of_nonneg_left (frobenius_norm_mul _ _) (norm_nonneg _)
            _ = ‖gramianKernel A T‖ * ‖E t‖ ^ 2 := by rw [frobenius_norm_transpose, sq]
      have hint_le : ‖gramianKernel A T‖ * ‖gramianKernel A T‖ ≤
          ‖gramianKernel A T‖ * ∫ t in (0 : ℝ)..T, ‖E t‖ ^ 2 := by
        rw [hsq, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on hT
          ((continuous_const.inner hP_cont).intervalIntegrable 0 T)
          ((continuous_const.mul (hE_cont.norm.pow 2)).intervalIntegrable 0 T) fun t _ ↦ hpt t
      exact le_of_mul_le_mul_left hint_le hK_pos
  have h2norm : ∀ M : Matrix n m ℝ, ‖(2 : ℝ) • M‖ = 2 * ‖M‖ := fun M ↦
    (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))).mp <| by
      rw [← real_inner_self_eq_norm_sq, frobenius_inner_smul_left, conj_trivial, real_inner_comm,
        frobenius_inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]; ring
  rw [controllabilityGrad_sub, h2norm, controllabilityLipschitzConst_def]
  calc 2 * ‖gramianKernel A T * (B₁ - B₂)‖ ≤ (2 * ‖gramianKernel A T‖) * ‖B₁ - B₂‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (frobenius_norm_mul _ (B₁ - B₂)) zero_le_two
    _ ≤ (2 * ∫ t in (0 : ℝ)..T, ‖E t‖ ^ 2) * ‖B₁ - B₂‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le zero_le_two) (norm_nonneg _)

/-- `LipschitzWith` formulation of Corollary 1 (`\label{cor1}`, `\label{Lipschitz}`). -/
theorem lipschitzWith_controllabilityGrad (A : Matrix n n ℝ) {T : ℝ} (hT : 0 ≤ T) :
    LipschitzWith (Real.toNNReal (controllabilityLipschitzConst A T))
      (controllabilityGrad A T : Matrix n m ℝ → Matrix n m ℝ) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro B₁ B₂
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (controllabilityLipschitzConst_nonneg A hT)]
  exact norm_controllabilityGrad_sub_le A hT B₁ B₂

end FrobeniusCalculus

end Papers.arxiv_2002_04262
