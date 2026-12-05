module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Hang Xiao, Jia-hui Lv,
   "Continuation Newton methods with the residual trust-region time-stepping scheme for
   nonlinear equations", arXiv:2006.02634, https://arxiv.org/abs/2006.02634. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Definitions and Core Algorithm for Continuation Newton Methods (`arXiv:2006.02634`)

Formalizes the continuous Newton flow, linear conservation laws, regularization switching rule,
residual trust-region ratio and step-size update, regularized continuation Newton step, and the
CNMTr iteration sequence from Xin-long Luo, Hang Xiao, and Jia-hui Lv, *Continuation Newton
methods with the residual trust-region time-stepping scheme for nonlinear equations*
(`arXiv:2006.02634`, `ptctrnle.tex`).

## Main declarations

- `IsContinuousNewtonFlow`, `IsContinuousNewtonFlowOn`: differential-algebraic continuous Newton
  flow `-J(x(t)) x'(t) = F(x(t))`.
- `HasLinearConservationLaw`, `orthogonalComplementLine`: linear conservation invariant
  `⟪c, F x⟫ = 0` and orthogonal subspace `S_c = {y | ⟪c, y⟫ = 0}`.
- `regParam`, `trustRegionRatio`, `updateStepSize`: regularization parameter `μ_k`, residual
  trust-region ratio `ρ_k`, and adaptive time-step update `Δt_{k+1}`.
- `TrustRegionSchedule`, `defaultSchedule`: trust-region time-stepping hyperparameters and
  default parameter choice.
- `shiftedNegJacobian`, `regNewtonStepP`, `regNewtonStep`: regularized continuation Newton
  linear system `(μ_k I - J(x_k)) s_k^P = F(x_k)` and scaled step `s_k`.
- `ContinuationIterate`, `cnmtrInit`, `cnmtrStep`, `cnmtrSeq`, `cnmtrBoundedRun`: full state
  transition and bounded-iteration runner for Algorithm CNMTr.

## Source correspondence

- Section 2.1 (eqs. (7), (9)): `IsContinuousNewtonFlow`, `IsContinuousNewtonFlowOn`.
- Section 2.2 (eqs. (17)–(18), (20)–(23)): `HasLinearConservationLaw`, `regParam`,
  `shiftedNegJacobian`, `regNewtonStepP`, `regNewtonStep`.
- Section 2.3 (eqs. (25)–(26), Algorithm 1): `trustRegionRatio`, `updateStepSize`,
  `TrustRegionSchedule`, `defaultSchedule`, `ContinuationIterate`, `cnmtrInit`, `cnmtrStep`,
  `cnmtrSeq`, `cnmtrBoundedRun`.
-/

@[expose] public section

namespace Papers.arxiv_2006_02634

section FlowAndConservation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` solves the continuous Newton flow `-J(x(t)) x'(t) = F(x(t))` on `[t₀, ∞)`,
where `J(x) = fderiv ℝ F x`. -/
def IsContinuousNewtonFlow (F : E → E) (x : ℝ → E) (t₀ : ℝ) : Prop :=
  ∀ t ≥ t₀,
    DifferentiableAt ℝ F (x t) ∧ DifferentiableAt ℝ x t ∧
      -(fderiv ℝ F (x t) (deriv x t)) = F (x t)

/-- A curve `x : ℝ → E` solves the continuous Newton flow `-J(x(t)) x'(t) = F(x(t))` on a set
`I ⊆ ℝ`. -/
def IsContinuousNewtonFlowOn (F : E → E) (x : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    DifferentiableAt ℝ F (x t) ∧ DifferentiableAt ℝ x t ∧
      -(fderiv ℝ F (x t) (deriv x t)) = F (x t)

theorem isContinuousNewtonFlow_iff (F : E → E) (x : ℝ → E) (t₀ : ℝ) :
    IsContinuousNewtonFlow F x t₀ ↔
      ∀ t ≥ t₀,
        DifferentiableAt ℝ F (x t) ∧ DifferentiableAt ℝ x t ∧
          -(fderiv ℝ F (x t) (deriv x t)) = F (x t) :=
  Iff.rfl

theorem isContinuousNewtonFlowOn_iff (F : E → E) (x : ℝ → E) (I : Set ℝ) :
    IsContinuousNewtonFlowOn F x I ↔
      ∀ t ∈ I,
        DifferentiableAt ℝ F (x t) ∧ DifferentiableAt ℝ x t ∧
          -(fderiv ℝ F (x t) (deriv x t)) = F (x t) :=
  Iff.rfl

theorem isContinuousNewtonFlow_iff_on_Ici (F : E → E) (x : ℝ → E) (t₀ : ℝ) :
    IsContinuousNewtonFlow F x t₀ ↔ IsContinuousNewtonFlowOn F x (Set.Ici t₀) :=
  Iff.rfl

end FlowAndConservation

section InnerProductDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector field `F : E → E` satisfies the linear conservation law with respect to `c : E` when
`⟪c, F x⟫_ℝ = 0` for all `x : E`. -/
def HasLinearConservationLaw (F : E → E) (c : E) : Prop :=
  ∀ x : E, inner ℝ c (F x) = 0

@[simp]
theorem hasLinearConservationLaw_iff (F : E → E) (c : E) :
    HasLinearConservationLaw F c ↔ ∀ x : E, inner ℝ c (F x) = 0 :=
  Iff.rfl

theorem hasLinearConservationLaw_apply {F : E → E} {c : E}
    (h : HasLinearConservationLaw F c) (x : E) :
    inner ℝ c (F x) = 0 :=
  h x

/-- The hyperplane `S_c = {y : E | ⟪c, y⟫_ℝ = 0}` orthogonal to `c`. -/
noncomputable def orthogonalComplementLine (c : E) : Submodule ℝ E :=
  LinearMap.ker (innerSL ℝ c).toLinearMap

@[simp]
theorem mem_orthogonalComplementLine_iff (c y : E) :
    y ∈ orthogonalComplementLine c ↔ inner ℝ c y = 0 :=
  Iff.rfl

end InnerProductDefs

section RegularizationAndTrustRegion

/-- Regularization parameter switching rule `μ_k = c_ε` if `Δt_k ≤ 1 / c_ε` and `1 / Δt_k`
otherwise. -/
noncomputable def regParam (cEps dt : ℝ) : ℝ :=
  if dt ≤ 1 / cEps then cEps else 1 / dt

theorem regParam_def (cEps dt : ℝ) :
    regParam cEps dt = if dt ≤ 1 / cEps then cEps else 1 / dt :=
  rfl

theorem regParam_of_le {cEps dt : ℝ} (h : dt ≤ 1 / cEps) :
    regParam cEps dt = cEps := by
  simp only [regParam_def, h, ↓reduceIte]

theorem regParam_of_gt {cEps dt : ℝ} (h : 1 / cEps < dt) :
    regParam cEps dt = 1 / dt := by
  simp only [regParam_def, not_le.mpr h, ↓reduceIte]

theorem regParam_pos {cEps dt : ℝ} (hcEps : 0 < cEps) (hdt : 0 < dt) :
    0 < regParam cEps dt := by
  unfold regParam
  split_ifs
  · exact hcEps
  · exact one_div_pos.mpr hdt

theorem regParam_le_cEps {cEps dt : ℝ} (hcEps : 0 < cEps) (_hdt : 0 < dt) :
    regParam cEps dt ≤ cEps := by
  unfold regParam
  split_ifs with h
  · exact le_rfl
  · push Not at h
    have h1 : 1 / dt < 1 / (1 / cEps) := one_div_lt_one_div_of_lt (one_div_pos.mpr hcEps) h
    rw [one_div_one_div] at h1
    exact h1.le

theorem regParam_le_inv_dt {cEps dt : ℝ} (hdt : 0 < dt) :
    regParam cEps dt ≤ 1 / dt := by
  unfold regParam
  split_ifs with h
  · have h1 : 1 / (1 / cEps) ≤ 1 / dt := one_div_le_one_div_of_le hdt h
    rwa [one_div_one_div] at h1
  · exact le_rfl

theorem regParam_eq_inv_dt_of_inv_lt {cEps dt : ℝ} (hdt : 0 < dt)
    (h : 1 / dt < cEps) :
    regParam cEps dt = 1 / dt := by
  apply regParam_of_gt
  have h1 : 1 / cEps < 1 / (1 / dt) := one_div_lt_one_div_of_lt (one_div_pos.mpr hdt) h
  rwa [one_div_one_div] at h1

/-- Residual trust-region ratio `ρ_k` with the safeguard `ρ_k = -1` when the predicted model
norm `‖F(x) + J(x)s‖` exceeds `‖F(x)‖`. -/
noncomputable def trustRegionRatio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (x s : E) : ℝ :=
  if ‖F x‖ < ‖F x + fderiv ℝ F x s‖ then -1
  else (‖F x‖ - ‖F (x + s)‖) / (‖F x‖ - ‖F x + fderiv ℝ F x s‖)

theorem trustRegionRatio_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (x s : E) :
    trustRegionRatio F x s =
      if ‖F x‖ < ‖F x + fderiv ℝ F x s‖ then -1
      else (‖F x‖ - ‖F (x + s)‖) / (‖F x‖ - ‖F x + fderiv ℝ F x s‖) :=
  rfl

theorem trustRegionRatio_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {x s : E} (h : ‖F x‖ < ‖F x + fderiv ℝ F x s‖) :
    trustRegionRatio F x s = -1 := by
  simp only [trustRegionRatio_def, h, ↓reduceIte]

theorem trustRegionRatio_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {x s : E} (h : ‖F x + fderiv ℝ F x s‖ ≤ ‖F x‖) :
    trustRegionRatio F x s = (‖F x‖ - ‖F (x + s)‖) / (‖F x‖ - ‖F x + fderiv ℝ F x s‖) := by
  simp only [trustRegionRatio_def, not_lt.mpr h, ↓reduceIte]

/-- Trust-region accuracy bound `|1 - ρ_k| ≤ err / pred` whenever the predicted reduction
`pred = ‖F(x)‖ - ‖F(x) + J(x)s‖` is positive and the Taylor remainder is at most `err`. -/
theorem abs_one_sub_trustRegionRatio_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {x s : E} {err : ℝ}
    (hpred : 0 < ‖F x‖ - ‖F x + fderiv ℝ F x s‖)
    (herr : ‖F (x + s) - F x - fderiv ℝ F x s‖ ≤ err) :
    |1 - trustRegionRatio F x s| ≤ err / (‖F x‖ - ‖F x + fderiv ℝ F x s‖) := by
  have hle : ‖F x + fderiv ℝ F x s‖ ≤ ‖F x‖ := by linarith
  rw [trustRegionRatio_of_le hle]
  set pred := ‖F x‖ - ‖F x + fderiv ℝ F x s‖
  have hdiff : 1 - (‖F x‖ - ‖F (x + s)‖) / pred =
      (‖F (x + s)‖ - ‖F x + fderiv ℝ F x s‖) / pred := by
    field_simp [ne_of_gt hpred]
    ring
  rw [hdiff, abs_div, abs_of_pos hpred]
  apply div_le_div_of_nonneg_right _ hpred.le
  have hrev : |‖F (x + s)‖ - ‖F x + fderiv ℝ F x s‖| ≤
      ‖F (x + s) - (F x + fderiv ℝ F x s)‖ :=
    abs_norm_sub_norm_le _ _
  have heq : F (x + s) - (F x + fderiv ℝ F x s) = F (x + s) - F x - fderiv ℝ F x s := by
    abel
  rw [heq] at hrev
  exact hrev.trans herr

/-- Adaptive time-step updating strategy `Δt_{k+1}` based on `|1 - ρ_k|`. -/
noncomputable def updateStepSize (eta1 eta2 gamma1 gamma2 dt rho : ℝ) : ℝ :=
  if |1 - rho| ≤ eta1 then gamma1 * dt
  else if |1 - rho| < eta2 then dt
  else gamma2 * dt

theorem updateStepSize_def (eta1 eta2 gamma1 gamma2 dt rho : ℝ) :
    updateStepSize eta1 eta2 gamma1 gamma2 dt rho =
      if |1 - rho| ≤ eta1 then gamma1 * dt
      else if |1 - rho| < eta2 then dt
      else gamma2 * dt :=
  rfl

theorem updateStepSize_of_le_eta1 {eta1 eta2 gamma1 gamma2 dt rho : ℝ}
    (h : |1 - rho| ≤ eta1) :
    updateStepSize eta1 eta2 gamma1 gamma2 dt rho = gamma1 * dt := by
  simp only [updateStepSize_def, h, ↓reduceIte]

theorem updateStepSize_of_between {eta1 eta2 gamma1 gamma2 dt rho : ℝ}
    (h1 : eta1 < |1 - rho|) (h2 : |1 - rho| < eta2) :
    updateStepSize eta1 eta2 gamma1 gamma2 dt rho = dt := by
  simp only [updateStepSize_def, not_le.mpr h1, h2, ↓reduceIte]

theorem updateStepSize_of_ge_eta2 {eta1 eta2 gamma1 gamma2 dt rho : ℝ}
    (h12 : eta1 < eta2) (h : eta2 ≤ |1 - rho|) :
    updateStepSize eta1 eta2 gamma1 gamma2 dt rho = gamma2 * dt := by
  simp only [updateStepSize_def, not_le.mpr (h12.trans_le h), not_lt.mpr h, ↓reduceIte]

theorem updateStepSize_pos {eta1 eta2 gamma1 gamma2 dt rho : ℝ}
    (hg1 : 0 < gamma1) (hg2 : 0 < gamma2) (hdt : 0 < dt) :
    0 < updateStepSize eta1 eta2 gamma1 gamma2 dt rho := by
  unfold updateStepSize
  split_ifs
  · exact mul_pos hg1 hdt
  · exact hdt
  · exact mul_pos hg2 hdt

theorem gamma2_mul_le_updateStepSize {eta1 eta2 gamma1 gamma2 dt rho : ℝ}
    (hg1 : 1 < gamma1) (hg2 : gamma2 < 1) (hdt : 0 < dt) :
    gamma2 * dt ≤ updateStepSize eta1 eta2 gamma1 gamma2 dt rho := by
  unfold updateStepSize
  split_ifs
  · have h1 : gamma2 ≤ gamma1 := hg2.le.trans hg1.le
    exact mul_le_mul_of_nonneg_right h1 hdt.le
  · exact mul_le_of_le_one_left hdt.le hg2.le
  · exact le_rfl

/-- Hyperparameters governing the regularization switching rule and trust-region time-stepping
scheme of Algorithm CNMTr. -/
structure TrustRegionSchedule where
  /-- Regularization threshold `c_ε > 0`. -/
  cEps : ℝ
  /-- Initial time step `Δt_0 > 0`. -/
  dt0 : ℝ
  /-- Trial-step acceptance threshold `η_a > 0`. -/
  etaA : ℝ
  /-- Trust-region expansion threshold `η_1 > 0`. -/
  eta1 : ℝ
  /-- Trust-region contraction threshold `η_2 ∈ (η_1, 1)`. -/
  eta2 : ℝ
  /-- Time-step enlargement factor `γ_1 > 1`. -/
  gamma1 : ℝ
  /-- Time-step reduction factor `γ_2 ∈ (0, 1)`. -/
  gamma2 : ℝ
  cEps_pos : 0 < cEps
  dt0_pos : 0 < dt0
  etaA_pos : 0 < etaA
  eta1_pos : 0 < eta1
  eta1_lt_eta2 : eta1 < eta2
  eta2_lt_one : eta2 < 1
  etaA_le_one_sub_eta2 : etaA ≤ 1 - eta2
  gamma1_gt_one : 1 < gamma1
  gamma2_pos : 0 < gamma2
  gamma2_lt_one : gamma2 < 1

/-- Default numerical schedule specified in Algorithm CNMTr (`c_ε = 10⁻⁶`, `Δt_0 = 10⁻²`,
`η_a = 10⁻⁶`, `η_1 = 0.25`, `η_2 = 0.75`, `γ_1 = 2`, `γ_2 = 0.5`). -/
def defaultSchedule : TrustRegionSchedule where
  cEps := 1e-6
  dt0 := 1e-2
  etaA := 1e-6
  eta1 := 0.25
  eta2 := 0.75
  gamma1 := 2
  gamma2 := 0.5
  cEps_pos := by norm_num
  dt0_pos := by norm_num
  etaA_pos := by norm_num
  eta1_pos := by norm_num
  eta1_lt_eta2 := by norm_num
  eta2_lt_one := by norm_num
  etaA_le_one_sub_eta2 := by norm_num
  gamma1_gt_one := by norm_num
  gamma2_pos := by norm_num
  gamma2_lt_one := by norm_num

end RegularizationAndTrustRegion

section RegularizedNewtonStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The regularized linear operator `μ I - J(x)` on `E`, where `J(x) = fderiv ℝ F x`. -/
noncomputable def shiftedNegJacobian (F : E → E) (x : E) (mu : ℝ) : E →L[ℝ] E :=
  mu • ContinuousLinearMap.id ℝ E - fderiv ℝ F x

@[simp]
theorem shiftedNegJacobian_apply (F : E → E) (x : E) (mu : ℝ) (y : E) :
    shiftedNegJacobian F x mu y = mu • y - fderiv ℝ F x y :=
  rfl

/-- Predictor step `s_k^P` solving `(μ I - J(x)) s^P = F(x)` when `μ I - J(x)` is bijective. -/
noncomputable def regNewtonStepP (F : E → E) (x : E) (mu : ℝ) : E :=
  Classical.epsilon (fun s : E ↦ shiftedNegJacobian F x mu s = F x)

theorem regNewtonStepP_spec {F : E → E} {x : E} {mu : ℝ}
    (hbij : Function.Bijective (shiftedNegJacobian F x mu)) :
    shiftedNegJacobian F x mu (regNewtonStepP F x mu) = F x :=
  Classical.epsilon_spec (hbij.surjective (F x))

theorem regNewtonStepP_unique {F : E → E} {x : E} {mu : ℝ}
    (hbij : Function.Bijective (shiftedNegJacobian F x mu)) {s : E}
    (hs : shiftedNegJacobian F x mu s = F x) :
    regNewtonStepP F x mu = s :=
  hbij.injective ((regNewtonStepP_spec hbij).trans hs.symm)

/-- Scaled regularized continuation Newton step `s_k = (Δt / (1 + Δt)) s_k^P`. -/
noncomputable def regNewtonStep (F : E → E) (x : E) (mu dt : ℝ) : E :=
  (dt / (1 + dt)) • regNewtonStepP F x mu

theorem regNewtonStep_def (F : E → E) (x : E) (mu dt : ℝ) :
    regNewtonStep F x mu dt = (dt / (1 + dt)) • regNewtonStepP F x mu :=
  rfl

theorem shiftedNegJacobian_regNewtonStep {F : E → E} {x : E} {mu dt : ℝ}
    (hbij : Function.Bijective (shiftedNegJacobian F x mu)) :
    shiftedNegJacobian F x mu (regNewtonStep F x mu dt) = (dt / (1 + dt)) • F x := by
  rw [regNewtonStep_def, map_smul, regNewtonStepP_spec hbij]

/-- Identity `F(x) + J(x) s_k = (1 / (1 + Δt)) F(x) + μ s_k` when `Δt ≠ -1` and
`μ I - J(x)` is bijective. -/
theorem add_fderiv_regNewtonStep {F : E → E} {x : E} {mu dt : ℝ} (hdt : 1 + dt ≠ 0)
    (hbij : Function.Bijective (shiftedNegJacobian F x mu)) :
    F x + fderiv ℝ F x (regNewtonStep F x mu dt) =
      (1 / (1 + dt)) • F x + mu • regNewtonStep F x mu dt := by
  have h1 := shiftedNegJacobian_regNewtonStep (dt := dt) hbij
  rw [shiftedNegJacobian_apply] at h1
  have h2 : fderiv ℝ F x (regNewtonStep F x mu dt) =
      mu • regNewtonStep F x mu dt - (dt / (1 + dt)) • F x := by
    calc
      fderiv ℝ F x (regNewtonStep F x mu dt)
          = mu • regNewtonStep F x mu dt -
              (mu • regNewtonStep F x mu dt - fderiv ℝ F x (regNewtonStep F x mu dt)) := by
            abel
      _ = mu • regNewtonStep F x mu dt - (dt / (1 + dt)) • F x := by rw [h1]
  rw [h2]
  have hcoeff : (1 : ℝ) - dt / (1 + dt) = 1 / (1 + dt) := by
    field_simp [hdt]
    ring
  calc
    F x + (mu • regNewtonStep F x mu dt - (dt / (1 + dt)) • F x)
        = ((1 : ℝ) - dt / (1 + dt)) • F x + mu • regNewtonStep F x mu dt := by
          rw [sub_smul, one_smul]
          abel
    _ = (1 / (1 + dt)) • F x + mu • regNewtonStep F x mu dt := by rw [hcoeff]

end RegularizedNewtonStep

section IterateState

variable {E : Type*}

/-- Iterate record for Algorithm CNMTr storing the current point `x_k`, time step `Δt_k`,
cached predictor step `s_k^P`, cached regularization parameter `μ_k`, and previous trial-step
acceptance flag. -/
@[ext]
structure ContinuationIterate (E : Type*) where
  /-- Current iterate point `x_k`. -/
  point : E
  /-- Adaptive time-stepping size `Δt_k`. -/
  stepSize : ℝ
  /-- Cached predictor step `s_k^P`. -/
  predictorStep : E
  /-- Cached regularization parameter `μ_k`. -/
  activeMu : ℝ
  /-- Whether the preceding trial step was accepted. -/
  accepted : Bool

/-- Active regularization parameter at iterate `it`. -/
noncomputable def ContinuationIterate.currentMu (sched : TrustRegionSchedule)
    (it : ContinuationIterate E) : ℝ :=
  if it.accepted then regParam sched.cEps it.stepSize else it.activeMu

theorem ContinuationIterate.currentMu_def (sched : TrustRegionSchedule)
    (it : ContinuationIterate E) :
    it.currentMu sched =
      if it.accepted then regParam sched.cEps it.stepSize else it.activeMu :=
  rfl

@[simp]
theorem ContinuationIterate.currentMu_of_accepted {sched : TrustRegionSchedule}
    {it : ContinuationIterate E} (h : it.accepted = true) :
    it.currentMu sched = regParam sched.cEps it.stepSize := by
  simp [ContinuationIterate.currentMu_def, h]

@[simp]
theorem ContinuationIterate.currentMu_of_rejected {sched : TrustRegionSchedule}
    {it : ContinuationIterate E} (h : it.accepted = false) :
    it.currentMu sched = it.activeMu := by
  simp [ContinuationIterate.currentMu_def, h]

end IterateState

section AlgorithmCNMTR

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Initial iterate of Algorithm CNMTr at `k = 0`. -/
noncomputable def cnmtrInit (F : E → E) (sched : TrustRegionSchedule) (x₀ : E) :
    ContinuationIterate E :=
  let mu₀ := regParam sched.cEps sched.dt0
  { point := x₀
    stepSize := sched.dt0
    predictorStep := regNewtonStepP F x₀ mu₀
    activeMu := mu₀
    accepted := true }

/-- Active predictor step `s_k^P` at iterate `it`. -/
noncomputable def ContinuationIterate.currentPredictorStep (F : E → E)
    (sched : TrustRegionSchedule) (it : ContinuationIterate E) : E :=
  if it.accepted then regNewtonStepP F it.point (it.currentMu sched) else it.predictorStep

/-- Scaled trial step `s_k = (Δt_k / (1 + Δt_k)) s_k^P` at iterate `it`. -/
noncomputable def ContinuationIterate.trialStep (F : E → E)
    (sched : TrustRegionSchedule) (it : ContinuationIterate E) : E :=
  (it.stepSize / (1 + it.stepSize)) • it.currentPredictorStep F sched

theorem ContinuationIterate.trialStep_def (F : E → E)
    (sched : TrustRegionSchedule) (it : ContinuationIterate E) :
    it.trialStep F sched =
      (it.stepSize / (1 + it.stepSize)) • it.currentPredictorStep F sched :=
  rfl

theorem ContinuationIterate.shiftedNegJacobian_trialStep (F : E → E)
    (sched : TrustRegionSchedule) (it : ContinuationIterate E)
    (hpred : shiftedNegJacobian F it.point (it.currentMu sched)
      (it.currentPredictorStep F sched) = F it.point) :
    shiftedNegJacobian F it.point (it.currentMu sched) (it.trialStep F sched) =
      (it.stepSize / (1 + it.stepSize)) • F it.point := by
  rw [ContinuationIterate.trialStep_def, map_smul, hpred]

/-- Single iteration transition of Algorithm CNMTr. -/
noncomputable def cnmtrStep (F : E → E) (sched : TrustRegionSchedule)
    (it : ContinuationIterate E) : ContinuationIterate E :=
  let mu := it.currentMu sched
  let sP := it.currentPredictorStep F sched
  let s := it.trialStep F sched
  let xTrial := it.point + s
  let rho := trustRegionRatio F it.point s
  let dtNext := updateStepSize sched.eta1 sched.eta2 sched.gamma1 sched.gamma2 it.stepSize rho
  if sched.etaA ≤ rho then
    { point := xTrial
      stepSize := dtNext
      predictorStep := sP
      activeMu := mu
      accepted := true }
  else
    { point := it.point
      stepSize := dtNext
      predictorStep := sP
      activeMu := mu
      accepted := false }

/-- Sequence of iterates `{it_k}_{k ≥ 0}` generated by Algorithm CNMTr. -/
noncomputable def cnmtrSeq (F : E → E) (sched : TrustRegionSchedule) (x₀ : E) (k : ℕ) :
    ContinuationIterate E :=
  Nat.rec (cnmtrInit F sched x₀) (fun _ it ↦ cnmtrStep F sched it) k

@[simp]
theorem cnmtrSeq_zero (F : E → E) (sched : TrustRegionSchedule) (x₀ : E) :
    cnmtrSeq F sched x₀ 0 = cnmtrInit F sched x₀ :=
  rfl

@[simp]
theorem cnmtrSeq_succ (F : E → E) (sched : TrustRegionSchedule) (x₀ : E) (k : ℕ) :
    cnmtrSeq F sched x₀ (k + 1) = cnmtrStep F sched (cnmtrSeq F sched x₀ k) :=
  rfl

@[simp]
theorem cnmtrInit_point (F : E → E) (sched : TrustRegionSchedule) (x₀ : E) :
    (cnmtrInit F sched x₀).point = x₀ :=
  rfl

@[simp]
theorem cnmtrInit_stepSize (F : E → E) (sched : TrustRegionSchedule) (x₀ : E) :
    (cnmtrInit F sched x₀).stepSize = sched.dt0 :=
  rfl

@[simp]
theorem cnmtrInit_accepted (F : E → E) (sched : TrustRegionSchedule) (x₀ : E) :
    (cnmtrInit F sched x₀).accepted = true :=
  rfl

theorem cnmtrStep_stepSize (F : E → E) (sched : TrustRegionSchedule)
    (it : ContinuationIterate E) :
    (cnmtrStep F sched it).stepSize =
      updateStepSize sched.eta1 sched.eta2 sched.gamma1 sched.gamma2 it.stepSize
        (trustRegionRatio F it.point (it.trialStep F sched)) := by
  unfold cnmtrStep
  dsimp only
  split_ifs <;> rfl

theorem cnmtrStep_point_of_accepted (F : E → E) (sched : TrustRegionSchedule)
    {it : ContinuationIterate E}
    (h : sched.etaA ≤ trustRegionRatio F it.point (it.trialStep F sched)) :
    (cnmtrStep F sched it).point = it.point + it.trialStep F sched ∧
      (cnmtrStep F sched it).accepted = true := by
  simp only [cnmtrStep, h, ↓reduceIte, and_self]

theorem cnmtrStep_point_of_rejected (F : E → E) (sched : TrustRegionSchedule)
    {it : ContinuationIterate E}
    (h : ¬ sched.etaA ≤ trustRegionRatio F it.point (it.trialStep F sched)) :
    (cnmtrStep F sched it).point = it.point ∧
      (cnmtrStep F sched it).accepted = false := by
  simp only [cnmtrStep, h, ↓reduceIte, and_self]

/-- Positivity of the time-stepping size `Δt_k > 0` across all iterations of Algorithm CNMTr. -/
theorem cnmtrSeq_stepSize_pos (F : E → E) (sched : TrustRegionSchedule) (x₀ : E) (k : ℕ) :
    0 < (cnmtrSeq F sched x₀ k).stepSize := by
  induction k with
  | zero => exact sched.dt0_pos
  | succ k ih =>
    rw [cnmtrSeq_succ, cnmtrStep_stepSize]
    exact updateStepSize_pos (zero_lt_one.trans sched.gamma1_gt_one) sched.gamma2_pos ih

/-- The active regularization parameter satisfies `0 < μ_k ≤ c_ε` at every iteration `k`. -/
theorem cnmtrSeq_currentMu_pos_and_le (F : E → E) (sched : TrustRegionSchedule) (x₀ : E) (k : ℕ) :
    0 < (cnmtrSeq F sched x₀ k).currentMu sched ∧
      (cnmtrSeq F sched x₀ k).currentMu sched ≤ sched.cEps := by
  suffices h :
      (0 < (cnmtrSeq F sched x₀ k).activeMu ∧ (cnmtrSeq F sched x₀ k).activeMu ≤ sched.cEps) ∧
        (0 < (cnmtrSeq F sched x₀ k).currentMu sched ∧
          (cnmtrSeq F sched x₀ k).currentMu sched ≤ sched.cEps) from h.2
  induction k with
  | zero =>
    have h0 : 0 < regParam sched.cEps sched.dt0 ∧ regParam sched.cEps sched.dt0 ≤ sched.cEps :=
      ⟨regParam_pos sched.cEps_pos sched.dt0_pos, regParam_le_cEps sched.cEps_pos sched.dt0_pos⟩
    refine ⟨h0, ?_⟩
    simpa [ContinuationIterate.currentMu] using h0
  | succ k ih =>
    have hstep_pos := cnmtrSeq_stepSize_pos F sched x₀ (k + 1)
    have hact_eq : (cnmtrSeq F sched x₀ (k + 1)).activeMu =
        (cnmtrSeq F sched x₀ k).currentMu sched := by
      rw [cnmtrSeq_succ]
      unfold cnmtrStep
      dsimp only
      split_ifs <;> rfl
    have hact : 0 < (cnmtrSeq F sched x₀ (k + 1)).activeMu ∧
        (cnmtrSeq F sched x₀ (k + 1)).activeMu ≤ sched.cEps := by
      rw [hact_eq]
      exact ih.2
    refine ⟨hact, ?_⟩
    unfold ContinuationIterate.currentMu
    split_ifs
    · exact ⟨regParam_pos sched.cEps_pos hstep_pos, regParam_le_cEps sched.cEps_pos hstep_pos⟩
    · exact hact

/-- Linear system invariant: if `μ I - J(x_k)` is bijective for all `0 < μ ≤ c_ε`, then the
active predictor step `s_k^P` solves `(μ_k I - J(x_k)) s_k^P = F(x_k)` at every iteration `k`,
even after rejected trial steps. -/
theorem cnmtrSeq_predictor_eq (F : E → E) (sched : TrustRegionSchedule) (x₀ : E) (k : ℕ)
    (hbij : ∀ j ≤ k, ∀ mu : ℝ, 0 < mu → mu ≤ sched.cEps →
      Function.Bijective (shiftedNegJacobian F (cnmtrSeq F sched x₀ j).point mu)) :
    shiftedNegJacobian F (cnmtrSeq F sched x₀ k).point
      ((cnmtrSeq F sched x₀ k).currentMu sched)
      ((cnmtrSeq F sched x₀ k).currentPredictorStep F sched) =
      F (cnmtrSeq F sched x₀ k).point := by
  suffices h :
      ((cnmtrSeq F sched x₀ k).accepted = false →
        shiftedNegJacobian F (cnmtrSeq F sched x₀ k).point
          (cnmtrSeq F sched x₀ k).activeMu
          (cnmtrSeq F sched x₀ k).predictorStep =
          F (cnmtrSeq F sched x₀ k).point) ∧
      shiftedNegJacobian F (cnmtrSeq F sched x₀ k).point
        ((cnmtrSeq F sched x₀ k).currentMu sched)
        ((cnmtrSeq F sched x₀ k).currentPredictorStep F sched) =
        F (cnmtrSeq F sched x₀ k).point from h.2
  induction k with
  | zero =>
    have hmu := cnmtrSeq_currentMu_pos_and_le F sched x₀ 0
    have hbij0 := hbij 0 le_rfl _ hmu.1 hmu.2
    have hspec : shiftedNegJacobian F x₀ (regParam sched.cEps sched.dt0)
        (regNewtonStepP F x₀ (regParam sched.cEps sched.dt0)) = F x₀ :=
      regNewtonStepP_spec hbij0
    refine ⟨by simp [cnmtrSeq, cnmtrInit], ?_⟩
    simpa [ContinuationIterate.currentMu, ContinuationIterate.currentPredictorStep] using hspec
  | succ k ih =>
    have ih' := ih (fun j hj ↦ hbij j (hj.trans (Nat.le_succ k)))
    have hmu_succ := cnmtrSeq_currentMu_pos_and_le F sched x₀ (k + 1)
    have hbij_succ := hbij (k + 1) le_rfl _ hmu_succ.1 hmu_succ.2
    have hcached : (cnmtrSeq F sched x₀ (k + 1)).accepted = false →
        shiftedNegJacobian F (cnmtrSeq F sched x₀ (k + 1)).point
          (cnmtrSeq F sched x₀ (k + 1)).activeMu
          (cnmtrSeq F sched x₀ (k + 1)).predictorStep =
          F (cnmtrSeq F sched x₀ (k + 1)).point := by
      rw [cnmtrSeq_succ]
      unfold cnmtrStep
      dsimp only
      split_ifs with hacc
      · simp
      · intro _
        exact ih'.2
    refine ⟨hcached, ?_⟩
    by_cases hacc : (cnmtrSeq F sched x₀ (k + 1)).accepted = true
    · have hpred_eq : (cnmtrSeq F sched x₀ (k + 1)).currentPredictorStep F sched =
          regNewtonStepP F (cnmtrSeq F sched x₀ (k + 1)).point
            ((cnmtrSeq F sched x₀ (k + 1)).currentMu sched) := by
        simp only [ContinuationIterate.currentPredictorStep, hacc, ↓reduceIte]
      rw [hpred_eq]
      exact regNewtonStepP_spec hbij_succ
    · have hfalse : (cnmtrSeq F sched x₀ (k + 1)).accepted = false :=
        Bool.eq_false_iff.mpr hacc
      have hmu_eq : (cnmtrSeq F sched x₀ (k + 1)).currentMu sched =
          (cnmtrSeq F sched x₀ (k + 1)).activeMu := by
        simp only [ContinuationIterate.currentMu, hfalse, Bool.false_eq_true, ↓reduceIte]
      have hpred_eq : (cnmtrSeq F sched x₀ (k + 1)).currentPredictorStep F sched =
          (cnmtrSeq F sched x₀ (k + 1)).predictorStep := by
        simp only [ContinuationIterate.currentPredictorStep, hfalse, Bool.false_eq_true, ↓reduceIte]
      rw [hmu_eq, hpred_eq]
      exact hcached hfalse

/-- Monotonicity of the residual norm `‖F(x_{k+1})‖ ≤ ‖F(x_k)‖` at a single CNMTr step. -/
theorem cnmtrStep_residual_norm_le {F : E → E} {sched : TrustRegionSchedule}
    {it : ContinuationIterate E}
    (hpred : ‖F it.point + fderiv ℝ F it.point (it.trialStep F sched)‖ ≤ ‖F it.point‖) :
    ‖F (cnmtrStep F sched it).point‖ ≤ ‖F it.point‖ := by
  by_cases hacc : sched.etaA ≤ trustRegionRatio F it.point (it.trialStep F sched)
  · rw [(cnmtrStep_point_of_accepted F sched hacc).1]
    rw [trustRegionRatio_of_le hpred] at hacc
    set pred := ‖F it.point‖ - ‖F it.point + fderiv ℝ F it.point (it.trialStep F sched)‖
    have hpred_nonneg : 0 ≤ pred := sub_nonneg.mpr hpred
    by_cases hpred_zero : pred = 0
    · rw [hpred_zero, div_zero] at hacc
      exact absurd hacc (not_le.mpr sched.etaA_pos)
    · have hpred_pos : 0 < pred := lt_of_le_of_ne hpred_nonneg (Ne.symm hpred_zero)
      have hnum : sched.etaA * pred ≤ ‖F it.point‖ - ‖F (it.point + it.trialStep F sched)‖ :=
        (le_div_iff₀ hpred_pos).mp hacc
      have hnonneg : 0 ≤ sched.etaA * pred := mul_nonneg sched.etaA_pos.le hpred_pos.le
      linarith
  · rw [(cnmtrStep_point_of_rejected F sched hacc).1]

/-- Monotonicity `‖F(x_k)‖ ≤ ‖F(x_0)‖` and `Antitone (fun k ↦ ‖F(x_k)‖)` when predicted reductions
are nonnegative at every iteration. -/
theorem cnmtrSeq_residual_norm_antitone (F : E → E) (sched : TrustRegionSchedule) (x₀ : E)
    (hpred : ∀ k : ℕ,
      ‖F (cnmtrSeq F sched x₀ k).point +
        fderiv ℝ F (cnmtrSeq F sched x₀ k).point
          ((cnmtrSeq F sched x₀ k).trialStep F sched)‖ ≤
      ‖F (cnmtrSeq F sched x₀ k).point‖) :
    Antitone (fun k ↦ ‖F (cnmtrSeq F sched x₀ k).point‖) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [cnmtrSeq_succ]
  exact cnmtrStep_residual_norm_le (hpred k)

/-- If `Δt_k ≥ δ > 0` for all `k`, then trial steps are accepted infinitely often. -/
theorem cnmtrSeq_frequently_accepted {F : E → E} {sched : TrustRegionSchedule} {x₀ : E}
    {delta : ℝ} (hdelta : 0 < delta)
    (hbound : ∀ k : ℕ, delta ≤ (cnmtrSeq F sched x₀ k).stepSize) (N : ℕ) :
    ∃ k ≥ N, (cnmtrSeq F sched x₀ (k + 1)).accepted = true := by
  by_contra hnone
  push Not at hnone
  have hrej : ∀ k ≥ N, (cnmtrSeq F sched x₀ (k + 1)).accepted = false := by
    intro k hk
    exact Bool.eq_false_iff.mpr (hnone k hk)
  have hstep_shrink : ∀ m : ℕ,
      (cnmtrSeq F sched x₀ (N + m)).stepSize =
        sched.gamma2 ^ m * (cnmtrSeq F sched x₀ N).stepSize := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hacc_false : (cnmtrSeq F sched x₀ (N + m + 1)).accepted = false :=
        hrej (N + m) (Nat.le_add_right N m)
      set rho := trustRegionRatio F (cnmtrSeq F sched x₀ (N + m)).point
          ((cnmtrSeq F sched x₀ (N + m)).trialStep F sched)
      have hnot_etaA : ¬ sched.etaA ≤ rho := by
        intro hle
        have htrue := (cnmtrStep_point_of_accepted F sched hle).2
        rw [← cnmtrSeq_succ] at htrue
        rw [htrue] at hacc_false
        cases hacc_false
      have hrho_lt : rho < sched.etaA := lt_of_not_ge hnot_etaA
      have hetaA_le := sched.etaA_le_one_sub_eta2
      have heta2_pos := sched.eta1_pos.trans sched.eta1_lt_eta2
      have hrho_pos : 0 < 1 - rho := by linarith
      have heta2_le : sched.eta2 ≤ |1 - rho| := by
        rw [abs_of_pos hrho_pos]
        linarith
      rw [← Nat.add_assoc, cnmtrSeq_succ, cnmtrStep_stepSize,
        updateStepSize_of_ge_eta2 sched.eta1_lt_eta2 heta2_le, ih, pow_succ']
      ring
  have hdtN_pos := cnmtrSeq_stepSize_pos F sched x₀ N
  have htend : Filter.Tendsto
      (fun m : ℕ ↦ sched.gamma2 ^ m * (cnmtrSeq F sched x₀ N).stepSize)
      Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one sched.gamma2_pos.le sched.gamma2_lt_one).mul_const
        (cnmtrSeq F sched x₀ N).stepSize
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      sched.gamma2 ^ m * (cnmtrSeq F sched x₀ N).stepSize < delta :=
    htend.eventually (gt_mem_nhds hdelta)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  have hm := hM M le_rfl
  have hge := hbound (N + M)
  rw [hstep_shrink M] at hge
  linarith

/-- Bounded-iteration runner for Algorithm CNMTr on `EuclideanSpace ℝ (Fin n)` stopping when
`itc ≥ maxit` or `‖F(x_k)‖_∞ < tol` (using `‖WithLp.ofLp (F x)‖`). -/
noncomputable def cnmtrBoundedRun {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (sched : TrustRegionSchedule) (x₀ : EuclideanSpace ℝ (Fin n)) (maxit : ℕ) (tol : ℝ) :
    EuclideanSpace ℝ (Fin n) × ℕ :=
  (Nat.rec (motive := fun _ ↦ ℕ → ContinuationIterate (EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) × ℕ)
    (fun itc it ↦ (it.point, itc))
    (fun _ ih itc it ↦
      if itc < maxit then
        let itc' := if it.accepted then itc + 1 else itc
        if it.accepted && decide (‖WithLp.ofLp (F it.point)‖ < tol) then
          (it.point, itc')
        else
          ih itc' (cnmtrStep F sched it)
      else
        (it.point, itc))
    maxit) 0 (cnmtrInit F sched x₀)

end AlgorithmCNMTR

end Papers.arxiv_2006_02634
