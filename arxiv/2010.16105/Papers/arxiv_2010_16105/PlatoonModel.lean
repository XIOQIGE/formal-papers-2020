module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaoyi Chen, Jiawei Wang, Qing Xu,
   Jianqiang Wang, Keqiang Li, "Mixed platoon control of automated and human-driven vehicles at
   a signalized intersection: dynamical analysis and optimal control", arXiv:2010.16105,
   https://arxiv.org/abs/2010.16105. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed Platoon Kinematics, Car-Following Linearization, and OVM Dynamics

This module formalizes under standard Lean axioms the longitudinal kinematics, first-order
Taylor linearization around uniform-flow equilibrium, Optimal Velocity Model (OVM), calibrated
empirical OVM parameters, and stochastic sensitivity-gain OVM for a $1 + n$ mixed vehicle platoon
consisting of one leading connected and automated vehicle (CAV, vehicle $0$) followed by $n$
human-driven vehicles (HDVs, vehicles $1, \ldots, n$):

1. **Longitudinal kinematics and nonlinear car-following dynamics**: inter-vehicle headway
   distance $d_i(t) = x_{i-1}(t) - x_i(t)$ (`headwayDist`), relative velocity
   $\dot{d}_i(t) = v_{i-1}(t) - v_i(t)$ (`relVelocity`), the coupled nonlinear platoon trajectory
   predicate (`IsNonlinearPlatoonTrajectory`), uniform-flow car-following equilibrium
   $F(d^*, 0, v^*) = 0$ (`IsCarFollowingEquilibrium`) with exact equilibrium trajectories, and
   headway/velocity perturbation coordinates (`headwayError`, `velocityError`).
2. **First-order Taylor linearization around equilibrium**: partial-derivative sensitivity
   coefficients $\alpha_1, \alpha_2, \alpha_3$ (`cfAlpha1`, `cfAlpha2`, `cfAlpha3`), the
   continuous linear perturbation functional (`carFollowingErrorCLM`), the multivariable Fréchet
   derivative theorem (`hasFDerivAt_carFollowing_error`), and the zero-constant-term Taylor
   remainder theorem (`isLittleO_carFollowing_error`).
3. **Optimal Velocity Model (OVM), empirical parameters, and stochastic OVM**: hyperbolic-tangent
   desired velocity (`ovmDesiredVelocity`), OVM acceleration (`ovmCarFollowing`), sensitivity
   formula (`ovmAlpha1`) with smoothness, exact derivatives, and positivity/nonvanishing
   characterizations, empirical parameter constants (`table2Kappa` through `table2Lveh`), and the
   multiplicative sensitivity-gain variant (`stochasticOVMCarFollowing`).

## Main declarations

- `Papers.arxiv_2010_16105.headwayDist`, `Papers.arxiv_2010_16105.relVelocity`,
  `Papers.arxiv_2010_16105.hasDerivWithinAt_headwayDist`,
  `Papers.arxiv_2010_16105.hasDerivAt_headwayDist`,
  `Papers.arxiv_2010_16105.IsNonlinearPlatoonTrajectory`,
  `Papers.arxiv_2010_16105.IsCarFollowingEquilibrium`,
  `Papers.arxiv_2010_16105.isNonlinearPlatoonTrajectory_equilibrium`,
  `Papers.arxiv_2010_16105.headwayError`, `Papers.arxiv_2010_16105.velocityError`.
- `Papers.arxiv_2010_16105.cfAlpha1`, `Papers.arxiv_2010_16105.cfAlpha2`,
  `Papers.arxiv_2010_16105.cfAlpha3`, `Papers.arxiv_2010_16105.carFollowingErrorCLM`,
  `Papers.arxiv_2010_16105.hasFDerivAt_carFollowing_error`,
  `Papers.arxiv_2010_16105.isLittleO_carFollowing_error`.
- `Papers.arxiv_2010_16105.ovmDesiredVelocity`, `Papers.arxiv_2010_16105.ovmCarFollowing`,
  `Papers.arxiv_2010_16105.ovmAlpha1`, `Papers.arxiv_2010_16105.cfAlpha1_ovmCarFollowing`,
  `Papers.arxiv_2010_16105.cfAlpha2_ovmCarFollowing`,
  `Papers.arxiv_2010_16105.cfAlpha3_ovmCarFollowing`,
  `Papers.arxiv_2010_16105.ovmAlpha1_pos_iff`,
  `Papers.arxiv_2010_16105.ovmAlpha1_ne_zero_iff`,
  `Papers.arxiv_2010_16105.stochasticOVMCarFollowing`.

## Source correspondence

- `elsarticle-template_revised_v2.tex` (`arXiv:2010.16105`):
  - Section 2.2:
    - : `IsNonlinearPlatoonTrajectory`
    - : `IsCarFollowingEquilibrium`,
      `isNonlinearPlatoonTrajectory_equilibrium`
    - : `headwayError`, `velocityError`
    - , : `cfAlpha1`, `cfAlpha2`,
      `cfAlpha3`, `hasFDerivAt_carFollowing_error`, `isLittleO_carFollowing_error`
    - , , :
      `ovmDesiredVelocity`, `ovmCarFollowing`, `ovmAlpha1`
  - Section 3.3: `table2Kappa`, `table2V1`, `table2V2`, `table2C1`,
    `table2C2`, `table2Lveh`
  - Section 4.4 (stochastic OVM sensitivity gain): `stochasticOVMCarFollowing`

## Formalization Notes

None in the car-following and OVM definitions formalized in this module; see
`README.md#formalization-notes` for downstream stability, controllability, and inverse-headway
statement discrepancies.
-/

public section

namespace Papers.arxiv_2010_16105

/-! ### 1. Longitudinal kinematics and nonlinear car-following dynamics -/

/-- Inter-vehicle headway distance $d_i(t) = x_{i-1}(t) - x_i(t)$ between preceding vehicle
`i.castSucc` and following vehicle `i.succ` in a platoon of $1 + n$ vehicles. -/
def headwayDist {n : ℕ} (x : Fin (n + 1) → ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  x i.castSucc t - x i.succ t

/-- Function-level unfolding of `headwayDist`. -/
theorem headwayDist_def {n : ℕ} (x : Fin (n + 1) → ℝ → ℝ) (i : Fin n) :
    headwayDist x i = fun t ↦ x i.castSucc t - x i.succ t := by rfl

@[simp, grind =]
theorem headwayDist_apply {n : ℕ} (x : Fin (n + 1) → ℝ → ℝ) (i : Fin n) (t : ℝ) :
    headwayDist x i t = x i.castSucc t - x i.succ t := by rfl

/-- Relative velocity $\dot{d}_i(t) = v_{i-1}(t) - v_i(t)$ between preceding vehicle `i.castSucc`
and following vehicle `i.succ` in a platoon of $1 + n$ vehicles. -/
def relVelocity {n : ℕ} (v : Fin (n + 1) → ℝ → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  v i.castSucc t - v i.succ t

/-- Function-level unfolding of `relVelocity`. -/
theorem relVelocity_def {n : ℕ} (v : Fin (n + 1) → ℝ → ℝ) (i : Fin n) :
    relVelocity v i = fun t ↦ v i.castSucc t - v i.succ t := by rfl

@[simp, grind =]
theorem relVelocity_apply {n : ℕ} (v : Fin (n + 1) → ℝ → ℝ) (i : Fin n) (t : ℝ) :
    relVelocity v i t = v i.castSucc t - v i.succ t := by rfl

/-- Within a time set $I$, the derivative of the headway distance `headwayDist x i` equals the
relative velocity `relVelocity v i t`. -/
theorem hasDerivWithinAt_headwayDist {n : ℕ} {x v : Fin (n + 1) → ℝ → ℝ}
    {I : Set ℝ} {t : ℝ} (i : Fin n)
    (h_prev : HasDerivWithinAt (x i.castSucc) (v i.castSucc t) I t)
    (h_curr : HasDerivWithinAt (x i.succ) (v i.succ t) I t) :
    HasDerivWithinAt (headwayDist x i) (relVelocity v i t) I t := by
  rw [headwayDist_def, relVelocity_apply]
  exact h_prev.sub h_curr

/-- The derivative of the headway distance `headwayDist x i` at $t$ equals `relVelocity v i t`. -/
theorem hasDerivAt_headwayDist {n : ℕ} {x v : Fin (n + 1) → ℝ → ℝ}
    {t : ℝ} (i : Fin n)
    (h_prev : HasDerivAt (x i.castSucc) (v i.castSucc t) t)
    (h_curr : HasDerivAt (x i.succ) (v i.succ t) t) :
    HasDerivAt (headwayDist x i) (relVelocity v i t) t := by
  rw [headwayDist_def, relVelocity_apply]
  exact h_prev.sub h_curr

/-- Coupled longitudinal nonlinear dynamics on $I \subseteq \mathbb{R}$ for a $1 + n$ mixed
platoon with car-following acceleration law $F(d, \dot{d}, v)$: every vehicle satisfies
$\dot{x}_j(t) = v_j(t)$, the leading CAV satisfies $\dot{v}_0(t) = u(t)$, and each following HDV
satisfies $\dot{v}_i(t) = F(d_i(t), \dot{d}_i(t), v_i(t))$. -/
def IsNonlinearPlatoonTrajectory {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ)
    (x v : Fin (n + 1) → ℝ → ℝ) (u : ℝ → ℝ) (I : Set ℝ) : Prop :=
  (∀ t ∈ I, ∀ j : Fin (n + 1), HasDerivWithinAt (x j) (v j t) I t) ∧
    (∀ t ∈ I, HasDerivWithinAt (v 0) (u t) I t) ∧
    (∀ t ∈ I, ∀ i : Fin n,
      HasDerivWithinAt (v i.succ) (F (headwayDist x i t) (relVelocity v i t) (v i.succ t)) I t)

/-- Definitional unfolding of `IsNonlinearPlatoonTrajectory`. -/
theorem isNonlinearPlatoonTrajectory_def {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ)
    (x v : Fin (n + 1) → ℝ → ℝ) (u : ℝ → ℝ) (I : Set ℝ) :
    IsNonlinearPlatoonTrajectory F x v u I =
      ((∀ t ∈ I, ∀ j : Fin (n + 1), HasDerivWithinAt (x j) (v j t) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt (v 0) (u t) I t) ∧
        (∀ t ∈ I, ∀ i : Fin n,
          HasDerivWithinAt (v i.succ)
            (F (headwayDist x i t) (relVelocity v i t) (v i.succ t)) I t)) := by rfl

@[simp, grind =]
theorem isNonlinearPlatoonTrajectory_iff {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ)
    (x v : Fin (n + 1) → ℝ → ℝ) (u : ℝ → ℝ) (I : Set ℝ) :
    IsNonlinearPlatoonTrajectory F x v u I ↔
      (∀ t ∈ I, ∀ j : Fin (n + 1), HasDerivWithinAt (x j) (v j t) I t) ∧
        (∀ t ∈ I, HasDerivWithinAt (v 0) (u t) I t) ∧
        (∀ t ∈ I, ∀ i : Fin n,
          HasDerivWithinAt (v i.succ)
            (F (headwayDist x i t) (relVelocity v i t) (v i.succ t)) I t) := by rfl

/-- Global specialization of `IsNonlinearPlatoonTrajectory` on `Set.univ` via `HasDerivAt`. -/
theorem isNonlinearPlatoonTrajectory_univ_iff {n : ℕ} (F : ℝ → ℝ → ℝ → ℝ)
    (x v : Fin (n + 1) → ℝ → ℝ) (u : ℝ → ℝ) :
    IsNonlinearPlatoonTrajectory F x v u Set.univ ↔
      (∀ t : ℝ, ∀ j : Fin (n + 1), HasDerivAt (x j) (v j t) t) ∧
        (∀ t : ℝ, HasDerivAt (v 0) (u t) t) ∧
        (∀ t : ℝ, ∀ i : Fin n,
          HasDerivAt (v i.succ) (F (headwayDist x i t) (relVelocity v i t) (v i.succ t)) t) := by
  simp [hasDerivWithinAt_univ]

/-- Along any `IsNonlinearPlatoonTrajectory`, each headway distance has derivative equal to the
corresponding relative velocity within $I$. -/
theorem IsNonlinearPlatoonTrajectory.hasDerivWithinAt_headway {n : ℕ} {F : ℝ → ℝ → ℝ → ℝ}
    {x v : Fin (n + 1) → ℝ → ℝ} {u : ℝ → ℝ} {I : Set ℝ}
    (h : IsNonlinearPlatoonTrajectory F x v u I) {t : ℝ} (ht : t ∈ I) (i : Fin n) :
    HasDerivWithinAt (headwayDist x i) (relVelocity v i t) I t :=
  hasDerivWithinAt_headwayDist i (h.1 t ht i.castSucc) (h.1 t ht i.succ)

/-- Uniform-flow car-following equilibrium condition $F(d^*, 0, v^*) = 0$ at equilibrium headway
distance $d^*$ and equilibrium velocity $v^*$. -/
def IsCarFollowingEquilibrium (F : ℝ → ℝ → ℝ → ℝ) (d_star v_star : ℝ) : Prop :=
  F d_star 0 v_star = 0

/-- Definitional unfolding of `IsCarFollowingEquilibrium`. -/
theorem isCarFollowingEquilibrium_def (F : ℝ → ℝ → ℝ → ℝ) (d_star v_star : ℝ) :
    IsCarFollowingEquilibrium F d_star v_star = (F d_star 0 v_star = 0) := by rfl

@[simp, grind =]
theorem isCarFollowingEquilibrium_iff (F : ℝ → ℝ → ℝ → ℝ) (d_star v_star : ℝ) :
    IsCarFollowingEquilibrium F d_star v_star ↔ F d_star 0 v_star = 0 := by rfl

/-- Uniform-flow equilibrium trajectory theorem: whenever $(d^*, v^*)$ satisfies
`IsCarFollowingEquilibrium F d_star v_star`, the uniformly spaced constant-velocity platoon
$x_j(t) = x_0 + v^* t - j d^*$, $v_j(t) = v^*$ under zero control $u = 0$ solves the nonlinear
platoon dynamics globally on $\mathbb{R}$ with constant headway $d^*$ and zero relative
velocity. -/
theorem isNonlinearPlatoonTrajectory_equilibrium {n : ℕ} {F : ℝ → ℝ → ℝ → ℝ}
    {d_star v_star : ℝ} (heq : IsCarFollowingEquilibrium F d_star v_star) (x₀ : ℝ) :
    let x : Fin (n + 1) → ℝ → ℝ := fun j t ↦ x₀ + v_star * t - (j.val : ℝ) * d_star
    let v : Fin (n + 1) → ℝ → ℝ := fun _ _ ↦ v_star
    (∀ (i : Fin n) (t : ℝ), headwayDist x i t = d_star) ∧
      (∀ (i : Fin n) (t : ℝ), relVelocity v i t = 0) ∧
      IsNonlinearPlatoonTrajectory F x v 0 Set.univ := by
  intro x v
  rw [isCarFollowingEquilibrium_iff] at heq
  have hd : ∀ (i : Fin n) (t : ℝ), headwayDist x i t = d_star := by
    intro i t
    simp only [x, headwayDist_apply, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  have hv : ∀ (i : Fin n) (t : ℝ), relVelocity v i t = 0 := fun _ _ ↦ by simp [v]
  refine ⟨hd, hv, (isNonlinearPlatoonTrajectory_univ_iff F x v 0).mpr ⟨?_, ?_, ?_⟩⟩
  · intro t j
    have h1 : HasDerivAt (fun s : ℝ ↦ x₀ + v_star * s) (v_star * 1) t :=
      ((hasDerivAt_id t).const_mul v_star).const_add x₀
    have h2 : HasDerivAt (fun s : ℝ ↦ x₀ + v_star * s - (j.val : ℝ) * d_star) v_star t := by
      simpa only [mul_one] using h1.sub_const ((j.val : ℝ) * d_star)
    exact h2
  · intro t
    simpa [v] using hasDerivAt_const t v_star
  · intro t i
    rw [hd i t, hv i t]
    simpa only [v, heq] using hasDerivAt_const t v_star

/-- Headway deviation $\tilde{d}_i = d_i - d^*$ from equilibrium headway distance $d^*$. -/
def headwayError (d_star d : ℝ) : ℝ := d - d_star

/-- Definitional unfolding of `headwayError`. -/
theorem headwayError_def (d_star : ℝ) : headwayError d_star = fun d ↦ d - d_star := by rfl

@[simp, grind =]
theorem headwayError_apply (d_star d : ℝ) : headwayError d_star d = d - d_star := by rfl

/-- Velocity deviation $\tilde{v}_i = v_i - v^*$ from equilibrium velocity $v^*$. -/
def velocityError (v_star v : ℝ) : ℝ := v - v_star

/-- Definitional unfolding of `velocityError`. -/
theorem velocityError_def (v_star : ℝ) : velocityError v_star = fun v ↦ v - v_star := by rfl

@[simp, grind =]
theorem velocityError_apply (v_star v : ℝ) : velocityError v_star v = v - v_star := by rfl

/-- Relative velocity equals the difference of velocity errors relative to any common reference
velocity $v^*$: $v_{i-1}(t) - v_i(t) = \tilde{v}_{i-1}(t) - \tilde{v}_i(t)$. -/
theorem relVelocity_eq_sub_velocityError {n : ℕ} (v_star : ℝ)
    (v : Fin (n + 1) → ℝ → ℝ) (i : Fin n) (t : ℝ) :
    relVelocity v i t =
      velocityError v_star (v i.castSucc t) - velocityError v_star (v i.succ t) := by
  simp only [relVelocity_apply, velocityError_apply]
  ring

/-- Kinematic derivative of headway error $\tilde{d}_i(t) = d_i(t) - d^*$ within $I$. -/
theorem hasDerivWithinAt_headwayError {n : ℕ} {x v : Fin (n + 1) → ℝ → ℝ}
    {I : Set ℝ} {t : ℝ} (d_star v_star : ℝ) (i : Fin n)
    (h_prev : HasDerivWithinAt (x i.castSucc) (v i.castSucc t) I t)
    (h_curr : HasDerivWithinAt (x i.succ) (v i.succ t) I t) :
    HasDerivWithinAt (fun s ↦ headwayError d_star (headwayDist x i s))
      (velocityError v_star (v i.castSucc t) - velocityError v_star (v i.succ t)) I t := by
  rw [← relVelocity_eq_sub_velocityError]
  simpa [headwayError_apply] using
    (hasDerivWithinAt_headwayDist i h_prev h_curr).sub_const d_star

/-! ### 2. First-order Taylor linearization of nonlinear car-following dynamics -/

/-- Linearized headway sensitivity $\alpha_1 = \frac{\partial F}{\partial d}(d^*, 0, v^*)$. -/
noncomputable def cfAlpha1 (F : ℝ → ℝ → ℝ → ℝ) (d_star v_star : ℝ) : ℝ :=
  deriv (fun d ↦ F d 0 v_star) d_star

/-- Definitional unfolding of `cfAlpha1`. -/
theorem cfAlpha1_def (F : ℝ → ℝ → ℝ → ℝ) (d_star v_star : ℝ) :
    cfAlpha1 F d_star v_star = deriv (fun d ↦ F d 0 v_star) d_star := by rfl

/-- Linearized ego-velocity damping sensitivity
$\alpha_2 = \frac{\partial F}{\partial \dot{d}}(d^*, 0, v^*) -
\frac{\partial F}{\partial v}(d^*, 0, v^*)$. -/
noncomputable def cfAlpha2 (F : ℝ → ℝ → ℝ → ℝ) (d_star v_star : ℝ) : ℝ :=
  deriv (fun dd ↦ F d_star dd v_star) 0 - deriv (fun v ↦ F d_star 0 v) v_star

/-- Definitional unfolding of `cfAlpha2`. -/
theorem cfAlpha2_def (F : ℝ → ℝ → ℝ → ℝ) (d_star v_star : ℝ) :
    cfAlpha2 F d_star v_star =
      deriv (fun dd ↦ F d_star dd v_star) 0 - deriv (fun v ↦ F d_star 0 v) v_star := by rfl

/-- Linearized relative-velocity sensitivity
$\alpha_3 = \frac{\partial F}{\partial \dot{d}}(d^*, 0, v^*)$. -/
noncomputable def cfAlpha3 (F : ℝ → ℝ → ℝ → ℝ) (d_star v_star : ℝ) : ℝ :=
  deriv (fun dd ↦ F d_star dd v_star) 0

/-- Definitional unfolding of `cfAlpha3`. -/
theorem cfAlpha3_def (F : ℝ → ℝ → ℝ → ℝ) (d_star v_star : ℝ) :
    cfAlpha3 F d_star v_star = deriv (fun dd ↦ F d_star dd v_star) 0 := by rfl

/-- Continuous linear functional $(\delta d, \delta v, \delta v_{\mathrm{prev}}) \mapsto
\alpha_1 \delta d - \alpha_2 \delta v + \alpha_3 \delta v_{\mathrm{prev}}$ representing the
linearized HDV acceleration around $(d^*, 0, v^*)$. -/
noncomputable def carFollowingErrorCLM (F : ℝ → ℝ → ℝ → ℝ) (d_star v_star : ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  cfAlpha1 F d_star v_star • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
    cfAlpha2 F d_star v_star •
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
    cfAlpha3 F d_star v_star •
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- Definitional unfolding of `carFollowingErrorCLM`. -/
theorem carFollowingErrorCLM_def (F : ℝ → ℝ → ℝ → ℝ) (d_star v_star : ℝ) :
    carFollowingErrorCLM F d_star v_star =
      cfAlpha1 F d_star v_star • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) -
        cfAlpha2 F d_star v_star •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        cfAlpha3 F d_star v_star •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) := by rfl

@[simp, grind =]
theorem carFollowingErrorCLM_apply (F : ℝ → ℝ → ℝ → ℝ) (d_star v_star : ℝ) (e : ℝ × ℝ × ℝ) :
    carFollowingErrorCLM F d_star v_star e =
      cfAlpha1 F d_star v_star * e.1 - cfAlpha2 F d_star v_star * e.2.1 +
        cfAlpha3 F d_star v_star * e.2.2 := by
  simp [carFollowingErrorCLM, smul_eq_mul]

/-- Multivariable Fréchet linearization of the car-following acceleration law in perturbation
coordinates $e = (\tilde{d}_i, \tilde{v}_i, \tilde{v}_{i-1})$: if $(d, \dot{d}, v) \mapsto
F(d, \dot{d}, v)$ is differentiable at $(d^*, 0, v^*)$, then
$e \mapsto F(d^* + \tilde{d}_i, \tilde{v}_{i-1} - \tilde{v}_i, v^* + \tilde{v}_i)$ has Fréchet
derivative `carFollowingErrorCLM F d_star v_star` at $(0, 0, 0)$. -/
theorem hasFDerivAt_carFollowing_error {F : ℝ → ℝ → ℝ → ℝ} {d_star v_star : ℝ}
    (hF : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (d_star, 0, v_star)) :
    HasFDerivAt
      (fun e : ℝ × ℝ × ℝ ↦ F (d_star + e.1) (e.2.2 - e.2.1) (v_star + e.2.1))
      (carFollowingErrorCLM F d_star v_star)
      (0, 0, 0) := by
  let Φ : ℝ × ℝ × ℝ → ℝ := fun p ↦ F p.1 p.2.1 p.2.2
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := fderiv ℝ Φ (d_star, 0, v_star)
  have hΦ : HasFDerivAt Φ L (d_star, 0, v_star) := hF.hasFDerivAt
  have hα₁ : cfAlpha1 F d_star v_star = L (1, 0, 0) := by
    have hι : HasDerivAt (fun d : ℝ ↦ (d, ((0 : ℝ), v_star))) (1, (0, 0)) d_star :=
      (hasDerivAt_id d_star).prodMk ((hasDerivAt_const d_star (0 : ℝ)).prodMk
        (hasDerivAt_const d_star v_star))
    simpa [cfAlpha1_def, Φ, Function.comp_def] using (hΦ.comp_hasDerivAt d_star hι).deriv
  have hα₃ : cfAlpha3 F d_star v_star = L (0, 1, 0) := by
    have hι : HasDerivAt (fun dd : ℝ ↦ (d_star, (dd, v_star))) (0, (1, 0)) 0 :=
      (hasDerivAt_const (0 : ℝ) d_star).prodMk
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) v_star))
    simpa [cfAlpha3_def, Φ, Function.comp_def] using (hΦ.comp_hasDerivAt 0 hι).deriv
  have hFv : deriv (fun v ↦ F d_star 0 v) v_star = L (0, 0, 1) := by
    have hι : HasDerivAt (fun v : ℝ ↦ (d_star, ((0 : ℝ), v))) (0, (0, 1)) v_star :=
      (hasDerivAt_const v_star d_star).prodMk
        ((hasDerivAt_const v_star (0 : ℝ)).prodMk (hasDerivAt_id v_star))
    simpa [Φ, Function.comp_def] using (hΦ.comp_hasDerivAt v_star hι).deriv
  have hα₂ : cfAlpha2 F d_star v_star = L (0, 1, 0) - L (0, 0, 1) := by
    rw [cfAlpha2_def, ← cfAlpha3_def, hα₃, hFv]
  let p₁ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let p₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let p₃ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Dψ : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := p₁.prod ((p₃ - p₂).prod p₂)
  have hψ : HasFDerivAt
      (fun e : ℝ × ℝ × ℝ ↦ (d_star + e.1, (e.2.2 - e.2.1, v_star + e.2.1)))
      Dψ (0, 0, 0) := by
    have h1 : HasFDerivAt (fun e : ℝ × ℝ × ℝ ↦ d_star + e.1) p₁ (0, 0, 0) := by
      have ha : HasFDerivAt (fun e : ℝ × ℝ × ℝ ↦ d_star + p₁ e) (0 + p₁) (0, 0, 0) :=
        (hasFDerivAt_const d_star (0, 0, 0)).add (p₁.hasFDerivAt (x := (0, 0, 0)))
      simpa [p₁] using ha
    have h2 : HasFDerivAt (fun e : ℝ × ℝ × ℝ ↦ e.2.2 - e.2.1) (p₃ - p₂) (0, 0, 0) :=
      (p₃.hasFDerivAt (x := (0, 0, 0))).sub (p₂.hasFDerivAt (x := (0, 0, 0)))
    have h3 : HasFDerivAt (fun e : ℝ × ℝ × ℝ ↦ v_star + e.2.1) p₂ (0, 0, 0) := by
      have ha : HasFDerivAt (fun e : ℝ × ℝ × ℝ ↦ v_star + p₂ e) (0 + p₂) (0, 0, 0) :=
        (hasFDerivAt_const v_star (0, 0, 0)).add (p₂.hasFDerivAt (x := (0, 0, 0)))
      simpa [p₂] using ha
    exact h1.prodMk (h2.prodMk h3)
  have hψ₀ : (d_star + (0 : ℝ), ((0 : ℝ) - 0, v_star + 0)) = (d_star, 0, v_star) := by norm_num
  have hcomp : HasFDerivAt
      (fun e : ℝ × ℝ × ℝ ↦ F (d_star + e.1) (e.2.2 - e.2.1) (v_star + e.2.1))
      (L.comp Dψ) (0, 0, 0) := by
    rw [← hψ₀] at hΦ
    exact hΦ.comp (0, 0, 0) hψ
  convert hcomp using 1
  refine ContinuousLinearMap.ext fun ⟨δd, δv, δvp⟩ ↦ ?_
  have hsplit : (δd, (δvp - δv, δv)) =
      δd • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) +
        (δvp - δv) • ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) +
        δv • ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) := by
    ext <;> simp
  have hDψ : Dψ (δd, δv, δvp) = (δd, (δvp - δv, δv)) := by rfl
  simp only [ContinuousLinearMap.comp_apply, hDψ, carFollowingErrorCLM_apply, hα₁, hα₂, hα₃]
  rw [hsplit, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

/-- First-order Taylor expansion around an equilibrium $(d^*, v^*)$: when
`IsCarFollowingEquilibrium F d_star v_star` holds and $F$ is differentiable at $(d^*, 0, v^*)$,
the nonlinear follower acceleration equals $\alpha_1 \tilde{d}_i - \alpha_2 \tilde{v}_i +
\alpha_3 \tilde{v}_{i-1}$ up to $o(\|(\tilde{d}_i, \tilde{v}_i, \tilde{v}_{i-1})\|)$ with zero
constant term. -/
theorem isLittleO_carFollowing_error {F : ℝ → ℝ → ℝ → ℝ} {d_star v_star : ℝ}
    (hF : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (d_star, 0, v_star))
    (heq : IsCarFollowingEquilibrium F d_star v_star) :
    Asymptotics.IsLittleO (nhds (0, 0, 0))
      (fun e : ℝ × ℝ × ℝ ↦
        F (d_star + e.1) (e.2.2 - e.2.1) (v_star + e.2.1) -
          (cfAlpha1 F d_star v_star * e.1 - cfAlpha2 F d_star v_star * e.2.1 +
            cfAlpha3 F d_star v_star * e.2.2))
      (fun e : ℝ × ℝ × ℝ ↦ e) := by
  rw [isCarFollowingEquilibrium_iff] at heq
  have h := (hasFDerivAt_carFollowing_error hF).isLittleO
  have h1 : (fun x' : ℝ × ℝ × ℝ ↦
      F (d_star + x'.1) (x'.2.2 - x'.2.1) (v_star + x'.2.1) -
        F (d_star + (0, 0, 0).1) ((0, 0, 0).2.2 - (0, 0, 0).2.1) (v_star + (0, 0, 0).2.1) -
        carFollowingErrorCLM F d_star v_star (x' - (0, 0, 0))) =
      fun e : ℝ × ℝ × ℝ ↦
        F (d_star + e.1) (e.2.2 - e.2.1) (v_star + e.2.1) -
          (cfAlpha1 F d_star v_star * e.1 - cfAlpha2 F d_star v_star * e.2.1 +
            cfAlpha3 F d_star v_star * e.2.2) := by
    ext e
    simp [heq, carFollowingErrorCLM_apply]
  have h2 : (fun x' : ℝ × ℝ × ℝ ↦ x' - (0, 0, 0)) = fun e ↦ e := by
    ext e <;> simp
  rwa [h1, h2] at h

/-! ### 3. Optimal Velocity Model (OVM), empirical parameters, and stochastic OVM -/

/-- Driver desired velocity $V_{\mathrm{des}}(d) = V_1 + V_2 \tanh(C_1(d - L_{\mathrm{veh}}) - C_2)$
in the Optimal Velocity Model (OVM). -/
noncomputable def ovmDesiredVelocity (V₁ V₂ C₁ C₂ L_veh d : ℝ) : ℝ :=
  V₁ + V₂ * Real.tanh (C₁ * (d - L_veh) - C₂)

/-- Function-level unfolding of `ovmDesiredVelocity`. -/
theorem ovmDesiredVelocity_def (V₁ V₂ C₁ C₂ L_veh : ℝ) :
    ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh =
      fun d ↦ V₁ + V₂ * Real.tanh (C₁ * (d - L_veh) - C₂) := by rfl

@[simp, grind =]
theorem ovmDesiredVelocity_apply (V₁ V₂ C₁ C₂ L_veh d : ℝ) :
    ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh d =
      V₁ + V₂ * Real.tanh (C₁ * (d - L_veh) - C₂) := by rfl

/-- OVM car-following acceleration law $F_{\mathrm{OVM}}(d, \dot{d}, v) =
\kappa (V_{\mathrm{des}}(d) - v)$, independent of relative velocity $\dot{d}$. -/
noncomputable def ovmCarFollowing (κ V₁ V₂ C₁ C₂ L_veh : ℝ) : ℝ → ℝ → ℝ → ℝ :=
  fun d _ v ↦ κ * (ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh d - v)

/-- Function-level unfolding of `ovmCarFollowing`. -/
theorem ovmCarFollowing_def (κ V₁ V₂ C₁ C₂ L_veh : ℝ) :
    ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh =
      fun d _ v ↦ κ * (ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh d - v) := by rfl

@[simp, grind =]
theorem ovmCarFollowing_apply (κ V₁ V₂ C₁ C₂ L_veh d dd v : ℝ) :
    ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh d dd v =
      κ * (ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh d - v) := by rfl

/-- Linearized headway sensitivity coefficient $\alpha_1 = \kappa V_2 C_1
(1 - \tanh^2(C_1(d^* - L_{\mathrm{veh}}) - C_2))$ of the OVM car-following law. -/
noncomputable def ovmAlpha1 (κ V₂ C₁ C₂ L_veh d_star : ℝ) : ℝ :=
  κ * V₂ * C₁ * (1 - Real.tanh (C₁ * (d_star - L_veh) - C₂) ^ 2)

/-- Definitional unfolding of `ovmAlpha1`. -/
theorem ovmAlpha1_def (κ V₂ C₁ C₂ L_veh d_star : ℝ) :
    ovmAlpha1 κ V₂ C₁ C₂ L_veh d_star =
      κ * V₂ * C₁ * (1 - Real.tanh (C₁ * (d_star - L_veh) - C₂) ^ 2) := by rfl

/-- Smoothness ($C^k$ for every $k$) of `ovmDesiredVelocity`. -/
theorem contDiff_ovmDesiredVelocity {k : WithTop ℕ∞} (V₁ V₂ C₁ C₂ L_veh : ℝ) :
    ContDiff ℝ k (ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh) := by
  rw [ovmDesiredVelocity_def]
  fun_prop

/-- Exact derivative of `ovmDesiredVelocity` at headway $d$. -/
theorem hasDerivAt_ovmDesiredVelocity (V₁ V₂ C₁ C₂ L_veh d : ℝ) :
    HasDerivAt (ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh)
      (V₂ * C₁ * (1 - Real.tanh (C₁ * (d - L_veh) - C₂) ^ 2)) d := by
  rw [ovmDesiredVelocity_def]
  have harg : HasDerivAt (fun x ↦ C₁ * (x - L_veh) - C₂) C₁ d := by
    simpa using (((hasDerivAt_id d).sub_const L_veh).const_mul C₁).sub_const C₂
  have htanh : HasDerivAt (fun x ↦ Real.tanh (C₁ * (x - L_veh) - C₂))
      ((1 - Real.tanh (C₁ * (d - L_veh) - C₂) ^ 2) * C₁) d := by
    rw [Real.one_sub_tanh_sq]
    exact (Real.hasDerivAt_tanh _).comp d harg
  convert (hasDerivAt_const d V₁).add (htanh.const_mul V₂) using 1
  ring

/-- Joint differentiability of `ovmCarFollowing` at every state $(d, \dot{d}, v)$. -/
theorem differentiableAt_ovmCarFollowing (κ V₁ V₂ C₁ C₂ L_veh : ℝ) (p : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ
      (fun q : ℝ × ℝ × ℝ ↦ ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh q.1 q.2.1 q.2.2) p := by
  have hd : DifferentiableAt ℝ (ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh) p.1 :=
    (hasDerivAt_ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh p.1).differentiableAt
  have hf : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh q.1)
      ((fderiv ℝ (ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh) p.1).comp
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))) p :=
    hd.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
  have hv : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  exact ((hf.sub hv).const_mul κ).differentiableAt

/-- Strict monotonicity of `ovmDesiredVelocity` when $V_2 > 0$ and $C_1 > 0$. -/
theorem strictMono_ovmDesiredVelocity {V₁ V₂ C₁ C₂ L_veh : ℝ}
    (hV₂ : 0 < V₂) (hC₁ : 0 < C₁) :
    StrictMono (ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh) := by
  intro d₁ d₂ hd
  simp only [ovmDesiredVelocity_apply]
  have ht := Real.tanh_strictMono (by nlinarith : C₁ * (d₁ - L_veh) - C₂ < C₁ * (d₂ - L_veh) - C₂)
  nlinarith

/-- Range bounds $V_1 - V_2 < V_{\mathrm{des}}(d) < V_1 + V_2$ when $V_2 > 0$. -/
theorem ovmDesiredVelocity_mem_Ioo {V₁ V₂ : ℝ} (hV₂ : 0 < V₂) (C₁ C₂ L_veh d : ℝ) :
    ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh d ∈ Set.Ioo (V₁ - V₂) (V₁ + V₂) := by
  simp only [Set.mem_Ioo, ovmDesiredVelocity_apply]
  have h1 := Real.neg_one_lt_tanh (C₁ * (d - L_veh) - C₂)
  have h2 := Real.tanh_lt_one (C₁ * (d - L_veh) - C₂)
  constructor <;> nlinarith

/-- For $\kappa \neq 0$, $(d^*, v^*)$ is an OVM equilibrium if and only if
$V_{\mathrm{des}}(d^*) = v^*$. -/
theorem isCarFollowingEquilibrium_ovmCarFollowing_iff {κ : ℝ} (hκ : κ ≠ 0)
    (V₁ V₂ C₁ C₂ L_veh d_star v_star : ℝ) :
    IsCarFollowingEquilibrium (ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh) d_star v_star ↔
      ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh d_star = v_star := by
  simp [IsCarFollowingEquilibrium, hκ, sub_eq_zero]

@[simp, grind =]
theorem cfAlpha1_ovmCarFollowing (κ V₁ V₂ C₁ C₂ L_veh d_star v_star : ℝ) :
    cfAlpha1 (ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh) d_star v_star =
      ovmAlpha1 κ V₂ C₁ C₂ L_veh d_star := by
  rw [cfAlpha1_def, ovmAlpha1_def]
  have h : HasDerivAt
      (fun d ↦ κ * (ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh d - v_star))
      (κ * (V₂ * C₁ * (1 - Real.tanh (C₁ * (d_star - L_veh) - C₂) ^ 2))) d_star := by
    simpa using
      ((hasDerivAt_ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh d_star).sub_const v_star).const_mul κ
  simpa only [ovmCarFollowing_apply, mul_assoc] using h.deriv

@[simp, grind =]
theorem cfAlpha2_ovmCarFollowing (κ V₁ V₂ C₁ C₂ L_veh d_star v_star : ℝ) :
    cfAlpha2 (ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh) d_star v_star = κ := by
  rw [cfAlpha2_def]
  have hdd : deriv (fun dd ↦ ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh d_star dd v_star) 0 = 0 := by
    simpa only [ovmCarFollowing_apply] using
      (hasDerivAt_const (0 : ℝ) (κ * (ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh d_star - v_star))).deriv
  have hv : deriv (fun v ↦ ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh d_star 0 v) v_star = -κ := by
    have hsub : HasDerivAt
        (fun v ↦ κ * (ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh d_star - v))
        (κ * (0 - 1)) v_star :=
      ((hasDerivAt_const v_star (ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh d_star)).sub
        (hasDerivAt_id v_star)).const_mul κ
    have hd := hsub.deriv
    simp only [ovmCarFollowing_apply]
    linarith
  rw [hdd, hv]
  ring

@[simp, grind =]
theorem cfAlpha3_ovmCarFollowing (κ V₁ V₂ C₁ C₂ L_veh d_star v_star : ℝ) :
    cfAlpha3 (ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh) d_star v_star = 0 := by
  rw [cfAlpha3_def]
  simpa only [ovmCarFollowing_apply] using
    (hasDerivAt_const (0 : ℝ) (κ * (ovmDesiredVelocity V₁ V₂ C₁ C₂ L_veh d_star - v_star))).deriv

/-- Strict positivity $0 < 1 - \tanh^2 x$ for every real argument $x$. -/
theorem one_sub_tanh_sq_pos (x : ℝ) : 0 < 1 - Real.tanh x ^ 2 := by
  rw [Real.one_sub_tanh_sq]
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  positivity

/-- For $\kappa > 0$, `ovmAlpha1` is strictly positive if and only if $V_2 C_1 > 0$. -/
theorem ovmAlpha1_pos_iff {κ V₂ C₁ : ℝ} (hκ : 0 < κ) (C₂ L_veh d_star : ℝ) :
    0 < ovmAlpha1 κ V₂ C₁ C₂ L_veh d_star ↔ 0 < V₂ * C₁ := by
  rw [ovmAlpha1_def, mul_assoc κ V₂ C₁]
  have hsech : 0 < 1 - Real.tanh (C₁ * (d_star - L_veh) - C₂) ^ 2 := one_sub_tanh_sq_pos _
  rw [mul_pos_iff_of_pos_right hsech, mul_pos_iff_of_pos_left hκ]

/-- `ovmAlpha1` is nonzero if and only if $\kappa \neq 0$, $V_2 \neq 0$, and $C_1 \neq 0$. -/
theorem ovmAlpha1_ne_zero_iff (κ V₂ C₁ C₂ L_veh d_star : ℝ) :
    ovmAlpha1 κ V₂ C₁ C₂ L_veh d_star ≠ 0 ↔ κ ≠ 0 ∧ V₂ ≠ 0 ∧ C₁ ≠ 0 := by
  rw [ovmAlpha1_def]
  have hsech : 1 - Real.tanh (C₁ * (d_star - L_veh) - C₂) ^ 2 ≠ 0 := (one_sub_tanh_sq_pos _).ne'
  simp [hsech, and_assoc]

/-- Calibrated empirical OVM sensitivity gain $\kappa = 0.85\,\mathrm{s}^{-1}$. -/
noncomputable def table2Kappa : ℝ := 85 / 100
theorem table2Kappa_def : table2Kappa = 85 / 100 := by rfl

/-- Calibrated empirical OVM baseline velocity parameter $V_1 = 6.75\,\mathrm{m/s}$. -/
noncomputable def table2V1 : ℝ := 675 / 100
theorem table2V1_def : table2V1 = 675 / 100 := by rfl

/-- Calibrated empirical OVM amplitude velocity parameter $V_2 = 7.91\,\mathrm{m/s}$. -/
noncomputable def table2V2 : ℝ := 791 / 100
theorem table2V2_def : table2V2 = 791 / 100 := by rfl

/-- Calibrated empirical OVM inverse-spacing scale $C_1 = 0.13\,\mathrm{m}^{-1}$. -/
noncomputable def table2C1 : ℝ := 13 / 100
theorem table2C1_def : table2C1 = 13 / 100 := by rfl

/-- Calibrated empirical OVM phase offset $C_2 = 1.57$. -/
noncomputable def table2C2 : ℝ := 157 / 100
theorem table2C2_def : table2C2 = 157 / 100 := by rfl

/-- Calibrated empirical vehicle length $L_{\mathrm{veh}} = 5\,\mathrm{m}$. -/
def table2Lveh : ℝ := 5
theorem table2Lveh_def : table2Lveh = 5 := by rfl

@[simp] theorem table2Kappa_pos : 0 < table2Kappa := by norm_num [table2Kappa]
@[simp] theorem table2V1_pos : 0 < table2V1 := by norm_num [table2V1]
@[simp] theorem table2V2_pos : 0 < table2V2 := by norm_num [table2V2]
@[simp] theorem table2C1_pos : 0 < table2C1 := by norm_num [table2C1]
@[simp] theorem table2C2_pos : 0 < table2C2 := by norm_num [table2C2]
@[simp] theorem table2Lveh_pos : 0 < table2Lveh := by norm_num [table2Lveh]

/-- Under the calibrated empirical OVM setup, $V_1 < V_2$ ($6.75 < 7.91$). -/
theorem table2V1_lt_table2V2 : table2V1 < table2V2 := by norm_num [table2V1, table2V2]

/-- Strict positivity of `ovmAlpha1` under the calibrated empirical OVM parameter setup. -/
@[simp]
theorem ovmAlpha1_table2_pos (d_star : ℝ) :
    0 < ovmAlpha1 table2Kappa table2V2 table2C1 table2C2 table2Lveh d_star := by
  rw [ovmAlpha1_pos_iff table2Kappa_pos]
  exact mul_pos table2V2_pos table2C1_pos

/-- Nonvanishing of `ovmAlpha1` under the calibrated empirical OVM parameter setup. -/
theorem ovmAlpha1_table2_ne_zero (d_star : ℝ) :
    ovmAlpha1 table2Kappa table2V2 table2C1 table2C2 table2Lveh d_star ≠ 0 :=
  (ovmAlpha1_table2_pos d_star).ne'

/-- Multiplicative sensitivity-gain OVM acceleration law
$\dot{v}_i = \gamma \kappa (V_{\mathrm{des}}(d_i) - v_i)$ with stochastic sensitivity factor
$\gamma$. -/
noncomputable def stochasticOVMCarFollowing (γ κ V₁ V₂ C₁ C₂ L_veh d dd v : ℝ) : ℝ :=
  γ * ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh d dd v

/-- Definitional unfolding of `stochasticOVMCarFollowing`. -/
theorem stochasticOVMCarFollowing_def (γ κ V₁ V₂ C₁ C₂ L_veh d dd v : ℝ) :
    stochasticOVMCarFollowing γ κ V₁ V₂ C₁ C₂ L_veh d dd v =
      γ * ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh d dd v := by rfl

/-- Joint differentiability of `stochasticOVMCarFollowing` at every state $(d, \dot{d}, v)$. -/
theorem differentiableAt_stochasticOVMCarFollowing
    (γ κ V₁ V₂ C₁ C₂ L_veh : ℝ) (p : ℝ × ℝ × ℝ) :
    DifferentiableAt ℝ
      (fun q : ℝ × ℝ × ℝ ↦
        stochasticOVMCarFollowing γ κ V₁ V₂ C₁ C₂ L_veh q.1 q.2.1 q.2.2) p := by
  simpa only [stochasticOVMCarFollowing_def] using
    (differentiableAt_ovmCarFollowing κ V₁ V₂ C₁ C₂ L_veh p).const_mul γ

private lemma stochasticOVM_eq_ovmCarFollowing (γ κ V₁ V₂ C₁ C₂ L_veh : ℝ) :
    stochasticOVMCarFollowing γ κ V₁ V₂ C₁ C₂ L_veh =
      ovmCarFollowing (γ * κ) V₁ V₂ C₁ C₂ L_veh := by
  ext d dd v
  simp only [stochasticOVMCarFollowing_def, ovmCarFollowing_apply]
  ring

@[simp, grind =]
theorem cfAlpha1_stochasticOVMCarFollowing (γ κ V₁ V₂ C₁ C₂ L_veh d_star v_star : ℝ) :
    cfAlpha1 (stochasticOVMCarFollowing γ κ V₁ V₂ C₁ C₂ L_veh) d_star v_star =
      γ * ovmAlpha1 κ V₂ C₁ C₂ L_veh d_star := by
  rw [stochasticOVM_eq_ovmCarFollowing, cfAlpha1_ovmCarFollowing, ovmAlpha1_def, ovmAlpha1_def]
  ring

@[simp, grind =]
theorem cfAlpha2_stochasticOVMCarFollowing (γ κ V₁ V₂ C₁ C₂ L_veh d_star v_star : ℝ) :
    cfAlpha2 (stochasticOVMCarFollowing γ κ V₁ V₂ C₁ C₂ L_veh) d_star v_star = γ * κ := by
  rw [stochasticOVM_eq_ovmCarFollowing, cfAlpha2_ovmCarFollowing]

@[simp, grind =]
theorem cfAlpha3_stochasticOVMCarFollowing (γ κ V₁ V₂ C₁ C₂ L_veh d_star v_star : ℝ) :
    cfAlpha3 (stochasticOVMCarFollowing γ κ V₁ V₂ C₁ C₂ L_veh) d_star v_star = 0 := by
  rw [stochasticOVM_eq_ovmCarFollowing, cfAlpha3_ovmCarFollowing]

/-- Strict positivity of both `cfAlpha1` and `cfAlpha2` for `stochasticOVMCarFollowing` whenever
the sensitivity gain satisfies $\gamma \in [0.9, 1.1]$, $\kappa > 0$, and $V_2 C_1 > 0$. -/
theorem stochasticOVM_alpha_pos_of_mem_Icc {γ κ V₂ C₁ : ℝ}
    (hγ : γ ∈ Set.Icc (9 / 10 : ℝ) (11 / 10)) (hκ : 0 < κ) (hVC : 0 < V₂ * C₁)
    (V₁ C₂ L_veh d_star v_star : ℝ) :
    0 < cfAlpha1 (stochasticOVMCarFollowing γ κ V₁ V₂ C₁ C₂ L_veh) d_star v_star ∧
      0 < cfAlpha2 (stochasticOVMCarFollowing γ κ V₁ V₂ C₁ C₂ L_veh) d_star v_star := by
  have hγ_pos : 0 < γ := by linarith [hγ.1]
  have hα₁ : 0 < ovmAlpha1 κ V₂ C₁ C₂ L_veh d_star :=
    (ovmAlpha1_pos_iff hκ C₂ L_veh d_star).mpr hVC
  simp only [cfAlpha1_stochasticOVMCarFollowing, cfAlpha2_stochasticOVMCarFollowing]
  exact ⟨mul_pos hγ_pos hα₁, mul_pos hγ_pos hκ⟩

end Papers.arxiv_2010_16105
