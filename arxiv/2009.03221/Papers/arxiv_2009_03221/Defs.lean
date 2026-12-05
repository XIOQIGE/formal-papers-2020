module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Russell, Louis F. Rossi,
   "Analysis and Simulation of a Novel Run-and-Tumble Model with Autochemotaxis",
   arXiv:2009.03221 (v2), https://arxiv.org/abs/2009.03221. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Run-and-Tumble Autochemotaxis Models

This module defines the shared mathematical objects and PDE solution predicates for the one- and
two-dimensional run-and-tumble plankton models coupled with autochemotaxis under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2009_03221.tumbleResponse`: regularized chemotactic directional response
  $s / \sqrt{s^2 + \delta^2}$ smoothing the discontinuous signum gradient response.
- `Papers.arxiv_2009_03221.tumbleRate`: instantaneous tumbling rate density
  $(\lambda_0 / 2)(1 - s / \sqrt{s^2 + \delta^2})$.
- `Papers.arxiv_2009_03221.constDeposition`, `Papers.arxiv_2009_03221.switchDeposition`,
  `Papers.arxiv_2009_03221.linearSwitchDeposition`: constant, smoothed switch, and smoothed
  linear-switch chemical deposition functions (plus sharp Heaviside counterparts).
- `Papers.arxiv_2009_03221.IsSol1DDim`, `Papers.arxiv_2009_03221.IsSol1D`,
  `Papers.arxiv_2009_03221.IsCoupledSol1D`, `Papers.arxiv_2009_03221.IsLinearizedSol1D`:
  classical solution predicates for the dimensional, non-dimensional first-order, coupled
  telegrapher, and linearized 1D autochemotactic PDE systems.
- `Papers.arxiv_2009_03221.headingVec`, `Papers.arxiv_2009_03221.point2D`,
  `Papers.arxiv_2009_03221.totalDensity2D`, `Papers.arxiv_2009_03221.IsSol2D`,
  `Papers.arxiv_2009_03221.totalChemical2D`: 2D angular heading vectors, density integration,
  continuum Fokker–Planck / reaction-diffusion system, and spatial total chemical functional.

## Source correspondence

- `ARXIV_MS.tex` (`arXiv:2009.03221v2`), Section 3: Eqs. (2), (3), (4)–(6), (7a)–(7c), (9a)–(10c),
  (11a)–(11b), (12a), and (12b).
- `ARXIV_MS.tex` (`arXiv:2009.03221v2`), Sections 4.1 & 5.1–5.2 and Appendices C.1 & D.1: Eqs.
  (14a)–(14c), (24), (26), (37), (54), and (57).
-/

public section

namespace Papers.arxiv_2009_03221

open scoped ContDiff

/-! ### Regularized Chemotactic Tumbling Response -/

/-- Classic discontinuous directional gradient response taking values $-1$, $0$, and $1$. -/
noncomputable def classicTumbleResponse (s : ℝ) : ℝ :=
  if 0 < s then 1 else if s < 0 then -1 else 0

theorem classicTumbleResponse_def :
    classicTumbleResponse = fun s ↦ if 0 < s then 1 else if s < 0 then -1 else 0 := by rfl

@[simp]
theorem classicTumbleResponse_apply (s : ℝ) :
    classicTumbleResponse s = if 0 < s then 1 else if s < 0 then -1 else 0 := by rfl

theorem classicTumbleResponse_zero : classicTumbleResponse 0 = 0 := by
  simp [classicTumbleResponse]

theorem classicTumbleResponse_of_pos {s : ℝ} (hs : 0 < s) : classicTumbleResponse s = 1 := by
  simp [classicTumbleResponse, hs]

theorem classicTumbleResponse_of_neg {s : ℝ} (hs : s < 0) : classicTumbleResponse s = -1 := by
  have hnp : ¬ 0 < s := not_lt.mpr hs.le
  simp [classicTumbleResponse, hnp, hs]

/-- Regularized chemotactic directional response $s / \sqrt{s^2 + \delta^2}$ with sensitivity
parameter $\delta$. -/
noncomputable def tumbleResponse (δ s : ℝ) : ℝ :=
  s / Real.sqrt (s ^ 2 + δ ^ 2)

theorem tumbleResponse_def (δ : ℝ) :
    tumbleResponse δ = fun s ↦ s / Real.sqrt (s ^ 2 + δ ^ 2) := by rfl

@[simp]
theorem tumbleResponse_apply (δ s : ℝ) :
    tumbleResponse δ s = s / Real.sqrt (s ^ 2 + δ ^ 2) := by rfl

theorem tumbleResponse_zero (δ : ℝ) : tumbleResponse δ 0 = 0 := by
  simp

theorem tumbleResponse_neg (δ s : ℝ) : tumbleResponse δ (-s) = -tumbleResponse δ s := by
  simp [neg_div]

theorem tumbleResponse_neg_param (δ s : ℝ) : tumbleResponse (-δ) s = tumbleResponse δ s := by
  simp

theorem abs_tumbleResponse_lt_one {δ : ℝ} (hδ : δ ≠ 0) (s : ℝ) :
    |tumbleResponse δ s| < 1 := by
  have hpos : s ^ 2 < s ^ 2 + δ ^ 2 := lt_add_of_pos_right (s ^ 2) (sq_pos_of_ne_zero hδ)
  have hsqrt_pos : 0 < Real.sqrt (s ^ 2 + δ ^ 2) :=
    Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg s) hpos)
  rw [tumbleResponse_apply, abs_div, abs_of_pos hsqrt_pos, div_lt_one hsqrt_pos]
  calc
    |s| = Real.sqrt (s ^ 2) := (Real.sqrt_sq_eq_abs s).symm
    _ < Real.sqrt (s ^ 2 + δ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg s) hpos

theorem tumbleResponse_mem_Ioo {δ : ℝ} (hδ : δ ≠ 0) (s : ℝ) :
    tumbleResponse δ s ∈ Set.Ioo (-1 : ℝ) 1 := by
  exact abs_lt.mp (abs_tumbleResponse_lt_one hδ s)

/-- Instantaneous tumbling rate density $(\lambda_0 / 2)(1 - s / \sqrt{s^2 + \delta^2})$ per unit
time step $\Delta t$. -/
noncomputable def tumbleRate (lam₀ δ s : ℝ) : ℝ :=
  (lam₀ / 2) * (1 - tumbleResponse δ s)

theorem tumbleRate_def (lam₀ δ : ℝ) :
    tumbleRate lam₀ δ = fun s ↦ (lam₀ / 2) * (1 - tumbleResponse δ s) := by rfl

@[simp]
theorem tumbleRate_apply (lam₀ δ s : ℝ) :
    tumbleRate lam₀ δ s = (lam₀ / 2) * (1 - s / Real.sqrt (s ^ 2 + δ ^ 2)) := by rfl

theorem tumbleRate_pos {lam₀ δ : ℝ} (hlam : 0 < lam₀) (hδ : δ ≠ 0) (s : ℝ) :
    0 < tumbleRate lam₀ δ s := by
  have h := (tumbleResponse_mem_Ioo hδ s).2
  rw [tumbleRate_def]
  exact mul_pos (half_pos hlam) (sub_pos.mpr h)

theorem tumbleRate_lt {lam₀ δ : ℝ} (hlam : 0 < lam₀) (hδ : δ ≠ 0) (s : ℝ) :
    tumbleRate lam₀ δ s < lam₀ := by
  have h := (tumbleResponse_mem_Ioo hδ s).1
  rw [tumbleRate_def]
  nlinarith

/-- Non-dimensional diffusion coefficient $d_1 = \kappa \lambda_0 / v^2$. -/
noncomputable def nondimDiffusion (κ lam₀ v : ℝ) : ℝ :=
  κ * lam₀ / v ^ 2

theorem nondimDiffusion_def (κ lam₀ : ℝ) :
    nondimDiffusion κ lam₀ = fun v ↦ κ * lam₀ / v ^ 2 := by rfl

@[simp]
theorem nondimDiffusion_apply (κ lam₀ v : ℝ) : nondimDiffusion κ lam₀ v = κ * lam₀ / v ^ 2 := by
  rfl

/-- Non-dimensional chemical decay coefficient $d_2 = \beta / \lambda_0$. -/
noncomputable def nondimDecay (β lam₀ : ℝ) : ℝ :=
  β / lam₀

theorem nondimDecay_def (β : ℝ) : nondimDecay β = fun lam₀ ↦ β / lam₀ := by rfl

@[simp]
theorem nondimDecay_apply (β lam₀ : ℝ) : nondimDecay β lam₀ = β / lam₀ := by rfl

/-- Linearized net chemical reaction rate $d_3 = \overline{\rho} f'(\overline{c}) - d_2$. -/
noncomputable def linearizedChemRate (ρBar d₂ : ℝ) (f : ℝ → ℝ) (cBar : ℝ) : ℝ :=
  ρBar * deriv f cBar - d₂

theorem linearizedChemRate_def (ρBar d₂ : ℝ) (f : ℝ → ℝ) :
    linearizedChemRate ρBar d₂ f = fun cBar ↦ ρBar * deriv f cBar - d₂ := by rfl

@[simp]
theorem linearizedChemRate_apply (ρBar d₂ : ℝ) (f : ℝ → ℝ) (cBar : ℝ) :
    linearizedChemRate ρBar d₂ f cBar = ρBar * deriv f cBar - d₂ := by rfl

/-! ### Chemical Deposition Functions -/

/-- Constant chemical deposition function $f_1(c) = \gamma$. -/
def constDeposition (γ : ℝ) (_c : ℝ) : ℝ :=
  γ

theorem constDeposition_def (γ : ℝ) : constDeposition γ = fun _ ↦ γ := by rfl

@[simp]
theorem constDeposition_apply (γ c : ℝ) : constDeposition γ c = γ := by rfl

@[simp]
theorem deriv_constDeposition (γ c : ℝ) : deriv (constDeposition γ) c = 0 := by
  simp [constDeposition_def]

/-- Heaviside unit step function $\Theta(x)$ equal to $1$ on $(0, \infty)$ and $0$ on
$(-\infty, 0]$. -/
noncomputable def heavisideStep (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

theorem heavisideStep_def : heavisideStep = fun x ↦ if 0 < x then 1 else 0 := by rfl

@[simp]
theorem heavisideStep_apply (x : ℝ) : heavisideStep x = if 0 < x then 1 else 0 := by rfl

/-- Unsmoothed switch deposition function $\gamma \Theta(c_0 - c)$. -/
noncomputable def sharpSwitchDeposition (γ c₀ c : ℝ) : ℝ :=
  γ * heavisideStep (c₀ - c)

theorem sharpSwitchDeposition_def (γ c₀ : ℝ) :
    sharpSwitchDeposition γ c₀ = fun c ↦ γ * heavisideStep (c₀ - c) := by rfl

@[simp]
theorem sharpSwitchDeposition_apply (γ c₀ c : ℝ) :
    sharpSwitchDeposition γ c₀ c = γ * (if 0 < c₀ - c then 1 else 0) := by rfl

/-- Unsmoothed linear-switch deposition function $\gamma (c + \eta) \Theta(c_0 - c)$. -/
noncomputable def sharpLinearSwitchDeposition (γ c₀ η c : ℝ) : ℝ :=
  γ * (c + η) * heavisideStep (c₀ - c)

theorem sharpLinearSwitchDeposition_def (γ c₀ η : ℝ) :
    sharpLinearSwitchDeposition γ c₀ η = fun c ↦ γ * (c + η) * heavisideStep (c₀ - c) := by rfl

@[simp]
theorem sharpLinearSwitchDeposition_apply (γ c₀ η c : ℝ) :
    sharpLinearSwitchDeposition γ c₀ η c = γ * (c + η) * (if 0 < c₀ - c then 1 else 0) := by rfl

/-- Smoothed switch deposition function
$f_2(c) = (\gamma / 2)(\tanh((c_0 - c) / T_0) + 1)$. -/
noncomputable def switchDeposition (γ c₀ T₀ c : ℝ) : ℝ :=
  (γ / 2) * (Real.tanh ((c₀ - c) / T₀) + 1)

theorem switchDeposition_def (γ c₀ T₀ : ℝ) :
    switchDeposition γ c₀ T₀ = fun c ↦ (γ / 2) * (Real.tanh ((c₀ - c) / T₀) + 1) := by rfl

@[simp]
theorem switchDeposition_apply (γ c₀ T₀ c : ℝ) :
    switchDeposition γ c₀ T₀ c = (γ / 2) * (Real.tanh ((c₀ - c) / T₀) + 1) := by rfl

/-- Smoothed linear-switch deposition function
$f_3(c) = \frac{\gamma (c + (1/5) c_0)}{2 c_0} (\tanh((c_0 - c) / T_0) + 1)$. -/
noncomputable def linearSwitchDeposition (γ c₀ T₀ c : ℝ) : ℝ :=
  (γ * (c + (1 / 5 : ℝ) * c₀) / (2 * c₀)) * (Real.tanh ((c₀ - c) / T₀) + 1)

theorem linearSwitchDeposition_def (γ c₀ T₀ : ℝ) :
    linearSwitchDeposition γ c₀ T₀ =
      fun c ↦ (γ * (c + (1 / 5 : ℝ) * c₀) / (2 * c₀)) * (Real.tanh ((c₀ - c) / T₀) + 1) := by
  rfl

@[simp]
theorem linearSwitchDeposition_apply (γ c₀ T₀ c : ℝ) :
    linearSwitchDeposition γ c₀ T₀ c =
      (γ * (c + (1 / 5 : ℝ) * c₀) / (2 * c₀)) * (Real.tanh ((c₀ - c) / T₀) + 1) := by rfl

/-! ### Partial Derivative Helpers for Space-Time Fields -/

/-- Spatial partial derivative $\partial_x u(x, t)$ of a 1D space-time field
$u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def partialX1D (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ u y t) x

theorem partialX1D_def (u : ℝ → ℝ → ℝ) :
    partialX1D u = fun x t ↦ deriv (fun y ↦ u y t) x := by rfl

@[simp]
theorem partialX1D_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX1D u x t = deriv (fun y ↦ u y t) x := by rfl

/-- Second spatial partial derivative $\partial_{xx} u(x, t)$ of a 1D space-time field. -/
noncomputable def partialXX1D (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ partialX1D u y t) x

theorem partialXX1D_def (u : ℝ → ℝ → ℝ) :
    partialXX1D u = fun x t ↦ deriv (fun y ↦ partialX1D u y t) x := by rfl

@[simp]
theorem partialXX1D_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXX1D u x t = deriv (fun y ↦ deriv (fun z ↦ u z t) y) x := by rfl

/-- Temporal partial derivative $\partial_t u(x, t)$ of a 1D space-time field. -/
noncomputable def partialT1D (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t

theorem partialT1D_def (u : ℝ → ℝ → ℝ) :
    partialT1D u = fun x t ↦ deriv (fun s ↦ u x s) t := by rfl

@[simp]
theorem partialT1D_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT1D u x t = deriv (fun s ↦ u x s) t := by rfl

/-- Second temporal partial derivative $\partial_{tt} u(x, t)$ of a 1D space-time field. -/
noncomputable def partialTT1D (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun s ↦ partialT1D u x s) t

theorem partialTT1D_def (u : ℝ → ℝ → ℝ) :
    partialTT1D u = fun x t ↦ deriv (fun s ↦ partialT1D u x s) t := by rfl

@[simp]
theorem partialTT1D_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialTT1D u x t = deriv (fun s ↦ deriv (fun τ ↦ u x τ) s) t := by rfl

/-! ### One-Dimensional Run-and-Tumble Autochemotaxis Systems -/

/-- Classical solution of the dimensional 1D run-and-tumble autochemotaxis PDE system with
diffusion $\kappa$, decay $\beta$, speed $v$, tumbling rate $\lambda_0$, gradient sensitivity
$\delta$, and deposition function $f$. -/
def IsSol1DDim (κ β v lam₀ δ : ℝ) (f : ℝ → ℝ) (c ψPos ψNeg : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry c) ∧
    ContDiff ℝ 1 (Function.uncurry ψPos) ∧
    ContDiff ℝ 1 (Function.uncurry ψNeg) ∧
    (∀ x t, partialT1D c x t =
      κ * partialXX1D c x t - β * c x t + f (c x t) * (ψPos x t + ψNeg x t)) ∧
    (∀ x t, partialT1D ψPos x t =
      -v * partialX1D ψPos x t -
        (lam₀ / 2) * (1 - tumbleResponse δ (partialX1D c x t)) * ψPos x t +
        (lam₀ / 2) * (1 + tumbleResponse δ (partialX1D c x t)) * ψNeg x t) ∧
    (∀ x t, partialT1D ψNeg x t =
      v * partialX1D ψNeg x t +
        (lam₀ / 2) * (1 - tumbleResponse δ (partialX1D c x t)) * ψPos x t -
        (lam₀ / 2) * (1 + tumbleResponse δ (partialX1D c x t)) * ψNeg x t)

theorem isSol1DDim_def (κ β v lam₀ δ : ℝ) (f : ℝ → ℝ) (c ψPos ψNeg : ℝ → ℝ → ℝ) :
    IsSol1DDim κ β v lam₀ δ f c ψPos ψNeg =
      (ContDiff ℝ 2 (Function.uncurry c) ∧
        ContDiff ℝ 1 (Function.uncurry ψPos) ∧
        ContDiff ℝ 1 (Function.uncurry ψNeg) ∧
        (∀ x t, partialT1D c x t =
          κ * partialXX1D c x t - β * c x t + f (c x t) * (ψPos x t + ψNeg x t)) ∧
        (∀ x t, partialT1D ψPos x t =
          -v * partialX1D ψPos x t -
            (lam₀ / 2) * (1 - tumbleResponse δ (partialX1D c x t)) * ψPos x t +
            (lam₀ / 2) * (1 + tumbleResponse δ (partialX1D c x t)) * ψNeg x t) ∧
        (∀ x t, partialT1D ψNeg x t =
          v * partialX1D ψNeg x t +
            (lam₀ / 2) * (1 - tumbleResponse δ (partialX1D c x t)) * ψPos x t -
            (lam₀ / 2) * (1 + tumbleResponse δ (partialX1D c x t)) * ψNeg x t)) := by rfl

@[simp]
theorem isSol1DDim_iff {κ β v lam₀ δ : ℝ} {f : ℝ → ℝ} {c ψPos ψNeg : ℝ → ℝ → ℝ} :
    IsSol1DDim κ β v lam₀ δ f c ψPos ψNeg ↔
      ContDiff ℝ 2 (Function.uncurry c) ∧
        ContDiff ℝ 1 (Function.uncurry ψPos) ∧
        ContDiff ℝ 1 (Function.uncurry ψNeg) ∧
        (∀ x t, partialT1D c x t =
          κ * partialXX1D c x t - β * c x t + f (c x t) * (ψPos x t + ψNeg x t)) ∧
        (∀ x t, partialT1D ψPos x t =
          -v * partialX1D ψPos x t -
            (lam₀ / 2) * (1 - tumbleResponse δ (partialX1D c x t)) * ψPos x t +
            (lam₀ / 2) * (1 + tumbleResponse δ (partialX1D c x t)) * ψNeg x t) ∧
        (∀ x t, partialT1D ψNeg x t =
          v * partialX1D ψNeg x t +
            (lam₀ / 2) * (1 - tumbleResponse δ (partialX1D c x t)) * ψPos x t -
            (lam₀ / 2) * (1 + tumbleResponse δ (partialX1D c x t)) * ψNeg x t) := by
  exact Iff.rfl

/-- Classical solution of the non-dimensional 1D run-and-tumble autochemotaxis system for
$(c, \psi^+, \psi^-)$. -/
def IsSol1D (d₁ d₂ δ : ℝ) (f : ℝ → ℝ) (c ψPos ψNeg : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry c) ∧
    ContDiff ℝ 1 (Function.uncurry ψPos) ∧
    ContDiff ℝ 1 (Function.uncurry ψNeg) ∧
    (∀ x t, partialT1D c x t =
      d₁ * partialXX1D c x t - d₂ * c x t + f (c x t) * (ψPos x t + ψNeg x t)) ∧
    (∀ x t, partialT1D ψPos x t =
      -partialX1D ψPos x t -
        (1 / 2 : ℝ) * (1 - tumbleResponse δ (partialX1D c x t)) * ψPos x t +
        (1 / 2 : ℝ) * (1 + tumbleResponse δ (partialX1D c x t)) * ψNeg x t) ∧
    (∀ x t, partialT1D ψNeg x t =
      partialX1D ψNeg x t +
        (1 / 2 : ℝ) * (1 - tumbleResponse δ (partialX1D c x t)) * ψPos x t -
        (1 / 2 : ℝ) * (1 + tumbleResponse δ (partialX1D c x t)) * ψNeg x t)

theorem isSol1D_def (d₁ d₂ δ : ℝ) (f : ℝ → ℝ) (c ψPos ψNeg : ℝ → ℝ → ℝ) :
    IsSol1D d₁ d₂ δ f c ψPos ψNeg =
      (ContDiff ℝ 2 (Function.uncurry c) ∧
        ContDiff ℝ 1 (Function.uncurry ψPos) ∧
        ContDiff ℝ 1 (Function.uncurry ψNeg) ∧
        (∀ x t, partialT1D c x t =
          d₁ * partialXX1D c x t - d₂ * c x t + f (c x t) * (ψPos x t + ψNeg x t)) ∧
        (∀ x t, partialT1D ψPos x t =
          -partialX1D ψPos x t -
            (1 / 2 : ℝ) * (1 - tumbleResponse δ (partialX1D c x t)) * ψPos x t +
            (1 / 2 : ℝ) * (1 + tumbleResponse δ (partialX1D c x t)) * ψNeg x t) ∧
        (∀ x t, partialT1D ψNeg x t =
          partialX1D ψNeg x t +
            (1 / 2 : ℝ) * (1 - tumbleResponse δ (partialX1D c x t)) * ψPos x t -
            (1 / 2 : ℝ) * (1 + tumbleResponse δ (partialX1D c x t)) * ψNeg x t)) := by rfl

@[simp]
theorem isSol1D_iff {d₁ d₂ δ : ℝ} {f : ℝ → ℝ} {c ψPos ψNeg : ℝ → ℝ → ℝ} :
    IsSol1D d₁ d₂ δ f c ψPos ψNeg ↔
      ContDiff ℝ 2 (Function.uncurry c) ∧
        ContDiff ℝ 1 (Function.uncurry ψPos) ∧
        ContDiff ℝ 1 (Function.uncurry ψNeg) ∧
        (∀ x t, partialT1D c x t =
          d₁ * partialXX1D c x t - d₂ * c x t + f (c x t) * (ψPos x t + ψNeg x t)) ∧
        (∀ x t, partialT1D ψPos x t =
          -partialX1D ψPos x t -
            (1 / 2 : ℝ) * (1 - tumbleResponse δ (partialX1D c x t)) * ψPos x t +
            (1 / 2 : ℝ) * (1 + tumbleResponse δ (partialX1D c x t)) * ψNeg x t) ∧
        (∀ x t, partialT1D ψNeg x t =
          partialX1D ψNeg x t +
            (1 / 2 : ℝ) * (1 - tumbleResponse δ (partialX1D c x t)) * ψPos x t -
            (1 / 2 : ℝ) * (1 + tumbleResponse δ (partialX1D c x t)) * ψNeg x t) := by
  exact Iff.rfl

/-- Classical solution of the coupled non-dimensional 1D PDE system for chemical concentration $c$
and total plankton density $\rho = \psi^+ + \psi^-$. -/
def IsCoupledSol1D (d₁ d₂ δ : ℝ) (f : ℝ → ℝ) (c ρ : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry c) ∧
    ContDiff ℝ 2 (Function.uncurry ρ) ∧
    (∀ x t, partialT1D c x t = d₁ * partialXX1D c x t - d₂ * c x t + f (c x t) * ρ x t) ∧
    (∀ x t, partialTT1D ρ x t + partialT1D ρ x t =
      partialXX1D ρ x t -
        deriv (fun y ↦ tumbleResponse δ (partialX1D c y t) * ρ y t) x)

theorem isCoupledSol1D_def (d₁ d₂ δ : ℝ) (f : ℝ → ℝ) (c ρ : ℝ → ℝ → ℝ) :
    IsCoupledSol1D d₁ d₂ δ f c ρ =
      (ContDiff ℝ 2 (Function.uncurry c) ∧
        ContDiff ℝ 2 (Function.uncurry ρ) ∧
        (∀ x t, partialT1D c x t = d₁ * partialXX1D c x t - d₂ * c x t + f (c x t) * ρ x t) ∧
        (∀ x t, partialTT1D ρ x t + partialT1D ρ x t =
          partialXX1D ρ x t -
            deriv (fun y ↦ tumbleResponse δ (partialX1D c y t) * ρ y t) x)) := by rfl

@[simp]
theorem isCoupledSol1D_iff {d₁ d₂ δ : ℝ} {f : ℝ → ℝ} {c ρ : ℝ → ℝ → ℝ} :
    IsCoupledSol1D d₁ d₂ δ f c ρ ↔
      ContDiff ℝ 2 (Function.uncurry c) ∧
        ContDiff ℝ 2 (Function.uncurry ρ) ∧
        (∀ x t, partialT1D c x t = d₁ * partialXX1D c x t - d₂ * c x t + f (c x t) * ρ x t) ∧
        (∀ x t, partialTT1D ρ x t + partialT1D ρ x t =
          partialXX1D ρ x t -
            deriv (fun y ↦ tumbleResponse δ (partialX1D c y t) * ρ y t) x) := by
  exact Iff.rfl

/-- Constant steady-state balance $d_2 \overline{c} = f(\overline{c}) (2 \overline{\psi})$ for the
non-dimensional 1D run-and-tumble autochemotaxis system. -/
def IsConstSteadyState1D (d₂ : ℝ) (f : ℝ → ℝ) (cBar ψBar : ℝ) : Prop :=
  d₂ * cBar = f cBar * (2 * ψBar)

theorem isConstSteadyState1D_def (d₂ : ℝ) (f : ℝ → ℝ) (cBar ψBar : ℝ) :
    IsConstSteadyState1D d₂ f cBar ψBar = (d₂ * cBar = f cBar * (2 * ψBar)) := by rfl

@[simp]
theorem isConstSteadyState1D_iff {d₂ : ℝ} {f : ℝ → ℝ} {cBar ψBar : ℝ} :
    IsConstSteadyState1D d₂ f cBar ψBar ↔ d₂ * cBar = f cBar * (2 * ψBar) := by
  exact Iff.rfl

/-- Classical solution of the linearized 1D perturbation PDE system around a constant steady state
$(\overline{c}, \overline{\psi}, \overline{\psi})$. -/
def IsLinearizedSol1D (d₁ d₃ fBar ψBar δ : ℝ) (b aPos aNeg : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry b) ∧
    ContDiff ℝ 1 (Function.uncurry aPos) ∧
    ContDiff ℝ 1 (Function.uncurry aNeg) ∧
    (∀ x t, partialT1D b x t =
      d₁ * partialXX1D b x t + d₃ * b x t + fBar * (aPos x t + aNeg x t)) ∧
    (∀ x t, partialT1D aPos x t =
      -partialX1D aPos x t + (1 / 2 : ℝ) * (aNeg x t - aPos x t) +
        ψBar * partialX1D b x t / δ) ∧
    (∀ x t, partialT1D aNeg x t =
      partialX1D aNeg x t - (1 / 2 : ℝ) * (aNeg x t - aPos x t) -
        ψBar * partialX1D b x t / δ)

theorem isLinearizedSol1D_def (d₁ d₃ fBar ψBar δ : ℝ) (b aPos aNeg : ℝ → ℝ → ℝ) :
    IsLinearizedSol1D d₁ d₃ fBar ψBar δ b aPos aNeg =
      (ContDiff ℝ 2 (Function.uncurry b) ∧
        ContDiff ℝ 1 (Function.uncurry aPos) ∧
        ContDiff ℝ 1 (Function.uncurry aNeg) ∧
        (∀ x t, partialT1D b x t =
          d₁ * partialXX1D b x t + d₃ * b x t + fBar * (aPos x t + aNeg x t)) ∧
        (∀ x t, partialT1D aPos x t =
          -partialX1D aPos x t + (1 / 2 : ℝ) * (aNeg x t - aPos x t) +
            ψBar * partialX1D b x t / δ) ∧
        (∀ x t, partialT1D aNeg x t =
          partialX1D aNeg x t - (1 / 2 : ℝ) * (aNeg x t - aPos x t) -
            ψBar * partialX1D b x t / δ)) := by rfl

@[simp]
theorem isLinearizedSol1D_iff {d₁ d₃ fBar ψBar δ : ℝ} {b aPos aNeg : ℝ → ℝ → ℝ} :
    IsLinearizedSol1D d₁ d₃ fBar ψBar δ b aPos aNeg ↔
      ContDiff ℝ 2 (Function.uncurry b) ∧
        ContDiff ℝ 1 (Function.uncurry aPos) ∧
        ContDiff ℝ 1 (Function.uncurry aNeg) ∧
        (∀ x t, partialT1D b x t =
          d₁ * partialXX1D b x t + d₃ * b x t + fBar * (aPos x t + aNeg x t)) ∧
        (∀ x t, partialT1D aPos x t =
          -partialX1D aPos x t + (1 / 2 : ℝ) * (aNeg x t - aPos x t) +
            ψBar * partialX1D b x t / δ) ∧
        (∀ x t, partialT1D aNeg x t =
          partialX1D aNeg x t - (1 / 2 : ℝ) * (aNeg x t - aPos x t) -
            ψBar * partialX1D b x t / δ) := by
  exact Iff.rfl

/-- Spatial periodicity of period $\ell$ for a 1D space-time field on $[0, \ell]$. -/
def IsSpatiallyPeriodic1D (ℓ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, u (x + ℓ) t = u x t

theorem isSpatiallyPeriodic1D_def (ℓ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsSpatiallyPeriodic1D ℓ u = (∀ x t, u (x + ℓ) t = u x t) := by rfl

@[simp]
theorem isSpatiallyPeriodic1D_iff {ℓ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsSpatiallyPeriodic1D ℓ u ↔ ∀ x t, u (x + ℓ) t = u x t := by exact Iff.rfl

/-- Endpoint periodic boundary conditions $u(0, t) = u(\ell, t)$ and $u_x(0, t) = u_x(\ell, t)$ on
$[0, \ell]$. -/
def HasPeriodicBC1D (ℓ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t, u 0 t = u ℓ t) ∧ (∀ t, partialX1D u 0 t = partialX1D u ℓ t)

theorem hasPeriodicBC1D_def (ℓ : ℝ) (u : ℝ → ℝ → ℝ) :
    HasPeriodicBC1D ℓ u =
      ((∀ t, u 0 t = u ℓ t) ∧ (∀ t, partialX1D u 0 t = partialX1D u ℓ t)) := by rfl

@[simp]
theorem hasPeriodicBC1D_iff {ℓ : ℝ} {u : ℝ → ℝ → ℝ} :
    HasPeriodicBC1D ℓ u ↔
      (∀ t, u 0 t = u ℓ t) ∧ (∀ t, partialX1D u 0 t = partialX1D u ℓ t) := by exact Iff.rfl

/-- Total 1D chemical or density integral $\int_0^\ell u(x, t)\,dx$ on $[0, \ell]$. -/
noncomputable def spatialIntegral1D (ℓ : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..ℓ, u x t

theorem spatialIntegral1D_def (ℓ : ℝ) (u : ℝ → ℝ → ℝ) :
    spatialIntegral1D ℓ u = fun t ↦ ∫ x in (0 : ℝ)..ℓ, u x t := by rfl

@[simp]
theorem spatialIntegral1D_apply (ℓ : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    spatialIntegral1D ℓ u t = ∫ x in (0 : ℝ)..ℓ, u x t := by rfl

/-! ### Two-Dimensional Run-and-Tumble Autochemotaxis System -/

/-- Point $(x_1, x_2)$ in the two-dimensional Euclidean plane $\mathbb{R}^2$. -/
noncomputable def point2D (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₁, x₂]

theorem point2D_def (x₁ : ℝ) : point2D x₁ = fun x₂ ↦ WithLp.toLp 2 ![x₁, x₂] := by rfl

@[simp]
theorem point2D_zero (x₁ x₂ : ℝ) : point2D x₁ x₂ 0 = x₁ := by rfl

@[simp]
theorem point2D_one (x₁ x₂ : ℝ) : point2D x₁ x₂ 1 = x₂ := by rfl

@[simp]
theorem point2D_eta (x : EuclideanSpace ℝ (Fin 2)) : point2D (x 0) (x 1) = x := by
  ext i
  fin_cases i <;> rfl

/-- Unit swimming heading vector $\vec{e}_\theta = (\cos \theta, \sin \theta)$ in $\mathbb{R}^2$. -/
noncomputable def headingVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  point2D (Real.cos θ) (Real.sin θ)

theorem headingVec_def : headingVec = fun θ ↦ point2D (Real.cos θ) (Real.sin θ) := by rfl

@[simp]
theorem headingVec_zero (θ : ℝ) : headingVec θ 0 = Real.cos θ := by rfl

@[simp]
theorem headingVec_one (θ : ℝ) : headingVec θ 1 = Real.sin θ := by rfl

@[simp]
theorem norm_headingVec (θ : ℝ) : ‖headingVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- First spatial partial derivative $\partial_{x_1} u(x, t)$ of a 2D space-time field. -/
noncomputable def partialX₁2D (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ u (point2D s (x 1)) t) (x 0)

theorem partialX₁2D_def (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    partialX₁2D u = fun x t ↦ deriv (fun s ↦ u (point2D s (x 1)) t) (x 0) := by rfl

@[simp]
theorem partialX₁2D_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    partialX₁2D u x t = deriv (fun s ↦ u (point2D s (x 1)) t) (x 0) := by rfl

/-- Second spatial partial derivative $\partial_{x_2} u(x, t)$ of a 2D space-time field. -/
noncomputable def partialX₂2D (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ u (point2D (x 0) s) t) (x 1)

theorem partialX₂2D_def (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    partialX₂2D u = fun x t ↦ deriv (fun s ↦ u (point2D (x 0) s) t) (x 1) := by rfl

@[simp]
theorem partialX₂2D_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    partialX₂2D u x t = deriv (fun s ↦ u (point2D (x 0) s) t) (x 1) := by rfl

/-- Spatial gradient $\nabla u(x, t) \in \mathbb{R}^2$ of a 2D space-time field. -/
noncomputable def spatialGrad2D (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  point2D (partialX₁2D u x t) (partialX₂2D u x t)

theorem spatialGrad2D_def (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    spatialGrad2D u = fun x t ↦ point2D (partialX₁2D u x t) (partialX₂2D u x t) := by rfl

@[simp]
theorem spatialGrad2D_zero (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    spatialGrad2D u x t 0 = partialX₁2D u x t := by rfl

@[simp]
theorem spatialGrad2D_one (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    spatialGrad2D u x t 1 = partialX₂2D u x t := by rfl

/-- Spatial Laplacian $\Delta u(x, t) = u_{x_1 x_1}(x, t) + u_{x_2 x_2}(x, t)$ of a 2D space-time
field. -/
noncomputable def spatialLaplacian2D (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ partialX₁2D u (point2D s (x 1)) t) (x 0) +
    deriv (fun s ↦ partialX₂2D u (point2D (x 0) s) t) (x 1)

theorem spatialLaplacian2D_def (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    spatialLaplacian2D u = fun x t ↦
      deriv (fun s ↦ partialX₁2D u (point2D s (x 1)) t) (x 0) +
        deriv (fun s ↦ partialX₂2D u (point2D (x 0) s) t) (x 1) := by rfl

@[simp]
theorem spatialLaplacian2D_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    spatialLaplacian2D u x t =
      deriv (fun s ↦ partialX₁2D u (point2D s (x 1)) t) (x 0) +
        deriv (fun s ↦ partialX₂2D u (point2D (x 0) s) t) (x 1) := by rfl

/-- Temporal partial derivative $\partial_t u(x, t)$ of a 2D space-time field. -/
noncomputable def partialT2D (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ u x s) t

theorem partialT2D_def (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    partialT2D u = fun x t ↦ deriv (fun s ↦ u x s) t := by rfl

@[simp]
theorem partialT2D_apply (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    partialT2D u x t = deriv (fun s ↦ u x s) t := by rfl

/-- Total Eulerian plankton density $\rho(\vec{x}, t) = \int_0^{2\pi} \psi(\vec{x}, \theta, t)\,
d\theta$ in 2D. -/
noncomputable def totalDensity2D (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ x θ t

theorem totalDensity2D_def (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ) :
    totalDensity2D ψ = fun x t ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ x θ t := by rfl

@[simp]
theorem totalDensity2D_apply (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    totalDensity2D ψ x t = ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ x θ t := by rfl

/-- Directional advection derivative $\vec{e}_\theta \cdot \nabla \psi(\vec{x}, \theta, t)$
in 2D. -/
noncomputable def directionalAdvection2D (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ t : ℝ) : ℝ :=
  Real.cos θ * deriv (fun s ↦ ψ (point2D s (x 1)) θ t) (x 0) +
    Real.sin θ * deriv (fun s ↦ ψ (point2D (x 0) s) θ t) (x 1)

theorem directionalAdvection2D_def (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ) :
    directionalAdvection2D ψ = fun x θ t ↦
      Real.cos θ * deriv (fun s ↦ ψ (point2D s (x 1)) θ t) (x 0) +
        Real.sin θ * deriv (fun s ↦ ψ (point2D (x 0) s) θ t) (x 1) := by rfl

@[simp]
theorem directionalAdvection2D_apply (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ t : ℝ) :
    directionalAdvection2D ψ x θ t =
      Real.cos θ * deriv (fun s ↦ ψ (point2D s (x 1)) θ t) (x 0) +
        Real.sin θ * deriv (fun s ↦ ψ (point2D (x 0) s) θ t) (x 1) := by rfl

/-- Directional chemical derivative $\nabla c(\vec{x}, t) \cdot \vec{e}_\theta$ along heading angle
$\theta$. -/
noncomputable def directionalChemDeriv2D (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ t : ℝ) : ℝ :=
  inner ℝ (spatialGrad2D c x t) (headingVec θ)

theorem directionalChemDeriv2D_def (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    directionalChemDeriv2D c = fun x θ t ↦ inner ℝ (spatialGrad2D c x t) (headingVec θ) := by rfl

@[simp]
theorem directionalChemDeriv2D_apply (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ t : ℝ) :
    directionalChemDeriv2D c x θ t =
      partialX₁2D c x t * Real.cos θ + partialX₂2D c x t * Real.sin θ := by
  simp [directionalChemDeriv2D, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, mul_comm]

/-- Classical solution of the non-dimensional 2D continuum run-and-tumble autochemotaxis system for
chemical concentration $c(\vec{x}, t)$ and angular plankton density $\psi(\vec{x}, \theta, t)$. -/
def IsSol2D (d₁ d₂ δ : ℝ) (f : ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2) ∧
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ψ p.1 p.2.1 p.2.2) ∧
    (∀ x t, partialT2D c x t =
      d₁ * spatialLaplacian2D c x t - d₂ * c x t + f (c x t) * totalDensity2D ψ x t) ∧
    (∀ x θ t, deriv (fun s ↦ ψ x θ s) t =
      -directionalAdvection2D ψ x θ t -
        (1 / 2 : ℝ) * (1 - tumbleResponse δ (directionalChemDeriv2D c x θ t)) * ψ x θ t +
        (1 / (4 * Real.pi)) *
          ∫ θ' in (0 : ℝ)..(2 * Real.pi),
            (1 - tumbleResponse δ (directionalChemDeriv2D c x θ' t)) * ψ x θ' t)

theorem isSol2D_def (d₁ d₂ δ : ℝ) (f : ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ) :
    IsSol2D d₁ d₂ δ f c ψ =
      (ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2) ∧
        ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ψ p.1 p.2.1 p.2.2) ∧
        (∀ x t, partialT2D c x t =
          d₁ * spatialLaplacian2D c x t - d₂ * c x t + f (c x t) * totalDensity2D ψ x t) ∧
        (∀ x θ t, deriv (fun s ↦ ψ x θ s) t =
          -directionalAdvection2D ψ x θ t -
            (1 / 2 : ℝ) * (1 - tumbleResponse δ (directionalChemDeriv2D c x θ t)) * ψ x θ t +
            (1 / (4 * Real.pi)) *
              ∫ θ' in (0 : ℝ)..(2 * Real.pi),
                (1 - tumbleResponse δ (directionalChemDeriv2D c x θ' t)) * ψ x θ' t)) := by rfl

@[simp]
theorem isSol2D_iff {d₁ d₂ δ : ℝ} {f : ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ} :
    IsSol2D d₁ d₂ δ f c ψ ↔
      ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2) ∧
        ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ψ p.1 p.2.1 p.2.2) ∧
        (∀ x t, partialT2D c x t =
          d₁ * spatialLaplacian2D c x t - d₂ * c x t + f (c x t) * totalDensity2D ψ x t) ∧
        (∀ x θ t, deriv (fun s ↦ ψ x θ s) t =
          -directionalAdvection2D ψ x θ t -
            (1 / 2 : ℝ) * (1 - tumbleResponse δ (directionalChemDeriv2D c x θ t)) * ψ x θ t +
            (1 / (4 * Real.pi)) *
              ∫ θ' in (0 : ℝ)..(2 * Real.pi),
                (1 - tumbleResponse δ (directionalChemDeriv2D c x θ' t)) * ψ x θ' t) := by
  exact Iff.rfl

/-- Constant steady-state balance $d_2 \overline{c} = f(\overline{c}) (2\pi \overline{\psi})$ for
the non-dimensional 2D run-and-tumble autochemotaxis system. -/
def IsConstSteadyState2D (d₂ : ℝ) (f : ℝ → ℝ) (cBar ψBar : ℝ) : Prop :=
  d₂ * cBar = f cBar * (2 * Real.pi * ψBar)

theorem isConstSteadyState2D_def (d₂ : ℝ) (f : ℝ → ℝ) (cBar ψBar : ℝ) :
    IsConstSteadyState2D d₂ f cBar ψBar = (d₂ * cBar = f cBar * (2 * Real.pi * ψBar)) := by rfl

@[simp]
theorem isConstSteadyState2D_iff {d₂ : ℝ} {f : ℝ → ℝ} {cBar ψBar : ℝ} :
    IsConstSteadyState2D d₂ f cBar ψBar ↔ d₂ * cBar = f cBar * (2 * Real.pi * ψBar) := by
  exact Iff.rfl

/-- Spatial $\ell$-periodicity in both coordinates on $[0, \ell] \times [0, \ell]$ for a 2D
space-time field. -/
def IsSpatiallyPeriodic2D (ℓ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) : Prop :=
  (∀ x₁ x₂ t, u (point2D (x₁ + ℓ) x₂) t = u (point2D x₁ x₂) t) ∧
    (∀ x₁ x₂ t, u (point2D x₁ (x₂ + ℓ)) t = u (point2D x₁ x₂) t)

theorem isSpatiallyPeriodic2D_def (ℓ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    IsSpatiallyPeriodic2D ℓ u =
      ((∀ x₁ x₂ t, u (point2D (x₁ + ℓ) x₂) t = u (point2D x₁ x₂) t) ∧
        (∀ x₁ x₂ t, u (point2D x₁ (x₂ + ℓ)) t = u (point2D x₁ x₂) t)) := by rfl

@[simp]
theorem isSpatiallyPeriodic2D_iff {ℓ : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} :
    IsSpatiallyPeriodic2D ℓ u ↔
      (∀ x₁ x₂ t, u (point2D (x₁ + ℓ) x₂) t = u (point2D x₁ x₂) t) ∧
        (∀ x₁ x₂ t, u (point2D x₁ (x₂ + ℓ)) t = u (point2D x₁ x₂) t) := by exact Iff.rfl

/-- Total chemical concentration $C(t) = \int_0^\ell \int_0^\ell c(x_1, x_2, t)\,dx_2\,dx_1$ on
$D = [0, \ell] \times [0, \ell]$. -/
noncomputable def totalChemical2D (ℓ : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x₁ in (0 : ℝ)..ℓ, ∫ x₂ in (0 : ℝ)..ℓ, c (point2D x₁ x₂) t

theorem totalChemical2D_def (ℓ : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    totalChemical2D ℓ c = fun t ↦ ∫ x₁ in (0 : ℝ)..ℓ, ∫ x₂ in (0 : ℝ)..ℓ, c (point2D x₁ x₂) t := by
  rfl

@[simp]
theorem totalChemical2D_apply (ℓ : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (t : ℝ) :
    totalChemical2D ℓ c t = ∫ x₁ in (0 : ℝ)..ℓ, ∫ x₂ in (0 : ℝ)..ℓ, c (point2D x₁ x₂) t := by
  rfl

/-- Plankton particle density scaling coefficient $\overline{\rho}_d = \overline{\rho} \ell^2 / N_p$
in the 2D Lagrangian discretization. -/
noncomputable def planktonDensityCoeff (ρBar ℓ : ℝ) (Np : ℕ) : ℝ :=
  ρBar * ℓ ^ 2 / (Np : ℝ)

theorem planktonDensityCoeff_def (ρBar ℓ : ℝ) :
    planktonDensityCoeff ρBar ℓ = fun Np : ℕ ↦ ρBar * ℓ ^ 2 / (Np : ℝ) := by rfl

@[simp]
theorem planktonDensityCoeff_apply (ρBar ℓ : ℝ) (Np : ℕ) :
    planktonDensityCoeff ρBar ℓ Np = ρBar * ℓ ^ 2 / (Np : ℝ) := by rfl

/-- Single Euler step $\vec{x} + \Delta t \, \vec{e}_\theta$ updating a 2D Lagrangian plankton
particle position. -/
noncomputable def particleStep2D (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  x + Δt • headingVec θ

theorem particleStep2D_def (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    particleStep2D Δt x = fun θ ↦ x + Δt • headingVec θ := by rfl

@[simp]
theorem particleStep2D_apply (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    particleStep2D Δt x θ = x + Δt • headingVec θ := by rfl

end Papers.arxiv_2009_03221

end
