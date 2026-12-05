module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Landro, Ignazio Gallo, Riccardo La
   Grassa, "Mixing ADAM and SGD: a Combined Optimization Method", arXiv:2011.08042 (v1),
   https://arxiv.org/abs/2011.08042. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Adam
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SGD, ADAM, and MAS Optimizer Definitions and Algebraic Identities

Formalizes the three first-order optimization algorithms defined in
*Mixing ADAM and SGD: a Combined Optimization Method* (`arXiv:2011.08042v1`, Sections 3–4):
1. Stochastic Gradient Descent with weight decay, momentum, dampening, and Nesterov acceleration
   (Algorithm 1, Eqs. (2)–(10)).
2. Adaptive Moment Estimation (ADAM) with optional AMSGrad second-moment maximum (Algorithm 2,
   Eqs. (11)–(18)), bridged to `PaperLib.Optimization.FirstOrder.Adam`.
3. Mixing ADAM and SGD (MAS), which forms a weighted combination of the SGD and ADAM update
   directions and learning rates (Algorithm 3, Eqs. (19)–(20)).

## Main declarations

- `Papers.arxiv_2011_08042.weightDecayGrad`: L2-regularized gradient `g + γ • w`.
- `Papers.arxiv_2011_08042.SgdHyperparameters`, `Papers.arxiv_2011_08042.SgdIterate`,
  `Papers.arxiv_2011_08042.sgdDirection`, `Papers.arxiv_2011_08042.sgdStep`,
  `Papers.arxiv_2011_08042.sgdRollout`: SGD algorithm (Algorithm 1) and Eqs. (2)–(10)
  specializations.
- `Papers.arxiv_2011_08042.PaperAdamHyperparameters`,
  `Papers.arxiv_2011_08042.PaperAdamIterate`,
  `Papers.arxiv_2011_08042.paperAdamDirection`, `Papers.arxiv_2011_08042.paperAdamStep`,
  `Papers.arxiv_2011_08042.paperAdamRollout`: ADAM/AMSGrad algorithm (Algorithm 2), moment
  nonnegativity and denominator positivity invariants, and Eqs. (11)–(18) specializations.
- `Papers.arxiv_2011_08042.MasHyperparameters`, `Papers.arxiv_2011_08042.MasIterate`,
  `Papers.arxiv_2011_08042.masStep`, `Papers.arxiv_2011_08042.masRollout`: MAS optimizer
  (Algorithm 3, Eq. (19)).
- `Papers.arxiv_2011_08042.masStep_weights_eq_extensive`: equivalence with the expanded update
  formula Eq. (20).
- `Papers.arxiv_2011_08042.masStep_weights_of_sgd_only`,
  `Papers.arxiv_2011_08042.masRollout_toSgd_of_sgd_only`,
  `Papers.arxiv_2011_08042.masStep_weights_of_adam_only`,
  `Papers.arxiv_2011_08042.masRollout_toAdam_of_adam_only`: pure-SGD (`λ_s = 1, λ_a = 0`) and
  pure-ADAM (`λ_s = 0, λ_a = 1`) single-step and multi-step rollout specialization laws.
- `Papers.arxiv_2011_08042.masStepIncrement_bilinear`: exact bilinear decomposition of the MAS
  update increment into SGD, ADAM, and cross-interaction terms.

## Source correspondence

- Algorithm 1, Eqs. (2)–(10): `SgdHyperparameters`, `sgdDirection`, `sgdStep`, `sgdRollout`.
- Algorithm 2, Eqs. (11)–(18): `PaperAdamHyperparameters`, `paperAdamDirection`,
  `paperAdamStep`, `paperAdamRollout`.
- Algorithm 3, Eqs. (19)–(20): `MasHyperparameters`, `masStep`, `masRollout`,
  `masStep_weights_eq_extensive`.

## Implementation notes

- In Algorithm 2 (lines 280–285), `denom` is written `√v̂_k / (√(1 - β₂) + ε)`, whereas
  display Eqs. (13), (15), (16), and (20) write `d_k = (√(1 - β₂) · m_k) / (√v̂_k + ε)`. We
  follow the consistent display-equation formula so the denominator is strictly positive whenever
  `ε > 0`.
- In Algorithm 1 (line 155), when momentum `μ = 0`, the `if` branch is skipped before
  `return v_k`; following standard PyTorch SGD semantics and Eqs. (3)–(4), `sgdDirection` returns
  the weight-decayed gradient `g + γ • w`. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2011_08042

/-! ### Weight Decay -/

/-- Weight-decayed gradient `∇̂(w) = ∇ + γ • w` (Eq. (3)). -/
def weightDecayGrad {ι : Type*} (γ : ℝ) (w g : ι → ℝ) (i : ι) : ℝ :=
  g i + γ * w i

/-- Definitional unfolding of `weightDecayGrad`. -/
theorem weightDecayGrad_def {ι : Type*} (γ : ℝ) (w g : ι → ℝ) (i : ι) :
    weightDecayGrad γ w g i = g i + γ * w i := rfl

@[simp, grind =]
theorem weightDecayGrad_zero_decay {ι : Type*} (w g : ι → ℝ) (i : ι) :
    weightDecayGrad 0 w g i = g i := by
  simp [weightDecayGrad_def]

/-! ### Stochastic Gradient Descent (Algorithm 1) -/

/-- Hyperparameters of Stochastic Gradient Descent with weight decay, momentum, dampening, and
Nesterov acceleration (Algorithm 1). -/
@[ext]
structure SgdHyperparameters where
  /-- Base learning rate `η`. -/
  lr : ℝ
  /-- L2 weight decay coefficient `γ`. -/
  weightDecay : ℝ
  /-- Momentum factor `μ`. -/
  momentum : ℝ
  /-- Momentum dampening coefficient `d`. -/
  dampening : ℝ
  /-- Whether Nesterov momentum acceleration is enabled. -/
  nesterov : Bool

/-- Standard admissibility conditions on SGD hyperparameters: `η > 0`, `γ ≥ 0`, `μ ∈ [0, 1)`,
and `d ∈ [0, 1)`. -/
def SgdHyperparameters.IsAdmissible (cfg : SgdHyperparameters) : Prop :=
  0 < cfg.lr ∧ 0 ≤ cfg.weightDecay ∧
    0 ≤ cfg.momentum ∧ cfg.momentum < 1 ∧ 0 ≤ cfg.dampening ∧ cfg.dampening < 1

@[simp, grind =]
theorem SgdHyperparameters.isAdmissible_iff (cfg : SgdHyperparameters) :
    cfg.IsAdmissible ↔
      0 < cfg.lr ∧ 0 ≤ cfg.weightDecay ∧
        0 ≤ cfg.momentum ∧ cfg.momentum < 1 ∧ 0 ≤ cfg.dampening ∧ cfg.dampening < 1 :=
  Iff.rfl

/-- State of the SGD optimizer over an arbitrary coordinate index type `ι`. -/
@[ext]
structure SgdIterate (ι : Type*) where
  /-- Number of completed steps `k ≥ 0`. -/
  step : ℕ
  /-- Current parameter vector `w_k : ι → ℝ`. -/
  weights : ι → ℝ
  /-- Momentum buffer `v_{k-1} : ι → ℝ` (initialized to `0` at `step = 0`). -/
  velocity : ι → ℝ

/-- Initial SGD state at `step = 0` with parameter vector `w₀` and zero velocity buffer. -/
def SgdIterate.init {ι : Type*} (w₀ : ι → ℝ) : SgdIterate ι :=
  ⟨0, w₀, 0⟩

/-- Definitional unfolding of `SgdIterate.init`. -/
theorem SgdIterate.init_def {ι : Type*} (w₀ : ι → ℝ) :
    SgdIterate.init w₀ = ⟨0, w₀, 0⟩ := rfl

@[simp, grind =] theorem SgdIterate.init_step {ι : Type*} (w₀ : ι → ℝ) :
    (SgdIterate.init w₀).step = 0 := rfl
@[simp, grind =] theorem SgdIterate.init_weights {ι : Type*} (w₀ : ι → ℝ) :
    (SgdIterate.init w₀).weights = w₀ := rfl
@[simp, grind =] theorem SgdIterate.init_velocity {ι : Type*} (w₀ : ι → ℝ) :
    (SgdIterate.init w₀).velocity = 0 := rfl

section SgdDefs

variable {ι : Type*}

/-- Updated momentum buffer `v_{d_k}` in Algorithm 1: on step `0` it equals `gHat`, and on
step `k > 0` it equals `μ * v_{k-1} + (1 - d) * gHat`. -/
def sgdVelocityNext (cfg : SgdHyperparameters) (step : ℕ) (v gHat : ι → ℝ) (i : ι) : ℝ :=
  if step = 0 then gHat i else cfg.momentum * v i + (1 - cfg.dampening) * gHat i

/-- Definitional unfolding of `sgdVelocityNext`. -/
theorem sgdVelocityNext_def (cfg : SgdHyperparameters) (step : ℕ) (v gHat : ι → ℝ) (i : ι) :
    sgdVelocityNext cfg step v gHat i =
      if step = 0 then gHat i else cfg.momentum * v i + (1 - cfg.dampening) * gHat i := rfl

@[simp, grind =]
theorem sgdVelocityNext_zero (cfg : SgdHyperparameters) (v gHat : ι → ℝ) (i : ι) :
    sgdVelocityNext cfg 0 v gHat i = gHat i := rfl

@[simp, grind =]
theorem sgdVelocityNext_succ (cfg : SgdHyperparameters) (k : ℕ) (v gHat : ι → ℝ) (i : ι) :
    sgdVelocityNext cfg (k + 1) v gHat i =
      cfg.momentum * v i + (1 - cfg.dampening) * gHat i := rfl

/-- Search direction `Δ_SGD(w_k, ∇, γ, μ, d, nesterov)` returned by Algorithm 1 (Eq. (9)). -/
noncomputable def sgdDirection (cfg : SgdHyperparameters) (step : ℕ) (v w g : ι → ℝ) (i : ι) : ℝ :=
  let gHat := weightDecayGrad cfg.weightDecay w g
  if cfg.momentum = 0 then
    gHat i
  else
    let vNext := sgdVelocityNext cfg step v gHat i
    if cfg.nesterov then gHat i + cfg.momentum * vNext else vNext

/-- Definitional unfolding of `sgdDirection`. -/
theorem sgdDirection_def (cfg : SgdHyperparameters) (step : ℕ) (v w g : ι → ℝ) (i : ι) :
    sgdDirection cfg step v w g i =
      let gHat := weightDecayGrad cfg.weightDecay w g
      if cfg.momentum = 0 then
        gHat i
      else
        let vNext := sgdVelocityNext cfg step v gHat i
        if cfg.nesterov then gHat i + cfg.momentum * vNext else vNext := rfl

@[simp, grind =]
theorem sgdDirection_momentum_zero (cfg : SgdHyperparameters) (hμ : cfg.momentum = 0)
    (step : ℕ) (v w g : ι → ℝ) (i : ι) :
    sgdDirection cfg step v w g i = weightDecayGrad cfg.weightDecay w g i := by
  simp [sgdDirection_def, hμ]

theorem sgdDirection_plain_sgd (cfg : SgdHyperparameters) (hμ : cfg.momentum = 0)
    (hγ : cfg.weightDecay = 0) (step : ℕ) (v w g : ι → ℝ) (i : ι) :
    sgdDirection cfg step v w g i = g i := by
  simp [hμ, hγ]

/-- Classical momentum direction (Eq. (5)): when `μ ≠ 0`, `d = 0`, and
`nesterov = false`, on step `k + 1` the SGD direction equals `μ * v + ∇̂(w)`. -/
theorem sgdDirection_classical_momentum (cfg : SgdHyperparameters) (hμ : cfg.momentum ≠ 0)
    (hd : cfg.dampening = 0) (hn : cfg.nesterov = false)
    (k : ℕ) (v w g : ι → ℝ) (i : ι) :
    sgdDirection cfg (k + 1) v w g i =
      cfg.momentum * v i + weightDecayGrad cfg.weightDecay w g i := by
  simp [sgdDirection_def, hμ, hd, hn]

/-- Dampened momentum direction (Eq. (7)): when `μ ≠ 0` and
`nesterov = false`, on step `k + 1` the SGD direction equals `μ * v + (1 - d) * ∇̂(w)`. -/
theorem sgdDirection_dampened_momentum (cfg : SgdHyperparameters) (hμ : cfg.momentum ≠ 0)
    (hn : cfg.nesterov = false) (k : ℕ) (v w g : ι → ℝ) (i : ι) :
    sgdDirection cfg (k + 1) v w g i =
      cfg.momentum * v i + (1 - cfg.dampening) * weightDecayGrad cfg.weightDecay w g i := by
  simp [sgdDirection_def, hμ, hn]

/-- Nesterov momentum direction (Eq. (9)): when `μ ≠ 0` and
`nesterov = true`, the SGD direction equals `∇̂(w) + μ * v_{d_k}`. -/
theorem sgdDirection_nesterov (cfg : SgdHyperparameters) (hμ : cfg.momentum ≠ 0)
    (hn : cfg.nesterov = true) (step : ℕ) (v w g : ι → ℝ) (i : ι) :
    sgdDirection cfg step v w g i =
      weightDecayGrad cfg.weightDecay w g i +
        cfg.momentum * sgdVelocityNext cfg step v (weightDecayGrad cfg.weightDecay w g) i := by
  simp [sgdDirection_def, hμ, hn]

/-- Single SGD state transition (Algorithm 1). -/
noncomputable def sgdStep (cfg : SgdHyperparameters) (st : SgdIterate ι) (g : ι → ℝ) :
    SgdIterate ι :=
  let gHat := weightDecayGrad cfg.weightDecay st.weights g
  { step := st.step + 1
    weights := fun i ↦ st.weights i - cfg.lr * sgdDirection cfg st.step st.velocity st.weights g i
    velocity := fun i ↦
      if cfg.momentum = 0 then 0 else sgdVelocityNext cfg st.step st.velocity gHat i }

/-- Definitional unfolding of `sgdStep`. -/
theorem sgdStep_def (cfg : SgdHyperparameters) (st : SgdIterate ι) (g : ι → ℝ) :
    sgdStep cfg st g =
      { step := st.step + 1
        weights := fun i ↦
          st.weights i - cfg.lr * sgdDirection cfg st.step st.velocity st.weights g i
        velocity := fun i ↦
          if cfg.momentum = 0 then 0
          else sgdVelocityNext cfg st.step st.velocity
            (weightDecayGrad cfg.weightDecay st.weights g) i } := rfl

@[simp, grind =]
theorem sgdStep_step (cfg : SgdHyperparameters) (st : SgdIterate ι) (g : ι → ℝ) :
    (sgdStep cfg st g).step = st.step + 1 := rfl

@[simp, grind =]
theorem sgdStep_weights (cfg : SgdHyperparameters) (st : SgdIterate ι) (g : ι → ℝ) (i : ι) :
    (sgdStep cfg st g).weights i =
      st.weights i - cfg.lr * sgdDirection cfg st.step st.velocity st.weights g i := rfl

@[simp, grind =]
theorem sgdStep_velocity (cfg : SgdHyperparameters) (st : SgdIterate ι) (g : ι → ℝ) (i : ι) :
    (sgdStep cfg st g).velocity i =
      if cfg.momentum = 0 then 0
      else sgdVelocityNext cfg st.step st.velocity
        (weightDecayGrad cfg.weightDecay st.weights g) i := rfl

/-- Weight-decayed SGD step without momentum (Eq. (4)): `w_{k+1} = w_k - η · ∇̂(w_k)`. -/
theorem sgdStep_weights_momentum_zero (cfg : SgdHyperparameters) (hμ : cfg.momentum = 0)
    (st : SgdIterate ι) (g : ι → ℝ) (i : ι) :
    (sgdStep cfg st g).weights i =
      st.weights i - cfg.lr * weightDecayGrad cfg.weightDecay st.weights g i := by
  simp [hμ]

/-- Plain SGD step (Eq. (2)): `w_{k+1} = w_k - η · ∇(w_k)`. -/
theorem sgdStep_weights_plain_sgd (cfg : SgdHyperparameters) (hμ : cfg.momentum = 0)
    (hγ : cfg.weightDecay = 0) (st : SgdIterate ι) (g : ι → ℝ) (i : ι) :
    (sgdStep cfg st g).weights i = st.weights i - cfg.lr * g i := by
  simp [hμ, hγ]

/-- `k`-step SGD rollout under a batch gradient sequence `grad : ℕ → (ι → ℝ) → (ι → ℝ)`. -/
noncomputable def sgdRollout (cfg : SgdHyperparameters) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) :
    ℕ → SgdIterate ι → SgdIterate ι
  | 0, st => st
  | k + 1, st =>
    let s := sgdRollout cfg grad k st
    sgdStep cfg s (grad s.step s.weights)

@[simp, grind =]
theorem sgdRollout_zero (cfg : SgdHyperparameters) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (st : SgdIterate ι) :
    sgdRollout cfg grad 0 st = st := rfl

@[simp, grind =]
theorem sgdRollout_succ (cfg : SgdHyperparameters) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (k : ℕ) (st : SgdIterate ι) :
    sgdRollout cfg grad (k + 1) st =
      sgdStep cfg (sgdRollout cfg grad k st)
        (grad (sgdRollout cfg grad k st).step (sgdRollout cfg grad k st).weights) := rfl

@[simp, grind =]
theorem sgdRollout_step (cfg : SgdHyperparameters) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (k : ℕ) (st : SgdIterate ι) :
    (sgdRollout cfg grad k st).step = st.step + k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]; omega

end SgdDefs

/-! ### ADAM / AMSGrad Component (Algorithm 2) -/

/-- Hyperparameters of the ADAM / AMSGrad component in Algorithm 2. -/
@[ext]
structure PaperAdamHyperparameters where
  /-- Base learning rate `η`. -/
  lr : ℝ
  /-- L2 weight decay coefficient `γ`. -/
  weightDecay : ℝ
  /-- Exponential decay rate `β₁` for the first moment estimate. -/
  beta1 : ℝ
  /-- Exponential decay rate `β₂` for the second moment estimate. -/
  beta2 : ℝ
  /-- Denominator stabilization constant `ε`. -/
  eps : ℝ
  /-- Whether AMSGrad (`v̂_k = max(v̂_{k-1}, v_k^a)`) is enabled. -/
  amsgrad : Bool

/-- Admissibility condition for ADAM hyperparameters: `η > 0`, `γ ≥ 0`, `β₁, β₂ ∈ [0, 1)`,
and `ε > 0`. -/
def PaperAdamHyperparameters.IsAdmissible (cfg : PaperAdamHyperparameters) : Prop :=
  0 < cfg.lr ∧ 0 ≤ cfg.weightDecay ∧
    0 ≤ cfg.beta1 ∧ cfg.beta1 < 1 ∧ 0 ≤ cfg.beta2 ∧ cfg.beta2 < 1 ∧ 0 < cfg.eps

@[simp, grind =]
theorem PaperAdamHyperparameters.isAdmissible_iff (cfg : PaperAdamHyperparameters) :
    cfg.IsAdmissible ↔
      0 < cfg.lr ∧ 0 ≤ cfg.weightDecay ∧
        0 ≤ cfg.beta1 ∧ cfg.beta1 < 1 ∧ 0 ≤ cfg.beta2 ∧ cfg.beta2 < 1 ∧ 0 < cfg.eps :=
  Iff.rfl

/-- Projection to the canonical `Optimization.AdamParams` carrier from
`PaperLib.Optimization.FirstOrder.Adam`. -/
def PaperAdamHyperparameters.toAdamParams (cfg : PaperAdamHyperparameters) :
    Optimization.AdamParams where
  lr := cfg.lr
  beta1 := cfg.beta1
  beta2 := cfg.beta2
  eps := cfg.eps

/-- Definitional unfolding of `PaperAdamHyperparameters.toAdamParams`. -/
theorem PaperAdamHyperparameters.toAdamParams_def (cfg : PaperAdamHyperparameters) :
    cfg.toAdamParams = ⟨cfg.lr, cfg.beta1, cfg.beta2, cfg.eps⟩ := rfl

/-- Admissibility of `PaperAdamHyperparameters` implies
`PaperLib.Optimization.AdamParams.IsAdmissible` for its projection `toAdamParams`. -/
theorem PaperAdamHyperparameters.IsAdmissible.toAdamParams {cfg : PaperAdamHyperparameters}
    (h : cfg.IsAdmissible) : cfg.toAdamParams.IsAdmissible :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- State of the paper's ADAM / AMSGrad optimizer over an arbitrary coordinate index type `ι`. -/
@[ext]
structure PaperAdamIterate (ι : Type*) where
  /-- Number of completed steps `k ≥ 0`. -/
  step : ℕ
  /-- Current parameter vector `w_k : ι → ℝ`. -/
  weights : ι → ℝ
  /-- First moment accumulator `m_k : ι → ℝ` (initialized to `0`). -/
  firstMoment : ι → ℝ
  /-- Second moment accumulator `v_k^a : ι → ℝ` (initialized to `0`). -/
  secondMoment : ι → ℝ
  /-- Running maximum second moment `v̂_k : ι → ℝ` for AMSGrad (initialized to `0`). -/
  maxSecondMoment : ι → ℝ

/-- Initial ADAM state at `step = 0` with parameter vector `w₀` and zero moment accumulators. -/
def PaperAdamIterate.init {ι : Type*} (w₀ : ι → ℝ) : PaperAdamIterate ι :=
  ⟨0, w₀, 0, 0, 0⟩

/-- Definitional unfolding of `PaperAdamIterate.init`. -/
theorem PaperAdamIterate.init_def {ι : Type*} (w₀ : ι → ℝ) :
    PaperAdamIterate.init w₀ = ⟨0, w₀, 0, 0, 0⟩ := rfl

@[simp, grind =] theorem PaperAdamIterate.init_step {ι : Type*} (w₀ : ι → ℝ) :
    (PaperAdamIterate.init w₀).step = 0 := rfl
@[simp, grind =] theorem PaperAdamIterate.init_weights {ι : Type*} (w₀ : ι → ℝ) :
    (PaperAdamIterate.init w₀).weights = w₀ := rfl
@[simp, grind =] theorem PaperAdamIterate.init_firstMoment {ι : Type*} (w₀ : ι → ℝ) :
    (PaperAdamIterate.init w₀).firstMoment = 0 := rfl
@[simp, grind =] theorem PaperAdamIterate.init_secondMoment {ι : Type*} (w₀ : ι → ℝ) :
    (PaperAdamIterate.init w₀).secondMoment = 0 := rfl
@[simp, grind =] theorem PaperAdamIterate.init_maxSecondMoment {ι : Type*} (w₀ : ι → ℝ) :
    (PaperAdamIterate.init w₀).maxSecondMoment = 0 := rfl

section AdamDefs

variable {ι : Type*}

/-- Scaled ADAM learning rate `η_a = η / (1 - β₁)` (Eq. (17), Algorithm 2). -/
noncomputable def paperAdamLearningRate (cfg : PaperAdamHyperparameters) : ℝ :=
  cfg.lr / (1 - cfg.beta1)

/-- Definitional unfolding of `paperAdamLearningRate`. -/
theorem paperAdamLearningRate_def (cfg : PaperAdamHyperparameters) :
    paperAdamLearningRate cfg = cfg.lr / (1 - cfg.beta1) := rfl

/-- Updated first moment `m_k = β₁ · m_{k-1} + (1 - β₁) · ∇̂(w_k)` (Eq. (11)). -/
def paperAdamFirstMomentNext (cfg : PaperAdamHyperparameters) (st : PaperAdamIterate ι)
    (g : ι → ℝ) (i : ι) : ℝ :=
  cfg.beta1 * st.firstMoment i + (1 - cfg.beta1) * weightDecayGrad cfg.weightDecay st.weights g i

/-- Definitional unfolding of `paperAdamFirstMomentNext`. -/
theorem paperAdamFirstMomentNext_def (cfg : PaperAdamHyperparameters) (st : PaperAdamIterate ι)
    (g : ι → ℝ) (i : ι) :
    paperAdamFirstMomentNext cfg st g i =
      cfg.beta1 * st.firstMoment i +
        (1 - cfg.beta1) * weightDecayGrad cfg.weightDecay st.weights g i := rfl

/-- Updated second moment `v_k^a = β₂ · v_{k-1}^a + (1 - β₂) · ∇̂(w_k)²` (Eq. (12)). -/
def paperAdamSecondMomentNext (cfg : PaperAdamHyperparameters) (st : PaperAdamIterate ι)
    (g : ι → ℝ) (i : ι) : ℝ :=
  cfg.beta2 * st.secondMoment i +
    (1 - cfg.beta2) * (weightDecayGrad cfg.weightDecay st.weights g i) ^ 2

/-- Definitional unfolding of `paperAdamSecondMomentNext`. -/
theorem paperAdamSecondMomentNext_def (cfg : PaperAdamHyperparameters) (st : PaperAdamIterate ι)
    (g : ι → ℝ) (i : ι) :
    paperAdamSecondMomentNext cfg st g i =
      cfg.beta2 * st.secondMoment i +
        (1 - cfg.beta2) * (weightDecayGrad cfg.weightDecay st.weights g i) ^ 2 := rfl

/-- Effective second moment `v̂_k`: `max(v̂_{k-1}, v_k^a)` when `amsgrad = true`, and `v_k^a` when
`amsgrad = false`. -/
def paperAdamMaxSecondMomentNext (cfg : PaperAdamHyperparameters) (st : PaperAdamIterate ι)
    (g : ι → ℝ) (i : ι) : ℝ :=
  let vNext := paperAdamSecondMomentNext cfg st g i
  if cfg.amsgrad then max (st.maxSecondMoment i) vNext else vNext

/-- Definitional unfolding of `paperAdamMaxSecondMomentNext`. -/
theorem paperAdamMaxSecondMomentNext_def (cfg : PaperAdamHyperparameters) (st : PaperAdamIterate ι)
    (g : ι → ℝ) (i : ι) :
    paperAdamMaxSecondMomentNext cfg st g i =
      let vNext := paperAdamSecondMomentNext cfg st g i
      if cfg.amsgrad then max (st.maxSecondMoment i) vNext else vNext := rfl

/-- Nonnegativity preservation for `paperAdamSecondMomentNext` when `β₂ ∈ [0, 1]`. -/
theorem paperAdamSecondMomentNext_nonneg {i : ι} (cfg : PaperAdamHyperparameters)
    (hβ2_nonneg : 0 ≤ cfg.beta2) (hβ2_le : cfg.beta2 ≤ 1)
    (st : PaperAdamIterate ι) (hv : 0 ≤ st.secondMoment i) (g : ι → ℝ) :
    0 ≤ paperAdamSecondMomentNext cfg st g i := by
  rw [paperAdamSecondMomentNext_def]
  have h1 : 0 ≤ 1 - cfg.beta2 := sub_nonneg.mpr hβ2_le
  positivity

/-- Nonnegativity preservation for `paperAdamMaxSecondMomentNext` when `β₂ ∈ [0, 1]`. -/
theorem paperAdamMaxSecondMomentNext_nonneg {i : ι} (cfg : PaperAdamHyperparameters)
    (hβ2_nonneg : 0 ≤ cfg.beta2) (hβ2_le : cfg.beta2 ≤ 1)
    (st : PaperAdamIterate ι) (hv : 0 ≤ st.secondMoment i)
    (hmax : 0 ≤ st.maxSecondMoment i) (g : ι → ℝ) :
    0 ≤ paperAdamMaxSecondMomentNext cfg st g i := by
  have hv_next := paperAdamSecondMomentNext_nonneg cfg hβ2_nonneg hβ2_le st hv g
  rw [paperAdamMaxSecondMomentNext_def]
  split_ifs
  · exact le_max_of_le_left hmax
  · exact hv_next

/-- Strict positivity of the ADAM direction denominator `√v̂_k + ε` whenever `ε > 0`. -/
theorem paperAdamDenom_pos (cfg : PaperAdamHyperparameters) (hε : 0 < cfg.eps)
    (st : PaperAdamIterate ι) (g : ι → ℝ) (i : ι) :
    0 < Real.sqrt (paperAdamMaxSecondMomentNext cfg st g i) + cfg.eps := by
  have hsq : 0 ≤ Real.sqrt (paperAdamMaxSecondMomentNext cfg st g i) := Real.sqrt_nonneg _
  linarith

/-- ADAM search direction `d_k = (√(1 - β₂) · m_k) / (√v̂_k + ε)` (Eq. (16)). -/
noncomputable def paperAdamDirection (cfg : PaperAdamHyperparameters) (st : PaperAdamIterate ι)
    (g : ι → ℝ) (i : ι) : ℝ :=
  (Real.sqrt (1 - cfg.beta2) * paperAdamFirstMomentNext cfg st g i) /
    (Real.sqrt (paperAdamMaxSecondMomentNext cfg st g i) + cfg.eps)

/-- Definitional unfolding of `paperAdamDirection`. -/
theorem paperAdamDirection_def (cfg : PaperAdamHyperparameters) (st : PaperAdamIterate ι)
    (g : ι → ℝ) (i : ι) :
    paperAdamDirection cfg st g i =
      (Real.sqrt (1 - cfg.beta2) * paperAdamFirstMomentNext cfg st g i) /
        (Real.sqrt (paperAdamMaxSecondMomentNext cfg st g i) + cfg.eps) := rfl

/-- Single ADAM / AMSGrad state transition (Eq. (18), Algorithm 2). -/
noncomputable def paperAdamStep (cfg : PaperAdamHyperparameters) (st : PaperAdamIterate ι)
    (g : ι → ℝ) : PaperAdamIterate ι :=
  { step := st.step + 1
    weights := fun i ↦ st.weights i - paperAdamLearningRate cfg * paperAdamDirection cfg st g i
    firstMoment := paperAdamFirstMomentNext cfg st g
    secondMoment := paperAdamSecondMomentNext cfg st g
    maxSecondMoment := paperAdamMaxSecondMomentNext cfg st g }

/-- Definitional unfolding of `paperAdamStep`. -/
theorem paperAdamStep_def (cfg : PaperAdamHyperparameters) (st : PaperAdamIterate ι)
    (g : ι → ℝ) :
    paperAdamStep cfg st g =
      { step := st.step + 1
        weights := fun i ↦ st.weights i - paperAdamLearningRate cfg * paperAdamDirection cfg st g i
        firstMoment := paperAdamFirstMomentNext cfg st g
        secondMoment := paperAdamSecondMomentNext cfg st g
        maxSecondMoment := paperAdamMaxSecondMomentNext cfg st g } := rfl

@[simp, grind =]
theorem paperAdamStep_step (cfg : PaperAdamHyperparameters) (st : PaperAdamIterate ι)
    (g : ι → ℝ) :
    (paperAdamStep cfg st g).step = st.step + 1 := rfl

@[simp, grind =]
theorem paperAdamStep_weights (cfg : PaperAdamHyperparameters) (st : PaperAdamIterate ι)
    (g : ι → ℝ) (i : ι) :
    (paperAdamStep cfg st g).weights i =
      st.weights i - paperAdamLearningRate cfg * paperAdamDirection cfg st g i := rfl

@[simp, grind =]
theorem paperAdamStep_firstMoment (cfg : PaperAdamHyperparameters) (st : PaperAdamIterate ι)
    (g : ι → ℝ) (i : ι) :
    (paperAdamStep cfg st g).firstMoment i = paperAdamFirstMomentNext cfg st g i := rfl

@[simp, grind =]
theorem paperAdamStep_secondMoment (cfg : PaperAdamHyperparameters) (st : PaperAdamIterate ι)
    (g : ι → ℝ) (i : ι) :
    (paperAdamStep cfg st g).secondMoment i = paperAdamSecondMomentNext cfg st g i := rfl

@[simp, grind =]
theorem paperAdamStep_maxSecondMoment (cfg : PaperAdamHyperparameters) (st : PaperAdamIterate ι)
    (g : ι → ℝ) (i : ι) :
    (paperAdamStep cfg st g).maxSecondMoment i = paperAdamMaxSecondMomentNext cfg st g i := rfl

/-- Standard non-AMSGrad ADAM weight update (Eq. (13), lines 320–330): when `amsgrad = false`,
`w_{k+1} = w_k - η · (√(1 - β₂) / (1 - β₁)) · (m_k / (√v_k^a + ε))`. -/
theorem paperAdamStep_weights_non_amsgrad (cfg : PaperAdamHyperparameters)
    (hams : cfg.amsgrad = false) (st : PaperAdamIterate ι) (g : ι → ℝ) (i : ι) :
    (paperAdamStep cfg st g).weights i =
      st.weights i -
        cfg.lr * (Real.sqrt (1 - cfg.beta2) / (1 - cfg.beta1)) *
          (paperAdamFirstMomentNext cfg st g i /
            (Real.sqrt (paperAdamSecondMomentNext cfg st g i) + cfg.eps)) := by
  simp only [paperAdamStep_weights, paperAdamLearningRate_def, paperAdamDirection_def,
    paperAdamMaxSecondMomentNext_def, hams, Bool.false_eq_true, ↓reduceIte]
  ring

/-- AMSGrad weight update (Eq. (15), lines 345–356): when `amsgrad = true`,
`w_{k+1} = w_k - η · (√(1 - β₂) / (1 - β₁)) · (m_k / (√(max(v̂_{k-1}, v_k^a)) + ε))`. -/
theorem paperAdamStep_weights_amsgrad (cfg : PaperAdamHyperparameters)
    (hams : cfg.amsgrad = true) (st : PaperAdamIterate ι) (g : ι → ℝ) (i : ι) :
    (paperAdamStep cfg st g).weights i =
      st.weights i -
        cfg.lr * (Real.sqrt (1 - cfg.beta2) / (1 - cfg.beta1)) *
          (paperAdamFirstMomentNext cfg st g i /
            (Real.sqrt (max (st.maxSecondMoment i) (paperAdamSecondMomentNext cfg st g i)) +
              cfg.eps)) := by
  simp only [paperAdamStep_weights, paperAdamLearningRate_def, paperAdamDirection_def,
    paperAdamMaxSecondMomentNext_def, hams, ↓reduceIte]
  ring

/-- At initialization `PaperAdamIterate.init w₀` with zero weight decay (`γ = 0`) and
`amsgrad = false`, the first step of `paperAdamStep` matches the canonical
`Optimization.adamStep` from `PaperLib.Optimization.FirstOrder.Adam` with rescaled
`ε / √(1 - β₂)`. -/
theorem paperAdamStep_init_weights_eq_adamStep (cfg : PaperAdamHyperparameters)
    (hγ : cfg.weightDecay = 0) (hams : cfg.amsgrad = false)
    (hβ1 : cfg.beta1 ≠ 1) (hβ2 : cfg.beta2 < 1) (w₀ g : ι → ℝ) (i : ι) :
    (paperAdamStep cfg (PaperAdamIterate.init w₀) g).weights i =
      (Optimization.adamStep
        { lr := cfg.lr, beta1 := cfg.beta1, beta2 := cfg.beta2
          eps := cfg.eps / Real.sqrt (1 - cfg.beta2) }
        (Optimization.AdamState.init w₀) g).params i := by
  have h1 : 1 - cfg.beta1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ1)
  have h2pos : 0 < 1 - cfg.beta2 := sub_pos.mpr hβ2
  have hsqrt_pos : 0 < Real.sqrt (1 - cfg.beta2) := Real.sqrt_pos.mpr h2pos
  have hsqrt_ne : Real.sqrt (1 - cfg.beta2) ≠ 0 := ne_of_gt hsqrt_pos
  rw [Optimization.adamStep_init_params _ w₀ g i hβ1 (ne_of_lt hβ2)]
  simp only [paperAdamStep_weights, paperAdamLearningRate_def, paperAdamDirection_def,
    paperAdamFirstMomentNext_def, paperAdamMaxSecondMomentNext_def,
    paperAdamSecondMomentNext_def, PaperAdamIterate.init_weights, PaperAdamIterate.init_firstMoment,
    PaperAdamIterate.init_secondMoment, Pi.zero_apply, hγ, weightDecayGrad_zero_decay,
    hams, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
  rw [Real.sqrt_mul (le_of_lt h2pos), Real.sqrt_sq_eq_abs]
  have hdenom :
      Real.sqrt (1 - cfg.beta2) * |g i| + cfg.eps =
        Real.sqrt (1 - cfg.beta2) * (|g i| + cfg.eps / Real.sqrt (1 - cfg.beta2)) := by
    field_simp [hsqrt_ne]
  rw [hdenom]
  congr 1
  field_simp [h1, hsqrt_ne]

/-- `k`-step ADAM rollout under a batch gradient sequence `grad : ℕ → (ι → ℝ) → (ι → ℝ)`. -/
noncomputable def paperAdamRollout (cfg : PaperAdamHyperparameters)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) : ℕ → PaperAdamIterate ι → PaperAdamIterate ι
  | 0, st => st
  | k + 1, st =>
    let s := paperAdamRollout cfg grad k st
    paperAdamStep cfg s (grad s.step s.weights)

@[simp, grind =]
theorem paperAdamRollout_zero (cfg : PaperAdamHyperparameters)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (st : PaperAdamIterate ι) :
    paperAdamRollout cfg grad 0 st = st := rfl

@[simp, grind =]
theorem paperAdamRollout_succ (cfg : PaperAdamHyperparameters)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (k : ℕ) (st : PaperAdamIterate ι) :
    paperAdamRollout cfg grad (k + 1) st =
      paperAdamStep cfg (paperAdamRollout cfg grad k st)
        (grad (paperAdamRollout cfg grad k st).step (paperAdamRollout cfg grad k st).weights) :=
  rfl

@[simp, grind =]
theorem paperAdamRollout_step (cfg : PaperAdamHyperparameters)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (k : ℕ) (st : PaperAdamIterate ι) :
    (paperAdamRollout cfg grad k st).step = st.step + k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]; omega

end AdamDefs

/-! ### Mixing ADAM and SGD (MAS) Optimizer (Algorithm 3) -/

/-- Hyperparameters of the MAS (Mixing ADAM and SGD) optimizer (Algorithm 3):
shared base learning rate `η`, shared weight decay `γ`, SGD parameters `(μ, d, nesterov)`,
ADAM parameters `(β₁, β₂, ε, amsgrad)`, and mixing weights `λ_s` (`sgdWeight`) and
`λ_a` (`adamWeight`). -/
@[ext]
structure MasHyperparameters where
  /-- Shared base learning rate `η`. -/
  lr : ℝ
  /-- Shared L2 weight decay coefficient `γ`. -/
  weightDecay : ℝ
  /-- SGD momentum coefficient `μ`. -/
  momentum : ℝ
  /-- SGD momentum dampening coefficient `d`. -/
  dampening : ℝ
  /-- Whether Nesterov momentum is enabled in the SGD component. -/
  nesterov : Bool
  /-- ADAM first-moment decay rate `β₁`. -/
  beta1 : ℝ
  /-- ADAM second-moment decay rate `β₂`. -/
  beta2 : ℝ
  /-- ADAM denominator stabilization offset `ε`. -/
  eps : ℝ
  /-- Whether AMSGrad is enabled in the ADAM component. -/
  amsgrad : Bool
  /-- Scalar weight `λ_s` on the SGD contribution. -/
  sgdWeight : ℝ
  /-- Scalar weight `λ_a` on the ADAM contribution. -/
  adamWeight : ℝ

/-- Extract the SGD hyperparameters from a MAS configuration. -/
def MasHyperparameters.toSgd (cfg : MasHyperparameters) : SgdHyperparameters where
  lr := cfg.lr
  weightDecay := cfg.weightDecay
  momentum := cfg.momentum
  dampening := cfg.dampening
  nesterov := cfg.nesterov

@[simp, grind =] theorem MasHyperparameters.toSgd_lr (cfg : MasHyperparameters) :
    cfg.toSgd.lr = cfg.lr := rfl
@[simp, grind =] theorem MasHyperparameters.toSgd_weightDecay (cfg : MasHyperparameters) :
    cfg.toSgd.weightDecay = cfg.weightDecay := rfl
@[simp, grind =] theorem MasHyperparameters.toSgd_momentum (cfg : MasHyperparameters) :
    cfg.toSgd.momentum = cfg.momentum := rfl
@[simp, grind =] theorem MasHyperparameters.toSgd_dampening (cfg : MasHyperparameters) :
    cfg.toSgd.dampening = cfg.dampening := rfl
@[simp, grind =] theorem MasHyperparameters.toSgd_nesterov (cfg : MasHyperparameters) :
    cfg.toSgd.nesterov = cfg.nesterov := rfl

/-- Extract the ADAM hyperparameters from a MAS configuration. -/
def MasHyperparameters.toAdam (cfg : MasHyperparameters) : PaperAdamHyperparameters where
  lr := cfg.lr
  weightDecay := cfg.weightDecay
  beta1 := cfg.beta1
  beta2 := cfg.beta2
  eps := cfg.eps
  amsgrad := cfg.amsgrad

@[simp, grind =] theorem MasHyperparameters.toAdam_lr (cfg : MasHyperparameters) :
    cfg.toAdam.lr = cfg.lr := rfl
@[simp, grind =] theorem MasHyperparameters.toAdam_weightDecay (cfg : MasHyperparameters) :
    cfg.toAdam.weightDecay = cfg.weightDecay := rfl
@[simp, grind =] theorem MasHyperparameters.toAdam_beta1 (cfg : MasHyperparameters) :
    cfg.toAdam.beta1 = cfg.beta1 := rfl
@[simp, grind =] theorem MasHyperparameters.toAdam_beta2 (cfg : MasHyperparameters) :
    cfg.toAdam.beta2 = cfg.beta2 := rfl
@[simp, grind =] theorem MasHyperparameters.toAdam_eps (cfg : MasHyperparameters) :
    cfg.toAdam.eps = cfg.eps := rfl
@[simp, grind =] theorem MasHyperparameters.toAdam_amsgrad (cfg : MasHyperparameters) :
    cfg.toAdam.amsgrad = cfg.amsgrad := rfl

/-- Admissibility condition for MAS hyperparameters: both the SGD and ADAM components are
admissible (`η > 0`, `γ ≥ 0`, `μ, d, β₁, β₂ ∈ [0, 1)`, `ε > 0`). -/
def MasHyperparameters.IsAdmissible (cfg : MasHyperparameters) : Prop :=
  cfg.toSgd.IsAdmissible ∧ cfg.toAdam.IsAdmissible

@[simp, grind =]
theorem MasHyperparameters.isAdmissible_iff (cfg : MasHyperparameters) :
    cfg.IsAdmissible ↔ cfg.toSgd.IsAdmissible ∧ cfg.toAdam.IsAdmissible :=
  Iff.rfl

/-- State of the MAS optimizer over an arbitrary coordinate index type `ι`. -/
@[ext]
structure MasIterate (ι : Type*) where
  /-- Number of completed steps `k ≥ 0`. -/
  step : ℕ
  /-- Current parameter vector `w_k : ι → ℝ`. -/
  weights : ι → ℝ
  /-- SGD momentum accumulator `v_{k-1} : ι → ℝ`. -/
  sgdVelocity : ι → ℝ
  /-- ADAM first-moment accumulator `m_{k-1} : ι → ℝ`. -/
  adamFirstMoment : ι → ℝ
  /-- ADAM second-moment accumulator `v_{k-1}^a : ι → ℝ`. -/
  adamSecondMoment : ι → ℝ
  /-- ADAM AMSGrad running maximum `v̂_{k-1} : ι → ℝ`. -/
  adamMaxSecondMoment : ι → ℝ

/-- Initial MAS state at `step = 0` with parameter vector `w₀` and zero accumulators. -/
def MasIterate.init {ι : Type*} (w₀ : ι → ℝ) : MasIterate ι :=
  ⟨0, w₀, 0, 0, 0, 0⟩

/-- Definitional unfolding of `MasIterate.init`. -/
theorem MasIterate.init_def {ι : Type*} (w₀ : ι → ℝ) :
    MasIterate.init w₀ = ⟨0, w₀, 0, 0, 0, 0⟩ := rfl

@[simp, grind =] theorem MasIterate.init_step {ι : Type*} (w₀ : ι → ℝ) :
    (MasIterate.init w₀).step = 0 := rfl
@[simp, grind =] theorem MasIterate.init_weights {ι : Type*} (w₀ : ι → ℝ) :
    (MasIterate.init w₀).weights = w₀ := rfl
@[simp, grind =] theorem MasIterate.init_sgdVelocity {ι : Type*} (w₀ : ι → ℝ) :
    (MasIterate.init w₀).sgdVelocity = 0 := rfl
@[simp, grind =] theorem MasIterate.init_adamFirstMoment {ι : Type*} (w₀ : ι → ℝ) :
    (MasIterate.init w₀).adamFirstMoment = 0 := rfl
@[simp, grind =] theorem MasIterate.init_adamSecondMoment {ι : Type*} (w₀ : ι → ℝ) :
    (MasIterate.init w₀).adamSecondMoment = 0 := rfl
@[simp, grind =] theorem MasIterate.init_adamMaxSecondMoment {ι : Type*} (w₀ : ι → ℝ) :
    (MasIterate.init w₀).adamMaxSecondMoment = 0 := rfl

/-- Project a MAS state onto the corresponding SGD state. -/
def MasIterate.toSgd {ι : Type*} (st : MasIterate ι) : SgdIterate ι :=
  ⟨st.step, st.weights, st.sgdVelocity⟩

@[simp, grind =] theorem MasIterate.toSgd_step {ι : Type*} (st : MasIterate ι) :
    st.toSgd.step = st.step := rfl
@[simp, grind =] theorem MasIterate.toSgd_weights {ι : Type*} (st : MasIterate ι) :
    st.toSgd.weights = st.weights := rfl
@[simp, grind =] theorem MasIterate.toSgd_velocity {ι : Type*} (st : MasIterate ι) :
    st.toSgd.velocity = st.sgdVelocity := rfl

/-- Project a MAS state onto the corresponding ADAM state. -/
def MasIterate.toAdam {ι : Type*} (st : MasIterate ι) : PaperAdamIterate ι :=
  ⟨st.step, st.weights, st.adamFirstMoment, st.adamSecondMoment, st.adamMaxSecondMoment⟩

@[simp, grind =] theorem MasIterate.toAdam_step {ι : Type*} (st : MasIterate ι) :
    st.toAdam.step = st.step := rfl
@[simp, grind =] theorem MasIterate.toAdam_weights {ι : Type*} (st : MasIterate ι) :
    st.toAdam.weights = st.weights := rfl
@[simp, grind =] theorem MasIterate.toAdam_firstMoment {ι : Type*} (st : MasIterate ι) :
    st.toAdam.firstMoment = st.adamFirstMoment := rfl
@[simp, grind =] theorem MasIterate.toAdam_secondMoment {ι : Type*} (st : MasIterate ι) :
    st.toAdam.secondMoment = st.adamSecondMoment := rfl
@[simp, grind =] theorem MasIterate.toAdam_maxSecondMoment {ι : Type*} (st : MasIterate ι) :
    st.toAdam.maxSecondMoment = st.adamMaxSecondMoment := rfl

section MasDefs

variable {ι : Type*}

/-- Merged MAS learning rate `η_m = λ_s · η + λ_a · η_a` (Algorithm 3, Eq. (19)). -/
noncomputable def masLearningRate (cfg : MasHyperparameters) : ℝ :=
  cfg.sgdWeight * cfg.lr + cfg.adamWeight * paperAdamLearningRate cfg.toAdam

/-- Definitional unfolding of `masLearningRate`. -/
theorem masLearningRate_def (cfg : MasHyperparameters) :
    masLearningRate cfg =
      cfg.sgdWeight * cfg.lr + cfg.adamWeight * paperAdamLearningRate cfg.toAdam := rfl

/-- Merged MAS direction `merged_k = λ_s · v_{n_k} + λ_a · d_k` (Algorithm 3, Eq. (19)). -/
noncomputable def masMergedDirection (cfg : MasHyperparameters) (st : MasIterate ι)
    (g : ι → ℝ) (i : ι) : ℝ :=
  cfg.sgdWeight * sgdDirection cfg.toSgd st.step st.sgdVelocity st.weights g i +
    cfg.adamWeight * paperAdamDirection cfg.toAdam st.toAdam g i

/-- Definitional unfolding of `masMergedDirection`. -/
theorem masMergedDirection_def (cfg : MasHyperparameters) (st : MasIterate ι)
    (g : ι → ℝ) (i : ι) :
    masMergedDirection cfg st g i =
      cfg.sgdWeight * sgdDirection cfg.toSgd st.step st.sgdVelocity st.weights g i +
        cfg.adamWeight * paperAdamDirection cfg.toAdam st.toAdam g i := rfl

/-- Net coordinatewise displacement `η_m · merged_k` subtracted from `w_k` in a single MAS
step (Eq. (19)). -/
noncomputable def masStepIncrement (cfg : MasHyperparameters) (st : MasIterate ι)
    (g : ι → ℝ) (i : ι) : ℝ :=
  masLearningRate cfg * masMergedDirection cfg st g i

/-- Definitional unfolding of `masStepIncrement`. -/
theorem masStepIncrement_def (cfg : MasHyperparameters) (st : MasIterate ι)
    (g : ι → ℝ) (i : ι) :
    masStepIncrement cfg st g i = masLearningRate cfg * masMergedDirection cfg st g i := rfl

/-- Single MAS state transition (Algorithm 3, Eq. (19)). -/
noncomputable def masStep (cfg : MasHyperparameters) (st : MasIterate ι)
    (g : ι → ℝ) : MasIterate ι :=
  let nextSgd := sgdStep cfg.toSgd st.toSgd g
  let nextAdam := paperAdamStep cfg.toAdam st.toAdam g
  { step := st.step + 1
    weights := fun i ↦ st.weights i - masStepIncrement cfg st g i
    sgdVelocity := nextSgd.velocity
    adamFirstMoment := nextAdam.firstMoment
    adamSecondMoment := nextAdam.secondMoment
    adamMaxSecondMoment := nextAdam.maxSecondMoment }

/-- Definitional unfolding of `masStep`. -/
theorem masStep_def (cfg : MasHyperparameters) (st : MasIterate ι) (g : ι → ℝ) :
    masStep cfg st g =
      let nextSgd := sgdStep cfg.toSgd st.toSgd g
      let nextAdam := paperAdamStep cfg.toAdam st.toAdam g
      { step := st.step + 1
        weights := fun i ↦ st.weights i - masStepIncrement cfg st g i
        sgdVelocity := nextSgd.velocity
        adamFirstMoment := nextAdam.firstMoment
        adamSecondMoment := nextAdam.secondMoment
        adamMaxSecondMoment := nextAdam.maxSecondMoment } := rfl

@[simp, grind =]
theorem masStep_step (cfg : MasHyperparameters) (st : MasIterate ι) (g : ι → ℝ) :
    (masStep cfg st g).step = st.step + 1 := rfl

@[simp, grind =]
theorem masStep_weights (cfg : MasHyperparameters) (st : MasIterate ι) (g : ι → ℝ) (i : ι) :
    (masStep cfg st g).weights i = st.weights i - masStepIncrement cfg st g i := rfl

/-- Extensive-form weight update identity (Eq. (20)):
`w_{k+1} = w_k - (λ_s · η + λ_a · η / (1 - β₁)) · (λ_s · v_{n_k} + λ_a · (√(1 - β₂) · m_k) /
(√v̂_k + ε))`. -/
theorem masStep_weights_eq_extensive (cfg : MasHyperparameters) (st : MasIterate ι)
    (g : ι → ℝ) (i : ι) :
    (masStep cfg st g).weights i =
      st.weights i -
        (cfg.sgdWeight * cfg.lr + cfg.adamWeight * (cfg.lr / (1 - cfg.beta1))) *
          (cfg.sgdWeight * sgdDirection cfg.toSgd st.step st.sgdVelocity st.weights g i +
            cfg.adamWeight *
              ((Real.sqrt (1 - cfg.beta2) * paperAdamFirstMomentNext cfg.toAdam st.toAdam g i) /
                (Real.sqrt (paperAdamMaxSecondMomentNext cfg.toAdam st.toAdam g i) + cfg.eps))) :=
  by
    simp only [masStep_weights, masStepIncrement_def, masLearningRate_def, masMergedDirection_def,
      paperAdamLearningRate_def, paperAdamDirection_def, MasHyperparameters.toAdam_lr,
      MasHyperparameters.toAdam_beta1, MasHyperparameters.toAdam_beta2,
      MasHyperparameters.toAdam_eps]

/-- Pure-SGD specialization: when `λ_s = 1` and `λ_a = 0`, one MAS step produces the exact same
updated weights as one SGD step. -/
theorem masStep_weights_of_sgd_only (cfg : MasHyperparameters)
    (hs : cfg.sgdWeight = 1) (ha : cfg.adamWeight = 0)
    (st : MasIterate ι) (g : ι → ℝ) (i : ι) :
    (masStep cfg st g).weights i = (sgdStep cfg.toSgd st.toSgd g).weights i := by
  simp [masStep_weights, masStepIncrement_def, masLearningRate_def, masMergedDirection_def,
    hs, ha, MasIterate.toSgd, MasHyperparameters.toSgd]

/-- Pure-SGD state projection: when `λ_s = 1` and `λ_a = 0`, `(masStep cfg st g).toSgd` equals
`sgdStep cfg.toSgd st.toSgd g`. -/
theorem masStep_toSgd_of_sgd_only (cfg : MasHyperparameters)
    (hs : cfg.sgdWeight = 1) (ha : cfg.adamWeight = 0)
    (st : MasIterate ι) (g : ι → ℝ) :
    (masStep cfg st g).toSgd = sgdStep cfg.toSgd st.toSgd g := by
  ext i
  · rfl
  · exact masStep_weights_of_sgd_only cfg hs ha st g i
  · rfl

/-- Pure-ADAM specialization: when `λ_s = 0` and `λ_a = 1`, one MAS step produces the exact same
updated weights as one ADAM step. -/
theorem masStep_weights_of_adam_only (cfg : MasHyperparameters)
    (hs : cfg.sgdWeight = 0) (ha : cfg.adamWeight = 1)
    (st : MasIterate ι) (g : ι → ℝ) (i : ι) :
    (masStep cfg st g).weights i = (paperAdamStep cfg.toAdam st.toAdam g).weights i := by
  simp [masStep_weights, masStepIncrement_def, masLearningRate_def, masMergedDirection_def,
    hs, ha, MasIterate.toAdam]

/-- Pure-ADAM state projection: when `λ_s = 0` and `λ_a = 1`, `(masStep cfg st g).toAdam` equals
`paperAdamStep cfg.toAdam st.toAdam g`. -/
theorem masStep_toAdam_of_adam_only (cfg : MasHyperparameters)
    (hs : cfg.sgdWeight = 0) (ha : cfg.adamWeight = 1)
    (st : MasIterate ι) (g : ι → ℝ) :
    (masStep cfg st g).toAdam = paperAdamStep cfg.toAdam st.toAdam g := by
  ext i
  · rfl
  · exact masStep_weights_of_adam_only cfg hs ha st g i
  · rfl
  · rfl
  · rfl

/-- Exact bilinear decomposition of the MAS step increment into SGD, ADAM, and cross-coupling
contributions (Eq. (19)):
`η_m · (λ_s v_{n_k} + λ_a d_k) = λ_s² (η v_{n_k}) + λ_a² (η_a d_k) +
λ_s λ_a (η_a v_{n_k} + η d_k)`. -/
theorem masStepIncrement_bilinear (cfg : MasHyperparameters) (st : MasIterate ι)
    (g : ι → ℝ) (i : ι) :
    masStepIncrement cfg st g i =
      cfg.sgdWeight ^ 2 *
          (cfg.lr * sgdDirection cfg.toSgd st.step st.sgdVelocity st.weights g i) +
        cfg.adamWeight ^ 2 *
          (paperAdamLearningRate cfg.toAdam * paperAdamDirection cfg.toAdam st.toAdam g i) +
        cfg.sgdWeight * cfg.adamWeight *
          (paperAdamLearningRate cfg.toAdam *
              sgdDirection cfg.toSgd st.step st.sgdVelocity st.weights g i +
            cfg.lr * paperAdamDirection cfg.toAdam st.toAdam g i) := by
  simp only [masStepIncrement_def, masLearningRate_def, masMergedDirection_def]
  ring

/-- `k`-step MAS rollout under a batch gradient sequence `grad : ℕ → (ι → ℝ) → (ι → ℝ)`. -/
noncomputable def masRollout (cfg : MasHyperparameters) (grad : ℕ → (ι → ℝ) → (ι → ℝ)) :
    ℕ → MasIterate ι → MasIterate ι
  | 0, st => st
  | k + 1, st =>
    let s := masRollout cfg grad k st
    masStep cfg s (grad s.step s.weights)

@[simp, grind =]
theorem masRollout_zero (cfg : MasHyperparameters) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (st : MasIterate ι) :
    masRollout cfg grad 0 st = st := rfl

@[simp, grind =]
theorem masRollout_succ (cfg : MasHyperparameters) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (k : ℕ) (st : MasIterate ι) :
    masRollout cfg grad (k + 1) st =
      masStep cfg (masRollout cfg grad k st)
        (grad (masRollout cfg grad k st).step (masRollout cfg grad k st).weights) := rfl

@[simp, grind =]
theorem masRollout_step (cfg : MasHyperparameters) (grad : ℕ → (ι → ℝ) → (ι → ℝ))
    (k : ℕ) (st : MasIterate ι) :
    (masRollout cfg grad k st).step = st.step + k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]; omega

/-- Multi-step pure-SGD rollout equivalence (Tables 1–3, `λ_s = 1, λ_a = 0`): across all `k`
steps, the SGD projection of `masRollout` coincides with `sgdRollout`. -/
theorem masRollout_toSgd_of_sgd_only (cfg : MasHyperparameters)
    (hs : cfg.sgdWeight = 1) (ha : cfg.adamWeight = 0)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (k : ℕ) (st : MasIterate ι) :
    (masRollout cfg grad k st).toSgd = sgdRollout cfg.toSgd grad k st.toSgd := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [masRollout_succ, sgdRollout_succ, masStep_toSgd_of_sgd_only cfg hs ha,
      ← MasIterate.toSgd_step, ← MasIterate.toSgd_weights, ih]

/-- Multi-step pure-SGD weight trajectory identity (`λ_s = 1, λ_a = 0`). -/
theorem masRollout_weights_of_sgd_only (cfg : MasHyperparameters)
    (hs : cfg.sgdWeight = 1) (ha : cfg.adamWeight = 0)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (k : ℕ) (w₀ : ι → ℝ) :
    (masRollout cfg grad k (MasIterate.init w₀)).weights =
      (sgdRollout cfg.toSgd grad k (SgdIterate.init w₀)).weights :=
  congrArg SgdIterate.weights (masRollout_toSgd_of_sgd_only cfg hs ha grad k (MasIterate.init w₀))

/-- Multi-step pure-ADAM rollout equivalence (Tables 1–3, `λ_s = 0, λ_a = 1`): across all `k`
steps, the ADAM projection of `masRollout` coincides with `paperAdamRollout`. -/
theorem masRollout_toAdam_of_adam_only (cfg : MasHyperparameters)
    (hs : cfg.sgdWeight = 0) (ha : cfg.adamWeight = 1)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (k : ℕ) (st : MasIterate ι) :
    (masRollout cfg grad k st).toAdam = paperAdamRollout cfg.toAdam grad k st.toAdam := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [masRollout_succ, paperAdamRollout_succ, masStep_toAdam_of_adam_only cfg hs ha,
      ← MasIterate.toAdam_step, ← MasIterate.toAdam_weights, ih]

/-- Multi-step pure-ADAM weight trajectory identity (`λ_s = 0, λ_a = 1`). -/
theorem masRollout_weights_of_adam_only (cfg : MasHyperparameters)
    (hs : cfg.sgdWeight = 0) (ha : cfg.adamWeight = 1)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (k : ℕ) (w₀ : ι → ℝ) :
    (masRollout cfg grad k (MasIterate.init w₀)).weights =
      (paperAdamRollout cfg.toAdam grad k (PaperAdamIterate.init w₀)).weights :=
  congrArg PaperAdamIterate.weights
    (masRollout_toAdam_of_adam_only cfg hs ha grad k (MasIterate.init w₀))

/-- Telescoping displacement formula for `masRollout`: after `p` steps from `w₀`, the parameter
difference `w_p(i) - w₀(i)` equals minus the partial sum of the first `p` MAS increments. -/
theorem masRollout_weights_sub_init (cfg : MasHyperparameters)
    (grad : ℕ → (ι → ℝ) → (ι → ℝ)) (w₀ : ι → ℝ) (p : ℕ) (i : ι) :
    (masRollout cfg grad p (MasIterate.init w₀)).weights i - w₀ i =
      -∑ k ∈ Finset.range p,
        masStepIncrement cfg (masRollout cfg grad k (MasIterate.init w₀))
          (grad (masRollout cfg grad k (MasIterate.init w₀)).step
            (masRollout cfg grad k (MasIterate.init w₀)).weights) i := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [masRollout_succ, masStep_weights, Finset.sum_range_succ]
    linarith

/-- Euclidean-space wrapper for a single MAS step on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def masStepEuclidean {n : ℕ} (cfg : MasHyperparameters)
    (st : MasIterate (Fin n)) (g : EuclideanSpace ℝ (Fin n)) : MasIterate (Fin n) :=
  masStep cfg st (WithLp.equiv 2 (Fin n → ℝ) g)

/-- Definitional unfolding of `masStepEuclidean`. -/
theorem masStepEuclidean_def {n : ℕ} (cfg : MasHyperparameters)
    (st : MasIterate (Fin n)) (g : EuclideanSpace ℝ (Fin n)) :
    masStepEuclidean cfg st g = masStep cfg st (WithLp.equiv 2 (Fin n → ℝ) g) := rfl

end MasDefs

end Papers.arxiv_2011_08042
