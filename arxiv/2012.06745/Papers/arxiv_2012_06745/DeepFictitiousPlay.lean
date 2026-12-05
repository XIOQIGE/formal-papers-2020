module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yao Xuan, Robert Balkin, Jiequn Han, Ruimeng Hu, Hector D. Ceniceros,
"Optimal Policies for a Pandemic: A Stochastic Game Approach and a Deep Learning Algorithm",
arXiv:2012.06745 (v1), https://arxiv.org/abs/2012.06745v1. Original paper copyright (c) 2020
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2012_06745.EquilibriumHJB
public import Papers.arxiv_2012_06745.Model
public import Papers.arxiv_2012_06745.Transmission

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enhanced Deep Fictitious Play: Variational Formulation, Discretization, and Architecture

Formalizes Section 3 (, ,
, Algorithm 1 ,
`\eqref{def:varitional_problem}`, `\eqref{eq:cost_discrete}`–`\eqref{eq:discrete_y}`) and
Appendix B.1 (, Table 1 ) of
Xuan–Balkin–Han–Hu–Ceniceros (`arXiv:2012.06745v1`):

1. **Continuous-time variational problem (`\eqref{def:varitional_problem}`)**:
   `edfpContinuousPathLoss`, `edfpContinuousLoss`, nonnegativity for `\tau \ge 0`, global zero
   attainment under the Feynman–Kac relation `\eqref{eq:FK relation}`, and degeneration to
   original deep fictitious play at `\tau = 0`.
2. **Euler–Maruyama BSDE time discretization (`\eqref{eq:cost_discrete}`–`\eqref{eq:discrete_y}`)**:
   `TimePartition`, `edfpDiscreteForward`, `edfpDiscreteBackward`, `edfpDiscretePathLoss`,
   `edfpDiscreteLoss`, nonnegativity, exact zero-loss characterization for `\tau > 0`, and
   `\tau = 0` degeneration.
3. **Feedforward neural network hypothesis spaces**:
   built on canonical `NeuralNetwork.AffineLayer` / `NeuralNetwork.ANN`
   (`PaperLib.NumericalAnalysis.NeuralNetwork.Defs`), `NeuralNetwork.ANN.contDiff_realize_tanh`
   (`PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed`), and `Real.sigmoid`
   (`Mathlib.Analysis.SpecialFunctions.Sigmoid`): 3-hidden-layer `\tanh` constructor
   `edfpNetwork3`, scalar value network `seirValueNetwork`, automatic admissibility
   `seirPolicyNetwork_mem_admissibleMarkovStrategySet`, Fréchet differentiability of
   `V`-networks (`seirValueNetwork_differentiable_state`), and Table 1 hyperparameters
   `edfpCaseStudyHyperparams`.
4. **Algorithm 1 and complexity reduction**:
   `edfpStageStep`, `edfpRun`, `edfpRun_fixed_point`, and exact `\Theta(M^2) \to \Theta(M)`
   evaluation complexity and `\Theta(M) \to \mathcal{O}(1)` memory complexity theorems.

## Main declarations

- `Papers.arxiv_2012_06745.edfpContinuousPathLoss`,
  `Papers.arxiv_2012_06745.edfpContinuousLoss`,
  `Papers.arxiv_2012_06745.edfpContinuousLoss_nonneg`,
  `Papers.arxiv_2012_06745.edfpContinuousLoss_eq_zero_of_feynmanKac`,
  `Papers.arxiv_2012_06745.edfpContinuousLoss_tau_zero`.
- `Papers.arxiv_2012_06745.TimePartition`,
  `Papers.arxiv_2012_06745.edfpDiscreteForward`,
  `Papers.arxiv_2012_06745.edfpDiscreteBackward`,
  `Papers.arxiv_2012_06745.edfpDiscretePathLoss`,
  `Papers.arxiv_2012_06745.edfpDiscreteLoss`,
  `Papers.arxiv_2012_06745.edfpDiscreteLoss_nonneg`,
  `Papers.arxiv_2012_06745.edfpDiscretePathLoss_eq_zero_iff`,
  `Papers.arxiv_2012_06745.edfpDiscreteLoss_eq_zero_of_ae`,
  `Papers.arxiv_2012_06745.edfpDiscreteLoss_tau_zero`.
- `Papers.arxiv_2012_06745.packTimeState`,
  `Papers.arxiv_2012_06745.edfpNetwork3`,
  `Papers.arxiv_2012_06745.seirValueNetwork`,
  `Papers.arxiv_2012_06745.seirValueNetwork_differentiable_state`,
  `Papers.arxiv_2012_06745.seirPolicyNetwork`,
  `Papers.arxiv_2012_06745.seirPolicyNetwork_mem_Icc`,
  `Papers.arxiv_2012_06745.seirPolicyNetwork_mem_admissibleMarkovStrategySet`,
  `Papers.arxiv_2012_06745.EdfpHyperparams`,
  `Papers.arxiv_2012_06745.edfpCaseStudyHyperparams`.
- `Papers.arxiv_2012_06745.edfpStageStep`,
  `Papers.arxiv_2012_06745.edfpRun`,
  `Papers.arxiv_2012_06745.edfpRun_fixed_point`,
  `Papers.arxiv_2012_06745.two_mul_originalDfpCumulativeCalls`,
  `Papers.arxiv_2012_06745.enhancedDfpCumulativeCalls_eq`,
  `Papers.arxiv_2012_06745.enhancedDfpCumulativeCalls_lt_original`,
  `Papers.arxiv_2012_06745.enhancedDfpMemoryNetworks_lt_original`.

## Source correspondence

- `main.tex` (`arXiv:2012.06745v1`):
  - Section 3 (, lines 337–340): `originalDfpQueryCalls`,
    `originalDfpCumulativeCalls`, `enhancedDfpQueryCalls`, `enhancedDfpCumulativeCalls`,
    `originalDfpMemoryNetworks`, `enhancedDfpMemoryNetworks`,
    `two_mul_originalDfpCumulativeCalls`, `enhancedDfpCumulativeCalls_eq`,
    `enhancedDfpCumulativeCalls_lt_original`, `enhancedDfpMemoryNetworks_lt_original`.
  - Section 3.1 (, `\eqref{def:varitional_problem}`,
    `\eqref{eq:cost_discrete}`–`\eqref{eq:discrete_y}`, lines 346–374):
    `edfpContinuousPathLoss`, `edfpContinuousLoss`, `edfpContinuousLoss_eq_zero_of_feynmanKac`,
    `TimePartition`, `edfpDiscreteForward`, `edfpDiscreteBackward`, `edfpDiscretePathLoss`,
    `edfpDiscreteLoss`, `edfpDiscretePathLoss_eq_zero_iff`.
  - Section 3.2 (, Algorithm 1 ,
    lines 375–403) and Appendix B.1 (,
    Table 1 , lines 645–657): `packTimeState`, `edfpNetwork3`,
    `seirValueNetwork`, `seirValueNetwork_differentiable_state`, `seirPolicyNetwork`,
    `seirPolicyNetwork_mem_Icc`, `seirPolicyNetwork_mem_admissibleMarkovStrategySet`,
    `EdfpHyperparams`, `edfpCaseStudyHyperparams`, `edfpStageStep`, `edfpRun`,
    `edfpRun_fixed_point`.

## Formalization Notes

None (the minor notation slip in `\eqref{eq:discrete_y}`, line 368, writing `\tilde\alpha_k^{n,\pi}`
for the opponents' policy argument of `g^n` instead of `\tilde\alpha_k^{-n,\pi}` as in
`\eqref{def:PDE-FK}` line 324 and `\eqref{def:varitional_problem}` line 351, is handled cleanly by
passing the full profile `\tilde\ell_k` to `dfpFkDriver`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal

namespace Papers.arxiv_2012_06745

/-! ### 1. Continuous-Time Enhanced Deep Fictitious Play Variational Objective -/

/-- Pathwise continuous-time variational loss (`\eqref{def:varitional_problem}`, line 349) for
player `n` on sample path `\omega`, summing `|Y_T^n(\omega)|^2` and
`\tau \int_0^T (\alpha^n(s, X_s^n(\omega)) - \tilde\ell^n(s, X_s^n(\omega)))^2 ds`
for the Hamiltonian minimizer `\alpha^n = dfpOptimalLockdown`. -/
def edfpContinuousPathLoss {N : ℕ} (p : SeirParams N) (n : Fin N) (tau : ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (Y : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ)
    (gradV : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (tildeEll : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ)
    (ω : MultiWienerSpace (Fin (2 * N))) : ℝ :=
  (Y p.horizon ω) ^ 2 + tau * ∫ s in Set.Ioc 0 p.horizon,
    (dfpOptimalLockdown p n (s : ℝ) (X s ω) (fun j ↦ tildeEll j (s : ℝ) (X s ω))
        (gradV s ω) - tildeEll n (s : ℝ) (X s ω)) ^ 2 ∂nnvolume

/-- Definitional unfolding of `Papers.arxiv_2012_06745.edfpContinuousPathLoss`. -/
theorem edfpContinuousPathLoss_def {N : ℕ} (p : SeirParams N) (n : Fin N) (tau : ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (Y : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ)
    (gradV : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (tildeEll : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ)
    (ω : MultiWienerSpace (Fin (2 * N))) :
    edfpContinuousPathLoss p n tau X Y gradV tildeEll ω =
      (Y p.horizon ω) ^ 2 + tau * ∫ s in Set.Ioc 0 p.horizon,
        (dfpOptimalLockdown p n (s : ℝ) (X s ω) (fun j ↦ tildeEll j (s : ℝ) (X s ω))
            (gradV s ω) - tildeEll n (s : ℝ) (X s ω)) ^ 2 ∂nnvolume := rfl

/-- Expected continuous-time variational objective `\mathbb{E}[|Y_T^n|^2 + \tau \int_0^T \dots]`
(`\eqref{def:varitional_problem}`, line 349). -/
def edfpContinuousLoss {N : ℕ} (p : SeirParams N) (n : Fin N) (tau : ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (Y : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ)
    (gradV : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (tildeEll : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ) : ℝ :=
  ∫ ω, edfpContinuousPathLoss p n tau X Y gradV tildeEll ω ∂(multiWienerMeasure (Fin (2 * N)))

/-- Definitional unfolding of `Papers.arxiv_2012_06745.edfpContinuousLoss`. -/
theorem edfpContinuousLoss_def {N : ℕ} (p : SeirParams N) (n : Fin N) (tau : ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (Y : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ)
    (gradV : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (tildeEll : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ) :
    edfpContinuousLoss p n tau X Y gradV tildeEll =
      ∫ ω, edfpContinuousPathLoss p n tau X Y gradV tildeEll ω
        ∂(multiWienerMeasure (Fin (2 * N))) := rfl

/-- Nonnegativity of `edfpContinuousPathLoss` whenever `0 ≤ tau`. -/
theorem edfpContinuousPathLoss_nonneg {N : ℕ} (p : SeirParams N) (n : Fin N) {tau : ℝ}
    (htau : 0 ≤ tau)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (Y : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ)
    (gradV : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (tildeEll : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ)
    (ω : MultiWienerSpace (Fin (2 * N))) :
    0 ≤ edfpContinuousPathLoss p n tau X Y gradV tildeEll ω := by
  rw [edfpContinuousPathLoss_def]
  have hint : 0 ≤ ∫ s in Set.Ioc 0 p.horizon,
      (dfpOptimalLockdown p n (s : ℝ) (X s ω) (fun j ↦ tildeEll j (s : ℝ) (X s ω))
          (gradV s ω) - tildeEll n (s : ℝ) (X s ω)) ^ 2 ∂nnvolume :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  positivity

/-- Nonnegativity of the expected continuous-time variational objective `edfpContinuousLoss`
whenever `0 ≤ tau`. -/
theorem edfpContinuousLoss_nonneg {N : ℕ} (p : SeirParams N) (n : Fin N) {tau : ℝ}
    (htau : 0 ≤ tau)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (Y : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ)
    (gradV : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (tildeEll : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ) :
    0 ≤ edfpContinuousLoss p n tau X Y gradV tildeEll := by
  rw [edfpContinuousLoss_def]
  exact integral_nonneg fun ω ↦ edfpContinuousPathLoss_nonneg p n htau X Y gradV tildeEll ω

/-- **Feynman–Kac global optimality (`\eqref{eq:FK relation}`, `\eqref{def:varitional_problem}`)**:
if `Y_T^n = 0` almost surely (matching the terminal condition `V^n(T, x) = 0`) and the neural
policy proxy `\tilde\ell^n` agrees with `dfpOptimalLockdown` almost everywhere on `(0, T]`, then
`edfpContinuousLoss` attains its global lower bound `0`. -/
theorem edfpContinuousLoss_eq_zero_of_feynmanKac {N : ℕ} (p : SeirParams N) (n : Fin N) (tau : ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (Y : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ)
    (gradV : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (tildeEll : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ)
    (hYT : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))), Y p.horizon ω = 0)
    (hpol : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))), ∀ s ∈ Set.Ioc 0 p.horizon,
      tildeEll n (s : ℝ) (X s ω) =
        dfpOptimalLockdown p n (s : ℝ) (X s ω) (fun j ↦ tildeEll j (s : ℝ) (X s ω))
          (gradV s ω)) :
    edfpContinuousLoss p n tau X Y gradV tildeEll = 0 := by
  rw [edfpContinuousLoss_def]
  have hae : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))),
      edfpContinuousPathLoss p n tau X Y gradV tildeEll ω = 0 := by
    filter_upwards [hYT, hpol] with ω hY hP
    rw [edfpContinuousPathLoss_def, hY]
    have hcongr : EqOn (fun s : ℝ≥0 ↦
        (dfpOptimalLockdown p n (s : ℝ) (X s ω) (fun j ↦ tildeEll j (s : ℝ) (X s ω))
            (gradV s ω) - tildeEll n (s : ℝ) (X s ω)) ^ 2)
        (fun _ ↦ 0) (Set.Ioc 0 p.horizon) := fun s hs ↦ by
      dsimp only
      rw [hP s hs]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_zero]
    ring
  rw [integral_congr_ae hae, integral_zero]

/-- **Degeneration to original continuous DFP (`tau = 0`, line 373)**: setting `\tau = 0` reduces
`edfpContinuousLoss` to `\mathbb{E}[|Y_T^n|^2]`. -/
theorem edfpContinuousLoss_tau_zero {N : ℕ} (p : SeirParams N) (n : Fin N)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (Y : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → ℝ)
    (gradV : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (tildeEll : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ) :
    edfpContinuousLoss p n 0 X Y gradV tildeEll =
      ∫ ω, (Y p.horizon ω) ^ 2 ∂(multiWienerMeasure (Fin (2 * N))) := by
  simp only [edfpContinuousLoss_def, edfpContinuousPathLoss_def, zero_mul, add_zero]

/-! ### 2. Time-Discretized Euler–Maruyama BSDE Recursion
(`\eqref{eq:cost_discrete}`–`\eqref{eq:discrete_y}`) -/

/-- Time partition `\pi : 0 = t_0 < t_1 < \dots < t_{N_T} = T` of `[0, T]` (`line 361`). -/
structure TimePartition (T : ℝ) where
  /-- Number of subintervals `N_T`. -/
  steps : ℕ
  /-- Grid nodes `t_0, \dots, t_{N_T}`. -/
  nodes : Fin (steps + 1) → ℝ
  /-- Initial grid node `t_0 = 0`. -/
  initial_eq : nodes 0 = 0
  /-- Terminal grid node `t_{N_T} = T`. -/
  terminal_eq : nodes ⟨steps, Nat.lt_succ_self steps⟩ = T
  /-- Strict monotonicity `t_k < t_{k+1}`. -/
  strictMono : StrictMono nodes

/-- Step size `\Delta t_k = t_{k+1} - t_k` on subinterval `k : Fin \pi.steps`. -/
def TimePartition.dt {T : ℝ} (pi : TimePartition T) (k : Fin pi.steps) : ℝ :=
  pi.nodes k.succ - pi.nodes k.castSucc

/-- Positivity of every time step `\Delta t_k > 0`. -/
theorem TimePartition.dt_pos {T : ℝ} (pi : TimePartition T) (k : Fin pi.steps) :
    0 < pi.dt k :=
  sub_pos.mpr (pi.strictMono Fin.castSucc_lt_succ)

private lemma sum_fin_succ_sub (n : ℕ) (f : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (f k.succ - f k.castSucc) = f ⟨n, Nat.lt_succ_self n⟩ - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [← Fin.castSucc_succ]
    rw [ih (fun i ↦ f i.castSucc)]
    have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc = (Fin.last n).castSucc := rfl
    have hsucc : (Fin.last n).succ = (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) := rfl
    rw [hlast, hsucc, Fin.castSucc_zero]
    ring

/-- Telescoping sum of step sizes `\sum_{k=0}^{N_T - 1} \Delta t_k = T`. -/
theorem TimePartition.sum_dt_eq_horizon {T : ℝ} (pi : TimePartition T) :
    ∑ k : Fin pi.steps, pi.dt k = T := by
  unfold TimePartition.dt
  rw [sum_fin_succ_sub, pi.terminal_eq, pi.initial_eq, sub_zero]

/-- One-step Euler–Maruyama forward update `\eqref{eq:discrete_x}` for player `n`. -/
def edfpDiscreteStepX {N : ℕ} (p : SeirParams N) (n : Fin N) (dt : ℝ)
    (x : Fin (3 * N) → ℝ) (tildeEll : Fin N → ℝ) (dW : Fin (2 * N) → ℝ)
    (j : Fin (3 * N)) : ℝ :=
  x j + dfpFkDrift p n x tildeEll j * dt + ∑ m : Fin (2 * N), seirDiffusion p x j m * dW m

/-- Discrete forward Euler–Maruyama state trajectory `\{X_k^{n,\pi}\}_{k=0}^{N_T}`
(`\eqref{eq:discrete_x}`, line 367). -/
def edfpDiscreteForward {N : ℕ} (p : SeirParams N) (n : Fin N)
    (pi : TimePartition (p.horizon : ℝ)) (x0 : Fin (3 * N) → ℝ)
    (tildeEll : Fin pi.steps → Fin N → (Fin (3 * N) → ℝ) → ℝ)
    (dW : Fin pi.steps → Fin (2 * N) → ℝ) :
    Fin (pi.steps + 1) → Fin (3 * N) → ℝ :=
  Fin.induction x0 fun k xk ↦
    edfpDiscreteStepX p n (pi.dt k) xk (fun j ↦ tildeEll k j xk) (dW k)

@[simp]
theorem edfpDiscreteForward_zero {N : ℕ} (p : SeirParams N) (n : Fin N)
    (pi : TimePartition (p.horizon : ℝ)) (x0 : Fin (3 * N) → ℝ)
    (tildeEll : Fin pi.steps → Fin N → (Fin (3 * N) → ℝ) → ℝ)
    (dW : Fin pi.steps → Fin (2 * N) → ℝ) :
    edfpDiscreteForward p n pi x0 tildeEll dW 0 = x0 := by
  simp [edfpDiscreteForward]

@[simp]
theorem edfpDiscreteForward_succ {N : ℕ} (p : SeirParams N) (n : Fin N)
    (pi : TimePartition (p.horizon : ℝ)) (x0 : Fin (3 * N) → ℝ)
    (tildeEll : Fin pi.steps → Fin N → (Fin (3 * N) → ℝ) → ℝ)
    (dW : Fin pi.steps → Fin (2 * N) → ℝ) (k : Fin pi.steps) :
    edfpDiscreteForward p n pi x0 tildeEll dW k.succ =
      let xk := edfpDiscreteForward p n pi x0 tildeEll dW k.castSucc
      edfpDiscreteStepX p n (pi.dt k) xk (fun j ↦ tildeEll k j xk) (dW k) := by
  simp [edfpDiscreteForward]

/-- One-step Euler–Maruyama BSDE value update `\eqref{eq:discrete_y}` for player `n`. -/
def edfpDiscreteStepY {N : ℕ} (p : SeirParams N) (n : Fin N) (tk dt : ℝ)
    (x : Fin (3 * N) → ℝ) (y : ℝ) (z : Fin (2 * N) → ℝ)
    (tildeEll : Fin N → ℝ) (ellStar : ℝ) (dW : Fin (2 * N) → ℝ) : ℝ :=
  y - dfpFkDriver p n tk x z tildeEll ellStar * dt + ∑ m : Fin (2 * N), z m * dW m

/-- Discrete Euler–Maruyama BSDE value trajectory `\{Y_k^{n,\pi}\}_{k=0}^{N_T}`
(`\eqref{eq:discrete_y}`, line 368), driven by `Z_k^{n,\pi} = \Sigma(X_k)^T \nabla_x V(t_k, X_k)`
and optimal control `\alpha_k^{n,\pi} = dfpOptimalLockdown`. -/
def edfpDiscreteBackward {N : ℕ} (p : SeirParams N) (n : Fin N)
    (pi : TimePartition (p.horizon : ℝ)) (x0 : Fin (3 * N) → ℝ) (y0 : ℝ)
    (gradV : Fin pi.steps → (Fin (3 * N) → ℝ) → Fin (3 * N) → ℝ)
    (tildeEll : Fin pi.steps → Fin N → (Fin (3 * N) → ℝ) → ℝ)
    (dW : Fin pi.steps → Fin (2 * N) → ℝ) :
    Fin (pi.steps + 1) → ℝ :=
  Fin.induction y0 fun k yk ↦
    let xk := edfpDiscreteForward p n pi x0 tildeEll dW k.castSucc
    let gk := gradV k xk
    let lk := fun j ↦ tildeEll k j xk
    let zk := seirDiffusionTransposeMul p xk gk
    let aStar := dfpOptimalLockdown p n (pi.nodes k.castSucc) xk lk gk
    edfpDiscreteStepY p n (pi.nodes k.castSucc) (pi.dt k) xk yk zk lk aStar (dW k)

@[simp]
theorem edfpDiscreteBackward_zero {N : ℕ} (p : SeirParams N) (n : Fin N)
    (pi : TimePartition (p.horizon : ℝ)) (x0 : Fin (3 * N) → ℝ) (y0 : ℝ)
    (gradV : Fin pi.steps → (Fin (3 * N) → ℝ) → Fin (3 * N) → ℝ)
    (tildeEll : Fin pi.steps → Fin N → (Fin (3 * N) → ℝ) → ℝ)
    (dW : Fin pi.steps → Fin (2 * N) → ℝ) :
    edfpDiscreteBackward p n pi x0 y0 gradV tildeEll dW 0 = y0 := by
  simp [edfpDiscreteBackward]

/-- Pathwise time-discretized variational loss (`\eqref{eq:cost_discrete}`, line 364) for player
`n` along Brownian increments `dW`, summing squared policy-approximation residuals weighted by
`\tau \Delta t_k` onto `|Y_{N_T}^{n,\pi}|^2`. -/
def edfpDiscretePathLoss {N : ℕ} (p : SeirParams N) (n : Fin N) (tau : ℝ)
    (pi : TimePartition (p.horizon : ℝ)) (x0 : Fin (3 * N) → ℝ) (y0 : ℝ)
    (gradV : Fin pi.steps → (Fin (3 * N) → ℝ) → Fin (3 * N) → ℝ)
    (tildeEll : Fin pi.steps → Fin N → (Fin (3 * N) → ℝ) → ℝ)
    (dW : Fin pi.steps → Fin (2 * N) → ℝ) : ℝ :=
  let X := edfpDiscreteForward p n pi x0 tildeEll dW
  let Y := edfpDiscreteBackward p n pi x0 y0 gradV tildeEll dW
  (Y ⟨pi.steps, Nat.lt_succ_self pi.steps⟩) ^ 2 +
    tau * ∑ k : Fin pi.steps,
      let xk := X k.castSucc
      (dfpOptimalLockdown p n (pi.nodes k.castSucc) xk (fun j ↦ tildeEll k j xk) (gradV k xk) -
        tildeEll k n xk) ^ 2 * pi.dt k

/-- Expected discrete variational loss `\mathcal{L}^{n,\pi}` (`\eqref{eq:cost_discrete}`, line 364)
evaluated using Brownian increments `\Delta W_k = W_{t_{k+1}} - W_{t_k}` on
`MultiWienerSpace (Fin (2 * N))`. -/
def edfpDiscreteLoss {N : ℕ} (p : SeirParams N) (n : Fin N) (tau : ℝ)
    (pi : TimePartition (p.horizon : ℝ)) (hnonneg : ∀ i, 0 ≤ pi.nodes i)
    (x0 : Fin (3 * N) → ℝ) (y0 : ℝ)
    (gradV : Fin pi.steps → (Fin (3 * N) → ℝ) → Fin (3 * N) → ℝ)
    (tildeEll : Fin pi.steps → Fin N → (Fin (3 * N) → ℝ) → ℝ) : ℝ :=
  ∫ ω, edfpDiscretePathLoss p n tau pi x0 y0 gradV tildeEll
    (fun k m ↦ multiWienerCoord m ⟨pi.nodes k.succ, hnonneg k.succ⟩ ω -
      multiWienerCoord m ⟨pi.nodes k.castSucc, hnonneg k.castSucc⟩ ω)
    ∂(multiWienerMeasure (Fin (2 * N)))

/-- Nonnegativity of `edfpDiscretePathLoss` whenever `0 ≤ tau`. -/
theorem edfpDiscretePathLoss_nonneg {N : ℕ} (p : SeirParams N) (n : Fin N) {tau : ℝ}
    (htau : 0 ≤ tau) (pi : TimePartition (p.horizon : ℝ)) (x0 : Fin (3 * N) → ℝ) (y0 : ℝ)
    (gradV : Fin pi.steps → (Fin (3 * N) → ℝ) → Fin (3 * N) → ℝ)
    (tildeEll : Fin pi.steps → Fin N → (Fin (3 * N) → ℝ) → ℝ)
    (dW : Fin pi.steps → Fin (2 * N) → ℝ) :
    0 ≤ edfpDiscretePathLoss p n tau pi x0 y0 gradV tildeEll dW := by
  dsimp only [edfpDiscretePathLoss]
  have hsum : 0 ≤ ∑ k : Fin pi.steps,
      (dfpOptimalLockdown p n (pi.nodes k.castSucc)
          (edfpDiscreteForward p n pi x0 tildeEll dW k.castSucc)
          (fun j ↦ tildeEll k j (edfpDiscreteForward p n pi x0 tildeEll dW k.castSucc))
          (gradV k (edfpDiscreteForward p n pi x0 tildeEll dW k.castSucc)) -
        tildeEll k n (edfpDiscreteForward p n pi x0 tildeEll dW k.castSucc)) ^ 2 * pi.dt k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (pi.dt_pos k).le
  positivity

/-- Nonnegativity of `edfpDiscreteLoss` whenever `0 ≤ tau`. -/
theorem edfpDiscreteLoss_nonneg {N : ℕ} (p : SeirParams N) (n : Fin N) {tau : ℝ}
    (htau : 0 ≤ tau) (pi : TimePartition (p.horizon : ℝ)) (hnonneg : ∀ i, 0 ≤ pi.nodes i)
    (x0 : Fin (3 * N) → ℝ) (y0 : ℝ)
    (gradV : Fin pi.steps → (Fin (3 * N) → ℝ) → Fin (3 * N) → ℝ)
    (tildeEll : Fin pi.steps → Fin N → (Fin (3 * N) → ℝ) → ℝ) :
    0 ≤ edfpDiscreteLoss p n tau pi hnonneg x0 y0 gradV tildeEll := by
  unfold edfpDiscreteLoss
  exact integral_nonneg fun _ ↦ edfpDiscretePathLoss_nonneg p n htau pi x0 y0 gradV tildeEll _

/-- **Exact zero-loss characterization for `edfpDiscretePathLoss`**: when `0 < tau`, the discrete
pathwise loss vanishes if and only if the terminal value residual `Y_{N_T}^{n,\pi}` vanishes and
the policy proxy `\tilde\ell_k^n(X_k^{n,\pi})` equals `dfpOptimalLockdown` at every time step
`k : Fin pi.steps`. -/
theorem edfpDiscretePathLoss_eq_zero_iff {N : ℕ} (p : SeirParams N) (n : Fin N) {tau : ℝ}
    (htau : 0 < tau) (pi : TimePartition (p.horizon : ℝ)) (x0 : Fin (3 * N) → ℝ) (y0 : ℝ)
    (gradV : Fin pi.steps → (Fin (3 * N) → ℝ) → Fin (3 * N) → ℝ)
    (tildeEll : Fin pi.steps → Fin N → (Fin (3 * N) → ℝ) → ℝ)
    (dW : Fin pi.steps → Fin (2 * N) → ℝ) :
    edfpDiscretePathLoss p n tau pi x0 y0 gradV tildeEll dW = 0 ↔
      edfpDiscreteBackward p n pi x0 y0 gradV tildeEll dW
        ⟨pi.steps, Nat.lt_succ_self pi.steps⟩ = 0 ∧
      ∀ k : Fin pi.steps,
        let xk := edfpDiscreteForward p n pi x0 tildeEll dW k.castSucc
        tildeEll k n xk =
          dfpOptimalLockdown p n (pi.nodes k.castSucc) xk (fun j ↦ tildeEll k j xk)
            (gradV k xk) := by
  dsimp only [edfpDiscretePathLoss]
  set Yend := edfpDiscreteBackward p n pi x0 y0 gradV tildeEll dW
    ⟨pi.steps, Nat.lt_succ_self pi.steps⟩
  set S := ∑ k : Fin pi.steps,
    (dfpOptimalLockdown p n (pi.nodes k.castSucc)
        (edfpDiscreteForward p n pi x0 tildeEll dW k.castSucc)
        (fun j ↦ tildeEll k j (edfpDiscreteForward p n pi x0 tildeEll dW k.castSucc))
        (gradV k (edfpDiscreteForward p n pi x0 tildeEll dW k.castSucc)) -
      tildeEll k n (edfpDiscreteForward p n pi x0 tildeEll dW k.castSucc)) ^ 2 * pi.dt k
  have hS_nn : 0 ≤ S :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (pi.dt_pos k).le
  constructor
  · intro hzero
    have hYsq : Yend ^ 2 = 0 := by nlinarith [sq_nonneg Yend]
    have htauS : tau * S = 0 := by linarith
    have hS0 : S = 0 := (mul_eq_zero.mp htauS).resolve_left htau.ne'
    refine ⟨sq_eq_zero_iff.mp hYsq, fun k ↦ ?_⟩
    have hk := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ ↦ mul_nonneg (sq_nonneg _) (pi.dt_pos j).le)).mp hS0 k (Finset.mem_univ k)
    have hsq : (dfpOptimalLockdown p n (pi.nodes k.castSucc)
        (edfpDiscreteForward p n pi x0 tildeEll dW k.castSucc)
        (fun j ↦ tildeEll k j (edfpDiscreteForward p n pi x0 tildeEll dW k.castSucc))
        (gradV k (edfpDiscreteForward p n pi x0 tildeEll dW k.castSucc)) -
      tildeEll k n (edfpDiscreteForward p n pi x0 tildeEll dW k.castSucc)) ^ 2 = 0 :=
      (mul_eq_zero.mp hk).resolve_right (pi.dt_pos k).ne'
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
  · rintro ⟨hY, hall⟩
    have hS0 : S = 0 := Finset.sum_eq_zero fun k _ ↦ by
      have hk := hall k; rw [hk]; ring
    rw [hY, hS0]; ring

/-- Almost-sure zero discrete loss: if `Y_{N_T}^{n,\pi} = 0` a.s. and `\tilde\ell_k^n(X_k^{n,\pi})`
matches `dfpOptimalLockdown` a.s. at every time step `k`, then `edfpDiscreteLoss = 0`. -/
theorem edfpDiscreteLoss_eq_zero_of_ae {N : ℕ} (p : SeirParams N) (n : Fin N) (tau : ℝ)
    (pi : TimePartition (p.horizon : ℝ)) (hnonneg : ∀ i, 0 ≤ pi.nodes i)
    (x0 : Fin (3 * N) → ℝ) (y0 : ℝ)
    (gradV : Fin pi.steps → (Fin (3 * N) → ℝ) → Fin (3 * N) → ℝ)
    (tildeEll : Fin pi.steps → Fin N → (Fin (3 * N) → ℝ) → ℝ)
    (hY : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))),
      edfpDiscreteBackward p n pi x0 y0 gradV tildeEll
        (fun k m ↦ multiWienerCoord m ⟨pi.nodes k.succ, hnonneg k.succ⟩ ω -
          multiWienerCoord m ⟨pi.nodes k.castSucc, hnonneg k.castSucc⟩ ω)
        ⟨pi.steps, Nat.lt_succ_self pi.steps⟩ = 0)
    (hpol : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))), ∀ k : Fin pi.steps,
      let dW := fun k m ↦ multiWienerCoord m ⟨pi.nodes k.succ, hnonneg k.succ⟩ ω -
        multiWienerCoord m ⟨pi.nodes k.castSucc, hnonneg k.castSucc⟩ ω
      let xk := edfpDiscreteForward p n pi x0 tildeEll dW k.castSucc
      tildeEll k n xk =
        dfpOptimalLockdown p n (pi.nodes k.castSucc) xk (fun j ↦ tildeEll k j xk) (gradV k xk)) :
    edfpDiscreteLoss p n tau pi hnonneg x0 y0 gradV tildeEll = 0 := by
  unfold edfpDiscreteLoss
  have hae : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))),
      edfpDiscretePathLoss p n tau pi x0 y0 gradV tildeEll
        (fun k m ↦ multiWienerCoord m ⟨pi.nodes k.succ, hnonneg k.succ⟩ ω -
          multiWienerCoord m ⟨pi.nodes k.castSucc, hnonneg k.castSucc⟩ ω) = 0 := by
    filter_upwards [hY, hpol] with ω hYω hPω
    dsimp only [edfpDiscretePathLoss]
    have hS0 : ∑ k : Fin pi.steps,
        (dfpOptimalLockdown p n (pi.nodes k.castSucc)
            (edfpDiscreteForward p n pi x0 tildeEll
              (fun k m ↦ multiWienerCoord m ⟨pi.nodes k.succ, hnonneg k.succ⟩ ω -
                multiWienerCoord m ⟨pi.nodes k.castSucc, hnonneg k.castSucc⟩ ω) k.castSucc)
            (fun j ↦ tildeEll k j (edfpDiscreteForward p n pi x0 tildeEll
              (fun k m ↦ multiWienerCoord m ⟨pi.nodes k.succ, hnonneg k.succ⟩ ω -
                multiWienerCoord m ⟨pi.nodes k.castSucc, hnonneg k.castSucc⟩ ω) k.castSucc))
            (gradV k (edfpDiscreteForward p n pi x0 tildeEll
              (fun k m ↦ multiWienerCoord m ⟨pi.nodes k.succ, hnonneg k.succ⟩ ω -
                multiWienerCoord m ⟨pi.nodes k.castSucc, hnonneg k.castSucc⟩ ω) k.castSucc)) -
          tildeEll k n (edfpDiscreteForward p n pi x0 tildeEll
            (fun k m ↦ multiWienerCoord m ⟨pi.nodes k.succ, hnonneg k.succ⟩ ω -
              multiWienerCoord m ⟨pi.nodes k.castSucc, hnonneg k.castSucc⟩ ω) k.castSucc)) ^ 2 *
          pi.dt k = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hPω k]; ring
    rw [hYω, hS0]; ring
  rw [integral_congr_ae hae, integral_zero]

/-- **Degeneration to original discrete DFP (`tau = 0`, line 373)**: setting `\tau = 0` reduces
`edfpDiscreteLoss` to `\mathbb{E}[|Y_{N_T}^{n,\pi}|^2]`. -/
theorem edfpDiscreteLoss_tau_zero {N : ℕ} (p : SeirParams N) (n : Fin N)
    (pi : TimePartition (p.horizon : ℝ)) (hnonneg : ∀ i, 0 ≤ pi.nodes i)
    (x0 : Fin (3 * N) → ℝ) (y0 : ℝ)
    (gradV : Fin pi.steps → (Fin (3 * N) → ℝ) → Fin (3 * N) → ℝ)
    (tildeEll : Fin pi.steps → Fin N → (Fin (3 * N) → ℝ) → ℝ) :
    edfpDiscreteLoss p n 0 pi hnonneg x0 y0 gradV tildeEll =
      ∫ ω, (edfpDiscreteBackward p n pi x0 y0 gradV tildeEll
        (fun k m ↦ multiWienerCoord m ⟨pi.nodes k.succ, hnonneg k.succ⟩ ω -
          multiWienerCoord m ⟨pi.nodes k.castSucc, hnonneg k.castSucc⟩ ω)
        ⟨pi.steps, Nat.lt_succ_self pi.steps⟩) ^ 2 ∂(multiWienerMeasure (Fin (2 * N))) := by
  dsimp only [edfpDiscreteLoss, edfpDiscretePathLoss]
  ring_nf

/-! ### 3. Feedforward Neural Network Architecture and Hyperparameters -/

/-- Packs `(t, x) \in \mathbb{R} \times \mathbb{R}^{3N}` into a single input vector in
`\mathbb{R}^{3N + 1}` for neural network evaluation. -/
def packTimeState {N : ℕ} (t : ℝ) (x : Fin (3 * N) → ℝ) (i : Fin (3 * N + 1)) : ℝ :=
  Fin.cases t x i

/-- Definitional unfolding of `Papers.arxiv_2012_06745.packTimeState`. -/
theorem packTimeState_def {N : ℕ} (t : ℝ) (x : Fin (3 * N) → ℝ) :
    packTimeState t x = fun i ↦ Fin.cases t x i := rfl

@[simp, grind =]
theorem packTimeState_zero {N : ℕ} (t : ℝ) (x : Fin (3 * N) → ℝ) :
    packTimeState t x 0 = t := rfl

@[simp, grind =]
theorem packTimeState_succ {N : ℕ} (t : ℝ) (x : Fin (3 * N) → ℝ) (j : Fin (3 * N)) :
    packTimeState t x j.succ = x j := rfl

/-- Assembles four compatible `NeuralNetwork.AffineLayer`s (`(3 * N + 1) \to width`,
`width \to width`, `width \to width`, `width \to 1`) into a canonical 3-hidden-layer
`NeuralNetwork.ANN` ( line 379,
 line 646). -/
def edfpNetwork3 {N width : ℕ}
    (L1 : NeuralNetwork.AffineLayer (3 * N + 1) width)
    (L2 : NeuralNetwork.AffineLayer width width)
    (L3 : NeuralNetwork.AffineLayer width width)
    (LOut : NeuralNetwork.AffineLayer width 1) : NeuralNetwork.ANN where
  inDim := 3 * N + 1
  outDim := 1
  chain := .cons L1 (.cons L2 (.cons L3 (.single LOut)))

@[simp, grind =]
theorem edfpNetwork3_inDim {N width : ℕ}
    (L1 : NeuralNetwork.AffineLayer (3 * N + 1) width)
    (L2 : NeuralNetwork.AffineLayer width width)
    (L3 : NeuralNetwork.AffineLayer width width)
    (LOut : NeuralNetwork.AffineLayer width 1) :
    (edfpNetwork3 L1 L2 L3 LOut).inDim = 3 * N + 1 := rfl

@[simp, grind =]
theorem edfpNetwork3_outDim {N width : ℕ}
    (L1 : NeuralNetwork.AffineLayer (3 * N + 1) width)
    (L2 : NeuralNetwork.AffineLayer width width)
    (L3 : NeuralNetwork.AffineLayer width width)
    (LOut : NeuralNetwork.AffineLayer width 1) :
    (edfpNetwork3 L1 L2 L3 LOut).outDim = 1 := rfl

@[simp, grind =]
theorem edfpNetwork3_hiddenLength {N width : ℕ}
    (L1 : NeuralNetwork.AffineLayer (3 * N + 1) width)
    (L2 : NeuralNetwork.AffineLayer width width)
    (L3 : NeuralNetwork.AffineLayer width width)
    (LOut : NeuralNetwork.AffineLayer width 1) :
    (edfpNetwork3 L1 L2 L3 LOut).hiddenLength = 3 := rfl

@[simp, grind =]
theorem edfpNetwork3_hiddenDim {N width : ℕ}
    (L1 : NeuralNetwork.AffineLayer (3 * N + 1) width)
    (L2 : NeuralNetwork.AffineLayer width width)
    (L3 : NeuralNetwork.AffineLayer width width)
    (LOut : NeuralNetwork.AffineLayer width 1) :
    (edfpNetwork3 L1 L2 L3 LOut).hiddenDim = [width, width, width] := rfl

/-- Explicit three-hidden-layer `\tanh` forward pass of `edfpNetwork3`. -/
theorem edfpNetwork3_realize_tanh {N width : ℕ}
    (L1 : NeuralNetwork.AffineLayer (3 * N + 1) width)
    (L2 : NeuralNetwork.AffineLayer width width)
    (L3 : NeuralNetwork.AffineLayer width width)
    (LOut : NeuralNetwork.AffineLayer width 1)
    (z : Fin (3 * N + 1) → ℝ) :
    (edfpNetwork3 L1 L2 L3 LOut).realize Real.tanh z =
      LOut.eval (NeuralNetwork.multidimAct Real.tanh
        (L3.eval (NeuralNetwork.multidimAct Real.tanh
          (L2.eval (NeuralNetwork.multidimAct Real.tanh (L1.eval z)))))) := rfl

/-- Scalar `V`-network realization `V^n(t, x) = \mathrm{NN}(t, x)_0` with linear output layer
and `Real.tanh` hidden activations ( line 378,
 line 646). -/
def seirValueNetwork {N : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 3 * N + 1) (hout : Φ.outDim = 1) (t : ℝ) (x : Fin (3 * N) → ℝ) : ℝ :=
  Φ.realizeAt Real.tanh hin hout (packTimeState t x) 0

/-- Definitional unfolding of `Papers.arxiv_2012_06745.seirValueNetwork`. -/
theorem seirValueNetwork_def {N : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 3 * N + 1) (hout : Φ.outDim = 1) :
    seirValueNetwork Φ hin hout = fun t x ↦
      Φ.realizeAt Real.tanh hin hout (packTimeState t x) 0 := rfl

@[simp, grind =]
theorem seirValueNetwork_apply {N : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 3 * N + 1) (hout : Φ.outDim = 1) (t : ℝ) (x : Fin (3 * N) → ℝ) :
    seirValueNetwork Φ hin hout t x =
      Φ.realizeAt Real.tanh hin hout (packTimeState t x) 0 := rfl

/-- Everywhere Fréchet differentiability of any `Real.tanh`-activated `NeuralNetwork.ANN`
realization `Φ.realizeAt Real.tanh hin hout`. -/
theorem ann_differentiable_realizeAt_tanh (Φ : NeuralNetwork.ANN)
    {m n : ℕ} (hin : Φ.inDim = m) (hout : Φ.outDim = n) :
    Differentiable ℝ (Φ.realizeAt Real.tanh hin hout) :=
  (Φ.contDiff_realizeAt (k := 1) NeuralNetwork.contDiff_tanh hin hout).differentiable one_ne_zero

/-- **Smoothness of `V`-networks ( line 378)**: for every
`Real.tanh`-activated value network `Φ` and every time `t`,
`x \mapsto seirValueNetwork Φ hin hout t x` is everywhere Fréchet differentiable on
`\mathbb{R}^{3N}`, so the BSDE control proxy `Z^n(t, x) = \Sigma(x)^T \nabla_x V^n(t, x)` is
everywhere well-defined. -/
theorem seirValueNetwork_differentiable_state {N : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 3 * N + 1) (hout : Φ.outDim = 1) (t : ℝ) :
    Differentiable ℝ (fun x : Fin (3 * N) → ℝ ↦ seirValueNetwork Φ hin hout t x) := by
  have hpack : Differentiable ℝ (fun x : Fin (3 * N) → ℝ ↦ packTimeState t x) := by
    refine differentiable_pi.mpr fun i ↦ ?_
    refine Fin.cases ?_ ?_ i
    · exact differentiable_const t
    · intro j
      exact differentiable_apply j
  exact (differentiable_apply (0 : Fin 1)).comp
    ((ann_differentiable_realizeAt_tanh Φ hin hout).comp hpack)

/-- Markovian lockdown-only strategy
`\alpha^n(t, x) = (\rho_s(\widetilde{\mathrm{NN}}(t, x)_0), 0)` induced by a scalar
`Real.tanh`-activated policy network `Φ : NeuralNetwork.ANN` with logistic output activation
`Real.sigmoid` ( line 646). -/
def seirPolicyNetwork {N : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 3 * N + 1) (hout : Φ.outDim = 1) : MarkovStrategy N :=
  fun t x ↦ (Real.sigmoid (Φ.realizeAt Real.tanh hin hout (packTimeState t x) 0), 0)

/-- Definitional unfolding of `Papers.arxiv_2012_06745.seirPolicyNetwork`. -/
theorem seirPolicyNetwork_def {N : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 3 * N + 1) (hout : Φ.outDim = 1) :
    seirPolicyNetwork Φ hin hout = fun t x ↦
      (Real.sigmoid (Φ.realizeAt Real.tanh hin hout (packTimeState t x) 0), 0) := rfl

@[simp, grind =]
theorem seirPolicyNetwork_apply {N : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 3 * N + 1) (hout : Φ.outDim = 1) (t : ℝ) (x : Fin (3 * N) → ℝ) :
    seirPolicyNetwork Φ hin hout t x =
      (Real.sigmoid (Φ.realizeAt Real.tanh hin hout (packTimeState t x) 0), 0) := rfl

/-- **Action-space bounds for neural-network policies**: for every `NeuralNetwork.ANN`,
`seirPolicyNetwork Φ hin hout` takes values in `[0, 1] \times [0, 1]` everywhere on
`\mathbb{R} \times \mathbb{R}^{3N}`. -/
theorem seirPolicyNetwork_mem_Icc {N : ℕ} (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 3 * N + 1) (hout : Φ.outDim = 1) (t : ℝ) (x : Fin (3 * N) → ℝ) :
    (seirPolicyNetwork Φ hin hout t x).1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (seirPolicyNetwork Φ hin hout t x).2 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨⟨(Real.sigmoid_pos _).le, Real.sigmoid_le_one _⟩, ⟨le_rfl, zero_le_one⟩⟩

private lemma continuous_uncurry_packTimeState (N : ℕ) :
    Continuous (Function.uncurry (@packTimeState N)) := by
  refine continuous_pi fun i ↦ ?_
  refine Fin.cases ?_ ?_ i
  · exact continuous_fst
  · intro j
    exact (continuous_apply j).comp continuous_snd

/-- **Automatic admissibility of neural-network policies**: for any parameters `p` and any
`NeuralNetwork.ANN` with input dimension `3 * N + 1` and output dimension `1`,
`seirPolicyNetwork Φ hin hout` belongs to `admissibleMarkovStrategySet p`. -/
theorem seirPolicyNetwork_mem_admissibleMarkovStrategySet {N : ℕ} (p : SeirParams N)
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 3 * N + 1) (hout : Φ.outDim = 1) :
    seirPolicyNetwork Φ hin hout ∈ admissibleMarkovStrategySet p := by
  rw [mem_admissibleMarkovStrategySet_iff]
  refine ⟨?_, fun t _ x ↦ seirPolicyNetwork_mem_Icc Φ hin hout t x⟩
  have hnet : Continuous (fun z : ℝ × (Fin (3 * N) → ℝ) ↦
      Φ.realizeAt Real.tanh hin hout (Function.uncurry packTimeState z) 0) :=
    (continuous_apply (0 : Fin 1)).comp
      ((Φ.continuous_realizeAt (NeuralNetwork.contDiff_tanh (k := 0)).continuous hin hout).comp
        (continuous_uncurry_packTimeState N))
  exact (hnet.sigmoid.prodMk continuous_const).measurable

/-- Hyperparameter configuration for Enhanced Deep Fictitious Play (`Table 1`,
, line 653). -/
structure EdfpHyperparams where
  /-- Hidden layer width (40 neurons per hidden layer). -/
  hiddenWidth : ℕ
  /-- Number of hidden layers (3 hidden layers). -/
  numHiddenLayers : ℕ
  /-- SGD learning rate `lr`. -/
  learningRate : ℝ
  /-- Total number of fictitious play stages `M`. -/
  stages : ℕ
  /-- Number of SGD steps per player per stage `N_{\mathrm{SGD\_per\_stage}}`. -/
  sgdPerStage : ℕ
  /-- Mini-batch size `N_{\mathrm{batch}}` per SGD update. -/
  batchSize : ℕ
  /-- Number of time discretization subintervals `N_T`. -/
  timeSteps : ℕ
  /-- Policy-approximation penalty weight `\tau`. -/
  tau : ℝ

/-- Exact NY-NJ-PA case-study hyperparameter table (`Table 1`, ,
lines 646–656): 3 hidden layers of width 40, `lr = 5e-4`, `M = 250`, `N_{\mathrm{SGD}} = 100`,
`N_{\mathrm{batch}} = 256`, `N_T = 40`, and `\tau = 10^{-3} / 180`. -/
def edfpCaseStudyHyperparams : EdfpHyperparams where
  hiddenWidth := 40
  numHiddenLayers := 3
  learningRate := 5e-4
  stages := 250
  sgdPerStage := 100
  batchSize := 256
  timeSteps := 40
  tau := 1e-3 / 180

/-- Positivity of the case-study hyperparameters (`lr > 0`, `M > 0`, `N_T > 0`, `\tau > 0`). -/
theorem edfpCaseStudyHyperparams_pos :
    0 < edfpCaseStudyHyperparams.learningRate ∧
    0 < edfpCaseStudyHyperparams.stages ∧
    0 < edfpCaseStudyHyperparams.sgdPerStage ∧
    0 < edfpCaseStudyHyperparams.batchSize ∧
    0 < edfpCaseStudyHyperparams.timeSteps ∧
    0 < edfpCaseStudyHyperparams.tau := by
  dsimp only [edfpCaseStudyHyperparams]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 4. Algorithm 1 and Complexity Reduction (`lines 337–340`) -/

/-- One parallel fictitious-play stage update of Algorithm 1 (,
lines 389–400): given each player's previous stage state `(V^{n, m-1}, \tilde\alpha^{n, m-1})`,
every player `n : Fin N` updates its `(V^n, \tilde\alpha^n)` pair in parallel using the previous
stage policies `\tilde\alpha^{m-1}`. -/
def edfpStageStep {N : ℕ} {ValNet PolNet : Type*}
    (updatePlayer : Fin N → ValNet → (Fin N → PolNet) → ValNet × PolNet)
    (state : Fin N → ValNet × PolNet) : Fin N → ValNet × PolNet :=
  fun n ↦ updatePlayer n (state n).1 (fun j ↦ (state j).2)

/-- `M`-stage iteration of Algorithm 1 (, lines 389–401), returning the
final policy profile `\tilde\alpha^M = (\tilde\alpha^{1,M}, \dots, \tilde\alpha^{N,M})`. -/
def edfpRun {N : ℕ} {ValNet PolNet : Type*}
    (updatePlayer : Fin N → ValNet → (Fin N → PolNet) → ValNet × PolNet)
    (init : Fin N → ValNet × PolNet) (M : ℕ) : Fin N → PolNet :=
  fun n ↦ ((edfpStageStep updatePlayer)^[M] init n).2

/-- **Fixed-point invariance of Algorithm 1**: if a value-policy profile `star` is invariant under
each player's decoupled best-response update, then `edfpRun` returns `star`'s policies after any
number of stages `M`. -/
theorem edfpRun_fixed_point {N : ℕ} {ValNet PolNet : Type*}
    (updatePlayer : Fin N → ValNet → (Fin N → PolNet) → ValNet × PolNet)
    (star : Fin N → ValNet × PolNet)
    (hfix : ∀ n : Fin N, updatePlayer n (star n).1 (fun j ↦ (star j).2) = star n) (M : ℕ) :
    edfpRun updatePlayer star M = fun n ↦ (star n).2 := by
  have hstep : edfpStageStep updatePlayer star = star := funext hfix
  ext n
  simp only [edfpRun, Function.iterate_fixed hstep]

/-- Number of sequential stage evaluations needed per query at stage `m` in original DFP without
policy networks (`line 338`: evaluating stages `m, m-1, \dots, 0`). -/
def originalDfpQueryCalls (m : ℕ) : ℕ := m + 1

/-- Cumulative stage evaluations across stages `0, 1, \dots, M` in original DFP (`line 338`:
`\mathcal{O}(M^2)` time complexity). -/
def originalDfpCumulativeCalls (M : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (M + 1), originalDfpQueryCalls m

/-- Number of stage evaluations needed per query at stage `m` in Enhanced DFP (`line 340`: single
forward pass through the current policy network). -/
def enhancedDfpQueryCalls : ℕ := 1

/-- Cumulative stage evaluations across stages `0, 1, \dots, M` in Enhanced DFP (`line 340`:
`\mathcal{O}(M)` time complexity). -/
def enhancedDfpCumulativeCalls (M : ℕ) : ℕ :=
  ∑ _m ∈ Finset.range (M + 1), enhancedDfpQueryCalls

/-- Number of neural networks stored up to stage `M` in original DFP without policy networks
(`line 338`: `(M + 1) N = \mathcal{O}(M)` networks). -/
def originalDfpMemoryNetworks (N M : ℕ) : ℕ := (M + 1) * N

/-- Number of neural networks stored in Enhanced DFP (`line 379`: `2N = \mathcal{O}(1)` networks
independent of stage `M`). -/
def enhancedDfpMemoryNetworks (N : ℕ) : ℕ := 2 * N

/-- **Quadratic cumulative evaluation formula for original DFP (`line 338`)**:
`2 * originalDfpCumulativeCalls M = (M + 1) * (M + 2)`. -/
theorem two_mul_originalDfpCumulativeCalls (M : ℕ) :
    2 * originalDfpCumulativeCalls M = (M + 1) * (M + 2) := by
  induction M with
  | zero => simp [originalDfpCumulativeCalls, originalDfpQueryCalls]
  | succ M ih =>
    unfold originalDfpCumulativeCalls at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih]
    unfold originalDfpQueryCalls
    ring

/-- **Linear cumulative evaluation formula for Enhanced DFP (`line 340`)**:
`enhancedDfpCumulativeCalls M = M + 1`. -/
theorem enhancedDfpCumulativeCalls_eq (M : ℕ) :
    enhancedDfpCumulativeCalls M = M + 1 := by
  simp [enhancedDfpCumulativeCalls, enhancedDfpQueryCalls]

/-- **Strict evaluation-complexity reduction (`\Theta(M^2)` vs `\Theta(M)`)**: for every `M \ge 1`,
Enhanced DFP requires strictly fewer cumulative stage evaluations than original DFP. -/
theorem enhancedDfpCumulativeCalls_lt_original {M : ℕ} (hM : 1 ≤ M) :
    enhancedDfpCumulativeCalls M < originalDfpCumulativeCalls M := by
  have h1 := two_mul_originalDfpCumulativeCalls M
  have h2 := enhancedDfpCumulativeCalls_eq M
  nlinarith

/-- **Constant vs linear memory complexity (`\mathcal{O}(1)` vs `\Theta(M)`)**: for every
`N \ge 1` and `M \ge 2`, Enhanced DFP stores strictly fewer neural networks (`2N`) than original
DFP (`(M + 1) N`). -/
theorem enhancedDfpMemoryNetworks_lt_original {N M : ℕ} (hN : 1 ≤ N) (hM : 2 ≤ M) :
    enhancedDfpMemoryNetworks N < originalDfpMemoryNetworks N M := by
  unfold enhancedDfpMemoryNetworks originalDfpMemoryNetworks
  nlinarith

end Papers.arxiv_2012_06745

end
end
