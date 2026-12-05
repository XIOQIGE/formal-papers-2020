module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad M. Baharloo, Jalal Arabneydi, Amir
   G. Aghdam, "MinMax Mean-Field Team Approach for a Leader-Follower Network: A Saddle-Point
   Strategy", arXiv:2012.02838, https://arxiv.org/abs/2012.02838. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.Star.Real

/-!
# Leader-Follower MinMax Mean-Field Team Definitions and Riccati Operators

Core definitions for the discrete-time finite-horizon soft-constrained MinMax mean-field team
problem of Baharloo, Arabneydi, and Aghdam (`arXiv:2012.02838`):

- **System & cost parameters (`LeaderFollowerParams`)**: time-varying dynamics matrices
  $(A^0_t, B^0_t, S^0_t, A_t, B_t, S_t, E_t)$ and quadratic cost weights
  $(Q_t, Q^0_t, R_t, R^0_t, F_t, P_t, H_t)$ across stages $t \in \{0, \dots, T - 1\}$
  (representing $t \in \mathbb{N}_T = \{1, \dots, T\}$ in the paper), together with symmetry
  (`IsSymmetricParams`), convexity/concavity (`AssumpConvexity`, Assumption 1), and the
  $2 \times 2$ augmented block matrices $(\bar{A}_t, \bar{B}_t, \bar{Q}_t, \bar{R}_t)$.
- **Mean-field & deviation projections**: follower empirical average
  $\bar{v} = \frac{1}{n} \sum_{i=1}^n v^i$ (`meanField`) and individual deviation
  $\breve{v}^i = v^i - \bar{v}$ (`deviation`).
- **Information structures & closed-loop dynamics**: Mean-Field Sharing (`MFSStrategy`),
  Intermittent Mean-Field Sharing (`IMFSObservation`, `IMFSStrategy`), closed-loop state
  trajectories (`coupledTrajectory`, `mfsClosedLoopTrajectory`), and the soft-constrained
  MinMax pathwise cost functional (`pathwiseCost`).
- **Backward game Riccati equations & saddle-point policies**: backward Riccati recursions
  $(\breve{\Delta}_t, \breve{M}_t, \bar{\Delta}_t, \bar{M}_t)$, feedback gains
  $(\breve{L}_t, \bar{L}_t)$, optimal MFS saddle-point strategy (`optimalMFSStrategy`),
  worst-case disturbance law (`worstCaseDisturbance`), IMFS mean-field estimator
  (`imfsMeanEstimate`), and approximate IMFS strategy (`imfsApproxStrategy`).

## Main declarations

- `LeaderFollowerParams`, `IsSymmetricParams`, `AssumpConvexity`.
- `LeaderFollowerParams.augA`, `LeaderFollowerParams.augB`, `LeaderFollowerParams.augQ`,
  `LeaderFollowerParams.augR`.
- `meanField`, `deviation`, `MFSStrategy`, `IMFSObservation`, `IMFSStrategy`, `DisturbancePolicy`.
- `coupledTrajectory`, `mfsClosedLoopTrajectory`, `pathwiseCost`.
- `LeaderFollowerParams.devDelta`, `LeaderFollowerParams.devRiccati`,
  `LeaderFollowerParams.augDelta`, `LeaderFollowerParams.augRiccati`,
  `LeaderFollowerParams.devGain`, `LeaderFollowerParams.augGain`,
  `LeaderFollowerParams.optimalMFSStrategy`, `LeaderFollowerParams.worstCaseDisturbance`,
  `LeaderFollowerParams.imfsMeanEstimate`, `LeaderFollowerParams.imfsApproxStrategy`,
  `LeaderFollowerParams.optimalValue`.

## Source correspondence

Compiled source `final_conf.tex` (`arXiv:2012.02838`):
- Section II: dynamics Equations (1)–(2), MFS/IMFS information structures (lines 134–147), cost
  Equation (3), Problem 1, Problem 2.
- Section III: augmented matrices (lines 205–214), Assumption 1, deviation variables Equation (4),
  backward Riccati equations Equation (5), optimal strategies Equations (6)–(7), IMFS estimator
  (line 283) and approximate strategy Equation (8).
- Appendix A: worst-case disturbances Equations (14)–(15).

Note: `devRiccati`, `augRiccati`, `devGain`, and `augGain` use the exact formulas derived in
Appendix A (repairing the swapped $A_t / A_t^\intercal$ placement in Equation (5) and the
omitted $R_t^{-1} B_t^\intercal$ and $\bar{R}_t^{-1} \bar{B}_t^\intercal$ factors on line 257).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2012_02838

/-! ### Section 1: Mean-field average and individual deviation operators -/

section MeanFieldOperators

variable {n d : ℕ}

/-- Empirical average (mean-field) $\bar{v} = \frac{1}{n} \sum_{i=1}^n v^i \in \mathbb{R}^d$
of $n$ follower vectors. -/
noncomputable def meanField (v : Fin n → Fin d → ℝ) : Fin d → ℝ :=
  fun k ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, v i k

/-- Definitional formula for `meanField`. -/
theorem meanField_def (v : Fin n → Fin d → ℝ) :
    meanField v = fun k ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, v i k := rfl

/-- Coordinatewise evaluation of `meanField`. -/
@[simp, grind =]
lemma meanField_apply (v : Fin n → Fin d → ℝ) (k : Fin d) :
    meanField v k = (n : ℝ)⁻¹ * ∑ i : Fin n, v i k := rfl

/-- Individual follower deviation $\breve{v}^i = v^i - \bar{v} \in \mathbb{R}^d$. -/
noncomputable def deviation (v : Fin n → Fin d → ℝ) (i : Fin n) : Fin d → ℝ :=
  v i - meanField v

/-- Definitional formula for `deviation`. -/
theorem deviation_def (v : Fin n → Fin d → ℝ) (i : Fin n) :
    deviation v i = v i - meanField v := rfl

/-- Coordinatewise evaluation of `deviation`. -/
@[simp, grind =]
lemma deviation_apply (v : Fin n → Fin d → ℝ) (i : Fin n) (k : Fin d) :
    deviation v i k = v i k - meanField v k := rfl

/-- The deviations $\breve{v}^i$ have zero empirical average when $n \ne 0$. -/
@[simp]
theorem meanField_deviation [NeZero n] (v : Fin n → Fin d → ℝ) :
    meanField (deviation v) = 0 := by
  ext k
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [meanField_apply, deviation_apply, Pi.zero_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn]
  ring

/-- The sum of all follower deviations vanishes when $n \ne 0$. -/
@[simp]
theorem sum_deviation [NeZero n] (v : Fin n → Fin d → ℝ) :
    ∑ i : Fin n, deviation v i = 0 := by
  ext k
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [Finset.sum_apply, deviation_apply, meanField_apply, Pi.zero_apply,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn]
  ring

/-- Linearity of `meanField` under pointwise addition. -/
@[simp]
theorem meanField_add (u v : Fin n → Fin d → ℝ) :
    meanField (u + v) = meanField u + meanField v := by
  ext k; simp only [meanField_apply, Pi.add_apply, Finset.sum_add_distrib, mul_add]

/-- Linearity of `meanField` under scalar multiplication. -/
@[simp]
theorem meanField_smul (c : ℝ) (v : Fin n → Fin d → ℝ) :
    meanField (c • v) = c • meanField v := by
  ext k
  simp only [meanField_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Matrix-vector action commutes with `meanField`. -/
@[simp]
theorem mulVec_meanField {d' : ℕ} (M : Matrix (Fin d') (Fin d) ℝ) (v : Fin n → Fin d → ℝ) :
    M *ᵥ meanField v = meanField (fun i ↦ M *ᵥ v i) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, meanField_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Matrix-vector action commutes with `deviation`. -/
@[simp]
theorem mulVec_deviation {d' : ℕ} (M : Matrix (Fin d') (Fin d) ℝ) (v : Fin n → Fin d → ℝ)
    (i : Fin n) :
    M *ᵥ deviation v i = deviation (fun j ↦ M *ᵥ v j) i := by
  rw [deviation_def, Matrix.mulVec_sub, mulVec_meanField]; rfl

/-- Linearity of `deviation` under pointwise addition. -/
@[simp]
theorem deviation_add (u v : Fin n → Fin d → ℝ) (i : Fin n) :
    deviation (u + v) i = deviation u i + deviation v i := by
  ext k; simp only [deviation_apply, Pi.add_apply, meanField_add]; ring

end MeanFieldOperators

/-! ### Section 2: System parameters, augmented block matrices, and Assumption 1 -/

section SystemParameters

/-- Time-varying dynamics and cost matrices for a leader-follower network with state dimension
`ℓx`, action dimension `ℓu`, and horizon `T` (stages `t : Fin T` representing $1, \dots, T$). -/
@[ext]
structure LeaderFollowerParams (ℓx ℓu T : ℕ) where
  /-- Leader state transition matrix $A^0_t$. -/
  A₀ : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ
  /-- Leader control input matrix $B^0_t$. -/
  B₀ : Fin T → Matrix (Fin ℓx) (Fin ℓu) ℝ
  /-- Leader mean-field coupling matrix $S^0_t$. -/
  S₀ : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ
  /-- Follower local state transition matrix $A_t$. -/
  A : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ
  /-- Follower control input matrix $B_t$. -/
  B : Fin T → Matrix (Fin ℓx) (Fin ℓu) ℝ
  /-- Follower mean-field coupling matrix $S_t$. -/
  S : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ
  /-- Follower leader-state coupling matrix $E_t$. -/
  E : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ
  /-- Follower individual state cost weight $Q_t$. -/
  Q : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ
  /-- Leader state cost weight $Q^0_t$. -/
  Q₀ : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ
  /-- Follower individual action cost weight $R_t$. -/
  R : Fin T → Matrix (Fin ℓu) (Fin ℓu) ℝ
  /-- Leader action cost weight $R^0_t$. -/
  R₀ : Fin T → Matrix (Fin ℓu) (Fin ℓu) ℝ
  /-- Consensus tracking penalty weight $F_t$ on $\bar{x}_t - x^0_t$. -/
  F : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ
  /-- Mean-field state penalty weight $P_t$ on $\bar{x}_t$. -/
  P : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ
  /-- Mean-field action penalty weight $H_t$ on $\bar{u}_t$. -/
  H : Fin T → Matrix (Fin ℓu) (Fin ℓu) ℝ

namespace LeaderFollowerParams

variable {ℓx ℓu T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T) (t : Fin T)

/-- Augmented state matrix $\bar{A}_t = \begin{bmatrix} A^0_t & S^0_t \\ E_t & A_t + S_t
\end{bmatrix}$ of Section III (line 205). -/
def augA : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ :=
  Matrix.fromBlocks (sys.A₀ t) (sys.S₀ t) (sys.E t) (sys.A t + sys.S t)

/-- Definitional formula for `augA`. -/
theorem augA_def :
    sys.augA t = Matrix.fromBlocks (sys.A₀ t) (sys.S₀ t) (sys.E t) (sys.A t + sys.S t) := rfl

/-- Entrywise evaluation of `augA`. -/
@[simp, grind =]
lemma augA_apply (i j : Fin ℓx ⊕ Fin ℓx) :
    sys.augA t i j =
      Matrix.fromBlocks (sys.A₀ t) (sys.S₀ t) (sys.E t) (sys.A t + sys.S t) i j := rfl

/-- Augmented control matrix $\bar{B}_t = \begin{bmatrix} B^0_t & 0 \\ 0 & B_t \end{bmatrix}$
of Section III (line 205). -/
def augB : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓu ⊕ Fin ℓu) ℝ :=
  Matrix.fromBlocks (sys.B₀ t) 0 0 (sys.B t)

/-- Definitional formula for `augB`. -/
theorem augB_def :
    sys.augB t = Matrix.fromBlocks (sys.B₀ t) 0 0 (sys.B t) := rfl

/-- Entrywise evaluation of `augB`. -/
@[simp, grind =]
lemma augB_apply (i : Fin ℓx ⊕ Fin ℓx) (j : Fin ℓu ⊕ Fin ℓu) :
    sys.augB t i j = Matrix.fromBlocks (sys.B₀ t) 0 0 (sys.B t) i j := rfl

/-- Augmented state weight matrix $\bar{Q}_t = \begin{bmatrix} Q^0_t + F_t & -F_t \\
-F_t & Q_t + P_t + F_t \end{bmatrix}$ of Section III (line 211). -/
def augQ : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ :=
  Matrix.fromBlocks (sys.Q₀ t + sys.F t) (-sys.F t) (-sys.F t) (sys.Q t + sys.P t + sys.F t)

/-- Definitional formula for `augQ`. -/
theorem augQ_def :
    sys.augQ t =
      Matrix.fromBlocks (sys.Q₀ t + sys.F t) (-sys.F t) (-sys.F t) (sys.Q t + sys.P t + sys.F t) :=
  rfl

/-- Entrywise evaluation of `augQ`. -/
@[simp, grind =]
lemma augQ_apply (i j : Fin ℓx ⊕ Fin ℓx) :
    sys.augQ t i j =
      Matrix.fromBlocks (sys.Q₀ t + sys.F t) (-sys.F t) (-sys.F t)
        (sys.Q t + sys.P t + sys.F t) i j := rfl

/-- Augmented action weight matrix $\bar{R}_t = \begin{bmatrix} R^0_t & 0 \\ 0 & H_t + R_t
\end{bmatrix}$ of Section III (line 211). -/
def augR : Matrix (Fin ℓu ⊕ Fin ℓu) (Fin ℓu ⊕ Fin ℓu) ℝ :=
  Matrix.fromBlocks (sys.R₀ t) 0 0 (sys.H t + sys.R t)

/-- Definitional formula for `augR`. -/
theorem augR_def :
    sys.augR t = Matrix.fromBlocks (sys.R₀ t) 0 0 (sys.H t + sys.R t) := rfl

/-- Entrywise evaluation of `augR`. -/
@[simp, grind =]
lemma augR_apply (i j : Fin ℓu ⊕ Fin ℓu) :
    sys.augR t i j = Matrix.fromBlocks (sys.R₀ t) 0 0 (sys.H t + sys.R t) i j := rfl

end LeaderFollowerParams

/-- Symmetry of all stage cost matrices $Q_t, Q^0_t, R_t, R^0_t, F_t, P_t, H_t$ (Section II). -/
def IsSymmetricParams {ℓx ℓu T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T) : Prop :=
  ∀ t : Fin T,
    (sys.Q t).IsSymm ∧ (sys.Q₀ t).IsSymm ∧ (sys.R t).IsSymm ∧ (sys.R₀ t).IsSymm ∧
    (sys.F t).IsSymm ∧ (sys.P t).IsSymm ∧ (sys.H t).IsSymm

/-- Assumption 1 (Section III, line 217): at every time $t$, $Q_t$ and $\bar{Q}_t$ are positive
semi-definite, and $R_t$ and $\bar{R}_t$ are positive definite. -/
def AssumpConvexity {ℓx ℓu T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T) : Prop :=
  ∀ t : Fin T,
    (sys.Q t).PosSemidef ∧ (sys.augQ t).PosSemidef ∧ (sys.R t).PosDef ∧ (sys.augR t).PosDef

/-- Definitional equivalence for `AssumpConvexity`. -/
@[simp, grind =]
lemma assumpConvexity_iff {ℓx ℓu T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T) :
    AssumpConvexity sys ↔
      ∀ t : Fin T,
        (sys.Q t).PosSemidef ∧ (sys.augQ t).PosSemidef ∧ (sys.R t).PosDef ∧ (sys.augR t).PosDef :=
  Iff.rfl

end SystemParameters

/-! ### Section 3: Information structures, closed-loop trajectories, and MinMax cost -/

section StrategiesAndDynamics

/-- Mean-Field Sharing (MFS) control strategy $\mathbf{g} = \{g^0_t(x^0_t, \bar{x}_t),
g^i_t(x^i_t, \bar{x}_t, x^0_t)\}$ (Section II, lines 134–138). -/
@[ext]
structure MFSStrategy (ℓx ℓu n T : ℕ) where
  /-- Leader feedback law $g^0_t(x^0_t, \bar{x}_t)$. -/
  leader : Fin T → (Fin ℓx → ℝ) → (Fin ℓx → ℝ) → (Fin ℓu → ℝ)
  /-- Follower $i$ feedback law $g^i_t(x^i_t, \bar{x}_t, x^0_t)$. -/
  follower : Fin T → Fin n → (Fin ℓx → ℝ) → (Fin ℓx → ℝ) → (Fin ℓx → ℝ) → (Fin ℓu → ℝ)

/-- Intermittent Mean-Field Sharing (IMFS) observation $z_t \in \{\bar{x}_t, \mathtt{blank}\}$,
modeled as `Option (Fin ℓx → ℝ)` (`some xbar` when observed, `none` when $\mathtt{blank}$). -/
abbrev IMFSObservation (ℓx : ℕ) := Option (Fin ℓx → ℝ)

/-- Intermittent Mean-Field Sharing (IMFS) strategy $g^0_t(x^0_t, z_t)$ and
$g^i_t(x^i_t, z_t, x^0_t)$ (Section II, lines 142–146). -/
@[ext]
structure IMFSStrategy (ℓx ℓu n T : ℕ) where
  /-- Leader IMFS feedback law $g^0_t(x^0_t, z_t)$. -/
  leader : Fin T → (Fin ℓx → ℝ) → IMFSObservation ℓx → (Fin ℓu → ℝ)
  /-- Follower $i$ IMFS feedback law $g^i_t(x^i_t, z_t, x^0_t)$. -/
  follower : Fin T → Fin n → (Fin ℓx → ℝ) → IMFSObservation ℓx → (Fin ℓx → ℝ) → (Fin ℓu → ℝ)

/-- State-feedback disturbance policy $\mathbf{d}_t(x^0_t, x^{1:n}_t)$ for the adversarial
disturbance player. -/
@[ext]
structure DisturbancePolicy (ℓx n T : ℕ) where
  /-- Leader disturbance law $d^0_t(x^0_t, x^{1:n}_t)$. -/
  leader : Fin T → (Fin ℓx → ℝ) → (Fin n → Fin ℓx → ℝ) → (Fin ℓx → ℝ)
  /-- Follower $i$ disturbance law $d^i_t(x^0_t, x^{1:n}_t)$. -/
  follower : Fin T → Fin n → (Fin ℓx → ℝ) → (Fin n → Fin ℓx → ℝ) → (Fin ℓx → ℝ)

/-- Coupled state trajectory $(x^0_t, x^{1:n}_t)_{t=0}^T$ driven by initial states $(x^0_0, x_0)$,
action sequences $(u^0_t, u^i_t)$, disturbance sequences $(d^0_t, d^i_t)$, and noises
$(w^0_t, w^i_t)$ per Equations (1)–(2). -/
noncomputable def coupledTrajectory {ℓx ℓu n T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (u₀ : Fin T → Fin ℓu → ℝ) (u : Fin T → Fin n → Fin ℓu → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) :
    Fin (T + 1) → (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) :=
  Fin.induction (x₀Init, xInit) fun t prev ↦
    let xbar := meanField prev.2
    (sys.A₀ t *ᵥ prev.1 + sys.B₀ t *ᵥ u₀ t + sys.S₀ t *ᵥ xbar + d₀ t + w₀ t,
     fun i ↦ sys.A t *ᵥ prev.2 i + sys.B t *ᵥ u t i + sys.S t *ᵥ xbar +
       sys.E t *ᵥ prev.1 + d t i + w t i)

/-- Value of `coupledTrajectory` at initial time `0`. -/
@[simp, grind =]
lemma coupledTrajectory_zero {ℓx ℓu n T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (u₀ : Fin T → Fin ℓu → ℝ) (u : Fin T → Fin n → Fin ℓu → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) :
    coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w 0 = (x₀Init, xInit) :=
  Fin.induction_zero _ _

/-- One-step transition of `coupledTrajectory` from `t.castSucc` to `t.succ`. -/
@[simp, grind =]
lemma coupledTrajectory_succ {ℓx ℓu n T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (u₀ : Fin T → Fin ℓu → ℝ) (u : Fin T → Fin n → Fin ℓu → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) (t : Fin T) :
    coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w t.succ =
      let prev := coupledTrajectory sys x₀Init xInit u₀ u d₀ d w₀ w t.castSucc
      let xbar := meanField prev.2
      (sys.A₀ t *ᵥ prev.1 + sys.B₀ t *ᵥ u₀ t + sys.S₀ t *ᵥ xbar + d₀ t + w₀ t,
       fun i ↦ sys.A t *ᵥ prev.2 i + sys.B t *ᵥ u t i + sys.S t *ᵥ xbar +
         sys.E t *ᵥ prev.1 + d t i + w t i) :=
  Fin.induction_succ _ _ t

/-- Closed-loop state trajectory under an MFS strategy `g` and disturbance policy `d`. -/
noncomputable def mfsClosedLoopTrajectory {ℓx ℓu n T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T)
    (g : MFSStrategy ℓx ℓu n T) (d : DisturbancePolicy ℓx n T)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) :
    Fin (T + 1) → (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) :=
  Fin.induction (x₀Init, xInit) fun t prev ↦
    let xbar := meanField prev.2
    let u₀t := g.leader t prev.1 xbar
    let ut := fun i ↦ g.follower t i (prev.2 i) xbar prev.1
    let d₀t := d.leader t prev.1 prev.2
    let dt := fun i ↦ d.follower t i prev.1 prev.2
    (sys.A₀ t *ᵥ prev.1 + sys.B₀ t *ᵥ u₀t + sys.S₀ t *ᵥ xbar + d₀t + w₀ t,
     fun i ↦ sys.A t *ᵥ prev.2 i + sys.B t *ᵥ ut i + sys.S t *ᵥ xbar +
       sys.E t *ᵥ prev.1 + dt i + w t i)

/-- Value of `mfsClosedLoopTrajectory` at initial time `0`. -/
@[simp, grind =]
lemma mfsClosedLoopTrajectory_zero {ℓx ℓu n T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T)
    (g : MFSStrategy ℓx ℓu n T) (d : DisturbancePolicy ℓx n T)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) :
    mfsClosedLoopTrajectory sys g d x₀Init xInit w₀ w 0 = (x₀Init, xInit) :=
  Fin.induction_zero _ _

/-- One-step transition of `mfsClosedLoopTrajectory`. -/
@[simp, grind =]
lemma mfsClosedLoopTrajectory_succ {ℓx ℓu n T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T)
    (g : MFSStrategy ℓx ℓu n T) (d : DisturbancePolicy ℓx n T)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) (t : Fin T) :
    mfsClosedLoopTrajectory sys g d x₀Init xInit w₀ w t.succ =
      let prev := mfsClosedLoopTrajectory sys g d x₀Init xInit w₀ w t.castSucc
      let xbar := meanField prev.2
      let u₀t := g.leader t prev.1 xbar
      let ut := fun i ↦ g.follower t i (prev.2 i) xbar prev.1
      let d₀t := d.leader t prev.1 prev.2
      let dt := fun i ↦ d.follower t i prev.1 prev.2
      (sys.A₀ t *ᵥ prev.1 + sys.B₀ t *ᵥ u₀t + sys.S₀ t *ᵥ xbar + d₀t + w₀ t,
       fun i ↦ sys.A t *ᵥ prev.2 i + sys.B t *ᵥ ut i + sys.S t *ᵥ xbar +
         sys.E t *ᵥ prev.1 + dt i + w t i) :=
  Fin.induction_succ _ _ t

/-- Pathwise finite-horizon soft-constrained cost inside the expectation of Equation (3). -/
noncomputable def pathwiseCost {ℓx ℓu n T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T)
    (γ : ℝ) (x₀ : Fin (T + 1) → Fin ℓx → ℝ) (x : Fin (T + 1) → Fin n → Fin ℓx → ℝ)
    (u₀ : Fin T → Fin ℓu → ℝ) (u : Fin T → Fin n → Fin ℓu → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ) : ℝ :=
  ∑ t : Fin T,
    let xt := x t.castSucc
    let xbar := meanField xt
    let ubar := meanField (u t)
    (n : ℝ)⁻¹ * (∑ i : Fin n,
        (xt i ⬝ᵥ (sys.Q t *ᵥ xt i) + u t i ⬝ᵥ (sys.R t *ᵥ u t i) -
          γ ^ 2 * (d t i ⬝ᵥ d t i))) +
      x₀ t.castSucc ⬝ᵥ (sys.Q₀ t *ᵥ x₀ t.castSucc) +
      u₀ t ⬝ᵥ (sys.R₀ t *ᵥ u₀ t) -
      γ ^ 2 * (d₀ t ⬝ᵥ d₀ t) +
      (xbar - x₀ t.castSucc) ⬝ᵥ (sys.F t *ᵥ (xbar - x₀ t.castSucc)) +
      xbar ⬝ᵥ (sys.P t *ᵥ xbar) +
      ubar ⬝ᵥ (sys.H t *ᵥ ubar)

/-- Definitional formula for `pathwiseCost`. -/
theorem pathwiseCost_def {ℓx ℓu n T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T)
    (γ : ℝ) (x₀ : Fin (T + 1) → Fin ℓx → ℝ) (x : Fin (T + 1) → Fin n → Fin ℓx → ℝ)
    (u₀ : Fin T → Fin ℓu → ℝ) (u : Fin T → Fin n → Fin ℓu → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ) :
    pathwiseCost sys γ x₀ x u₀ u d₀ d =
      ∑ t : Fin T,
        let xt := x t.castSucc
        let xbar := meanField xt
        let ubar := meanField (u t)
        (n : ℝ)⁻¹ * (∑ i : Fin n,
            (xt i ⬝ᵥ (sys.Q t *ᵥ xt i) + u t i ⬝ᵥ (sys.R t *ᵥ u t i) -
              γ ^ 2 * (d t i ⬝ᵥ d t i))) +
          x₀ t.castSucc ⬝ᵥ (sys.Q₀ t *ᵥ x₀ t.castSucc) +
          u₀ t ⬝ᵥ (sys.R₀ t *ᵥ u₀ t) -
          γ ^ 2 * (d₀ t ⬝ᵥ d₀ t) +
          (xbar - x₀ t.castSucc) ⬝ᵥ (sys.F t *ᵥ (xbar - x₀ t.castSucc)) +
          xbar ⬝ᵥ (sys.P t *ᵥ xbar) +
          ubar ⬝ᵥ (sys.H t *ᵥ ubar) := rfl

end StrategiesAndDynamics

/-! ### Section 4: Backward game Riccati equations, saddle-point gains, and IMFS estimator -/

section GameRiccatiAndPolicies

namespace LeaderFollowerParams

variable {ℓx ℓu T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)

/-- Deviation-subsystem inverse-sensitivity matrix
$\breve{\Delta}_t = I + B_t R_t^{-1} B_t^\top \breve{M}_{t+1} - \gamma^{-2} \breve{M}_{t+1}$
of Equation (5). -/
noncomputable def devDelta (t : Fin T) (Mnext : Matrix (Fin ℓx) (Fin ℓx) ℝ) :
    Matrix (Fin ℓx) (Fin ℓx) ℝ :=
  1 + sys.B t * (sys.R t)⁻¹ * (sys.B t)ᵀ * Mnext - (γ ^ 2)⁻¹ • Mnext

/-- Definitional formula for `devDelta`. -/
theorem devDelta_def (t : Fin T) (Mnext : Matrix (Fin ℓx) (Fin ℓx) ℝ) :
    sys.devDelta γ t Mnext =
      1 + sys.B t * (sys.R t)⁻¹ * (sys.B t)ᵀ * Mnext - (γ ^ 2)⁻¹ • Mnext := rfl

/-- One-step backward game Riccati operator for the deviation subsystem:
$Q_t + A_t^\top M_{\mathrm{next}} \breve{\Delta}_t^{-1} A_t$. -/
noncomputable def devRiccatiStep (t : Fin T) (Mnext : Matrix (Fin ℓx) (Fin ℓx) ℝ) :
    Matrix (Fin ℓx) (Fin ℓx) ℝ :=
  sys.Q t + (sys.A t)ᵀ * Mnext * (sys.devDelta γ t Mnext)⁻¹ * sys.A t

/-- Definitional formula for `devRiccatiStep`. -/
theorem devRiccatiStep_def (t : Fin T) (Mnext : Matrix (Fin ℓx) (Fin ℓx) ℝ) :
    sys.devRiccatiStep γ t Mnext =
      sys.Q t + (sys.A t)ᵀ * Mnext * (sys.devDelta γ t Mnext)⁻¹ * sys.A t := rfl

/-- Backward Riccati matrix sequence $\breve{M}_t$ for $t \in \{0, \dots, T\}$, with terminal
condition $\breve{M}_T = 0$. -/
noncomputable def devRiccati : Fin (T + 1) → Matrix (Fin ℓx) (Fin ℓx) ℝ :=
  Fin.reverseInduction 0 fun t Mnext ↦ sys.devRiccatiStep γ t Mnext

/-- Terminal boundary condition $\breve{M}_T = 0$. -/
@[simp, grind =]
lemma devRiccati_last : sys.devRiccati γ (Fin.last T) = 0 :=
  Fin.reverseInduction_last

/-- Backward recursion step $\breve{M}_t = \mathrm{devRiccatiStep}(\breve{M}_{t+1})$. -/
@[simp, grind =]
lemma devRiccati_castSucc (t : Fin T) :
    sys.devRiccati γ t.castSucc = sys.devRiccatiStep γ t (sys.devRiccati γ t.succ) :=
  Fin.reverseInduction_castSucc t

/-- Augmented-subsystem inverse-sensitivity matrix
$\bar{\Delta}_t = I + \bar{B}_t \bar{R}_t^{-1} \bar{B}_t^\top \bar{M}_{t+1} -
\gamma^{-2} \bar{M}_{t+1}$ of Equation (5). -/
noncomputable def augDelta (t : Fin T)
    (Mnext : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) :
    Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ :=
  1 + sys.augB t * (sys.augR t)⁻¹ * (sys.augB t)ᵀ * Mnext - (γ ^ 2)⁻¹ • Mnext

/-- Definitional formula for `augDelta`. -/
theorem augDelta_def (t : Fin T)
    (Mnext : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) :
    sys.augDelta γ t Mnext =
      1 + sys.augB t * (sys.augR t)⁻¹ * (sys.augB t)ᵀ * Mnext - (γ ^ 2)⁻¹ • Mnext := rfl

/-- One-step backward game Riccati operator for the augmented subsystem:
$\bar{Q}_t + \bar{A}_t^\top \bar{M}_{\mathrm{next}} \bar{\Delta}_t^{-1} \bar{A}_t$. -/
noncomputable def augRiccatiStep (t : Fin T)
    (Mnext : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) :
    Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ :=
  sys.augQ t + (sys.augA t)ᵀ * Mnext * (sys.augDelta γ t Mnext)⁻¹ * sys.augA t

/-- Definitional formula for `augRiccatiStep`. -/
theorem augRiccatiStep_def (t : Fin T)
    (Mnext : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) :
    sys.augRiccatiStep γ t Mnext =
      sys.augQ t + (sys.augA t)ᵀ * Mnext * (sys.augDelta γ t Mnext)⁻¹ * sys.augA t := rfl

/-- Backward Riccati matrix sequence $\bar{M}_t$ for $t \in \{0, \dots, T\}$, with terminal
condition $\bar{M}_T = 0$. -/
noncomputable def augRiccati :
    Fin (T + 1) → Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ :=
  Fin.reverseInduction 0 fun t Mnext ↦ sys.augRiccatiStep γ t Mnext

/-- Terminal boundary condition $\bar{M}_T = 0$. -/
@[simp, grind =]
lemma augRiccati_last : sys.augRiccati γ (Fin.last T) = 0 :=
  Fin.reverseInduction_last

/-- Backward recursion step $\bar{M}_t = \mathrm{augRiccatiStep}(\bar{M}_{t+1})$. -/
@[simp, grind =]
lemma augRiccati_castSucc (t : Fin T) :
    sys.augRiccati γ t.castSucc = sys.augRiccatiStep γ t (sys.augRiccati γ t.succ) :=
  Fin.reverseInduction_castSucc t

/-- Deviation saddle-point control gain
$\breve{L}_t = -R_t^{-1} B_t^\top \breve{M}_{t+1} \breve{\Delta}_t^{-1} A_t$. -/
noncomputable def devGain (t : Fin T) : Matrix (Fin ℓu) (Fin ℓx) ℝ :=
  -((sys.R t)⁻¹ * (sys.B t)ᵀ * sys.devRiccati γ t.succ *
    (sys.devDelta γ t (sys.devRiccati γ t.succ))⁻¹ * sys.A t)

/-- Definitional formula for `devGain`. -/
theorem devGain_def (t : Fin T) :
    sys.devGain γ t =
      -((sys.R t)⁻¹ * (sys.B t)ᵀ * sys.devRiccati γ t.succ *
        (sys.devDelta γ t (sys.devRiccati γ t.succ))⁻¹ * sys.A t) := rfl

/-- Augmented saddle-point control gain
$\bar{L}_t = -\bar{R}_t^{-1} \bar{B}_t^\top \bar{M}_{t+1} \bar{\Delta}_t^{-1} \bar{A}_t$. -/
noncomputable def augGain (t : Fin T) :
    Matrix (Fin ℓu ⊕ Fin ℓu) (Fin ℓx ⊕ Fin ℓx) ℝ :=
  -((sys.augR t)⁻¹ * (sys.augB t)ᵀ * sys.augRiccati γ t.succ *
    (sys.augDelta γ t (sys.augRiccati γ t.succ))⁻¹ * sys.augA t)

/-- Definitional formula for `augGain`. -/
theorem augGain_def (t : Fin T) :
    sys.augGain γ t =
      -((sys.augR t)⁻¹ * (sys.augB t)ᵀ * sys.augRiccati γ t.succ *
        (sys.augDelta γ t (sys.augRiccati γ t.succ))⁻¹ * sys.augA t) := rfl

/-- Block $(1,1)$ of $\bar{L}_t$: leader gain $\bar{L}^{1,1}_t$ on $x^0_t$. -/
noncomputable def augGain11 (t : Fin T) : Matrix (Fin ℓu) (Fin ℓx) ℝ :=
  (sys.augGain γ t).toBlocks₁₁

/-- Block $(1,2)$ of $\bar{L}_t$: leader gain $\bar{L}^{1,2}_t$ on $\bar{x}_t$. -/
noncomputable def augGain12 (t : Fin T) : Matrix (Fin ℓu) (Fin ℓx) ℝ :=
  (sys.augGain γ t).toBlocks₁₂

/-- Block $(2,1)$ of $\bar{L}_t$: follower gain $\bar{L}^{2,1}_t$ on $x^0_t$. -/
noncomputable def augGain21 (t : Fin T) : Matrix (Fin ℓu) (Fin ℓx) ℝ :=
  (sys.augGain γ t).toBlocks₂₁

/-- Block $(2,2)$ of $\bar{L}_t$: aggregate follower gain $\bar{L}^{2,2}_t$ on $\bar{x}_t$. -/
noncomputable def augGain22 (t : Fin T) : Matrix (Fin ℓu) (Fin ℓx) ℝ :=
  (sys.augGain γ t).toBlocks₂₂

/-- Optimal MFS saddle-point strategy $\mathbf{g}^\ast$ of Theorem 1(2)
(Equations (6)–(7)). -/
noncomputable def optimalMFSStrategy (n : ℕ) : MFSStrategy ℓx ℓu n T where
  leader t x0 xbar := sys.augGain11 γ t *ᵥ x0 + sys.augGain12 γ t *ᵥ xbar
  follower t _ xi xbar x0 :=
    sys.devGain γ t *ᵥ xi + sys.augGain21 γ t *ᵥ x0 +
      (sys.augGain22 γ t - sys.devGain γ t) *ᵥ xbar

/-- Evaluation of `optimalMFSStrategy` for the leader. -/
@[simp, grind =]
lemma optimalMFSStrategy_leader (n : ℕ) (t : Fin T) (x0 xbar : Fin ℓx → ℝ) :
    (sys.optimalMFSStrategy γ n).leader t x0 xbar =
      sys.augGain11 γ t *ᵥ x0 + sys.augGain12 γ t *ᵥ xbar := rfl

/-- Evaluation of `optimalMFSStrategy` for follower $i$. -/
@[simp, grind =]
lemma optimalMFSStrategy_follower (n : ℕ) (t : Fin T) (i : Fin n) (xi xbar x0 : Fin ℓx → ℝ) :
    (sys.optimalMFSStrategy γ n).follower t i xi xbar x0 =
      sys.devGain γ t *ᵥ xi + sys.augGain21 γ t *ᵥ x0 +
        (sys.augGain22 γ t - sys.devGain γ t) *ᵥ xbar := rfl

/-- Deviation worst-case disturbance gain
$\gamma^{-2} \breve{M}_{t+1} \breve{\Delta}_t^{-1} A_t$ of Equation (14). -/
noncomputable def devDistGain (t : Fin T) : Matrix (Fin ℓx) (Fin ℓx) ℝ :=
  (γ ^ 2)⁻¹ • (sys.devRiccati γ t.succ *
    (sys.devDelta γ t (sys.devRiccati γ t.succ))⁻¹ * sys.A t)

/-- Augmented worst-case disturbance gain
$\gamma^{-2} \bar{M}_{t+1} \bar{\Delta}_t^{-1} \bar{A}_t$ of Equation (15). -/
noncomputable def augDistGain (t : Fin T) :
    Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ :=
  (γ ^ 2)⁻¹ • (sys.augRiccati γ t.succ *
    (sys.augDelta γ t (sys.augRiccati γ t.succ))⁻¹ * sys.augA t)

/-- Worst-case state-feedback disturbance policy $\mathbf{d}^\ast$ of Equations (14)–(15). -/
noncomputable def worstCaseDisturbance (n : ℕ) : DisturbancePolicy ℓx n T where
  leader t x0 x :=
    let xbar := meanField x
    (sys.augDistGain γ t).toBlocks₁₁ *ᵥ x0 + (sys.augDistGain γ t).toBlocks₁₂ *ᵥ xbar
  follower t i x0 x :=
    let xbar := meanField x
    let dbar :=
      (sys.augDistGain γ t).toBlocks₂₁ *ᵥ x0 + (sys.augDistGain γ t).toBlocks₂₂ *ᵥ xbar
    dbar + sys.devDistGain γ t *ᵥ deviation x i

/-- Recursive IMFS mean-field estimator $\hat{m}_t$ of Section III (line 283), initialized at
$\hat{m}_0 = \bar{x}_0$ when $z_0 = \mathrm{some}\ \bar{x}_0$ and
$\hat{m}_0 = \hat{m}_{\mathrm{init}}$ when $z_0 = \mathrm{none}$ ($\mathtt{blank}$). -/
noncomputable def imfsMeanEstimate (mInit : Fin ℓx → ℝ)
    (z : Fin (T + 1) → IMFSObservation ℓx) (x0 : Fin (T + 1) → Fin ℓx → ℝ)
    (dbar : Fin T → Fin ℓx → ℝ) : Fin (T + 1) → Fin ℓx → ℝ :=
  Fin.induction ((z 0).getD mInit) fun t mPrev ↦
    let pred :=
      (sys.A t + sys.S t + sys.B t * sys.augGain22 γ t) *ᵥ mPrev +
        (sys.B t * sys.augGain21 γ t + sys.E t) *ᵥ x0 t.castSucc + dbar t
    (z t.succ).getD pred

/-- Initial value of `imfsMeanEstimate`. -/
@[simp, grind =]
lemma imfsMeanEstimate_zero (mInit : Fin ℓx → ℝ)
    (z : Fin (T + 1) → IMFSObservation ℓx) (x0 : Fin (T + 1) → Fin ℓx → ℝ)
    (dbar : Fin T → Fin ℓx → ℝ) :
    sys.imfsMeanEstimate γ mInit z x0 dbar 0 = (z 0).getD mInit :=
  Fin.induction_zero _ _

/-- One-step update of `imfsMeanEstimate`. -/
@[simp, grind =]
lemma imfsMeanEstimate_succ (mInit : Fin ℓx → ℝ)
    (z : Fin (T + 1) → IMFSObservation ℓx) (x0 : Fin (T + 1) → Fin ℓx → ℝ)
    (dbar : Fin T → Fin ℓx → ℝ) (t : Fin T) :
    sys.imfsMeanEstimate γ mInit z x0 dbar t.succ =
      (z t.succ).getD
        ((sys.A t + sys.S t + sys.B t * sys.augGain22 γ t) *ᵥ
            sys.imfsMeanEstimate γ mInit z x0 dbar t.castSucc +
          (sys.B t * sys.augGain21 γ t + sys.E t) *ᵥ x0 t.castSucc + dbar t) :=
  Fin.induction_succ _ _ t

/-- Approximate saddle-point strategy under IMFS information structure (Equation (8))
parameterized by the recursive estimator $\hat{m}_t$. -/
noncomputable def imfsApproxStrategy (n : ℕ) (mhat : Fin T → Fin ℓx → ℝ) :
    IMFSStrategy ℓx ℓu n T where
  leader t x0 _ := sys.augGain11 γ t *ᵥ x0 + sys.augGain12 γ t *ᵥ mhat t
  follower t _ xi _ x0 :=
    sys.devGain γ t *ᵥ xi + sys.augGain21 γ t *ᵥ x0 +
      (sys.augGain22 γ t - sys.devGain γ t) *ᵥ mhat t

/-- Optimal value $J^{\gamma,\ast}_n$ of Theorem 1(3) (line 260) expressed via
initial covariance matrices $\Sigma_{\breve{x}_i}, \Sigma_{[x^0_0, \bar{x}_0]}$, initial means
$\mu_{\breve{x}_i}, \mu_{[x^0_0, \bar{x}_0]}$, and stage noise covariances. -/
noncomputable def optimalValue (n : ℕ)
    (covDevInit : Fin n → Matrix (Fin ℓx) (Fin ℓx) ℝ)
    (meanDevInit : Fin n → Fin ℓx → ℝ)
    (covAugInit : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ)
    (meanAugInit : Fin ℓx ⊕ Fin ℓx → ℝ)
    (covDevNoise : Fin T → Fin n → Matrix (Fin ℓx) (Fin ℓx) ℝ)
    (covAugNoise : Fin T → Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i : Fin n,
      ((sys.devRiccati γ 0 * covDevInit i).trace +
        meanDevInit i ⬝ᵥ (sys.devRiccati γ 0 *ᵥ meanDevInit i) +
        ∑ t : Fin T, (sys.devRiccati γ t.succ * covDevNoise t i).trace)) +
    (sys.augRiccati γ 0 * covAugInit).trace +
    meanAugInit ⬝ᵥ (sys.augRiccati γ 0 *ᵥ meanAugInit) +
    ∑ t : Fin T, (sys.augRiccati γ t.succ * covAugNoise t).trace

end LeaderFollowerParams

end GameRiccatiAndPolicies

end Papers.arxiv_2012_02838
