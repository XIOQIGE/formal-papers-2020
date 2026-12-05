module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiang Zhou, Dewei Li, Yugeng Xi, Yunwen
   Xu, "Data-driven approximation for feasible regions in nonlinear model predictive control",
   arXiv:2012.03428, https://arxiv.org/abs/2012.03428. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03428.BoundaryTightening
public import Papers.arxiv_2012_03428.UniversalKernel
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Perturbed Cart-and-Spring NMPC Example

This module formalizes the perturbed nonlinear cart-and-spring system, constraint sets, stage
and terminal quadratic costs, local linear state-feedback controller, standing-assumption
verifications, robust control invariance of ellipsoidal terminal sets, and feasible-region
monotonicity theorems from Section 5 of Yuanqiang Zhou, Dewei Li, Yugeng Xi, and Yunwen Xu,
*"Data-driven approximation for feasible regions in nonlinear model predictive control"*,
`arXiv:2012.03428`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_03428.cartSpringNominal`, `Papers.arxiv_2012_03428.cartSpringField`,
  `Papers.arxiv_2012_03428.cartStateSet`, `Papers.arxiv_2012_03428.cartInputSet`,
  `Papers.arxiv_2012_03428.cartDistSet`, `Papers.arxiv_2012_03428.cartStageCost`,
  `Papers.arxiv_2012_03428.cartFeedback`, `Papers.arxiv_2012_03428.cartPrintedTerminalCost`,
  `Papers.arxiv_2012_03428.cartCorrectedTerminalCost`,
  `Papers.arxiv_2012_03428.cartTerminalSet`: Section 5 parameters, dynamics, constraint sets,
  quadratic costs, local feedback law, and sublevel terminal sets.
* `Papers.arxiv_2012_03428.cartSpring_isHypercubeStateSet`,
  `Papers.arxiv_2012_03428.cartSpring_isInputConstraintSet`,
  `Papers.arxiv_2012_03428.cartSpring_isStageCostOn`,
  `Papers.arxiv_2012_03428.cartSpring_isPerturbedLipschitzOn`,
  `Papers.arxiv_2012_03428.cartSpring_isContinuousTerminalCostOn`,
  `Papers.arxiv_2012_03428.cartSpring_isUniversalKernel_gaussianRBF`: verification of
  Assumptions 1–3 and Gaussian RBF kernel universality on `cartStateSet`.
* `Papers.arxiv_2012_03428.cartSpring_not_mapsTo_stateSet`,
  `Papers.arxiv_2012_03428.cartSpring_printedP_lyapunov_fails`: Section 5 counterexamples
  (vector-field evaluation outside `cartStateSet` and Lyapunov increase for printed
  off-diagonal `-2.2731`).
* `Papers.arxiv_2012_03428.cartTerminalSet_isRobustControlInvariant`,
  `Papers.arxiv_2012_03428.cartSpring_feasibleRegion_mono_terminal`,
  `Papers.arxiv_2012_03428.cartSpring_feasibleRegion_mono_horizon`: RCI invariance of
  `cartTerminalSet μ` (`μ ∈ [1/50, 1/2]`) under the corrected matrix `P_+` (`+2.2731`) and
  monotonicity of the nominal NMPC feasible region with respect to `μ` and horizon `T`.

## Source correspondence

* Section 5 (`root.tex`, lines 620–667):
  system dynamics, physical parameters (`M = 1.8`, `k_0 = 1.2`, `h_d = 0.25`, `w_bar = 0.01`,
  `σ = 0.8`), constraint boxes `X = [-2, 2]^2`, `U = [-3, 3]`, costs `Ψ`, `Φ`, feedback `κ(x) =
  -Kx`, terminal sublevel sets `Ω(μ)`, and monotonicity of feasible regions in `μ` and `T`.

## Formalization notes

* Section 5 (`root.tex`, line 632): the terminal cost matrix is printed as
  `P = [5.0511, -2.2731; -2.2731, 2.4586]`, which fails to be a Lyapunov matrix for the
  closed-loop linearization (`cartSpring_printedP_lyapunov_fails`); negating the off-diagonal
  entry to `+2.2731` (`cartCorrectedTerminalCost`) restores strict Lyapunov decay, Assumption 3
  (`cartSpring_isContinuousTerminalCostOn`), and RCI invariance
  (`cartTerminalSet_isRobustControlInvariant`).
* Section 2, Assumption 1(A3) (`root.tex`, line 196) & Section 5 (line 622): `cartSpringField`
  takes values outside `cartStateSet` (`cartSpring_not_mapsTo_stateSet`).
-/

public section

namespace Papers.arxiv_2012_03428

open Filter Function MeasureTheory Metric Set TauCeti
open scoped InnerProductSpace Topology


/-! ### 1. Cart-and-Spring System Parameters, Dynamics, Constraints, and Costs -/

/-- Cart mass $M = 1.8\ \mathrm{kg}$. -/
@[expose] noncomputable def cartMass : ℝ := 18 / 10

/-- Definitional equality for `cartMass`. -/
theorem cartMass_def : cartMass = 18 / 10 := rfl

/-- Nonlinear spring stiffness constant $k_0 = 1.2\ \mathrm{N/m}$. -/
@[expose] noncomputable def springConst : ℝ := 12 / 10

/-- Definitional equality for `springConst`. -/
theorem springConst_def : springConst = 12 / 10 := rfl

/-- Viscous damping coefficient $h_d = 0.25\ \mathrm{N\cdot s/m}$. -/
@[expose] noncomputable def dampingCoeff : ℝ := 1 / 4

/-- Definitional equality for `dampingCoeff`. -/
theorem dampingCoeff_def : dampingCoeff = 1 / 4 := rfl

/-- Disturbance bound $\bar{w} = 0.01$. -/
@[expose] noncomputable def cartDistBound : ℝ := 1 / 100

/-- Definitional equality for `cartDistBound`. -/
theorem cartDistBound_def : cartDistBound = 1 / 100 := rfl

/-- Gaussian RBF kernel bandwidth $\sigma = 0.8$ used in Section 5. -/
@[expose] noncomputable def cartKernelSigma : ℝ := 4 / 5

/-- Definitional equality for `cartKernelSigma`. -/
theorem cartKernelSigma_def : cartKernelSigma = 4 / 5 := rfl

/-- Nominal cart-and-spring vector field
$f(x, u) = (x_2,\; -(k_0 / M) e^{-x_1} x_1 - (h_d / M) x_2 + u / M)$. -/
@[expose] noncomputable def cartSpringNominal (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 1 else
    -(springConst / cartMass) * Real.exp (-x 0) * x 0 -
      (dampingCoeff / cartMass) * x 1 + u 0 / cartMass)

/-- Definitional equality for `cartSpringNominal`. -/
theorem cartSpringNominal_def (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    cartSpringNominal x u = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 1 else
      -(springConst / cartMass) * Real.exp (-x 0) * x 0 -
        (dampingCoeff / cartMass) * x 1 + u 0 / cartMass) := rfl

@[simp, grind =] theorem cartSpringNominal_apply_zero (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    cartSpringNominal x u 0 = x 1 := rfl

@[simp, grind =] theorem cartSpringNominal_apply_one (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    cartSpringNominal x u 1 =
      -(springConst / cartMass) * Real.exp (-x 0) * x 0 -
        (dampingCoeff / cartMass) * x 1 + u 0 / cartMass := rfl

/-- Perturbed cart-and-spring vector field $F(x, u, w) = f(x, u) + w$. -/
@[expose] noncomputable def cartSpringField (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  cartSpringNominal x u + w

/-- Definitional equality for `cartSpringField`. -/
theorem cartSpringField_def (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 2)) :
    cartSpringField x u w = cartSpringNominal x u + w := rfl

@[simp, grind =] theorem cartSpringField_apply (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 2)) :
    cartSpringField x u w = cartSpringNominal x u + w := rfl

/-- Evaluating `nominalField cartSpringField` recovers `cartSpringNominal`. -/
theorem nominalField_cartSpringField (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    nominalField cartSpringField x u = cartSpringNominal x u := by
  simp [nominalField_apply, cartSpringField_apply]

/-- Constrained state hypercube $\mathbb{X} = \{x \in \mathbb{R}^2 : |x_i| \le 2\}$. -/
@[expose] noncomputable def cartStateSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  stateHypercube (fun _ ↦ -2) (fun _ ↦ 2)

/-- Definitional equality for `cartStateSet`. -/
theorem cartStateSet_def :
    cartStateSet = stateHypercube (fun _ : Fin 2 ↦ -2) (fun _ ↦ 2) := rfl

@[simp, grind =] theorem mem_cartStateSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ cartStateSet ↔ ∀ i : Fin 2, x i ∈ Icc (-2 : ℝ) 2 := Iff.rfl

/-- Constrained control input hypercube $\mathbb{U} = \{u \in \mathbb{R} : |u| \le 3\}$. -/
@[expose] noncomputable def cartInputSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  stateHypercube (fun _ ↦ -3) (fun _ ↦ 3)

/-- Definitional equality for `cartInputSet`. -/
theorem cartInputSet_def :
    cartInputSet = stateHypercube (fun _ : Fin 1 ↦ -3) (fun _ ↦ 3) := rfl

@[simp, grind =] theorem mem_cartInputSet_iff {u : EuclideanSpace ℝ (Fin 1)} :
    u ∈ cartInputSet ↔ ∀ i : Fin 1, u i ∈ Icc (-3 : ℝ) 3 := Iff.rfl

/-- Euclidean disturbance ball $\mathbb{B}^2(\bar{w})$ with $\bar{w} = 0.01$. -/
@[expose] noncomputable def cartDistSet : Set (EuclideanSpace ℝ (Fin 2))
    := Metric.closedBall 0 cartDistBound

/-- Definitional equality for `cartDistSet`. -/
theorem cartDistSet_def : cartDistSet = Metric.closedBall 0 cartDistBound := rfl

@[simp, grind =] theorem mem_cartDistSet_iff {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ cartDistSet ↔ ‖w‖ ≤ cartDistBound := mem_closedBall_zero_iff

/-- Second-coordinate scalar disturbance embedding $\{w \in \mathbb{R}^2 : w_1 = 0,\,
|w_2| \le \bar{w}\}$. -/
@[expose] def cartScalarDistSet : Set (EuclideanSpace ℝ (Fin 2)) :=
    {w | w 0 = 0 ∧ |w 1| ≤ cartDistBound}

/-- Definitional equality for `cartScalarDistSet`. -/
theorem cartScalarDistSet_def :
    cartScalarDistSet = {w : EuclideanSpace ℝ (Fin 2) | w 0 = 0 ∧ |w 1| ≤ cartDistBound} := rfl

@[simp, grind =] theorem mem_cartScalarDistSet_iff {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ cartScalarDistSet ↔ w 0 = 0 ∧ |w 1| ≤ cartDistBound := Iff.rfl

/-- Scalar disturbances along the velocity equation lie inside `cartDistSet`. -/
theorem cartScalarDistSet_subset_cartDistSet : cartScalarDistSet ⊆ cartDistSet := by
  intro w hw
  rw [mem_cartDistSet_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, hw.1]
  simp only [Real.norm_eq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_add, Real.sqrt_sq_eq_abs, abs_abs]
  exact hw.2

/-- Quadratic stage cost $\Psi(x, u) = \|x\|_{I_2}^2 + \|u\|_{0.1}^2$. -/
@[expose] noncomputable def cartStageCost (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + (1 / 10 : ℝ) * u 0 ^ 2

/-- Definitional equality for `cartStageCost`. -/
theorem cartStageCost_def (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    cartStageCost x u = x 0 ^ 2 + x 1 ^ 2 + (1 / 10 : ℝ) * u 0 ^ 2 := rfl

@[simp, grind =] theorem cartStageCost_apply (x : EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 1)) :
    cartStageCost x u = x 0 ^ 2 + x 1 ^ 2 + (1 / 10 : ℝ) * u 0 ^ 2 := rfl

/-- Local linear state-feedback controller $\kappa(x) = -K x$ with
$K = [4.2291,\; 4.8551]$. -/
@[expose] noncomputable def cartFeedback (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ
    (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ -(42291 / 10000 : ℝ) * x 0 - (48551 / 10000 : ℝ) * x 1)

/-- Definitional equality for `cartFeedback`. -/
theorem cartFeedback_def (x : EuclideanSpace ℝ (Fin 2)) :
    cartFeedback x =
      WithLp.toLp 2 (fun _ ↦ -(42291 / 10000 : ℝ) * x 0 - (48551 / 10000 : ℝ) * x 1) := rfl

@[simp, grind =] theorem cartFeedback_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 1) :
    cartFeedback x i = -(42291 / 10000 : ℝ) * x 0 - (48551 / 10000 : ℝ) * x 1 := rfl

/-- Printed terminal cost $x^\top P x$ with $P = \begin{pmatrix} 5.0511 & -2.2731 \\
-2.2731 & 2.4586 \end{pmatrix}$. -/
@[expose] noncomputable def cartPrintedTerminalCost (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (50511 / 10000 : ℝ) * x 0 ^ 2 - 2 * (22731 / 10000 : ℝ) * x 0 * x 1 +
    (24586 / 10000 : ℝ) * x 1 ^ 2

/-- Definitional equality for `cartPrintedTerminalCost`. -/
theorem cartPrintedTerminalCost_def (x : EuclideanSpace ℝ (Fin 2)) :
    cartPrintedTerminalCost x =
      (50511 / 10000 : ℝ) * x 0 ^ 2 - 2 * (22731 / 10000 : ℝ) * x 0 * x 1 +
        (24586 / 10000 : ℝ) * x 1 ^ 2 := rfl

@[simp, grind =] theorem cartPrintedTerminalCost_apply (x : EuclideanSpace ℝ (Fin 2)) :
    cartPrintedTerminalCost x =
      (50511 / 10000 : ℝ) * x 0 ^ 2 - 2 * (22731 / 10000 : ℝ) * x 0 * x 1 +
        (24586 / 10000 : ℝ) * x 1 ^ 2 := rfl

/-- Corrected terminal cost $x^\top P_+ x$ with $P_+ = \begin{pmatrix} 5.0511 & 2.2731 \\
2.2731 & 2.4586 \end{pmatrix}$. -/
@[expose] noncomputable def cartCorrectedTerminalCost (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (50511 / 10000 : ℝ) * x 0 ^ 2 + 2 * (22731 / 10000 : ℝ) * x 0 * x 1 +
    (24586 / 10000 : ℝ) * x 1 ^ 2

/-- Definitional equality for `cartCorrectedTerminalCost`. -/
theorem cartCorrectedTerminalCost_def (x : EuclideanSpace ℝ (Fin 2)) :
    cartCorrectedTerminalCost x =
      (50511 / 10000 : ℝ) * x 0 ^ 2 + 2 * (22731 / 10000 : ℝ) * x 0 * x 1 +
        (24586 / 10000 : ℝ) * x 1 ^ 2 := rfl

@[simp, grind =] theorem cartCorrectedTerminalCost_apply (x : EuclideanSpace ℝ (Fin 2)) :
    cartCorrectedTerminalCost x =
      (50511 / 10000 : ℝ) * x 0 ^ 2 + 2 * (22731 / 10000 : ℝ) * x 0 * x 1 +
        (24586 / 10000 : ℝ) * x 1 ^ 2 := rfl

/-- Terminal ellipsoidal sublevel set $\Omega(\mu) = \{x \in \mathbb{R}^2 :
x^\top P_+ x \le \mu\}$. -/
@[expose] def cartTerminalSet (μ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | cartCorrectedTerminalCost x ≤ μ}

/-- Definitional equality for `cartTerminalSet`. -/
theorem cartTerminalSet_def (μ : ℝ) :
    cartTerminalSet μ = {x : EuclideanSpace ℝ (Fin 2) | cartCorrectedTerminalCost x ≤ μ} := rfl

@[simp, grind =] theorem mem_cartTerminalSet_iff {μ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ cartTerminalSet μ ↔ cartCorrectedTerminalCost x ≤ μ := Iff.rfl

/-! ### 2. Verification of Standing Assumptions and RBF Kernel Universality -/

private lemma norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma abs_sum_le_sqrt_two_mul_norm (x : EuclideanSpace ℝ (Fin 2))
    : |x 0| + |x 1| ≤ Real.sqrt 2 * ‖x‖ := by
  have hsq : (|x 0| + |x 1|) ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), norm_sq_fin_two]
    nlinarith [sq_nonneg (|x 0| - |x 1|), sq_abs (x 0), sq_abs (x 1)]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- `cartStateSet` satisfies `IsHypercubeStateSet` (Assumption 1(A1)). -/
theorem cartSpring_isHypercubeStateSet :
    IsHypercubeStateSet (fun _ : Fin 2 ↦ -2) (fun _ ↦ 2) cartStateSet :=
  isHypercubeStateSet_iff.mpr ⟨rfl, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- `cartInputSet` satisfies `IsInputConstraintSet` (Assumption 1(A2)). -/
theorem cartSpring_isInputConstraintSet : IsInputConstraintSet cartInputSet :=
  isInputConstraintSet_stateHypercube fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- `cartStageCost` satisfies `IsStageCostOn` on `cartStateSet × cartInputSet` (Assumption 2). -/
theorem cartSpring_isStageCostOn :
    IsStageCostOn cartStageCost cartStateSet cartInputSet (fun r ↦ r ^ 2) 0 (4 * Real.sqrt 2) := by
  refine isStageCostOn_iff.mpr ⟨by simp [cartStageCost_apply], ODE.isClassKInf_pow two_ne_zero,
    by positivity, fun x _ u _ ↦ ?_, fun x₁ hx₁ x₂ hx₂ u _ ↦ ?_⟩
  · rw [cartStageCost_apply, norm_sq_fin_two, add_zero]
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10) (sq_nonneg (u 0))]
  · have hdiff : cartStageCost x₁ u - cartStageCost x₂ u =
        (x₁ 0 + x₂ 0) * (x₁ 0 - x₂ 0) + (x₁ 1 + x₂ 1) * (x₁ 1 - x₂ 1) := by
      simp only [cartStageCost_apply]; ring
    have hb0 : |x₁ 0 + x₂ 0| ≤ 4 := by
      rcases hx₁ 0 with ⟨h1l, h1u⟩; rcases hx₂ 0 with ⟨h2l, h2u⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hb1 : |x₁ 1 + x₂ 1| ≤ 4 := by
      rcases hx₁ 1 with ⟨h1l, h1u⟩; rcases hx₂ 1 with ⟨h2l, h2u⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have htri : |cartStageCost x₁ u - cartStageCost x₂ u| ≤
        4 * (|(x₁ - x₂) 0| + |(x₁ - x₂) 1|) := by
      rw [hdiff]
      calc |(x₁ 0 + x₂ 0) * (x₁ 0 - x₂ 0) + (x₁ 1 + x₂ 1) * (x₁ 1 - x₂ 1)|
        _ ≤ |(x₁ 0 + x₂ 0) * (x₁ 0 - x₂ 0)| + |(x₁ 1 + x₂ 1) * (x₁ 1 - x₂ 1)| := abs_add_le _ _
        _ = |x₁ 0 + x₂ 0| * |x₁ 0 - x₂ 0| + |x₁ 1 + x₂ 1| * |x₁ 1 - x₂ 1| := by
            rw [abs_mul, abs_mul]
        _ ≤ 4 * |x₁ 0 - x₂ 0| + 4 * |x₁ 1 - x₂ 1| := by gcongr
        _ = 4 * (|(x₁ - x₂) 0| + |(x₁ - x₂) 1|) := by simp [PiLp.sub_apply]; ring
    calc |cartStageCost x₁ u - cartStageCost x₂ u|
      _ ≤ 4 * (|(x₁ - x₂) 0| + |(x₁ - x₂) 1|) := htri
      _ ≤ 4 * (Real.sqrt 2 * ‖x₁ - x₂‖) := by gcongr; exact abs_sum_le_sqrt_two_mul_norm _
      _ = (4 * Real.sqrt 2) * ‖x₁ - x₂‖ := by ring

private lemma exp_neg_mul_lipschitz_on_Icc {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (-2 : ℝ) 2)
    (hs₂ : s₂ ∈ Icc (-2 : ℝ) 2) :
    |Real.exp (-s₁) * s₁ - Real.exp (-s₂) * s₂| ≤ 24 * |s₁ - s₂| := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-s) * s
  let g' : ℝ → ℝ := fun s ↦ Real.exp (-s) * (1 - s)
  have hderiv : ∀ s ∈ Icc (-2 : ℝ) 2, HasDerivWithinAt g (g' s) (Icc (-2 : ℝ) 2) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    have h2 : HasDerivAt g (g' s) s :=
      (h1.mul (hasDerivAt_id s)).congr_deriv
        (by change -Real.exp (-s) * s + Real.exp (-s) * 1 = Real.exp (-s) * (1 - s); ring)
    exact h2.hasDerivWithinAt
  have hexp2 : Real.exp 2 ≤ 8 := by
    have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hbound : ∀ s ∈ Icc (-2 : ℝ) 2, ‖g' s‖ ≤ 24 := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-s) ≤ 8 :=
      (Real.exp_le_exp.mpr (by linarith [hs.1])).trans hexp2
    have h1s : |1 - s| ≤ 3 := abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    nlinarith [Real.exp_pos (-s)]
  simpa [g, Real.norm_eq_abs] using
    (convex_Icc (-2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hs₂ hs₁

/-- `cartSpringField` satisfies `IsPerturbedLipschitzOn` on `cartStateSet × cartInputSet ×
`cartDistSet` (Assumption 1(A4)). -/
theorem cartSpring_isPerturbedLipschitzOn :
    IsPerturbedLipschitzOn cartSpringField cartStateSet cartInputSet cartDistSet
      23 (fun r ↦ Real.sqrt 2 * r) := by
  refine isPerturbedLipschitzOn_iff.mpr ⟨by norm_num, ?_, fun x₁ hx₁ x₂ hx₂ u _ w _ ↦ ?_⟩
  · refine ⟨(continuous_const.mul continuous_id).continuousOn, by simp, fun a _ b _ hab ↦ ?_⟩
    exact mul_lt_mul_of_pos_left hab (Real.sqrt_pos.mpr (by norm_num))
  · have hsplit : cartSpringField x₁ u w - cartSpringField x₂ u 0 =
        (cartSpringNominal x₁ u - cartSpringNominal x₂ u) + w := by
      simp only [cartSpringField_apply, add_zero]; abel
    have hnom_bound : ‖cartSpringNominal x₁ u - cartSpringNominal x₂ u‖ ≤ 23 * ‖x₁ - x₂‖ := by
      have hc0 : |(cartSpringNominal x₁ u - cartSpringNominal x₂ u) 0| = |(x₁ - x₂) 1| := by
        simp [PiLp.sub_apply]
      have hc1_eq : (cartSpringNominal x₁ u - cartSpringNominal x₂ u) 1 =
          -(2 / 3 : ℝ) * (Real.exp (-x₁ 0) * x₁ 0 - Real.exp (-x₂ 0) * x₂ 0) -
            (5 / 36 : ℝ) * (x₁ 1 - x₂ 1) := by
        simp only [PiLp.sub_apply, cartSpringNominal_apply_one, springConst_def, cartMass_def,
          dampingCoeff_def]
        ring
      have hc1 : |(cartSpringNominal x₁ u - cartSpringNominal x₂ u) 1| ≤
          16 * |(x₁ - x₂) 0| + (5 / 36 : ℝ) * |(x₁ - x₂) 1| := by
        rw [hc1_eq]
        have habs1 : |-(2 / 3 : ℝ)| = 2 / 3 := by norm_num
        have habs2 : |(5 / 36 : ℝ)| = 5 / 36 := by norm_num
        have hstep : |-(2 / 3 : ℝ) * (Real.exp (-x₁ 0) * x₁ 0 - Real.exp (-x₂ 0) * x₂ 0) -
              (5 / 36 : ℝ) * (x₁ 1 - x₂ 1)| ≤
            (2 / 3 : ℝ) * |Real.exp (-x₁ 0) * x₁ 0 - Real.exp (-x₂ 0) * x₂ 0| +
              (5 / 36 : ℝ) * |x₁ 1 - x₂ 1| := by
          calc _ ≤ |-(2 / 3 : ℝ) * (Real.exp (-x₁ 0) * x₁ 0 - Real.exp (-x₂ 0) * x₂ 0)| +
                |(5 / 36 : ℝ) * (x₁ 1 - x₂ 1)| := abs_sub _ _
            _ = (2 / 3 : ℝ) * |Real.exp (-x₁ 0) * x₁ 0 - Real.exp (-x₂ 0) * x₂ 0| +
                  (5 / 36 : ℝ) * |x₁ 1 - x₂ 1| := by
                rw [abs_mul, habs1, abs_mul, habs2]
        have hlip1 := exp_neg_mul_lipschitz_on_Icc (hx₁ 0) (hx₂ 0)
        simp only [PiLp.sub_apply]
        linarith
      have hnorm_le : ‖cartSpringNominal x₁ u - cartSpringNominal x₂ u‖ ≤
          |(cartSpringNominal x₁ u - cartSpringNominal x₂ u) 0| +
            |(cartSpringNominal x₁ u - cartSpringNominal x₂ u) 1| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [abs_nonneg ((cartSpringNominal x₁ u - cartSpringNominal x₂ u) 0),
          abs_nonneg ((cartSpringNominal x₁ u - cartSpringNominal x₂ u) 1),
          sq_abs ((cartSpringNominal x₁ u - cartSpringNominal x₂ u) 0),
          sq_abs ((cartSpringNominal x₁ u - cartSpringNominal x₂ u) 1)]
      have hcoord : |(cartSpringNominal x₁ u - cartSpringNominal x₂ u) 0| +
          |(cartSpringNominal x₁ u - cartSpringNominal x₂ u) 1| ≤ 23 * ‖x₁ - x₂‖ := by
        have h1 : |(cartSpringNominal x₁ u - cartSpringNominal x₂ u) 0| +
            |(cartSpringNominal x₁ u - cartSpringNominal x₂ u) 1| ≤
            16 * (|(x₁ - x₂) 0| + |(x₁ - x₂) 1|) := by
          linarith [abs_nonneg ((x₁ - x₂) 1)]
        have h2 : 16 * Real.sqrt 2 ≤ 23 := by
          nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have h3 : 16 * (Real.sqrt 2 * ‖x₁ - x₂‖) ≤ 23 * ‖x₁ - x₂‖ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        linarith [abs_sum_le_sqrt_two_mul_norm (x₁ - x₂)]
      exact hnorm_le.trans hcoord
    have hw_bound : ‖w‖ ≤ Real.sqrt 2 * ‖WithLp.ofLp w‖ := by
      have hw0 : |w 0| ≤ ‖WithLp.ofLp w‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp w) 0
      have hw1 : |w 1| ≤ ‖WithLp.ofLp w‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (WithLp.ofLp w) 1
      have hsq : ‖w‖ ^ 2 ≤ (Real.sqrt 2 * ‖WithLp.ofLp w‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), norm_sq_fin_two]
        nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), sq_abs (w 0), sq_abs (w 1)]
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hnom_bound hw_bound)

/-- The Gaussian RBF kernel with $\sigma = 0.8$ is universal on `cartStateSet`. -/
theorem cartSpring_isUniversalKernel_gaussianRBF :
    IsUniversalKernel (fun a b : ↥cartStateSet ↦ gaussianRBFKernel cartKernelSigma a.1 b.1) :=
  isUniversalKernel_gaussianRBFKernel_subtype (by norm_num [cartKernelSigma_def])
    (isCompact_stateHypercube _ _)
    (interior_stateHypercube_nonempty fun _ ↦ ⟨by norm_num, by norm_num⟩)

/-! ### 3. Section 5 Formalization Counterexamples -/

private noncomputable def quadFormFDeriv (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (2 * a * x 0 + 2 * b * x 1) • EuclideanSpace.proj 0 +
    (2 * b * x 0 + 2 * c * x 1) • EuclideanSpace.proj 1

private lemma hasFDerivAt_quadForm (a b c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ a * z 0 ^ 2 + 2 * b * z 0 * z 1 + c * z 1 ^ 2)
      (quadFormFDeriv a b c x) x := by
  have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have ht0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ a * z 0 ^ 2)
      ((2 * a * x 0) • EuclideanSpace.proj (𝕜 := ℝ) 0) x := by
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 0)
        (x 0 • EuclideanSpace.proj (𝕜 := ℝ) 0 + x 0 • EuclideanSpace.proj (𝕜 := ℝ) 0) x :=
      hp0.mul hp0
    simpa only [sq] using (hsq.const_mul a).congr_fderiv (by ext v; simp; ring)
  have ht01 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * b * z 0 * z 1)
      ((2 * b * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * b * x 0) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1)
        (x 1 • EuclideanSpace.proj (𝕜 := ℝ) 0 + x 0 • EuclideanSpace.proj (𝕜 := ℝ) 1) x :=
      (hp0.mul hp1).congr_fderiv (by ext v; simp; ring)
    simpa only [mul_assoc] using (hmul.const_mul (2 * b)).congr_fderiv (by ext v; simp; ring)
  have ht1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ c * z 1 ^ 2)
      ((2 * c * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 * z 1)
        (x 1 • EuclideanSpace.proj (𝕜 := ℝ) 1 + x 1 • EuclideanSpace.proj (𝕜 := ℝ) 1) x :=
      hp1.mul hp1
    simpa only [sq] using (hsq.const_mul c).congr_fderiv (by ext v; simp; ring)
  refine ((ht0.add ht01).add ht1).congr_fderiv ?_
  ext v
  simp only [quadFormFDeriv, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma fderiv_quadForm_apply (a b c : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ a * z 0 ^ 2 + 2 * b * z 0 * z 1 + c * z 1 ^ 2)
        x v =
      (2 * a * x 0 + 2 * b * x 1) * v 0 + (2 * b * x 0 + 2 * c * x 1) * v 1 := by
  rw [(hasFDerivAt_quadForm a b c x).fderiv]
  simp [quadFormFDeriv, EuclideanSpace.proj, PiLp.proj_apply]

/-- **Erratum 1 (Assumption 1(A3) codomain)**: at `x = (-2, -2) ∈ cartStateSet`,
`u = -3 ∈ cartInputSet`, and `w = (0, -1/100) ∈ cartScalarDistSet ⊆ cartDistSet`,
`cartSpringField x u w` lies outside `cartStateSet`. -/
theorem cartSpring_not_mapsTo_stateSet :
    ∃ x ∈ cartStateSet, ∃ u ∈ cartInputSet, ∃ w ∈ cartScalarDistSet,
      w ∈ cartDistSet ∧ cartSpringField x u w ∉ cartStateSet := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, -2]
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-3]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -(1 / 100)]
  have hx : x ∈ cartStateSet := by intro i; fin_cases i <;> simp [x]
  have hu : u ∈ cartInputSet := by intro i; fin_cases i; simp [u]
  have hw_sc : w ∈ cartScalarDistSet := by simp [w, cartDistBound_def]
  refine ⟨x, hx, u, hu, w, hw_sc, cartScalarDistSet_subset_cartDistSet hw_sc, fun hmem ↦ ?_⟩
  have hcoord1 := (hmem 1).2
  have he2 : (27 / 10 : ℝ) ^ 2 < Real.exp 2 := by
    have he1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have h1 : cartSpringField x u w 1 = (4 / 3 : ℝ) * Real.exp 2 - 1259 / 900 := by
    simp only [cartSpringField_apply, PiLp.add_apply, cartSpringNominal_apply_one,
      springConst_def, cartMass_def, dampingCoeff_def, x, u, w, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_neg]
    ring
  rw [h1] at hcoord1
  linarith

/-- **Erratum 2 (Section 5 printed matrix `P`)**: with the printed off-diagonal entry `-2.2731`,
at `x₀ = (1/4, 0)` in the sublevel set `{x | cartPrintedTerminalCost x ≤ 1/2}`, the nominal
closed-loop Lie derivative `fderiv ℝ cartPrintedTerminalCost x₀ (cartSpringNominal x₀
(cartFeedback x₀))` is strictly positive, violating `IsContinuousTerminalCostOn`. -/
theorem cartSpring_printedP_lyapunov_fails :
    ∃ x₀ : EuclideanSpace ℝ (Fin 2), cartPrintedTerminalCost x₀ ≤ 1 / 2 ∧
      x₀ ∈ cartStateSet ∧ cartFeedback x₀ ∈ cartInputSet ∧
      0 < fderiv ℝ cartPrintedTerminalCost x₀ (cartSpringNominal x₀ (cartFeedback x₀)) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 0]
  have hx₀0 : x₀ 0 = 1 / 4 := rfl
  have hx₀1 : x₀ 1 = 0 := rfl
  refine ⟨x₀, ?_, ?_, ?_, ?_⟩
  · simp only [cartPrintedTerminalCost_apply, hx₀0, hx₀1]; norm_num
  · intro i; fin_cases i <;> simp [x₀]; norm_num
  · intro i; fin_cases i; simp only [cartFeedback_apply, hx₀0, hx₀1, mem_Icc]; norm_num
  · have heq : cartPrintedTerminalCost = fun z : EuclideanSpace ℝ (Fin 2) ↦
        (50511 / 10000 : ℝ) * z 0 ^ 2 + 2 * (-(22731 / 10000 : ℝ)) * z 0 * z 1 +
          (24586 / 10000 : ℝ) * z 1 ^ 2 := by
      ext z; simp only [cartPrintedTerminalCost_apply]; ring
    rw [heq, fderiv_quadForm_apply]
    have hv1 : cartSpringNominal x₀ (cartFeedback x₀) 1 =
        -(1 / 6 : ℝ) * Real.exp (-(1 / 4 : ℝ)) - 4699 / 8000 := by
      simp only [cartSpringNominal_apply_one, cartFeedback_apply, springConst_def, cartMass_def,
        dampingCoeff_def, hx₀0, hx₀1]
      ring
    simp only [hx₀0, hx₀1, cartSpringNominal_apply_zero, hv1]
    nlinarith [Real.exp_pos (-(1 / 4 : ℝ))]

/-! ### 4. Corrected Terminal Cost, RCI Invariance, and Monotonicity in `μ` and `T` -/

/-- Quadratic class-$\mathcal{K}_\infty$ equivalence `(1/2) ‖x‖² ≤ Φ_+(x) ≤ 7 ‖x‖²` for
`cartCorrectedTerminalCost`. -/
theorem cartCorrectedTerminalCost_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ cartCorrectedTerminalCost x ∧
      cartCorrectedTerminalCost x ≤ 7 * ‖x‖ ^ 2 := by
  rw [norm_sq_fin_two]
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ (45511 * x 0 + 22731 * x 1) ^ 2 + 374680085 * x 1 ^ 2 := by positivity
    have hid : 45511 * (10000 * (cartCorrectedTerminalCost x - (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2))) =
        (45511 * x 0 + 22731 * x 1) ^ 2 + 374680085 * x 1 ^ 2 := by
      rw [cartCorrectedTerminalCost_apply]; ring
    linarith
  · have hnn : 0 ≤ (19489 * x 0 - 22731 * x 1) ^ 2 + 368375085 * x 1 ^ 2 := by positivity
    have hid : 19489 * (10000 * (7 * (x 0 ^ 2 + x 1 ^ 2) - cartCorrectedTerminalCost x)) =
        (19489 * x 0 - 22731 * x 1) ^ 2 + 368375085 * x 1 ^ 2 := by
      rw [cartCorrectedTerminalCost_apply]; ring
    linarith

/-- For `μ ≤ 1`, the ellipsoidal terminal set `cartTerminalSet μ` is contained in `cartStateSet`. -/
theorem cartTerminalSet_subset_stateSet {μ : ℝ} (hμ : μ ≤ 1) :
    cartTerminalSet μ ⊆ cartStateSet := by
  intro x hx
  have hnorm : x 0 ^ 2 + x 1 ^ 2 ≤ 2 := by
    have hlow := (cartCorrectedTerminalCost_bounds x).1
    rw [norm_sq_fin_two] at hlow
    linarith [mem_cartTerminalSet_iff.mp hx]
  intro i
  fin_cases i
  · have hsq : x 0 ^ 2 ≤ 2 ^ 2 := by linarith [sq_nonneg (x 1)]
    exact abs_le_of_sq_le_sq' hsq (by norm_num)
  · have hsq : x 1 ^ 2 ≤ 2 ^ 2 := by linarith [sq_nonneg (x 0)]
    exact abs_le_of_sq_le_sq' hsq (by norm_num)

/-- For `μ ≤ 9/10`, the local feedback `cartFeedback x` lies in `cartInputSet` on
`cartTerminalSet μ` (covering both `μ = 0.5` and `μ = 0.9` in Section 5). -/
theorem cartFeedback_mem_inputSet {μ : ℝ} (hμ : μ ≤ 9 / 10) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ cartTerminalSet μ) : cartFeedback x ∈ cartInputSet := by
  have hquad : ((42291 / 10000 : ℝ) * x 0 + (48551 / 10000 : ℝ) * x 1) ^ 2 ≤
      10 * cartCorrectedTerminalCost x := by
    have hnn : 0 ≤ (3262571319 * x 0 + 219829659 * x 1) ^ 2 +
        282500954536500000 * x 1 ^ 2 := by positivity
    have hid : 3262571319 * (100000000 * (10 * cartCorrectedTerminalCost x -
          ((42291 / 10000 : ℝ) * x 0 + (48551 / 10000 : ℝ) * x 1) ^ 2)) =
        (3262571319 * x 0 + 219829659 * x 1) ^ 2 + 282500954536500000 * x 1 ^ 2 := by
      rw [cartCorrectedTerminalCost_apply]; ring
    linarith
  have hsq : (-(42291 / 10000 : ℝ) * x 0 - (48551 / 10000 : ℝ) * x 1) ^ 2 ≤ 3 ^ 2 := by
    have heq : (-(42291 / 10000 : ℝ) * x 0 - (48551 / 10000 : ℝ) * x 1) ^ 2 =
        ((42291 / 10000 : ℝ) * x 0 + (48551 / 10000 : ℝ) * x 1) ^ 2 := by ring
    rw [heq]
    linarith [mem_cartTerminalSet_iff.mp hx]
  intro i; fin_cases i
  simpa only [cartFeedback_apply, mem_Icc] using abs_le_of_sq_le_sq' hsq (by norm_num)

private lemma cartCorrectedTerminalCost_contDiff : ContDiff ℝ 1 cartCorrectedTerminalCost := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦
    (hasFDerivAt_quadForm (50511 / 10000) (22731 / 10000) (24586 / 10000) x).differentiableAt,
    ?_⟩
  have hfun : fderiv ℝ cartCorrectedTerminalCost =
      quadFormFDeriv (50511 / 10000) (22731 / 10000) (24586 / 10000) := by
    ext x v
    exact (hasFDerivAt_quadForm (50511 / 10000) (22731 / 10000) (24586 / 10000) x).fderiv ▸ rfl
  rw [hfun]
  unfold quadFormFDeriv
  fun_prop

private lemma exp_neg_sub_one_le_on_half {s : ℝ} (hs : |s| ≤ 1 / 2) :
    |Real.exp (-s) - 1| ≤ (5 / 3 : ℝ) * |s| := by
  have hmem : s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := abs_le.mp hs
  have h0 : (0 : ℝ) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hderiv : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivWithinAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t))
        (Icc (-(1 / 2 : ℝ)) (1 / 2)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    exact h1.hasDerivWithinAt
  have hehalf : Real.exp (1 / 2 : ℝ) ≤ 5 / 3 := by
    have he1 : Real.exp 1 < 25 / 9 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hbound : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), ‖-Real.exp (-t)‖ ≤ 5 / 3 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr (by linarith [ht.1])).trans hehalf
  have hmv := (convex_Icc (-(1 / 2 : ℝ)) (1 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound h0 hmem
  simpa [Real.norm_eq_abs] using hmv

private lemma continuous_cartFeedback : Continuous cartFeedback := by
  change Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
    WithLp.toLp 2 (fun _ : Fin 1 ↦ -(42291 / 10000 : ℝ) * x 0 - (48551 / 10000 : ℝ) * x 1))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
    (continuous_const.mul (PiLp.continuous_apply 2 _ 0)).sub
      (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))

private lemma cartCorrectedTerminalCost_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ cartCorrectedTerminalCost x := by
  have h := (cartCorrectedTerminalCost_bounds x).1
  linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖x‖)]

private lemma cartCorrectedTerminalCost_nonlin_le {x : EuclideanSpace ℝ (Fin 2)}
    (hhigh : cartCorrectedTerminalCost x ≤ 3 / 5) :
    (2 * (22731 / 10000 : ℝ) * x 0 + 2 * (24586 / 10000 : ℝ) * x 1) *
      ((2 / 3 : ℝ) * (1 - Real.exp (-x 0)) * x 0) ≤ cartCorrectedTerminalCost x := by
  let V := cartCorrectedTerminalCost x
  have hV_nonneg : 0 ≤ V := cartCorrectedTerminalCost_nonneg x
  let g1 : ℝ := 2 * (22731 / 10000 : ℝ) * x 0 + 2 * (24586 / 10000 : ℝ) * x 1
  have hx0_sq : x 0 ^ 2 ≤ (7 / 20 : ℝ) * V := by
    have hnn : 0 ≤ (153577 * x 0 + 159117 * x 1) ^ 2 + 1112689165 * x 1 ^ 2 := by positivity
    have hid : 153577 * (200000 * ((7 / 20 : ℝ) * V - x 0 ^ 2)) =
        (153577 * x 0 + 159117 * x 1) ^ 2 + 1112689165 * x 1 ^ 2 := by
      dsimp only [V]; rw [cartCorrectedTerminalCost_apply]; ring
    linarith
  have hx0_half : |x 0| ≤ 1 / 2 := by
    have hsq : x 0 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
  have hg1_sq : g1 ^ 2 ≤ 10 * V := by
    have hnn : 0 ≤ (746076639 * x 0 + 9410634 * x 1) ^ 2 +
        7505458629750000 * x 1 ^ 2 := by positivity
    have hid : 746076639 * (25000000 * (10 * V - g1 ^ 2)) =
        (746076639 * x 0 + 9410634 * x 1) ^ 2 + 7505458629750000 * x 1 ^ 2 := by
      dsimp only [g1, V]; rw [cartCorrectedTerminalCost_apply]; ring
    linarith
  have h1me : |1 - Real.exp (-x 0)| ≤ (5 / 3 : ℝ) * |x 0| := by
    rw [abs_sub_comm]; exact exp_neg_sub_one_le_on_half hx0_half
  have hprod_sq : (g1 * ((2 / 3 : ℝ) * (1 - Real.exp (-x 0)) * x 0)) ^ 2 ≤ V ^ 2 := by
    have habs : |g1 * ((2 / 3 : ℝ) * (1 - Real.exp (-x 0)) * x 0)| ≤
        |g1| * ((10 / 9 : ℝ) * x 0 ^ 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      have hstep : |g1| * ((2 / 3 : ℝ) * |1 - Real.exp (-x 0)| * |x 0|) ≤
          |g1| * ((2 / 3 : ℝ) * ((5 / 3 : ℝ) * |x 0|) * |x 0|) := by
        gcongr
      have hsq0 : |x 0| * |x 0| = x 0 ^ 2 := by rw [← sq, sq_abs]
      have hrew : |g1| * ((2 / 3 : ℝ) * ((5 / 3 : ℝ) * |x 0|) * |x 0|) =
          |g1| * ((10 / 9 : ℝ) * x 0 ^ 2) := by
        calc _ = |g1| * ((10 / 9 : ℝ) * (|x 0| * |x 0|)) := by ring
          _ = |g1| * ((10 / 9 : ℝ) * x 0 ^ 2) := by rw [hsq0]
      linarith
    have hsq1 : (g1 * ((2 / 3 : ℝ) * (1 - Real.exp (-x 0)) * x 0)) ^ 2 ≤
        g1 ^ 2 * ((10 / 9 : ℝ) * x 0 ^ 2) ^ 2 := by
      calc (g1 * ((2 / 3 : ℝ) * (1 - Real.exp (-x 0)) * x 0)) ^ 2
        _ = |g1 * ((2 / 3 : ℝ) * (1 - Real.exp (-x 0)) * x 0)| ^ 2 := (sq_abs _).symm
        _ ≤ (|g1| * ((10 / 9 : ℝ) * x 0 ^ 2)) ^ 2 := by gcongr
        _ = g1 ^ 2 * ((10 / 9 : ℝ) * x 0 ^ 2) ^ 2 := by rw [mul_pow, sq_abs]
    have hsq2 : g1 ^ 2 * ((10 / 9 : ℝ) * x 0 ^ 2) ^ 2 ≤
        (10 * V) * ((10 / 9 : ℝ) * ((7 / 20 : ℝ) * V)) ^ 2 := by
      gcongr
    nlinarith [sq_nonneg V]
  exact (abs_le_of_sq_le_sq' hprod_sq hV_nonneg).2

private lemma cartCorrectedTerminalCost_grad_sq_le (x : EuclideanSpace ℝ (Fin 2)) :
    (2 * (50511 / 10000 : ℝ) * x 0 + 2 * (22731 / 10000 : ℝ) * x 1) ^ 2 +
      (2 * (22731 / 10000 : ℝ) * x 0 + 2 * (24586 / 10000 : ℝ) * x 1) ^ 2 ≤
      36 * cartCorrectedTerminalCost x := by
  have hnn : 0 ≤ (1477930518 * x 0 + 338760093 * x 1) ^ 2 +
      1498506574061007225 * x 1 ^ 2 := by positivity
  have hid : 1477930518 * (25000000 * (36 * cartCorrectedTerminalCost x -
        ((2 * (50511 / 10000 : ℝ) * x 0 + 2 * (22731 / 10000 : ℝ) * x 1) ^ 2 +
          (2 * (22731 / 10000 : ℝ) * x 0 + 2 * (24586 / 10000 : ℝ) * x 1) ^ 2))) =
      (1477930518 * x 0 + 338760093 * x 1) ^ 2 + 1498506574061007225 * x 1 ^ 2 := by
    rw [cartCorrectedTerminalCost_apply]; ring
  linarith

/-- **Strict Lyapunov decay on the collar `2/125 ≤ Φ_+(x) ≤ 3/5`**: for every disturbance
`w ∈ cartDistSet`,
`fderiv ℝ cartCorrectedTerminalCost x (cartSpringField x (cartFeedback x) w) ≤ 0`. -/
theorem cartCorrectedTerminalCost_fderiv_decay {x w : EuclideanSpace ℝ (Fin 2)}
    (hlow : 2 / 125 ≤ cartCorrectedTerminalCost x)
    (hhigh : cartCorrectedTerminalCost x ≤ 3 / 5) (hw : w ∈ cartDistSet) :
    fderiv ℝ cartCorrectedTerminalCost x (cartSpringField x (cartFeedback x) w) ≤ 0 := by
  let V := cartCorrectedTerminalCost x
  let g0 : ℝ := 2 * (50511 / 10000 : ℝ) * x 0 + 2 * (22731 / 10000 : ℝ) * x 1
  let g1 : ℝ := 2 * (22731 / 10000 : ℝ) * x 0 + 2 * (24586 / 10000 : ℝ) * x 1
  let linVal : ℝ :=
    g0 * x 1 + g1 * (-(18097 / 6000 : ℝ) * x 0 - (17017 / 6000 : ℝ) * x 1)
  let nonlinVal : ℝ := g1 * ((2 / 3 : ℝ) * (1 - Real.exp (-x 0)) * x 0)
  let distVal : ℝ := g0 * w 0 + g1 * w 1
  have hfderiv_eq :
      fderiv ℝ cartCorrectedTerminalCost x (cartSpringField x (cartFeedback x) w) =
        linVal + nonlinVal + distVal := by
    change fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (50511 / 10000 : ℝ) * z 0 ^ 2 + 2 * (22731 / 10000 : ℝ) * z 0 * z 1 +
        (24586 / 10000 : ℝ) * z 1 ^ 2) x (cartSpringField x (cartFeedback x) w) =
      linVal + nonlinVal + distVal
    rw [fderiv_quadForm_apply]
    simp only [cartSpringField_apply, PiLp.add_apply, cartSpringNominal_apply_zero,
      cartSpringNominal_apply_one, cartFeedback_apply, springConst_def, cartMass_def,
      dampingCoeff_def, linVal, nonlinVal, distVal, g0, g1]
    ring
  have hlin : linVal ≤ -(3 / 2 : ℝ) * V := by
    have hnn : 0 ≤ (368126814 * x 0 + 324101269 * x 1) ^ 2 +
        21120552388147775 * x 1 ^ 2 := by positivity
    have hid : 368126814 * (60000000 * (-(3 / 2 : ℝ) * V - linVal)) =
        (368126814 * x 0 + 324101269 * x 1) ^ 2 + 21120552388147775 * x 1 ^ 2 := by
      dsimp only [linVal, g0, g1, V]; rw [cartCorrectedTerminalCost_apply]; ring
    linarith
  have hnonlin : nonlinVal ≤ V := cartCorrectedTerminalCost_nonlin_le hhigh
  have hdist : distVal ≤ (1 / 2 : ℝ) * V := by
    have hg_sq : g0 ^ 2 + g1 ^ 2 ≤ 36 * V := cartCorrectedTerminalCost_grad_sq_le x
    have hw_sq : w 0 ^ 2 + w 1 ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      have hwn := mem_cartDistSet_iff.mp hw
      rw [cartDistBound_def] at hwn
      rw [← norm_sq_fin_two]
      nlinarith [norm_nonneg w]
    have hcs : distVal ^ 2 ≤ (g0 ^ 2 + g1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by
      dsimp only [distVal]
      nlinarith [sq_nonneg (g0 * w 1 - g1 * w 0)]
    have hsq : distVal ^ 2 ≤ ((1 / 2 : ℝ) * V) ^ 2 := by
      have h1 : (g0 ^ 2 + g1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) ≤ (36 * V) * (1 / 100 : ℝ) ^ 2 := by
        gcongr
      nlinarith [hlow]
    exact (abs_le_of_sq_le_sq' hsq (by linarith [hlow])).2
  rw [hfderiv_eq]
  linarith

/-- `cartCorrectedTerminalCost` satisfies the continuous-time terminal-cost Assumption 3
(`IsContinuousTerminalCostOn`) with `cartStageCost` and `cartFeedback` on `cartTerminalSet μ`
for every `μ ≤ 1 / 2`. -/
theorem cartSpring_isContinuousTerminalCostOn {μ : ℝ} (hμ : μ ≤ 1 / 2) :
    IsContinuousTerminalCostOn cartSpringNominal cartStageCost cartCorrectedTerminalCost
      (cartTerminalSet μ) (fun r ↦ (1 / 2 : ℝ) * r ^ 2) (fun r ↦ 7 * r ^ 2)
      cartFeedback 15 := by
  refine ⟨(ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num),
    (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num),
    continuous_cartFeedback, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · ext i; simp [cartFeedback_apply]
  · intro x _
    exact (hasFDerivAt_quadForm (50511 / 10000) (22731 / 10000) (24586 / 10000) x).differentiableAt
  · intro x _
    exact cartCorrectedTerminalCost_bounds x
  · intro x₁ hx₁ x₂ hx₂
    let p0 : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ (50511 / 10000 : ℝ) * z 0 + (22731 / 10000 : ℝ) * z 1
    let p1 : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z ↦ (22731 / 10000 : ℝ) * z 0 + (24586 / 10000 : ℝ) * z 1
    have hdiff : cartCorrectedTerminalCost x₁ - cartCorrectedTerminalCost x₂ =
        (p0 x₁ * (x₁ 0 - x₂ 0) + p1 x₁ * (x₁ 1 - x₂ 1)) +
          (p0 x₂ * (x₁ 0 - x₂ 0) + p1 x₂ * (x₁ 1 - x₂ 1)) := by
      simp only [cartCorrectedTerminalCost_apply, p0, p1]; ring
    have hpair : ∀ z ∈ cartTerminalSet μ,
        |p0 z * (x₁ 0 - x₂ 0) + p1 z * (x₁ 1 - x₂ 1)| ≤ 3 * ‖x₁ - x₂‖ := by
      intro z hz
      have hgsq : 4 * (p0 z ^ 2 + p1 z ^ 2) ≤ 36 * cartCorrectedTerminalCost z := by
        have h := cartCorrectedTerminalCost_grad_sq_le z
        have heq : (2 * (50511 / 10000 : ℝ) * z 0 + 2 * (22731 / 10000 : ℝ) * z 1) ^ 2 +
            (2 * (22731 / 10000 : ℝ) * z 0 + 2 * (24586 / 10000 : ℝ) * z 1) ^ 2 =
            4 * (p0 z ^ 2 + p1 z ^ 2) := by
          dsimp only [p0, p1]; ring
        linarith
      have hpsq : p0 z ^ 2 + p1 z ^ 2 ≤ 9 := by
        have hzV : cartCorrectedTerminalCost z ≤ 1 / 2 :=
          (mem_cartTerminalSet_iff.mp hz).trans hμ
        linarith
      have hdsq : (x₁ 0 - x₂ 0) ^ 2 + (x₁ 1 - x₂ 1) ^ 2 = ‖x₁ - x₂‖ ^ 2 := by
        rw [norm_sq_fin_two]; simp [PiLp.sub_apply]
      have hcs : (p0 z * (x₁ 0 - x₂ 0) + p1 z * (x₁ 1 - x₂ 1)) ^ 2 ≤
          (p0 z ^ 2 + p1 z ^ 2) * ((x₁ 0 - x₂ 0) ^ 2 + (x₁ 1 - x₂ 1) ^ 2) := by
        nlinarith [sq_nonneg (p0 z * (x₁ 1 - x₂ 1) - p1 z * (x₁ 0 - x₂ 0))]
      have hsq : (p0 z * (x₁ 0 - x₂ 0) + p1 z * (x₁ 1 - x₂ 1)) ^ 2 ≤
          (3 * ‖x₁ - x₂‖) ^ 2 := by
        rw [hdsq] at hcs
        nlinarith [sq_nonneg ‖x₁ - x₂‖]
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))
    rw [hdiff]
    calc |(p0 x₁ * (x₁ 0 - x₂ 0) + p1 x₁ * (x₁ 1 - x₂ 1)) +
            (p0 x₂ * (x₁ 0 - x₂ 0) + p1 x₂ * (x₁ 1 - x₂ 1))|
      _ ≤ |p0 x₁ * (x₁ 0 - x₂ 0) + p1 x₁ * (x₁ 1 - x₂ 1)| +
            |p0 x₂ * (x₁ 0 - x₂ 0) + p1 x₂ * (x₁ 1 - x₂ 1)| := abs_add_le _ _
      _ ≤ 3 * ‖x₁ - x₂‖ + 3 * ‖x₁ - x₂‖ := add_le_add (hpair x₁ hx₁) (hpair x₂ hx₂)
      _ ≤ 15 * ‖x₁ - x₂‖ := by linarith [norm_nonneg (x₁ - x₂)]
  · intro x hx
    let V := cartCorrectedTerminalCost x
    let g0 : ℝ := 2 * (50511 / 10000 : ℝ) * x 0 + 2 * (22731 / 10000 : ℝ) * x 1
    let g1 : ℝ := 2 * (22731 / 10000 : ℝ) * x 0 + 2 * (24586 / 10000 : ℝ) * x 1
    let linVal : ℝ :=
      g0 * x 1 + g1 * (-(18097 / 6000 : ℝ) * x 0 - (17017 / 6000 : ℝ) * x 1)
    let nonlinVal : ℝ := g1 * ((2 / 3 : ℝ) * (1 - Real.exp (-x 0)) * x 0)
    let stageVal : ℝ := cartStageCost x (cartFeedback x)
    have hfderiv_eq :
        fderiv ℝ cartCorrectedTerminalCost x (cartSpringNominal x (cartFeedback x)) =
          linVal + nonlinVal := by
      change fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (50511 / 10000 : ℝ) * z 0 ^ 2 + 2 * (22731 / 10000 : ℝ) * z 0 * z 1 +
          (24586 / 10000 : ℝ) * z 1 ^ 2) x (cartSpringNominal x (cartFeedback x)) =
        linVal + nonlinVal
      rw [fderiv_quadForm_apply]
      simp only [cartSpringNominal_apply_zero, cartSpringNominal_apply_one, cartFeedback_apply,
        springConst_def, cartMass_def, dampingCoeff_def, linVal, nonlinVal, g0, g1]
      ring
    have hlin_stage : linVal + stageVal ≤ -V := by
      have hnn : 0 ≤ (17617404657 * x 0 + 13454902427 * x 1) ^ 2 +
          8387889693869187500 * x 1 ^ 2 := by positivity
      have hid : 17617404657 * (3000000000 * (-V - linVal - stageVal)) =
          (17617404657 * x 0 + 13454902427 * x 1) ^ 2 +
            8387889693869187500 * x 1 ^ 2 := by
        dsimp only [linVal, stageVal, g0, g1, V]
        simp only [cartCorrectedTerminalCost_apply, cartStageCost_apply, cartFeedback_apply]
        ring
      linarith
    have hnonlin : nonlinVal ≤ V :=
      cartCorrectedTerminalCost_nonlin_le (by linarith [mem_cartTerminalSet_iff.mp hx])
    rw [hfderiv_eq]
    dsimp only [stageVal] at hlin_stage
    linarith

private noncomputable def clampTwo (s : ℝ) : ℝ := max (-2) (min 2 s)

private lemma clampTwo_mem_Icc (s : ℝ) : clampTwo s ∈ Icc (-2 : ℝ) 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampTwo_eq_self {s : ℝ} (hs : s ∈ Icc (-2 : ℝ) 2) : clampTwo s = s := by
  dsimp only [clampTwo]
  rw [min_eq_right hs.2, max_eq_right hs.1]

private lemma clampTwo_sub_le (s₁ s₂ : ℝ) : clampTwo s₁ - clampTwo s₂ ≤ |s₁ - s₂| := by
  dsimp only [clampTwo]
  have hm : min 2 s₁ - min 2 s₂ ≤ |s₁ - s₂| := by
    rcases le_total 2 s₁ with h21 | h12 <;> rcases le_total 2 s₂ with h22 | h2s
    · simp [min_eq_left h21, min_eq_left h22]
    · rw [min_eq_left h21, min_eq_right h2s]; linarith [le_abs_self (s₁ - s₂)]
    · rw [min_eq_right h12, min_eq_left h22]; linarith [neg_le_abs (s₁ - s₂)]
    · rw [min_eq_right h12, min_eq_right h2s]; exact le_abs_self _
  rcases le_total (-2) (min 2 s₁) with ha | hb
  · rw [max_eq_right ha]; exact (sub_le_sub_left (le_max_right _ _) _).trans hm
  · rw [max_eq_left hb]; linarith [le_max_left (-2 : ℝ) (min 2 s₂), abs_nonneg (s₁ - s₂)]

private lemma abs_clampTwo_sub_le (s₁ s₂ : ℝ) : |clampTwo s₁ - clampTwo s₂| ≤ |s₁ - s₂| :=
  abs_le.mpr ⟨by rw [abs_sub_comm]; linarith [clampTwo_sub_le s₂ s₁], clampTwo_sub_le s₁ s₂⟩

private noncomputable def cartClosedLoopTrunc (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ
    (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 1 else
    -(springConst / cartMass) * Real.exp (-clampTwo (x 0)) * clampTwo (x 0) -
      (dampingCoeff / cartMass) * x 1 + cartFeedback x 0 / cartMass)

private lemma cartClosedLoopTrunc_eq_nominal {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ cartStateSet) :
    cartClosedLoopTrunc x = cartSpringNominal x (cartFeedback x) := by
  ext i; fin_cases i
  · rfl
  · simp only [cartClosedLoopTrunc, clampTwo_eq_self (hx 0)]
    rfl

private lemma cartClosedLoopTrunc_lipschitz :
    ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2), ‖cartClosedLoopTrunc
        x₁ - cartClosedLoopTrunc x₂‖ ≤ 30 * ‖x₁ - x₂‖ := by
  intro x₁ x₂
  have hc0 : |(cartClosedLoopTrunc x₁ - cartClosedLoopTrunc x₂) 0| = |(x₁ - x₂) 1| := by
    simp [cartClosedLoopTrunc, PiLp.sub_apply]
  have hc1_eq : (cartClosedLoopTrunc x₁ - cartClosedLoopTrunc x₂) 1 =
      -(2 / 3 : ℝ) * (Real.exp (-clampTwo (x₁ 0)) * clampTwo (x₁ 0) -
        Real.exp (-clampTwo (x₂ 0)) * clampTwo (x₂ 0)) -
      (42291 / 18000 : ℝ) * (x₁ 0 - x₂ 0) - (17017 / 6000 : ℝ) * (x₁ 1 - x₂ 1) := by
    simp only [cartClosedLoopTrunc, PiLp.sub_apply, cartFeedback_apply, springConst_def,
      cartMass_def, dampingCoeff_def, one_ne_zero, ↓reduceIte]
    ring
  have hc1 : |(cartClosedLoopTrunc x₁ - cartClosedLoopTrunc x₂) 1| ≤
      19 * |(x₁ - x₂) 0| + 3 * |(x₁ - x₂) 1| := by
    rw [hc1_eq]
    have habs1 : |-(2 / 3 : ℝ)| = 2 / 3 := by norm_num
    have habs2 : |(42291 / 18000 : ℝ)| = 42291 / 18000 := by norm_num
    have habs3 : |(17017 / 6000 : ℝ)| = 17017 / 6000 := by norm_num
    have h1 := exp_neg_mul_lipschitz_on_Icc (clampTwo_mem_Icc (x₁ 0)) (clampTwo_mem_Icc (x₂ 0))
    have h2 := abs_clampTwo_sub_le (x₁ 0) (x₂ 0)
    have ht1 : |-(2 / 3 : ℝ) * (Real.exp (-clampTwo (x₁ 0)) * clampTwo (x₁ 0) -
        Real.exp (-clampTwo (x₂ 0)) * clampTwo (x₂ 0)) -
        (42291 / 18000 : ℝ) * (x₁ 0 - x₂ 0) - (17017 / 6000 : ℝ) * (x₁ 1 - x₂ 1)| ≤
        (2 / 3 : ℝ) * |Real.exp (-clampTwo (x₁ 0)) * clampTwo (x₁ 0) -
          Real.exp (-clampTwo (x₂ 0)) * clampTwo (x₂ 0)| +
          (42291 / 18000 : ℝ) * |x₁ 0 - x₂ 0| + (17017 / 6000 : ℝ) * |x₁ 1 - x₂ 1| := by
      calc _ ≤ |-(2 / 3 : ℝ) * (Real.exp (-clampTwo (x₁ 0)) * clampTwo (x₁ 0) -
              Real.exp (-clampTwo (x₂ 0)) * clampTwo (x₂ 0)) -
              (42291 / 18000 : ℝ) * (x₁ 0 - x₂ 0)| +
              |(17017 / 6000 : ℝ) * (x₁ 1 - x₂ 1)| := abs_sub _ _
        _ ≤ |-(2 / 3 : ℝ) * (Real.exp (-clampTwo (x₁ 0)) * clampTwo (x₁ 0) -
              Real.exp (-clampTwo (x₂ 0)) * clampTwo (x₂ 0))| +
              |(42291 / 18000 : ℝ) * (x₁ 0 - x₂ 0)| +
              |(17017 / 6000 : ℝ) * (x₁ 1 - x₂ 1)| := by gcongr; exact abs_sub _ _
        _ = (2 / 3 : ℝ) * |Real.exp (-clampTwo (x₁ 0)) * clampTwo (x₁ 0) -
              Real.exp (-clampTwo (x₂ 0)) * clampTwo (x₂ 0)| +
              (42291 / 18000 : ℝ) * |x₁ 0 - x₂ 0| + (17017 / 6000 : ℝ) * |x₁ 1 - x₂ 1| := by
            rw [abs_mul, habs1, abs_mul, habs2, abs_mul, habs3]
    simp only [PiLp.sub_apply]
    linarith [abs_nonneg (x₁ 0 - x₂ 0), abs_nonneg (x₁ 1 - x₂ 1)]
  have hnorm_le : ‖cartClosedLoopTrunc x₁ - cartClosedLoopTrunc x₂‖ ≤
      |(cartClosedLoopTrunc x₁ - cartClosedLoopTrunc x₂) 0| +
        |(cartClosedLoopTrunc x₁ - cartClosedLoopTrunc x₂) 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg ((cartClosedLoopTrunc x₁ - cartClosedLoopTrunc x₂) 0),
      abs_nonneg ((cartClosedLoopTrunc x₁ - cartClosedLoopTrunc x₂) 1),
      sq_abs ((cartClosedLoopTrunc x₁ - cartClosedLoopTrunc x₂) 0),
      sq_abs ((cartClosedLoopTrunc x₁ - cartClosedLoopTrunc x₂) 1)]
  have hsum : |(cartClosedLoopTrunc x₁ - cartClosedLoopTrunc x₂) 0| +
      |(cartClosedLoopTrunc x₁ - cartClosedLoopTrunc x₂) 1| ≤
      19 * (|(x₁ - x₂) 0| + |(x₁ - x₂) 1|) := by
    linarith [abs_nonneg ((x₁ - x₂) 0), abs_nonneg ((x₁ - x₂) 1)]
  have hsq2 : 19 * Real.sqrt 2 ≤ 30 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmul_le : 19 * (Real.sqrt 2 * ‖x₁ - x₂‖) ≤ 30 * ‖x₁ - x₂‖ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsq2 (norm_nonneg _)
  calc ‖cartClosedLoopTrunc x₁ - cartClosedLoopTrunc x₂‖
    _ ≤ 19 * (|(x₁ - x₂) 0| + |(x₁ - x₂) 1|) := hnorm_le.trans hsum
    _ ≤ 19 * (Real.sqrt 2 * ‖x₁ - x₂‖) := by gcongr; exact abs_sum_le_sqrt_two_mul_norm _
    _ ≤ 30 * ‖x₁ - x₂‖ := hmul_le

private lemma cartPerturbedClosedLoop_exists {μ T : ℝ} (hμ_low : 1 / 50 ≤ μ)
    (hμ_high : μ ≤ 1 / 2) (hT : 0 ≤ T) {x₀ w₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : x₀ ∈ cartTerminalSet μ) (hw₀ : w₀ ∈ cartDistSet) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPerturbedTrajectoryOn cartSpringField T x₀ x (fun t ↦ cartFeedback (x t)) (fun _ ↦ w₀) ∧
        ∀ t ∈ Icc 0 T, x t ∈ cartTerminalSet μ := by
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by norm_num) hμ_low
  have hsubX : cartTerminalSet μ ⊆ cartStateSet := cartTerminalSet_subset_stateSet (by linarith)
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ cartClosedLoopTrunc z + w₀
  have hg_lip : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin 2), ‖g z₁ - g z₂‖ ≤ 30 * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    simpa only [g, add_sub_add_right_eq_sub] using cartClosedLoopTrunc_lipschitz z₁ z₂
  have hg_cont : Continuous g :=
    Metric.continuous_iff.mpr fun z ε hε ↦ ⟨ε / 30, div_pos hε (by norm_num), fun y hy ↦ by
      rw [dist_eq_norm] at hy ⊢
      exact (hg_lip y z).trans_lt (by linarith)⟩
  have hode : ODE.IsCaratheodoryLipschitzOn
      (fun (_ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) ↦ g z) 0 T (fun _ ↦ 30) :=
    ⟨hT, continuousOn_const.integrableOn_Icc, Eventually.of_forall fun _ ↦ by norm_num,
      fun _ ↦ aestronglyMeasurable_const,
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ g 0) (Icc 0 T)).integrableOn_Icc,
      Eventually.of_forall fun _ z₁ z₂ ↦ hg_lip z₁ z₂⟩
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := hode.forwardSol x₀
  have hx_cont : ContinuousOn x (Icc 0 T) := hode.continuousOn_forwardSol x₀
  have hv_cont : ContinuousOn (fun τ ↦ g (x τ)) (Icc 0 T) := hg_cont.comp_continuousOn hx_cont
  have hx_eq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, g (x τ) :=
    hode.forwardSol_eq_add_intervalIntegral x₀
  have hx_inv : ∀ t ∈ Icc 0 T, x t ∈ cartTerminalSet μ := by
    refine sublevel_invariance_of_collar_fderiv hT (η := μ / 5) (by positivity)
      cartCorrectedTerminalCost_contDiff hx_cont hv_cont.integrableOn_Icc hx_eq
      (mem_cartTerminalSet_iff.mp hx₀) fun t _ h1 h2 ↦ ?_
    have hzX : x t ∈ cartStateSet :=
      cartTerminalSet_subset_stateSet (by linarith) (mem_cartTerminalSet_iff.mpr h2)
    have hgt : g (x t) = cartSpringField (x t) (cartFeedback (x t)) w₀ := by
      simp only [g, cartClosedLoopTrunc_eq_nominal hzX, cartSpringField_apply]
    rw [hgt]
    exact cartCorrectedTerminalCost_fderiv_decay (by linarith) (by linarith) hw₀
  have hcongr_eq : EqOn (fun τ ↦ cartSpringField (x τ) (cartFeedback (x τ)) w₀)
      (fun τ ↦ g (x τ)) (Icc 0 T) := fun t ht ↦ by
    simp only [g, cartClosedLoopTrunc_eq_nominal (hsubX (hx_inv t ht)), cartSpringField_apply]
  have hf_cont : ContinuousOn (fun τ ↦ cartSpringField (x τ) (cartFeedback (x τ)) w₀) (Icc 0 T) :=
    hv_cont.congr hcongr_eq
  refine ⟨x, ⟨hT, hx_cont, hf_cont.integrableOn_Icc, fun t ht ↦ ?_⟩, hx_inv⟩
  rw [hx_eq t ht]
  congr 1
  exact intervalIntegral.integral_congr (uIcc_of_le ht.1 ▸ fun τ hτ ↦
    (hcongr_eq ⟨hτ.1, hτ.2.trans ht.2⟩).symm)

/-- **Robust control invariance of `cartTerminalSet μ`**: for every `μ ∈ [1/50, 1/2]` (including
`μ = 0.5` in Figs. 1 & 3), `cartTerminalSet μ` is continuous-time RCI for `cartSpringField`
under `(cartStateSet, cartInputSet, cartDistSet)` and lies inside `maximalRCIUnion`. -/
theorem cartTerminalSet_isRobustControlInvariant {μ : ℝ} (hμ_low : 1 / 50 ≤ μ)
    (hμ_high : μ ≤ 1 / 2) :
    IsRobustControlInvariant cartSpringField cartStateSet cartInputSet cartDistSet
        (cartTerminalSet μ) ∧
      cartTerminalSet μ ⊆
        maximalRCIUnion cartSpringField cartStateSet cartInputSet cartDistSet := by
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by norm_num) hμ_low
  refine isRobustControlInvariant_sublevel_of_strict_decay (η := μ / 5) (by positivity)
    cartCorrectedTerminalCost_contDiff (cartTerminalSet_subset_stateSet (by linarith))
    continuous_cartFeedback (fun z hz ↦ cartFeedback_mem_inputSet (by linarith) hz)
    (fun x₀ hx₀ T hT w₀ hw₀ ↦
      (cartPerturbedClosedLoop_exists hμ_low hμ_high hT hx₀ hw₀).imp fun _ h ↦ h.1)
    fun z hz1 hz2 w hw ↦ ?_
  exact cartCorrectedTerminalCost_fderiv_decay (by linarith) (by linarith) hw

/-- Larger terminal level `μ₁ ≤ μ₂` yields a larger terminal ellipsoid
`cartTerminalSet μ₁ ⊆ cartTerminalSet μ₂`. -/
theorem cartTerminalSet_mono {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) :
    cartTerminalSet μ₁ ⊆ cartTerminalSet μ₂ := fun _ hx ↦ le_trans hx hμ

/-- **Monotonicity of the cart-and-spring feasible region with respect to `μ`**:
for `μ₁ ≤ μ₂` and any horizon `T`, enlarging `Ω(μ₁)` to `Ω(μ₂)` enlarges the nominal NMPC
feasible region. -/
theorem cartSpring_feasibleRegion_mono_terminal {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) (T : ℝ) :
    feasibleRegion cartSpringNominal cartStateSet cartInputSet (cartTerminalSet μ₁) T ⊆
      feasibleRegion cartSpringNominal cartStateSet cartInputSet (cartTerminalSet μ₂) T :=
  feasibleRegion_mono_terminal _ _ _ (cartTerminalSet_mono hμ) T

/-- Every state in `cartTerminalSet μ` (`μ ∈ [1/50, 1/2]`) admits an admissible closed-loop
nominal continuation into `cartTerminalSet μ` on `[0, Δ]` for any `Δ ≥ 0`. -/
theorem cartTerminalSet_subset_feasibleRegion {μ Δ : ℝ} (hμ_low : 1 / 50 ≤ μ)
    (hμ_high : μ ≤ 1 / 2) (hΔ : 0 ≤ Δ) :
    cartTerminalSet μ ⊆
      feasibleRegion cartSpringNominal cartStateSet cartInputSet (cartTerminalSet μ) Δ := by
  intro x₀ hx₀
  have hsubX : cartTerminalSet μ ⊆ cartStateSet := cartTerminalSet_subset_stateSet (by linarith)
  have h0_dist : (0 : EuclideanSpace ℝ (Fin 2)) ∈ cartDistSet :=
    Metric.mem_closedBall_self (by norm_num [cartDistBound_def])
  obtain ⟨x, hx_pert, hx_inv⟩ :=
    cartPerturbedClosedLoop_exists hμ_low hμ_high hΔ hx₀ h0_dist
  have hx_nom : IsNominalTrajectoryOn cartSpringNominal Δ x₀ x (fun t ↦ cartFeedback (x t)) :=
    isNominalTrajectoryOn_iff.mpr <| by
      simpa only [cartSpringField_apply, add_zero] using isPerturbedTrajectoryOn_iff.mp hx_pert
  exact mem_feasibleRegion_iff.mpr ⟨hsubX hx₀, ⟨x, fun t ↦ cartFeedback (x t)⟩, hx_nom,
    fun t ht ↦ ⟨hsubX (hx_inv t ht), cartFeedback_mem_inputSet (by linarith) (hx_inv t ht)⟩,
    hx_inv Δ ⟨hΔ, le_rfl⟩⟩

/-- **Monotonicity of the cart-and-spring feasible region with respect to horizon `T`**:
for any `μ ∈ [1/50, 1/2]` and `0 ≤ Δ`, extending the prediction horizon from `T` to `T + Δ`
enlarges the nominal NMPC feasible region (e.g., `T = 1.0 s` vs. `T = 2.0 s` in Figs. 1 and 3). -/
theorem cartSpring_feasibleRegion_mono_horizon {μ : ℝ} (hμ_low : 1 / 50 ≤ μ)
    (hμ_high : μ ≤ 1 / 2) (T : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    feasibleRegion cartSpringNominal cartStateSet cartInputSet (cartTerminalSet μ) T ⊆
      feasibleRegion cartSpringNominal cartStateSet cartInputSet (cartTerminalSet μ) (T + Δ) :=
  feasibleRegion_mono_horizon _ _ _ _ T
    (cartTerminalSet_subset_feasibleRegion hμ_low hμ_high hΔ)

end Papers.arxiv_2012_03428
