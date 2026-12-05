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

public import PaperLib.Analysis.ODE.ControlBarrier
public import TauCeti.Analysis.Convex.Polyhedron.Basic
import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Continuous-Time NMPC Formulation, Cost Regularity, and Feasible Regions

This module formalizes the continuous-time nonlinear model predictive control (NMPC) problem
formulation, polyhedral state/input constraints, Carathéodory trajectories, Bolza performance
index and FHOCP optimality, cost assumptions, and feasible-region geometry from Sections 1 and 2 of
Yuanqiang Zhou, Dewei Li, Yugeng Xi, and Yunwen Xu, *"Data-driven approximation for feasible
regions in nonlinear model predictive control"*, `arXiv:2012.03428` (2020-12-06).

All state vectors live in `EuclideanSpace ℝ (Fin n)`, control inputs in
`EuclideanSpace ℝ (Fin m)`, and additive disturbances in `EuclideanSpace ℝ (Fin n)`.

## Main declarations

* `Papers.arxiv_2012_03428.nominalField`, `Papers.arxiv_2012_03428.disturbanceResidual`,
  `Papers.arxiv_2012_03428.stateHypercube`,
  `Papers.arxiv_2012_03428.isConvexPolyhedron_stateHypercube`,
  `Papers.arxiv_2012_03428.disturbanceBox`,
  `Papers.arxiv_2012_03428.IsInputConstraintSet`,
  `Papers.arxiv_2012_03428.IsHypercubeStateSet`,
  `Papers.arxiv_2012_03428.IsPerturbedLipschitzOn`,
  `Papers.arxiv_2012_03428.norm_sub_nominalField_le_of_isPerturbedLipschitzOn`: nominal/perturbed
  fields, polyhedral hypercube/box constraints, and Lipschitz-gain bounds.
* `Papers.arxiv_2012_03428.IsNominalTrajectoryOn`,
  `Papers.arxiv_2012_03428.IsPerturbedTrajectoryOn`,
  `Papers.arxiv_2012_03428.isPerturbedTrajectoryOn_zero_iff_isNominalTrajectoryOn`,
  `Papers.arxiv_2012_03428.isNominalTrajectoryOn_of_hasDerivWithinAt`,
  `Papers.arxiv_2012_03428.hasDerivWithinAt_of_isNominalTrajectoryOn`,
  `Papers.arxiv_2012_03428.concatHorizon`,
  `Papers.arxiv_2012_03428.IsNominalTrajectoryOn.concat`: Carathéodory trajectories on `[0, T]`,
  `HasDerivWithinAt` bridges, and horizon concatenation.
* `Papers.arxiv_2012_03428.nmpcPerformance`, `Papers.arxiv_2012_03428.AdmissibleNominalPairs`,
  `Papers.arxiv_2012_03428.fhocpOptimalValue`, `Papers.arxiv_2012_03428.IsFHOCPMinimizer`,
  `Papers.arxiv_2012_03428.IsStageCostOn`,
  `Papers.arxiv_2012_03428.IsDiscreteTerminalCostOn`,
  `Papers.arxiv_2012_03428.IsContinuousTerminalCostOn`,
  `Papers.arxiv_2012_03428.not_isDiscreteTerminalCostOn_linear_continuous_example`,
  `Papers.arxiv_2012_03428.terminal_cost_decay_of_isContinuousTerminalCostOn`,
  `Papers.arxiv_2012_03428.sublevel_invariant_of_isContinuousTerminalCostOn`: Bolza FHOCP
  optimization, cost regularity, discrete-vs-Lie counterexample, cost-to-go decay, and sublevel
  invariance.
* `Papers.arxiv_2012_03428.IsFeasibleState`, `Papers.arxiv_2012_03428.feasibleRegion`,
  `Papers.arxiv_2012_03428.IsFullFeasibleRegion`,
  `Papers.arxiv_2012_03428.IsGloballyFullFeasibleRegion`,
  `Papers.arxiv_2012_03428.feasibleRegion_zero_eq`,
  `Papers.arxiv_2012_03428.feasibleRegion_mono_terminal`,
  `Papers.arxiv_2012_03428.feasibleRegion_mono_horizon`,
  `Papers.arxiv_2012_03428.not_isGloballyFullFeasibleRegion_of_isCompact`: feasible region,
  monotonicity, and impossibility of globally full feasible regions on compact domains.

## Source correspondence

* Section 1 (`root.tex`, line 167), Section 2 Eqs. (3)–(6), Assumption 1
  (`\label{eq:J:l}`, lines 192–198): standing fields, polyhedral constraint sets,
  `IsPerturbedLipschitzOn`.
* Section 2 Eqs. (7a)–(7e), Assumptions 2–3, Definitions 1–3:
  `IsNominalTrajectoryOn`, `nmpcPerformance`, `AdmissibleNominalPairs`, `fhocpOptimalValue`,
  `IsFHOCPMinimizer`, `IsStageCostOn`, `IsDiscreteTerminalCostOn`, `IsContinuousTerminalCostOn`,
  `IsFeasibleState`, `feasibleRegion`, `IsFullFeasibleRegion`, `IsGloballyFullFeasibleRegion`.

## Formalization notes

* Section 2, Assumption 1(A3) (`root.tex`, line 196): prints the codomain of the
  perturbed vector field $F$ as $\mathbb{X}$ rather than the tangent velocity space $\mathbb{R}^n$
  (indeed Section 5's cart-and-spring system evaluates outside $\mathbb{X}$).
* Section 2, Assumption 3(2) (`root.tex`, line 235): printed as discrete
  composition $\Phi(f(x, \kappa(x))) - \Phi(x) \le -\Psi(x, \kappa(x))$ rather than the
  continuous Lie derivative $D\Phi(x)(f(x, \kappa(x))) \le -\Psi(x, \kappa(x))$
  (`not_isDiscreteTerminalCostOn_linear_continuous_example`).
-/

@[expose] public section

namespace Papers.arxiv_2012_03428

open Filter Function MeasureTheory Metric Set TauCeti
open scoped InnerProductSpace Topology


/-! ### 1. Standing Perturbed System and Constraint Geometry -/

section SystemAndConstraints
variable {n m : ℕ}

/-- Nominal vector field `f(x, u) = F(x, u, 0)` associated with a perturbed vector field `F`. -/
def nominalField
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    : EuclideanSpace ℝ (Fin n) := F x u 0

/-- Definitional equality for `nominalField`. -/
theorem nominalField_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    nominalField F x u = F x u 0 := rfl

@[simp, grind =] theorem nominalField_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    nominalField F x u = F x u 0 := rfl

/-- Additive disturbance residual `dx - F(x, u, 0)` between `dx` and the nominal vector field. -/
def disturbanceResidual
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (dx : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  dx - nominalField F x u

/-- Definitional equality for `disturbanceResidual`. -/
theorem disturbanceResidual_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    (dx : EuclideanSpace ℝ (Fin n)) :
    disturbanceResidual F x u dx = dx - nominalField F x u := rfl

@[simp, grind =] theorem disturbanceResidual_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
        → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
        (dx : EuclideanSpace ℝ (Fin n)) :
    disturbanceResidual F x u dx = dx - nominalField F x u := rfl

/-- For `(x, u, w) ↦ f x u + w`, `disturbanceResidual` at `f x u + w` recovers `w`. -/
theorem disturbanceResidual_additive
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) (w : EuclideanSpace ℝ (Fin n)) :
    disturbanceResidual (fun x' u' w' ↦ f x' u' + w') x u (f x u + w) = w := by
  simp [disturbanceResidual]

/-- Axis-aligned closed hypercube `{x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ [a i, b i]}`. -/
def stateHypercube (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ∀ i, x i ∈ Icc (a i) (b i)}

/-- Definitional equality for `stateHypercube`. -/
theorem stateHypercube_def (a b : Fin n → ℝ) :
    stateHypercube a b = {x | ∀ i, x i ∈ Icc (a i) (b i)} := rfl

@[simp, grind =] theorem mem_stateHypercube_iff {a b : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ stateHypercube a b ↔ ∀ i, x i ∈ Icc (a i) (b i) := Iff.rfl

/-- Every coordinate hypercube `stateHypercube a b` is a convex polyhedron
(`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_stateHypercube (a b : Fin n → ℝ) :
    IsConvexPolyhedron (stateHypercube a b) := by
  let g : Fin n ⊕ Fin n → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := Sum.elim
    (fun i ↦ ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) (a i) -
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toContinuousAffineMap)
    (fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) (b i))
  have heq : stateHypercube a b = {x : EuclideanSpace ℝ (Fin n) | ∀ k, g k x ≤ 0} := by
    ext x
    simp only [mem_stateHypercube_iff, Set.mem_ofPred_eq, Sum.forall, g, Sum.elim_inl,
      Sum.elim_inr, ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const,
      Function.const_apply, ContinuousLinearMap.coe_toContinuousAffineMap, EuclideanSpace.proj,
      PiLp.proj_apply, sub_nonpos, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩⟩
  rw [heq]
  exact isConvexPolyhedron_setOf_forall g

/-- Every coordinate hypercube `stateHypercube a b` is closed. -/
theorem isClosed_stateHypercube (a b : Fin n → ℝ) : IsClosed (stateHypercube a b) :=
  (isConvexPolyhedron_stateHypercube a b).isClosed

/-- Every coordinate hypercube `stateHypercube a b` is bounded. -/
theorem isBounded_stateHypercube (a b : Fin n → ℝ) : Bornology.IsBounded (stateHypercube a b) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨∑ i : Fin n, max |a i| |b i|, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin n, ‖x i‖ ^ 2 ≤ (∑ i : Fin n, max |a i| |b i|) ^ 2 := by
    calc ∑ i : Fin n, ‖x i‖ ^ 2
      _ ≤ ∑ i : Fin n, (max |a i| |b i|) ^ 2 := by
          gcongr with i; rw [Real.norm_eq_abs]; rcases hx i with ⟨h1, h2⟩
          exact abs_le.mpr ⟨by linarith [neg_abs_le (a i), le_max_left |a i| |b i|],
            by linarith [le_abs_self (b i), le_max_right |a i| |b i|]⟩
      _ ≤ (∑ i : Fin n, max |a i| |b i|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ by positivity
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity))

/-- Every coordinate hypercube `stateHypercube a b` in `EuclideanSpace ℝ (Fin n)` is compact. -/
theorem isCompact_stateHypercube (a b : Fin n → ℝ) : IsCompact (stateHypercube a b) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_stateHypercube a b) (isBounded_stateHypercube a b)

/-- Every coordinate hypercube `stateHypercube a b` is convex. -/
theorem convex_stateHypercube (a b : Fin n → ℝ) : Convex ℝ (stateHypercube a b) :=
  (isConvexPolyhedron_stateHypercube a b).convex

/-- Coordinate hypercubes with `a i < 0 < b i` contain `0` in their interior. -/
theorem zero_mem_interior_stateHypercube {a b : Fin n → ℝ} (hab : ∀ i, a i < 0 ∧ 0 < b i) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (stateHypercube a b) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := ⋂ i : Fin n,
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' Ioo (a i) (b i)
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
  have hU_sub : U ⊆ stateHypercube a b := fun x hx i ↦ Ioo_subset_Icc_self (mem_iInter.mp hx i)
  exact interior_maximal hU_sub hU_open (mem_iInter.mpr fun i ↦ by simpa using hab i)

/-- Coordinate hypercubes with `a i < 0 < b i` have nonempty interior. -/
theorem interior_stateHypercube_nonempty {a b : Fin n → ℝ} (hab : ∀ i, a i < 0 ∧ 0 < b i) :
    (interior (stateHypercube a b)).Nonempty := ⟨0, zero_mem_interior_stateHypercube hab⟩

/-- Symmetric `ℓ_∞` disturbance box `{w : EuclideanSpace ℝ (Fin n) | ∀ i, |w i| ≤ w_bar}`. -/
def disturbanceBox (w_bar : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {w | ∀ i, |w i| ≤ w_bar}

/-- Definitional equality for `disturbanceBox`. -/
theorem disturbanceBox_def (w_bar : ℝ) :
    disturbanceBox (n := n) w_bar = {w | ∀ i, |w i| ≤ w_bar} := rfl

@[simp, grind =] theorem mem_disturbanceBox_iff {w_bar : ℝ} {w : EuclideanSpace ℝ (Fin n)} :
    w ∈ disturbanceBox w_bar ↔ ∀ i, |w i| ≤ w_bar := Iff.rfl

/-- `disturbanceBox w_bar` coincides with `stateHypercube (fun _ ↦ -w_bar) (fun _ ↦ w_bar)`. -/
theorem disturbanceBox_eq_stateHypercube (w_bar : ℝ) :
    disturbanceBox (n := n) w_bar = stateHypercube (fun _ ↦ -w_bar) (fun _ ↦ w_bar) := by
  ext w; simp [abs_le]

/-- Every Euclidean closed ball around `0` lies in `disturbanceBox w_bar`. -/
theorem closedBall_zero_subset_disturbanceBox (w_bar : ℝ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) w_bar ⊆ disturbanceBox w_bar := by
  intro w hw i; rw [mem_closedBall_zero_iff] at hw
  simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le w i).trans hw

/-- In dimension `1`, `Metric.closedBall 0 w_bar = disturbanceBox w_bar`. -/
theorem closedBall_zero_eq_disturbanceBox_fin_one (w_bar : ℝ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) w_bar = disturbanceBox w_bar := by
  refine Subset.antisymm (closedBall_zero_subset_disturbanceBox w_bar) fun w hw ↦ ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  simpa only [Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs] using hw 0

/-- In dimension `1`, `stateHypercube (fun _ ↦ -r) (fun _ ↦ r) = Metric.closedBall 0 r`. -/
theorem stateHypercube_symm_eq_closedBall_fin_one (r : ℝ) :
    stateHypercube (fun _ : Fin 1 ↦ -r) (fun _ ↦ r) = Metric.closedBall
        (0 : EuclideanSpace ℝ (Fin 1)) r := by
  rw [← disturbanceBox_eq_stateHypercube, closedBall_zero_eq_disturbanceBox_fin_one]

/-- For `0 ≤ w_bar` and `w ∈ disturbanceBox w_bar`, `‖WithLp.ofLp w‖ ≤ w_bar`. -/
theorem norm_ofLp_le_of_mem_disturbanceBox {w_bar : ℝ} (hw_bar : 0 ≤ w_bar)
    {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ disturbanceBox w_bar) : ‖WithLp.ofLp w‖ ≤ w_bar :=
  (pi_norm_le_iff_of_nonneg hw_bar).mpr fun i ↦ by simpa only [Real.norm_eq_abs] using hw i

/-- Euclidean norm bound on `disturbanceBox w_bar`: `‖w‖ ≤ √n * max w_bar 0`. -/
theorem norm_le_sqrt_mul_of_mem_disturbanceBox {w_bar : ℝ} {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ disturbanceBox w_bar) : ‖w‖ ≤ Real.sqrt (n : ℝ) * max w_bar 0 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin n, ‖w i‖ ^ 2 ≤ (n : ℝ) * (max w_bar 0) ^ 2 := by
    calc ∑ i : Fin n, ‖w i‖ ^ 2
      _ ≤ ∑ _i : Fin n, (max w_bar 0) ^ 2 := by
          gcongr with i; rw [Real.norm_eq_abs]; exact (hw i).trans (le_max_left w_bar 0)
      _ = (n : ℝ) * (max w_bar 0) ^ 2 := by simp
  calc Real.sqrt (∑ i : Fin n, ‖w i‖ ^ 2)
    _ ≤ Real.sqrt ((n : ℝ) * (max w_bar 0) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (n : ℝ) * max w_bar 0 := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (le_max_right w_bar 0)]

/-- Admissible input constraint set: compact, convex, and containing `0` in its interior. -/
def IsInputConstraintSet (U : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  IsCompact U ∧ Convex ℝ U ∧ (0 : EuclideanSpace ℝ (Fin m)) ∈ interior U

/-- Definitional equality for `IsInputConstraintSet`. -/
theorem isInputConstraintSet_def (U : Set (EuclideanSpace ℝ (Fin m))) :
    IsInputConstraintSet U =
        (IsCompact U ∧ Convex ℝ U ∧ (0 : EuclideanSpace ℝ (Fin m)) ∈ interior U) := rfl

@[simp, grind =] theorem isInputConstraintSet_iff {U : Set (EuclideanSpace ℝ (Fin m))} :
    IsInputConstraintSet U ↔ IsCompact U ∧ Convex ℝ U ∧ (0 : EuclideanSpace ℝ (Fin m)) ∈ interior U
        := Iff.rfl

/-- Coordinate hypercubes containing `0` in their interior satisfy `IsInputConstraintSet`. -/
theorem isInputConstraintSet_stateHypercube {a b : Fin m → ℝ} (hab : ∀ i, a i < 0 ∧ 0 < b i) :
    IsInputConstraintSet (stateHypercube a b) :=
  ⟨isCompact_stateHypercube a b, convex_stateHypercube a b, zero_mem_interior_stateHypercube hab⟩

/-- Admissible hypercube state constraint set: `X = stateHypercube a b` with `a i < 0 < b i`. -/
def IsHypercubeStateSet (a b : Fin n → ℝ) (X : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  X = stateHypercube a b ∧ ∀ i, a i < 0 ∧ 0 < b i

/-- Definitional equality for `IsHypercubeStateSet`. -/
theorem isHypercubeStateSet_def (a b : Fin n → ℝ) (X : Set (EuclideanSpace ℝ (Fin n))) :
    IsHypercubeStateSet a b X = (X = stateHypercube a b ∧ ∀ i, a i < 0 ∧ 0 < b i) := rfl

@[simp, grind =] theorem isHypercubeStateSet_iff {a b : Fin n → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} :
    IsHypercubeStateSet a b X ↔ X = stateHypercube a b ∧ ∀ i, a i < 0 ∧ 0 < b i := Iff.rfl

/-- Every `IsHypercubeStateSet` is compact, convex, and contains `0` in its interior. -/
theorem IsHypercubeStateSet.isInputConstraintSet {a b : Fin n → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsHypercubeStateSet a b X) : IsInputConstraintSet X := by
  rcases hX with ⟨rfl, hab⟩; exact isInputConstraintSet_stateHypercube hab

/-- Every `IsHypercubeStateSet` is a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem IsHypercubeStateSet.isConvexPolyhedron {a b : Fin n → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : IsHypercubeStateSet a b X) : IsConvexPolyhedron X := by
  rcases hX with ⟨rfl, _⟩; exact isConvexPolyhedron_stateHypercube a b

/-- Local Lipschitz and class-$\mathcal{K}$ disturbance-gain assumption on `X × U × W`:
`‖F(x₁, u, w) - F(x₂, u, 0)‖ ≤ L_F * ‖x₁ - x₂‖ + β(‖w‖_∞)`. -/
def IsPerturbedLipschitzOn
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
        (W : Set (EuclideanSpace ℝ (Fin n))) (L_F : ℝ) (β : ℝ → ℝ) : Prop :=
  0 ≤ L_F ∧ ODE.IsClassK β ∧ ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ u ∈ U, ∀ w ∈ W,
    ‖F x₁ u w - F x₂ u 0‖ ≤ L_F * ‖x₁ - x₂‖ + β ‖WithLp.ofLp w‖

/-- Definitional equality for `IsPerturbedLipschitzOn`. -/
theorem isPerturbedLipschitzOn_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
        (W : Set (EuclideanSpace ℝ (Fin n))) (L_F : ℝ) (β : ℝ → ℝ) :
    IsPerturbedLipschitzOn F X U W L_F β =
      (0 ≤ L_F ∧ ODE.IsClassK β ∧ ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ u ∈ U, ∀ w ∈ W,
        ‖F x₁ u w - F x₂ u 0‖ ≤ L_F * ‖x₁ - x₂‖ + β ‖WithLp.ofLp w‖) := rfl

@[grind =] theorem isPerturbedLipschitzOn_iff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
        {W : Set (EuclideanSpace ℝ (Fin n))} {L_F : ℝ} {β : ℝ → ℝ} :
    IsPerturbedLipschitzOn F X U W L_F β ↔
      0 ≤ L_F ∧ ODE.IsClassK β ∧ ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ u ∈ U, ∀ w ∈ W,
        ‖F x₁ u w - F x₂ u 0‖ ≤ L_F * ‖x₁ - x₂‖ + β ‖WithLp.ofLp w‖ := Iff.rfl

/-- Specializing `IsPerturbedLipschitzOn` to `x₁ = x₂` bounds `‖F x u w - nominalField F x u‖`
by `β ‖WithLp.ofLp w‖`. -/
theorem norm_sub_nominalField_le_of_isPerturbedLipschitzOn
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
        {W : Set (EuclideanSpace ℝ (Fin n))} {L_F : ℝ} {β : ℝ → ℝ}
    (hF : IsPerturbedLipschitzOn F X U W L_F β) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ∈ U) {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ W) :
    ‖F x u w - nominalField F x u‖ ≤ β ‖WithLp.ofLp w‖ := by
  simpa only [nominalField_apply, sub_self, norm_zero, mul_zero, zero_add] using
    hF.2.2 x hx x hx u hu w hw

/-- Specializing `IsPerturbedLipschitzOn` to `w = 0 ∈ W` makes `nominalField F` `L_F`-Lipschitz. -/
theorem norm_nominalField_sub_le_of_isPerturbedLipschitzOn
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
        {W : Set (EuclideanSpace ℝ (Fin n))} {L_F : ℝ} {β : ℝ → ℝ}
    (hF : IsPerturbedLipschitzOn F X U W L_F β) (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ W)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) {u : EuclideanSpace ℝ (Fin m)}
        (hu : u ∈ U) :
    ‖nominalField F x₁ u - nominalField F x₂ u‖ ≤ L_F * ‖x₁ - x₂‖ := by
  simpa only [nominalField_apply, WithLp.ofLp_zero, norm_zero, hF.2.1.map_zero, add_zero] using
    hF.2.2 x₁ hx₁ x₂ hx₂ u hu 0 h0

/-- For `F x u w = f x u + w` and `w ∈ closedBall 0 w_bar`, `‖(f x u + w) - f x u‖ ≤ w_bar`. -/
theorem norm_additive_sub_nominalField_le
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m))
    {w : EuclideanSpace ℝ (Fin n)} {w_bar : ℝ}
        (hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) w_bar) :
    ‖(f x u + w) - nominalField (fun x' u' w' ↦ f x' u' + w') x u‖ ≤ w_bar := by
  simpa only [nominalField_apply, add_zero, add_sub_cancel_left, mem_closedBall_zero_iff] using hw

end SystemAndConstraints

/-! ### 2. Continuous-Time Trajectories, Cost Assumptions, and NMPC Feasible Regions -/

section TrajectoriesAndFeasibility
variable {n m : ℕ}

/-- Carathéodory integral trajectory of the nominal system `ẋ = f(x, u)` on `[0, T]` from `x₀`. -/
def IsNominalTrajectoryOn
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  0 ≤ T ∧ ContinuousOn x (Icc 0 T) ∧ IntegrableOn (fun τ ↦ f (x τ) (u τ)) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, f (x τ) (u τ)

/-- Definitional equality for `IsNominalTrajectoryOn`. -/
theorem isNominalTrajectoryOn_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (T : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsNominalTrajectoryOn f T x₀ x u =
      (0 ≤ T ∧ ContinuousOn x (Icc 0 T) ∧ IntegrableOn (fun τ ↦ f (x τ) (u τ)) (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, f (x τ) (u τ)) := rfl

@[simp, grind =] theorem isNominalTrajectoryOn_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsNominalTrajectoryOn f T x₀ x u ↔
      0 ≤ T ∧ ContinuousOn x (Icc 0 T) ∧ IntegrableOn (fun τ ↦ f (x τ) (u τ)) (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, f (x τ) (u τ) := Iff.rfl

/-- Carathéodory integral trajectory of `ẋ = F(x, u, w)` on `[0, T]` starting at `x₀`. -/
def IsPerturbedTrajectoryOn
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (w : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ≤ T ∧ ContinuousOn x (Icc 0 T) ∧ IntegrableOn (fun τ ↦ F (x τ) (u τ) (w τ)) (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, F (x τ) (u τ) (w τ)

/-- Definitional equality for `IsPerturbedTrajectoryOn`. -/
theorem isPerturbedTrajectoryOn_def
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m))
        (w : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsPerturbedTrajectoryOn F T x₀ x u w =
      (0 ≤ T ∧ ContinuousOn x (Icc 0 T) ∧ IntegrableOn (fun τ ↦ F (x τ) (u τ) (w τ)) (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, F (x τ) (u τ) (w τ)) := rfl

@[simp, grind =] theorem isPerturbedTrajectoryOn_iff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
        {u : ℝ → EuclideanSpace ℝ (Fin m)} {w : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsPerturbedTrajectoryOn F T x₀ x u w ↔
      0 ≤ T ∧ ContinuousOn x (Icc 0 T) ∧ IntegrableOn (fun τ ↦ F (x τ) (u τ) (w τ)) (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, F (x τ) (u τ) (w τ) := Iff.rfl

/-- Every nominal trajectory starts at `x 0 = x₀`. -/
theorem IsNominalTrajectoryOn.apply_zero
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hx : IsNominalTrajectoryOn f T x₀ x u) : x 0 = x₀ := by
  simpa only [intervalIntegral.integral_same, add_zero] using hx.2.2.2 0 ⟨le_rfl, hx.1⟩

/-- Every perturbed trajectory starts at `x 0 = x₀`. -/
theorem IsPerturbedTrajectoryOn.apply_zero
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)} {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
        {w : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsPerturbedTrajectoryOn F T x₀ x u w) :
    x 0 = x₀ := by
  simpa only [intervalIntegral.integral_same, add_zero] using hx.2.2.2 0 ⟨le_rfl, hx.1⟩

/-- Restricting a nominal trajectory from `[0, T]` to `[0, T']` (`0 ≤ T' ≤ T`). -/
theorem IsNominalTrajectoryOn.restrict
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {T T' : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hx : IsNominalTrajectoryOn f T x₀ x u) (h0 : 0 ≤ T')
        (hT' : T' ≤ T) :
    IsNominalTrajectoryOn f T' x₀ x u :=
  ⟨h0, hx.2.1.mono (Icc_subset_Icc_right hT'), hx.2.2.1.mono_set (Icc_subset_Icc_right hT'),
    fun t ht ↦ hx.2.2.2 t (Icc_subset_Icc_right hT' ht)⟩

/-- Restricting a perturbed trajectory from `[0, T]` to `[0, T']` (`0 ≤ T' ≤ T`). -/
theorem IsPerturbedTrajectoryOn.restrict
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)} {T T' : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
        {w : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : IsPerturbedTrajectoryOn F T x₀ x u w) (h0 : 0 ≤ T') (hT' : T' ≤ T) :
    IsPerturbedTrajectoryOn F T' x₀ x u w :=
  ⟨h0, hx.2.1.mono (Icc_subset_Icc_right hT'), hx.2.2.1.mono_set (Icc_subset_Icc_right hT'),
    fun t ht ↦ hx.2.2.2 t (Icc_subset_Icc_right hT' ht)⟩

/-- Zero disturbance `w = 0` in `IsPerturbedTrajectoryOn` recovers `IsNominalTrajectoryOn`. -/
theorem isPerturbedTrajectoryOn_zero_iff_isNominalTrajectoryOn
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
        → EuclideanSpace ℝ (Fin n)} {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
        {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsPerturbedTrajectoryOn F T x₀ x u 0 ↔ IsNominalTrajectoryOn (nominalField F) T x₀ x u := by
  simp [IsPerturbedTrajectoryOn, IsNominalTrajectoryOn]

private lemma integral_trajectory_of_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} {x₀ : E} {x g : ℝ → E}
    (hx0 : x 0 = x₀) (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (g t) (Icc 0 T) t) :
    ContinuousOn x (Icc 0 T) ∧ IntegrableOn g (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, g τ := by
  have hx_cont : ContinuousOn x (Icc 0 T) := fun t ht ↦ (hd t ht).continuousWithinAt
  have hg_int : IntegrableOn g (Icc 0 T) := hg.integrableOn_Icc
  refine ⟨hx_cont, hg_int, fun t ht ↦ ?_⟩
  rcases ht.1.eq_or_lt with rfl | _
  · simp [hx0]
  have hd_int : ∀ τ ∈ Ioo 0 t, HasDerivAt x (g τ) τ := fun τ hτ ↦
    (hd τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩).hasDerivAt (Icc_mem_nhds hτ.1 (hτ.2.trans_le ht.2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hx_cont.mono (Icc_subset_Icc_right ht.2)) hd_int
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hg_int.mono_set (Icc_subset_Icc_right ht.2)))
  rw [hftc, hx0, add_sub_cancel]

private lemma hasDerivWithinAt_of_integral_trajectory {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : ℝ} {x₀ : E} {x g : ℝ → E}
    (hg : ContinuousOn g (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, g τ) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt x (g t) (Icc 0 T) t := by
  intro t ht
  have _ : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hg_int : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hg.integrableOn_Icc.mono_set (Icc_subset_Icc_right ht.2))
  have hprim : HasDerivWithinAt (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (g t) (Icc 0 T) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hg_int
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)
  exact (hprim.const_add x₀).congr (fun s hs ↦ heq s hs) (heq t ht)

/-- Classical `HasDerivWithinAt` trajectory of `ẋ = f(x, u)` gives `IsNominalTrajectoryOn`. -/
theorem isNominalTrajectoryOn_of_hasDerivWithinAt
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)} (hT : 0 ≤ T)
        (hx0 : x 0 = x₀)
    (hcont : ContinuousOn (fun τ ↦ f (x τ) (u τ)) (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (f (x t) (u t)) (Icc 0 T) t) :
    IsNominalTrajectoryOn f T x₀ x u :=
  ⟨hT, integral_trajectory_of_hasDerivWithinAt hx0 hcont hd⟩

/-- Under continuous velocity, `IsNominalTrajectoryOn` satisfies `HasDerivWithinAt` on `[0, T]`. -/
theorem hasDerivWithinAt_of_isNominalTrajectoryOn
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
        (hx : IsNominalTrajectoryOn f T x₀ x u)
    (hcont : ContinuousOn (fun τ ↦ f (x τ) (u τ)) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt x (f (x t) (u t)) (Icc 0 T) t :=
  hasDerivWithinAt_of_integral_trajectory hcont hx.2.2.2

/-- Classical `HasDerivWithinAt` trajectory of `ẋ = F(x, u, w)` gives `IsPerturbedTrajectoryOn`. -/
theorem isPerturbedTrajectoryOn_of_hasDerivWithinAt
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)} {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
        {w : ℝ → EuclideanSpace ℝ (Fin n)} (hT : 0 ≤ T) (hx0 : x 0 = x₀)
    (hcont : ContinuousOn (fun τ ↦ F (x τ) (u τ) (w τ)) (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t) (u t) (w t)) (Icc 0 T) t) :
    IsPerturbedTrajectoryOn F T x₀ x u w :=
  ⟨hT, integral_trajectory_of_hasDerivWithinAt hx0 hcont hd⟩

/-- Under continuous velocity, `IsPerturbedTrajectoryOn` satisfies `HasDerivWithinAt`. -/
theorem hasDerivWithinAt_of_isPerturbedTrajectoryOn
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
    → EuclideanSpace ℝ (Fin n)} {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)}
        {w : ℝ → EuclideanSpace ℝ (Fin n)} (hx : IsPerturbedTrajectoryOn F T x₀ x u w)
    (hcont : ContinuousOn (fun τ ↦ F (x τ) (u τ) (w τ)) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt x (F (x t) (u t) (w t)) (Icc 0 T) t :=
  hasDerivWithinAt_of_integral_trajectory hcont hx.2.2.2

/-- Piecewise concatenation of two time-indexed curves at switching horizon `T₁`. -/
noncomputable def concatHorizon {E : Type*} (T₁ : ℝ) (α β : ℝ → E) (t : ℝ) : E :=
  if t ≤ T₁ then α t else β (t - T₁)

/-- Definitional equality for `concatHorizon`. -/
theorem concatHorizon_def {E : Type*} (T₁ : ℝ) (α β : ℝ → E) (t : ℝ) :
    concatHorizon T₁ α β t = if t ≤ T₁ then α t else β (t - T₁) := rfl

@[simp] theorem concatHorizon_of_le {E : Type*} (T₁ : ℝ) (α β : ℝ → E) (t : ℝ) (ht : t ≤ T₁) :
    concatHorizon T₁ α β t = α t := ite_eq_left ht

@[simp] theorem concatHorizon_of_gt {E : Type*} (T₁ : ℝ) (α β : ℝ → E) (t : ℝ) (ht : T₁ < t) :
    concatHorizon T₁ α β t = β (t - T₁) := ite_eq_right (not_le.mpr ht)

/-- Concatenating nominal trajectories on `[0, T₁]` and `[0, T₂]` gives one on `[0, T₁ + T₂]`. -/
theorem IsNominalTrajectoryOn.concat
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {T₁ T₂ : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin n)} {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m)}
    (h₁ : IsNominalTrajectoryOn f T₁ x₀ x₁ u₁) (h₂ : IsNominalTrajectoryOn f T₂ (x₁ T₁) x₂ u₂) :
    IsNominalTrajectoryOn f (T₁ + T₂) x₀
      (concatHorizon T₁ x₁ x₂) (concatHorizon T₁ u₁ u₂) := by
  have hT1 : 0 ≤ T₁ := h₁.1
  have hT2 : 0 ≤ T₂ := h₂.1
  have hjoin : x₂ 0 = x₁ T₁ := h₂.apply_zero
  let xc := concatHorizon T₁ x₁ x₂
  let uc := concatHorizon T₁ u₁ u₂
  have hx_cont : ContinuousOn xc (Icc 0 (T₁ + T₂)) := by
    rw [(Icc_union_Icc_eq_Icc hT1 (by linarith)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact h₁.2.1.congr fun t ht ↦ concatHorizon_of_le T₁ x₁ x₂ t ht.2
    · refine (h₂.2.1.comp (f := fun t : ℝ ↦ t - T₁)
        (continuous_id.sub continuous_const).continuousOn
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht ↦ ?_
      rcases ht.1.eq_or_lt with rfl | hgt
      · simp [xc, hjoin]
      · exact concatHorizon_of_gt T₁ x₁ x₂ t hgt
  have hg1_eq : EqOn (fun τ ↦ f (xc τ) (uc τ)) (fun τ ↦ f (x₁ τ) (u₁ τ)) (Icc 0 T₁) :=
    fun τ hτ ↦ by simp [xc, uc, hτ.2]
  have hg2_eq : EqOn (fun τ ↦ f (xc τ) (uc τ)) (fun τ ↦ f (x₂ (τ - T₁)) (u₂ (τ - T₁)))
      (Ioc T₁ (T₁ + T₂)) := fun τ hτ ↦ by simp [xc, uc, hτ.1]
  have hg1_int : IntegrableOn (fun τ ↦ f (xc τ) (uc τ)) (Icc 0 T₁) :=
    h₁.2.2.1.congr_fun hg1_eq.symm measurableSet_Icc
  have hg2_shift_int : IntegrableOn (fun τ ↦ f (x₂ (τ - T₁)) (u₂ (τ - T₁))) (Icc T₁ (T₁ + T₂)) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
    simpa only [zero_add, add_comm T₂ T₁] using
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT2).mpr h₂.2.2.1).comp_sub_right T₁
  have hg2_int : IntegrableOn (fun τ ↦ f (xc τ) (uc τ)) (Ioc T₁ (T₁ + T₂)) :=
    (hg2_shift_int.mono_set Ioc_subset_Icc_self).congr_fun hg2_eq.symm measurableSet_Ioc
  have hg_int : IntegrableOn (fun τ ↦ f (xc τ) (uc τ)) (Icc 0 (T₁ + T₂)) := by
    rw [← Icc_union_Ioc_eq_Icc hT1 (by linarith)]; exact hg1_int.union hg2_int
  refine ⟨by positivity, hx_cont, hg_int, fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ T₁
  · have hcongr : EqOn (fun τ ↦ f (xc τ) (uc τ)) (fun τ ↦ f (x₁ τ) (u₁ τ)) (uIoc 0 t) := by
      rw [uIoc_of_le ht.1]; exact fun τ hτ ↦ hg1_eq ⟨hτ.1.le, hτ.2.trans ht1⟩
    change xc t = x₀ + ∫ τ in (0 : ℝ)..t, f (xc τ) (uc τ)
    rw [show xc t = x₁ t from concatHorizon_of_le T₁ x₁ x₂ t ht1,
      intervalIntegral.integral_congr_ae (Eventually.of_forall hcongr)]
    exact h₁.2.2.2 t ⟨ht.1, ht1⟩
  · have ht_gt : T₁ < t := not_le.mp ht1
    have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hT1).mpr hg1_int
    have hi2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_gt.le).mpr
      (hg2_int.mono_set (Ioc_subset_Ioc_right ht.2))
    change xc t = x₀ + ∫ τ in (0 : ℝ)..t, f (xc τ) (uc τ)
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hint1 : (∫ τ in (0 : ℝ)..T₁, f (xc τ) (uc τ)) = ∫ τ in (0 : ℝ)..T₁, f (x₁ τ) (u₁ τ) :=
      intervalIntegral.integral_congr (uIcc_of_le hT1 ▸ hg1_eq)
    have hint2 : (∫ τ in T₁..t, f (xc τ) (uc τ)) = ∫ s in (0 : ℝ)..(t - T₁), f (x₂ s) (u₂ s) := by
      have hcongr2 : EqOn (fun τ ↦ f (xc τ) (uc τ)) (fun τ ↦ f (x₂ (τ - T₁)) (u₂ (τ - T₁)))
          (uIoc T₁ t) := by
        rw [uIoc_of_le ht_gt.le]; exact fun τ hτ ↦ hg2_eq ⟨hτ.1, hτ.2.trans ht.2⟩
      rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hcongr2)]
      simpa only [sub_self] using
        intervalIntegral.integral_comp_sub_right (fun s ↦ f (x₂ s) (u₂ s)) T₁ (a := T₁) (b := t)
    rw [show xc t = x₂ (t - T₁) from concatHorizon_of_gt T₁ x₁ x₂ t ht_gt, hint1, hint2,
      h₂.2.2.2 (t - T₁) ⟨by linarith, by linarith [ht.2]⟩,
      h₁.2.2.2 T₁ ⟨hT1, le_rfl⟩, add_assoc]

/-- Finite-horizon NMPC Bolza performance index `∫_0^T Ψ(x(τ), u(τ)) dτ + Φ(x(T))`. -/
noncomputable def nmpcPerformance (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → ℝ) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
        (∫ τ in (0 : ℝ)..T, Ψ (x τ) (u τ)) + Φ (x T)

/-- Definitional equality for `nmpcPerformance`. -/
theorem nmpcPerformance_def (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → ℝ) (T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : nmpcPerformance Ψ Φ T x u =
        (∫ τ in (0 : ℝ)..T, Ψ (x τ) (u τ)) + Φ (x T) := rfl

@[simp, grind =] theorem nmpcPerformance_apply
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → ℝ) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    nmpcPerformance Ψ Φ T x u = (∫ τ in (0 : ℝ)..T, Ψ (x τ) (u τ)) + Φ (x T) := rfl

/-- Stage-cost regularity and class-$\mathcal{K}_\infty$ lower bound on `X × U`. -/
def IsStageCostOn (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (α_Ψ : ℝ → ℝ) (ρ_Ψ L_Ψ : ℝ) : Prop :=
  Ψ 0 0 = 0 ∧ ODE.IsClassKInf α_Ψ ∧ 0 ≤ L_Ψ ∧
    (∀ x ∈ X, ∀ u ∈ U, α_Ψ ‖x‖ + ρ_Ψ ≤ Ψ x u) ∧
    ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ u ∈ U, |Ψ x₁ u - Ψ x₂ u| ≤ L_Ψ * ‖x₁ - x₂‖

/-- Definitional equality for `IsStageCostOn`. -/
theorem isStageCostOn_def (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (α_Ψ : ℝ → ℝ) (ρ_Ψ L_Ψ : ℝ) :
    IsStageCostOn Ψ X U α_Ψ ρ_Ψ L_Ψ = (Ψ 0 0 = 0 ∧ ODE.IsClassKInf α_Ψ ∧ 0 ≤ L_Ψ ∧
      (∀ x ∈ X, ∀ u ∈ U, α_Ψ ‖x‖ + ρ_Ψ ≤ Ψ x u) ∧
      ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ u ∈ U, |Ψ x₁ u - Ψ x₂ u| ≤ L_Ψ * ‖x₁ - x₂‖) := rfl

@[grind =] theorem isStageCostOn_iff {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {α_Ψ : ℝ → ℝ} {ρ_Ψ L_Ψ : ℝ} :
    IsStageCostOn Ψ X U α_Ψ ρ_Ψ L_Ψ ↔ Ψ 0 0 = 0 ∧ ODE.IsClassKInf α_Ψ ∧ 0 ≤ L_Ψ ∧
      (∀ x ∈ X, ∀ u ∈ U, α_Ψ ‖x‖ + ρ_Ψ ≤ Ψ x u) ∧
      ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ u ∈ U, |Ψ x₁ u - Ψ x₂ u| ≤ L_Ψ * ‖x₁ - x₂‖ := Iff.rfl

/-- Literal discrete-composition terminal cost condition `Φ(f(x, κ(x))) - Φ(x) ≤ -Ψ(x, κ(x))`. -/
def IsDiscreteTerminalCostOn
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (α_low α_high : ℝ → ℝ)
        (κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (L_Φ : ℝ) : Prop :=
  ODE.IsClassKInf α_low ∧ ODE.IsClassKInf α_high ∧ Continuous κ ∧ κ 0 = 0 ∧ 0 ≤ L_Φ ∧
    (∀ x ∈ Ω, α_low ‖x‖ ≤ Φ x ∧ Φ x ≤ α_high ‖x‖) ∧
    (∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, |Φ x₁ - Φ x₂| ≤ L_Φ * ‖x₁ - x₂‖) ∧
    ∀ x ∈ Ω, Φ (f x (κ x)) - Φ x ≤ -Ψ x (κ x)

/-- Definitional equality for `IsDiscreteTerminalCostOn`. -/
theorem isDiscreteTerminalCostOn_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (α_low α_high : ℝ → ℝ)
        (κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (L_Φ : ℝ) :
    IsDiscreteTerminalCostOn f Ψ Φ Ω α_low α_high κ L_Φ =
      (ODE.IsClassKInf α_low ∧ ODE.IsClassKInf α_high ∧ Continuous κ ∧ κ 0 = 0 ∧ 0 ≤ L_Φ ∧
        (∀ x ∈ Ω, α_low ‖x‖ ≤ Φ x ∧ Φ x ≤ α_high ‖x‖) ∧
        (∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, |Φ x₁ - Φ x₂| ≤ L_Φ * ‖x₁ - x₂‖) ∧
        ∀ x ∈ Ω, Φ (f x (κ x)) - Φ x ≤ -Ψ x (κ x)) := rfl

/-- Continuous-time Lie-derivative terminal cost condition
`fderiv ℝ Φ x (f x (κ x)) ≤ -Ψ x (κ x)`. -/
def IsContinuousTerminalCostOn
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (α_low α_high : ℝ → ℝ)
        (κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (L_Φ : ℝ) : Prop :=
  ODE.IsClassKInf α_low ∧ ODE.IsClassKInf α_high ∧ Continuous κ ∧ κ 0 = 0 ∧ 0 ≤ L_Φ ∧
    (∀ x ∈ Ω, DifferentiableAt ℝ Φ x) ∧
    (∀ x ∈ Ω, α_low ‖x‖ ≤ Φ x ∧ Φ x ≤ α_high ‖x‖) ∧
    (∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, |Φ x₁ - Φ x₂| ≤ L_Φ * ‖x₁ - x₂‖) ∧
    ∀ x ∈ Ω, fderiv ℝ Φ x (f x (κ x)) ≤ -Ψ x (κ x)

/-- Definitional equality for `IsContinuousTerminalCostOn`. -/
theorem isContinuousTerminalCostOn_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (α_low α_high : ℝ → ℝ)
        (κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (L_Φ : ℝ) :
    IsContinuousTerminalCostOn f Ψ Φ Ω α_low α_high κ L_Φ =
      (ODE.IsClassKInf α_low ∧ ODE.IsClassKInf α_high ∧ Continuous κ ∧ κ 0 = 0 ∧ 0 ≤ L_Φ ∧
        (∀ x ∈ Ω, DifferentiableAt ℝ Φ x) ∧
        (∀ x ∈ Ω, α_low ‖x‖ ≤ Φ x ∧ Φ x ≤ α_high ‖x‖) ∧
        (∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, |Φ x₁ - Φ x₂| ≤ L_Φ * ‖x₁ - x₂‖) ∧
        ∀ x ∈ Ω, fderiv ℝ Φ x (f x (κ x)) ≤ -Ψ x (κ x)) := rfl

private lemma norm_euclidean_single {k : ℕ} (i : Fin k) (r : ℝ) :
    ‖EuclideanSpace.single i r‖ = |r| := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_single 2 (β := fun _ : Fin k ↦ ℝ) i r

/-- On `EuclideanSpace ℝ (Fin 1)` with `f x u = -x + u`, `κ x = -x`,
`Ψ x u = ‖x‖ ^ 2 + (1 / 10) * ‖u‖ ^ 2`, `Φ x = ‖x‖ ^ 2`, and `Ω = closedBall 0 1`,
`IsContinuousTerminalCostOn` holds whereas `IsDiscreteTerminalCostOn` fails at `x = 1/2`. -/
theorem not_isDiscreteTerminalCostOn_linear_continuous_example :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)
        := fun x u ↦ -x + u
    let κ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -x
    let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x u ↦ ‖x‖ ^ 2 +
        (1 / 10 : ℝ) * ‖u‖ ^ 2
    let Φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    IsContinuousTerminalCostOn f Ψ Φ Ω (fun r ↦ r ^ 2) (fun r ↦ r ^ 2) κ 2 ∧
      ∀ α_low α_high L_Φ, ¬ IsDiscreteTerminalCostOn f Ψ Φ Ω α_low α_high κ L_Φ := by
  dsimp only
  have hsq : ODE.IsClassKInf (fun r : ℝ ↦ r ^ 2) := ODE.isClassKInf_pow two_ne_zero
  have hfderiv (x : EuclideanSpace ℝ (Fin 1)) : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  refine ⟨⟨hsq, hsq, continuous_neg, neg_zero, by positivity,
    fun x _ ↦ (hfderiv x).differentiableAt, fun x _ ↦ ⟨le_rfl, le_rfl⟩,
    fun x₁ hx₁ x₂ hx₂ ↦ ?_, fun x _ ↦ ?_⟩, fun α_low α_high L_Φ hdisc ↦ ?_⟩
  · rw [mem_closedBall_zero_iff] at hx₁ hx₂
    have hsum : ‖x₁‖ + ‖x₂‖ ≤ 2 := by linarith
    have hdiff : |‖x₁‖ - ‖x₂‖| ≤ ‖x₁ - x₂‖ := abs_norm_sub_norm_le x₁ x₂
    calc |‖x₁‖ ^ 2 - ‖x₂‖ ^ 2|
      _ = |(‖x₁‖ + ‖x₂‖) * (‖x₁‖ - ‖x₂‖)| := by ring_nf
      _ = (‖x₁‖ + ‖x₂‖) * |‖x₁‖ - ‖x₂‖| := by rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 2 * ‖x₁ - x₂‖ := mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
  · rw [(hfderiv x).fderiv]
    have hinner : (2 • innerSL ℝ x) (-x + -x) = -4 * ‖x‖ ^ 2 := by
      rw [show (-x + -x : EuclideanSpace ℝ (Fin 1)) = (-2 : ℝ) • x by module]
      simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    rw [hinner]; dsimp only; rw [norm_neg]; nlinarith [sq_nonneg ‖x‖]
  · let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
    have hx₀_norm : ‖x₀‖ = 1 / 2 := by rw [norm_euclidean_single]; norm_num
    have hx₀_mem : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      rw [mem_closedBall_zero_iff, hx₀_norm]; norm_num
    have hfx₀_norm : ‖-x₀ + -x₀‖ = 1 := by
      rw [show (-x₀ + -x₀ : EuclideanSpace ℝ (Fin 1)) =
          (-2 : ℝ) • x₀ by module, norm_smul, Real.norm_eq_abs, hx₀_norm]
      norm_num
    have hineq := hdisc.2.2.2.2.2.2.2 x₀ hx₀_mem
    dsimp only at hineq; rw [hfx₀_norm, norm_neg, hx₀_norm] at hineq; norm_num at hineq

private lemma integrable_fderiv_comp_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x v : ℝ → E} {Φ : E → ℝ} {a b : ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hx_ac : AbsolutelyContinuousOnInterval x a b)
    (hd : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt x (v t) t) :
    IntervalIntegrable (fun t ↦ fderiv ℝ Φ (x t) (v t)) volume a b := by
  refine (hx_ac.comp_of_contDiffAt fun _ _ ↦ hΦ.contDiffAt).intervalIntegrable_deriv.congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [hd] with t hdt ht
  exact (HasFDerivAt.comp_hasDerivAt t
    (hΦ.differentiable one_ne_zero (x t)).hasFDerivAt (hdt ht)).deriv

/-- Under `IsContinuousTerminalCostOn` with `C¹` `Φ`, any closed-loop nominal trajectory remaining
in `Ω` on `[0, T]` satisfies `Φ (x T) + ∫ τ in 0..T, Ψ (x τ) (κ (x τ)) ≤ Φ x₀`. -/
theorem terminal_cost_decay_of_isContinuousTerminalCostOn
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
        {Φ : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {α_low α_high : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {L_Φ T : ℝ}
        {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)} (hΦ_c1 : ContDiff ℝ 1 Φ)
    (hterm : IsContinuousTerminalCostOn f Ψ Φ Ω α_low α_high κ L_Φ)
    (hx : IsNominalTrajectoryOn f T x₀ x (fun t ↦ κ (x t))) (hΩ : ∀ t ∈ Icc 0 T, x t ∈ Ω)
    (hΨ_int : IntegrableOn (fun t ↦ Ψ (x t) (κ (x t))) (Icc 0 T)) :
    Φ (x T) + ∫ τ in (0 : ℝ)..T, Ψ (x τ) (κ (x τ)) ≤ Φ x₀ := by
  have hx_pair : AbsolutelyContinuousOnInterval x 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (f (x t) (κ (x t))) t :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := x) (g := fun t ↦ f (x t) (κ (x t))) hx.1 hx.2.2.1).mpr
      fun t ht ↦ by rw [hx.apply_zero]; exact hx.2.2.2 t ht
  obtain ⟨hx_ac, hx_deriv⟩ := hx_pair
  have hderiv_uIoc : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt x (f (x t) (κ (x t))) t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hx_deriv] with t ht hmem
    rw [uIoc_of_le hx.1] at hmem; exact ht (Ioc_subset_Icc_self hmem)
  have hftc : (∫ t in (0 : ℝ)..T, fderiv ℝ Φ (x t) (f (x t) (κ (x t)))) = Φ (x T) - Φ (x 0) :=
    hx_ac.integral_fderiv_apply_eq_sub hderiv_uIoc hΦ_c1
  have hfderiv_int := integrable_fderiv_comp_of_contDiff hΦ_c1 hx_ac hderiv_uIoc
  have hΨ_ii : IntervalIntegrable (fun t ↦ -Ψ (x t) (κ (x t))) volume 0 T :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr hΨ_int).neg
  have hmono : (∫ t in (0 : ℝ)..T, fderiv ℝ Φ (x t) (f (x t) (κ (x t)))) ≤
      ∫ t in (0 : ℝ)..T, -Ψ (x t) (κ (x t)) :=
    intervalIntegral.integral_mono_on hx.1 hfderiv_int hΨ_ii fun t ht ↦
      hterm.2.2.2.2.2.2.2.2 (x t) (hΩ t ht)
  rw [hftc, hx.apply_zero, intervalIntegral.integral_neg] at hmono; linarith

/-- Sublevel invariance of `{x | V x ≤ μ}` along integral curves under a collar decay bound
on `μ - η ≤ V(x(t)) ≤ μ + η` (`0 < η`). -/
theorem sublevel_invariance_of_collar_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T μ η : ℝ} {x₀ : E} {x v : ℝ → E} {V : E → ℝ}
    (hT : 0 ≤ T) (hη : 0 < η) (hV : ContDiff ℝ 1 V)
    (hx_cont : ContinuousOn x (Icc 0 T)) (hv_int : IntegrableOn v (Icc 0 T))
    (hx_eq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, v τ) (hx₀ : V x₀ ≤ μ)
    (hdecay : ∀ t ∈ Icc 0 T, μ - η ≤ V (x t) → V (x t) ≤ μ + η →
      fderiv ℝ V (x t) (v t) ≤ 0) :
    ∀ t ∈ Icc 0 T, V (x t) ≤ μ := by
  have hx_0 : x 0 = x₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hx_eq 0 ⟨le_rfl, hT⟩
  have hx_pair : AbsolutelyContinuousOnInterval x 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (v t) t :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := x) (g := v) hT hv_int).mpr fun t ht ↦ by rw [hx_0]; exact hx_eq t ht
  obtain ⟨hx_ac, hx_deriv⟩ := hx_pair
  intro t₁ ht₁
  by_contra hnot
  have hgt : μ < V (x t₁) := not_le.mp hnot
  have hcont : ContinuousOn (fun s ↦ V (x s)) (Icc 0 t₁) :=
    hV.continuous.comp_continuousOn (hx_cont.mono (Icc_subset_Icc_right ht₁.2))
  let S : Set ℝ := {s ∈ Icc 0 t₁ | V (x s) ≤ μ}
  let t₀ := sSup S
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht₁.1⟩, by simpa [hx_0] using hx₀⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 fun h ↦ by linarith [h ▸ ht₀_mem.2]
  have hVt₀_eq : V (x t₀) = μ := by
    refine le_antisymm ht₀_mem.2 (by_contra fun hlt_μ ↦ ?_)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont t₀ ht₀_mem.1)
      (μ - V (x t₀)) (sub_pos.mpr (not_le.mp hlt_μ))
    let s₁ : ℝ := min t₁ (t₀ + δ / 2)
    have ht₀_lt_s₁ : t₀ < s₁ := lt_min ht₀_lt (by linarith)
    have hs₁_mem : s₁ ∈ Icc 0 t₁ := ⟨ht₀_mem.1.1.trans ht₀_lt_s₁.le, min_le_left _ _⟩
    have hdist : dist s₁ t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₀_lt_s₁.le)]
      exact (sub_le_sub_right (min_le_right _ _) t₀).trans_lt (by linarith)
    have hVs₁ := hδ hs₁_mem hdist; rw [Real.dist_eq] at hVs₁
    exact not_le_of_gt ht₀_lt_s₁ (le_csSup hS_bdd ⟨hs₁_mem, by linarith [(abs_lt.mp hVs₁).2]⟩)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont t₀ ht₀_mem.1) η hη
  let t₂ : ℝ := min t₁ (t₀ + δ / 2)
  have ht₀_lt_t₂ : t₀ < t₂ := lt_min ht₀_lt (by linarith)
  have ht₂_le_t₁ : t₂ ≤ t₁ := min_le_left _ _
  have hV_t₂_gt : μ < V (x t₂) :=
    not_le.mp fun hle ↦ not_le_of_gt ht₀_lt_t₂
      (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans ht₀_lt_t₂.le, ht₂_le_t₁⟩, hle⟩)
  have hcollar : ∀ s ∈ Icc t₀ t₂, μ - η ≤ V (x s) ∧ V (x s) ≤ μ + η := by
    intro s hs
    have hdist : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      exact (sub_le_sub_right (hs.2.trans (min_le_right _ _)) t₀).trans_lt (by linarith)
    have hlt := hδ ⟨ht₀_mem.1.1.trans hs.1, hs.2.trans ht₂_le_t₁⟩ hdist
    rw [Real.dist_eq, hVt₀_eq] at hlt
    exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩
  have hx_ac_sub : AbsolutelyContinuousOnInterval x t₀ t₂ :=
    hx_ac.mono (by
      rw [uIcc_of_le ht₀_lt_t₂.le, uIcc_of_le hT]
      exact Icc_subset_Icc ht₀_mem.1.1 (ht₂_le_t₁.trans ht₁.2))
  have hderiv_sub : ∀ᵐ s, s ∈ uIoc t₀ t₂ → HasDerivAt x (v s) s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hx_deriv] with s hs hmem
    rw [uIoc_of_le ht₀_lt_t₂.le] at hmem
    exact hs ⟨ht₀_mem.1.1.trans hmem.1.le, hmem.2.trans (ht₂_le_t₁.trans ht₁.2)⟩
  have hftc := hx_ac_sub.integral_fderiv_apply_eq_sub hderiv_sub hV
  have hfderiv_int := integrable_fderiv_comp_of_contDiff hV hx_ac_sub hderiv_sub
  have hnonpos : (∫ s in t₀..t₂, fderiv ℝ V (x s) (v s)) ≤ 0 := by
    rw [← intervalIntegral.integral_zero (a := t₀) (b := t₂)]
    exact intervalIntegral.integral_mono_on ht₀_lt_t₂.le hfderiv_int intervalIntegrable_const
      fun s hs ↦ hdecay s ⟨ht₀_mem.1.1.trans hs.1, hs.2.trans (ht₂_le_t₁.trans ht₁.2)⟩
        (hcollar s hs).1 (hcollar s hs).2
  linarith

/-- Sublevel invariance of `{x | Φ x ≤ μ}` along closed-loop nominal trajectories under
`IsContinuousTerminalCostOn` on `{x | Φ x ≤ μ + η}`. -/
theorem sublevel_invariant_of_isContinuousTerminalCostOn
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
        {Φ : EuclideanSpace ℝ (Fin n) → ℝ} {α_low α_high : ℝ → ℝ}
        {κ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L_Φ μ η T : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)} (hη : 0 < η)
        (hΦ_c1 : ContDiff ℝ 1 Φ)
    (hterm : IsContinuousTerminalCostOn f Ψ Φ {z | Φ z ≤ μ + η} α_low α_high κ L_Φ)
    (hΨ_nonneg : ∀ z, Φ z ≤ μ + η → 0 ≤ Ψ z (κ z)) (hx₀ : Φ x₀ ≤ μ)
    (hx : IsNominalTrajectoryOn f T x₀ x (fun t ↦ κ (x t))) :
    ∀ t ∈ Icc 0 T, Φ (x t) ≤ μ :=
  sublevel_invariance_of_collar_fderiv hx.1 hη hΦ_c1 hx.2.1 hx.2.2.1 hx.2.2.2 hx₀
    fun t _ _ hle ↦ (hterm.2.2.2.2.2.2.2.2 (x t) hle).trans
      (neg_nonpos.mpr (hΨ_nonneg (x t) hle))

/-- Admissible state-input trajectory pairs `(x, u)` for the nominal FHOCP starting at `x₀ ∈ X`
with terminal constraint `x(T) ∈ Ω`. -/
def AdmissibleNominalPairs
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : Set
        ((ℝ → EuclideanSpace ℝ (Fin n)) × (ℝ → EuclideanSpace ℝ (Fin m))) :=
  {p | IsNominalTrajectoryOn f T x₀ p.1 p.2 ∧
    (∀ t ∈ Icc 0 T, p.1 t ∈ X ∧ p.2 t ∈ U) ∧ p.1 T ∈ Ω}

/-- Definitional equality for `AdmissibleNominalPairs`. -/
theorem admissibleNominalPairs_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    AdmissibleNominalPairs f X U Ω T x₀ =
      {p | IsNominalTrajectoryOn f T x₀ p.1 p.2 ∧
        (∀ t ∈ Icc 0 T, p.1 t ∈ X ∧ p.2 t ∈ U) ∧ p.1 T ∈ Ω} := rfl

@[simp, grind =] theorem mem_admissibleNominalPairs_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {U : Set (EuclideanSpace ℝ (Fin m))} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
        {x₀ : EuclideanSpace ℝ (Fin n)}
        {p : (ℝ → EuclideanSpace ℝ (Fin n)) × (ℝ → EuclideanSpace ℝ (Fin m))} :
    p ∈ AdmissibleNominalPairs f X U Ω T x₀ ↔
      IsNominalTrajectoryOn f T x₀ p.1 p.2 ∧
        (∀ t ∈ Icc 0 T, p.1 t ∈ X ∧ p.2 t ∈ U) ∧ p.1 T ∈ Ω := Iff.rfl

/-- Finite-horizon NMPC feasibility of a sampling state `x₀ ∈ X`. -/
def IsFeasibleState
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  x₀ ∈ X ∧ (AdmissibleNominalPairs f X U Ω T x₀).Nonempty

/-- Definitional equality for `IsFeasibleState`. -/
theorem isFeasibleState_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsFeasibleState f X U Ω T x₀ = (x₀ ∈ X ∧ (AdmissibleNominalPairs f X U Ω T x₀).Nonempty) := rfl

@[simp, grind =] theorem isFeasibleState_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {U : Set (EuclideanSpace ℝ (Fin m))} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
        {x₀ : EuclideanSpace ℝ (Fin n)} :
    IsFeasibleState f X U Ω T x₀ ↔ x₀ ∈ X ∧ ∃ (x : ℝ → EuclideanSpace ℝ (Fin n))
        (u : ℝ → EuclideanSpace ℝ (Fin m)),
      IsNominalTrajectoryOn f T x₀ x u ∧ (∀ t ∈ Icc 0 T, x t ∈ X ∧ u t ∈ U) ∧ x T ∈ Ω :=
  ⟨fun ⟨hx₀, ⟨x, u⟩, hp⟩ ↦ ⟨hx₀, x, u, hp⟩, fun ⟨hx₀, x, u, hp⟩ ↦ ⟨hx₀, ⟨x, u⟩, hp⟩⟩

/-- Optimal value `inf` of the FHOCP objective `nmpcPerformance` over `AdmissibleNominalPairs`
(guarded to `0` if `AdmissibleNominalPairs` is empty). -/
noncomputable def fhocpOptimalValue
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
        (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if (AdmissibleNominalPairs f X U Ω T x₀).Nonempty then
    sInf ((fun p : (ℝ → EuclideanSpace ℝ (Fin n)) × (ℝ → EuclideanSpace ℝ (Fin m)) ↦
      nmpcPerformance Ψ Φ T p.1 p.2) '' AdmissibleNominalPairs f X U Ω T x₀)
  else 0

/-- Definitional equality for `fhocpOptimalValue`. -/
theorem fhocpOptimalValue_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
        (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fhocpOptimalValue f Ψ Φ X U Ω T x₀ =
      @ite ℝ (AdmissibleNominalPairs f X U Ω T x₀).Nonempty (Classical.propDecidable _)
        (sInf ((fun p : (ℝ → EuclideanSpace ℝ (Fin n)) × (ℝ → EuclideanSpace ℝ (Fin m)) ↦
          nmpcPerformance Ψ Φ T p.1 p.2) '' AdmissibleNominalPairs f X U Ω T x₀))
        0 := rfl

/-- Optimal pair `(x⋆, u⋆)` solving the FHOCP `argmin` over `AdmissibleNominalPairs`. -/
def IsFHOCPMinimizer
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
        (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (x_star : ℝ → EuclideanSpace ℝ (Fin n)) (u_star : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  (x_star, u_star) ∈ AdmissibleNominalPairs f X U Ω T x₀ ∧
    ∀ p ∈ AdmissibleNominalPairs f X U Ω T x₀,
      nmpcPerformance Ψ Φ T x_star u_star ≤ nmpcPerformance Ψ Φ T p.1 p.2

/-- Definitional equality for `IsFHOCPMinimizer`. -/
theorem isFHOCPMinimizer_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
        (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (x_star : ℝ → EuclideanSpace ℝ (Fin n)) (u_star : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsFHOCPMinimizer f Ψ Φ X U Ω T x₀ x_star u_star =
      ((x_star, u_star) ∈ AdmissibleNominalPairs f X U Ω T x₀ ∧
        ∀ p ∈ AdmissibleNominalPairs f X U Ω T x₀,
          nmpcPerformance Ψ Φ T x_star u_star ≤ nmpcPerformance Ψ Φ T p.1 p.2) := rfl

/-- Any FHOCP minimizer realizes `fhocpOptimalValue` and certifies feasibility when `x₀ ∈ X`. -/
theorem IsFHOCPMinimizer.fhocpOptimalValue_eq
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
        {U : Set (EuclideanSpace ℝ (Fin m))} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
        {x₀ : EuclideanSpace ℝ (Fin n)}
    {x_star : ℝ → EuclideanSpace ℝ (Fin n)} {u_star : ℝ → EuclideanSpace ℝ (Fin m)}
    (hmin : IsFHOCPMinimizer f Ψ Φ X U Ω T x₀ x_star u_star) :
    fhocpOptimalValue f Ψ Φ X U Ω T x₀ = nmpcPerformance Ψ Φ T x_star u_star := by
  have hne : (AdmissibleNominalPairs f X U Ω T x₀).Nonempty := ⟨(x_star, u_star), hmin.1⟩
  rw [fhocpOptimalValue_def]
  split_ifs
  exact IsLeast.csInf_eq ⟨⟨(x_star, u_star), hmin.1, rfl⟩,
    by rintro _ ⟨p, hp, rfl⟩; exact hmin.2 p hp⟩

/-- Under `IsStageCostOn` and nonnegative terminal cost `0 ≤ Φ` on `Ω`, `nmpcPerformance` is
bounded below by `T * ρ_Ψ` on every admissible trajectory pair, provided stage costs are
interval-integrable along admissible pairs. -/
theorem bddBelow_nmpcPerformance_of_isStageCostOn
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} {X : Set (EuclideanSpace ℝ (Fin n))}
        {U : Set (EuclideanSpace ℝ (Fin m))} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
        {x₀ : EuclideanSpace ℝ (Fin n)}
    {α_Ψ : ℝ → ℝ} {ρ_Ψ L_Ψ : ℝ}
    (hΨ : IsStageCostOn Ψ X U α_Ψ ρ_Ψ L_Ψ) (hΦ_nn : ∀ z ∈ Ω, 0 ≤ Φ z)
    (hint : ∀ p ∈ AdmissibleNominalPairs f X U Ω T x₀,
      IntervalIntegrable (fun τ ↦ Ψ (p.1 τ) (p.2 τ)) volume 0 T) :
    BddBelow
      ((fun p : (ℝ → EuclideanSpace ℝ (Fin n)) × (ℝ → EuclideanSpace ℝ (Fin m)) ↦
        nmpcPerformance Ψ Φ T p.1 p.2) '' AdmissibleNominalPairs f X U Ω T x₀) := by
  refine ⟨T * ρ_Ψ, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hT : 0 ≤ T := hp.1.1
  have hpt : ∀ τ ∈ Icc 0 T, ρ_Ψ ≤ Ψ (p.1 τ) (p.2 τ) := fun τ hτ ↦ by
    have h1 := hΨ.2.2.2.1 (p.1 τ) (hp.2.1 τ hτ).1 (p.2 τ) (hp.2.1 τ hτ).2
    have h2 : 0 ≤ α_Ψ ‖p.1 τ‖ := hΨ.2.1.isClassK.nonneg (norm_nonneg _)
    linarith
  have hint_le : T * ρ_Ψ ≤ ∫ τ in (0 : ℝ)..T, Ψ (p.1 τ) (p.2 τ) := by
    have hconst : (∫ _ in (0 : ℝ)..T, ρ_Ψ) = T * ρ_Ψ := by
      simp [intervalIntegral.integral_const]
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hT intervalIntegrable_const (hint p hp) hpt
  have hterm_nn : 0 ≤ Φ (p.1 T) := hΦ_nn (p.1 T) hp.2.2
  dsimp only
  rw [nmpcPerformance_apply]
  linarith

/-- Finite-horizon NMPC feasible region `{x₀ | IsFeasibleState f X U Ω T x₀}`. -/
def feasibleRegion
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
        {x₀ | IsFeasibleState f X U Ω T x₀}

/-- Definitional equality for `feasibleRegion`. -/
theorem feasibleRegion_def
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) :
    feasibleRegion f X U Ω T = {x₀ | IsFeasibleState f X U Ω T x₀} := rfl

@[simp, grind =] theorem mem_feasibleRegion_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {U : Set (EuclideanSpace ℝ (Fin m))} {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ}
        {x₀ : EuclideanSpace ℝ (Fin n)} :
    x₀ ∈ feasibleRegion f X U Ω T ↔ IsFeasibleState f X U Ω T x₀ := Iff.rfl

/-- A feasible region `F` is full relative to `X` if `F = X`. -/
def IsFullFeasibleRegion (X F : Set (EuclideanSpace ℝ (Fin n))) : Prop := F = X

/-- Definitional equality for `IsFullFeasibleRegion`. -/
theorem isFullFeasibleRegion_def (X F : Set (EuclideanSpace ℝ (Fin n)))
    : IsFullFeasibleRegion X F = (F = X) := rfl

@[simp, grind =] theorem isFullFeasibleRegion_iff {X F : Set (EuclideanSpace ℝ (Fin n))} :
    IsFullFeasibleRegion X F ↔ F = X := Iff.rfl

/-- A feasible region `F` is globally full if `F = X` and `X = Set.univ`. -/
def IsGloballyFullFeasibleRegion (X F : Set (EuclideanSpace ℝ (Fin n))) : Prop := F = X ∧ X = univ

/-- Definitional equality for `IsGloballyFullFeasibleRegion`. -/
theorem isGloballyFullFeasibleRegion_def (X F : Set (EuclideanSpace ℝ (Fin n))) :
    IsGloballyFullFeasibleRegion X F = (F = X ∧ X = univ) := rfl

@[simp, grind =] theorem isGloballyFullFeasibleRegion_iff {X F : Set (EuclideanSpace ℝ (Fin n))} :
    IsGloballyFullFeasibleRegion X F ↔ F = X ∧ X = univ := Iff.rfl

/-- Every feasible state belongs to `X`. -/
theorem feasibleRegion_subset_state
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) : feasibleRegion f X U Ω T ⊆ X := fun _ hx ↦ hx.1

/-- At horizon `T = 0` with `U` nonempty, `feasibleRegion f X U Ω 0 = X ∩ Ω`. -/
theorem feasibleRegion_zero_eq
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : U.Nonempty) (Ω : Set (EuclideanSpace ℝ (Fin n))) : feasibleRegion f X U Ω 0 = X ∩ Ω := by
  obtain ⟨u₀, hu₀⟩ := hU
  ext x₀; constructor
  · rintro ⟨hxX, ⟨x, _⟩, hx, _, hxΩ⟩; exact ⟨hxX, hx.apply_zero ▸ hxΩ⟩
  · rintro ⟨hxX, hxΩ⟩
    refine ⟨hxX, ⟨fun _ ↦ x₀, fun _ ↦ u₀⟩,
      ⟨le_rfl, continuousOn_const,
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ f x₀ u₀) (Icc 0 0)).integrableOn_Icc,
        fun t ht ↦ ?_⟩,
      fun _ _ ↦ ⟨hxX, hu₀⟩, hxΩ⟩
    rw [Icc_self, mem_singleton_iff] at ht; subst ht; simp

/-- Enlarging the terminal region `Ω₁ ⊆ Ω₂` enlarges `feasibleRegion`. -/
theorem feasibleRegion_mono_terminal
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω₁ ⊆ Ω₂) (T : ℝ) :
    feasibleRegion f X U Ω₁ T ⊆ feasibleRegion f X U Ω₂ T := by
  rintro x₀ ⟨hx₀, ⟨x, u⟩, hx, hXU, hxT⟩; exact ⟨hx₀, ⟨x, u⟩, hx, hXU, hΩ hxT⟩

/-- If every `z ∈ Ω` has a length-`Δ` feasible continuation, `feasibleRegion` grows at `T + Δ`. -/
theorem feasibleRegion_mono_horizon
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ) {Δ : ℝ} (hΩ_feas : Ω ⊆ feasibleRegion f X U Ω Δ) :
    feasibleRegion f X U Ω T ⊆ feasibleRegion f X U Ω (T + Δ) := by
  rintro x₀ ⟨hx₀, ⟨x₁, u₁⟩, hx₁, hXU₁, hx₁T⟩
  obtain ⟨_, ⟨x₂, u₂⟩, hx₂, hXU₂, hx₂Δ⟩ := hΩ_feas hx₁T
  refine ⟨hx₀, ⟨concatHorizon T x₁ x₂, concatHorizon T u₁ u₂⟩, hx₁.concat hx₂,
    fun t ht ↦ ?_, ?_⟩
  · by_cases htT : t ≤ T
    · simpa only [concatHorizon_of_le T _ _ t htT] using hXU₁ t ⟨ht.1, htT⟩
    · simpa only [concatHorizon_of_gt T _ _ t (not_le.mp htT)] using
        hXU₂ (t - T) ⟨by linarith [not_le.mp htT], by linarith [ht.2]⟩
  · rcases hx₂.1.eq_or_lt with rfl | hΔ_pos
    · simpa only [add_zero, concatHorizon_of_le T _ _ T le_rfl] using hx₁T
    · simpa only [concatHorizon_of_gt T _ _ (T + Δ) (lt_add_of_pos_right T hΔ_pos),
        add_sub_cancel_left] using hx₂Δ

/-- For `1 ≤ n` and compact `X`, `F` can never be a globally full feasible region. -/
theorem not_isGloballyFullFeasibleRegion_of_isCompact (hn : 1 ≤ n)
    {X F : Set (EuclideanSpace ℝ (Fin n))} (hX : IsCompact X) : ¬ IsGloballyFullFeasibleRegion X F
        := by
  rintro ⟨_, rfl⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hX.isBounded
  have hv_mem : EuclideanSpace.single ⟨0, hn⟩ (max R 0 + 1) ∈ Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin n)) R :=
    hR (mem_univ _)
  rw [mem_closedBall_zero_iff, norm_euclidean_single, abs_of_nonneg (by positivity)] at hv_mem
  linarith [le_max_left R 0]

end TrajectoriesAndFeasibility

end Papers.arxiv_2012_03428
