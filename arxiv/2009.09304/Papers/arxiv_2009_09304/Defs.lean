module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Vaškevičius, Nikita Zhivotovskiy,
   "Suboptimality of constrained least squares and improvements via non-linear predictors",
   arXiv:2009.09304v2 (https://arxiv.org/abs/2009.09304; DOI: 10.3150/22-bej1465; preprint
   2020, rev. 2021; Bernoulli 29(1), 473–495, 2023). Original paper copyright (c) 2020–2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Core Regression, Constrained Least Squares, and Excess-Loss Definitions

This module develops the foundational regression setup, population risk, constrained and
unconstrained optimal predictors, Bernstein class condition, and empirical excess-loss
localization of Vaškevičius and Zhivotovskiy, *Suboptimality of constrained least squares and
improvements via non-linear predictors* (`arXiv:2009.09304v2`, *Bernoulli* 29(1), 2023) in Lean 4
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_09304.ballConstraint`: Euclidean parameter ball `{ω ∈ ℝ^d | ‖ω‖ ≤ b}`.
- `Papers.arxiv_2009_09304.risk`, `Papers.arxiv_2009_09304.predictorRisk`,
  `Papers.arxiv_2009_09304.constrainedMinRisk`,
  `Papers.arxiv_2009_09304.unconstrainedMinRisk`: population squared-loss risks and optimal
  constrained/unconstrained benchmark risks.
- `Papers.arxiv_2009_09304.IsCovariateBounded`,
  `Papers.arxiv_2009_09304.IsResponseBounded`,
  `Papers.arxiv_2009_09304.HasSquareIntegrableResponse`,
  `Papers.arxiv_2009_09304.IsBoundedRegressionLaw`: standing regression law predicates.
- `Papers.arxiv_2009_09304.IsOptimalPredictor`,
  `Papers.arxiv_2009_09304.IsUnconstrainedOptimalPredictor`,
  `Papers.arxiv_2009_09304.exists_isOptimalPredictor`: population risk minimizers and existence.
- `Papers.arxiv_2009_09304.noiseFunc`,
  `Papers.arxiv_2009_09304.IsOptimalPredictor.integral_noiseFunc_mul_inner_le_zero`,
  `Papers.arxiv_2009_09304.risk_sub_ge_l2_sq`: population residual `ξ(X, Y)`, first-order
  optimality, and quadratic Bernstein class inequality.
- `Papers.arxiv_2009_09304.empiricalSumSqLoss`,
  `Papers.arxiv_2009_09304.IsConstrainedERM`,
  `Papers.arxiv_2009_09304.exists_isConstrainedERM`,
  `Papers.arxiv_2009_09304.empExcessLoss`,
  `Papers.arxiv_2009_09304.empQuadraticProcess`,
  `Papers.arxiv_2009_09304.empMultiplierProcess`,
  `Papers.arxiv_2009_09304.empExcessLoss_eq_add`,
  `Papers.arxiv_2009_09304.empExcessLoss_centered_ge`: constrained ERM and excess-loss
  localization decomposition.

## Source correspondence

- Section 1.3 (Notation): `ballConstraint`, `risk`, `predictorRisk`, `IsCovariateBounded`,
  `IsResponseBounded`, `HasSquareIntegrableResponse`, `IsOptimalPredictor`, `noiseFunc`,
  `empiricalSumSqLoss`, `IsConstrainedERM`.
- Section 4.1: `risk_sub_ge_l2_sq`, `empExcessLoss`, `empQuadraticProcess`,
  `empMultiplierProcess`, `popQuadraticProcess`, `popMultiplierProcess`,
  `empExcessLoss_eq_add`, `empExcessLoss_centered_ge`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2009_09304

/-! ### 1. Constraint Ball and Covariate/Sample Bridges -/

/-- Closed Euclidean ball `{ω ∈ ℝ^d | ‖ω‖ ≤ b}` of radius `b` in `EuclideanSpace ℝ (Fin d)`. -/
def ballConstraint (d : ℕ) (b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 b

/-- Definitional expansion of `ballConstraint`. -/
theorem ballConstraint_def (d : ℕ) (b : ℝ) : ballConstraint d b = Metric.closedBall 0 b := rfl

/-- Membership in `ballConstraint d b` is equivalent to `‖ω‖ ≤ b`. -/
@[simp, grind =]
theorem mem_ballConstraint_iff {d : ℕ} {b : ℝ} {ω : EuclideanSpace ℝ (Fin d)} :
    ω ∈ ballConstraint d b ↔ ‖ω‖ ≤ b := by simp [ballConstraint]

/-- Convexity of `ballConstraint d b`. -/
theorem convex_ballConstraint (d : ℕ) (b : ℝ) : Convex ℝ (ballConstraint d b) :=
  convex_closedBall 0 b

/-- Compactness of `ballConstraint d b` in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_ballConstraint (d : ℕ) (b : ℝ) : IsCompact (ballConstraint d b) :=
  isCompact_closedBall 0 b

/-- Closedness of `ballConstraint d b`. -/
theorem isClosed_ballConstraint (d : ℕ) (b : ℝ) : IsClosed (ballConstraint d b) :=
  Metric.isClosed_closedBall

/-- The origin belongs to `ballConstraint d b` whenever `0 ≤ b`. -/
theorem zero_mem_ballConstraint {d : ℕ} {b : ℝ} (hb : 0 ≤ b) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ ballConstraint d b := by simpa [ballConstraint] using hb

/-- Nonemptiness of `ballConstraint d b` whenever `0 ≤ b`. -/
theorem nonempty_ballConstraint {d : ℕ} {b : ℝ} (hb : 0 ≤ b) :
    (ballConstraint d b).Nonempty := ⟨0, zero_mem_ballConstraint hb⟩

/-- Monotonicity of `ballConstraint d` in the radius parameter. -/
theorem ballConstraint_mono {d : ℕ} {b₁ b₂ : ℝ} (h : b₁ ≤ b₂) :
    ballConstraint d b₁ ⊆ ballConstraint d b₂ := Metric.closedBall_subset_closedBall h

/-- Sample covariate extractor on `Fin n → EuclideanSpace ℝ (Fin d) × ℝ`. -/
def sampleCovariates {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ (s i).1

/-- Definitional expansion of `sampleCovariates`. -/
theorem sampleCovariates_def {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    sampleCovariates s = fun i ↦ (s i).1 := rfl

/-- Evaluation of `sampleCovariates` at index `i`. -/
@[simp, grind =]
theorem sampleCovariates_apply {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin n) :
    sampleCovariates s i = (s i).1 := rfl

/-- Sample response extractor on `Fin n → EuclideanSpace ℝ (Fin d) × ℝ`. -/
def sampleResponses {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) : Fin n → ℝ :=
  fun i ↦ (s i).2

/-- Definitional expansion of `sampleResponses`. -/
theorem sampleResponses_def {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    sampleResponses s = fun i ↦ (s i).2 := rfl

/-- Evaluation of `sampleResponses` at index `i`. -/
@[simp, grind =]
theorem sampleResponses_apply {d n : ℕ} (s : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) (i : Fin n) :
    sampleResponses s i = (s i).2 := rfl

/-- Bundles random covariates `X` and responses `Y` into a product-space sample. -/
def bundleSample {Ω : Type*} {d n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → Ω → ℝ) (ω₀ : Ω) : Fin n → EuclideanSpace ℝ (Fin d) × ℝ :=
  fun i ↦ (X i ω₀, Y i ω₀)

/-- Definitional expansion of `bundleSample`. -/
theorem bundleSample_def {Ω : Type*} {d n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → Ω → ℝ) (ω₀ : Ω) : bundleSample X Y ω₀ = fun i ↦ (X i ω₀, Y i ω₀) := rfl

/-- Evaluation of `bundleSample` at sample index `i`. -/
@[simp, grind =]
theorem bundleSample_apply {Ω : Type*} {d n : ℕ} (X : Fin n → Ω → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → Ω → ℝ) (ω₀ : Ω) (i : Fin n) : bundleSample X Y ω₀ i = (X i ω₀, Y i ω₀) := rfl

/-- Extracting covariates from `bundleSample X Y ω₀` recovers `fun i ↦ X i ω₀`. -/
@[simp, grind =]
theorem sampleCovariates_bundleSample {Ω : Type*} {d n : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ω → ℝ) (ω₀ : Ω) :
    sampleCovariates (bundleSample X Y ω₀) = fun i ↦ X i ω₀ := rfl

/-- Extracting responses from `bundleSample X Y ω₀` recovers `fun i ↦ Y i ω₀`. -/
@[simp, grind =]
theorem sampleResponses_bundleSample {Ω : Type*} {d n : ℕ}
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ω → ℝ) (ω₀ : Ω) :
    sampleResponses (bundleSample X Y ω₀) = fun i ↦ Y i ω₀ := rfl

/-- Predicate stating that `(X i, Y i)` for `i : Fin n` form an i.i.d. sample drawn from `P`. -/
def IsIIDSample {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ} (μ : Measure Ω)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ω → ℝ) : Prop :=
  iIndepFun (fun i ω₀ ↦ (X i ω₀, Y i ω₀)) μ ∧
    ∀ i : Fin n, HasLaw (fun ω₀ ↦ (X i ω₀, Y i ω₀)) P μ

/-- Definitional characterization of `IsIIDSample`. -/
theorem isIIDSample_def {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ} (μ : Measure Ω)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ω → ℝ) :
    IsIIDSample μ P X Y ↔
      iIndepFun (fun i ω₀ ↦ (X i ω₀, Y i ω₀)) μ ∧
        ∀ i : Fin n, HasLaw (fun ω₀ ↦ (X i ω₀, Y i ω₀)) P μ := Iff.rfl

/-- Equivalence characterization of `IsIIDSample`. -/
@[simp, grind =]
theorem isIIDSample_iff {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ} {μ : Measure Ω}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ} :
    IsIIDSample μ P X Y ↔
      iIndepFun (fun i ω₀ ↦ (X i ω₀, Y i ω₀)) μ ∧
        ∀ i : Fin n, HasLaw (fun ω₀ ↦ (X i ω₀, Y i ω₀)) P μ := Iff.rfl

/-- An i.i.d. sample `(X, Y)` from `P` induces the product law `Measure.pi (fun _ : Fin n ↦ P)`. -/
theorem IsIIDSample.hasLaw_bundleSample {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    {μ : Measure Ω} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ} (h : IsIIDSample μ P X Y) :
    HasLaw (bundleSample X Y) (Measure.pi fun _ : Fin n ↦ P) μ := h.1.hasLaw_pi h.2

/-- Coordinate projections on `(Fin n → EuclideanSpace ℝ (Fin d) × ℝ)` form an i.i.d. sample. -/
theorem isIIDSample_pi {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    [IsProbabilityMeasure P] :
    IsIIDSample (Measure.pi fun _ : Fin n ↦ P) P (fun i s ↦ (s i).1) (fun i s ↦ (s i).2) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · simpa only [Prod.mk.eta] using (iIndepFun_pi (μ := fun _ : Fin n ↦ P)
      (X := fun _ (z : EuclideanSpace ℝ (Fin d) × ℝ) ↦ z) (fun _ ↦ aemeasurable_id))
  · simpa only [Prod.mk.eta] using
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ P) i).hasLaw

/-! ### 2. Population Risk, Standing Distributional Predicates, and Optimal Predictors -/

/-- Population squared-loss risk `R(ω) = ∫ (y - ⟪ω, x⟫)^2 dP(x, y)` of a linear predictor `ω`. -/
def risk {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ω : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ z, (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2 ∂P

/-- Definitional expansion of `risk`. -/
theorem risk_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ω : EuclideanSpace ℝ (Fin d)) : risk P ω = ∫ z, (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2 ∂P := rfl

/-- At `ω = 0`, `risk P 0` equals `∫ z.2 ^ 2 ∂P`. -/
@[simp, grind =]
theorem risk_zero {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    risk P 0 = ∫ z, z.2 ^ 2 ∂P := by simp [risk]

/-- Population squared-loss risk `R(f) = ∫ (y - f(x))^2 dP(x, y)` of a general predictor `f`. -/
def predictorRisk {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := ∫ z, (z.2 - f z.1) ^ 2 ∂P

/-- Definitional expansion of `predictorRisk`. -/
theorem predictorRisk_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : predictorRisk P f = ∫ z, (z.2 - f z.1) ^ 2 ∂P := rfl

/-- Evaluating `predictorRisk P` on `x ↦ ⟪ω, x⟫_ℝ` recovers `risk P ω`. -/
@[simp, grind =]
theorem predictorRisk_linear {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ω : EuclideanSpace ℝ (Fin d)) : predictorRisk P (fun x ↦ ⟪ω, x⟫_ℝ) = risk P ω := rfl

/-- Nonnegativity of `risk P ω`. -/
theorem risk_nonneg {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ω : EuclideanSpace ℝ (Fin d)) : 0 ≤ risk P ω := integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity of `predictorRisk P f`. -/
theorem predictorRisk_nonneg {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : 0 ≤ predictorRisk P f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Almost-sure covariate norm bound `0 ≤ r ∧ ∀ᵐ z ∂P, ‖z.1‖ ≤ r` (`‖X‖ ≤ r` a.s.). -/
def IsCovariateBounded {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ᵐ z ∂P, ‖z.1‖ ≤ r

/-- Definitional characterization of `IsCovariateBounded`. -/
theorem isCovariateBounded_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (r : ℝ) :
    IsCovariateBounded P r ↔ 0 ≤ r ∧ ∀ᵐ z ∂P, ‖z.1‖ ≤ r := Iff.rfl

/-- Equivalence characterization of `IsCovariateBounded`. -/
@[simp, grind =]
theorem isCovariateBounded_iff {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {r : ℝ} :
    IsCovariateBounded P r ↔ 0 ≤ r ∧ ∀ᵐ z ∂P, ‖z.1‖ ≤ r := Iff.rfl

/-- Almost-sure response magnitude bound `0 ≤ m ∧ ∀ᵐ z ∂P, |z.2| ≤ m` (`‖Y‖_{L_∞(P)} ≤ m`). -/
def IsResponseBounded {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (m : ℝ) : Prop :=
  0 ≤ m ∧ ∀ᵐ z ∂P, |z.2| ≤ m

/-- Definitional characterization of `IsResponseBounded`. -/
theorem isResponseBounded_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (m : ℝ) :
    IsResponseBounded P m ↔ 0 ≤ m ∧ ∀ᵐ z ∂P, |z.2| ≤ m := Iff.rfl

/-- Equivalence characterization of `IsResponseBounded`. -/
@[simp, grind =]
theorem isResponseBounded_iff {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {m : ℝ} :
    IsResponseBounded P m ↔ 0 ≤ m ∧ ∀ᵐ z ∂P, |z.2| ≤ m := Iff.rfl

/-- Square-integrability of the response variable `MemLp Prod.snd 2 P`, modeling `𝔼 Y^2 < ∞`. -/
def HasSquareIntegrableResponse {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : Prop :=
  MemLp Prod.snd 2 P

/-- Definitional characterization of `HasSquareIntegrableResponse`. -/
theorem hasSquareIntegrableResponse_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    HasSquareIntegrableResponse P ↔ MemLp Prod.snd 2 P := Iff.rfl

/-- Equivalence characterization of `HasSquareIntegrableResponse`. -/
@[simp, grind =]
theorem hasSquareIntegrableResponse_iff {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} :
    HasSquareIntegrableResponse P ↔ MemLp Prod.snd 2 P := Iff.rfl

/-- Joint bounded regression law combining `IsCovariateBounded P r` and `IsResponseBounded P m`. -/
def IsBoundedRegressionLaw {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (r m : ℝ) : Prop :=
  IsCovariateBounded P r ∧ IsResponseBounded P m

/-- Definitional characterization of `IsBoundedRegressionLaw`. -/
theorem isBoundedRegressionLaw_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (r m : ℝ) :
    IsBoundedRegressionLaw P r m ↔ IsCovariateBounded P r ∧ IsResponseBounded P m := Iff.rfl

/-- Equivalence characterization of `IsBoundedRegressionLaw`. -/
@[simp, grind =]
theorem isBoundedRegressionLaw_iff {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {r m : ℝ} :
    IsBoundedRegressionLaw P r m ↔ IsCovariateBounded P r ∧ IsResponseBounded P m := Iff.rfl

/-- Equivalence between `HasSquareIntegrableResponse P` and `Integrable (fun z ↦ z.2 ^ 2) P`. -/
theorem hasSquareIntegrableResponse_iff_integrable_sq {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    HasSquareIntegrableResponse P ↔ Integrable (fun z ↦ z.2 ^ 2) P := by
  rw [hasSquareIntegrableResponse_iff,
    memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable]

/-- On a finite measure space, `IsResponseBounded P m` implies `HasSquareIntegrableResponse P`. -/
theorem IsResponseBounded.hasSquareIntegrableResponse {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsFiniteMeasure P] {m : ℝ}
    (hm : IsResponseBounded P m) : HasSquareIntegrableResponse P := by
  rw [hasSquareIntegrableResponse_iff]
  refine memLp_of_bounded (a := -m) (b := m) ?_ measurable_snd.aestronglyMeasurable 2
  filter_upwards [hm.2] with z hz; exact abs_le.mp hz

/-- On a finite measure space, `IsCovariateBounded P r` implies `MemLp Prod.fst p P`. -/
theorem IsCovariateBounded.memLp_fst {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsFiniteMeasure P] {r : ℝ}
    (hr : IsCovariateBounded P r) (p : ℝ≥0∞) : MemLp Prod.fst p P :=
  MemLp.of_bound measurable_fst.aestronglyMeasurable r hr.2

/-- If `MemLp Prod.fst 2 P`, every linear functional `z ↦ ⟪ω, z.1⟫_ℝ` belongs to `L^2(P)`. -/
theorem memLp_inner_fst {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) (ω : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪ω, z.1⟫_ℝ) 2 P :=
  (innerSL ℝ ω).comp_memLp' hX

/-- Under `MemLp Prod.fst 2 P`, `z ↦ ⟪ω, z.1⟫_ℝ ^ 2` is `P`-integrable. -/
theorem integrable_inner_fst_sq {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) (ω : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪ω, z.1⟫_ℝ ^ 2) P :=
  (memLp_inner_fst hX ω).integrable_sq

/-- Under `MemLp Prod.fst 2 P` and `HasSquareIntegrableResponse P`, `(z.2 - ⟪ω, z.1⟫)^2` is
`P`-integrable. -/
theorem integrable_sq_sub_inner_of_memLp {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P)
    (ω : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2) P :=
  (hY.sub (memLp_inner_fst hX ω)).integrable_sq

/-- Under `IsCovariateBounded P r` and `HasSquareIntegrableResponse P` on a finite measure `P`,
`(z.2 - ⟪ω, z.1⟫)^2` is `P`-integrable. -/
theorem integrable_sq_sub_inner {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    [IsFiniteMeasure P] {r : ℝ} (hr : IsCovariateBounded P r)
    (hY : HasSquareIntegrableResponse P) (ω : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2) P :=
  integrable_sq_sub_inner_of_memLp (hr.memLp_fst 2) hY ω

/-- Under `MemLp Prod.fst 2 P` and `HasSquareIntegrableResponse P`, `(z.2 - ⟪ω₁, z.1⟫) * ⟪ω₂, z.1⟫`
is `P`-integrable. -/
theorem integrable_sub_inner_mul_inner_of_memLp {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P)
    (ω₁ ω₂ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (z.2 - ⟪ω₁, z.1⟫_ℝ) * ⟪ω₂, z.1⟫_ℝ) P :=
  (hY.sub (memLp_inner_fst hX ω₁)).integrable_mul (memLp_inner_fst hX ω₂)

/-- Continuity of `risk P` assuming `MemLp Prod.fst 2 P` and `HasSquareIntegrableResponse P`. -/
theorem continuous_risk_of_memLp {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P) : Continuous (risk P) := by
  rw [continuous_iff_continuousAt]; intro ω₀
  let R₀ : ℝ := ‖ω₀‖ + 1
  let bound : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun z ↦ 2 * z.2 ^ 2 + 2 * R₀ ^ 2 * ‖z.1‖ ^ 2
  have hbound_int : Integrable bound P :=
    (hY.integrable_sq.const_mul 2).add
      ((hX.integrable_norm_pow two_ne_zero).const_mul (2 * R₀ ^ 2))
  refine continuousAt_of_dominated (bound := bound)
    (Eventually.of_forall fun ω ↦ (integrable_sq_sub_inner_of_memLp hX hY ω).aestronglyMeasurable)
    ?_ hbound_int (Eventually.of_forall fun z ↦ by fun_prop)
  filter_upwards [Metric.ball_mem_nhds ω₀ zero_lt_one] with ω hω
  have hω_le : ‖ω‖ ≤ R₀ := by
    have hdist : ‖ω - ω₀‖ < 1 := by simpa [dist_eq_norm] using hω
    linarith [norm_sub_norm_le ω ω₀]
  refine Eventually.of_forall fun z ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcs : |⟪ω, z.1⟫_ℝ| ≤ R₀ * ‖z.1‖ :=
    (abs_real_inner_le_norm ω z.1).trans (mul_le_mul_of_nonneg_right hω_le (norm_nonneg z.1))
  have hsq : ⟪ω, z.1⟫_ℝ ^ 2 ≤ R₀ ^ 2 * ‖z.1‖ ^ 2 := by
    simpa [mul_pow] using sq_le_sq.mpr (hcs.trans (le_abs_self _))
  nlinarith [sq_nonneg (z.2 + ⟪ω, z.1⟫_ℝ)]

/-- Continuity of `risk P` under `IsCovariateBounded P r` and `HasSquareIntegrableResponse P`. -/
theorem continuous_risk {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    [IsFiniteMeasure P] {r : ℝ} (hr : IsCovariateBounded P r)
    (hY : HasSquareIntegrableResponse P) : Continuous (risk P) :=
  continuous_risk_of_memLp (hr.memLp_fst 2) hY

/-- Convexity of `risk P` under `MemLp Prod.fst 2 P` and `HasSquareIntegrableResponse P`. -/
theorem convexOn_risk_of_memLp {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P) :
    ConvexOn ℝ univ (risk P) := by
  refine ⟨convex_univ, fun ω₁ _ ω₂ _ a b ha hb hab ↦ ?_⟩
  have hint1 := integrable_sq_sub_inner_of_memLp hX hY ω₁
  have hint2 := integrable_sq_sub_inner_of_memLp hX hY ω₂
  have hint3 := integrable_sq_sub_inner_of_memLp hX hY (a • ω₁ + b • ω₂)
  rw [smul_eq_mul, smul_eq_mul, risk_def, risk_def, risk_def, ← integral_const_mul,
    ← integral_const_mul, ← integral_add (hint1.const_mul a) (hint2.const_mul b)]
  refine integral_mono hint3 ((hint1.const_mul a).add (hint2.const_mul b)) fun z ↦ ?_
  have hlin : z.2 - ⟪a • ω₁ + b • ω₂, z.1⟫_ℝ =
      a * (z.2 - ⟪ω₁, z.1⟫_ℝ) + b * (z.2 - ⟪ω₂, z.1⟫_ℝ) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc z.2 - (a * ⟪ω₁, z.1⟫_ℝ + b * ⟪ω₂, z.1⟫_ℝ)
        = (a + b) * z.2 - (a * ⟪ω₁, z.1⟫_ℝ + b * ⟪ω₂, z.1⟫_ℝ) := by rw [hab, one_mul]
      _ = a * (z.2 - ⟪ω₁, z.1⟫_ℝ) + b * (z.2 - ⟪ω₂, z.1⟫_ℝ) := by ring
  change (z.2 - ⟪a • ω₁ + b • ω₂, z.1⟫_ℝ) ^ 2 ≤
    a * (z.2 - ⟪ω₁, z.1⟫_ℝ) ^ 2 + b * (z.2 - ⟪ω₂, z.1⟫_ℝ) ^ 2
  rw [hlin]
  have hdiff : a * (z.2 - ⟪ω₁, z.1⟫_ℝ) ^ 2 + b * (z.2 - ⟪ω₂, z.1⟫_ℝ) ^ 2 -
      (a * (z.2 - ⟪ω₁, z.1⟫_ℝ) + b * (z.2 - ⟪ω₂, z.1⟫_ℝ)) ^ 2 =
      a * b * (⟪ω₁, z.1⟫_ℝ - ⟪ω₂, z.1⟫_ℝ) ^ 2 := by
    calc a * (z.2 - ⟪ω₁, z.1⟫_ℝ) ^ 2 + b * (z.2 - ⟪ω₂, z.1⟫_ℝ) ^ 2 -
          (a * (z.2 - ⟪ω₁, z.1⟫_ℝ) + b * (z.2 - ⟪ω₂, z.1⟫_ℝ)) ^ 2
        = (a + b) * (a * (z.2 - ⟪ω₁, z.1⟫_ℝ) ^ 2 + b * (z.2 - ⟪ω₂, z.1⟫_ℝ) ^ 2) -
            (a * (z.2 - ⟪ω₁, z.1⟫_ℝ) + b * (z.2 - ⟪ω₂, z.1⟫_ℝ)) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (⟪ω₁, z.1⟫_ℝ - ⟪ω₂, z.1⟫_ℝ) ^ 2 := by ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (⟪ω₁, z.1⟫_ℝ - ⟪ω₂, z.1⟫_ℝ))]

/-- Convexity of `risk P` under `IsCovariateBounded P r` and `HasSquareIntegrableResponse P`. -/
theorem convexOn_risk {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    [IsFiniteMeasure P] {r : ℝ} (hr : IsCovariateBounded P r)
    (hY : HasSquareIntegrableResponse P) : ConvexOn ℝ univ (risk P) :=
  convexOn_risk_of_memLp (hr.memLp_fst 2) hY

/-- Predicate stating that `ωStar` minimizes `risk P` over `ballConstraint d b`. -/
def IsOptimalPredictor {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (b : ℝ) (ωStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  ωStar ∈ ballConstraint d b ∧ ∀ ω ∈ ballConstraint d b, risk P ωStar ≤ risk P ω

/-- Definitional characterization of `IsOptimalPredictor`. -/
theorem isOptimalPredictor_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (b : ℝ) (ωStar : EuclideanSpace ℝ (Fin d)) :
    IsOptimalPredictor P b ωStar ↔
      ωStar ∈ ballConstraint d b ∧ ∀ ω ∈ ballConstraint d b, risk P ωStar ≤ risk P ω := Iff.rfl

/-- Equivalence characterization of `IsOptimalPredictor`. -/
@[simp, grind =]
theorem isOptimalPredictor_iff {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {b : ℝ} {ωStar : EuclideanSpace ℝ (Fin d)} :
    IsOptimalPredictor P b ωStar ↔
      ωStar ∈ ballConstraint d b ∧ ∀ ω ∈ ballConstraint d b, risk P ωStar ≤ risk P ω := Iff.rfl

/-- Predicate stating that `ωStar` minimizes `risk P` over all of `EuclideanSpace ℝ (Fin d)`. -/
def IsUnconstrainedOptimalPredictor {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ωStar : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ ω : EuclideanSpace ℝ (Fin d), risk P ωStar ≤ risk P ω

/-- Definitional characterization of `IsUnconstrainedOptimalPredictor`. -/
theorem isUnconstrainedOptimalPredictor_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ωStar : EuclideanSpace ℝ (Fin d)) :
    IsUnconstrainedOptimalPredictor P ωStar ↔
      ∀ ω : EuclideanSpace ℝ (Fin d), risk P ωStar ≤ risk P ω := Iff.rfl

/-- Equivalence characterization of `IsUnconstrainedOptimalPredictor`. -/
@[simp, grind =]
theorem isUnconstrainedOptimalPredictor_iff {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {ωStar : EuclideanSpace ℝ (Fin d)} :
    IsUnconstrainedOptimalPredictor P ωStar ↔
      ∀ ω : EuclideanSpace ℝ (Fin d), risk P ωStar ≤ risk P ω := Iff.rfl

/-- Constrained minimum population risk `inf_{ω ∈ W_b} R(ω)`. -/
def constrainedMinRisk {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (b : ℝ) : ℝ :=
  sInf (risk P '' ballConstraint d b)

/-- Definitional expansion of `constrainedMinRisk`. -/
theorem constrainedMinRisk_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (b : ℝ) :
    constrainedMinRisk P b = sInf (risk P '' ballConstraint d b) := rfl

/-- Unconstrained minimum population risk `inf_{ω ∈ ℝ^d} R(ω)`. -/
def unconstrainedMinRisk {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
  sInf (range (risk P))

/-- Definitional expansion of `unconstrainedMinRisk`. -/
theorem unconstrainedMinRisk_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    unconstrainedMinRisk P = sInf (range (risk P)) := rfl

/-- `risk P '' ballConstraint d b` is bounded below by `0`. -/
theorem bddBelow_image_risk_ballConstraint {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (b : ℝ) : BddBelow (risk P '' ballConstraint d b) :=
  ⟨0, by rintro _ ⟨ω, -, rfl⟩; exact risk_nonneg P ω⟩

/-- `range (risk P)` is bounded below by `0`. -/
theorem bddBelow_range_risk {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    BddBelow (range (risk P)) := ⟨0, by rintro _ ⟨ω, rfl⟩; exact risk_nonneg P ω⟩

/-- Nonnegativity of `constrainedMinRisk P b`. -/
theorem constrainedMinRisk_nonneg {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) (b : ℝ) :
    0 ≤ constrainedMinRisk P b := by
  rw [constrainedMinRisk_def]
  rcases (risk P '' ballConstraint d b).eq_empty_or_nonempty with he | hne
  · simp [he]
  · exact le_csInf hne (by rintro _ ⟨ω, -, rfl⟩; exact risk_nonneg P ω)

/-- Nonnegativity of `unconstrainedMinRisk P`. -/
theorem unconstrainedMinRisk_nonneg {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    0 ≤ unconstrainedMinRisk P :=
  le_csInf (range_nonempty (risk P)) (by rintro _ ⟨ω, rfl⟩; exact risk_nonneg P ω)

/-- `unconstrainedMinRisk P ≤ risk P ω` for every `ω`. -/
theorem unconstrainedMinRisk_le_risk {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ω : EuclideanSpace ℝ (Fin d)) : unconstrainedMinRisk P ≤ risk P ω :=
  csInf_le (bddBelow_range_risk P) ⟨ω, rfl⟩

/-- `constrainedMinRisk P b ≤ risk P ω` for every `ω ∈ ballConstraint d b`. -/
theorem constrainedMinRisk_le_risk {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    {b : ℝ} {ω : EuclideanSpace ℝ (Fin d)} (hω : ω ∈ ballConstraint d b) :
    constrainedMinRisk P b ≤ risk P ω :=
  csInf_le (bddBelow_image_risk_ballConstraint P b) ⟨ω, hω, rfl⟩

/-- `unconstrainedMinRisk P ≤ constrainedMinRisk P b` whenever `0 ≤ b`. -/
theorem unconstrainedMinRisk_le_constrainedMinRisk {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) {b : ℝ} (hb : 0 ≤ b) :
    unconstrainedMinRisk P ≤ constrainedMinRisk P b :=
  csInf_le_csInf (bddBelow_range_risk P) ((nonempty_ballConstraint hb).image (risk P))
    (image_subset_range _ _)

/-- Existence of a constrained population risk minimizer under `MemLp Prod.fst 2 P` and
`HasSquareIntegrableResponse P`. -/
theorem exists_isOptimalPredictor_of_memLp {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {b : ℝ} (hb : 0 ≤ b) (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P) :
    ∃ ωStar : EuclideanSpace ℝ (Fin d), IsOptimalPredictor P b ωStar := by
  obtain ⟨ωStar, hmem, hmin⟩ := (isCompact_ballConstraint d b).exists_isMinOn
    (nonempty_ballConstraint hb) (continuous_risk_of_memLp hX hY).continuousOn
  exact ⟨ωStar, hmem, fun ω hω ↦ hmin hω⟩

/-- Existence of a constrained population risk minimizer whenever `0 ≤ b`,
`[IsProbabilityMeasure P]`, `IsCovariateBounded P r`, and `HasSquareIntegrableResponse P`. -/
theorem exists_isOptimalPredictor {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    [IsProbabilityMeasure P] {b r : ℝ} (hb : 0 ≤ b) (hr : IsCovariateBounded P r)
    (hY : HasSquareIntegrableResponse P) :
    ∃ ωStar : EuclideanSpace ℝ (Fin d), IsOptimalPredictor P b ωStar :=
  exists_isOptimalPredictor_of_memLp hb (hr.memLp_fst 2) hY

/-- Any constrained optimal predictor achieves `constrainedMinRisk P b`. -/
theorem IsOptimalPredictor.risk_eq_constrainedMinRisk {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {b : ℝ} {ωStar : EuclideanSpace ℝ (Fin d)}
    (h : IsOptimalPredictor P b ωStar) : risk P ωStar = constrainedMinRisk P b :=
  le_antisymm (le_csInf ⟨risk P ωStar, ωStar, h.1, rfl⟩
    (by rintro _ ⟨ω, hω, rfl⟩; exact h.2 ω hω)) (constrainedMinRisk_le_risk P h.1)

/-- Any unconstrained optimal predictor achieves `unconstrainedMinRisk P`. -/
theorem IsUnconstrainedOptimalPredictor.risk_eq_unconstrainedMinRisk {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {ωStar : EuclideanSpace ℝ (Fin d)}
    (h : IsUnconstrainedOptimalPredictor P ωStar) : risk P ωStar = unconstrainedMinRisk P :=
  le_antisymm (le_csInf (range_nonempty _) (by rintro _ ⟨ω, rfl⟩; exact h ω))
    (unconstrainedMinRisk_le_risk P ωStar)

/-- An unconstrained optimal predictor belonging to `ballConstraint d b` is constrained-optimal. -/
theorem IsUnconstrainedOptimalPredictor.isOptimalPredictor {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {b : ℝ} {ωStar : EuclideanSpace ℝ (Fin d)}
    (h : IsUnconstrainedOptimalPredictor P ωStar) (hb : ωStar ∈ ballConstraint d b) :
    IsOptimalPredictor P b ωStar := ⟨hb, fun ω _ ↦ h ω⟩

/-- Since `0 ∈ ballConstraint d b` for `0 ≤ b`, `constrainedMinRisk P b ≤ risk P 0`. -/
theorem constrainedMinRisk_le_risk_zero {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    {b : ℝ} (hb : 0 ≤ b) : constrainedMinRisk P b ≤ risk P 0 :=
  constrainedMinRisk_le_risk P (zero_mem_ballConstraint hb)

/-- For any `IsOptimalPredictor P b ωStar` with `0 ≤ b`, `risk P ωStar ≤ risk P 0`. -/
theorem IsOptimalPredictor.risk_le_risk_zero {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {b : ℝ} {ωStar : EuclideanSpace ℝ (Fin d)}
    (h : IsOptimalPredictor P b ωStar) (hb : 0 ≤ b) : risk P ωStar ≤ risk P 0 :=
  h.2 0 (zero_mem_ballConstraint hb)

/-- Under `[IsProbabilityMeasure P]` and `IsResponseBounded P m`, `risk P 0 ≤ m ^ 2`. -/
theorem risk_zero_le_sq_of_isResponseBounded {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] {m : ℝ}
    (hm : IsResponseBounded P m) : risk P 0 ≤ m ^ 2 := by
  rw [risk_zero]
  have hsq : ∀ᵐ z ∂P, z.2 ^ 2 ≤ m ^ 2 := by
    filter_upwards [hm.2] with z hz; exact sq_le_sq.mpr (hz.trans (le_abs_self m))
  calc ∫ z, z.2 ^ 2 ∂P
      ≤ ∫ _, m ^ 2 ∂P :=
        integral_mono_ae hm.hasSquareIntegrableResponse.integrable_sq (integrable_const _) hsq
    _ = m ^ 2 := by simp

/-- Under `[IsProbabilityMeasure P]`, `0 ≤ b`, and `IsResponseBounded P m`,
`risk P ωStar ≤ m ^ 2` for any `IsOptimalPredictor P b ωStar`. -/
theorem risk_le_sq_of_isResponseBounded {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] {b m : ℝ}
    {ωStar : EuclideanSpace ℝ (Fin d)} (hb : 0 ≤ b) (hm : IsResponseBounded P m)
    (hOpt : IsOptimalPredictor P b ωStar) : risk P ωStar ≤ m ^ 2 :=
  (hOpt.risk_le_risk_zero hb).trans (risk_zero_le_sq_of_isResponseBounded hm)

/-- Under `[IsProbabilityMeasure P]`, `0 ≤ b`, and `IsResponseBounded P m`,
`constrainedMinRisk P b ≤ m ^ 2`. -/
theorem constrainedMinRisk_le_sq_of_isResponseBounded {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P] {b m : ℝ}
    (hb : 0 ≤ b) (hm : IsResponseBounded P m) : constrainedMinRisk P b ≤ m ^ 2 :=
  (constrainedMinRisk_le_risk_zero P hb).trans (risk_zero_le_sq_of_isResponseBounded hm)

/-! ### 3. Noise Function, First-Order Optimality, and Bernstein Condition -/

/-- Population residual (noise) function `ξ(x, y) = y - ⟪ωStar, x⟫_ℝ`. -/
def noiseFunc {d : ℕ} (ωStar : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ := z.2 - ⟪ωStar, z.1⟫_ℝ

/-- Definitional expansion of `noiseFunc`. -/
theorem noiseFunc_def {d : ℕ} (ωStar : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) : noiseFunc ωStar z = z.2 - ⟪ωStar, z.1⟫_ℝ := rfl

/-- Evaluation of `noiseFunc` at `z = (x, y)`. -/
@[simp, grind =]
theorem noiseFunc_apply {d : ℕ} (ωStar : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) : noiseFunc ωStar z = z.2 - ⟪ωStar, z.1⟫_ℝ := rfl

/-- Second moment of `noiseFunc ωStar` under `P` equals `risk P ωStar`. -/
theorem integral_noiseFunc_sq_eq_risk {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ωStar : EuclideanSpace ℝ (Fin d)) :
    (∫ z, (noiseFunc ωStar z) ^ 2 ∂P) = risk P ωStar := rfl

/-- Pointwise residual decomposition into squared residual, cross term, and prediction square. -/
theorem sq_sub_inner_eq_noiseFunc {d : ℕ} (ω ωStar : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2 =
      (noiseFunc ωStar z) ^ 2 - 2 * noiseFunc ωStar z * ⟪ω - ωStar, z.1⟫_ℝ +
        ⟪ω - ωStar, z.1⟫_ℝ ^ 2 := by
  have h : z.2 - ⟪ω, z.1⟫_ℝ = noiseFunc ωStar z - ⟪ω - ωStar, z.1⟫_ℝ := by
    simp only [noiseFunc_apply, inner_sub_left]; ring
  rw [h]; ring

/-- Population excess risk identity expanding `risk P ω - risk P ωStar`. -/
theorem risk_sub_eq_of_memLp {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P)
    (ω ωStar : EuclideanSpace ℝ (Fin d)) :
    risk P ω - risk P ωStar =
      (∫ z, ⟪ω - ωStar, z.1⟫_ℝ ^ 2 ∂P) -
        2 * ∫ z, noiseFunc ωStar z * ⟪ω - ωStar, z.1⟫_ℝ ∂P := by
  have hint_ω := integrable_sq_sub_inner_of_memLp hX hY ω
  have hint_star := integrable_sq_sub_inner_of_memLp hX hY ωStar
  have hint_cross : Integrable (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      noiseFunc ωStar z * ⟪ω - ωStar, z.1⟫_ℝ) P :=
    integrable_sub_inner_mul_inner_of_memLp hX hY ωStar (ω - ωStar)
  have hint_quad := integrable_inner_fst_sq hX (ω - ωStar)
  rw [risk_def, risk_def, ← integral_sub hint_ω hint_star]
  have hpt : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (z.2 - ⟪ω, z.1⟫_ℝ) ^ 2 - (z.2 - ⟪ωStar, z.1⟫_ℝ) ^ 2) =
      fun z ↦ ⟪ω - ωStar, z.1⟫_ℝ ^ 2 - 2 * (noiseFunc ωStar z * ⟪ω - ωStar, z.1⟫_ℝ) := by
    ext z; rw [sq_sub_inner_eq_noiseFunc ω ωStar z]
    have hsq : (noiseFunc ωStar z) ^ 2 = (z.2 - ⟪ωStar, z.1⟫_ℝ) ^ 2 := rfl
    rw [hsq]; ring
  rw [hpt, integral_sub hint_quad (hint_cross.const_mul 2), integral_const_mul]

/-- First-order variational inequality for constrained population risk minimizers (`MemLp` form). -/
theorem IsOptimalPredictor.integral_noiseFunc_mul_inner_le_zero_of_memLp {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {b : ℝ} {ωStar : EuclideanSpace ℝ (Fin d)}
    (hOpt : IsOptimalPredictor P b ωStar) (hX : MemLp Prod.fst 2 P)
    (hY : HasSquareIntegrableResponse P) {ω : EuclideanSpace ℝ (Fin d)}
    (hω : ω ∈ ballConstraint d b) :
    ∫ z, noiseFunc ωStar z * ⟪ω - ωStar, z.1⟫_ℝ ∂P ≤ 0 := by
  by_contra hpos; push Not at hpos
  let C : ℝ := ∫ z, noiseFunc ωStar z * ⟪ω - ωStar, z.1⟫_ℝ ∂P
  let Q : ℝ := ∫ z, ⟪ω - ωStar, z.1⟫_ℝ ^ 2 ∂P
  have hC_pos : 0 < C := hpos
  have hQ_nonneg : 0 ≤ Q := integral_nonneg fun _ ↦ sq_nonneg _
  let t : ℝ := min (1 / 2) (C / (Q + 1))
  have ht_pos : 0 < t := lt_min (by positivity) (div_pos hC_pos (by linarith))
  have ht_le_one : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have htQ_lt : t * Q < C := by
    have h1 : t * (Q + 1) ≤ C := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    linarith
  let ω_t : EuclideanSpace ℝ (Fin d) := (1 - t) • ωStar + t • ω
  have hω_t : ω_t ∈ ballConstraint d b :=
    convex_ballConstraint d b hOpt.1 hω (by linarith) ht_pos.le (by ring)
  have hmin : 0 ≤ risk P ω_t - risk P ωStar := sub_nonneg.mpr (hOpt.2 ω_t hω_t)
  have hdiff : ω_t - ωStar = t • (ω - ωStar) := by
    ext i; simp only [ω_t, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [risk_sub_eq_of_memLp hX hY ω_t ωStar, hdiff] at hmin
  have hquad_eq : (∫ z, ⟪t • (ω - ωStar), z.1⟫_ℝ ^ 2 ∂P) = t ^ 2 * Q := by
    simp_rw [real_inner_smul_left, mul_pow, integral_const_mul]; rfl
  have hcross_eq : (∫ z, noiseFunc ωStar z * ⟪t • (ω - ωStar), z.1⟫_ℝ ∂P) = t * C := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
        noiseFunc ωStar z * ⟪t • (ω - ωStar), z.1⟫_ℝ) =
        fun z ↦ t * (noiseFunc ωStar z * ⟪ω - ωStar, z.1⟫_ℝ) := by
      ext z; rw [real_inner_smul_left]; ring
    rw [hfun, integral_const_mul]
  rw [hquad_eq, hcross_eq] at hmin
  have hstrict : t ^ 2 * Q - 2 * (t * C) < 0 := by
    have hfactor : t ^ 2 * Q - 2 * (t * C) = t * (t * Q - 2 * C) := by ring
    rw [hfactor]; exact mul_neg_of_pos_of_neg ht_pos (by linarith)
  linarith

/-- First-order variational inequality for `IsOptimalPredictor P b ωStar`. -/
theorem IsOptimalPredictor.integral_noiseFunc_mul_inner_le_zero {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsFiniteMeasure P] {b r : ℝ}
    {ωStar : EuclideanSpace ℝ (Fin d)} (hOpt : IsOptimalPredictor P b ωStar)
    (hr : IsCovariateBounded P r) (hY : HasSquareIntegrableResponse P)
    {ω : EuclideanSpace ℝ (Fin d)} (hω : ω ∈ ballConstraint d b) :
    ∫ z, noiseFunc ωStar z * ⟪ω - ωStar, z.1⟫_ℝ ∂P ≤ 0 :=
  hOpt.integral_noiseFunc_mul_inner_le_zero_of_memLp (hr.memLp_fst 2) hY hω

/-- **Bernstein class inequality** (`MemLp` form): for `ωStar` minimizing `risk P` on
`ballConstraint d b` and `ω ∈ ballConstraint d b`, `∫ ⟪ω - ωStar, z.1⟫^2 dP ≤ R(ω) - R(ωStar)`. -/
theorem risk_sub_ge_l2_sq_of_memLp {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    {b : ℝ} {ωStar : EuclideanSpace ℝ (Fin d)} (hOpt : IsOptimalPredictor P b ωStar)
    (hX : MemLp Prod.fst 2 P) (hY : HasSquareIntegrableResponse P)
    {ω : EuclideanSpace ℝ (Fin d)} (hω : ω ∈ ballConstraint d b) :
    (∫ z, ⟪ω - ωStar, z.1⟫_ℝ ^ 2 ∂P) ≤ risk P ω - risk P ωStar := by
  have hvar := hOpt.integral_noiseFunc_mul_inner_le_zero_of_memLp hX hY hω
  rw [risk_sub_eq_of_memLp hX hY ω ωStar]; linarith

/-- **Bernstein class inequality** under `IsCovariateBounded P r` and
`HasSquareIntegrableResponse P`. -/
theorem risk_sub_ge_l2_sq {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    [IsFiniteMeasure P] {b r : ℝ} {ωStar : EuclideanSpace ℝ (Fin d)}
    (hOpt : IsOptimalPredictor P b ωStar) (hr : IsCovariateBounded P r)
    (hY : HasSquareIntegrableResponse P) {ω : EuclideanSpace ℝ (Fin d)}
    (hω : ω ∈ ballConstraint d b) :
    (∫ z, ⟪ω - ωStar, z.1⟫_ℝ ^ 2 ∂P) ≤ risk P ω - risk P ωStar :=
  risk_sub_ge_l2_sq_of_memLp hOpt (hr.memLp_fst 2) hY hω

/-- First-order orthogonality for an unconstrained population risk minimizer (`MemLp` form). -/
theorem IsUnconstrainedOptimalPredictor.integral_noiseFunc_mul_inner_eq_zero_of_memLp {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {ωStar : EuclideanSpace ℝ (Fin d)}
    (hOpt : IsUnconstrainedOptimalPredictor P ωStar) (hX : MemLp Prod.fst 2 P)
    (hY : HasSquareIntegrableResponse P) (v : EuclideanSpace ℝ (Fin d)) :
    ∫ z, noiseFunc ωStar z * ⟪v, z.1⟫_ℝ ∂P = 0 := by
  let b : ℝ := ‖ωStar‖ + ‖v‖
  have hStar : IsOptimalPredictor P b ωStar :=
    hOpt.isOptimalPredictor (mem_ballConstraint_iff.mpr (by linarith [norm_nonneg v]))
  have hle1 : ∫ z, noiseFunc ωStar z * ⟪v, z.1⟫_ℝ ∂P ≤ 0 := by
    simpa only [add_sub_cancel_left] using hStar.integral_noiseFunc_mul_inner_le_zero_of_memLp
      hX hY (mem_ballConstraint_iff.mpr (norm_add_le ωStar v))
  have hle2 : ∫ z, noiseFunc ωStar z * ⟪-v, z.1⟫_ℝ ∂P ≤ 0 := by
    simpa only [sub_sub_cancel_left] using hStar.integral_noiseFunc_mul_inner_le_zero_of_memLp
      hX hY (mem_ballConstraint_iff.mpr (norm_sub_le ωStar v))
  have hneg_eq : (∫ z, noiseFunc ωStar z * ⟪-v, z.1⟫_ℝ ∂P) =
      -(∫ z, noiseFunc ωStar z * ⟪v, z.1⟫_ℝ ∂P) := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦ noiseFunc ωStar z * ⟪-v, z.1⟫_ℝ) =
        fun z ↦ -(noiseFunc ωStar z * ⟪v, z.1⟫_ℝ) := by ext z; rw [inner_neg_left, mul_neg]
    rw [hfun, integral_neg]
  linarith

/-- First-order orthogonality for an unconstrained population risk minimizer. -/
theorem IsUnconstrainedOptimalPredictor.integral_noiseFunc_mul_inner_eq_zero {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsFiniteMeasure P] {r : ℝ}
    {ωStar : EuclideanSpace ℝ (Fin d)} (hOpt : IsUnconstrainedOptimalPredictor P ωStar)
    (hr : IsCovariateBounded P r) (hY : HasSquareIntegrableResponse P)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ z, noiseFunc ωStar z * ⟪v, z.1⟫_ℝ ∂P = 0 :=
  hOpt.integral_noiseFunc_mul_inner_eq_zero_of_memLp (hr.memLp_fst 2) hY v

/-- Exact Pythagorean excess-risk identity for an unconstrained minimizer (`MemLp` form). -/
theorem IsUnconstrainedOptimalPredictor.risk_sub_eq_l2_sq_of_memLp {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {ωStar : EuclideanSpace ℝ (Fin d)}
    (hOpt : IsUnconstrainedOptimalPredictor P ωStar) (hX : MemLp Prod.fst 2 P)
    (hY : HasSquareIntegrableResponse P) (ω : EuclideanSpace ℝ (Fin d)) :
    risk P ω - risk P ωStar = ∫ z, ⟪ω - ωStar, z.1⟫_ℝ ^ 2 ∂P := by
  rw [risk_sub_eq_of_memLp hX hY ω ωStar,
    hOpt.integral_noiseFunc_mul_inner_eq_zero_of_memLp hX hY (ω - ωStar), mul_zero, sub_zero]

/-- Exact Pythagorean excess-risk identity for an unconstrained population risk minimizer. -/
theorem IsUnconstrainedOptimalPredictor.risk_sub_eq_l2_sq {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsFiniteMeasure P] {r : ℝ}
    {ωStar : EuclideanSpace ℝ (Fin d)} (hOpt : IsUnconstrainedOptimalPredictor P ωStar)
    (hr : IsCovariateBounded P r) (hY : HasSquareIntegrableResponse P)
    (ω : EuclideanSpace ℝ (Fin d)) :
    risk P ω - risk P ωStar = ∫ z, ⟪ω - ωStar, z.1⟫_ℝ ^ 2 ∂P :=
  hOpt.risk_sub_eq_l2_sq_of_memLp (hr.memLp_fst 2) hY ω

/-! ### 4. Empirical Risk, Constrained ERM, and Excess-Loss Decomposition -/

/-- Unnormalized empirical sum-of-squares loss `∑ i, (Y i - ⟪ω, X i⟫_ℝ) ^ 2`. -/
def empiricalSumSqLoss {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (ω : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : Fin n, (Y i - ⟪ω, X i⟫_ℝ) ^ 2

/-- Definitional expansion of `empiricalSumSqLoss`. -/
theorem empiricalSumSqLoss_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (ω : EuclideanSpace ℝ (Fin d)) :
    empiricalSumSqLoss X Y ω = ∑ i : Fin n, (Y i - ⟪ω, X i⟫_ℝ) ^ 2 := rfl

/-- Nonnegativity of `empiricalSumSqLoss X Y ω`. -/
theorem empiricalSumSqLoss_nonneg {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) (ω : EuclideanSpace ℝ (Fin d)) : 0 ≤ empiricalSumSqLoss X Y ω :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Continuity of `ω ↦ empiricalSumSqLoss X Y ω`. -/
theorem continuous_empiricalSumSqLoss {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) : Continuous (empiricalSumSqLoss X Y) := by
  unfold empiricalSumSqLoss; fun_prop

/-- Predicate stating that `ωHat` is a constrained ERM over `ballConstraint d b`. -/
def IsConstrainedERM {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (b : ℝ) (ωHat : EuclideanSpace ℝ (Fin d)) : Prop :=
  ωHat ∈ ballConstraint d b ∧
    ∀ ω ∈ ballConstraint d b, empiricalSumSqLoss X Y ωHat ≤ empiricalSumSqLoss X Y ω

/-- Definitional characterization of `IsConstrainedERM`. -/
theorem isConstrainedERM_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (b : ℝ) (ωHat : EuclideanSpace ℝ (Fin d)) :
    IsConstrainedERM X Y b ωHat ↔
      ωHat ∈ ballConstraint d b ∧
        ∀ ω ∈ ballConstraint d b, empiricalSumSqLoss X Y ωHat ≤ empiricalSumSqLoss X Y ω :=
  Iff.rfl

/-- Equivalence characterization of `IsConstrainedERM`. -/
@[simp, grind =]
theorem isConstrainedERM_iff {d n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)} {Y : Fin n → ℝ}
    {b : ℝ} {ωHat : EuclideanSpace ℝ (Fin d)} :
    IsConstrainedERM X Y b ωHat ↔
      ωHat ∈ ballConstraint d b ∧
        ∀ ω ∈ ballConstraint d b, empiricalSumSqLoss X Y ωHat ≤ empiricalSumSqLoss X Y ω :=
  Iff.rfl

/-- Existence of a constrained ERM `ωHat ∈ ballConstraint d b` for every sample and `0 ≤ b`. -/
theorem exists_isConstrainedERM {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ ωHat : EuclideanSpace ℝ (Fin d), IsConstrainedERM X Y b ωHat := by
  obtain ⟨ωHat, hmem, hmin⟩ := (isCompact_ballConstraint d b).exists_isMinOn
    (nonempty_ballConstraint hb) (continuous_empiricalSumSqLoss X Y).continuousOn
  exact ⟨ωHat, hmem, fun ω hω ↦ hmin hω⟩

/-- Pointwise excess loss functional `ℒ_ω(x, y) = (⟪ω, x⟫_ℝ - y)^2 - (⟪ωStar, x⟫_ℝ - y)^2`. -/
def excessLossFunc {d : ℕ} (ωStar ω : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  (⟪ω, z.1⟫_ℝ - z.2) ^ 2 - (⟪ωStar, z.1⟫_ℝ - z.2) ^ 2

/-- Definitional expansion of `excessLossFunc`. -/
theorem excessLossFunc_def {d : ℕ} (ωStar ω : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    excessLossFunc ωStar ω z = (⟪ω, z.1⟫_ℝ - z.2) ^ 2 - (⟪ωStar, z.1⟫_ℝ - z.2) ^ 2 := rfl

/-- Pointwise decomposition of `excessLossFunc` into quadratic and multiplier components. -/
theorem excessLossFunc_eq_add {d : ℕ} (ωStar ω : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) × ℝ) :
    excessLossFunc ωStar ω z =
      ⟪ω - ωStar, z.1⟫_ℝ ^ 2 + 2 * (⟪ωStar, z.1⟫_ℝ - z.2) * ⟪ω - ωStar, z.1⟫_ℝ := by
  simp only [excessLossFunc, inner_sub_left]; ring

/-- Normalized empirical excess risk `P_n ℒ_ω = n⁻¹ * ∑ i, ℒ_ω(X i, Y i)`. -/
def empExcessLoss {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (ωStar ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, excessLossFunc ωStar ω (X i, Y i)

/-- Definitional expansion of `empExcessLoss`. -/
theorem empExcessLoss_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (ωStar ω : EuclideanSpace ℝ (Fin d)) :
    empExcessLoss X Y ωStar ω = (n : ℝ)⁻¹ * ∑ i : Fin n, excessLossFunc ωStar ω (X i, Y i) := rfl

/-- Connection between `empExcessLoss` and `empiricalSumSqLoss`. -/
theorem empExcessLoss_eq_sub_empiricalSumSqLoss {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (ωStar ω : EuclideanSpace ℝ (Fin d)) :
    empExcessLoss X Y ωStar ω =
      (n : ℝ)⁻¹ * (empiricalSumSqLoss X Y ω - empiricalSumSqLoss X Y ωStar) := by
  rw [empExcessLoss_def, empiricalSumSqLoss_def, empiricalSumSqLoss_def, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [excessLossFunc]; ring

/-- Any constrained ERM `ωHat` has `empExcessLoss X Y ωStar ωHat ≤ 0` for `ωStar ∈ W_b`. -/
theorem IsConstrainedERM.empExcessLoss_le_zero {d n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {Y : Fin n → ℝ} {b : ℝ}
    {ωHat ωStar : EuclideanSpace ℝ (Fin d)} (hERM : IsConstrainedERM X Y b ωHat)
    (hStar : ωStar ∈ ballConstraint d b) : empExcessLoss X Y ωStar ωHat ≤ 0 := by
  rw [empExcessLoss_eq_sub_empiricalSumSqLoss]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Nat.cast_nonneg n))
    (sub_nonpos.mpr (hERM.2 ωStar hStar))

/-- Empirical quadratic process `P_n 𝒬_v = n⁻¹ * ∑ i, ⟪v, X i⟫_ℝ ^ 2`. -/
def empQuadraticProcess {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪v, X i⟫_ℝ ^ 2

/-- Definitional expansion of `empQuadraticProcess`. -/
theorem empQuadraticProcess_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    empQuadraticProcess X v = (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪v, X i⟫_ℝ ^ 2 := rfl

/-- Empirical multiplier process `P_n ℳ_v = (2 / n) * ∑ i, (⟪ωStar, X i⟫_ℝ - Y i) * ⟪v, X i⟫_ℝ`. -/
def empMultiplierProcess {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (ωStar v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, 2 * (⟪ωStar, X i⟫_ℝ - Y i) * ⟪v, X i⟫_ℝ

/-- Definitional expansion of `empMultiplierProcess`. -/
theorem empMultiplierProcess_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) (ωStar v : EuclideanSpace ℝ (Fin d)) :
    empMultiplierProcess X Y ωStar v =
      (n : ℝ)⁻¹ * ∑ i : Fin n, 2 * (⟪ωStar, X i⟫_ℝ - Y i) * ⟪v, X i⟫_ℝ := rfl

/-- Expressing `empMultiplierProcess` in terms of `noiseFunc ωStar`. -/
theorem empMultiplierProcess_eq_neg_noiseFunc {d n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (ωStar v : EuclideanSpace ℝ (Fin d)) :
    empMultiplierProcess X Y ωStar v =
      -((n : ℝ)⁻¹ * ∑ i : Fin n, 2 * noiseFunc ωStar (X i, Y i) * ⟪v, X i⟫_ℝ) := by
  rw [empMultiplierProcess_def, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 2; ext i; simp only [noiseFunc_apply]; ring

/-- Population quadratic functional `𝔼 𝒬_v = ∫ ⟪v, z.1⟫_ℝ ^ 2 dP`. -/
def popQuadraticProcess {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (v : EuclideanSpace ℝ (Fin d)) : ℝ := ∫ z, ⟪v, z.1⟫_ℝ ^ 2 ∂P

/-- Definitional expansion of `popQuadraticProcess`. -/
theorem popQuadraticProcess_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (v : EuclideanSpace ℝ (Fin d)) : popQuadraticProcess P v = ∫ z, ⟪v, z.1⟫_ℝ ^ 2 ∂P := rfl

/-- Population multiplier functional `𝔼 ℳ_v = ∫ 2 * (⟪ωStar, z.1⟫_ℝ - z.2) * ⟪v, z.1⟫_ℝ dP`. -/
def popMultiplierProcess {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ωStar v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, 2 * (⟪ωStar, z.1⟫_ℝ - z.2) * ⟪v, z.1⟫_ℝ ∂P

/-- Definitional expansion of `popMultiplierProcess`. -/
theorem popMultiplierProcess_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ))
    (ωStar v : EuclideanSpace ℝ (Fin d)) :
    popMultiplierProcess P ωStar v = ∫ z, 2 * (⟪ωStar, z.1⟫_ℝ - z.2) * ⟪v, z.1⟫_ℝ ∂P := rfl

/-- Population excess risk identity decomposing `risk P ω - risk P ωStar`. -/
theorem risk_sub_eq_popQuadratic_add_popMultiplier_of_memLp {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hX : MemLp Prod.fst 2 P)
    (hY : HasSquareIntegrableResponse P) (ω ωStar : EuclideanSpace ℝ (Fin d)) :
    risk P ω - risk P ωStar =
      popQuadraticProcess P (ω - ωStar) + popMultiplierProcess P ωStar (ω - ωStar) := by
  rw [risk_sub_eq_of_memLp hX hY ω ωStar, popQuadraticProcess_def, popMultiplierProcess_def]
  have hfun : (fun z : EuclideanSpace ℝ (Fin d) × ℝ ↦
      2 * (⟪ωStar, z.1⟫_ℝ - z.2) * ⟪ω - ωStar, z.1⟫_ℝ) =
      fun z ↦ -(2 * (noiseFunc ωStar z * ⟪ω - ωStar, z.1⟫_ℝ)) := by
    ext z; simp only [noiseFunc_apply]; ring
  rw [hfun, integral_neg, integral_const_mul, sub_eq_add_neg]

/-- **Empirical excess-loss decomposition** (`P_n ℒ_ω = P_n 𝒬_{ω - ωStar} + P_n ℳ_{ω - ωStar}`). -/
theorem empExcessLoss_eq_add {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    (ωStar ω : EuclideanSpace ℝ (Fin d)) :
    empExcessLoss X Y ωStar ω =
      empQuadraticProcess X (ω - ωStar) + empMultiplierProcess X Y ωStar (ω - ωStar) := by
  rw [empExcessLoss_def, empQuadraticProcess_def, empMultiplierProcess_def, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ excessLossFunc_eq_add ωStar ω (X i, Y i)

/-- Centered empirical excess-loss identity (`MemLp` form). -/
theorem empExcessLoss_eq_centered_add_risk_sub_of_memLp {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} (hX : MemLp Prod.fst 2 P)
    (hY : HasSquareIntegrableResponse P) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) (ωStar ω : EuclideanSpace ℝ (Fin d)) :
    empExcessLoss X Y ωStar ω =
      (empQuadraticProcess X (ω - ωStar) - popQuadraticProcess P (ω - ωStar)) +
        (empMultiplierProcess X Y ωStar (ω - ωStar) - popMultiplierProcess P ωStar (ω - ωStar)) +
          (risk P ω - risk P ωStar) := by
  rw [empExcessLoss_eq_add, risk_sub_eq_popQuadratic_add_popMultiplier_of_memLp hX hY ω ωStar]
  ring

/-- Centered empirical excess-loss lower bound via the Bernstein class condition (`MemLp` form). -/
theorem empExcessLoss_centered_ge_of_memLp {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {b : ℝ} {ωStar : EuclideanSpace ℝ (Fin d)}
    (hOpt : IsOptimalPredictor P b ωStar) (hX : MemLp Prod.fst 2 P)
    (hY : HasSquareIntegrableResponse P) (X : Fin n → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → ℝ) {ω : EuclideanSpace ℝ (Fin d)} (hω : ω ∈ ballConstraint d b) :
    (empQuadraticProcess X (ω - ωStar) - popQuadraticProcess P (ω - ωStar)) +
      (empMultiplierProcess X Y ωStar (ω - ωStar) - popMultiplierProcess P ωStar (ω - ωStar)) +
        popQuadraticProcess P (ω - ωStar) ≤ empExcessLoss X Y ωStar ω := by
  rw [empExcessLoss_eq_centered_add_risk_sub_of_memLp hX hY X Y ωStar ω]
  have hbern := risk_sub_ge_l2_sq_of_memLp hOpt hX hY hω
  rw [← popQuadraticProcess_def] at hbern; linarith

/-- Centered empirical excess-loss lower bound under `IsCovariateBounded P r` and
`HasSquareIntegrableResponse P`. -/
theorem empExcessLoss_centered_ge {d n : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsFiniteMeasure P] {b r : ℝ}
    {ωStar : EuclideanSpace ℝ (Fin d)} (hOpt : IsOptimalPredictor P b ωStar)
    (hr : IsCovariateBounded P r) (hY : HasSquareIntegrableResponse P)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin n → ℝ)
    {ω : EuclideanSpace ℝ (Fin d)} (hω : ω ∈ ballConstraint d b) :
    (empQuadraticProcess X (ω - ωStar) - popQuadraticProcess P (ω - ωStar)) +
      (empMultiplierProcess X Y ωStar (ω - ωStar) - popMultiplierProcess P ωStar (ω - ωStar)) +
        popQuadraticProcess P (ω - ωStar) ≤ empExcessLoss X Y ωStar ω :=
  empExcessLoss_centered_ge_of_memLp hOpt (hr.memLp_fst 2) hY X Y hω

end Papers.arxiv_2009_09304
