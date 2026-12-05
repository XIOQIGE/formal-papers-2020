module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin-Wei Huang, Ricky T. Q. Chen, Christos
   Tsirigotis, Aaron Courville, "Convex Potential Flows: Universal Probability Distributions
   with Optimal Transport and Convex Optimization", arXiv:2012.05942 (v1),
   https://arxiv.org/abs/2012.05942. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.Probability.Concentration.HansonWright.Hutchinson
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.Jacobian
public import Papers.arxiv_2012_05942.Defs
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Probability.Distributions.Rademacher.Basic
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Modeling, Inversion, Change of Variables, and Gradient Estimators (`arXiv:2012.05942v1`)

Formalization of Sections 2 (`eq:cov`) and 3 (`sec:cpflow`: §3.1 `sec:modeling`, §3.2
`sec:grad_estimator`, and §3.3 `sec:connection`) of `arXiv:2012.05942v1` under standard Lean
axioms.

## Main declarations

- **§3.1 Invertibility, Convex Conjugate Minimization, and Inversion (`alg:invert`)**:
  - `Papers.arxiv_2012_05942.inner_cpFlow_sub_ge`,
    `Papers.arxiv_2012_05942.mul_norm_sub_le_norm_cpFlow_sub`,
    `Papers.arxiv_2012_05942.injective_cpFlow`: strong monotonicity, inverse-Lipschitz bound,
    and injectivity of `cpFlow α F`.
  - `Papers.arxiv_2012_05942.isMinOn_cpConjugateLoss_iff`,
    `Papers.arxiv_2012_05942.existsUnique_isMinOn_cpConjugateLoss`,
    `Papers.arxiv_2012_05942.surjective_cpFlow`, `Papers.arxiv_2012_05942.bijective_cpFlow`:
    coercive convex-conjugate minimization (`arg min_x {F_α(x) - ⟪y, x⟫}`) and global
    bijectivity of `cpFlow α F`.
  - `Papers.arxiv_2012_05942.cpFlowInv`, `Papers.arxiv_2012_05942.cpFlowEquiv`,
    `Papers.arxiv_2012_05942.cpFlowInv_eq_gradient_fenchelConjugate`: inverse map `f_α⁻¹` and
    its identification with the gradient of the Fenchel conjugate `F_α^*` (Footnote 1).
  - `Papers.arxiv_2012_05942.isMinOn_sum_cpConjugateLoss_iff`: batch-summed inversion
    optimality equivalence (`alg:invert`).
  - `Papers.arxiv_2012_05942.isSymmetric_fderiv_cpFlow`,
    `Papers.arxiv_2012_05942.inner_fderiv_cpFlow_ge`,
    `Papers.arxiv_2012_05942.fderiv_cpFlow_loewner_ge`,
    `Papers.arxiv_2012_05942.det_fderiv_cpFlow_pos`: Hessian symmetry, Loewner lower bound
    `H_{F_α}(x) ≥ α I`, and positive Jacobian determinant.
- **§2 Change-of-Variables Density Formula (`eq:cov`)**:
  - `Papers.arxiv_2012_05942.cpFlowDensity`,
    `Papers.arxiv_2012_05942.map_cpFlow_withDensity_eq`,
    `Papers.arxiv_2012_05942.cpFlowDensity_apply_cpFlow`,
    `Papers.arxiv_2012_05942.cpFlowDensity_eq_det_fderiv_inv`: Lebesgue pushforward density of
    `cpFlow α F` in both inverse-Jacobian and forward-Jacobian forms of `eq:cov`.
- **§3.2 Unbiased `∇_θ log det H(θ)` Estimator, Quadratic Optimization, and CG Surrogate**:
  - `Papers.arxiv_2012_05942.hasDerivAt_log_det`,
    `Papers.arxiv_2012_05942.deriv_log_det_eq_inv_det_mul_deriv_det`,
    `Papers.arxiv_2012_05942.inv_det_mul_deriv_det_eq_adjugate_trace`,
    `Papers.arxiv_2012_05942.adjugate_trace_eq_inv_trace`,
    `Papers.arxiv_2012_05942.trace_inv_mul_eq_integral_hutchinsonEst_rademacher`,
    `Papers.arxiv_2012_05942.deriv_log_det_eq_integral_rademacher`: full four-step chain of
    `eq:ldj_grad_estimator`.
  - `Papers.arxiv_2012_05942.cgQuadObj`,
    `Papers.arxiv_2012_05942.isMinOn_cgQuadObj_iff`,
    `Papers.arxiv_2012_05942.existsUnique_isMinOn_cgQuadObj`: quadratic optimization identity
    `arg min_z {1/2 zᵀ H z - vᵀ z} = H⁻¹ v` (`eq:quad_opt`).
  - `Papers.arxiv_2012_05942.cgIterate_eq_inv_mulVec`,
    `Papers.arxiv_2012_05942.energyNorm_cgIterate_rate`,
    `Papers.arxiv_2012_05942.hasDerivAt_cgSurrogateObj`,
    `Papers.arxiv_2012_05942.integral_deriv_cgSurrogateObj_eq_deriv_log_det`: finite-step CG
    exactness, exponential `H`-norm rate, stop-gradient surrogate derivative, and unbiasedness
    (`alg:logdet_grad`).
- **§3.3 Connections to Sylvester Flow and 1D Sigmoidal Flow**:
  - `Papers.arxiv_2012_05942.cpFlow_one_ficnnPotential_sylvester`: Sylvester-flow coordinate
    representation `x + W₁ᵀ diag(w₂⁺) s'(W₁ x + b₁)`.
  - `Papers.arxiv_2012_05942.softplusPotential1D`,
    `Papers.arxiv_2012_05942.deriv_softplusPotential1D`,
    `Papers.arxiv_2012_05942.deriv_softplusPotential1D_eq_abs_sign`,
    `Papers.arxiv_2012_05942.monotone_deriv_softplusPotential1D`: 1D sigmoidal flow derivative
    and absolute-value/sign reparameterization with exact shift constant.

## Source correspondence

- `main.tex` §2 (`eq:cov`, lines 146–151): `cpFlowDensity`, `map_cpFlow_withDensity_eq`,
  `cpFlowDensity_apply_cpFlow`, `cpFlowDensity_eq_det_fderiv_inv`.
- `main.tex` §3.1 (`sec:modeling`, `alg:invert`, Footnote 1, lines 293–308):
  `inner_cpFlow_sub_ge`, `mul_norm_sub_le_norm_cpFlow_sub`, `injective_cpFlow`,
  `isMinOn_cpConjugateLoss_iff`, `existsUnique_isMinOn_cpConjugateLoss`, `surjective_cpFlow`,
  `bijective_cpFlow`, `cpFlowInv`, `cpFlowEquiv`, `cpFlowInv_eq_gradient_fenchelConjugate`,
  `isMinOn_sum_cpConjugateLoss_iff`, `isSymmetric_fderiv_cpFlow`, `inner_fderiv_cpFlow_ge`,
  `fderiv_cpFlow_loewner_ge`, `det_fderiv_cpFlow_pos`.
- `main.tex` §3.2 (`sec:grad_estimator`, `eq:ldj_grad_estimator`, `eq:quad_opt`,
  `alg:logdet_grad`, lines 344–404): `hasDerivAt_log_det`,
  `deriv_log_det_eq_inv_det_mul_deriv_det`, `inv_det_mul_deriv_det_eq_adjugate_trace`,
  `adjugate_trace_eq_inv_trace`, `trace_inv_mul_eq_integral_hutchinsonEst_rademacher`,
  `deriv_log_det_eq_integral_rademacher`, `cgQuadObj`, `isMinOn_cgQuadObj_iff`,
  `existsUnique_isMinOn_cgQuadObj`, `cgIterate_eq_inv_mulVec`, `energyNorm_cgIterate_rate`,
  `hasDerivAt_cgSurrogateObj`, `integral_deriv_cgSurrogateObj_eq_deriv_log_det`.
- `main.tex` §3.3 (`sec:connection`, lines 412–440): `cpFlow_one_ficnnPotential_sylvester`,
  `softplusPotential1D`, `deriv_softplusPotential1D`, `deriv_softplusPotential1D_eq_abs_sign`,
  `monotone_deriv_softplusPotential1D`.

## Formalization Notes

None in this file.
-/

public section

namespace Papers.arxiv_2012_05942

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace ENNReal NNReal Matrix.Norms.Operator

/-! ### 1. Invertibility, Convex Conjugate Minimization, and Inversion (§3.1) -/

section ModelingInversion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma toDual_eq_innerSL_real [CompleteSpace E] (y : E) :
    InnerProductSpace.toDual ℝ E y = innerSL ℝ y := by
  ext z; simp

private lemma convexOn_neg_inner_left (y : E) :
    ConvexOn ℝ Set.univ (fun x : E ↦ -⟪y, x⟫_ℝ) :=
  ((-(innerSL ℝ y).toLinearMap).convexOn convex_univ).congr fun _ _ ↦ rfl

private lemma differentiable_cpPotential [CompleteSpace E] (α : ℝ) {F : E → ℝ}
    (hF : Differentiable ℝ F) : Differentiable ℝ (cpPotential α F) := fun x ↦ by
  have hq : DifferentiableAt ℝ (fun z : E ↦ α / 2 * ‖z‖ ^ 2) x :=
    ((TauCeti.hasGradientAt_mul_norm_sq_add α 0 x).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp)).differentiableAt
  have heq : cpPotential α F = (fun z : E ↦ α / 2 * ‖z‖ ^ 2) + F := by
    ext z; simp [cpPotential_apply]
  rw [heq]
  exact hq.add (hF x)

private lemma hasGradientAt_cpPotential [CompleteSpace E] (α : ℝ) {F : E → ℝ}
    (hF : Differentiable ℝ F) (x : E) :
    HasGradientAt (cpPotential α F) (cpFlow α F x) x := by
  rw [cpFlow_apply]
  exact (differentiable_cpPotential α hF x).hasGradientAt

private lemma hasFDerivAt_cpPotential [CompleteSpace E] (α : ℝ) {F : E → ℝ}
    (hF : Differentiable ℝ F) (x : E) :
    HasFDerivAt (cpPotential α F) (InnerProductSpace.toDual ℝ E (cpFlow α F x)) x :=
  hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_cpPotential α hF x)

private lemma strongConvexOn_tangent_le_cpPotential [CompleteSpace E] {α : ℝ} {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) (x y : E) :
    cpPotential α F x + ⟪cpFlow α F x, y - x⟫_ℝ + α / 2 * ‖y - x‖ ^ 2 ≤ cpPotential α F y := by
  have hsc := strongConvexOn_cpPotential (α := α) hF_conv
  have hd := (hasFDerivAt_cpPotential α hF_diff x).hasFDerivWithinAt (s := Set.univ)
  have hle := hsc.add_add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ y) hd
  simpa [InnerProductSpace.toDual_apply_apply] using hle

/-- Strong monotonicity of the CP-Flow gradient map `f_α = ∇ F_α`:
`α * ‖x₁ - x₂‖ ^ 2 ≤ ⟪f_α(x₁) - f_α(x₂), x₁ - x₂⟫_ℝ`. -/
theorem inner_cpFlow_sub_ge [CompleteSpace E] {α : ℝ} {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) (x₁ x₂ : E) :
    α * ‖x₁ - x₂‖ ^ 2 ≤ ⟪cpFlow α F x₁ - cpFlow α F x₂, x₁ - x₂⟫_ℝ := by
  have h1 := strongConvexOn_tangent_le_cpPotential (α := α) hF_conv hF_diff x₁ x₂
  have h2 := strongConvexOn_tangent_le_cpPotential (α := α) hF_conv hF_diff x₂ x₁
  have hnorm : ‖x₂ - x₁‖ = ‖x₁ - x₂‖ := norm_sub_rev x₂ x₁
  rw [hnorm] at h1
  have hinner : ⟪cpFlow α F x₁ - cpFlow α F x₂, x₁ - x₂⟫_ℝ =
      -⟪cpFlow α F x₁, x₂ - x₁⟫_ℝ - ⟪cpFlow α F x₂, x₁ - x₂⟫_ℝ := by
    rw [inner_sub_left, ← neg_sub x₁ x₂, inner_neg_right]
    ring
  rw [hinner]
  linarith

/-- Inverse-Lipschitz (coercivity) lower bound `α * ‖x₁ - x₂‖ ≤ ‖f_α(x₁) - f_α(x₂)‖` for
`cpFlow α F`. -/
theorem mul_norm_sub_le_norm_cpFlow_sub [CompleteSpace E] {α : ℝ} {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) (x₁ x₂ : E) :
    α * ‖x₁ - x₂‖ ≤ ‖cpFlow α F x₁ - cpFlow α F x₂‖ := by
  by_cases h0 : x₁ = x₂
  · subst h0; simp
  · have hpos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
    have hmono := inner_cpFlow_sub_ge (α := α) hF_conv hF_diff x₁ x₂
    have hcs := real_inner_le_norm (cpFlow α F x₁ - cpFlow α F x₂) (x₁ - x₂)
    have hmul : (α * ‖x₁ - x₂‖) * ‖x₁ - x₂‖ ≤ ‖cpFlow α F x₁ - cpFlow α F x₂‖ * ‖x₁ - x₂‖ := by
      nlinarith
    exact le_of_mul_le_mul_right hmul hpos

/-- For `0 < α`, `cpFlow α F` is globally injective on `E`. -/
theorem injective_cpFlow [CompleteSpace E] {α : ℝ} (hα : 0 < α) {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) :
    Function.Injective (cpFlow α F) := by
  intro x₁ x₂ heq
  have hle := mul_norm_sub_le_norm_cpFlow_sub (α := α) hF_conv hF_diff x₁ x₂
  rw [heq, sub_self, norm_zero] at hle
  have hnorm0 : ‖x₁ - x₂‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hα
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg _)))

/-- Strong convexity of the conjugate inversion loss `x ↦ F_α(x) - ⟪y, x⟫_ℝ`. -/
theorem strongConvexOn_cpConjugateLoss {α : ℝ} {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (y : E) :
    StrongConvexOn Set.univ α (cpConjugateLoss α F y) := by
  rw [strongConvexOn_iff_convex]
  refine (hF_conv.add (convexOn_neg_inner_left y)).congr fun x _ ↦ ?_
  simp [cpConjugateLoss_apply, cpPotential_apply]
  ring

private lemma hasGradientAt_cpConjugateLoss [CompleteSpace E] (α : ℝ) {F : E → ℝ}
    (hF_diff : Differentiable ℝ F) (y x : E) :
    HasGradientAt (cpConjugateLoss α F y) (cpFlow α F x - y) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := hasFDerivAt_cpPotential α hF_diff x
  have h2 : HasFDerivAt (fun z : E ↦ ⟪y, z⟫_ℝ) (InnerProductSpace.toDual ℝ E y) x := by
    rw [toDual_eq_innerSL_real y]
    exact (innerSL ℝ y).hasFDerivAt (x := x)
  have hsub := h1.sub h2
  rw [← map_sub] at hsub
  exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
    simp [cpConjugateLoss_apply])

/-- First-order optimality condition for inverting `cpFlow α F`: `x` globally minimizes
`cpConjugateLoss α F y` (`z ↦ F_α(z) - ⟪y, z⟫_ℝ`) if and only if `cpFlow α F x = y`. -/
theorem isMinOn_cpConjugateLoss_iff [CompleteSpace E] {α : ℝ} (hα : 0 ≤ α) {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) (y x : E) :
    IsMinOn (cpConjugateLoss α F y) Set.univ x ↔ cpFlow α F x = y := by
  constructor
  · intro hmin
    have hloc : IsLocalMin (cpConjugateLoss α F y) x :=
      Filter.Eventually.of_forall fun z ↦ hmin (mem_univ z)
    have hf0 := hloc.hasFDerivAt_eq_zero
      (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_cpConjugateLoss α hF_diff y x))
    have hinj := (InnerProductSpace.toDual ℝ E).injective (hf0.trans (map_zero _).symm)
    exact sub_eq_zero.mp hinj
  · intro hxy z _
    change cpConjugateLoss α F y x ≤ cpConjugateLoss α F y z
    have htan := strongConvexOn_tangent_le_cpPotential (α := α) hF_conv hF_diff x z
    have hnn : 0 ≤ α / 2 * ‖z - x‖ ^ 2 := by positivity
    rw [cpConjugateLoss_apply, cpConjugateLoss_apply]
    rw [hxy] at htan
    have hinner : ⟪y, z - x⟫_ℝ = ⟪y, z⟫_ℝ - ⟪y, x⟫_ℝ := inner_sub_right y z x
    linarith

/-- Coercivity and compact sublevel sets of `cpConjugateLoss α F y` in finite dimensions for
`0 < α`. -/
theorem isCompact_sublevel_cpConjugateLoss [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α)
    {F : E → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (y : E) (c : ℝ) :
    IsCompact {x : E | cpConjugateLoss α F y x ≤ c} :=
  PaperLib.Optimization.FirstOrder.isCompact_sublevel_of_strongConvexOn hα
    (strongConvexOn_cpConjugateLoss hF_conv y) c

/-- Existence and uniqueness of the global minimizer `x^*` of `cpConjugateLoss α F y`
(`x ↦ F_α(x) - ⟪y, x⟫_ℝ`) on a finite-dimensional real inner product space for `0 < α`. -/
theorem existsUnique_isMinOn_cpConjugateLoss [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α)
    {F : E → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (y : E) :
    ∃! xStar : E, IsMinOn (cpConjugateLoss α F y) Set.univ xStar :=
  PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn hα
    (strongConvexOn_cpConjugateLoss hF_conv y)

/-- Global surjectivity of `cpFlow α F` on a finite-dimensional real inner product space for
`0 < α`. -/
theorem surjective_cpFlow [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α) {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) :
    Function.Surjective (cpFlow α F) := fun y ↦ by
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_isMinOn_cpConjugateLoss hα hF_conv y
  exact ⟨xStar, (isMinOn_cpConjugateLoss_iff hα.le hF_conv hF_diff y xStar).mp hxStar⟩

/-- Global bijectivity of `cpFlow α F` on a finite-dimensional real inner product space for
`0 < α`. -/
theorem bijective_cpFlow [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α) {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) :
    Function.Bijective (cpFlow α F) :=
  ⟨injective_cpFlow hα hF_conv hF_diff, surjective_cpFlow hα hF_conv hF_diff⟩

/-- Inverse map `f_α⁻¹` of a Convex Potential Flow `cpFlow α F`, defined at each `y : E` as the
unique global minimizer of `cpConjugateLoss α F y`. -/
noncomputable def cpFlowInv [FiniteDimensional ℝ E] (α : ℝ) (F : E → ℝ) (hα : 0 < α)
    (hF_conv : ConvexOn ℝ Set.univ F) (y : E) : E :=
  (existsUnique_isMinOn_cpConjugateLoss hα hF_conv y).choose

theorem cpFlowInv_def [FiniteDimensional ℝ E] (α : ℝ) (F : E → ℝ) (hα : 0 < α)
    (hF_conv : ConvexOn ℝ Set.univ F) :
    cpFlowInv α F hα hF_conv =
      fun y ↦ (existsUnique_isMinOn_cpConjugateLoss hα hF_conv y).choose := by
  rfl

/-- `cpFlowInv` globally minimizes `cpConjugateLoss α F y`. -/
theorem isMinOn_cpFlowInv [FiniteDimensional ℝ E] {α : ℝ} {F : E → ℝ} (hα : 0 < α)
    (hF_conv : ConvexOn ℝ Set.univ F) (y : E) :
    IsMinOn (cpConjugateLoss α F y) Set.univ (cpFlowInv α F hα hF_conv y) :=
  (existsUnique_isMinOn_cpConjugateLoss hα hF_conv y).choose_spec.1

theorem cpFlow_cpFlowInv [FiniteDimensional ℝ E] {α : ℝ} {F : E → ℝ} (hα : 0 < α)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) (y : E) :
    cpFlow α F (cpFlowInv α F hα hF_conv y) = y :=
  (isMinOn_cpConjugateLoss_iff hα.le hF_conv hF_diff y _).mp (isMinOn_cpFlowInv hα hF_conv y)

theorem cpFlowInv_cpFlow [FiniteDimensional ℝ E] {α : ℝ} {F : E → ℝ} (hα : 0 < α)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) (x : E) :
    cpFlowInv α F hα hF_conv (cpFlow α F x) = x :=
  injective_cpFlow hα hF_conv hF_diff (cpFlow_cpFlowInv hα hF_conv hF_diff (cpFlow α F x))

/-- Bijection `E ≃ E` packaged from `cpFlow α F` and its convex-optimization inverse
`cpFlowInv`. -/
noncomputable def cpFlowEquiv [FiniteDimensional ℝ E] (α : ℝ) (F : E → ℝ) (hα : 0 < α)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) : E ≃ E where
  toFun := cpFlow α F
  invFun := cpFlowInv α F hα hF_conv
  left_inv := cpFlowInv_cpFlow hα hF_conv hF_diff
  right_inv := cpFlow_cpFlowInv hα hF_conv hF_diff

@[simp, grind =]
theorem cpFlowEquiv_apply [FiniteDimensional ℝ E] (α : ℝ) (F : E → ℝ) (hα : 0 < α)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) (x : E) :
    cpFlowEquiv α F hα hF_conv hF_diff x = cpFlow α F x := by
  rfl

@[simp, grind =]
theorem cpFlowEquiv_symm_apply [FiniteDimensional ℝ E] (α : ℝ) (F : E → ℝ) (hα : 0 < α)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) (y : E) :
    (cpFlowEquiv α F hα hF_conv hF_diff).symm y = cpFlowInv α F hα hF_conv y := by
  rfl

/-- `cpFlowInv` is `(1 / α)`-Lipschitz continuous (`‖f_α⁻¹ y₁ - f_α⁻¹ y₂‖ ≤ α⁻¹ * ‖y₁ - y₂‖`). -/
theorem norm_cpFlowInv_sub_le [FiniteDimensional ℝ E] {α : ℝ} {F : E → ℝ} (hα : 0 < α)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) (y₁ y₂ : E) :
    ‖cpFlowInv α F hα hF_conv y₁ - cpFlowInv α F hα hF_conv y₂‖ ≤ α⁻¹ * ‖y₁ - y₂‖ := by
  have h := mul_norm_sub_le_norm_cpFlow_sub (α := α) hF_conv hF_diff
    (cpFlowInv α F hα hF_conv y₁) (cpFlowInv α F hα hF_conv y₂)
  rw [cpFlow_cpFlowInv hα hF_conv hF_diff, cpFlow_cpFlowInv hα hF_conv hF_diff] at h
  exact (le_inv_mul_iff₀ hα).mpr h

/-- Continuity of the inverse map `cpFlowInv`. -/
theorem continuous_cpFlowInv [FiniteDimensional ℝ E] {α : ℝ} {F : E → ℝ} (hα : 0 < α)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) :
    Continuous (cpFlowInv α F hα hF_conv) := by
  refine LipschitzWith.continuous (K := Real.toNNReal α⁻¹) fun y₁ y₂ ↦ ?_
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (norm_cpFlowInv_sub_le hα hF_conv hF_diff y₁ y₂)

/-- The Fenchel conjugate of `cpPotential α F` is finite everywhere and has gradient
`cpFlowInv α F hα hF_conv y` at every `y : E`. -/
theorem hasGradientAt_fenchelConjugate_cpPotential [FiniteDimensional ℝ E] {α : ℝ} {F : E → ℝ}
    (hα : 0 < α) (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) (y : E) :
    HasGradientAt
      (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E)
        (fun x ↦ (cpPotential α F x : EReal)) z).toReal)
      (cpFlowInv α F hα hF_conv y) y := by
  let fE : E → EReal := fun x ↦ (cpPotential α F x : EReal)
  have hmem : ∀ z : E, cpFlowInv α F hα hF_conv z ∈
      TauCeti.subdifferential (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) fE) z := fun z ↦ by
    have hmin := isMinOn_cpFlowInv hα hF_conv z
    have hmin' : IsMinOn (fun x ↦ cpPotential α F x - innerₗ E x z) Set.univ
        (cpFlowInv α F hα hF_conv z) := by
      intro x hx
      simpa [cpConjugateLoss_apply, innerₗ_apply_apply, real_inner_comm] using hmin hx
    have hsub : z ∈ TauCeti.subdifferential (innerₗ E) fE (cpFlowInv α F hα hF_conv z) :=
      (TauCeti.mem_subdifferential_coe_iff_isMinOn_sub (innerₗ E) (cpPotential α F)).mpr hmin'
    have hflip := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
      (innerₗ E) hsub
    have hflip_eq : (innerₗ E).flip = innerₗ E := by
      ext u v
      simp only [LinearMap.flip_apply, innerₗ_apply_apply, real_inner_comm]
    rwa [hflip_eq] at hflip
  exact TauCeti.hasGradientAt_toReal_of_continuousAt_subgradient
    (continuous_cpFlowInv hα hF_conv hF_diff).continuousAt
    (Filter.Eventually.of_forall hmem)

/-- The unique minimizer `x^* = cpFlowInv α F ... y` equals the gradient of the Fenchel
conjugate `(F_α)^*` at `y`. -/
theorem cpFlowInv_eq_gradient_fenchelConjugate [FiniteDimensional ℝ E] {α : ℝ} {F : E → ℝ}
    (hα : 0 < α) (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) (y : E) :
    cpFlowInv α F hα hF_conv y =
      gradient (fun z ↦ (TauCeti.fenchelConjugate (innerₗ E)
        (fun x ↦ (cpPotential α F x : EReal)) z).toReal) y :=
  (hasGradientAt_fenchelConjugate_cpPotential hα hF_conv hF_diff y).gradient.symm

/-- Minibatch-summed inversion optimality: minimizing the summed conjugate loss
`∑ b : Fin B, cpConjugateLoss α F (y b) (x b)` over a batch `x : Fin B → E` is equivalent to
`cpFlow α F (x b) = y b` for every batch element `b`. -/
theorem isMinOn_sum_cpConjugateLoss_iff [CompleteSpace E] {B : ℕ} {α : ℝ} (hα : 0 ≤ α)
    {F : E → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F)
    (y x : Fin B → E) :
    IsMinOn (fun z : Fin B → E ↦ ∑ b : Fin B, cpConjugateLoss α F (y b) (z b)) Set.univ x ↔
      ∀ b : Fin B, cpFlow α F (x b) = y b := by
  classical
  constructor
  · intro hmin b
    rw [← isMinOn_cpConjugateLoss_iff hα hF_conv hF_diff (y b) (x b)]
    intro w _
    change cpConjugateLoss α F (y b) (x b) ≤ cpConjugateLoss α F (y b) w
    let z : Fin B → E := Function.update x b w
    have hle : (∑ i : Fin B, cpConjugateLoss α F (y i) (x i)) ≤
        ∑ i : Fin B, cpConjugateLoss α F (y i) (z i) := hmin (mem_univ z)
    have hsum_x : (∑ i : Fin B, cpConjugateLoss α F (y i) (x i)) =
        cpConjugateLoss α F (y b) (x b) +
          ∑ i ∈ Finset.univ.erase b, cpConjugateLoss α F (y i) (x i) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)).symm
    have hsum_z : (∑ i : Fin B, cpConjugateLoss α F (y i) (z i)) =
        cpConjugateLoss α F (y b) w +
          ∑ i ∈ Finset.univ.erase b, cpConjugateLoss α F (y i) (x i) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
      simp only [z, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    linarith
  · intro hall z _
    refine Finset.sum_le_sum fun b _ ↦ ?_
    exact (isMinOn_cpConjugateLoss_iff hα hF_conv hF_diff (y b) (x b)).mpr (hall b)
      (mem_univ (z b))

/-! ### 2. Hessian Symmetry, Loewner Lower Bound, and Jacobian Determinant (§3.1) -/

private lemma contDiff_cpPotential (α : ℝ) {n : WithTop ℕ∞} {F : E → ℝ} (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (cpPotential α F) := by
  have heq : cpPotential α F = fun x ↦ α / 2 * ‖x‖ ^ 2 + F x := cpPotential_def α F
  rw [heq]
  exact (contDiff_const.mul (contDiff_norm_sq ℝ)).add hF

/-- For a `C^2` potential `F`, `cpFlow α F` is `C^1`. -/
theorem contDiff_cpFlow [CompleteSpace E] (α : ℝ) {F : E → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (cpFlow α F) := by
  rw [cpFlow_def]
  exact (contDiff_cpPotential α hF).gradient_right (by norm_num)

/-- Symmetry of the Jacobian/Hessian operator `H_{F_α}(x) = fderiv ℝ (cpFlow α F) x`. -/
theorem isSymmetric_fderiv_cpFlow [CompleteSpace E] (α : ℝ) {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (x : E) : ((fderiv ℝ (cpFlow α F) x : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
  have hd : Differentiable ℝ (cpPotential α F) :=
    (contDiff_cpPotential α hF).differentiable (by decide)
  have hflow_diff : DifferentiableAt ℝ (gradient (cpPotential α F)) x := by
    rw [← cpFlow_def]
    exact (contDiff_cpFlow α hF).differentiable one_ne_zero x
  rw [cpFlow_def]
  exact TauCeti.isSymmetric_of_hasFDerivAt_gradient
    (Filter.Eventually.of_forall fun y ↦ hd y) hflow_diff.hasFDerivAt

/-- Quadratic Hessian lower bound `α * ‖v‖^2 ≤ ⟪v, H_{F_α}(x) v⟫_ℝ` for `C^2` convex `F`. -/
theorem inner_fderiv_cpFlow_ge [CompleteSpace E] {α : ℝ} {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_smooth : ContDiff ℝ 2 F) (x v : E) :
    α * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (cpFlow α F) x v⟫_ℝ := by
  have hF_diff : Differentiable ℝ F := hF_smooth.differentiable (by decide)
  have hflow_diff : DifferentiableAt ℝ (cpFlow α F) x :=
    (contDiff_cpFlow α hF_smooth).differentiable one_ne_zero x
  have hderiv : HasDerivAt (fun t : ℝ ↦ ⟪v, cpFlow α F (x + t • v) - cpFlow α F x⟫_ℝ)
      ⟪v, fderiv ℝ (cpFlow α F) x v⟫_ℝ 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add x
    have hf0 : HasFDerivAt (cpFlow α F) (fderiv ℝ (cpFlow α F) x) (x + (0 : ℝ) • v) := by
      simpa using hflow_diff.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ cpFlow α F (x + t • v) - cpFlow α F x)
        (fderiv ℝ (cpFlow α F) x v) 0 :=
      (hf0.comp_hasDerivAt 0 hpath).sub_const (cpFlow α F x)
    have hconst : HasDerivAt (fun _ : ℝ ↦ v) 0 0 := hasDerivAt_const 0 v
    simpa using hconst.inner ℝ hcomp
  by_contra hlt
  push Not at hlt
  have hlim := hderiv.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ * (⟪v, cpFlow α F (x + (0 + t) • v) - cpFlow α F x⟫_ℝ -
        ⟪v, cpFlow α F (x + (0 : ℝ) • v) - cpFlow α F x⟫_ℝ) < α * ‖v‖ ^ 2 :=
    hlim.eventually (gt_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let t : ℝ := r / 2
  have ht_pos : 0 < t := by positivity
  have ht_dist : dist t 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    dsimp [t]; linarith
  have hslope := hball ht_dist ht_pos
  simp only [zero_add, zero_smul, add_zero, sub_self, inner_zero_right, sub_zero] at hslope
  have hmono := inner_cpFlow_sub_ge (α := α) hF_conv hF_diff (x + t • v) x
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow,
    real_inner_comm, inner_smul_left, RCLike.conj_to_real] at hmono
  have hdiv : α * ‖v‖ ^ 2 ≤ t⁻¹ * ⟪v, cpFlow α F (x + t • v) - cpFlow α F x⟫_ℝ := by
    rw [le_inv_mul_iff₀ ht_pos]
    nlinarith
  linarith

/-- Positive-semidefiniteness of `fderiv ℝ (cpFlow α F) x - α • id` (`H_{F_α}(x) ⪰ α I`). -/
theorem fderiv_cpFlow_loewner_ge [CompleteSpace E] {α : ℝ} {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_smooth : ContDiff ℝ 2 F) (x : E) :
    α • ContinuousLinearMap.id ℝ E ≤ fderiv ℝ (cpFlow α F) x := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
  have hsymm := isSymmetric_fderiv_cpFlow α hF_smooth x
  refine ⟨?_, fun v ↦ ?_⟩
  · intro u w
    have hsuw : ⟪fderiv ℝ (cpFlow α F) x u, w⟫_ℝ = ⟪u, fderiv ℝ (cpFlow α F) x w⟫_ℝ := hsymm u w
    change ⟪fderiv ℝ (cpFlow α F) x u - α • u, w⟫_ℝ =
      ⟪u, fderiv ℝ (cpFlow α F) x w - α • w⟫_ℝ
    rw [inner_sub_left, inner_sub_right, hsuw, real_inner_smul_left, real_inner_smul_right]
  · change 0 ≤ ⟪fderiv ℝ (cpFlow α F) x v - α • v, v⟫_ℝ
    rw [inner_sub_left, real_inner_comm v (fderiv ℝ (cpFlow α F) x v),
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [inner_fderiv_cpFlow_ge (α := α) hF_conv hF_smooth x v]

/-- Positive-definiteness of `fderiv ℝ (cpFlow α F) x` as a positive linear operator when
`0 ≤ α`. -/
theorem isPositive_fderiv_cpFlow [CompleteSpace E] {α : ℝ} (hα : 0 ≤ α) {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_smooth : ContDiff ℝ 2 F) (x : E) :
    (fderiv ℝ (cpFlow α F) x).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  exact ⟨isSymmetric_fderiv_cpFlow α hF_smooth x, fun v ↦ by
    rw [real_inner_comm]
    exact (mul_nonneg hα (sq_nonneg ‖v‖)).trans (inner_fderiv_cpFlow_ge hF_conv hF_smooth x v)⟩

/-- Strict positivity of the Jacobian determinant `(fderiv ℝ (cpFlow α F) x).det > 0` for `0 < α`
and `C^2` convex `F` on a finite-dimensional real inner product space. -/
theorem det_fderiv_cpFlow_pos [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α) {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_smooth : ContDiff ℝ 2 F) (x : E) :
    0 < (fderiv ℝ (cpFlow α F) x).det := by
  have hpos : ((fderiv ℝ (cpFlow α F) x : E →L[ℝ] E) : E →ₗ[ℝ] E).IsPositive :=
    (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr
      (isPositive_fderiv_cpFlow hα.le hF_conv hF_smooth x)
  have hker : LinearMap.ker ((fderiv ℝ (cpFlow α F) x : E →L[ℝ] E) : E →ₗ[ℝ] E) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hge := inner_fderiv_cpFlow_ge (α := α) hF_conv hF_smooth x v
    change α * ‖v‖ ^ 2 ≤ ⟪v, ((fderiv ℝ (cpFlow α F) x : E →L[ℝ] E) : E →ₗ[ℝ] E) v⟫_ℝ at hge
    rw [hv, inner_zero_right] at hge
    have hsq0 : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hge hα
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
  exact LinearMap.IsPositive.det_pos hpos hker

private lemma isUnit_fderiv_cpFlow [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α) {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_smooth : ContDiff ℝ 2 F) (x : E) :
    IsUnit (fderiv ℝ (cpFlow α F) x) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _
    (c := Real.toNNReal α) (Real.toNNReal_pos.mpr hα) fun v ↦ ?_
  rw [Real.coe_toNNReal _ hα.le, mul_comm, Real.norm_eq_abs, real_inner_comm]
  exact (inner_fderiv_cpFlow_ge hF_conv hF_smooth x v).trans (le_abs_self _)

/-- Continuous linear equivalence realizing the invertible Jacobian `fderiv ℝ (cpFlow α F) x`
for `0 < α` and `C^2` convex `F`. -/
noncomputable def fderivCpFlowEquiv [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α) {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_smooth : ContDiff ℝ 2 F) (x : E) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.unitsEquiv ℝ E (isUnit_fderiv_cpFlow hα hF_conv hF_smooth x).unit

private lemma fderivCpFlowEquiv_coe [FiniteDimensional ℝ E] {α : ℝ} (hα : 0 < α) {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_smooth : ContDiff ℝ 2 F) (x : E) :
    (fderivCpFlowEquiv hα hF_conv hF_smooth x : E →L[ℝ] E) = fderiv ℝ (cpFlow α F) x := by
  ext v
  change ContinuousLinearEquiv.unitsEquiv ℝ E
    (isUnit_fderiv_cpFlow hα hF_conv hF_smooth x).unit v = _
  rw [ContinuousLinearEquiv.unitsEquiv_apply, IsUnit.unit_spec]

end ModelingInversion

/-! ### 3. Change-of-Variables Density Formula (§2, `eq:cov`) -/

section ChangeOfVariables

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pushforward probability density `p_Y(y) = p_X(f_α⁻¹(y)) * |det ∂f_α(f_α⁻¹(y))|⁻¹` induced by
`cpFlow α F` from base density `pX`. -/
noncomputable def cpFlowDensity (α : ℝ) (F : E → ℝ) (hα : 0 < α)
    (hF_conv : ConvexOn ℝ Set.univ F) (pX : E → ℝ) (y : E) : ℝ :=
  pX (cpFlowInv α F hα hF_conv y) * |(fderiv ℝ (cpFlow α F) (cpFlowInv α F hα hF_conv y)).det|⁻¹

@[simp, grind =]
theorem cpFlowDensity_apply (α : ℝ) (F : E → ℝ) (hα : 0 < α)
    (hF_conv : ConvexOn ℝ Set.univ F) (pX : E → ℝ) (y : E) :
    cpFlowDensity α F hα hF_conv pX y =
      pX (cpFlowInv α F hα hF_conv y) *
        |(fderiv ℝ (cpFlow α F) (cpFlowInv α F hα hF_conv y)).det|⁻¹ := by
  rfl

/-- Since `(fderiv ℝ (cpFlow α F) x).det > 0`, the absolute value in `cpFlowDensity` simplifies
without sign ambiguity. -/
theorem cpFlowDensity_eq_inv_det (α : ℝ) {F : E → ℝ} (hα : 0 < α)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_smooth : ContDiff ℝ 2 F) (pX : E → ℝ) (y : E) :
    cpFlowDensity α F hα hF_conv pX y =
      pX (cpFlowInv α F hα hF_conv y) *
        ((fderiv ℝ (cpFlow α F) (cpFlowInv α F hα hF_conv y)).det)⁻¹ := by
  rw [cpFlowDensity_apply,
    abs_of_pos (det_fderiv_cpFlow_pos hα hF_conv hF_smooth (cpFlowInv α F hα hF_conv y))]

/-- Forward evaluation form of the change-of-variables density:
`p_Y(f_α(x)) = p_X(x) * |det ∂f_α(x)|⁻¹`. -/
theorem cpFlowDensity_apply_cpFlow (α : ℝ) {F : E → ℝ} (hα : 0 < α)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_diff : Differentiable ℝ F) (pX : E → ℝ) (x : E) :
    cpFlowDensity α F hα hF_conv pX (cpFlow α F x) =
      pX x * |(fderiv ℝ (cpFlow α F) x).det|⁻¹ := by
  rw [cpFlowDensity_apply, cpFlowInv_cpFlow hα hF_conv hF_diff]

/-- Inverse-Jacobian Fréchet derivative of `cpFlowInv` via the inverse function theorem. -/
theorem hasFDerivAt_cpFlowInv {α : ℝ} {F : E → ℝ} (hα : 0 < α)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_smooth : ContDiff ℝ 2 F) (y : E) :
    HasFDerivAt (cpFlowInv α F hα hF_conv)
      ((fderivCpFlowEquiv hα hF_conv hF_smooth (cpFlowInv α F hα hF_conv y)).symm : E →L[ℝ] E)
      y := by
  have hF_diff : Differentiable ℝ F := hF_smooth.differentiable (by decide)
  set x := cpFlowInv α F hα hF_conv y
  have hcd : ContDiffAt ℝ 1 (cpFlow α F) x := (contDiff_cpFlow α hF_smooth).contDiffAt
  have hf' : HasFDerivAt (cpFlow α F)
      (fderivCpFlowEquiv hα hF_conv hF_smooth x : E →L[ℝ] E) x := by
    rw [fderivCpFlowEquiv_coe]
    exact ((contDiff_cpFlow α hF_smooth).differentiable one_ne_zero x).hasFDerivAt
  have hstrict : HasStrictFDerivAt (cpFlow α F)
      (fderivCpFlowEquiv hα hF_conv hF_smooth x : E →L[ℝ] E) x :=
    hcd.hasStrictFDerivAt hf' one_ne_zero
  have hleft : ∀ᶠ z in 𝓝 x, cpFlowInv α F hα hF_conv (cpFlow α F z) = z :=
    Filter.Eventually.of_forall (cpFlowInv_cpFlow hα hF_conv hF_diff)
  have hinv := (hstrict.to_local_left_inverse hleft).hasFDerivAt
  rwa [cpFlow_cpFlowInv hα hF_conv hF_diff y] at hinv

/-- Equivalence of the forward- and inverse-Jacobian change-of-variables density formulas:
`p_X(f_α⁻¹(y)) * |det ∂f_α(f_α⁻¹(y))|⁻¹ = p_X(f_α⁻¹(y)) * |det ∂(f_α⁻¹)(y)|`. -/
theorem cpFlowDensity_eq_det_fderiv_inv (α : ℝ) {F : E → ℝ} (hα : 0 < α)
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_smooth : ContDiff ℝ 2 F) (pX : E → ℝ) (y : E) :
    cpFlowDensity α F hα hF_conv pX y =
      pX (cpFlowInv α F hα hF_conv y) * |(fderiv ℝ (cpFlowInv α F hα hF_conv) y).det| := by
  rw [cpFlowDensity_apply]
  congr 2
  set x := cpFlowInv α F hα hF_conv y
  have hf_inv := (hasFDerivAt_cpFlowInv hα hF_conv hF_smooth y).fderiv
  rw [hf_inv]
  let L : E ≃L[ℝ] E := fderivCpFlowEquiv hα hF_conv hF_smooth x
  have hcomp : ((L.symm : E →L[ℝ] E) : E →ₗ[ℝ] E).comp ((L : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      LinearMap.id := by
    ext v; exact L.symm_apply_apply v
  have hdet_mul : ((L.symm : E →L[ℝ] E).det) * ((L : E →L[ℝ] E).det) = 1 := by
    have hmul := LinearMap.det_comp ((L.symm : E →L[ℝ] E) : E →ₗ[ℝ] E)
      ((L : E →L[ℝ] E) : E →ₗ[ℝ] E)
    rw [hcomp, LinearMap.det_id] at hmul
    exact hmul.symm
  rw [fderivCpFlowEquiv_coe] at hdet_mul
  have hsymm_eq : (L.symm : E →L[ℝ] E).det = ((fderiv ℝ (cpFlow α F) x).det)⁻¹ :=
    eq_inv_of_mul_eq_one_left hdet_mul
  rw [hsymm_eq, abs_inv]

/-- Measure-theoretic change-of-variables law: if a base measure has density `pX` with respect to
an additive Haar / Lebesgue measure `μ` on `E`, then its pushforward under `cpFlow α F` has density
`cpFlowDensity α F hα hF_conv pX` with respect to `μ`. -/
theorem map_cpFlow_withDensity_eq [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {α : ℝ} (hα : 0 < α) {F : E → ℝ}
    (hF_conv : ConvexOn ℝ Set.univ F) (hF_smooth : ContDiff ℝ 2 F) (pX : E → ℝ) :
    Measure.map (cpFlow α F) (μ.withDensity fun x ↦ ENNReal.ofReal (pX x)) =
      μ.withDensity (fun y ↦ ENNReal.ofReal (cpFlowDensity α F hα hF_conv pX y)) := by
  have hF_diff : Differentiable ℝ F := hF_smooth.differentiable (by decide)
  have hf_meas : Measurable (cpFlow α F) := (contDiff_cpFlow α hF_smooth).continuous.measurable
  have hbij := bijective_cpFlow hα hF_conv hF_diff
  have himg_univ : cpFlow α F '' Set.univ = Set.univ := Set.image_univ_of_surjective hbij.2
  have hf' : ∀ x ∈ (Set.univ : Set E),
      HasFDerivWithinAt (cpFlow α F) (fderiv ℝ (cpFlow α F) x) Set.univ x := fun x _ ↦
    ((contDiff_cpFlow α hF_smooth).differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
  ext s hs
  rw [Measure.map_apply hf_meas hs, withDensity_apply _ (hf_meas hs), withDensity_apply _ hs]
  have hl := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul μ MeasurableSet.univ hf'
    hbij.1.injOn
    (fun y ↦ s.indicator (fun z ↦ ENNReal.ofReal (cpFlowDensity α F hα hF_conv pX z)) y)
  rw [himg_univ, Measure.restrict_univ, lintegral_indicator hs] at hl
  rw [hl, ← lintegral_indicator (hf_meas hs)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ cpFlow α F ⁻¹' s
  · have hfx : cpFlow α F x ∈ s := hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hfx,
      cpFlowDensity_apply_cpFlow α hα hF_conv hF_diff pX x]
    have hdet_pos : 0 < |(fderiv ℝ (cpFlow α F) x).det| :=
      abs_pos.mpr (det_fderiv_cpFlow_pos hα hF_conv hF_smooth x).ne'
    rcases le_or_gt (pX x) 0 with hp0 | hp0
    · have hp_mul : pX x * |(fderiv ℝ (cpFlow α F) x).det|⁻¹ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hp0 (inv_nonneg.mpr hdet_pos.le)
      rw [ENNReal.ofReal_of_nonpos hp0, ENNReal.ofReal_of_nonpos hp_mul, mul_zero]
    · rw [ENNReal.ofReal_mul hp0.le, ← mul_assoc,
        mul_comm (ENNReal.ofReal |(fderiv ℝ (cpFlow α F) x).det|) (ENNReal.ofReal (pX x)),
        mul_assoc, ← ENNReal.ofReal_mul hdet_pos.le, mul_inv_cancel₀ hdet_pos.ne',
        ENNReal.ofReal_one, mul_one]
  · have hfx : cpFlow α F x ∉ s := hx
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hfx, mul_zero]

end ChangeOfVariables

/-! ### 4. Unbiased `∇_θ log det H(θ)` Estimator, Quadratic Opt, and CG Surrogate (§3.2) -/

section LogDetGradEstimator

private lemma hasDerivAt_det_comp {d : ℕ} {H : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {H' : Matrix (Fin d) (Fin d) ℝ} {θ : ℝ} (hH : HasDerivAt H H' θ) :
    HasDerivAt (fun t ↦ (H t).det) (fderiv ℝ Matrix.det (H θ) H') θ := by
  have hd : HasFDerivAt (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ)
      (fderiv ℝ Matrix.det (H θ)) (H θ) :=
    (Matrix.differentiable_det (n := Fin d) (𝕜 := ℝ) (H θ)).hasFDerivAt
  exact hd.comp_hasDerivAt θ hH

/-- Chain-rule derivative of `t ↦ log det (H t)` at a parameter `θ` where `0 < (H θ).det`. -/
theorem hasDerivAt_log_det {d : ℕ} {H : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {H' : Matrix (Fin d) (Fin d) ℝ} {θ : ℝ}
    (hH : HasDerivAt H H' θ) (hdet : 0 < (H θ).det) :
    HasDerivAt (fun t ↦ Real.log (H t).det)
      (((H θ).det)⁻¹ * fderiv ℝ Matrix.det (H θ) H') θ := by
  have hlog := (hasDerivAt_det_comp hH).log hdet.ne'
  rwa [div_eq_inv_mul] at hlog

/-- Pointwise derivative identity `d/dθ log det H(θ) = (det H(θ))⁻¹ * d/dθ det H(θ)`. -/
theorem deriv_log_det_eq_inv_det_mul_deriv_det {d : ℕ} {H : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {H' : Matrix (Fin d) (Fin d) ℝ} {θ : ℝ}
    (hH : HasDerivAt H H' θ) (hdet : 0 < (H θ).det) :
    deriv (fun t ↦ Real.log (H t).det) θ =
      ((H θ).det)⁻¹ * deriv (fun t ↦ (H t).det) θ := by
  rw [(hasDerivAt_log_det hH hdet).deriv, (hasDerivAt_det_comp hH).deriv]

/-- Jacobi's formula for the log-determinant derivative:
`(det H(θ))⁻¹ * d/dθ det H(θ) = (det H(θ))⁻¹ * tr(adj(H(θ)) * H')`. -/
theorem inv_det_mul_deriv_det_eq_adjugate_trace {d : ℕ} {H : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {H' : Matrix (Fin d) (Fin d) ℝ} {θ : ℝ} (hH : HasDerivAt H H' θ) :
    ((H θ).det)⁻¹ * deriv (fun t ↦ (H t).det) θ =
      ((H θ).det)⁻¹ * Matrix.trace ((H θ).adjugate * H') := by
  rw [(hasDerivAt_det_comp hH).deriv, Matrix.fderiv_det_apply_adjugate]

/-- Adjugate-to-inverse trace identity:
`(det H(θ))⁻¹ * tr(adj(H(θ)) * H') = tr(H(θ)⁻¹ * H')` for invertible `H(θ)`. -/
theorem adjugate_trace_eq_inv_trace {d : ℕ} {A H' : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A.det) :
    A.det⁻¹ * Matrix.trace (A.adjugate * H') = Matrix.trace (A⁻¹ * H') := by
  have hadj : A.adjugate = A.det • A⁻¹ := by
    calc A.adjugate = A.adjugate * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
      _ = (A.adjugate * A) * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = A.det • A⁻¹ := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel_left₀ hA.ne_zero]

/-- Equivalence between `ProbabilityTheory.hutchinsonEst` and the Euclidean quadratic form
`vᵀ A v` (`dotProduct (v · ω) (A *ᵥ (v · ω))`). -/
theorem hutchinsonEst_eq_dotProduct_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {Ω : Type*} (v : Fin d → Ω → ℝ) (ω : Ω) :
    ProbabilityTheory.hutchinsonEst A v ω =
      dotProduct (fun i ↦ v i ω) (A *ᵥ fun i ↦ v i ω) := by
  rw [ProbabilityTheory.hutchinsonEst_def, ProbabilityTheory.quadForm_def]
  simp only [dotProduct, mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Rademacher Hutchinson trace estimator identity: for an i.i.d. Rademacher vector `v`,
`tr(A⁻¹ * H') = E[hutchinsonEst (A⁻¹ * H') v]`. -/
theorem trace_inv_mul_eq_integral_hutchinsonEst_rademacher {d : ℕ}
    (A H' : Matrix (Fin d) (Fin d) ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Fin d → Ω → ℝ} (hindep : iIndepFun v P)
    (hv : ∀ i, HasLaw (v i) TauCeti.Probability.rademacherMeasure P) :
    Matrix.trace (A⁻¹ * H') =
      ∫ ω, ProbabilityTheory.hutchinsonEst (A⁻¹ * H') v ω ∂P :=
  (ProbabilityTheory.integral_hutchinsonEst_eq_trace_rademacher (A⁻¹ * H') hindep hv).symm

/-- Complete unbiased log-determinant gradient identity for symmetric positive-definite `H(θ)`:
`d/dθ log det H(θ) = (det H(θ))⁻¹ d/dθ det H(θ) = (det H(θ))⁻¹ tr(adj(H(θ)) H') =
tr(H(θ)⁻¹ H') = E_v[vᵀ H(θ)⁻¹ H' v] = E_v[(H(θ)⁻¹ v)ᵀ (H' v)]`. -/
theorem deriv_log_det_eq_integral_rademacher {d : ℕ} {H : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {H' : Matrix (Fin d) (Fin d) ℝ} {θ : ℝ} (hH : HasDerivAt H H' θ) (hpos : (H θ).PosDef)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : Fin d → Ω → ℝ}
    (hindep : iIndepFun v P)
    (hv : ∀ i, HasLaw (v i) TauCeti.Probability.rademacherMeasure P) :
    deriv (fun t ↦ Real.log (H t).det) θ =
      ∫ ω, dotProduct ((H θ)⁻¹ *ᵥ fun i ↦ v i ω) (H' *ᵥ fun i ↦ v i ω) ∂P := by
  have hdet : 0 < (H θ).det := hpos.det_pos
  have hu : IsUnit (H θ).det := isUnit_iff_ne_zero.mpr hdet.ne'
  rw [deriv_log_det_eq_inv_det_mul_deriv_det hH hdet,
    inv_det_mul_deriv_det_eq_adjugate_trace hH,
    adjugate_trace_eq_inv_trace hu,
    trace_inv_mul_eq_integral_hutchinsonEst_rademacher (H θ) H' hindep hv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [hutchinsonEst_eq_dotProduct_mulVec, ← Matrix.mulVec_mulVec]
  have hsymm_H : (H θ)ᵀ = H θ := hpos.isHermitian
  have hsymm_inv : ((H θ)⁻¹)ᵀ = (H θ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsymm_H]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm_inv]

/-! ### 5. Quadratic Optimization (`eq:quad_opt`) and Conjugate Gradient Surrogate (§3.2) -/

/-- Unconstrained quadratic objective `z ↦ (1 / 2) * ⟪z, A z⟫_ℝ - ⟪v, z⟫_ℝ` for solving
`A z = v`. -/
noncomputable def cgQuadObj {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪z, A.toEuclideanLin z⟫_ℝ - ⟪v, z⟫_ℝ

@[simp, grind =]
theorem cgQuadObj_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v z : EuclideanSpace ℝ (Fin d)) :
    cgQuadObj A v z = (1 / 2 : ℝ) * ⟪z, A.toEuclideanLin z⟫_ℝ - ⟪v, z⟫_ℝ := by
  rfl

/-- Exact completion-of-the-square identity for `cgQuadObj` in the `A.energyNorm`:
`cgQuadObj A v z - cgQuadObj A v (A⁻¹ v) = (1 / 2) * ‖z - A⁻¹ v‖_A^2`. -/
theorem cgQuadObj_sub_min_eq_half_energyNorm_sq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (v z : EuclideanSpace ℝ (Fin d)) :
    cgQuadObj A v z - cgQuadObj A v (A⁻¹.toEuclideanLin v) =
      (1 / 2 : ℝ) * A.energyNorm (z - A⁻¹.toEuclideanLin v) ^ 2 := by
  set zStar : EuclideanSpace ℝ (Fin d) := A⁻¹.toEuclideanLin v
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hAzStar : A.toEuclideanLin zStar = v := by
    change WithLp.toLp 2 (A *ᵥ (A⁻¹ *ᵥ v.ofLp)) = v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  have hsymm : ∀ x y : EuclideanSpace ℝ (Fin d),
      ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪y, A.toEuclideanLin x⟫_ℝ := fun x y ↦ by
    have hL : A.toEuclideanLin.IsSymmetric :=
      (Matrix.isPositive_toEuclideanLin_iff.mpr hA.posSemidef).isSymmetric
    rw [real_inner_comm, hL y x]
  have hnn : 0 ≤ ⟪z - zStar, A.toEuclideanLin (z - zStar)⟫_ℝ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hA.posSemidef).inner_nonneg_right (z - zStar)
  rw [Matrix.energyNorm_def, RCLike.re_to_real, Real.sq_sqrt hnn, cgQuadObj_apply, cgQuadObj_apply]
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm zStar z, hAzStar,
    real_inner_comm v z, real_inner_comm v zStar]
  ring

/-- `z` minimizes `cgQuadObj A v` if and only if `z = A⁻¹.toEuclideanLin v`. -/
theorem isMinOn_cgQuadObj_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (v z : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (cgQuadObj A v) Set.univ z ↔ z = A⁻¹.toEuclideanLin v := by
  set zStar : EuclideanSpace ℝ (Fin d) := A⁻¹.toEuclideanLin v
  constructor
  · intro hmin
    have hle : cgQuadObj A v z - cgQuadObj A v zStar ≤ 0 :=
      sub_nonpos.mpr (hmin (mem_univ zStar))
    rw [cgQuadObj_sub_min_eq_half_energyNorm_sq hA v z] at hle
    have hsq0 : A.energyNorm (z - zStar) ^ 2 ≤ 0 := by linarith
    have he0 : A.energyNorm (z - zStar) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    exact sub_eq_zero.mp ((Matrix.energyNorm_eq_zero_iff hA).mp he0)
  · rintro rfl w _
    change cgQuadObj A v (A⁻¹.toEuclideanLin v) ≤ cgQuadObj A v w
    have hid := cgQuadObj_sub_min_eq_half_energyNorm_sq hA v w
    have hnn : 0 ≤ (1 / 2 : ℝ) * A.energyNorm (w - A⁻¹.toEuclideanLin v) ^ 2 := by positivity
    linarith

/-- Unique global minimizer `z^* = A⁻¹ v` of the strictly convex quadratic objective
`cgQuadObj A v`. -/
theorem existsUnique_isMinOn_cgQuadObj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∃! zStar : EuclideanSpace ℝ (Fin d), IsMinOn (cgQuadObj A v) Set.univ zStar := by
  refine ⟨A⁻¹.toEuclideanLin v, (isMinOn_cgQuadObj_iff hA v _).mpr rfl, fun z hz ↦ ?_⟩
  exact (isMinOn_cgQuadObj_iff hA v z).mp hz

/-- Conjugate gradient returns the exact solution `z^* = A⁻¹ v` within `d` iterations
(`m ≥ d`). -/
theorem cgIterate_eq_inv_mulVec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (v z₀ : EuclideanSpace ℝ (Fin d)) {m : ℕ} (hm : d ≤ m) :
    A.cgIterate v z₀ m = A⁻¹.toEuclideanLin v :=
  Matrix.cgIterate_eq_of_card_le hA v z₀ (by simpa using hm)

/-- Exponential convergence rate of conjugate gradient in the `A`-norm:
`‖z^m - z^*‖_A ≤ 2 * ((√κ(A) - 1) / (√κ(A) + 1))^m * ‖z^0 - z^*‖_A` where `κ(A) = l2CondNumber A`
and `0 < d`. -/
theorem energyNorm_cgIterate_rate {d : ℕ} [NeZero d] {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (v z₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    A.energyNorm (A.cgIterate v z₀ m - A⁻¹.toEuclideanLin v) ≤
      2 * ((Real.sqrt A.l2CondNumber - 1) / (Real.sqrt A.l2CondNumber + 1)) ^ m *
        A.energyNorm (z₀ - A⁻¹.toEuclideanLin v) :=
  Matrix.energyNorm_cgIterate_sub_le_l2CondNumber hA v z₀ m

/-- Stop-gradient surrogate training objective `(z^m)ᵀ H(t) r`, where `z` is treated as constant
with respect to `t`. -/
def cgSurrogateObj {d : ℕ} (H : ℝ → Matrix (Fin d) (Fin d) ℝ) (z r : Fin d → ℝ) (t : ℝ) : ℝ :=
  dotProduct z (H t *ᵥ r)

@[simp, grind =]
theorem cgSurrogateObj_apply {d : ℕ} (H : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (z r : Fin d → ℝ) (t : ℝ) :
    cgSurrogateObj H z r t = dotProduct z (H t *ᵥ r) := by
  rfl

/-- Parameter derivative of the stop-gradient surrogate objective `t ↦ zᵀ H(t) r`:
`d/dθ (zᵀ H(θ) r) = zᵀ H' r`. -/
theorem hasDerivAt_cgSurrogateObj {d : ℕ} {H : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {H' : Matrix (Fin d) (Fin d) ℝ} {θ : ℝ} (hH : HasDerivAt H H' θ) (z r : Fin d → ℝ) :
    HasDerivAt (cgSurrogateObj H z r) (dotProduct z (H' *ᵥ r)) θ := by
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ dotProduct z (M *ᵥ r)
      map_add' := fun M₁ M₂ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
      cont := by
        simp only [dotProduct, mulVec]
        fun_prop }
  have hcomp := L.hasFDerivAt.comp_hasDerivAt θ hH
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    simp [L, cgSurrogateObj_apply])

/-- Unbiasedness of the CG stop-gradient surrogate gradient estimator: when CG runs for `m ≥ d`
steps (so `z^m = H(θ)⁻¹ r`), the expectation over an i.i.d. Rademacher vector `r` of
`d/dθ cgSurrogateObj H z^m r θ` equals `d/dθ log det H(θ)`. -/
theorem integral_deriv_cgSurrogateObj_eq_deriv_log_det {d : ℕ}
    {H : ℝ → Matrix (Fin d) (Fin d) ℝ} {H' : Matrix (Fin d) (Fin d) ℝ} {θ : ℝ}
    (hH : HasDerivAt H H' θ) (hpos : (H θ).PosDef)
    (z₀ : EuclideanSpace ℝ (Fin d)) {m : ℕ} (hm : d ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {r : Fin d → Ω → ℝ}
    (hindep : iIndepFun r P)
    (hr : ∀ i, HasLaw (r i) TauCeti.Probability.rademacherMeasure P) :
    (∫ ω, deriv (cgSurrogateObj H
        (((H θ).cgIterate (WithLp.toLp 2 fun i ↦ r i ω) z₀ m).ofLp)
        (fun i ↦ r i ω)) θ ∂P) =
      deriv (fun t ↦ Real.log (H t).det) θ := by
  rw [deriv_log_det_eq_integral_rademacher hH hpos hindep hr]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [(hasDerivAt_cgSurrogateObj hH _ _).deriv, cgIterate_eq_inv_mulVec hpos _ z₀ hm]
  rfl

end LogDetGradEstimator

/-! ### 6. Connections to Sylvester Flow and 1D Sigmoidal Flow (§3.3) -/

section FlowConnections

/-- Sylvester flow representation: for a 1-hidden-layer ICNN (`k = 0`) with `α = 1`, zero output
skip weights (`net.outSkip = 0`), and differentiable scalar activation `s`, the CP-Flow coordinate
map satisfies `f_1(x) = x + W_1ᵀ * diag(w_2⁺) * s'(W_1 x + b_1)`. -/
theorem cpFlow_one_ficnnPotential_sylvester {d m : ℕ}
    (net : Optimization.Ficnn (k := 0) d 1 (fun _ : Fin 1 ↦ m))
    (hskip : net.outSkip = 0) {s : ℝ → ℝ} (hs : Differentiable ℝ s)
    (x : EuclideanSpace ℝ (Fin d)) :
    (cpFlow 1 (ficnnPotential net s) x).ofLp =
      x.ofLp +
        net.firstSkipᵀ *ᵥ
          (Matrix.diagonal (net.outWeight 0) *ᵥ
            fun j : Fin m ↦ deriv s ((net.firstSkip *ᵥ x.ofLp + net.firstBias) j)) := by
  have hpot_eq : ficnnPotential net s = fun z : EuclideanSpace ℝ (Fin d) ↦
      (∑ j : Fin m, net.outWeight 0 j *
        s (⟪WithLp.toLp 2 (net.firstSkip j), z⟫_ℝ + net.firstBias j)) + net.outBias 0 := by
    ext z
    rw [ficnnPotential_apply, Optimization.Ficnn.evalScalar_def, Optimization.Ficnn.eval_apply,
      show Fin.last 0 = (0 : Fin 1) from rfl, Optimization.Ficnn.evalHidden_zero, hskip,
      Matrix.zero_mulVec, add_zero]
    simp only [Pi.add_apply, mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  let gVec : EuclideanSpace ℝ (Fin d) :=
    ∑ j : Fin m, (net.outWeight 0 j *
      deriv s (⟪WithLp.toLp 2 (net.firstSkip j), x⟫_ℝ + net.firstBias j)) •
        WithLp.toLp 2 (net.firstSkip j)
  have hgrad_F : HasGradientAt (ficnnPotential net s) gVec x := by
    rw [hpot_eq, hasGradientAt_iff_hasFDerivAt]
    have hterm : ∀ j : Fin m, HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          net.outWeight 0 j * s (⟪WithLp.toLp 2 (net.firstSkip j), z⟫_ℝ + net.firstBias j))
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          ((net.outWeight 0 j *
            deriv s (⟪WithLp.toLp 2 (net.firstSkip j), x⟫_ℝ + net.firstBias j)) •
              WithLp.toLp 2 (net.firstSkip j))) x := fun j ↦ by
      let wj : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (net.firstSkip j)
      have haff : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪wj, z⟫_ℝ + net.firstBias j)
          (innerSL ℝ wj) x :=
        (innerSL ℝ wj).hasFDerivAt.add_const (net.firstBias j)
      have hs_j : HasDerivAt s (deriv s (⟪wj, x⟫_ℝ + net.firstBias j))
          (⟪wj, x⟫_ℝ + net.firstBias j) := (hs _).hasDerivAt
      have hcomp : HasFDerivAt
          (fun z : EuclideanSpace ℝ (Fin d) ↦ s (⟪wj, z⟫_ℝ + net.firstBias j))
          (deriv s (⟪wj, x⟫_ℝ + net.firstBias j) • innerSL ℝ wj) x :=
        hs_j.comp_hasFDerivAt x haff
      have hsc := hcomp.const_mul (net.outWeight 0 j)
      refine hsc.congr_fderiv ?_
      ext v
      simp [wj, smul_smul]
    have hsum := (HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm j).add_const (net.outBias 0)
    rw [← map_sum] at hsum
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by simp)
  have hF_diff : DifferentiableAt ℝ (ficnnPotential net s) x := hgrad_F.differentiableAt
  rw [cpFlow_eq_smul_add_gradient 1 hF_diff, one_smul, hgrad_F.gradient]
  have hdiag : Matrix.diagonal (net.outWeight 0) *ᵥ
      (fun j : Fin m ↦ deriv s ((net.firstSkip *ᵥ x.ofLp + net.firstBias) j)) =
      fun j : Fin m ↦ net.outWeight 0 j *
        deriv s ((net.firstSkip *ᵥ x.ofLp + net.firstBias) j) := by
    ext j
    simp [mulVec_diagonal]
  rw [hdiag]
  ext i
  simp only [Pi.add_apply, WithLp.ofLp_add]
  congr 1
  simp only [gVec, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner_eq : ⟪WithLp.toLp 2 (net.firstSkip j), x⟫_ℝ + net.firstBias j =
      (net.firstSkip *ᵥ x.ofLp + net.firstBias) j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [mulVec, dotProduct, mul_comm]
  rw [hinner_eq, Pi.add_apply, transpose_apply]
  ring

/-- 1D 1-hidden-layer softplus potential
`F_0(x) = ∑ j, w₂⁺_j * softplus(w₁_j * x + b₁_j) + c`. -/
noncomputable def softplusPotential1D {m : ℕ} (w₁ w₂ b₁ : Fin m → ℝ) (c : ℝ) (x : ℝ) : ℝ :=
  (∑ j : Fin m, w₂ j * Real.softplus (w₁ j * x + b₁ j)) + c

@[simp, grind =]
theorem softplusPotential1D_apply {m : ℕ} (w₁ w₂ b₁ : Fin m → ℝ) (c : ℝ) (x : ℝ) :
    softplusPotential1D w₁ w₂ b₁ c x =
      (∑ j : Fin m, w₂ j * Real.softplus (w₁ j * x + b₁ j)) + c := by
  rfl

/-- Logistic sigmoid reflection identity `σ(-z) = 1 - σ(z)` for `σ = deriv Real.softplus`. -/
theorem deriv_softplus_neg (z : ℝ) :
    deriv Real.softplus (-z) = 1 - deriv Real.softplus z := by
  rw [Real.deriv_softplus, Real.deriv_softplus]
  have h1 : 1 + Real.exp z ≠ 0 := by positivity
  have h2 : 1 + Real.exp (-z) ≠ 0 := by positivity
  have hmul : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcalc : Real.exp (-z) * (1 + Real.exp z) =
      (1 + Real.exp z - Real.exp z) * (1 + Real.exp (-z)) := by
    linear_combination hmul
  rw [one_sub_div h1, div_eq_div_iff h2 h1]
  exact hcalc

/-- Derivative of the 1D softplus potential:
`d/dx F_0(x) = ∑ j, w₁_j * w₂⁺_j * σ(w₁_j * x + b₁_j)` where `σ = deriv Real.softplus`. -/
theorem deriv_softplusPotential1D {m : ℕ} (w₁ w₂ b₁ : Fin m → ℝ) (c x : ℝ) :
    deriv (softplusPotential1D w₁ w₂ b₁ c) x =
      ∑ j : Fin m, w₁ j * w₂ j * deriv Real.softplus (w₁ j * x + b₁ j) := by
  have hterm : ∀ j : Fin m, HasDerivAt
      (fun t : ℝ ↦ w₂ j * Real.softplus (w₁ j * t + b₁ j))
      (w₁ j * w₂ j * deriv Real.softplus (w₁ j * x + b₁ j)) x := fun j ↦ by
    have haff : HasDerivAt (fun t : ℝ ↦ w₁ j * t + b₁ j) (w₁ j) x := by
      simpa using ((hasDerivAt_id x).const_mul (w₁ j)).add_const (b₁ j)
    have hs : HasDerivAt Real.softplus (deriv Real.softplus (w₁ j * x + b₁ j))
        (w₁ j * x + b₁ j) := by
      rw [Real.deriv_softplus]
      exact Real.hasDerivAt_softplus _
    have hcomp := (hs.comp x haff).const_mul (w₂ j)
    refine hcomp.congr_deriv ?_
    ring
  have hsum : HasDerivAt (softplusPotential1D w₁ w₂ b₁ c)
      (∑ j : Fin m, w₁ j * w₂ j * deriv Real.softplus (w₁ j * x + b₁ j)) x := by
    refine ((HasDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm j).add_const c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [softplusPotential1D_apply]
    simp only [Finset.sum_apply]
  exact hsum.deriv

/-- Positive-weight sigmoidal flow representation of `d/dx F_0(x)`:
`∑ j, |w₁_j| * w₂⁺_j * σ(|w₁_j| * x + sign(w₁_j) * b₁_j) + const`, with explicit constant
`∑ j ∈ Finset.univ.filter (fun j ↦ w₁ j < 0), w₁ j * w₂ j`. -/
theorem deriv_softplusPotential1D_eq_abs_sign {m : ℕ} (w₁ w₂ b₁ : Fin m → ℝ) (c x : ℝ) :
    deriv (softplusPotential1D w₁ w₂ b₁ c) x =
      (∑ j : Fin m,
        |w₁ j| * w₂ j * deriv Real.softplus (|w₁ j| * x + Real.sign (w₁ j) * b₁ j)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ w₁ j < 0), w₁ j * w₂ j := by
  rw [deriv_softplusPotential1D, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy (w₁ j) 0 with hneg | hzero | hpos
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hneg h, abs_of_neg hneg, Real.sign_of_neg hneg]
    have harg : w₁ j * x + b₁ j = -((-w₁ j) * x + (-1) * b₁ j) := by ring
    rw [harg, deriv_softplus_neg]
    ring
  · have hnotneg : ¬ w₁ j < 0 := by linarith
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotneg, hzero]
    simp
  · have hnotneg : ¬ w₁ j < 0 := by linarith
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotneg, abs_of_pos hpos,
      Real.sign_of_pos hpos, one_mul, add_zero]

/-- Monotonicity of the 1D sigmoidal flow `x ↦ deriv (softplusPotential1D w₁ w₂ b₁ c) x` when the
output weights `w₂` are nonnegative. -/
theorem monotone_deriv_softplusPotential1D {m : ℕ} (w₁ w₂ b₁ : Fin m → ℝ) (c : ℝ)
    (hw₂ : ∀ j, 0 ≤ w₂ j) :
    Monotone (fun x ↦ deriv (softplusPotential1D w₁ w₂ b₁ c) x) := by
  have hσ_mono : Monotone (deriv Real.softplus) := fun u v huv ↦
    Real.convexOn_softplus.monotoneOn_deriv
      (fun z _ ↦ Real.differentiable_softplus z) (mem_univ u) (mem_univ v) huv
  intro x y hxy
  dsimp only
  rw [deriv_softplusPotential1D_eq_abs_sign, deriv_softplusPotential1D_eq_abs_sign]
  refine add_le_add_left (Finset.sum_le_sum fun j _ ↦ ?_) _
  have hw_nonneg : 0 ≤ |w₁ j| * w₂ j := mul_nonneg (abs_nonneg _) (hw₂ j)
  refine mul_le_mul_of_nonneg_left (hσ_mono ?_) hw_nonneg
  exact add_le_add_left (mul_le_mul_of_nonneg_left hxy (abs_nonneg _)) _

end FlowConnections

end Papers.arxiv_2012_05942
