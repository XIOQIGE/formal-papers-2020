module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Koroliouk, V. S. Koroliuk, "Differential
   diffusion model with two equilibrium states", arXiv:2008.03571,
   https://arxiv.org/abs/2008.03571. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2008_03571.NormalApproximation
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.Diffusion.PathSpaceDuhamel
public import PaperLib.Probability.Diffusion.PolygonalTightness
public import PaperLib.Probability.FunctionalLimit.ContinuousMapping
public import PaperLib.Probability.FunctionalLimit.ConvergenceModes
public import PaperLib.Probability.FunctionalLimit.PathConvergence
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Diffusion Approximation of Statistical Experiments in Discrete-Continuous Time

Formalization of the discrete-continuous time difference stochastic equation (DSE) scheme,
conditional moment identities, normalized discrete generator convergence, grid-aligned Dynkin
martingale characterization, polygonal path tightness, subsequential Stroock–Varadhan martingale
problem limits, and weak convergence under uniqueness from Section 7 of D. Koroliouk and
V. S. Koroliuk, "Differential diffusion model with two equilibrium states" (`arXiv:2008.03571`),
formalized under standard Lean axioms.

## Main declarations
- Discrete-continuous time grid, filtration, and DSE chains: `gridStage`, `gridTime`,
  `gridFiltration`, `discreteDiffChain`, `rawDiscreteDiffChain`, `discreteDiffStepPath`,
  `polygonalDiffPath`, `dist_discreteDiffStepPath_polygonalDiffPath_le`,
  `condExp_discreteDiffChain_inc`, `condExp_discreteDiffChain_inc_sq`, and
  `condExp_rawDiscreteDiffChain_inc_sq`.
- Three-times continuously differentiable bounded test functions and quantitative generator
  convergence: `IsContDiffThreeBounded`, `discreteGenerator`, `thm6_1_generator_bound`,
  `thm6_1_generator_convergence`, and `rawDiscreteGenerator_tendsto`.
- Grid-aligned Dynkin compensated martingale and Riemann-sum integral identity:
  `discreteDynkinProcess`, `integral_gridTime_discreteGenerator`,
  `martingale_discreteDynkinProcess`, and `not_martingale_paperEq7_7_dynkinProcess`.

## Source correspondence
- Section 7, Definition 7.1 and Eqs. (7.1)–(7.4): `gridStage`, `gridTime`, `gridFiltration`,
  `discreteDiffChain`, `rawDiscreteDiffChain`, `discreteDiffStepPath`, `polygonalDiffPath`,
  `condExp_discreteDiffChain_inc`, `condExp_discreteDiffChain_inc_sq`, and
  `condExp_rawDiscreteDiffChain_inc_sq`.
- Section 7, Theorem 6.1 and Eqs. (7.6)–(7.11): `IsContDiffThreeBounded`, `discreteGenerator`,
  `thm6_1_generator_bound`, `thm6_1_generator_convergence`, `rawDiscreteGenerator_tendsto`,
  `discreteDynkinProcess`, `integral_gridTime_discreteGenerator`, and
  `martingale_discreteDynkinProcess`.

## Formalization Notes
- In Eq. (7.7) of `arXiv:2008.03571`, the upper limit of the compensator integral in `μ_N(t)` is
  printed as `N [t / N]` instead of `[N t] / N` (`gridTime N t`). For `N = 2` and `t = 1 / 2`,
  `N ⌊t / N⌋ = 0` whereas `⌊N t⌋ / N = 1 / 2`, so Eq. (7.7) as printed fails the martingale
  property whenever `V₀(c₀) ≠ 0` (`not_martingale_paperEq7_7_dynkinProcess`). Replacing the upper
  limit with `gridTime N t = ⌊N t⌋ / N` yields an exact martingale
  (`martingale_discreteDynkinProcess`).
- In Eq. (7.1) together with Eq. (7.4), if `Δμ_N(t + 1/N)` has conditional variance
  `σ²(c) = 1 - V(c)²` rather than unit variance `1`, then multiplying by `σ(c)` in Eq. (7.1)
  yields conditional second moment `σ⁴(c) / N + V₀(c)² / N²` (`condExp_rawDiscreteDiffChain_inc_sq`)
  and generator limit `-V₀(c) φ'(c) + (1 / 2) σ⁴(c) φ''(c)` (`rawDiscreteGenerator_tendsto`),
  which differs from Eq. (7.6) whenever `σ²(c) ∉ {0, 1}`. Under standardized unit-variance
  innovations (`η_k = Δμ_N(k + 1) / σ(ζ_N(k))` or standard normal `W(k + 1)` as in Eq. (6.17)),
  the discrete generator converges to Eq. (7.6) (`thm6_1_generator_convergence`).
-/

@[expose] public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2008_03571

/-! ### Discrete-continuous time grid, filtration, and DSE scheme -/

section DiscreteContinuousGrid

/-- Discrete step index `k = ⌊N t⌋₊` at scale `N : ℕ` and continuous time `t : ℝ≥0`. -/
noncomputable def gridStage (N : ℕ) (t : ℝ≥0) : ℕ := Nat.floor ((N : ℝ) * (t : ℝ))

/-- Definitional unfolding of `gridStage`. -/
theorem gridStage_def (N : ℕ) (t : ℝ≥0) : gridStage N t = Nat.floor ((N : ℝ) * (t : ℝ)) := rfl

/-- Simplification rule for `gridStage`. -/
@[simp, grind =] theorem gridStage_apply (N : ℕ) (t : ℝ≥0) :
    gridStage N t = Nat.floor ((N : ℝ) * (t : ℝ)) := rfl

/-- At `t = 0`, `gridStage N 0 = 0`. -/
@[grind =] theorem gridStage_zero (N : ℕ) : gridStage N 0 = 0 := by simp [gridStage_apply]

/-- Monotonicity of `gridStage N` in continuous time `t : ℝ≥0`. -/
theorem gridStage_mono (N : ℕ) : Monotone (gridStage N) := fun _ _ hst ↦
  Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst) (Nat.cast_nonneg N))

/-- Grid-node identity `gridStage N (toNNReal (k / N)) = k` for `0 < N`. -/
theorem gridStage_natCast_div {N : ℕ} (hN : 0 < N) (k : ℕ) :
    gridStage N (Real.toNNReal ((k : ℝ) / (N : ℝ))) = k := by
  rw [gridStage_apply, Real.coe_toNNReal _ (by positivity),
    mul_div_cancel₀ _ (Nat.cast_pos.mpr hN).ne']; exact Nat.floor_natCast k

/-- Grid-aligned continuous time `⌊N t⌋₊ / N`. -/
noncomputable def gridTime (N : ℕ) (t : ℝ≥0) : ℝ := (gridStage N t : ℝ) / (N : ℝ)

/-- Definitional unfolding of `gridTime`. -/
theorem gridTime_def (N : ℕ) (t : ℝ≥0) : gridTime N t = (gridStage N t : ℝ) / (N : ℝ) := rfl

/-- Simplification rule for `gridTime`. -/
@[simp, grind =] theorem gridTime_apply (N : ℕ) (t : ℝ≥0) :
    gridTime N t = (gridStage N t : ℝ) / (N : ℝ) := rfl

/-- At `t = 0`, `gridTime N 0 = 0`. -/
@[grind =] theorem gridTime_zero (N : ℕ) : gridTime N 0 = 0 := by simp [gridTime_apply]

/-- Nonnegativity of `gridTime N t`. -/
theorem gridTime_nonneg (N : ℕ) (t : ℝ≥0) : 0 ≤ gridTime N t := by rw [gridTime_apply]; positivity

/-- Upper bound `gridTime N t ≤ t`. -/
theorem gridTime_le (N : ℕ) (t : ℝ≥0) : gridTime N t ≤ (t : ℝ) := by
  rw [gridTime_apply]; rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [t.coe_nonneg]
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hN), mul_comm]; exact Nat.floor_le (by positivity)

/-- Grid discretization gap `(t : ℝ) - gridTime N t < 1 / N` for `0 < N`. -/
theorem sub_gridTime_lt {N : ℕ} (hN : 0 < N) (t : ℝ≥0) : (t : ℝ) - gridTime N t < 1 / (N : ℝ) := by
  rw [gridTime_apply]; have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlt := Nat.lt_floor_add_one ((N : ℝ) * (t : ℝ))
  rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hpos, gridStage_apply]; linarith

/-- Monotonicity of `gridTime N` in `t : ℝ≥0`. -/
theorem gridTime_mono (N : ℕ) : Monotone (gridTime N) := fun _ _ hst ↦
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (gridStage_mono N hst)) (Nat.cast_nonneg N)

/-- Continuous-time filtration `t ↦ ℱ ⌊N t⌋₊` induced by a discrete filtration `ℱ` at rate `N`. -/
noncomputable def gridFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (N : ℕ) : Filtration ℝ≥0 mΩ where
  seq t := ℱ (gridStage N t)
  mono' _ _ hst := ℱ.mono (gridStage_mono N hst)
  le' t := ℱ.le (gridStage N t)

/-- Definitional unfolding of `gridFiltration`. -/
theorem gridFiltration_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (N : ℕ) (t : ℝ≥0) : gridFiltration ℱ N t = ℱ (gridStage N t) := rfl

/-- Simplification rule for `gridFiltration`. -/
@[simp, grind =] theorem gridFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (N : ℕ) (t : ℝ≥0) : gridFiltration ℱ N t = ℱ (gridStage N t) := rfl

/-- Time-changed discrete adapted process `t ↦ X ⌊N t⌋₊` is strongly adapted to `gridFiltration`. -/
theorem stronglyAdapted_comp_gridStage {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → E}
    (hX : StronglyAdapted ℱ X) (N : ℕ) :
    StronglyAdapted (gridFiltration ℱ N) (fun t ω ↦ X (gridStage N t) ω) :=
  fun t ↦ hX (gridStage N t)

end DiscreteContinuousGrid

/-! ### Discrete-continuous DSE chains, paths, and conditional moments -/

section DiscreteDiffChains

/-- Standardized discrete-continuous binary DSE recursion at scale `N`:
`ζ_N(k + 1) = ζ_N(k) - (1 / N) V₀(ζ_N(k)) + (1 / √N) σ(ζ_N(k)) η_k`. -/
noncomputable def discreteDiffChain (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ) (c₀ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | k + 1 =>
    let c := discreteDiffChain πPlus πMinus V N η c₀ k
    c - (1 / (N : ℝ)) * binaryDrift πPlus πMinus V c +
      (1 / Real.sqrt (N : ℝ)) * binaryDiffCoeff πPlus πMinus V c * η k

/-- Definitional unfolding of `discreteDiffChain`. -/
theorem discreteDiffChain_def (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ) (c₀ : ℝ) (k : ℕ) :
    discreteDiffChain πPlus πMinus V N η c₀ k = match k with
      | 0 => c₀
      | j + 1 =>
        let c := discreteDiffChain πPlus πMinus V N η c₀ j
        c - (1 / (N : ℝ)) * binaryDrift πPlus πMinus V c +
          (1 / Real.sqrt (N : ℝ)) * binaryDiffCoeff πPlus πMinus V c * η j := by
  cases k <;> rfl

/-- Initial state of `discreteDiffChain`. -/
@[simp, grind =] theorem discreteDiffChain_zero (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ)
    (c₀ : ℝ) : discreteDiffChain πPlus πMinus V N η c₀ 0 = c₀ := rfl

/-- One-step recursion for `discreteDiffChain`. -/
@[simp, grind =] theorem discreteDiffChain_succ (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ)
    (c₀ : ℝ) (k : ℕ) : discreteDiffChain πPlus πMinus V N η c₀ (k + 1) =
      discreteDiffChain πPlus πMinus V N η c₀ k -
        (1 / (N : ℝ)) * binaryDrift πPlus πMinus V (discreteDiffChain πPlus πMinus V N η c₀ k) +
        (1 / Real.sqrt (N : ℝ)) * binaryDiffCoeff πPlus πMinus V
          (discreteDiffChain πPlus πMinus V N η c₀ k) * η k := rfl

/-- Unstandardized Eq. (7.1) DSE recursion driven directly by martingale increments `Δμ_k`:
`ζ_N(k + 1) = ζ_N(k) - (1 / N) V₀(ζ_N(k)) + (1 / √N) σ(ζ_N(k)) Δμ_k`. -/
noncomputable def rawDiscreteDiffChain (πPlus πMinus V : ℝ) (N : ℕ) (Δμ : ℕ → ℝ) (c₀ : ℝ) : ℕ → ℝ
  | 0 => c₀
  | k + 1 =>
    let c := rawDiscreteDiffChain πPlus πMinus V N Δμ c₀ k
    c - (1 / (N : ℝ)) * binaryDrift πPlus πMinus V c +
      (1 / Real.sqrt (N : ℝ)) * binaryDiffCoeff πPlus πMinus V c * Δμ k

/-- Definitional unfolding of `rawDiscreteDiffChain`. -/
theorem rawDiscreteDiffChain_def (πPlus πMinus V : ℝ) (N : ℕ) (Δμ : ℕ → ℝ) (c₀ : ℝ) (k : ℕ) :
    rawDiscreteDiffChain πPlus πMinus V N Δμ c₀ k = match k with
      | 0 => c₀
      | j + 1 =>
        let c := rawDiscreteDiffChain πPlus πMinus V N Δμ c₀ j
        c - (1 / (N : ℝ)) * binaryDrift πPlus πMinus V c +
          (1 / Real.sqrt (N : ℝ)) * binaryDiffCoeff πPlus πMinus V c * Δμ j := by
  cases k <;> rfl

/-- Initial state of `rawDiscreteDiffChain`. -/
@[simp, grind =] theorem rawDiscreteDiffChain_zero (πPlus πMinus V : ℝ) (N : ℕ) (Δμ : ℕ → ℝ)
    (c₀ : ℝ) : rawDiscreteDiffChain πPlus πMinus V N Δμ c₀ 0 = c₀ := rfl

/-- One-step recursion for `rawDiscreteDiffChain`. -/
@[simp, grind =] theorem rawDiscreteDiffChain_succ (πPlus πMinus V : ℝ) (N : ℕ) (Δμ : ℕ → ℝ)
    (c₀ : ℝ) (k : ℕ) : rawDiscreteDiffChain πPlus πMinus V N Δμ c₀ (k + 1) =
      rawDiscreteDiffChain πPlus πMinus V N Δμ c₀ k - (1 / (N : ℝ)) * binaryDrift πPlus πMinus V
        (rawDiscreteDiffChain πPlus πMinus V N Δμ c₀ k) + (1 / Real.sqrt (N : ℝ)) *
        binaryDiffCoeff πPlus πMinus V (rawDiscreteDiffChain πPlus πMinus V N Δμ c₀ k) * Δμ k := rfl

/-- Piecewise-constant discrete-continuous DSE step path `t ↦ ζ_N(⌊N t⌋₊)`. -/
noncomputable def discreteDiffStepPath (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ) (c₀ : ℝ)
    (t : ℝ≥0) : ℝ := discreteDiffChain πPlus πMinus V N η c₀ (gridStage N t)

/-- Definitional unfolding of `discreteDiffStepPath`. -/
theorem discreteDiffStepPath_def (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ) (c₀ : ℝ) :
    discreteDiffStepPath πPlus πMinus V N η c₀ =
      fun t ↦ discreteDiffChain πPlus πMinus V N η c₀ (gridStage N t) := rfl

/-- Simplification rule for `discreteDiffStepPath`. -/
@[simp, grind =] theorem discreteDiffStepPath_apply (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ)
    (c₀ : ℝ) (t : ℝ≥0) : discreteDiffStepPath πPlus πMinus V N η c₀ t =
      discreteDiffChain πPlus πMinus V N η c₀ (gridStage N t) := rfl

/-- Continuous piecewise-linear polygonal DSE interpolation path in `C(ℝ≥0, ℝ)` at rate `N`. -/
noncomputable def polygonalDiffPath (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ) (c₀ : ℝ) :
    C(ℝ≥0, ℝ) :=
  ProbabilityTheory.polygonalTrajectory (N : ℝ) (discreteDiffChain πPlus πMinus V N η c₀)

/-- Definitional unfolding of `polygonalDiffPath`. -/
theorem polygonalDiffPath_def (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ) (c₀ : ℝ) :
    polygonalDiffPath πPlus πMinus V N η c₀ =
      ProbabilityTheory.polygonalTrajectory (N : ℝ) (discreteDiffChain πPlus πMinus V N η c₀) := rfl

/-- Pointwise evaluation of `polygonalDiffPath`. -/
@[simp, grind =] theorem polygonalDiffPath_apply (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ)
    (c₀ : ℝ) (t : ℝ≥0) : polygonalDiffPath πPlus πMinus V N η c₀ t =
      ProbabilityTheory.polygonalTrajectory (N : ℝ)
        (discreteDiffChain πPlus πMinus V N η c₀) t := rfl

/-- At `t = 0`, `polygonalDiffPath` evaluates to `c₀`. -/
@[grind =] theorem polygonalDiffPath_zero (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ)
    (c₀ : ℝ) : polygonalDiffPath πPlus πMinus V N η c₀ 0 = c₀ := by simp [polygonalDiffPath]

/-- Pathwise uniform discretization bound between `discreteDiffStepPath` and
`polygonalDiffPath`. -/
theorem dist_discreteDiffStepPath_polygonalDiffPath_le
    (πPlus πMinus V : ℝ) (N : ℕ) (η : ℕ → ℝ) (c₀ : ℝ) (t : ℝ≥0) :
    dist (discreteDiffStepPath πPlus πMinus V N η c₀ t)
      (polygonalDiffPath πPlus πMinus V N η c₀ t) ≤
      |-(1 / (N : ℝ)) * binaryDrift πPlus πMinus V
          (discreteDiffChain πPlus πMinus V N η c₀ (gridStage N t)) +
        (1 / Real.sqrt (N : ℝ)) * binaryDiffCoeff πPlus πMinus V
          (discreteDiffChain πPlus πMinus V N η c₀ (gridStage N t)) * η (gridStage N t)| := by
  have h := ProbabilityTheory.dist_stepPath_polygonalTrajectory_le (Nat.cast_nonneg N)
    (discreteDiffChain πPlus πMinus V N η c₀) t
  rw [SkorokhodSpace.stepPath_apply_of_nonneg (Nat.cast_nonneg N), Real.norm_eq_abs,
    discreteDiffChain_succ] at h
  simp only [discreteDiffStepPath_apply, polygonalDiffPath_apply, gridStage_apply]
  refine h.trans_eq ?_; congr 1; ring

private lemma memLp_add_fun {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    MemLp (fun ω ↦ f ω + g ω) p μ := (hf.add hg).ae_eq (.of_forall fun ω ↦ Pi.add_apply f g ω)

private lemma memLp_sub_fun {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) (hg : MemLp g p μ) :
    MemLp (fun ω ↦ f ω - g ω) p μ := (hf.sub hg).ae_eq (.of_forall fun ω ↦ Pi.sub_apply f g ω)

private lemma memLp_const_mul_fun {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℝ≥0∞} (c : ℝ) (hf : MemLp f p μ) :
    MemLp (fun ω ↦ c * f ω) p μ := (hf.const_mul c).ae_eq (.of_forall fun ω ↦ Pi.smul_apply c f ω)

private lemma memLp_mul_nat {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} {p : ℕ} (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hg : MemLp g ((2 * p : ℕ) : ℝ≥0∞) μ) : MemLp (fun ω ↦ f ω * g ω) (p : ℝ≥0∞) μ := by
  have : ENNReal.HolderTriple ((2 * p : ℕ) : ℝ≥0∞) ((2 * p : ℕ) : ℝ≥0∞) (p : ℝ≥0∞) := by
    constructor; push_cast
    rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  exact hf.fun_mul hg

private lemma condExp_fun_mul_left {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f) (hfg : Integrable (fun ω ↦ f ω * g ω) μ)
    (hg : Integrable g μ) : μ[fun ω ↦ f ω * g ω | m] =ᵐ[μ] fun ω ↦ f ω * μ[g | m] ω := by
  have hpi : (fun ω ↦ f ω * g ω) =ᵐ[μ] f * g := .of_forall fun ω ↦ (Pi.mul_apply f g ω).symm
  exact (condExp_congr_ae hpi).trans ((condExp_mul_of_stronglyMeasurable_left hf (hfg.congr hpi)
    hg).trans (.of_forall fun ω ↦ Pi.mul_apply f (μ[g | m]) ω))

private lemma condExp_affine_condMoments {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {A B W V_W : Ω → ℝ}
    (hA_sm : StronglyMeasurable[m] A) (hB_sm : StronglyMeasurable[m] B)
    (hA_mem4 : MemLp A 4 μ) (hB_mem4 : MemLp B 4 μ) (hW_mem4 : MemLp W 4 μ)
    (hW_zero : μ[W | m] =ᵐ[μ] 0) (hW_sq : μ[fun ω ↦ W ω ^ 2 | m] =ᵐ[μ] V_W) :
    (μ[fun ω ↦ A ω + B ω * W ω | m] =ᵐ[μ] A) ∧
    (μ[fun ω ↦ (A ω + B ω * W ω) ^ 2 | m] =ᵐ[μ] fun ω ↦ A ω ^ 2 + B ω ^ 2 * V_W ω) := by
  have hW_int : Integrable W μ := hW_mem4.integrable (by norm_num)
  have hW2_mem2 : MemLp (fun ω ↦ W ω ^ 2) 2 μ := by
    simpa [sq] using memLp_mul_nat (p := 2) hW_mem4 hW_mem4
  have hW2_int : Integrable (fun ω ↦ W ω ^ 2) μ := hW2_mem2.integrable one_le_two
  have hA_mem2 := hA_mem4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hB_mem2 := hB_mem4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hW_mem2 := hW_mem4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hA_int : Integrable A μ := hA_mem2.integrable one_le_two
  have hBW_int : Integrable (fun ω ↦ B ω * W ω) μ := hB_mem2.integrable_mul hW_mem2
  refine ⟨(condExp_add hA_int hBW_int m).trans ?_, ?_⟩
  · rw [condExp_of_stronglyMeasurable hm hA_sm hA_int]
    filter_upwards [condExp_fun_mul_left hB_sm hBW_int hW_int, hW_zero] with ω hBW hW0
    simp only [Pi.add_apply, Pi.zero_apply] at hW0 ⊢; rw [hBW, hW0, mul_zero, add_zero]
  · have hA2_mem2 : MemLp (fun ω ↦ A ω ^ 2) 2 μ := by
      simpa [sq] using memLp_mul_nat (p := 2) hA_mem4 hA_mem4
    have hB2_mem2 : MemLp (fun ω ↦ B ω ^ 2) 2 μ := by
      simpa [sq] using memLp_mul_nat (p := 2) hB_mem4 hB_mem4
    have hA2_int : Integrable (fun ω ↦ A ω ^ 2) μ := hA2_mem2.integrable one_le_two
    have hABW_int : Integrable (fun ω ↦ (2 * A ω * B ω) * W ω) μ :=
      (by simp_rw [mul_assoc]; exact memLp_const_mul_fun 2 (memLp_mul_nat (p := 2) hA_mem4
        hB_mem4) : MemLp (fun ω ↦ 2 * A ω * B ω) 2 μ).integrable_mul hW_mem2
    have hB2W2_int : Integrable (fun ω ↦ B ω ^ 2 * W ω ^ 2) μ := hB2_mem2.integrable_mul hW2_mem2
    have hB2W2_cond : μ[fun ω ↦ B ω ^ 2 * W ω ^ 2 | m] =ᵐ[μ] fun ω ↦ B ω ^ 2 * V_W ω := by
      filter_upwards [condExp_fun_mul_left (hB_sm.pow 2) hB2W2_int hW2_int, hW_sq]
        with ω hmul hvw
      simp only [Pi.pow_apply] at hmul; rw [hmul, hvw]
    rw [show (fun ω ↦ (A ω + B ω * W ω) ^ 2) =
      fun ω ↦ (A ω ^ 2 + (2 * A ω * B ω) * W ω) + B ω ^ 2 * W ω ^ 2 from funext fun ω ↦ by ring]
    refine (condExp_add (hA2_int.add hABW_int) hB2W2_int m).trans ?_
    filter_upwards [condExp_add hA2_int hABW_int m,
      condExp_fun_mul_left ((hA_sm.const_mul 2).mul hB_sm) hABW_int hW_int, hW_zero, hB2W2_cond]
      with ω hadd hmul hW0 hB2
    have hA2_eq : μ[fun ω ↦ A ω ^ 2 | m] ω = A ω ^ 2 :=
      congrFun (condExp_of_stronglyMeasurable hm (hA_sm.pow 2) hA2_int) ω
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at hadd hmul hW0 ⊢
    rw [hadd, hA2_eq, hmul, hW0, mul_zero, add_zero, hB2]

private lemma memLp_quartic_comp_local {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (c a b : ℝ) {ζ : Ω → ℝ} (hζ : ∀ q : ℕ, MemLp ζ q μ) (q : ℕ) :
    MemLp (fun ω ↦ c * ζ ω * (1 - ζ ω) * (ζ ω - a) * (ζ ω - b)) q μ :=
  memLp_mul_nat (memLp_mul_nat (memLp_mul_nat (memLp_const_mul_fun c (hζ _))
    (memLp_sub_fun (memLp_const 1) (hζ _))) (memLp_sub_fun (hζ _) (memLp_const a)))
    (memLp_sub_fun (hζ _) (memLp_const b))

private lemma memLp_binaryDrift_comp_local {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (πPlus πMinus V : ℝ) {ζ : Ω → ℝ}
    (hζ : ∀ q : ℕ, MemLp ζ q μ) (q : ℕ) : MemLp (fun ω ↦ binaryDrift πPlus πMinus V (ζ ω)) q μ := by
  have h1z : ∀ r : ℕ, MemLp (fun ω ↦ (1 + ζ ω) / 2) r μ := fun r ↦ by
    simp_rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
    exact memLp_const_mul_fun (2 : ℝ)⁻¹ (memLp_add_fun (memLp_const 1) (hζ r))
  have h2z : ∀ r : ℕ, MemLp (fun ω ↦ (1 - ζ ω) / 2) r μ := fun r ↦ by
    simp_rw [div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
    exact memLp_const_mul_fun (2 : ℝ)⁻¹ (memLp_sub_fun (memLp_const 1) (hζ r))
  simp_rw [binaryDrift_apply, freqDriftPlus_apply, freqDriftMinus_apply]
  exact (memLp_sub_fun (memLp_quartic_comp_local (-V) πPlus πMinus h1z q)
    (memLp_quartic_comp_local V πMinus πPlus h2z q)).neg.ae_eq (.of_forall fun ω ↦ Pi.neg_apply _ ω)

private lemma memLp_binaryDiffCoeff_comp_local {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (πPlus πMinus V : ℝ) {ζ : Ω → ℝ} (hζ : AEStronglyMeasurable ζ μ) (q : ℕ) :
    MemLp (fun ω ↦ binaryDiffCoeff πPlus πMinus V (ζ ω)) q μ :=
  MemLp.of_bound (continuous_binaryDiffCoeff.comp_aestronglyMeasurable hζ) 1 (.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, binaryDiffCoeff_apply, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
    rw [one_pow, binaryDiffCoeffSq_apply]
    linarith [sq_nonneg (binaryCondMean πPlus πMinus V (ζ ω))])

private lemma measurable_binaryChain {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (πPlus πMinus V : ℝ) (N : ℕ) {c₀ : Ω → ℝ}
    (hc₀ : Measurable[ℱ 0] c₀) {η : ℕ → Ω → ℝ} (hη : ∀ j, Measurable[ℱ (j + 1)] (η j)) (k : ℕ) :
    Measurable[ℱ k] (fun ω ↦ discreteDiffChain πPlus πMinus V N (fun j ↦ η j ω) (c₀ ω) k) := by
  induction k with
  | zero => simpa [discreteDiffChain_zero] using hc₀
  | succ k ih =>
    have hk := ih.mono (ℱ.mono (Nat.le_succ k)) le_rfl; simp_rw [discreteDiffChain_succ]
    exact (hk.sub (measurable_const.mul (continuous_binaryDrift.measurable.comp hk))).add
      ((measurable_const.mul (continuous_binaryDiffCoeff.measurable.comp hk)).mul (hη k))

private lemma memLp_binaryChain {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (πPlus πMinus V : ℝ) (N : ℕ) {c₀ : Ω → ℝ}
    (hc₀ : ∀ q : ℕ, MemLp c₀ q μ) {η : ℕ → Ω → ℝ} (hη : ∀ j, ∀ q : ℕ, MemLp (η j) q μ) (k q : ℕ) :
    MemLp (fun ω ↦ discreteDiffChain πPlus πMinus V N (fun j ↦ η j ω) (c₀ ω) k) q μ := by
  induction k generalizing q with
  | zero => simpa [discreteDiffChain_zero] using hc₀ q
  | succ k ih =>
    simp_rw [discreteDiffChain_succ]
    refine memLp_add_fun (memLp_sub_fun (ih q)
      (memLp_const_mul_fun (1 / (N : ℝ)) (memLp_binaryDrift_comp_local πPlus πMinus V ih q))) ?_
    simp_rw [mul_assoc]
    exact memLp_const_mul_fun _ (memLp_mul_nat
      (memLp_binaryDiffCoeff_comp_local πPlus πMinus V (ih (2 * q)).aestronglyMeasurable (2 * q))
      (hη k (2 * q)))

private lemma rawDiscreteDiffChain_eq_discreteDiffChain (πPlus πMinus V : ℝ) (N : ℕ)
    (Δμ : ℕ → ℝ) (c₀ : ℝ) (k : ℕ) :
    rawDiscreteDiffChain πPlus πMinus V N Δμ c₀ k =
      discreteDiffChain πPlus πMinus V N Δμ c₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rawDiscreteDiffChain_succ, discreteDiffChain_succ, ih]

private lemma condExp_binaryStep_moments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    (πPlus πMinus V : ℝ) (N : ℕ) (c₀ : Ω → ℝ) (hc₀_meas : Measurable[ℱ 0] c₀)
    (hc₀_lp : ∀ q : ℕ, MemLp c₀ q P) (W : ℕ → Ω → ℝ)
    (hW_meas : ∀ j, Measurable[ℱ (j + 1)] (W j)) (hW_lp : ∀ j, ∀ q : ℕ, MemLp (W j) q P)
    (k : ℕ) {V_W : Ω → ℝ} (hW_zero : P[W k | ℱ k] =ᵐ[P] 0)
    (hW_sq : P[fun ω ↦ W k ω ^ 2 | ℱ k] =ᵐ[P] V_W) :
    let ζ : ℕ → Ω → ℝ := fun j ω ↦ discreteDiffChain πPlus πMinus V N (fun i ↦ W i ω) (c₀ ω) j
    (P[fun ω ↦ ζ (k + 1) ω - ζ k ω | ℱ k] =ᵐ[P]
      fun ω ↦ -(1 / (N : ℝ)) * binaryDrift πPlus πMinus V (ζ k ω)) ∧
    (P[fun ω ↦ (ζ (k + 1) ω - ζ k ω) ^ 2 | ℱ k] =ᵐ[P] fun ω ↦
      (1 / (N : ℝ) ^ 2) * binaryDrift πPlus πMinus V (ζ k ω) ^ 2 +
        (1 / (N : ℝ)) * binaryDiffCoeff πPlus πMinus V (ζ k ω) ^ 2 * V_W ω) := by
  intro ζ
  have hζ_meas := measurable_binaryChain ℱ πPlus πMinus V N hc₀_meas hW_meas k
  have hζ_lp := memLp_binaryChain πPlus πMinus V N hc₀_lp hW_lp k
  obtain ⟨h1, h2⟩ := condExp_affine_condMoments (ℱ.le k)
    (A := fun ω ↦ -(1 / (N : ℝ)) * binaryDrift πPlus πMinus V (ζ k ω))
    (B := fun ω ↦ (1 / Real.sqrt (N : ℝ)) * binaryDiffCoeff πPlus πMinus V (ζ k ω))
    ((continuous_const.mul continuous_binaryDrift).measurable.comp hζ_meas).stronglyMeasurable
    ((continuous_const.mul continuous_binaryDiffCoeff).measurable.comp hζ_meas).stronglyMeasurable
    (memLp_const_mul_fun _ (memLp_binaryDrift_comp_local πPlus πMinus V hζ_lp 4))
    (memLp_const_mul_fun _
      (memLp_binaryDiffCoeff_comp_local πPlus πMinus V (hζ_lp 4).aestronglyMeasurable 4))
    (hW_lp k 4) hW_zero hW_sq
  have hinc : (fun ω ↦ ζ (k + 1) ω - ζ k ω) = fun ω ↦
      -(1 / (N : ℝ)) * binaryDrift πPlus πMinus V (ζ k ω) +
        (1 / Real.sqrt (N : ℝ)) * binaryDiffCoeff πPlus πMinus V (ζ k ω) * W k ω :=
    funext fun ω ↦ by dsimp only [ζ]; rw [discreteDiffChain_succ]; ring
  refine ⟨hinc ▸ h1, ((condExp_congr_ae (.of_forall fun ω ↦
    congrArg (· ^ 2) (congrFun hinc ω))).trans h2).trans (.of_forall fun ω ↦ ?_)⟩
  have hinv_sqrt : (1 / Real.sqrt (N : ℝ)) ^ 2 = 1 / (N : ℝ) := by
    rw [one_div_pow, Real.sq_sqrt (Nat.cast_nonneg N), one_div]
  dsimp only; rw [mul_pow, mul_pow, hinv_sqrt]; ring

private lemma condExp_indep_unit_moments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (k : ℕ)
    {η : Ω → ℝ} (hη_meas : Measurable[ℱ (k + 1)] η)
    (hη_indep : Indep (MeasurableSpace.comap η inferInstance) (ℱ k) P)
    (hη_mean : ∫ ω, η ω ∂P = 0) :
    (P[η | ℱ k] =ᵐ[P] 0) ∧ (P[fun ω ↦ η ω ^ 2 | ℱ k] =ᵐ[P] fun _ ↦ ∫ ω, η ω ^ 2 ∂P) := by
  have hm1 : MeasurableSpace.comap η inferInstance ≤ mΩ := hη_meas.comap_le.trans (ℱ.le (k + 1))
  have hη_comap : StronglyMeasurable[MeasurableSpace.comap η inferInstance] η :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  exact ⟨(condExp_indep_eq hm1 (ℱ.le k) hη_comap hη_indep).trans (by rw [hη_mean]; rfl),
    (condExp_indep_eq hm1 (ℱ.le k) (hη_comap.measurable.pow_const 2).stronglyMeasurable
      hη_indep).trans (.of_forall fun _ ↦ rfl)⟩

/-- Conditional first moment of the standardized discrete-continuous DSE increment:
`P[ζ_N(k + 1) - ζ_N(k) | ℱ k] = -(1 / N) V₀(ζ_N(k))` almost surely. -/
theorem condExp_discreteDiffChain_inc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    (πPlus πMinus V : ℝ) (N : ℕ) (c₀ : Ω → ℝ) (hc₀_meas : Measurable[ℱ 0] c₀)
    (hc₀_lp : ∀ q : ℕ, MemLp c₀ q P) (η : ℕ → Ω → ℝ)
    (hη_meas : ∀ j, Measurable[ℱ (j + 1)] (η j))
    (hη_indep : ∀ k, Indep (MeasurableSpace.comap (η k) inferInstance) (ℱ k) P)
    (hη_mean : ∀ k, ∫ ω, η k ω ∂P = 0) (hη_lp : ∀ j, ∀ q : ℕ, MemLp (η j) q P) (k : ℕ) :
    let ζ : ℕ → Ω → ℝ := fun j ω ↦ discreteDiffChain πPlus πMinus V N (fun i ↦ η i ω) (c₀ ω) j
    P[fun ω ↦ ζ (k + 1) ω - ζ k ω | ℱ k] =ᵐ[P]
      fun ω ↦ -(1 / (N : ℝ)) * binaryDrift πPlus πMinus V (ζ k ω) := by
  obtain ⟨h0, h2⟩ := condExp_indep_unit_moments ℱ k (hη_meas k) (hη_indep k) (hη_mean k)
  exact (condExp_binaryStep_moments ℱ πPlus πMinus V N c₀ hc₀_meas hc₀_lp η hη_meas hη_lp k h0 h2).1

/-- Conditional second moment of the standardized discrete-continuous DSE increment:
`P[(ζ_N(k + 1) - ζ_N(k))² | ℱ k] = (1 / N) σ²(ζ_N(k)) + (1 / N²) V₀(ζ_N(k))²` a.s. when
`ζ_N(k) ∈ [-1, 1]` almost surely. -/
theorem condExp_discreteDiffChain_inc_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {πPlus πMinus V : ℝ} (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus)
    (N : ℕ) (c₀ : Ω → ℝ) (hc₀_meas : Measurable[ℱ 0] c₀) (hc₀_lp : ∀ q : ℕ, MemLp c₀ q P)
    (η : ℕ → Ω → ℝ) (hη_meas : ∀ j, Measurable[ℱ (j + 1)] (η j))
    (hη_indep : ∀ k, Indep (MeasurableSpace.comap (η k) inferInstance) (ℱ k) P)
    (hη_mean : ∀ k, ∫ ω, η k ω ∂P = 0) (hη_var : ∀ k, ∫ ω, η k ω ^ 2 ∂P = 1)
    (hη_lp : ∀ j, ∀ q : ℕ, MemLp (η j) q P) (k : ℕ)
    (hmem : ∀ᵐ ω ∂P,
      discreteDiffChain πPlus πMinus V N (fun i ↦ η i ω) (c₀ ω) k ∈ Set.Icc (-1) 1) :
    let ζ : ℕ → Ω → ℝ := fun j ω ↦ discreteDiffChain πPlus πMinus V N (fun i ↦ η i ω) (c₀ ω) j
    P[fun ω ↦ (ζ (k + 1) ω - ζ k ω) ^ 2 | ℱ k] =ᵐ[P]
      fun ω ↦ (1 / (N : ℝ)) * binaryDiffCoeffSq πPlus πMinus V (ζ k ω) +
        (1 / (N : ℝ) ^ 2) * binaryDrift πPlus πMinus V (ζ k ω) ^ 2 := by
  intro ζ
  obtain ⟨h0, h2⟩ := condExp_indep_unit_moments ℱ k (hη_meas k) (hη_indep k) (hη_mean k)
  rw [hη_var k] at h2
  refine (condExp_binaryStep_moments ℱ πPlus πMinus V N c₀ hc₀_meas hc₀_lp η hη_meas hη_lp k
    h0 h2).2.trans ?_
  filter_upwards [hmem] with ω hω
  rw [binaryDiffCoeff_sq_eq_of_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hω]; ring

/-- Conditional second moment of the unstandardized Eq. (7.1)+(7.4) DSE increment:
when `P[Δμ_k² | ℱ k] = σ²(ζ_N(k))` a.s., the increment second moment is
`(1 / N) σ⁴(ζ_N(k)) + (1 / N²) V₀(ζ_N(k))²` a.s. on `[-1, 1]`. -/
theorem condExp_rawDiscreteDiffChain_inc_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {πPlus πMinus V : ℝ} (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus)
    (N : ℕ) (c₀ : Ω → ℝ) (hc₀_meas : Measurable[ℱ 0] c₀) (hc₀_lp : ∀ q : ℕ, MemLp c₀ q P)
    (Δμ : ℕ → Ω → ℝ) (hΔ_meas : ∀ j, Measurable[ℱ (j + 1)] (Δμ j))
    (hΔ_zero : ∀ k, P[Δμ k | ℱ k] =ᵐ[P] 0) (hΔ_lp : ∀ j, ∀ q : ℕ, MemLp (Δμ j) q P) (k : ℕ)
    (hΔ_var : P[fun ω ↦ Δμ k ω ^ 2 | ℱ k] =ᵐ[P] fun ω ↦ binaryDiffCoeffSq πPlus πMinus V
      (rawDiscreteDiffChain πPlus πMinus V N (fun i ↦ Δμ i ω) (c₀ ω) k))
    (hmem : ∀ᵐ ω ∂P,
      rawDiscreteDiffChain πPlus πMinus V N (fun i ↦ Δμ i ω) (c₀ ω) k ∈ Set.Icc (-1) 1) :
    let ζ : ℕ → Ω → ℝ := fun j ω ↦ rawDiscreteDiffChain πPlus πMinus V N (fun i ↦ Δμ i ω) (c₀ ω) j
    P[fun ω ↦ (ζ (k + 1) ω - ζ k ω) ^ 2 | ℱ k] =ᵐ[P]
      fun ω ↦ (1 / (N : ℝ)) * binaryDiffCoeffSq πPlus πMinus V (ζ k ω) ^ 2 +
        (1 / (N : ℝ) ^ 2) * binaryDrift πPlus πMinus V (ζ k ω) ^ 2 := by
  intro ζ
  have hζ_eq : ∀ j ω, rawDiscreteDiffChain πPlus πMinus V N (fun i ↦ Δμ i ω) (c₀ ω) j =
      discreteDiffChain πPlus πMinus V N (fun i ↦ Δμ i ω) (c₀ ω) j :=
    fun j ω ↦ rawDiscreteDiffChain_eq_discreteDiffChain πPlus πMinus V N (fun i ↦ Δμ i ω) (c₀ ω) j
  dsimp only [ζ]; simp_rw [hζ_eq] at hΔ_var hmem ⊢
  refine (condExp_binaryStep_moments ℱ πPlus πMinus V N c₀ hc₀_meas hc₀_lp Δμ hΔ_meas hΔ_lp k
    (hΔ_zero k) hΔ_var).2.trans ?_
  filter_upwards [hmem] with ω hω
  rw [binaryDiffCoeff_sq_eq_of_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hω]; ring

end DiscreteDiffChains

/-! ### Normalized discrete generator and quantitative O(N⁻¹/²) convergence -/

section GeneratorConvergence

/-- Three-times continuously differentiable bounded test functions `C³_b(ℝ)`. -/
def IsContDiffThreeBounded (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 f ∧ (∃ C₀, ∀ x, |f x| ≤ C₀) ∧ (∃ C₁, ∀ x, |deriv f x| ≤ C₁) ∧
    (∃ C₂, ∀ x, |deriv (deriv f) x| ≤ C₂) ∧ (∃ C₃, ∀ x, |deriv (deriv (deriv f)) x| ≤ C₃)

/-- Definitional unfolding of `IsContDiffThreeBounded`. -/
theorem isContDiffThreeBounded_def (f : ℝ → ℝ) : IsContDiffThreeBounded f = (ContDiff ℝ 3 f ∧
    (∃ C₀, ∀ x, |f x| ≤ C₀) ∧ (∃ C₁, ∀ x, |deriv f x| ≤ C₁) ∧
    (∃ C₂, ∀ x, |deriv (deriv f) x| ≤ C₂) ∧ (∃ C₃, ∀ x, |deriv (deriv (deriv f)) x| ≤ C₃)) := rfl

/-- Characterization of `IsContDiffThreeBounded`. -/
@[simp, grind =] theorem isContDiffThreeBounded_iff (f : ℝ → ℝ) :
    IsContDiffThreeBounded f ↔ ContDiff ℝ 3 f ∧ (∃ C₀, ∀ x, |f x| ≤ C₀) ∧
      (∃ C₁, ∀ x, |deriv f x| ≤ C₁) ∧ (∃ C₂, ∀ x, |deriv (deriv f) x| ≤ C₂) ∧
      (∃ C₃, ∀ x, |deriv (deriv (deriv f)) x| ≤ C₃) := Iff.rfl

/-- Every `C³_b(ℝ)` function belongs to `C²_b(ℝ)`. -/
theorem IsContDiffThreeBounded.isContDiffTwoBounded {f : ℝ → ℝ}
    (hf : IsContDiffThreeBounded f) : ProbabilityTheory.IsContDiffTwoBounded f :=
  ⟨hf.1.of_le (by norm_num), hf.2.1, hf.2.2.1, hf.2.2.2.1⟩

/-- Non-vacuity witness: `Real.sin` belongs to `C³_b(ℝ)`. -/
theorem isContDiffThreeBounded_sin : IsContDiffThreeBounded Real.sin := by
  have h2 := ProbabilityTheory.isContDiffTwoBounded_sin
  refine ⟨Real.contDiff_sin, h2.2.1, h2.2.2.1, h2.2.2.2, ⟨1, fun x ↦ ?_⟩⟩
  rw [Real.deriv_sin, show deriv Real.cos = -Real.sin from funext fun _ ↦ Real.deriv_cos,
    deriv.neg, Real.deriv_sin, abs_neg]; exact Real.abs_cos_le_one x

/-- Separating non-example: `id` does not belong to `C³_b(ℝ)`. -/
theorem not_isContDiffThreeBounded_id : ¬ IsContDiffThreeBounded id :=
  fun h ↦ ProbabilityTheory.not_isContDiffTwoBounded_id h.isContDiffTwoBounded

/-- Normalized discrete-continuous DSE generator `L_ζ^N φ(c)` of Eq. (7.8). -/
noncomputable def discreteGenerator (πPlus πMinus V : ℝ) (N : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (η : Ω → ℝ) (φ : ℝ → ℝ) (c : ℝ) : ℝ :=
  (N : ℝ) * ∫ ω, (φ (c - (1 / (N : ℝ)) * binaryDrift πPlus πMinus V c +
    (1 / Real.sqrt (N : ℝ)) * binaryDiffCoeff πPlus πMinus V c * η ω) - φ c) ∂P

/-- Definitional unfolding of `discreteGenerator`. -/
theorem discreteGenerator_def (πPlus πMinus V : ℝ) (N : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (η : Ω → ℝ) (φ : ℝ → ℝ) (c : ℝ) : discreteGenerator πPlus πMinus V N P η φ c =
      (N : ℝ) * ∫ ω, (φ (c - (1 / (N : ℝ)) * binaryDrift πPlus πMinus V c +
        (1 / Real.sqrt (N : ℝ)) * binaryDiffCoeff πPlus πMinus V c * η ω) - φ c) ∂P := rfl

/-- Pointwise evaluation of `discreteGenerator`. -/
@[simp, grind =] theorem discreteGenerator_apply (πPlus πMinus V : ℝ) (N : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (η : Ω → ℝ) (φ : ℝ → ℝ) (c : ℝ) :
    discreteGenerator πPlus πMinus V N P η φ c = (N : ℝ) * ∫ ω,
      (φ (c - (1 / (N : ℝ)) * binaryDrift πPlus πMinus V c +
        (1 / Real.sqrt (N : ℝ)) * binaryDiffCoeff πPlus πMinus V c * η ω) - φ c) ∂P := rfl

private lemma abs_taylor_three_sub_le {φ : ℝ → ℝ} (hφ3 : ContDiff ℝ 3 φ)
    {C₃ : ℝ} (hC₃ : ∀ y, |deriv (deriv (deriv φ)) y| ≤ C₃) (x h : ℝ) :
    |φ (x + h) - φ x - h * deriv φ x - (1 / 2 : ℝ) * h ^ 2 * deriv (deriv φ) x| ≤
      (1 / 2 : ℝ) * C₃ * |h| ^ 3 := by
  have hC₃_nn : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
  let φ' := deriv φ; let φ'' := deriv φ'; let φ''' := deriv φ''
  have hf1 : ContDiff ℝ 1 φ := hφ3.of_le (by norm_num)
  have hf2 : ContDiff ℝ 2 φ := hφ3.of_le (by norm_num)
  have hdf1 : ContDiff ℝ 1 φ' := by simpa [φ'] using (contDiff_succ_iff_deriv.mp hf2).2.2
  have hddf1 : ContDiff ℝ 1 φ'' := by
    have h2' : ContDiff ℝ 2 φ' := by
      simpa [φ'] using (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (2 + 1) φ from hφ3)).2.2
    simpa [φ''] using (contDiff_succ_iff_deriv.mp h2').2.2
  let R : ℝ → ℝ := fun u ↦
    φ (x + h) - φ (x + u) - (h - u) * φ' (x + u) - (1 / 2 : ℝ) * (h - u) ^ 2 * φ'' (x + u)
  let R' : ℝ → ℝ := fun u ↦ -(1 / 2 : ℝ) * (h - u) ^ 2 * φ''' (x + u)
  have hderiv : ∀ u ∈ Set.uIcc 0 h, HasDerivWithinAt R (R' u) (Set.uIcc 0 h) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun v : ℝ ↦ x + v) 1 u := by
      simpa using (hasDerivAt_id u).const_add x
    have hneg : HasDerivAt (fun v : ℝ ↦ h - v) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub h
    have d1 : HasDerivAt (fun v : ℝ ↦ φ (x + v)) (φ' (x + u) * 1) u :=
      (hf1.differentiable one_ne_zero _).hasDerivAt.comp u hlin
    have d2 : HasDerivAt (fun v : ℝ ↦ (h - v) * φ' (x + v))
        ((-1) * φ' (x + u) + (h - u) * (φ'' (x + u) * 1)) u :=
      hneg.mul ((hdf1.differentiable one_ne_zero _).hasDerivAt.comp u hlin)
    have d3 : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * (h - v) ^ 2 * φ'' (x + v))
        (((1 / 2 : ℝ) * (2 * (h - u) ^ 1 * (-1))) * φ'' (x + u) +
          (1 / 2 : ℝ) * (h - u) ^ 2 * (φ''' (x + u) * 1)) u :=
      ((hneg.pow 2).const_mul (1 / 2 : ℝ)).mul
        ((hddf1.differentiable one_ne_zero _).hasDerivAt.comp u hlin)
    exact ((((hasDerivAt_const u _).sub d1).sub d2).sub d3).congr_deriv
      (by dsimp only [R']; ring) |>.hasDerivWithinAt
  have hbound : ∀ u ∈ Set.uIcc 0 h, ‖R' u‖ ≤ (1 / 2 : ℝ) * C₃ * |h| ^ 2 := fun u hu ↦ by
    have hhu : |h - u| ≤ |h| := by
      rcases le_total 0 h with h0 | h0
      · rw [Set.uIcc_of_le h0] at hu
        rw [abs_of_nonneg (sub_nonneg.mpr hu.2), abs_of_nonneg h0]; linarith [hu.1]
      · rw [Set.uIcc_of_ge h0] at hu
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.1), abs_of_nonpos h0]; linarith [hu.2]
    rw [Real.norm_eq_abs]; dsimp only [R']
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_pow]
    calc (1 / 2 : ℝ) * |h - u| ^ 2 * |φ''' (x + u)|
        ≤ (1 / 2 : ℝ) * |h| ^ 2 * C₃ := mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) hhu 2) (by positivity))
          (hC₃ _) (abs_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) * C₃ * |h| ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_uIcc 0 h)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [show R h = 0 by simp [R], show R 0 = φ (x + h) - φ x - h * φ' x -
    (1 / 2 : ℝ) * h ^ 2 * φ'' x by simp [R], zero_sub, norm_neg, Real.norm_eq_abs, sub_zero,
    Real.norm_eq_abs] at hmvt
  calc |φ (x + h) - φ x - h * φ' x - (1 / 2 : ℝ) * h ^ 2 * φ'' x|
      ≤ (1 / 2 : ℝ) * C₃ * |h| ^ 2 * |h| := hmvt
    _ = (1 / 2 : ℝ) * C₃ * |h| ^ 3 := by ring

private lemma abs_add_cube_le (a b : ℝ) : |a + b| ^ 3 ≤ 4 * (|a| ^ 3 + |b| ^ 3) :=
  (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le a b) 3).trans (by
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3)
      (add_nonneg (abs_nonneg a) (abs_nonneg b))) (sq_nonneg (|a| - |b|))])

/-- Quantitative `O(N⁻¹/²)` generator error estimate for a general one-step Euler–Maruyama
scheme with drift `b₀` and volatility `σ₀`. -/
theorem stepDiscreteGenerator_error {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ_meas : AEStronglyMeasurable ξ P) (hξ_int3 : Integrable (fun ω ↦ |ξ ω| ^ 3) P)
    (hξ_mean : ∫ ω, ξ ω ∂P = 0) {M₃ : ℝ} (hξ_m3 : ∫ ω, |ξ ω| ^ 3 ∂P ≤ M₃)
    {φ : ℝ → ℝ} (hφ : IsContDiffThreeBounded φ) {C₀ C₂ C₃ : ℝ} (hC₀ : ∀ y, |φ y| ≤ C₀)
    (hC₂ : ∀ y, |deriv (deriv φ) y| ≤ C₂) (hC₃ : ∀ y, |deriv (deriv (deriv φ)) y| ≤ C₃)
    {N : ℕ} (hN : 1 ≤ N) (x b₀ σ₀ : ℝ) :
    let v : ℝ := ∫ ω, ξ ω ^ 2 ∂P
    |(N : ℝ) * ∫ ω, (φ (x + (1 / (N : ℝ)) * b₀ + (1 / Real.sqrt (N : ℝ)) * σ₀ * ξ ω) - φ x) ∂P -
      (b₀ * deriv φ x + (1 / 2 : ℝ) * σ₀ ^ 2 * v * deriv (deriv φ) x)| ≤
      ((1 / 2 : ℝ) * b₀ ^ 2 * C₂ + 2 * C₃ * (|b₀| ^ 3 + |σ₀| ^ 3 * M₃)) / Real.sqrt (N : ℝ) := by
  intro v
  have hC₂_nn : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
  have hC₃_nn : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqN_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) :=
    (Real.sqrt_le_sqrt (le_self_pow₀ (by exact_mod_cast hN) (by norm_num))).trans_eq
      (Real.sqrt_sq hN_pos.le)
  have hξ_int1 : Integrable ξ P := ((integrable_const (1 : ℝ)).add hξ_int3).mono' hξ_meas
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; simp only [Pi.add_apply]; rcases le_total |ξ ω| 1 with h1 | h1
      · linarith [pow_nonneg (abs_nonneg (ξ ω)) 3]
      · linarith [le_self_pow₀ h1 (by norm_num : 3 ≠ 0)])
  have hξ_int2 : Integrable (fun ω ↦ ξ ω ^ 2) P :=
    ((integrable_const (1 : ℝ)).add hξ_int3).mono' (hξ_meas.pow 2) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_sq]; simp only [Pi.add_apply]; rcases le_total |ξ ω| 1 with h1 | h1
      · linarith [sq_abs (ξ ω), pow_le_one₀ (abs_nonneg (ξ ω)) h1 (n := 2),
          pow_nonneg (abs_nonneg (ξ ω)) 3]
      · linarith [sq_abs (ξ ω), pow_le_pow_right₀ h1 (by norm_num : 2 ≤ 3),
          pow_nonneg (abs_nonneg (ξ ω)) 3])
  let a : ℝ := (1 / (N : ℝ)) * b₀; let s : ℝ := (1 / Real.sqrt (N : ℝ)) * σ₀
  let h : Ω → ℝ := fun ω ↦ a + s * ξ ω
  have hh_meas : AEStronglyMeasurable h P := aestronglyMeasurable_const.add (hξ_meas.const_mul s)
  have hdiff_int : Integrable (fun ω ↦ φ (x + h ω) - φ x) P :=
    Integrable.of_bound ((hφ.isContDiffTwoBounded.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add hh_meas)).sub aestronglyMeasurable_const)
      (2 * C₀) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; linarith [abs_sub (φ (x + h ω)) (φ x), hC₀ (x + h ω), hC₀ x])
  let P2 : Ω → ℝ := fun ω ↦ h ω * deriv φ x + (1 / 2 : ℝ) * h ω ^ 2 * deriv (deriv φ) x
  have hh_int1 : Integrable h P := (integrable_const a).add (hξ_int1.const_mul s)
  have h_sq_eq : ∀ ω, h ω ^ 2 = (a ^ 2 + 2 * a * s * ξ ω) + s ^ 2 * ξ ω ^ 2 :=
    fun ω ↦ by dsimp [h]; ring
  have hi1 : Integrable (fun ω ↦ a ^ 2 + 2 * a * s * ξ ω) P :=
    (integrable_const _).add (hξ_int1.const_mul _)
  have hh_int2 : Integrable (fun ω ↦ h ω ^ 2) P := by
    simp_rw [h_sq_eq]; exact hi1.add (hξ_int2.const_mul _)
  have hP2_int : Integrable P2 P := (hh_int1.mul_const _).add ((hh_int2.const_mul _).mul_const _)
  have hh_mean : ∫ ω, h ω ∂P = a := by
    rw [integral_add (integrable_const a) (hξ_int1.const_mul s), integral_const, probReal_univ,
      one_smul, integral_const_mul, hξ_mean, mul_zero, add_zero]
  have hh_sq_mean : ∫ ω, h ω ^ 2 ∂P = a ^ 2 + s ^ 2 * v := by
    simp_rw [h_sq_eq]
    rw [integral_add hi1 (hξ_int2.const_mul _), integral_add (integrable_const _)
      (hξ_int1.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul, hξ_mean,
      mul_zero, add_zero, integral_const_mul]
  have hP2_mean : (N : ℝ) * ∫ ω, P2 ω ∂P = b₀ * deriv φ x +
      (1 / 2 : ℝ) * σ₀ ^ 2 * v * deriv (deriv φ) x +
      (1 / (2 * (N : ℝ))) * b₀ ^ 2 * deriv (deriv φ) x := by
    have hs_sq : s ^ 2 = (1 / (N : ℝ)) * σ₀ ^ 2 := by
      dsimp [s]; rw [mul_pow, one_div_pow, Real.sq_sqrt hN_pos.le, one_div]
    dsimp only [P2]
    rw [integral_add (hh_int1.mul_const _) ((hh_int2.const_mul _).mul_const _),
      integral_mul_const, integral_mul_const, integral_const_mul, hh_mean, hh_sq_mean, hs_sq]
    dsimp [a]; field_simp [hN_pos.ne']; ring
  have h_cu_le : ∀ ω, |h ω| ^ 3 ≤ 4 * |a| ^ 3 + 4 * |s| ^ 3 * |ξ ω| ^ 3 := fun ω ↦ by
    have h2 : |s * ξ ω| ^ 3 = |s| ^ 3 * |ξ ω| ^ 3 := by rw [abs_mul, mul_pow]
    linarith [abs_add_cube_le a (s * ξ ω)]
  have hrem_int : Integrable (fun ω ↦ |h ω| ^ 3) P :=
    ((integrable_const (4 * |a| ^ 3)).add (hξ_int3.const_mul (4 * |s| ^ 3))).mono'
      (hh_meas.norm.pow 3) (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using h_cu_le ω)
  have hrem_bd : |∫ ω, (φ (x + h ω) - φ x - P2 ω) ∂P| ≤
      2 * C₃ * (|b₀| ^ 3 / (N : ℝ) ^ 3 + |σ₀| ^ 3 * M₃ / Real.sqrt (N : ℝ) ^ 3) := by
    have h0 := integral_mono hrem_int
      ((integrable_const (4 * |a| ^ 3)).add (hξ_int3.const_mul (4 * |s| ^ 3))) h_cu_le
    rw [Pi.add_def, integral_add (integrable_const _) (hξ_int3.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul] at h0
    have h4 : ∫ ω, |h ω| ^ 3 ∂P ≤
        4 * (|b₀| ^ 3 / (N : ℝ) ^ 3 + |σ₀| ^ 3 * M₃ / Real.sqrt (N : ℝ) ^ 3) := by
      rw [show |a| ^ 3 = |b₀| ^ 3 / (N : ℝ) ^ 3 from by
          dsimp [a]; rw [abs_mul, abs_div, abs_one, abs_of_pos hN_pos]; ring,
        show |s| ^ 3 = |σ₀| ^ 3 / Real.sqrt (N : ℝ) ^ 3 from by
          dsimp [s]; rw [abs_mul, abs_div, abs_one, abs_of_pos hsqN_pos]; ring] at h0
      calc ∫ ω, |h ω| ^ 3 ∂P ≤ 4 * (|b₀| ^ 3 / (N : ℝ) ^ 3) +
            4 * (|σ₀| ^ 3 / Real.sqrt (N : ℝ) ^ 3) * ∫ ω, |ξ ω| ^ 3 ∂P := h0
        _ ≤ 4 * (|b₀| ^ 3 / (N : ℝ) ^ 3) + 4 * (|σ₀| ^ 3 / Real.sqrt (N : ℝ) ^ 3) * M₃ := by gcongr
        _ = 4 * (|b₀| ^ 3 / (N : ℝ) ^ 3 + |σ₀| ^ 3 * M₃ / Real.sqrt (N : ℝ) ^ 3) := by ring
    calc |∫ ω, (φ (x + h ω) - φ x - P2 ω) ∂P|
        ≤ ∫ ω, |φ (x + h ω) - φ x - P2 ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, ((1 / 2 : ℝ) * C₃ * |h ω| ^ 3) ∂P :=
          integral_mono (hdiff_int.sub hP2_int).norm (hrem_int.const_mul _) fun ω ↦ by
            rw [show φ (x + h ω) - φ x - P2 ω = φ (x + h ω) - φ x - h ω * deriv φ x -
              (1 / 2 : ℝ) * h ω ^ 2 * deriv (deriv φ) x by dsimp [P2]; ring]
            exact abs_taylor_three_sub_le hφ.1 hC₃ x (h ω)
      _ = (1 / 2 : ℝ) * C₃ * ∫ ω, |h ω| ^ 3 ∂P := integral_const_mul _ _
      _ ≤ (1 / 2 : ℝ) * C₃ *
            (4 * (|b₀| ^ 3 / (N : ℝ) ^ 3 + |σ₀| ^ 3 * M₃ / Real.sqrt (N : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * C₃ * (|b₀| ^ 3 / (N : ℝ) ^ 3 + |σ₀| ^ 3 * M₃ / Real.sqrt (N : ℝ) ^ 3) := by ring
  rw [show (N : ℝ) * ∫ ω, (φ (x + (1 / (N : ℝ)) * b₀ +
        (1 / Real.sqrt (N : ℝ)) * σ₀ * ξ ω) - φ x) ∂P -
      (b₀ * deriv φ x + (1 / 2 : ℝ) * σ₀ ^ 2 * v * deriv (deriv φ) x) =
      (N : ℝ) * ∫ ω, (φ (x + h ω) - φ x - P2 ω) ∂P +
      (1 / (2 * (N : ℝ))) * b₀ ^ 2 * deriv (deriv φ) x from by
    have hadd_eq : (fun ω ↦ φ (x + (1 / (N : ℝ)) * b₀ + (1 / Real.sqrt (N : ℝ)) * σ₀ * ξ ω) - φ x) =
        fun ω ↦ φ (x + h ω) - φ x := funext fun ω ↦ by dsimp [h]; congr 2; ring
    rw [hadd_eq, integral_sub hdiff_int hP2_int, mul_sub, hP2_mean]; ring]
  have hterm1 : |(N : ℝ) * ∫ ω, (φ (x + h ω) - φ x - P2 ω) ∂P| ≤
      2 * C₃ * (|b₀| ^ 3 + |σ₀| ^ 3 * M₃) / Real.sqrt (N : ℝ) := by
    rw [abs_mul, abs_of_pos hN_pos]
    have hdiv1 : (N : ℝ) * (|b₀| ^ 3 / (N : ℝ) ^ 3) ≤ |b₀| ^ 3 / Real.sqrt (N : ℝ) := by
      rw [show (N : ℝ) * (|b₀| ^ 3 / (N : ℝ) ^ 3) = |b₀| ^ 3 / (N : ℝ) ^ 2 from by
        field_simp [hN_pos.ne']]
      exact div_le_div_of_nonneg_left (by positivity) hsqN_pos
        (hsqN_le.trans (le_self_pow₀ (by exact_mod_cast hN) (by norm_num)))
    have hdiv2 : (N : ℝ) * (|σ₀| ^ 3 * M₃ / Real.sqrt (N : ℝ) ^ 3) =
        |σ₀| ^ 3 * M₃ / Real.sqrt (N : ℝ) := by
      rw [show Real.sqrt (N : ℝ) ^ 3 = (N : ℝ) * Real.sqrt (N : ℝ) from by
        calc Real.sqrt (N : ℝ) ^ 3 = Real.sqrt (N : ℝ) ^ 2 * Real.sqrt (N : ℝ) := by ring
          _ = (N : ℝ) * Real.sqrt (N : ℝ) := by rw [Real.sq_sqrt hN_pos.le]]
      field_simp [hN_pos.ne', hsqN_pos.ne']
    calc (N : ℝ) * |∫ ω, (φ (x + h ω) - φ x - P2 ω) ∂P|
        ≤ (N : ℝ) * (2 * C₃ * (|b₀| ^ 3 / (N : ℝ) ^ 3 +
            |σ₀| ^ 3 * M₃ / Real.sqrt (N : ℝ) ^ 3)) := mul_le_mul_of_nonneg_left hrem_bd hN_pos.le
      _ ≤ 2 * C₃ * (|b₀| ^ 3 / Real.sqrt (N : ℝ) + |σ₀| ^ 3 * M₃ / Real.sqrt (N : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_left (add_le_add hdiv1 hdiv2.le)
            (by positivity : (0 : ℝ) ≤ 2 * C₃)]
      _ = 2 * C₃ * (|b₀| ^ 3 + |σ₀| ^ 3 * M₃) / Real.sqrt (N : ℝ) := by ring
  have hterm2 : |(1 / (2 * (N : ℝ))) * b₀ ^ 2 * deriv (deriv φ) x| ≤
      ((1 / 2 : ℝ) * b₀ ^ 2 * C₂) / Real.sqrt (N : ℝ) := by
    rw [abs_mul, abs_mul, abs_div, abs_one,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ)), abs_sq]
    calc 1 / (2 * (N : ℝ)) * b₀ ^ 2 * |deriv (deriv φ) x|
        ≤ 1 / (2 * Real.sqrt (N : ℝ)) * b₀ ^ 2 * C₂ :=
          mul_le_mul (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
            (by linarith)) (sq_nonneg b₀)) (hC₂ x) (abs_nonneg _) (by positivity)
      _ = ((1 / 2 : ℝ) * b₀ ^ 2 * C₂) / Real.sqrt (N : ℝ) := by ring
  linarith [abs_add_le ((N : ℝ) * ∫ ω, (φ (x + h ω) - φ x - P2 ω) ∂P)
    ((1 / (2 * (N : ℝ))) * b₀ ^ 2 * deriv (deriv φ) x), add_div ((1 / 2 : ℝ) * b₀ ^ 2 * C₂)
    (2 * C₃ * (|b₀| ^ 3 + |σ₀| ^ 3 * M₃)) (Real.sqrt (N : ℝ))]

private lemma abs_binaryDrift_le_of_mem_Icc {πPlus πMinus V c : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    |binaryDrift πPlus πMinus V c| ≤ 2 * |V| * (1 + |πPlus|) * (1 + |πMinus|) := by
  have hfreq : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      |p * (1 - p) * (p - πPlus) * (p - πMinus)| ≤ (1 + |πPlus|) * (1 + |πMinus|) := fun p hp ↦ by
    have hp1 : |p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
    have hp2 : |1 - p| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have hp3 : |p - πPlus| ≤ 1 + |πPlus| := by linarith [abs_sub p πPlus]
    have hp4 : |p - πMinus| ≤ 1 + |πMinus| := by linarith [abs_sub p πMinus]
    rw [abs_mul, abs_mul, abs_mul]
    calc |p| * |1 - p| * |p - πPlus| * |p - πMinus|
        ≤ 1 * 1 * (1 + |πPlus|) * (1 + |πMinus|) := by gcongr
      _ = (1 + |πPlus|) * (1 + |πMinus|) := by ring
  rw [binaryDrift_apply, freqDriftPlus_apply, freqDriftMinus_apply]
  have hf1 : |-V * ((1 + c) / 2) * (1 - (1 + c) / 2) * ((1 + c) / 2 - πPlus) *
      ((1 + c) / 2 - πMinus)| ≤ |V| * ((1 + |πPlus|) * (1 + |πMinus|)) := by
    rw [show -V * ((1 + c) / 2) * (1 - (1 + c) / 2) * ((1 + c) / 2 - πPlus) *
        ((1 + c) / 2 - πMinus) = (-V) * (((1 + c) / 2) * (1 - (1 + c) / 2) *
        ((1 + c) / 2 - πPlus) * ((1 + c) / 2 - πMinus)) by ring, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left
      (hfreq _ ⟨by linarith [hc.1], by linarith [hc.2]⟩) (abs_nonneg V)
  have hf2 : |V * ((1 - c) / 2) * (1 - (1 - c) / 2) * ((1 - c) / 2 - πMinus) *
      ((1 - c) / 2 - πPlus)| ≤ |V| * ((1 + |πPlus|) * (1 + |πMinus|)) := by
    rw [show V * ((1 - c) / 2) * (1 - (1 - c) / 2) * ((1 - c) / 2 - πMinus) *
        ((1 - c) / 2 - πPlus) = V * (((1 - c) / 2) * (1 - (1 - c) / 2) *
        ((1 - c) / 2 - πPlus) * ((1 - c) / 2 - πMinus)) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (hfreq _ ⟨by linarith [hc.2], by linarith [hc.1]⟩) (abs_nonneg V)
  rw [abs_neg]
  linarith [abs_sub (-V * ((1 + c) / 2) * (1 - (1 + c) / 2) * ((1 + c) / 2 - πPlus) *
    ((1 + c) / 2 - πMinus))
    (V * ((1 - c) / 2) * (1 - (1 - c) / 2) * ((1 - c) / 2 - πMinus) * ((1 - c) / 2 - πPlus))]

private lemma abs_binaryDiffCoeff_le_one (πPlus πMinus V c : ℝ) :
    |binaryDiffCoeff πPlus πMinus V c| ≤ 1 := by
  rw [binaryDiffCoeff_apply, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
  rw [one_pow, binaryDiffCoeffSq_apply]; linarith [sq_nonneg (binaryCondMean πPlus πMinus V c)]

private lemma discreteGenerator_error_of_Icc (πPlus πMinus V M₃ : ℝ) {φ : ℝ → ℝ}
    (hφ : IsContDiffThreeBounded φ) {C₀ C₂ C₃ : ℝ} (hC₀ : ∀ y, |φ y| ≤ C₀)
    (hC₂ : ∀ y, |deriv (deriv φ) y| ≤ C₂) (hC₃ : ∀ y, |deriv (deriv (deriv φ)) y| ≤ C₃)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → ℝ} (hξ_meas : AEStronglyMeasurable ξ P)
    (hξ_int3 : Integrable (fun ω ↦ |ξ ω| ^ 3) P) (hξ_mean : ∫ ω, ξ ω ∂P = 0)
    (hξ_m3 : ∫ ω, |ξ ω| ^ 3 ∂P ≤ M₃) {N : ℕ} (hN : 1 ≤ N) {c : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    let B₀ : ℝ := 2 * |V| * (1 + |πPlus|) * (1 + |πMinus|)
    let C : ℝ := (1 / 2 : ℝ) * B₀ ^ 2 * C₂ + 2 * C₃ * (B₀ ^ 3 + max M₃ 0)
    |discreteGenerator πPlus πMinus V N P ξ φ c -
      ((-binaryDrift πPlus πMinus V c) * deriv φ c +
        (1 / 2 : ℝ) * binaryDiffCoeff πPlus πMinus V c ^ 2 *
          (∫ ω, ξ ω ^ 2 ∂P) * deriv (deriv φ) c)| ≤ C / Real.sqrt (N : ℝ) := by
  intro B₀ C
  have hC₂_nn : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
  have hC₃_nn : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
  rw [show discreteGenerator πPlus πMinus V N P ξ φ c = (N : ℝ) * ∫ ω,
    (φ (c + (1 / (N : ℝ)) * (-binaryDrift πPlus πMinus V c) +
      (1 / Real.sqrt (N : ℝ)) * binaryDiffCoeff πPlus πMinus V c * ξ ω) - φ c) ∂P from by
    rw [discreteGenerator_apply]; simp_rw [sub_eq_add_neg, mul_neg]]
  have herr := stepDiscreteGenerator_error hξ_meas hξ_int3 hξ_mean
    (hξ_m3.trans (le_max_left M₃ 0)) hφ hC₀ hC₂ hC₃ hN c
    (-binaryDrift πPlus πMinus V c) (binaryDiffCoeff πPlus πMinus V c)
  have hb0 : |-binaryDrift πPlus πMinus V c| ≤ B₀ := by
    rw [abs_neg]; exact abs_binaryDrift_le_of_mem_Icc hc
  have hs0 : |binaryDiffCoeff πPlus πMinus V c| ≤ 1 := abs_binaryDiffCoeff_le_one πPlus πMinus V c
  refine herr.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hb0_sq : (-binaryDrift πPlus πMinus V c) ^ 2 ≤ B₀ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb0 2
  have hb0_cu : |-binaryDrift πPlus πMinus V c| ^ 3 ≤ B₀ ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) hb0 3
  have hprod_le : |binaryDiffCoeff πPlus πMinus V c| ^ 3 * max M₃ 0 ≤ max M₃ 0 :=
    mul_le_of_le_one_left (le_max_right M₃ 0) (pow_le_one₀ (abs_nonneg _) hs0)
  dsimp only [C]; gcongr

private lemma exists_div_sqrt_lt {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 1 ≤ N ∧ C / Real.sqrt (N : ℝ) < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((C / ε) ^ 2)
  refine ⟨max K 1, fun N hN ↦ ⟨(le_max_right K 1).trans hN, ?_⟩⟩
  have hsq_pos : 0 < Real.sqrt (N : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr ((le_max_right K 1).trans hN))
  have hC_lt : C / ε < Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (div_nonneg hC hε.le)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _)
      (hK.trans_le (by exact_mod_cast (le_max_left K 1).trans hN))
  rw [div_lt_iff₀ hsq_pos]
  calc C = (C / ε) * ε := by field_simp [hε.ne']
    _ < Real.sqrt (N : ℝ) * ε := mul_lt_mul_of_pos_right hC_lt hε
    _ = ε * Real.sqrt (N : ℝ) := mul_comm _ _

/-- Quantitative `O(N⁻¹/²)` generator error bound (Theorem 6.1, Eqs. 7.10–7.11) on `[-1, 1]`. -/
theorem thm6_1_generator_bound (πPlus πMinus V M₃ : ℝ) {φ : ℝ → ℝ}
    (hφ : IsContDiffThreeBounded φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {η : Ω → ℝ}, AEStronglyMeasurable η P → Integrable (fun ω ↦ |η ω| ^ 3) P →
      (∫ ω, η ω ∂P = 0) → (∫ ω, η ω ^ 2 ∂P = 1) → (∫ ω, |η ω| ^ 3 ∂P ≤ M₃) →
      ∀ (N : ℕ), 1 ≤ N → ∀ c ∈ Set.Icc (-1 : ℝ) 1,
        |discreteGenerator πPlus πMinus V N P η φ c -
          ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
            (binaryDiffCoeff πPlus πMinus V) φ c| ≤ C / Real.sqrt (N : ℝ) := by
  have ⟨_, ⟨C₀, hC₀⟩, _, ⟨C₂, hC₂⟩, ⟨C₃, hC₃⟩⟩ := hφ
  have hC₂_nn : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
  have hC₃_nn : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
  let B₀ : ℝ := 2 * |V| * (1 + |πPlus|) * (1 + |πMinus|)
  let C : ℝ := (1 / 2 : ℝ) * B₀ ^ 2 * C₂ + 2 * C₃ * (B₀ ^ 3 + max M₃ 0)
  refine ⟨C, by positivity, fun hη_meas hη_int3 hη_mean hη_var hη_m3 N hN c hc ↦ ?_⟩
  have herr := discreteGenerator_error_of_Icc πPlus πMinus V M₃ hφ hC₀ hC₂ hC₃
    hη_meas hη_int3 hη_mean hη_m3 hN hc
  rw [ProbabilityTheory.itoGenerator_apply, Pi.neg_apply]; rw [hη_var, mul_one] at herr
  dsimp only [C, B₀] at herr ⊢; exact herr

/-- Uniform convergence on `[-1, 1]` of the normalized discrete generator `L_ζ^N φ` to the
diffusion generator `L_ζ φ` (Theorem 6.1, Eq. 7.11). -/
theorem thm6_1_generator_convergence (πPlus πMinus V M₃ : ℝ)
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (η : (N : ℕ) → Ω N → ℝ)
    (hη_meas : ∀ N ≥ 1, AEStronglyMeasurable (η N) (P N))
    (hη_int3 : ∀ N ≥ 1, Integrable (fun ω ↦ |η N ω| ^ 3) (P N))
    (hη_mean : ∀ N ≥ 1, ∫ ω, η N ω ∂P N = 0) (hη_var : ∀ N ≥ 1, ∫ ω, η N ω ^ 2 ∂P N = 1)
    (hη_m3 : ∀ N ≥ 1, ∫ ω, |η N ω| ^ 3 ∂P N ≤ M₃) {φ : ℝ → ℝ} (hφ : IsContDiffThreeBounded φ) :
    TendstoUniformlyOn (fun N c ↦ discreteGenerator πPlus πMinus V N (P N) (η N) φ c)
      (ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
        (binaryDiffCoeff πPlus πMinus V) φ)
      atTop (Set.Icc (-1 : ℝ) 1) := by
  obtain ⟨C, hC_nn, hbound⟩ := thm6_1_generator_bound πPlus πMinus V M₃ hφ
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_div_sqrt_lt hC_nn hε
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN c hc ↦ ?_⟩
  obtain ⟨hN1, hlt⟩ := hN₀ N hN; rw [Real.dist_eq, abs_sub_comm]
  exact (hbound (hη_meas N hN1) (hη_int3 N hN1) (hη_mean N hN1) (hη_var N hN1)
    (hη_m3 N hN1) N hN1 c hc).trans_lt hlt

/-- Unstandardized Eq. (7.1)+(7.4) generator limit: when the innovation `Δμ_N` has conditional
variance `σ²(c) = binaryDiffCoeffSq πPlus πMinus V c`, `discreteGenerator` converges on
`[-1, 1]` to `itoGenerator (-binaryDrift πPlus πMinus V)
(fun c ↦ binaryDiffCoeff πPlus πMinus V c ^ 2)` (with `(1 / 2) σ⁴(c)` instead of
`(1 / 2) σ²(c)`). -/
theorem rawDiscreteGenerator_tendsto {πPlus πMinus V : ℝ}
    (hπ : πPlus + πMinus = 1) (hV0 : 0 < V) (hV4 : V ≤ 4)
    (hπMinus : 0 < πMinus) (hπ_lt : πMinus < πPlus)
    (M₃ : ℝ) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    (c : ℝ) (hc : c ∈ Set.Icc (-1 : ℝ) 1) (Δμ : (N : ℕ) → Ω N → ℝ)
    (hΔ_meas : ∀ N ≥ 1, AEStronglyMeasurable (Δμ N) (P N))
    (hΔ_int3 : ∀ N ≥ 1, Integrable (fun ω ↦ |Δμ N ω| ^ 3) (P N))
    (hΔ_mean : ∀ N ≥ 1, ∫ ω, Δμ N ω ∂P N = 0)
    (hΔ_var : ∀ N ≥ 1, ∫ ω, Δμ N ω ^ 2 ∂P N = binaryDiffCoeffSq πPlus πMinus V c)
    (hΔ_m3 : ∀ N ≥ 1, ∫ ω, |Δμ N ω| ^ 3 ∂P N ≤ M₃) {φ : ℝ → ℝ} (hφ : IsContDiffThreeBounded φ) :
    Tendsto (fun N ↦ discreteGenerator πPlus πMinus V N (P N) (Δμ N) φ c) atTop
      (𝓝 (ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
        (fun x ↦ binaryDiffCoeff πPlus πMinus V x ^ 2) φ c)) := by
  have ⟨_, ⟨C₀, hC₀⟩, _, ⟨C₂, hC₂⟩, ⟨C₃, hC₃⟩⟩ := hφ
  have hC₂_nn : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
  have hC₃_nn : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 0)
  let B₀ : ℝ := 2 * |V| * (1 + |πPlus|) * (1 + |πMinus|)
  let C : ℝ := (1 / 2 : ℝ) * B₀ ^ 2 * C₂ + 2 * C₃ * (B₀ ^ 3 + max M₃ 0)
  have hsq := binaryDiffCoeff_sq_eq_of_mem_Icc hπ hV0 hV4 hπMinus hπ_lt hc
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_div_sqrt_lt (by positivity : 0 ≤ C) hε
  refine ⟨N₀, fun N hN ↦ ?_⟩; obtain ⟨hN1, hlt⟩ := hN₀ N hN
  have herr := discreteGenerator_error_of_Icc πPlus πMinus V M₃ hφ hC₀ hC₂ hC₃
    (hΔ_meas N hN1) (hΔ_int3 N hN1) (hΔ_mean N hN1) (hΔ_m3 N hN1) hN1 hc
  rw [hΔ_var N hN1, ← hsq] at herr
  rw [show (-binaryDrift πPlus πMinus V c) * deriv φ c +
      (1 / 2 : ℝ) * binaryDiffCoeff πPlus πMinus V c ^ 2 *
        binaryDiffCoeff πPlus πMinus V c ^ 2 * deriv (deriv φ) c =
      ProbabilityTheory.itoGenerator (-binaryDrift πPlus πMinus V)
        (fun x ↦ binaryDiffCoeff πPlus πMinus V x ^ 2) φ c from by
    rw [ProbabilityTheory.itoGenerator_apply, Pi.neg_apply]; ring] at herr
  rw [Real.dist_eq]; exact herr.trans_lt hlt

end GeneratorConvergence

/-! ### Grid-aligned Dynkin compensated martingale -/

section DiscreteDynkinMartingale

/-- Grid-aligned Dynkin compensated process (Eq. 7.7 with upper limit `gridTime N t = ⌊N t⌋₊ / N`):
`μ_N(t) = φ(ζ_N(t)) - φ(ζ_N(0)) - ∫₀^{⌊Nt⌋₊/N} (L^N φ)(ζ_N(s)) ds`. -/
noncomputable def discreteDynkinProcess {Ω : Type*} (LN : (ℝ → ℝ) → ℝ → ℝ)
    (X : ℕ → Ω → ℝ) (N : ℕ) (φ : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  φ (X (gridStage N t) ω) - φ (X 0 ω) -
    ∫ s in (0 : ℝ)..(gridTime N t), LN φ (X (gridStage N s.toNNReal) ω)

/-- Definitional unfolding of `discreteDynkinProcess`. -/
theorem discreteDynkinProcess_def {Ω : Type*} (LN : (ℝ → ℝ) → ℝ → ℝ)
    (X : ℕ → Ω → ℝ) (N : ℕ) (φ : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    discreteDynkinProcess LN X N φ t ω = φ (X (gridStage N t) ω) - φ (X 0 ω) -
      ∫ s in (0 : ℝ)..(gridTime N t), LN φ (X (gridStage N s.toNNReal) ω) := rfl

/-- Pointwise evaluation of `discreteDynkinProcess`. -/
@[simp, grind =] theorem discreteDynkinProcess_apply {Ω : Type*} (LN : (ℝ → ℝ) → ℝ → ℝ)
    (X : ℕ → Ω → ℝ) (N : ℕ) (φ : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    discreteDynkinProcess LN X N φ t ω = φ (X (gridStage N t) ω) - φ (X 0 ω) -
      ∫ s in (0 : ℝ)..(gridTime N t), LN φ (X (gridStage N s.toNNReal) ω) := rfl

/-- At `t = 0`, `discreteDynkinProcess` vanishes identically. -/
@[grind =] theorem discreteDynkinProcess_zero {Ω : Type*} (LN : (ℝ → ℝ) → ℝ → ℝ)
    (X : ℕ → Ω → ℝ) (N : ℕ) (φ : ℝ → ℝ) (ω : Ω) :
    discreteDynkinProcess LN X N φ 0 ω = 0 := by simp [discreteDynkinProcess_apply]

private lemma intervalIntegrable_and_integral_nat_div {N : ℕ} (hN : 0 < N) (y : ℕ → ℝ) :
    ∀ k : ℕ, IntervalIntegrable (fun s : ℝ ↦ y (gridStage N s.toNNReal)) volume 0
        ((k : ℝ) / (N : ℝ)) ∧
      (∫ s in (0 : ℝ)..((k : ℝ) / (N : ℝ)), y (gridStage N s.toNNReal)) =
        (1 / (N : ℝ)) * ∑ j ∈ Finset.range k, y j
  | 0 => by simp
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := intervalIntegrable_and_integral_nat_div hN y k
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let a : ℝ := (k : ℝ) / (N : ℝ); let b : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
    have ha_nn : 0 ≤ a := by positivity
    have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN_pos.le
    have hne : ∀ᵐ s ∂volume, s ≠ b := ae_iff.mpr (by simp)
    have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc a b → y (gridStage N s.toNNReal) = y k := by
      filter_upwards [hne] with s hsb hs
      rw [Set.uIoc_of_le hab] at hs
      have has : a < s := hs.1; have hsb_lt : s < b := lt_of_le_of_ne hs.2 hsb
      have hfl_ge : (k : ℝ) ≤ (N : ℝ) * s := by
        rw [mul_comm]; exact (div_lt_iff₀ hN_pos).mp has |>.le
      have hfl_lt : (N : ℝ) * s < (k : ℝ) + 1 := by
        have hb' : b = ((k : ℝ) + 1) / (N : ℝ) := by simp [b]
        rw [hb', lt_div_iff₀ hN_pos, mul_comm] at hsb_lt; exact hsb_lt
      rw [show gridStage N s.toNNReal = k from by
        rw [gridStage_apply, Real.coe_toNNReal s (ha_nn.trans has.le)]
        exact Nat.floor_eq_iff (mul_nonneg hN_pos.le (ha_nn.trans has.le)) |>.mpr ⟨hfl_ge, hfl_lt⟩]
    have hae_res : (fun s : ℝ ↦ y (gridStage N s.toNNReal)) =ᵐ[volume.restrict (Set.uIoc a b)]
        fun _ ↦ y k := (ae_restrict_iff' measurableSet_uIoc).mpr hae
    have hstep_int : IntervalIntegrable (fun s : ℝ ↦ y (gridStage N s.toNNReal)) volume a b :=
      (intervalIntegrable_const (c := y k)).congr_ae hae_res.symm
    have hstep_val : (∫ s in a..b, y (gridStage N s.toNNReal)) = (1 / (N : ℝ)) * y k := by
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const, smul_eq_mul,
        show b - a = 1 / (N : ℝ) from by dsimp [a, b]; push_cast; ring]
    refine ⟨ih1.trans hstep_int, ?_⟩
    change (∫ s in (0 : ℝ)..b, y (gridStage N s.toNNReal)) =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.range (k + 1), y j
    change IntervalIntegrable (fun s : ℝ ↦ y (gridStage N s.toNNReal)) volume 0 a at ih1
    change (∫ s in (0 : ℝ)..a, y (gridStage N s.toNNReal)) =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.range k, y j at ih2
    rw [← intervalIntegral.integral_add_adjacent_intervals ih1 hstep_int, ih2, hstep_val,
      Finset.sum_range_succ, mul_add]

private lemma intervalIntegrable_comp_gridStage (y : ℕ → ℝ) (N : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun s : ℝ ↦ y (gridStage N s.toNNReal)) volume a b := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [intervalIntegrable_const]
  · obtain ⟨K, hK⟩ := exists_nat_gt ((N : ℝ) * b)
    have hb_le : b ≤ (K : ℝ) / (N : ℝ) :=
      (le_div_iff₀ (Nat.cast_pos.mpr hN)).mpr (by rw [mul_comm]; exact hK.le)
    exact (intervalIntegrable_and_integral_nat_div hN y K).1.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc_of_le ha (hab.trans hb_le)) (Set.mem_uIcc_of_le (ha.trans hab) hb_le))

/-- Exact Riemann-sum identity for the grid-aligned compensator integral (Eq. 7.7):
`∫₀^{⌊Nt⌋₊/N} (L^N φ)(X_{⌊Ns⌋₊}(ω)) ds = (1 / N) ∑_{j < ⌊Nt⌋₊} (L^N φ)(X_j(ω))`. -/
theorem integral_gridTime_discreteGenerator {Ω : Type*} (LN : (ℝ → ℝ) → ℝ → ℝ)
    (X : ℕ → Ω → ℝ) (N : ℕ) (φ : ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    (∫ s in (0 : ℝ)..(gridTime N t), LN φ (X (gridStage N s.toNNReal) ω)) =
      (1 / (N : ℝ)) * ∑ j ∈ Finset.range (gridStage N t), LN φ (X j ω) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [gridTime_apply]
    exact (intervalIntegrable_and_integral_nat_div hN (fun j ↦ LN φ (X j ω)) (gridStage N t)).2

private lemma martingale_comp_gridStage {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (ℱ : Filtration ℕ mΩ) {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ P) (N : ℕ) :
    Martingale (fun t ω ↦ M (gridStage N t) ω) (gridFiltration ℱ N) P :=
  ⟨stronglyAdapted_comp_gridStage hM.stronglyAdapted N,
    fun _ _ hst ↦ hM.condExp_ae_eq (gridStage_mono N hst)⟩

/-- Normalized discrete generator `L^N φ(c)` for a general one-step Euler–Maruyama chain with
drift `b` and volatility `σ`. -/
noncomputable def stepDiscreteGenerator (b σ : ℝ → ℝ) (N : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (η : Ω → ℝ) (φ : ℝ → ℝ) (c : ℝ) : ℝ :=
  (N : ℝ) * ∫ ω, (φ (c + (1 / (N : ℝ)) * b c + (1 / Real.sqrt (N : ℝ)) * σ c * η ω) - φ c) ∂P

/-- Definitional unfolding of `stepDiscreteGenerator`. -/
theorem stepDiscreteGenerator_def (b σ : ℝ → ℝ) (N : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (η : Ω → ℝ) (φ : ℝ → ℝ) (c : ℝ) : stepDiscreteGenerator b σ N P η φ c =
      (N : ℝ) * ∫ ω, (φ (c + (1 / (N : ℝ)) * b c + (1 / Real.sqrt (N : ℝ)) * σ c * η ω) - φ c) ∂P :=
  rfl

/-- Pointwise evaluation of `stepDiscreteGenerator`. -/
@[simp, grind =] theorem stepDiscreteGenerator_apply (b σ : ℝ → ℝ) (N : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (η : Ω → ℝ) (φ : ℝ → ℝ) (c : ℝ) :
    stepDiscreteGenerator b σ N P η φ c = (N : ℝ) * ∫ ω,
      (φ (c + (1 / (N : ℝ)) * b c + (1 / Real.sqrt (N : ℝ)) * σ c * η ω) - φ c) ∂P := rfl

/-- Grid-aligned Dynkin compensated process of a general continuous-coefficient Euler–Maruyama
chain is an exact `gridFiltration ℱ N`-martingale under `P`. -/
theorem martingale_stepDiscreteDynkinProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    {b σ : ℝ → ℝ} (hb : Continuous b) (hσ : Continuous σ) {N : ℕ} (hN : 1 ≤ N)
    (c₀ : Ω → ℝ) (hc₀ : Measurable[ℱ 0] c₀) (η : ℕ → Ω → ℝ)
    (hη_meas : ∀ j, Measurable[ℱ (j + 1)] (η j))
    (hη_indep : ∀ k, Indep (MeasurableSpace.comap (η k) inferInstance) (ℱ k) P)
    (hη_law : ∀ k, P.map (η k) = P.map (η 0))
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) {C₀ : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ C₀)
    (X : ℕ → Ω → ℝ) (hX0 : ∀ ω, X 0 ω = c₀ ω)
    (hX_succ : ∀ k ω, X (k + 1) ω =
      X k ω + (1 / (N : ℝ)) * b (X k ω) + (1 / Real.sqrt (N : ℝ)) * σ (X k ω) * η k ω) :
    Martingale (discreteDynkinProcess (stepDiscreteGenerator b σ N P (η 0)) X N φ)
      (gridFiltration ℱ N) P := by
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg _).trans (hφ_bdd 0)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let LN := stepDiscreteGenerator b σ N P (η 0)
  let F : ℝ × ℝ → ℝ := fun p ↦
    φ (p.1 + (1 / (N : ℝ)) * b p.1 + (1 / Real.sqrt (N : ℝ)) * σ p.1 * p.2) - φ p.1
  have hF_cont : Continuous F := by dsimp only [F]; fun_prop
  have hF_bdd : ∀ p : ℝ × ℝ, |F p| ≤ 2 * C₀ := fun p ↦ by
    dsimp only [F]; linarith [abs_sub (φ (p.1 + (1 / (N : ℝ)) * b p.1 +
      (1 / Real.sqrt (N : ℝ)) * σ p.1 * p.2)) (φ p.1), hφ_bdd (p.1 + (1 / (N : ℝ)) * b p.1 +
      (1 / Real.sqrt (N : ℝ)) * σ p.1 * p.2), hφ_bdd p.1]
  have hLN_cont : Continuous (LN φ) := by
    change Continuous (fun c : ℝ ↦ (N : ℝ) * ∫ ω, F (c, η 0 ω) ∂P)
    exact continuous_const.mul (MeasureTheory.continuous_of_dominated
      (fun c ↦ ((hF_cont.comp (continuous_const.prodMk continuous_id)).measurable.comp
        ((hη_meas 0).mono (ℱ.le 1) le_rfl)).aestronglyMeasurable) (bound := fun _ ↦ 2 * C₀)
      (fun c ↦ .of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bdd (c, η 0 ω))
      (integrable_const _) (.of_forall fun ω ↦
        hF_cont.comp (continuous_id.prodMk continuous_const)))
  have hinv_LN : ∀ c, |(1 / (N : ℝ)) * LN φ c| ≤ 2 * C₀ := fun c ↦ by
    have hLN_bdd : |LN φ c| ≤ (N : ℝ) * (2 * C₀) := by
      change |(N : ℝ) * ∫ ω, F (c, η 0 ω) ∂P| ≤ (N : ℝ) * (2 * C₀)
      rw [abs_mul, abs_of_pos hN_pos]; refine mul_le_mul_of_nonneg_left ?_ hN_pos.le
      simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := P) (C := 2 * C₀)
        (f := fun ω ↦ F (c, η 0 ω)) (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bdd _)
    rw [abs_mul, abs_div, abs_one, abs_of_pos hN_pos]
    calc (1 / (N : ℝ)) * |LN φ c| ≤ (1 / (N : ℝ)) * ((N : ℝ) * (2 * C₀)) :=
          mul_le_mul_of_nonneg_left hLN_bdd (by positivity)
      _ = 2 * C₀ := by field_simp [hN_pos.ne']
  have hX_meas : ∀ k, Measurable[ℱ k] (X k) := fun k ↦ by
    induction k with
    | zero => rw [show X 0 = c₀ from funext hX0]; exact hc₀
    | succ k ih =>
      have hk := ih.mono (ℱ.mono (Nat.le_succ k)) le_rfl
      rw [show X (k + 1) = fun ω ↦ X k ω + (1 / (N : ℝ)) * b (X k ω) +
          (1 / Real.sqrt (N : ℝ)) * σ (X k ω) * η k ω from funext (hX_succ k)]
      exact ((hk.add (measurable_const.mul (hb.measurable.comp hk))).add
        ((measurable_const.mul (hσ.measurable.comp hk)).mul (hη_meas k)))
  let d : ℕ → Ω → ℝ := fun k ω ↦ φ (X (k + 1) ω) - φ (X k ω) - (1 / (N : ℝ)) * LN φ (X k ω)
  have hd_diff : IsMartingaleDifference d ℱ P := by
    rw [isMartingaleDifference_iff]; refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · have hk1 := (hX_meas k).mono (ℱ.mono (Nat.le_succ k)) le_rfl
      exact ((hφ_cont.measurable.comp (hX_meas (k + 1))).sub (hφ_cont.measurable.comp hk1)).sub
        (measurable_const.mul (hLN_cont.measurable.comp hk1)) |>.stronglyMeasurable
    · have hk1 := (hX_meas k).mono (ℱ.mono (Nat.le_succ k)) le_rfl
      refine Integrable.of_bound ((((hφ_cont.measurable.comp (hX_meas (k + 1))).sub
        (hφ_cont.measurable.comp hk1)).sub (measurable_const.mul
        (hLN_cont.measurable.comp hk1))).mono (ℱ.le (k + 1)) le_rfl).aestronglyMeasurable
        (4 * C₀) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      linarith [abs_sub (φ (X (k + 1) ω)) (φ (X k ω)), hφ_bdd (X (k + 1) ω), hφ_bdd (X k ω),
        abs_sub (φ (X (k + 1) ω) - φ (X k ω)) ((1 / (N : ℝ)) * LN φ (X k ω)), hinv_LN (X k ω)]
    · have hF_eq : (fun ω ↦ φ (X (k + 1) ω) - φ (X k ω)) = fun ω ↦ F (X k ω, η k ω) :=
        funext fun ω ↦ by dsimp [F]; rw [hX_succ k ω]
      have hF_int : Integrable (fun ω ↦ F (X k ω, η k ω)) P :=
        Integrable.of_bound ((hF_cont.measurable.comp (((hX_meas k).mono (ℱ.le k) le_rfl).prodMk
          ((hη_meas k).mono (ℱ.le (k + 1)) le_rfl))).aestronglyMeasurable)
          (2 * C₀) (.of_forall fun _ ↦ by simpa using hF_bdd _)
      have hce1' : P[fun ω ↦ φ (X (k + 1) ω) - φ (X k ω) | ℱ k] =ᵐ[P]
          fun ω ↦ (1 / (N : ℝ)) * LN φ (X k ω) := by
        rw [hF_eq]; refine (TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
          (ℱ.le k) (hX_meas k) ((hη_meas k).mono (ℱ.le (k + 1)) le_rfl)
          (hη_indep k) hF_cont.stronglyMeasurable hF_int).trans (.of_forall fun ω ↦ ?_)
        have hmap1 : (∫ z, F (X k ω, z) ∂(P.map (η k))) = ∫ ω', F (X k ω, η 0 ω') ∂P := by
          rw [hη_law k]; exact integral_map ((hη_meas 0).mono (ℱ.le 1) le_rfl).aemeasurable
            (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        dsimp only; rw [hmap1]
        change ∫ ω', F (X k ω, η 0 ω') ∂P = (1 / (N : ℝ)) * ((N : ℝ) * ∫ ω', F (X k ω, η 0 ω') ∂P)
        field_simp [hN_pos.ne']
      have hLN_sm : StronglyMeasurable[ℱ k] (fun ω ↦ (1 / (N : ℝ)) * LN φ (X k ω)) :=
        (measurable_const.mul (hLN_cont.measurable.comp (hX_meas k))).stronglyMeasurable
      have hLN_int : Integrable (fun ω ↦ (1 / (N : ℝ)) * LN φ (X k ω)) P :=
        Integrable.of_bound (hLN_sm.mono (ℱ.le k)).aestronglyMeasurable (2 * C₀)
          (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hinv_LN (X k ω))
      have hce2 : P[fun ω ↦ (1 / (N : ℝ)) * LN φ (X k ω) | ℱ k] =ᵐ[P]
          fun ω ↦ (1 / (N : ℝ)) * LN φ (X k ω) :=
        .of_forall (congrFun (condExp_of_stronglyMeasurable (ℱ.le k) hLN_sm hLN_int))
      have hsub := condExp_sub hF_int hLN_int (ℱ k); rw [← hF_eq] at hsub
      filter_upwards [hsub, hce1', hce2] with ω hsub_ω h1_ω h2_ω
      have hsub' : P[fun ω' ↦ (φ (X (k + 1) ω') - φ (X k ω')) -
          (1 / (N : ℝ)) * LN φ (X k ω') | ℱ k] ω =
          P[fun ω' ↦ φ (X (k + 1) ω') - φ (X k ω') | ℱ k] ω -
          P[fun ω' ↦ (1 / (N : ℝ)) * LN φ (X k ω') | ℱ k] ω := hsub_ω
      rw [hsub', h1_ω, h2_ω, sub_self, Pi.zero_apply]
  rw [show discreteDynkinProcess (stepDiscreteGenerator b σ N P (η 0)) X N φ =
      fun t ω ↦ martingaleSum d (gridStage N t) ω from funext₂ fun t ω ↦ by
    rw [discreteDynkinProcess_apply, integral_gridTime_discreteGenerator, martingaleSum_def]
    have htele := Finset.sum_range_sub (fun j ↦ φ (X j ω)) (gridStage N t)
    dsimp only [d, LN]; rw [Finset.sum_sub_distrib, htele, ← Finset.mul_sum]]
  exact martingale_comp_gridStage ℱ hd_diff.martingale_martingaleSum N

/-- Grid-aligned Dynkin compensated process of `discreteDiffChain` is an exact
`gridFiltration ℱ N`-martingale under `P` (Theorem 6.1, Eq. 7.9). -/
theorem martingale_discreteDynkinProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    (πPlus πMinus V : ℝ) {N : ℕ} (hN : 1 ≤ N) (c₀ : Ω → ℝ) (hc₀ : Measurable[ℱ 0] c₀)
    (η : ℕ → Ω → ℝ) (hη_meas : ∀ j, Measurable[ℱ (j + 1)] (η j))
    (hη_indep : ∀ k, Indep (MeasurableSpace.comap (η k) inferInstance) (ℱ k) P)
    (hη_law : ∀ k, P.map (η k) = P.map (η 0))
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) {C₀ : ℝ} (hφ_bdd : ∀ x, |φ x| ≤ C₀) :
    let X : ℕ → Ω → ℝ := fun k ω ↦ discreteDiffChain πPlus πMinus V N (fun j ↦ η j ω) (c₀ ω) k
    Martingale (discreteDynkinProcess (discreteGenerator πPlus πMinus V N P (η 0)) X N φ)
      (gridFiltration ℱ N) P := by
  intro X
  rw [show discreteGenerator πPlus πMinus V N P (η 0) = stepDiscreteGenerator
      (-binaryDrift πPlus πMinus V) (binaryDiffCoeff πPlus πMinus V) N P (η 0) from by
    ext ψ c; simp only [discreteGenerator_apply, stepDiscreteGenerator, Pi.neg_apply,
      sub_eq_add_neg, mul_neg]]
  exact martingale_stepDiscreteDynkinProcess ℱ continuous_binaryDrift.neg
    continuous_binaryDiffCoeff hN c₀ hc₀ η hη_meas hη_indep hη_law hφ_cont hφ_bdd X
    (fun ω ↦ discreteDiffChain_zero πPlus πMinus V N (fun j ↦ η j ω) (c₀ ω))
    (fun k ω ↦ by dsimp only [X]; rw [discreteDiffChain_succ]; simp only [Pi.neg_apply]; ring)

private noncomputable def rademacherMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

private instance : IsProbabilityMeasure rademacherMeasure :=
  ⟨by simp [rademacherMeasure, ENNReal.inv_two_add_inv_two]⟩

private lemma integral_rademacherMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂rademacherMeasure = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
  rw [rademacherMeasure, integral_add_measure ((integrable_dirac (by simp)).smul_measure
      (by norm_num)) ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [smul_eq_mul]

private noncomputable def rademacherFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq k := ⨆ j ∈ Set.Iio k, MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω j) inferInstance
  mono' _ _ hkm := biSup_mono fun j (hj : j < _) ↦ lt_of_lt_of_le hj hkm
  le' _ := iSup₂_le fun j _ ↦ (measurable_pi_apply j).comap_le

private lemma rademacherSequence_props :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ rademacherMeasure)
    let η : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
    (∀ j, Measurable[rademacherFiltration (j + 1)] (η j)) ∧
    (∀ k, Indep (MeasurableSpace.comap (η k) inferInstance) (rademacherFiltration k) P) ∧
    (∀ k, P.map (η k) = P.map (η 0)) ∧ (∀ k, ∫ ω, η k ω ∂P = 0) ∧
    (∀ k, ∫ ω, η k ω ^ 2 ∂P = 1) ∧ (∀ k, Integrable (fun ω ↦ η k ω ^ 4) P) ∧
    (∀ k, ∫ ω, η k ω ^ 4 ∂P ≤ 1) := by
  intro P η
  have hpi : iIndepFun η P := iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hint_fn : ∀ (g : ℝ → ℝ) (_ : Measurable g) (k : ℕ), Integrable (fun ω ↦ g (η k ω)) P ∧
      ∫ ω, g (η k ω) ∂P = (1 / 2 : ℝ) * g 1 + (1 / 2 : ℝ) * g (-1) := fun g hg k ↦ by
    have hmap : P.map (η k) = rademacherMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ rademacherMeasure) k
    have hir : Integrable g rademacherMeasure :=
      ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
        ((integrable_dirac (by simp)).smul_measure (by norm_num))
    exact ⟨(integrable_map_measure hg.aestronglyMeasurable
      (measurable_pi_apply k).aemeasurable).mp (hmap ▸ hir),
      by rw [← integral_map (measurable_pi_apply k).aemeasurable hg.aestronglyMeasurable,
        hmap, integral_rademacherMeasure]⟩
  refine ⟨fun j ↦ measurable_iff_comap_le.mpr
      (le_biSup (fun i ↦ MeasurableSpace.comap (η i) inferInstance) (Nat.lt_succ_self j)),
    fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hset := hpi.indepFun_set {k} (Set.Iio k) (Set.disjoint_singleton_left.mpr (lt_irrefl k))
      measurable_pi_apply
    rw [IndepFun_iff_Indep] at hset
    refine indep_of_indep_of_le hset ?_ (iSup₂_le fun j hj ↦ ?_)
    · rw [show η k = (fun f : ({k} : Set ℕ) → ℝ ↦ f ⟨k, rfl⟩) ∘
        (fun ω (i : ({k} : Set ℕ)) ↦ η i ω) from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
    · rw [show (fun ω : ℕ → ℝ ↦ ω j) = (fun f : (Set.Iio k) → ℝ ↦ f ⟨j, hj⟩) ∘
        (fun ω (i : Set.Iio k) ↦ η i ω) from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
  · rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  · rw [show (∫ ω, η k ω ∂P) = ∫ ω, id (η k ω) ∂P from rfl, (hint_fn id measurable_id k).2]
    norm_num
  · rw [(hint_fn (· ^ 2) (measurable_id.pow_const 2) k).2]; norm_num
  · exact (hint_fn (· ^ 4) (measurable_id.pow_const 4) k).1
  · rw [(hint_fn (· ^ 4) (measurable_id.pow_const 4) k).2]; norm_num

/-- Erratum counterexample for Eq. (7.7): using the paper's printed integral upper limit
`N ⌊t / N⌋` instead of `gridTime N t = ⌊N t⌋ / N` fails the martingale property at `N = 2`,
`t = 1 / 2`, `c₀ = 0`, `φ = Real.sin`. -/
theorem not_martingale_paperEq7_7_dynkinProcess :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (η : ℕ → Ω → ℝ),
      (∀ j, Measurable[ℱ (j + 1)] (η j)) ∧
      (∀ k, Indep (MeasurableSpace.comap (η k) inferInstance) (ℱ k) P) ∧
      (∀ k, P.map (η k) = P.map (η 0)) ∧ (∀ k, ∫ ω, η k ω ∂P = 0) ∧
      (∀ k, ∫ ω, η k ω ^ 2 ∂P = 1) ∧
      ¬ Martingale (fun (t : ℝ≥0) (ω : Ω) ↦
        let X : ℕ → Ω → ℝ := fun k ω' ↦
          discreteDiffChain (3 / 4) (1 / 4) 1 2 (fun j ↦ η j ω') 0 k
        Real.sin (X (gridStage 2 t) ω) - Real.sin (X 0 ω) -
          ∫ s in (0 : ℝ)..((2 : ℝ) * Nat.floor ((t : ℝ) / (2 : ℝ))),
            discreteGenerator (3 / 4) (1 / 4) 1 2 P (η 0) Real.sin
              (X (gridStage 2 s.toNNReal) ω)) (gridFiltration ℱ 2) P := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ rademacherMeasure)
  let η : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  obtain ⟨hm, hi, hl, h0, h2, _, _⟩ := rademacherSequence_props
  refine ⟨ℕ → ℝ, inferInstance, P, inferInstance, rademacherFiltration, η, hm, hi, hl, h0, h2,
    fun hmart ↦ ?_⟩
  let t₀ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have heq_int := hmart.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ t₀) MeasurableSet.univ
  rw [NNReal.bot_eq_zero, Measure.restrict_univ] at heq_int
  have hfl0 : Nat.floor ((t₀ : ℝ) / (2 : ℝ)) = 0 :=
    Nat.floor_eq_zero.mpr (by change (1 / 2 : ℝ) / 2 < 1; norm_num)
  have hstage : gridStage 2 t₀ = 1 := by
    rw [gridStage_apply]; change Nat.floor ((2 : ℝ) * (1 / 2 : ℝ)) = 1; norm_num
  let σ₀ : ℝ := (1 / Real.sqrt 2) * binaryDiffCoeff (3 / 4) (1 / 4) 1 0
  let M_paper : ℝ≥0 → (ℕ → ℝ) → ℝ := fun t ω ↦
    let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω' ↦
      discreteDiffChain (3 / 4) (1 / 4) 1 2 (fun j ↦ η j ω') 0 k
    Real.sin (X (gridStage 2 t) ω) - Real.sin (X 0 ω) -
      ∫ s in (0 : ℝ)..((2 : ℝ) * Nat.floor ((t : ℝ) / (2 : ℝ))),
        discreteGenerator (3 / 4) (1 / 4) 1 2 P (η 0) Real.sin
          (X (gridStage 2 s.toNNReal) ω)
  change ∫ ω, M_paper 0 ω ∂P = ∫ ω, M_paper t₀ ω ∂P at heq_int
  rw [show M_paper 0 = 0 from by ext ω; simp [M_paper],
    show M_paper t₀ = fun ω ↦ Real.sin ((1 / 64 : ℝ) + σ₀ * η 0 ω) from by
      ext ω; dsimp only [M_paper]; rw [hfl0, hstage]
      simp only [Nat.cast_zero, mul_zero, intervalIntegral.integral_same, sub_zero,
        discreteDiffChain_zero, Real.sin_zero]
      rw [discreteDiffChain_succ, discreteDiffChain_zero, binaryDrift_eq (by norm_num)]
      dsimp [σ₀]; ring_nf] at heq_int
  have hint_sin : (∫ ω : ℕ → ℝ, Real.sin ((1 / 64 : ℝ) + σ₀ * η 0 ω) ∂P) =
      ∫ x : ℝ, Real.sin ((1 / 64 : ℝ) + σ₀ * x) ∂rademacherMeasure := by
    rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ rademacherMeasure) 0,
      integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
  change (∫ _ : ℕ → ℝ, (0 : ℝ) ∂P) =
    ∫ ω : ℕ → ℝ, Real.sin ((1 / 64 : ℝ) + σ₀ * η 0 ω) ∂P at heq_int
  rw [integral_zero, hint_sin, integral_rademacherMeasure,
    show (1 / 2 : ℝ) * Real.sin ((1 / 64 : ℝ) + σ₀ * 1) +
      (1 / 2 : ℝ) * Real.sin ((1 / 64 : ℝ) + σ₀ * (-1)) = Real.sin (1 / 64) * Real.cos σ₀ by
      rw [mul_one, mul_neg, ← sub_eq_add_neg, Real.sin_add, Real.sin_sub]; ring_nf] at heq_int
  have hσ_abs : |σ₀| < 1 := by
    dsimp only [σ₀]; rw [abs_mul, abs_div, abs_one, abs_of_nonneg (Real.sqrt_nonneg 2)]
    calc (1 / Real.sqrt 2) * |binaryDiffCoeff (3 / 4) (1 / 4) 1 0|
        ≤ (1 / Real.sqrt 2) * 1 :=
          mul_le_mul_of_nonneg_left (abs_binaryDiffCoeff_le_one _ _ _ _) (by positivity)
      _ < 1 := by rw [mul_one, div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
                  exact Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
  linarith [mul_pos (Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1 / 64)
    (by linarith [Real.two_le_pi])) (Real.cos_pos_of_mem_Ioo
    (⟨by linarith [(abs_lt.mp hσ_abs).1, Real.two_le_pi],
      by linarith [(abs_lt.mp hσ_abs).2, Real.two_le_pi]⟩ :
      σ₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))]

end DiscreteDynkinMartingale

end Papers.arxiv_2008_03571
