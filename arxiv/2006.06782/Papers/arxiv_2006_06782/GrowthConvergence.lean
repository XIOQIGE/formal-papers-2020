/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Lin Chen, Sen Na, Mladen Kolar,
   "Convergence Analysis of Accelerated Stochastic Gradient Descent Under the Growth Condition",
   arXiv:2006.06782, https://arxiv.org/abs/2006.06782, DOI:
   https://doi.org/10.1287/moor.2021.0293. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_06782.LeastSquares
public import Papers.arxiv_2006_06782.Recurrence
public import Papers.arxiv_2006_06782.Robustness

import Papers.arxiv_2006_06782.ConvexConjugate
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Robust Convergence Under the Growth Condition and Ergodic Suboptimality Bridges

Shared stochastic convergence bridges connecting the stochastic robustness recursion
(`HasRobustConvergence`), the multiplicative-plus-additive gradient noise growth condition
(`SatisfiesGrowthCondition` and `SatisfiesAdaptedGrowthCondition`), geometric neighborhood
contraction, and weighted iterate averaging (`weightedIterateAvg`):

1. **Adapted growth condition and independent random-field Tonelli bridge**:
   `SatisfiesAdaptedGrowthCondition`, shift invariance, and
   `satisfiesAdaptedGrowthCondition_of_indep` lifting pointwise `SatisfiesGrowthCondition` to
   adapted stochastic trajectories under independent step noise.
2. **Convergence under the growth condition**:
   `HasRobustConvergence.energy_step_le_of_adaptedGrowth`,
   `HasRobustConvergence.energy_contraction_of_adaptedGrowth`, and
   `HasRobustConvergence.energy_le_neighborhood_of_const_rate`.
3. **Weighted iterate averaging and ergodic Jensen / Polyak–Łojasiewicz bridges**:
   `weightedIterateAvg`, `subopt_weightedIterateAvg_le`,
   `integral_subopt_weightedIterateAvg_le`, and `integral_subopt_weightedIterateAvg_le_grad_sq`.

## Main declarations

- **Adapted growth condition**: `SatisfiesAdaptedGrowthCondition`,
  `satisfiesAdaptedGrowthCondition_def`, `satisfiesAdaptedGrowthCondition_iff`,
  `SatisfiesAdaptedGrowthCondition.shift`, `satisfiesAdaptedGrowthCondition_of_indep`.
- **Growth-condition contraction**: `HasRobustConvergence.energy_step_le_of_adaptedGrowth`,
  `HasRobustConvergence.energy_contraction_of_adaptedGrowth`,
  `HasRobustConvergence.energy_le_neighborhood_of_const_rate`.
- **Weighted iterate averaging**: `weightedIterateAvg`, `weightedIterateAvg_def`,
  `weightedIterateAvg_apply`, `subopt_weightedIterateAvg_le`,
  `integral_subopt_weightedIterateAvg_le`, `integral_subopt_weightedIterateAvg_le_grad_sq`.

## Source correspondence

Read against `main.tex` (arXiv:2006.06782v4):
- Section 1 (`Definition 1.1`, eq. (1.3)) and Section 2–4 stochastic growth contraction:
  `SatisfiesAdaptedGrowthCondition`, `satisfiesAdaptedGrowthCondition_of_indep`,
  `HasRobustConvergence.energy_step_le_of_adaptedGrowth`,
  `HasRobustConvergence.energy_contraction_of_adaptedGrowth`.
- Section 5 (`Proposition 5.1`, `Theorem 5.1`, `Theorem 5.2`) neighborhood bound and ergodic
  Jensen / PL inequalities:
  `HasRobustConvergence.energy_le_neighborhood_of_const_rate`, `weightedIterateAvg`,
  `subopt_weightedIterateAvg_le`, `integral_subopt_weightedIterateAvg_le`,
  `integral_subopt_weightedIterateAvg_le_grad_sq`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2006_06782

/-! ### Section 1: Adapted Growth Condition and Independent Random-Field Bridge -/

section AdaptedGrowthCondition

/-- Adapted multiplicative-plus-additive gradient noise growth condition along a query trajectory
`ζ : ℕ → Ω → E`: at every step `k`, `s ↦ ‖ε k (ζ k s) s‖ ^ 2` is `μ`-integrable and satisfies
`∫ s, ‖ε k (ζ k s) s‖ ^ 2 ∂μ ≤ δ * ∫ s, ‖g (ζ k s)‖ ^ 2 ∂μ + σ_sq`. -/
def SatisfiesAdaptedGrowthCondition {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (μ : Measure Ω) (g : E → E) (ζ : ℕ → Ω → E) (ε : ℕ → E → Ω → E) (δ σ_sq : ℝ) : Prop :=
  ∀ k : ℕ, Integrable (fun s ↦ ‖ε k (ζ k s) s‖ ^ 2) μ ∧
    ∫ s, ‖ε k (ζ k s) s‖ ^ 2 ∂μ ≤ δ * ∫ s, ‖g (ζ k s)‖ ^ 2 ∂μ + σ_sq

theorem satisfiesAdaptedGrowthCondition_def {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] (μ : Measure Ω) (g : E → E) (ζ : ℕ → Ω → E)
    (ε : ℕ → E → Ω → E) (δ σ_sq : ℝ) :
    SatisfiesAdaptedGrowthCondition μ g ζ ε δ σ_sq =
      ∀ k : ℕ, Integrable (fun s ↦ ‖ε k (ζ k s) s‖ ^ 2) μ ∧
        ∫ s, ‖ε k (ζ k s) s‖ ^ 2 ∂μ ≤ δ * ∫ s, ‖g (ζ k s)‖ ^ 2 ∂μ + σ_sq := by rfl

@[simp, grind =]
theorem satisfiesAdaptedGrowthCondition_iff {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} {g : E → E} {ζ : ℕ → Ω → E}
    {ε : ℕ → E → Ω → E} {δ σ_sq : ℝ} :
    SatisfiesAdaptedGrowthCondition μ g ζ ε δ σ_sq ↔
      ∀ k : ℕ, Integrable (fun s ↦ ‖ε k (ζ k s) s‖ ^ 2) μ ∧
        ∫ s, ‖ε k (ζ k s) s‖ ^ 2 ∂μ ≤ δ * ∫ s, ‖g (ζ k s)‖ ^ 2 ∂μ + σ_sq := by rfl

/-- Time-shift invariance of `SatisfiesAdaptedGrowthCondition`. -/
theorem SatisfiesAdaptedGrowthCondition.shift {Ω E : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup E] {μ : Measure Ω} {g : E → E} {ζ : ℕ → Ω → E}
    {ε : ℕ → E → Ω → E} {δ σ_sq : ℝ}
    (h : SatisfiesAdaptedGrowthCondition μ g ζ ε δ σ_sq) (d : ℕ) :
    SatisfiesAdaptedGrowthCondition μ g (fun k ↦ ζ (k + d)) (fun k ↦ ε (k + d)) δ σ_sq :=
  fun k ↦ h (k + d)

/-- Independent random-field Tonelli bridge: if `ζ` is `𝒢`-adapted on a probability space `(Ω, μ)`,
each `ξ k : Ω → α` is measurable and independent of `𝒢 k`, each `e k : E → α → E` is jointly
strongly measurable with `MemLp (fun s ↦ e k (ζ k s) (ξ k s)) 2 μ` and satisfies
`SatisfiesGrowthCondition (μ.map (ξ k)) g (e k) δ σ_sq`, and `g` is continuous with
`Integrable (fun s ↦ ‖g (ζ k s)‖ ^ 2) μ`, then `fun k x s ↦ e k x (ξ k s)` satisfies
`SatisfiesAdaptedGrowthCondition μ g ζ · δ σ_sq`. -/
theorem satisfiesAdaptedGrowthCondition_of_indep {Ω α E : Type*} [m0 : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [mα : MeasurableSpace α]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {𝒢 : Filtration ℕ m0} {g : E → E} {ζ : ℕ → Ω → E} {ξ : ℕ → Ω → α}
    {e : ℕ → E → α → E} {δ σ_sq : ℝ} (hg_cont : Continuous g)
    (hζ : ∀ k, StronglyMeasurable[𝒢 k] (ζ k)) (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_indep : ∀ k, Indep (𝒢 k) (MeasurableSpace.comap (ξ k) mα) μ)
    (he_meas : ∀ k, StronglyMeasurable (Function.uncurry (e k)))
    (he_memLp : ∀ k, MemLp (fun s ↦ e k (ζ k s) (ξ k s)) 2 μ)
    (hg_int : ∀ k, Integrable (fun s ↦ ‖g (ζ k s)‖ ^ 2) μ)
    (hgc : ∀ k, SatisfiesGrowthCondition (μ.map (ξ k)) g (e k) δ σ_sq) :
    SatisfiesAdaptedGrowthCondition μ g ζ (fun k x s ↦ e k x (ξ k s)) δ σ_sq := fun k ↦ by
  have hint_sq : Integrable (fun s ↦ ‖e k (ζ k s) (ξ k s)‖ ^ 2) μ :=
    (he_memLp k).integrable_norm_pow two_ne_zero
  refine ⟨hint_sq, ?_⟩
  have hζ0 : Measurable (ζ k) := (hζ k).measurable.mono (𝒢.le k) le_rfl
  have hind : ζ k ⟂ᵢ[μ] ξ k := indep_of_indep_of_le_left (hξ_indep k) (hζ k).measurable.comap_le
  have hprod_map : μ.map (fun s ↦ (ζ k s, ξ k s)) = (μ.map (ζ k)).prod (μ.map (ξ k)) :=
    hind.map_prod_eq_prod_map_map hζ0.aemeasurable (hξ_meas k).aemeasurable
  let F : E × α → ℝ := fun p ↦ ‖e k p.1 p.2‖ ^ 2
  have hF_meas : StronglyMeasurable F := ((he_meas k).norm).pow 2
  have hF_int_prod : Integrable F ((μ.map (ζ k)).prod (μ.map (ξ k))) := hprod_map ▸
    (integrable_map_measure hF_meas.aestronglyMeasurable
      (hζ0.prodMk (hξ_meas k)).aemeasurable).2 hint_sq
  have : IsProbabilityMeasure (μ.map (ζ k)) :=
    (Measure.isProbabilityMeasure_map_iff hζ0.aemeasurable).mpr inferInstance
  have : IsFiniteMeasure (μ.map (ξ k)) := Measure.isFiniteMeasure_map μ (ξ k)
  have hG_meas : AEStronglyMeasurable (fun x : E ↦ ‖g x‖ ^ 2) (μ.map (ζ k)) :=
    ((hg_cont.norm).pow 2).aestronglyMeasurable
  have hG_int_map : Integrable (fun x : E ↦ ‖g x‖ ^ 2) (μ.map (ζ k)) :=
    (integrable_map_measure hG_meas hζ0.aemeasurable).2 (hg_int k)
  have hlhs : ∫ s, ‖e k (ζ k s) (ξ k s)‖ ^ 2 ∂μ =
      ∫ x, (∫ a, F (x, a) ∂(μ.map (ξ k))) ∂(μ.map (ζ k)) := by
    change ∫ s, F (ζ k s, ξ k s) ∂μ = _
    rw [← integral_map (hζ0.prodMk (hξ_meas k)).aemeasurable hF_meas.aestronglyMeasurable,
      hprod_map, integral_prod F hF_int_prod]
  have hmono : ∫ x, (∫ a, F (x, a) ∂(μ.map (ξ k))) ∂(μ.map (ζ k)) ≤
      ∫ x, (δ * ‖g x‖ ^ 2 + σ_sq) ∂(μ.map (ζ k)) :=
    integral_mono hF_int_prod.integral_prod_left ((hG_int_map.const_mul δ).add (integrable_const _))
      fun x ↦ (hgc k).2 x
  have hrhs : ∫ x, (δ * ‖g x‖ ^ 2 + σ_sq) ∂(μ.map (ζ k)) =
      δ * ∫ s, ‖g (ζ k s)‖ ^ 2 ∂μ + σ_sq := by
    rw [integral_add (hG_int_map.const_mul δ) (integrable_const σ_sq), integral_const_mul,
      integral_map hζ0.aemeasurable hG_meas, integral_const, probReal_univ, one_smul]
  linarith

end AdaptedGrowthCondition

/-! ### Section 2: Convergence Under the Growth Condition -/

section GrowthContraction

variable {Ω E : Type*} [m0 : MeasurableSpace Ω] [SeminormedAddCommGroup E]

/-- One-step expected Lyapunov bound combining `HasRobustConvergence` and
`SatisfiesAdaptedGrowthCondition` at step `k`. -/
theorem HasRobustConvergence.energy_step_le_of_adaptedGrowth
    {μ : Measure Ω} {𝒢 : Filtration ℕ m0} {g : E → E} {ζ : ℕ → Ω → E}
    {ε : ℕ → E → Ω → E} {ℰ : ℕ → Ω → ℝ} {r m_margin n_noise : ℕ → ℝ} {δ σ_sq : ℝ}
    (hrob : HasRobustConvergence μ 𝒢 g ζ ε ℰ r m_margin n_noise)
    (hgc : SatisfiesAdaptedGrowthCondition μ g ζ ε δ σ_sq) (k : ℕ) :
    ∫ s, ℰ (k + 1) s ∂μ ≤ (1 - r k) * ∫ s, ℰ k s ∂μ -
      (m_margin k - δ * n_noise k) * ∫ s, ‖g (ζ k s)‖ ^ 2 ∂μ + n_noise k * σ_sq :=
  hrob.energy_step_le_of_growth k (hgc k).2

/-- **Section 3 convergence theorem under the growth condition (`main.tex` lines 512–520):**
if an algorithm satisfies `HasRobustConvergence` with `(r, m_margin, n_noise)`, the oracle error
satisfies `SatisfiesAdaptedGrowthCondition` with `(δ, σ_sq)`, and `δ * n_noise k - m_margin k ≤ 0`,
then `∫ s, ℰ (k + 1) s ∂μ ≤ (1 - r k) * ∫ s, ℰ k s ∂μ + n_noise k * σ_sq`. -/
theorem HasRobustConvergence.energy_contraction_of_adaptedGrowth
    {μ : Measure Ω} {𝒢 : Filtration ℕ m0} {g : E → E} {ζ : ℕ → Ω → E}
    {ε : ℕ → E → Ω → E} {ℰ : ℕ → Ω → ℝ} {r m_margin n_noise : ℕ → ℝ} {δ σ_sq : ℝ}
    (hrob : HasRobustConvergence μ 𝒢 g ζ ε ℰ r m_margin n_noise)
    (hgc : SatisfiesAdaptedGrowthCondition μ g ζ ε δ σ_sq) {k : ℕ}
    (hmargin : δ * n_noise k - m_margin k ≤ 0) :
    ∫ s, ℰ (k + 1) s ∂μ ≤ (1 - r k) * ∫ s, ℰ k s ∂μ + n_noise k * σ_sq := by
  have hstep := hrob.energy_step_le_of_adaptedGrowth hgc k
  have hg_nn : 0 ≤ ∫ s, ‖g (ζ k s)‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hdrop : 0 ≤ (m_margin k - δ * n_noise k) * ∫ s, ‖g (ζ k s)‖ ^ 2 ∂μ :=
    mul_nonneg (by linarith) hg_nn
  linarith

/-- Constant-rate multi-step geometric and exponential neighborhood bounds (`main.tex` lines
596–609): under `HasRobustConvergence` with constant `(r, m_margin, n_noise)`,
`SatisfiesAdaptedGrowthCondition` with `0 ≤ σ_sq`, and `δ * n_noise - m_margin ≤ 0`, every horizon
`k : ℕ` satisfies both power-rate and exponential-rate neighborhood contraction. -/
theorem HasRobustConvergence.energy_le_neighborhood_of_const_rate
    {μ : Measure Ω} {𝒢 : Filtration ℕ m0} {g : E → E} {ζ : ℕ → Ω → E}
    {ε : ℕ → E → Ω → E} {ℰ : ℕ → Ω → ℝ} {r m_margin n_noise δ σ_sq : ℝ}
    (hrob : HasRobustConvergence μ 𝒢 g ζ ε ℰ
      (fun _ ↦ r) (fun _ ↦ m_margin) (fun _ ↦ n_noise))
    (hgc : SatisfiesAdaptedGrowthCondition μ g ζ ε δ σ_sq) (hσ : 0 ≤ σ_sq)
    (hmargin : δ * n_noise - m_margin ≤ 0) (k : ℕ) :
    ∫ s, ℰ k s ∂μ ≤ (1 - r) ^ k * ∫ s, ℰ 0 s ∂μ + n_noise * σ_sq / r ∧
      ∫ s, ℰ k s ∂μ ≤ Real.exp (-r * (k : ℝ)) * ∫ s, ℰ 0 s ∂μ + n_noise * σ_sq / r := by
  have hr0 : 0 < r := hrob.rate_pos 0
  have hr1 : r ≤ 1 := (hrob.rate_lt_one 0).le
  have hn : 0 ≤ n_noise := (hrob.noise_pos 0).le
  have he0 : 0 ≤ ∫ s, ℰ 0 s ∂μ := hrob.integral_energy_nonneg 0
  let e : ℕ → ℝ := fun j ↦ ∫ s, ℰ j s ∂μ
  let sq : ℕ → ℝ := fun j ↦ ∫ s, ‖g (ζ j s)‖ ^ 2 ∂μ
  have hs : ∀ j < k, 0 ≤ sq j := fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hstep : ∀ j < k, e (j + 1) ≤ (1 - r) * e j + (δ * n_noise - m_margin) * sq j +
      n_noise * σ_sq := fun j _ ↦ by
    have h := hrob.energy_step_le_of_adaptedGrowth hgc j
    dsimp only [e, sq]; linarith
  exact ⟨rec_neighborhood_bound_zero hr0 hr1 hn hσ (by linarith) hs hstep,
    rec_neighborhood_bound_zero_exp hr0 hr1 hn hσ (by linarith) he0 hs hstep⟩

end GrowthContraction

/-! ### Section 3: Weighted Iterate Averaging and Ergodic Suboptimality Bridges -/

section WeightedAveraging

/-- Normalized weighted iterate average
`x̄_K = (∑ k ∈ Finset.Icc 1 K, w k)⁻¹ • ∑ k ∈ Finset.Icc 1 K, w k • z k`. -/
def weightedIterateAvg {E : Type*} [AddCommGroup E] [Module ℝ E] (w : ℕ → ℝ) (z : ℕ → E)
    (K : ℕ) : E :=
  (∑ k ∈ Finset.Icc 1 K, w k)⁻¹ • ∑ k ∈ Finset.Icc 1 K, w k • z k

theorem weightedIterateAvg_def {E : Type*} [AddCommGroup E] [Module ℝ E] (w : ℕ → ℝ)
    (z : ℕ → E) (K : ℕ) :
    weightedIterateAvg w z K =
      (∑ k ∈ Finset.Icc 1 K, w k)⁻¹ • ∑ k ∈ Finset.Icc 1 K, w k • z k := by rfl

@[simp, grind =]
theorem weightedIterateAvg_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (w : ℕ → ℝ)
    (z : ℕ → E) (K : ℕ) :
    weightedIterateAvg w z K =
      (∑ k ∈ Finset.Icc 1 K, w k)⁻¹ • ∑ k ∈ Finset.Icc 1 K, w k • z k := by rfl

/-- Pointwise Jensen suboptimality bound for `weightedIterateAvg` on any convex function `f`:
when `w k ≥ 0` on `1 ≤ k ≤ K` and `0 < ∑ k ∈ Finset.Icc 1 K, w k`, `f (weightedIterateAvg w z K) -
f x_star` is bounded by `(∑ k ∈ Icc 1 K, w k)⁻¹ * ∑ k ∈ Icc 1 K, w k * (f (z k) - f x_star)`. -/
theorem subopt_weightedIterateAvg_le {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (x_star : E) {w : ℕ → ℝ} (z : ℕ → E) {K : ℕ}
    (hw : ∀ k ∈ Finset.Icc 1 K, 0 ≤ w k) (hW : 0 < ∑ k ∈ Finset.Icc 1 K, w k) :
    f (weightedIterateAvg w z K) - f x_star ≤
      (∑ k ∈ Finset.Icc 1 K, w k)⁻¹ * ∑ k ∈ Finset.Icc 1 K, w k * (f (z k) - f x_star) := by
  set W := ∑ k ∈ Finset.Icc 1 K, w k
  have hweights_nn : ∀ k ∈ Finset.Icc 1 K, 0 ≤ W⁻¹ * w k :=
    fun k hk ↦ mul_nonneg (inv_nonneg.mpr hW.le) (hw k hk)
  have hweights_sum : ∑ k ∈ Finset.Icc 1 K, W⁻¹ * w k = 1 := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hW.ne']
  have havg_eq : weightedIterateAvg w z K = ∑ k ∈ Finset.Icc 1 K, (W⁻¹ * w k) • z k := by
    rw [weightedIterateAvg_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (mul_smul W⁻¹ (w k) (z k)).symm
  have hjensen := hf_conv.map_sum_le hweights_nn hweights_sum fun k _ ↦ mem_univ (z k)
  simp only [smul_eq_mul] at hjensen
  have hrhs : (∑ k ∈ Finset.Icc 1 K, W⁻¹ * w k * f (z k)) - f x_star =
      W⁻¹ * ∑ k ∈ Finset.Icc 1 K, w k * (f (z k) - f x_star) := by
    have hfx : f x_star = ∑ k ∈ Finset.Icc 1 K, (W⁻¹ * w k) * f x_star := by
      rw [← Finset.sum_mul, hweights_sum, one_mul]
    conv_lhs => arg 2; rw [hfx]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [havg_eq]
  linarith [hjensen]

section StochasticAveraging
variable {Ω E : Type*} [m0 : MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma integral_finset_sum_real (μ : Measure Ω) (J : Finset ℕ) (h : ℕ → Ω → ℝ)
    (hh : ∀ j ∈ J, Integrable (h j) μ) :
    (∫ s, (∑ j ∈ J, h j s) ∂μ) = ∑ j ∈ J, ∫ s, h j s ∂μ := by
  classical
  revert hh
  refine Finset.induction_on J (fun _ ↦ by simp) fun j t hjt ih hh ↦ ?_
  have hj : Integrable (h j) μ := hh j (Finset.mem_insert_self j t)
  have ht : Integrable (fun s ↦ ∑ i ∈ t, h i s) μ :=
    integrable_finsetSum t fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)
  simp_rw [Finset.sum_insert hjt]
  rw [integral_add hj ht, ih fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)]

private lemma integrable_obj_sub_of_memLp {μ : Measure Ω} [IsFiniteMeasure μ]
    {L : ℝ} {f : E → ℝ} {g : E → E} (hf_conv : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {u : Ω → E} (hu_meas : StronglyMeasurable u)
    (hu_mem : MemLp u 2 μ) (x_star : E) :
    Integrable (fun s ↦ f (u s) - f x_star) μ := by
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun v ↦ (hsmooth.hasFDerivAt v).continuousAt
  have hdom : Integrable (fun s ↦ ‖g x_star‖ * ‖u s - x_star‖ + (L / 2) * ‖u s - x_star‖ ^ 2) μ :=
    (((hu_mem.sub (memLp_const x_star)).integrable one_le_two).norm.const_mul ‖g x_star‖).add
      (((hu_mem.sub (memLp_const x_star)).integrable_norm_pow two_ne_zero).const_mul (L / 2))
  refine hdom.mono' ((hf_cont.comp_stronglyMeasurable hu_meas).sub
    stronglyMeasurable_const).aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
  have hlow := hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x_star) (u s)
  have hupp := hsmooth.apply_le_add_inner_add_div_norm_sq x_star (u s)
  have hcs1 : -⟪g x_star, u s - x_star⟫_ℝ ≤ ‖g x_star‖ * ‖u s - x_star‖ := by
    rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans (by rw [norm_neg])
  have hcs2 : ⟪g x_star, u s - x_star⟫_ℝ ≤ ‖g x_star‖ * ‖u s - x_star‖ :=
    real_inner_le_norm _ _
  have hnn : 0 ≤ (L / 2) * ‖u s - x_star‖ ^ 2 :=
    mul_nonneg (div_nonneg hsmooth.nonneg zero_le_two) (sq_nonneg _)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Expected ergodic Jensen suboptimality inequality for `weightedIterateAvg` on a finite measure
space: for convex `L`-smooth `f` and `L²(μ)` iterates `z k`, `s ↦ f (x̄_K s) - f x_star` is
`μ`-integrable and bounded by the normalized weighted sum of expected iterate suboptimalities. -/
theorem integral_subopt_weightedIterateAvg_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {L : ℝ} {f : E → ℝ} {g : E → E} (hf_conv : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (x_star : E) {w : ℕ → ℝ} {z : ℕ → Ω → E}
    {K : ℕ} (hw : ∀ k ∈ Finset.Icc 1 K, 0 ≤ w k) (hW : 0 < ∑ k ∈ Finset.Icc 1 K, w k)
    (hz_meas : ∀ k ∈ Finset.Icc 1 K, StronglyMeasurable (z k))
    (hz_mem : ∀ k ∈ Finset.Icc 1 K, MemLp (z k) 2 μ) :
    MemLp (fun s ↦ weightedIterateAvg w (fun k ↦ z k s) K) 2 μ ∧
      Integrable (fun s ↦ f (weightedIterateAvg w (fun k ↦ z k s) K) - f x_star) μ ∧
      ∫ s, (f (weightedIterateAvg w (fun k ↦ z k s) K) - f x_star) ∂μ ≤
        (∑ k ∈ Finset.Icc 1 K, w k)⁻¹ *
          ∑ k ∈ Finset.Icc 1 K, w k * ∫ s, (f (z k s) - f x_star) ∂μ := by
  let xBar : Ω → E := fun s ↦ weightedIterateAvg w (fun k ↦ z k s) K
  have hxBar_meas : StronglyMeasurable xBar := by
    simp only [xBar, weightedIterateAvg_def]
    exact (Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ (hz_meas k hk).const_smul _).const_smul _
  have hxBar_mem : MemLp xBar 2 μ := by
    simp only [xBar, weightedIterateAvg_def]
    exact (memLp_finsetSum _ fun k hk ↦ (hz_mem k hk).const_smul _).const_smul _
  have hxBar_int : Integrable (fun s ↦ f (xBar s) - f x_star) μ :=
    integrable_obj_sub_of_memLp hf_conv hsmooth hxBar_meas hxBar_mem x_star
  have hterm_int : ∀ k ∈ Finset.Icc 1 K, Integrable (fun s ↦ f (z k s) - f x_star) μ :=
    fun k hk ↦ integrable_obj_sub_of_memLp hf_conv hsmooth (hz_meas k hk) (hz_mem k hk) x_star
  have hrhs_int : Integrable
      (fun s ↦ (∑ k ∈ Finset.Icc 1 K, w k)⁻¹ *
        ∑ k ∈ Finset.Icc 1 K, w k * (f (z k s) - f x_star)) μ :=
    (integrable_finsetSum _ fun k hk ↦ (hterm_int k hk).const_mul (w k)).const_mul _
  have hmono := integral_mono hxBar_int hrhs_int fun s ↦
    subopt_weightedIterateAvg_le hf_conv x_star (fun k ↦ z k s) hw hW
  have hrhs_eq : ∫ s, ((∑ k ∈ Finset.Icc 1 K, w k)⁻¹ *
        ∑ k ∈ Finset.Icc 1 K, w k * (f (z k s) - f x_star)) ∂μ =
      (∑ k ∈ Finset.Icc 1 K, w k)⁻¹ *
        ∑ k ∈ Finset.Icc 1 K, w k * ∫ s, (f (z k s) - f x_star) ∂μ := by
    rw [integral_const_mul, integral_finset_sum_real μ _ _ fun k hk ↦ (hterm_int k hk).const_mul _]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul (w k) _
  exact ⟨hxBar_mem, hxBar_int, hmono.trans_eq hrhs_eq⟩

/-- Expected ergodic Jensen + Polyak–Łojasiewicz inequality: for `m`-strongly convex (`0 < m`)
and `L`-smooth `f` with stationary point `g x_star = 0`, expected suboptimality of `x̄_K` is
bounded by `(2 * m * W_K)⁻¹ * ∑ k ∈ Finset.Icc 1 K, w k * ∫ s, ‖g (z k s)‖ ^ 2 ∂μ`. -/
theorem integral_subopt_weightedIterateAvg_le_grad_sq {μ : Measure Ω} [IsFiniteMeasure μ]
    {m L : ℝ} {f : E → ℝ} {g : E → E} (hm : 0 < m) (hf : StrongConvexOn Set.univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {x_star : E} (hstat : g x_star = 0) {w : ℕ → ℝ}
    {z : ℕ → Ω → E} {K : ℕ} (hw : ∀ k ∈ Finset.Icc 1 K, 0 ≤ w k)
    (hW : 0 < ∑ k ∈ Finset.Icc 1 K, w k)
    (hz_meas : ∀ k ∈ Finset.Icc 1 K, StronglyMeasurable (z k))
    (hz_mem : ∀ k ∈ Finset.Icc 1 K, MemLp (z k) 2 μ) :
    Integrable (fun s ↦ f (weightedIterateAvg w (fun k ↦ z k s) K) - f x_star) μ ∧
      ∫ s, (f (weightedIterateAvg w (fun k ↦ z k s) K) - f x_star) ∂μ ≤
        (2 * m * ∑ k ∈ Finset.Icc 1 K, w k)⁻¹ *
          ∑ k ∈ Finset.Icc 1 K, w k * ∫ s, ‖g (z k s)‖ ^ 2 ∂μ := by
  have hf_conv : ConvexOn ℝ Set.univ f := strongConvexOn_convexOn hf hm.le
  obtain ⟨-, hxBar_int, hjensen⟩ :=
    integral_subopt_weightedIterateAvg_le hf_conv hsmooth x_star hw hW hz_meas hz_mem
  refine ⟨hxBar_int, hjensen.trans ?_⟩
  have hsum_le : ∑ k ∈ Finset.Icc 1 K, w k * ∫ s, (f (z k s) - f x_star) ∂μ ≤
      ∑ k ∈ Finset.Icc 1 K, w k * ((2 * m)⁻¹ * ∫ s, ‖g (z k s)‖ ^ 2 ∂μ) := by
    refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (hw k hk)
    have hf_int : Integrable (fun s ↦ f (z k s) - f x_star) μ :=
      integrable_obj_sub_of_memLp hf_conv hsmooth (hz_meas k hk) (hz_mem k hk) x_star
    have hg_meas : StronglyMeasurable (fun s ↦ g (z k s)) :=
      hsmooth.continuous_grad.comp_stronglyMeasurable (hz_meas k hk)
    have hgsub_mem : MemLp (fun s ↦ g (z k s) - g 0) 2 μ :=
      (hz_mem k hk).of_le_mul (c := L) (hg_meas.sub stronglyMeasurable_const).aestronglyMeasurable
        (Eventually.of_forall fun s ↦ by simpa only [sub_zero] using hsmooth.lipschitz (z k s) 0)
    have hg_mem : MemLp (fun s ↦ g (z k s)) 2 μ :=
      (show (fun s ↦ g (z k s)) = fun s ↦ (g (z k s) - g 0) + g 0 by ext s; abel) ▸
        hgsub_mem.add (memLp_const (g 0))
    have hg_int : Integrable (fun s ↦ ‖g (z k s)‖ ^ 2) μ :=
      hg_mem.integrable_norm_pow two_ne_zero
    have hpl := integral_mono hf_int (hg_int.const_mul (2 * m)⁻¹) fun s ↦ by
      simpa only [div_eq_inv_mul] using
        sub_le_norm_grad_sq_div_two_mul_of_strongConvexOn hm hf hsmooth.hasFDerivAt hstat (z k s)
    rwa [integral_const_mul] at hpl
  have hscale := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hW.le)
  have hrhs_eq : (∑ k ∈ Finset.Icc 1 K, w k)⁻¹ *
      ∑ k ∈ Finset.Icc 1 K, w k * ((2 * m)⁻¹ * ∫ s, ‖g (z k s)‖ ^ 2 ∂μ) =
      (2 * m * ∑ k ∈ Finset.Icc 1 K, w k)⁻¹ *
        ∑ k ∈ Finset.Icc 1 K, w k * ∫ s, ‖g (z k s)‖ ^ 2 ∂μ := by
    rw [mul_inv_rev, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  exact hscale.trans_eq hrhs_eq

end StochasticAveraging
end WeightedAveraging

end Papers.arxiv_2006_06782

end
