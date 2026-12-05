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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Papers.arxiv_2006_06782.ConvexConjugate
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Filtered Noise, Martingale-Difference Bridges, Robustness, and Stochastic Gradient Descent

Filtered zero-mean stochastic gradient noise, $L^2$ martingale-difference orthogonality and
Pythagorean identities on real Hilbert spaces, the robustness recursion abstraction for stochastic
first-order algorithms, and the Section 2.1 analysis of Stochastic Gradient Descent (SGD) under the
growth condition.

## Main declarations

* **$L^2$ martingale-difference bridges and filtered noise**:
  `integral_inner_eq_zero_of_condExp_eq_zero`,
  `condExp_norm_add_sq_of_condExp_eq_zero`,
  `integral_norm_add_sq_of_condExp_eq_zero`, `IsFilteredZeroMeanNoise`,
  `isFilteredZeroMeanNoise_def`, `isFilteredZeroMeanNoise_iff`,
  `condExp_randomField_eq_zero_of_indep`,
  `isFilteredZeroMeanNoise_of_indep`.
* **Stochastic robustness recursion**: `HasRobustConvergence`,
  `hasRobustConvergence_def`, `hasRobustConvergence_iff`,
  `HasRobustConvergence.energy_step_le`,
  `HasRobustConvergence.energy_step_le_of_growth`,
  `exists_nontrivial_hasRobustConvergence`,
  `exists_nontrivial_not_hasRobustConvergence`.
* **Stochastic Gradient Descent (`Section 2.1`)**: `sgdStep`, `sgdStep_def`,
  `sgdStep_apply`, `sgd_inner_grad_sub_ge`,
  `sgd_condExp_norm_sub_sq_le`, `sgd_memLp_sub_and_grad`,
  `sgd_hasRobustConvergence`, `sgd_norm_sub_sq_le_of_noise_le_grad`.

## Source correspondence

From `main.tex` (arXiv:2006.06782v4):

* Section 1 & Section 2 (filtered unbiased gradient oracle):
  `integral_inner_eq_zero_of_condExp_eq_zero`,
  `condExp_norm_add_sq_of_condExp_eq_zero`,
  `integral_norm_add_sq_of_condExp_eq_zero`, `IsFilteredZeroMeanNoise`,
  `condExp_randomField_eq_zero_of_indep`, `isFilteredZeroMeanNoise_of_indep`.
* Section 2.1 (SGD recursion, eqs. (2.8)–(2.11)):
  `sgdStep`, `sgd_inner_grad_sub_ge`, `sgd_condExp_norm_sub_sq_le`,
  `sgd_memLp_sub_and_grad`, `sgd_hasRobustConvergence`,
  `sgd_norm_sub_sq_le_of_noise_le_grad`, `HasRobustConvergence`,
  `HasRobustConvergence.energy_step_le`, `HasRobustConvergence.energy_step_le_of_growth`.
-/
@[expose] public section
noncomputable section
open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology
namespace Papers.arxiv_2006_06782

/-! ### Section 1: `L²` Martingale-Difference Bridges and Filtered Zero-Mean Noise -/

section MartingaleDifference
section Hilbert

variable {Ω E : Type*} {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma integrable_inner_of_memLp_two {u v : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun s ↦ ⟪u s, v s⟫_ℝ) μ :=
  (L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)).congr
    (by filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with s hus hvs using by rw [hus, hvs])

variable [CompleteSpace E]

private lemma condExp_inner_eq_zero_aux [IsFiniteMeasure μ] {u v : Ω → E}
    (hu_meas : StronglyMeasurable[m] u) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hcond : μ[v | m] =ᵐ[μ] 0) :
    Integrable (fun s ↦ ⟪u s, v s⟫_ℝ) μ ∧ μ[fun s ↦ ⟪u s, v s⟫_ℝ | m] =ᵐ[μ] 0 := by
  have huv_int : Integrable (fun s ↦ ⟪u s, v s⟫_ℝ) μ := integrable_inner_of_memLp_two hu hv
  refine ⟨huv_int, ?_⟩
  filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hu_meas huv_int
    (hv.integrable one_le_two), hcond] with s hs hv0
  change μ[fun s ↦ ⟪u s, v s⟫_ℝ | m] s = ⟪u s, μ[v | m] s⟫_ℝ at hs
  rw [hs, hv0, Pi.zero_apply, inner_zero_right]; rfl

/-- Martingale-difference orthogonality in `L²`: if `hm : m ≤ m0` on a finite measure space, `u` is
`m`-strongly measurable in `L²`, and `v` is in `L²` with `μ[v | m] =ᵐ[μ] 0`, then
`s ↦ ⟪u s, v s⟫_ℝ` is integrable and `∫ s, ⟪u s, v s⟫_ℝ ∂μ = 0`. -/
theorem integral_inner_eq_zero_of_condExp_eq_zero [IsFiniteMeasure μ] (hm : m ≤ m0) {u v : Ω → E}
    (hu_meas : StronglyMeasurable[m] u) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hcond : μ[v | m] =ᵐ[μ] 0) :
    Integrable (fun s ↦ ⟪u s, v s⟫_ℝ) μ ∧ ∫ s, ⟪u s, v s⟫_ℝ ∂μ = 0 := by
  obtain ⟨huv_int, hce_zero⟩ := condExp_inner_eq_zero_aux hu_meas hu hv hcond
  exact ⟨huv_int, by rw [← integral_condExp hm, integral_congr_ae hce_zero, Pi.zero_def,
    integral_zero]⟩

/-- Conditional `L²` Pythagorean identity: for `m`-strongly measurable `u` in `L²` and `v` in `L²`
with `μ[v | m] =ᵐ[μ] 0` on a finite measure space,
`μ[fun s ↦ ‖u s + v s‖ ^ 2 | m] =ᵐ[μ] (fun s ↦ ‖u s‖ ^ 2) + μ[fun s ↦ ‖v s‖ ^ 2 | m]`. -/
theorem condExp_norm_add_sq_of_condExp_eq_zero [IsFiniteMeasure μ] (hm : m ≤ m0) {u v : Ω → E}
    (hu_meas : StronglyMeasurable[m] u) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hcond : μ[v | m] =ᵐ[μ] 0) :
    μ[fun s ↦ ‖u s + v s‖ ^ 2 | m] =ᵐ[μ]
      (fun s ↦ ‖u s‖ ^ 2) + μ[fun s ↦ ‖v s‖ ^ 2 | m] := by
  obtain ⟨huv_int, hce_uv⟩ := condExp_inner_eq_zero_aux hu_meas hu hv hcond
  have hu2_int : Integrable (fun s ↦ ‖u s‖ ^ 2) μ := hu.integrable_norm_pow two_ne_zero
  have hv2_int : Integrable (fun s ↦ ‖v s‖ ^ 2) μ := hv.integrable_norm_pow two_ne_zero
  have h2uv_int : Integrable ((2 : ℝ) • fun s ↦ ⟪u s, v s⟫_ℝ) μ := huv_int.smul 2
  have hexp : (fun s ↦ ‖u s + v s‖ ^ 2) =
      ((fun s ↦ ‖u s‖ ^ 2) + ((2 : ℝ) • fun s ↦ ⟪u s, v s⟫_ℝ)) + (fun s ↦ ‖v s‖ ^ 2) := by
    ext s; simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using norm_add_sq_real (u s) (v s)
  rw [hexp]
  have hu_ce : μ[fun s ↦ ‖u s‖ ^ 2 | m] = fun s ↦ ‖u s‖ ^ 2 :=
    condExp_of_stronglyMeasurable hm (hu_meas.norm.pow 2) hu2_int
  have h2uv_ce : μ[(2 : ℝ) • (fun s ↦ ⟪u s, v s⟫_ℝ) | m] =ᵐ[μ] 0 := by
    filter_upwards [condExp_smul (2 : ℝ) (fun s ↦ ⟪u s, v s⟫_ℝ) m, hce_uv] with s hs h0
    simpa only [Pi.smul_apply, smul_eq_mul, h0, Pi.zero_apply, mul_zero] using hs
  filter_upwards [condExp_add (hu2_int.add h2uv_int) hv2_int m, condExp_add hu2_int h2uv_int m,
    h2uv_ce] with s h1 h2 h0
  simp only [Pi.add_apply, hu_ce, Pi.zero_apply] at h1 h2 h0 ⊢; linarith

/-- Unconditional `L²` Pythagorean and inner-product identities: for `m`-strongly measurable `u` in
`L²` and `v` in `L²` with `μ[v | m] =ᵐ[μ] 0` on a finite measure space,
`∫ s, ‖u s + v s‖ ^ 2 ∂μ = ∫ s, ‖u s‖ ^ 2 ∂μ + ∫ s, ‖v s‖ ^ 2 ∂μ` and
`∫ s, ⟪v s, u s + v s⟫_ℝ ∂μ = ∫ s, ‖v s‖ ^ 2 ∂μ`. -/
theorem integral_norm_add_sq_of_condExp_eq_zero [IsFiniteMeasure μ] (hm : m ≤ m0) {u v : Ω → E}
    (hu_meas : StronglyMeasurable[m] u) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hcond : μ[v | m] =ᵐ[μ] 0) :
    (∫ s, ‖u s + v s‖ ^ 2 ∂μ = ∫ s, ‖u s‖ ^ 2 ∂μ + ∫ s, ‖v s‖ ^ 2 ∂μ) ∧
      (∫ s, ⟪v s, u s + v s⟫_ℝ ∂μ = ∫ s, ‖v s‖ ^ 2 ∂μ) := by
  obtain ⟨huv_int, huv_zero⟩ := integral_inner_eq_zero_of_condExp_eq_zero hm hu_meas hu hv hcond
  have hu2_int : Integrable (fun s ↦ ‖u s‖ ^ 2) μ := hu.integrable_norm_pow two_ne_zero
  have hv2_int : Integrable (fun s ↦ ‖v s‖ ^ 2) μ := hv.integrable_norm_pow two_ne_zero
  have hrew : ∀ s, ⟪v s, u s + v s⟫_ℝ = ⟪u s, v s⟫_ℝ + ‖v s‖ ^ 2 := fun s ↦ by
    rw [inner_add_right, real_inner_comm (v s) (u s), real_inner_self_eq_norm_sq]
  refine ⟨by rw [← integral_condExp hm,
    integral_congr_ae (condExp_norm_add_sq_of_condExp_eq_zero hm hu_meas hu hv hcond),
    Pi.add_def, integral_add hu2_int integrable_condExp, integral_condExp hm], ?_⟩
  simp_rw [hrew]; rw [integral_add huv_int hv2_int, huv_zero, zero_add]

end Hilbert

section FilteredOracle
variable {Ω E : Type*} [m0 : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Filtered zero-mean square-integrable stochastic oracle noise along an adapted query sequence
`ζ`: at every step `k`, `ζ k` is `𝒢 k`-strongly measurable, `s ↦ ε k (ζ k s) s` is
`𝒢 (k + 1)`-strongly measurable and square-integrable, and `μ[fun s ↦ ε k (ζ k s) s | 𝒢 k] =ᵐ[μ] 0`.
-/
def IsFilteredZeroMeanNoise (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (ζ : ℕ → Ω → E)
    (ε : ℕ → E → Ω → E) : Prop :=
  ∀ k : ℕ, StronglyMeasurable[𝒢 k] (ζ k) ∧
    StronglyMeasurable[𝒢 (k + 1)] (fun s ↦ ε k (ζ k s) s) ∧
    MemLp (fun s ↦ ε k (ζ k s) s) 2 μ ∧ μ[fun s ↦ ε k (ζ k s) s | 𝒢 k] =ᵐ[μ] 0

theorem isFilteredZeroMeanNoise_def (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (ζ : ℕ → Ω → E)
    (ε : ℕ → E → Ω → E) :
    IsFilteredZeroMeanNoise μ 𝒢 ζ ε = ∀ k : ℕ, StronglyMeasurable[𝒢 k] (ζ k) ∧
      StronglyMeasurable[𝒢 (k + 1)] (fun s ↦ ε k (ζ k s) s) ∧
      MemLp (fun s ↦ ε k (ζ k s) s) 2 μ ∧ μ[fun s ↦ ε k (ζ k s) s | 𝒢 k] =ᵐ[μ] 0 := rfl

@[simp, grind =]
theorem isFilteredZeroMeanNoise_iff {μ : Measure Ω} {𝒢 : Filtration ℕ m0} {ζ : ℕ → Ω → E}
    {ε : ℕ → E → Ω → E} :
    IsFilteredZeroMeanNoise μ 𝒢 ζ ε ↔ ∀ k : ℕ, StronglyMeasurable[𝒢 k] (ζ k) ∧
      StronglyMeasurable[𝒢 (k + 1)] (fun s ↦ ε k (ζ k s) s) ∧
      MemLp (fun s ↦ ε k (ζ k s) s) 2 μ ∧ μ[fun s ↦ ε k (ζ k s) s | 𝒢 k] =ᵐ[μ] 0 := Iff.rfl

end FilteredOracle

section IndepRandomField
variable {Ω α E : Type*} {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
  [mα : MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [IsFiniteMeasure μ]

/-- Independent random-field conditional zero-mean lemma: if `ζ` is `m`-strongly measurable
(`hm : m ≤ m0`), `ξ` is measurable and independent of `m` under finite `μ`, and `e` is jointly
strongly measurable with `Integrable (fun s ↦ e (ζ s) (ξ s)) μ` and `∫ a, e x a ∂(μ.map ξ) = 0` for
all `x`, then `μ[fun s ↦ e (ζ s) (ξ s) | m] =ᵐ[μ] 0`. -/
theorem condExp_randomField_eq_zero_of_indep (hm : m ≤ m0) {ζ : Ω → E} {ξ : Ω → α}
    {e : E → α → E} (hζ : StronglyMeasurable[m] ζ) (hξ : Measurable ξ)
    (hindep : Indep m (MeasurableSpace.comap ξ mα) μ)
    (he_meas : StronglyMeasurable (Function.uncurry e))
    (he_int : Integrable (fun s ↦ e (ζ s) (ξ s)) μ)
    (he_zero : ∀ x : E, ∫ a, e x a ∂(μ.map ξ) = 0) :
    μ[fun s ↦ e (ζ s) (ξ s) | m] =ᵐ[μ] 0 := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm he_int (fun _ _ _ ↦ integrable_zero _ _ _)
    (fun S hS _ ↦ ?_) stronglyMeasurable_zero.aestronglyMeasurable
  rw [Pi.zero_def, integral_zero]; symm
  let Z : Ω → E × ℝ := fun s ↦ (ζ s, S.indicator (fun _ ↦ (1 : ℝ)) s)
  have hZ_m : Measurable[m] Z :=
    hζ.measurable.prodMk ((@measurable_const ℝ Ω _ m (1 : ℝ)).indicator hS)
  have hZ : Measurable Z := hZ_m.mono hm le_rfl
  have hindZ : Z ⟂ᵢ[μ] ξ := indep_of_indep_of_le_left hindep hZ_m.comap_le
  have hprod_map : μ.map (fun s ↦ (Z s, ξ s)) = (μ.map Z).prod (μ.map ξ) :=
    hindZ.map_prod_eq_prod_map_map hZ.aemeasurable hξ.aemeasurable
  let G : (E × ℝ) × α → E := fun p ↦ p.1.2 • e p.1.1 p.2
  have hG_meas : StronglyMeasurable G :=
    (measurable_snd.comp measurable_fst).stronglyMeasurable.smul
      (he_meas.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hG_comp_eq : (fun s ↦ G (Z s, ξ s)) = S.indicator (fun s ↦ e (ζ s) (ξ s)) := by
    ext s; by_cases hs : s ∈ S <;> simp [Z, G, hs]
  have hG_int_μ : Integrable (fun s ↦ G (Z s, ξ s)) μ :=
    hG_comp_eq.symm ▸ he_int.indicator (hm S hS)
  have hG_int_prod : Integrable G ((μ.map Z).prod (μ.map ξ)) := hprod_map ▸
    (integrable_map_measure hG_meas.aestronglyMeasurable (hZ.prodMk hξ).aemeasurable).2 hG_int_μ
  have : IsFiniteMeasure (μ.map Z) := Measure.isFiniteMeasure_map μ Z
  have : IsFiniteMeasure (μ.map ξ) := Measure.isFiniteMeasure_map μ ξ
  rw [← integral_indicator (hm S hS), ← hG_comp_eq,
    ← integral_map (hZ.prodMk hξ).aemeasurable hG_meas.aestronglyMeasurable, hprod_map,
    integral_prod G hG_int_prod]
  simp only [G, integral_smul, he_zero, smul_zero, integral_zero]

/-- Independent random-field oracle construction: if `ζ` is `𝒢`-adapted, each `ξ k` is
`𝒢 (k + 1)`-measurable and independent of `𝒢 k` under finite `μ`, and each `e k` is jointly
strongly measurable with `MemLp (fun s ↦ e k (ζ k s) (ξ k s)) 2 μ` and zero mean under
`μ.map (ξ k)`, then `fun k x s ↦ e k x (ξ k s)` satisfies `IsFilteredZeroMeanNoise μ 𝒢 ζ`. -/
theorem isFilteredZeroMeanNoise_of_indep {𝒢 : Filtration ℕ m0} {ζ : ℕ → Ω → E}
    {ξ : ℕ → Ω → α} {e : ℕ → E → α → E} (hζ : ∀ k, StronglyMeasurable[𝒢 k] (ζ k))
    (hξ_meas : ∀ k, Measurable[𝒢 (k + 1)] (ξ k))
    (hξ_indep : ∀ k, Indep (𝒢 k) (MeasurableSpace.comap (ξ k) mα) μ)
    (he_meas : ∀ k, StronglyMeasurable (Function.uncurry (e k)))
    (he_memLp : ∀ k, MemLp (fun s ↦ e k (ζ k s) (ξ k s)) 2 μ)
    (he_zero : ∀ k (x : E), ∫ a, e k x a ∂(μ.map (ξ k)) = 0) :
    IsFilteredZeroMeanNoise μ 𝒢 ζ (fun k x s ↦ e k x (ξ k s)) := fun k ↦ by
  have hζ_succ : Measurable[𝒢 (k + 1)] (ζ k) :=
    ((hζ k).mono (𝒢.mono (Nat.le_succ k))).measurable
  exact ⟨hζ k, (he_meas k).comp_measurable (hζ_succ.prodMk (hξ_meas k)), he_memLp k,
    condExp_randomField_eq_zero_of_indep (𝒢.le k) (hζ k) ((hξ_meas k).mono (𝒢.le (k + 1)) le_rfl)
      (hξ_indep k) (he_meas k) ((he_memLp k).integrable one_le_two) (he_zero k)⟩

end IndepRandomField
end MartingaleDifference

/-! ### Section 2: Property of Robustness -/

section PropertyOfRobustness
variable {Ω E : Type*} [m0 : MeasurableSpace Ω] [SeminormedAddCommGroup E]

/-- Property of Robustness for a stochastic first-order algorithm: at every step `k`, `ℰ k` and
`ζ k` are `𝒢 k`-strongly measurable, `ℰ k`, `‖g (ζ k ·)‖ ^ 2`, and `‖ε k (ζ k ·) ·‖ ^ 2` are
`μ`-integrable with `0 ≤ ∫ s, ℰ k s ∂μ`, `0 < r k < 1`, `0 < m_margin k`, `0 < n_noise k`, and
`∫ s, ℰ (k + 1) s ∂μ ≤ (1 - r k) * ∫ s, ℰ k s ∂μ - m_margin k * ∫ s, ‖g (ζ k s)‖ ^ 2 ∂μ +
  n_noise k * ∫ s, ‖ε k (ζ k s) s‖ ^ 2 ∂μ`. -/
def HasRobustConvergence (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (g : E → E) (ζ : ℕ → Ω → E)
    (ε : ℕ → E → Ω → E) (ℰ : ℕ → Ω → ℝ) (r m_margin n_noise : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, StronglyMeasurable[𝒢 k] (ℰ k) ∧ StronglyMeasurable[𝒢 k] (ζ k) ∧
    Integrable (ℰ k) μ ∧ Integrable (fun s ↦ ‖g (ζ k s)‖ ^ 2) μ ∧
    Integrable (fun s ↦ ‖ε k (ζ k s) s‖ ^ 2) μ ∧ 0 ≤ ∫ s, ℰ k s ∂μ ∧
    0 < r k ∧ r k < 1 ∧ 0 < m_margin k ∧ 0 < n_noise k ∧
    ∫ s, ℰ (k + 1) s ∂μ ≤ (1 - r k) * ∫ s, ℰ k s ∂μ -
      m_margin k * ∫ s, ‖g (ζ k s)‖ ^ 2 ∂μ + n_noise k * ∫ s, ‖ε k (ζ k s) s‖ ^ 2 ∂μ

theorem hasRobustConvergence_def (μ : Measure Ω) (𝒢 : Filtration ℕ m0) (g : E → E)
    (ζ : ℕ → Ω → E) (ε : ℕ → E → Ω → E) (ℰ : ℕ → Ω → ℝ) (r m_margin n_noise : ℕ → ℝ) :
    HasRobustConvergence μ 𝒢 g ζ ε ℰ r m_margin n_noise =
      ∀ k : ℕ, StronglyMeasurable[𝒢 k] (ℰ k) ∧ StronglyMeasurable[𝒢 k] (ζ k) ∧
        Integrable (ℰ k) μ ∧ Integrable (fun s ↦ ‖g (ζ k s)‖ ^ 2) μ ∧
        Integrable (fun s ↦ ‖ε k (ζ k s) s‖ ^ 2) μ ∧ 0 ≤ ∫ s, ℰ k s ∂μ ∧
        0 < r k ∧ r k < 1 ∧ 0 < m_margin k ∧ 0 < n_noise k ∧
        ∫ s, ℰ (k + 1) s ∂μ ≤ (1 - r k) * ∫ s, ℰ k s ∂μ -
          m_margin k * ∫ s, ‖g (ζ k s)‖ ^ 2 ∂μ + n_noise k * ∫ s, ‖ε k (ζ k s) s‖ ^ 2 ∂μ := rfl

@[simp, grind =]
theorem hasRobustConvergence_iff {μ : Measure Ω} {𝒢 : Filtration ℕ m0} {g : E → E}
    {ζ : ℕ → Ω → E} {ε : ℕ → E → Ω → E} {ℰ : ℕ → Ω → ℝ} {r m_margin n_noise : ℕ → ℝ} :
    HasRobustConvergence μ 𝒢 g ζ ε ℰ r m_margin n_noise ↔
      ∀ k : ℕ, StronglyMeasurable[𝒢 k] (ℰ k) ∧ StronglyMeasurable[𝒢 k] (ζ k) ∧
        Integrable (ℰ k) μ ∧ Integrable (fun s ↦ ‖g (ζ k s)‖ ^ 2) μ ∧
        Integrable (fun s ↦ ‖ε k (ζ k s) s‖ ^ 2) μ ∧ 0 ≤ ∫ s, ℰ k s ∂μ ∧
        0 < r k ∧ r k < 1 ∧ 0 < m_margin k ∧ 0 < n_noise k ∧
        ∫ s, ℰ (k + 1) s ∂μ ≤ (1 - r k) * ∫ s, ℰ k s ∂μ -
          m_margin k * ∫ s, ‖g (ζ k s)‖ ^ 2 ∂μ + n_noise k * ∫ s, ‖ε k (ζ k s) s‖ ^ 2 ∂μ := Iff.rfl

namespace HasRobustConvergence
variable {μ : Measure Ω} {𝒢 : Filtration ℕ m0} {g : E → E} {ζ : ℕ → Ω → E}
  {ε : ℕ → E → Ω → E} {ℰ : ℕ → Ω → ℝ} {r m_margin n_noise : ℕ → ℝ}

/-- `𝒢 k`-strong measurability of `ℰ k`. -/
theorem stronglyMeasurable_energy (h : HasRobustConvergence μ 𝒢 g ζ ε ℰ r m_margin n_noise)
    (k : ℕ) : StronglyMeasurable[𝒢 k] (ℰ k) := (h k).1
/-- `𝒢 k`-strong measurability of `ζ k`. -/
theorem stronglyMeasurable_point (h : HasRobustConvergence μ 𝒢 g ζ ε ℰ r m_margin n_noise)
    (k : ℕ) : StronglyMeasurable[𝒢 k] (ζ k) := (h k).2.1
/-- `μ`-integrability of `ℰ k`. -/
theorem integrable_energy (h : HasRobustConvergence μ 𝒢 g ζ ε ℰ r m_margin n_noise) (k : ℕ) :
    Integrable (ℰ k) μ := (h k).2.2.1
/-- `μ`-integrability of `s ↦ ‖g (ζ k s)‖ ^ 2`. -/
theorem integrable_grad_sq (h : HasRobustConvergence μ 𝒢 g ζ ε ℰ r m_margin n_noise) (k : ℕ) :
    Integrable (fun s ↦ ‖g (ζ k s)‖ ^ 2) μ := (h k).2.2.2.1
/-- `μ`-integrability of `s ↦ ‖ε k (ζ k s) s‖ ^ 2`. -/
theorem integrable_noise_sq (h : HasRobustConvergence μ 𝒢 g ζ ε ℰ r m_margin n_noise) (k : ℕ) :
    Integrable (fun s ↦ ‖ε k (ζ k s) s‖ ^ 2) μ := (h k).2.2.2.2.1
/-- Nonnegativity `0 ≤ ∫ s, ℰ k s ∂μ` of the expected Lyapunov energy. -/
theorem integral_energy_nonneg (h : HasRobustConvergence μ 𝒢 g ζ ε ℰ r m_margin n_noise) (k : ℕ) :
    0 ≤ ∫ s, ℰ k s ∂μ := (h k).2.2.2.2.2.1
/-- Strict positivity `0 < r k` of the contraction rate. -/
theorem rate_pos (h : HasRobustConvergence μ 𝒢 g ζ ε ℰ r m_margin n_noise) (k : ℕ) :
    0 < r k := (h k).2.2.2.2.2.2.1
/-- Upper bound `r k < 1` on the contraction rate. -/
theorem rate_lt_one (h : HasRobustConvergence μ 𝒢 g ζ ε ℰ r m_margin n_noise) (k : ℕ) :
    r k < 1 := (h k).2.2.2.2.2.2.2.1
/-- Strict positivity `0 < m_margin k` of the robustness margin. -/
theorem margin_pos (h : HasRobustConvergence μ 𝒢 g ζ ε ℰ r m_margin n_noise) (k : ℕ) :
    0 < m_margin k := (h k).2.2.2.2.2.2.2.2.1
/-- Strict positivity `0 < n_noise k` of the noise sensitivity. -/
theorem noise_pos (h : HasRobustConvergence μ 𝒢 g ζ ε ℰ r m_margin n_noise) (k : ℕ) :
    0 < n_noise k := (h k).2.2.2.2.2.2.2.2.2.1
/-- Expected one-step Lyapunov energy contraction with margin `m_margin k` and noise `n_noise k`. -/
theorem energy_step_le (h : HasRobustConvergence μ 𝒢 g ζ ε ℰ r m_margin n_noise) (k : ℕ) :
    ∫ s, ℰ (k + 1) s ∂μ ≤ (1 - r k) * ∫ s, ℰ k s ∂μ -
      m_margin k * ∫ s, ‖g (ζ k s)‖ ^ 2 ∂μ + n_noise k * ∫ s, ‖ε k (ζ k s) s‖ ^ 2 ∂μ :=
  (h k).2.2.2.2.2.2.2.2.2.2
/-- Under `∫ s, ‖ε k (ζ k s) s‖ ^ 2 ∂μ ≤ δ * ∫ s, ‖g (ζ k s)‖ ^ 2 ∂μ + σ_sq`, expected energy
contracts with net margin `m_margin k - δ * n_noise k` and additive floor `n_noise k * σ_sq`. -/
theorem energy_step_le_of_growth (h : HasRobustConvergence μ 𝒢 g ζ ε ℰ r m_margin n_noise)
    {δ σ_sq : ℝ} (k : ℕ)
    (hgrowth : ∫ s, ‖ε k (ζ k s) s‖ ^ 2 ∂μ ≤ δ * ∫ s, ‖g (ζ k s)‖ ^ 2 ∂μ + σ_sq) :
    ∫ s, ℰ (k + 1) s ∂μ ≤ (1 - r k) * ∫ s, ℰ k s ∂μ -
      (m_margin k - δ * n_noise k) * ∫ s, ‖g (ζ k s)‖ ^ 2 ∂μ + n_noise k * σ_sq := by
  linarith [h.energy_step_le k, mul_le_mul_of_nonneg_left hgrowth (h.noise_pos k).le]
end HasRobustConvergence
end PropertyOfRobustness

/-! ### Section 3: Stochastic Gradient Descent and Non-Tautology Witnesses -/

section SGD

/-- One step of Stochastic Gradient Descent with stepsize `η` and stochastic gradient `ω`:
`sgdStep η x ω = x - η • ω`. -/
def sgdStep {E : Type*} [AddCommGroup E] [Module ℝ E] (η : ℝ) (x ω : E) : E := x - η • ω

theorem sgdStep_def {E : Type*} [AddCommGroup E] [Module ℝ E] (η : ℝ) :
    sgdStep (E := E) η = fun x ω ↦ x - η • ω := rfl

@[simp, grind =]
theorem sgdStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (η : ℝ) (x ω : E) :
    sgdStep η x ω = x - η • ω := rfl

/-- Sharp combined strong-convexity and `L`-smoothness inner-product bound around a stationary
point `x_star`: if `0 ≤ m`, `0 < L`, `f` is `m`-strongly convex on `Set.univ` with `L`-Lipschitz
gradient `g`, and `g x_star = 0`, then
`(m / 2) * ‖x - x_star‖ ^ 2 + ‖g x‖ ^ 2 / (2 * L) ≤ ⟪g x, x - x_star⟫_ℝ` for every `x : E`. -/
theorem sgd_inner_grad_sub_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m L : ℝ} {f : E → ℝ} {g : E → E} {x_star : E}
    (hf : StrongConvexOn univ m f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hstar : g x_star = 0) (hm : 0 ≤ m) (hL : 0 < L) (x : E) :
    (m / 2) * ‖x - x_star‖ ^ 2 + ‖g x‖ ^ 2 / (2 * L) ≤ ⟪g x, x - x_star⟫_ℝ := by
  have hmin : IsMinOn f univ x_star := fun y _ ↦ by
    change f x_star ≤ f y
    have hlow := hf.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x_star) y
    rw [hstar, inner_zero_left, add_zero] at hlow
    linarith [show 0 ≤ m / 2 * ‖y - x_star‖ ^ 2 by positivity]
  have hgrad : ‖g x‖ ^ 2 / (2 * L) ≤ f x - f x_star :=
    (div_le_iff₀' (by positivity)).2 (hsmooth.norm_grad_sq_le_two_mul_sub_of_isMin hmin x)
  have hsc := hf.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) x_star
  rw [show x_star - x = -(x - x_star) by abel, inner_neg_right, norm_neg] at hsc
  linarith

section StochasticSGD
variable {Ω E : Type*} {𝒢k : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma memLp_grad_of_memLp_sub {μ : Measure Ω} {L : ℝ} {f : E → ℝ} {g : E → E}
    {x_star : E} (hle : 𝒢k ≤ m0) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hstar : g x_star = 0)
    {xk : Ω → E} (hx_meas : StronglyMeasurable[𝒢k] xk)
    (hx_mem : MemLp (fun s ↦ xk s - x_star) 2 μ) :
    StronglyMeasurable[𝒢k] (fun s ↦ g (xk s)) ∧ MemLp (fun s ↦ g (xk s)) 2 μ := by
  have hg_meas : StronglyMeasurable[𝒢k] (fun s ↦ g (xk s)) :=
    hsmooth.continuous_grad.comp_stronglyMeasurable hx_meas
  refine ⟨hg_meas, hx_mem.of_le_mul (c := L) (hg_meas.mono hle).aestronglyMeasurable
    (Eventually.of_forall fun s ↦ ?_)⟩
  simpa only [hstar, sub_zero] using hsmooth.lipschitz (xk s) x_star

/-- Inductive `L²` iterate and gradient propagation for SGD: if `g` is `L`-Lipschitz with
`g x_star = 0`, `IsFilteredZeroMeanNoise μ 𝒢 x ε` holds, `s ↦ x 0 s - x_star` lies in `L²(μ)`, and
`x (k + 1) s = sgdStep (η k) (x k s) (g (x k s) + ε k (x k s) s)` for every `k`, then for every
`k : ℕ`, both `s ↦ x k s - x_star` and `s ↦ g (x k s)` belong to `MemLp · 2 μ`. -/
theorem sgd_memLp_sub_and_grad {μ : Measure Ω} {𝒢 : Filtration ℕ m0} {L : ℝ} {f : E → ℝ}
    {g : E → E} {x_star : E} {x : ℕ → Ω → E} {ε : ℕ → E → Ω → E} {η : ℕ → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hstar : g x_star = 0)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 x ε) (hx0 : MemLp (fun s ↦ x 0 s - x_star) 2 μ)
    (hstep : ∀ k s, x (k + 1) s = sgdStep (η k) (x k s) (g (x k s) + ε k (x k s) s)) (k : ℕ) :
    MemLp (fun s ↦ x k s - x_star) 2 μ ∧ MemLp (fun s ↦ g (x k s)) 2 μ := by
  have hx_mem : ∀ n : ℕ, MemLp (fun s ↦ x n s - x_star) 2 μ := fun n ↦ by
    induction n with
    | zero => exact hx0
    | succ n ih =>
      obtain ⟨_, hg_mem⟩ :=
        memLp_grad_of_memLp_sub (𝒢.le n) hsmooth hstar (hnoise n).1 ih
      have heq : (fun s ↦ x (n + 1) s - x_star) =
          fun s ↦ (x n s - x_star) - η n • (g (x n s) + ε n (x n s) s) := by
        ext s; simp only [hstep n s, sgdStep_apply]; abel
      exact heq ▸ ih.sub ((hg_mem.add (hnoise n).2.2.1).const_smul (η n))
  exact ⟨hx_mem k, (memLp_grad_of_memLp_sub (𝒢.le k) hsmooth hstar (hnoise k).1 (hx_mem k)).2⟩

section Complete
variable [CompleteSpace E] {μ : Measure Ω} [IsFiniteMeasure μ] {𝒢 : Filtration ℕ m0}
  {m L : ℝ} {f : E → ℝ} {g : E → E} {x_star : E} {x : ℕ → Ω → E} {ε : ℕ → E → Ω → E}
  {η : ℕ → ℝ}

/-- Repaired conditional expectation recursion for Stochastic Gradient Descent: under `0 ≤ m`,
`0 < L`, `StrongConvexOn univ m f`, `HasLipschitzGrad L f g`, `g x_star = 0`,
`IsFilteredZeroMeanNoise μ 𝒢 x ε`, `MemLp (fun s ↦ x k s - x_star) 2 μ`, and `0 ≤ η k`,
`μ[fun s ↦ ‖x (k + 1) s - x_star‖ ^ 2 | 𝒢 k] ≤ᵐ[μ] (1 - m * η k) • (fun s ↦ ‖x k s - x_star‖ ^ 2) -
  (η k / L - η k ^ 2) • (fun s ↦ ‖g (x k s)‖ ^ 2) +
  η k ^ 2 • μ[fun s ↦ ‖ε k (x k s) s‖ ^ 2 | 𝒢 k]`. -/
theorem sgd_condExp_norm_sub_sq_le {k : ℕ} (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hstar : g x_star = 0) (hm : 0 ≤ m) (hL : 0 < L)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 x ε) (hx_mem : MemLp (fun s ↦ x k s - x_star) 2 μ)
    (hstep : ∀ s, x (k + 1) s = sgdStep (η k) (x k s) (g (x k s) + ε k (x k s) s))
    (hη : 0 ≤ η k) :
    μ[fun s ↦ ‖x (k + 1) s - x_star‖ ^ 2 | 𝒢 k] ≤ᵐ[μ]
      (1 - m * η k) • (fun s ↦ ‖x k s - x_star‖ ^ 2) -
        (η k / L - η k ^ 2) • (fun s ↦ ‖g (x k s)‖ ^ 2) +
        η k ^ 2 • μ[fun s ↦ ‖ε k (x k s) s‖ ^ 2 | 𝒢 k] := by
  obtain ⟨hx_meas, _, hv_mem, hv_ce⟩ := hnoise k
  let u : Ω → E := fun s ↦ x k s - x_star
  let d : Ω → E := fun s ↦ g (x k s)
  let v : Ω → E := fun s ↦ ε k (x k s) s
  have hu_meas : StronglyMeasurable[𝒢 k] u := hx_meas.sub stronglyMeasurable_const
  obtain ⟨hd_meas, hd_mem⟩ := memLp_grad_of_memLp_sub (𝒢.le k) hsmooth hstar hx_meas hx_mem
  obtain ⟨huv_int, huv_ce⟩ := condExp_inner_eq_zero_aux hu_meas hx_mem hv_mem hv_ce
  have hdv_pyth := condExp_norm_add_sq_of_condExp_eq_zero (𝒢.le k) hd_meas hd_mem hv_mem hv_ce
  have hnext_mem : MemLp (fun s ↦ x (k + 1) s - x_star) 2 μ := by
    have heq : (fun s ↦ x (k + 1) s - x_star) = fun s ↦ u s - η k • (d s + v s) := by
      ext s; simp only [hstep s, sgdStep_apply, u, d, v]; abel
    exact heq ▸ hx_mem.sub ((hd_mem.add hv_mem).const_smul (η k))
  let detPart : Ω → ℝ := fun s ↦ (1 - m * η k) * ‖u s‖ ^ 2 - (η k / L) * ‖d s‖ ^ 2
  let crossPart : Ω → ℝ := (-2 * η k) • fun s ↦ ⟪u s, v s⟫_ℝ
  let quadPart : Ω → ℝ := (η k ^ 2) • fun s ↦ ‖d s + v s‖ ^ 2
  have hdet_int : Integrable detPart μ :=
    ((hx_mem.integrable_norm_pow two_ne_zero).const_mul (1 - m * η k)).sub
      ((hd_mem.integrable_norm_pow two_ne_zero).const_mul (η k / L))
  have hcross_int : Integrable crossPart μ := huv_int.smul (-2 * η k)
  have hquad_int : Integrable quadPart μ :=
    ((hd_mem.add hv_mem).integrable_norm_pow two_ne_zero).smul (η k ^ 2)
  have hpwise : ∀ s, ‖x (k + 1) s - x_star‖ ^ 2 ≤ detPart s + crossPart s + quadPart s := fun s ↦ by
    have hsub : x (k + 1) s - x_star = u s - η k • (d s + v s) := by
      simp only [hstep s, sgdStep_apply, u, d, v]; abel
    have hexp : ‖x (k + 1) s - x_star‖ ^ 2 = ‖u s‖ ^ 2 - 2 * η k * ⟪d s, u s⟫_ℝ -
        2 * η k * ⟪u s, v s⟫_ℝ + η k ^ 2 * ‖d s + v s‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη, real_inner_smul_right,
        inner_add_right, real_inner_comm (u s) (d s), mul_pow]; ring
    have hmul := mul_le_mul_of_nonneg_left
      (sgd_inner_grad_sub_ge hf hsmooth hstar hm hL (x k s)) (by positivity : 0 ≤ 2 * η k)
    have h2 : 2 * η k * ((m / 2) * ‖u s‖ ^ 2 + ‖d s‖ ^ 2 / (2 * L)) =
        m * η k * ‖u s‖ ^ 2 + (η k / L) * ‖d s‖ ^ 2 := by have := hL.ne'; field_simp
    dsimp only [detPart, crossPart, quadPart, Pi.smul_apply, smul_eq_mul, u, d] at hmul h2 ⊢
    linarith
  have hdet_ce : μ[detPart | 𝒢 k] = detPart := condExp_of_stronglyMeasurable (𝒢.le k)
    (((hu_meas.norm.pow 2).const_mul _).sub ((hd_meas.norm.pow 2).const_mul _)) hdet_int
  have hcross_ce : μ[crossPart | 𝒢 k] =ᵐ[μ] 0 := by
    filter_upwards [condExp_smul (-2 * η k) (fun s ↦ ⟪u s, v s⟫_ℝ) (𝒢 k), huv_ce] with s hs h0
    change μ[crossPart | 𝒢 k] s = (-2 * η k) * μ[fun s' ↦ ⟪u s', v s'⟫_ℝ | 𝒢 k] s at hs
    change μ[fun s' ↦ ⟪u s', v s'⟫_ℝ | 𝒢 k] s = 0 at h0
    rw [hs, h0, mul_zero]; rfl
  have hquad_ce : μ[quadPart | 𝒢 k] =ᵐ[μ]
      fun s ↦ η k ^ 2 * (‖d s‖ ^ 2 + μ[fun s' ↦ ‖v s'‖ ^ 2 | 𝒢 k] s) := by
    filter_upwards [condExp_smul (η k ^ 2) (fun s ↦ ‖d s + v s‖ ^ 2) (𝒢 k), hdv_pyth]
      with s hs hpyth
    change μ[quadPart | 𝒢 k] s = η k ^ 2 * μ[fun s' ↦ ‖d s' + v s'‖ ^ 2 | 𝒢 k] s at hs
    rw [hs, hpyth, Pi.add_apply]
  filter_upwards [condExp_mono (m := 𝒢 k) (hnext_mem.integrable_norm_pow two_ne_zero)
    ((hdet_int.add hcross_int).add hquad_int) (Eventually.of_forall hpwise),
    condExp_add (hdet_int.add hcross_int) hquad_int (𝒢 k),
    condExp_add hdet_int hcross_int (𝒢 k), hcross_ce, hquad_ce] with s hm_le h1 h2 hc0 hq
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdet_ce, Pi.zero_apply]
    at hm_le h1 h2 hc0 hq ⊢
  dsimp only [detPart, u, d, v] at h1 h2 hq ⊢; linarith

private lemma sgd_expected_step_le {k : ℕ} (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hstar : g x_star = 0) (hm : 0 ≤ m) (hL : 0 < L)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 x ε) (hx_mem : MemLp (fun s ↦ x k s - x_star) 2 μ)
    (hstep : ∀ s, x (k + 1) s = sgdStep (η k) (x k s) (g (x k s) + ε k (x k s) s))
    (hη : 0 ≤ η k) :
    ∫ s, ‖x (k + 1) s - x_star‖ ^ 2 ∂μ ≤ (1 - m * η k) * ∫ s, ‖x k s - x_star‖ ^ 2 ∂μ -
      (η k / L - η k ^ 2) * ∫ s, ‖g (x k s)‖ ^ 2 ∂μ + η k ^ 2 * ∫ s, ‖ε k (x k s) s‖ ^ 2 ∂μ := by
  obtain ⟨_, hg_mem⟩ := memLp_grad_of_memLp_sub (𝒢.le k) hsmooth hstar (hnoise k).1 hx_mem
  have hℰ_int : Integrable (fun s ↦ ‖x k s - x_star‖ ^ 2) μ :=
    hx_mem.integrable_norm_pow two_ne_zero
  have hg_int : Integrable (fun s ↦ ‖g (x k s)‖ ^ 2) μ := hg_mem.integrable_norm_pow two_ne_zero
  have hint_le := integral_mono_ae integrable_condExp
    (((hℰ_int.smul (1 - m * η k)).sub (hg_int.smul (η k / L - η k ^ 2))).add
      (integrable_condExp.smul (η k ^ 2)))
    (sgd_condExp_norm_sub_sq_le hf hsmooth hstar hm hL hnoise hx_mem hstep hη)
  rw [integral_condExp (𝒢.le k), Pi.add_def,
    integral_add ((hℰ_int.smul _).sub (hg_int.smul _)) (integrable_condExp.smul _), Pi.sub_def,
    integral_sub (hℰ_int.smul _) (hg_int.smul _)] at hint_le
  simpa only [Pi.smul_apply, integral_const_mul, integral_condExp (𝒢.le k), smul_eq_mul]
    using hint_le

/-- Repaired Property of Robustness for Stochastic Gradient Descent: if `0 < m ≤ L`, `f` is
`m`-strongly convex on `Set.univ` with `L`-Lipschitz gradient `g`, `g x_star = 0`,
`IsFilteredZeroMeanNoise μ 𝒢 x ε` holds on a finite measure space, `s ↦ x 0 s - x_star` lies in
`L²(μ)`, `x (k + 1) s = sgdStep (η k) (x k s) (g (x k s) + ε k (x k s) s)`, and
`0 < η k ∧ η k < 1 / L` for every `k`, then SGD satisfies `HasRobustConvergence` with
`ℰ k s = ‖x k s - x_star‖ ^ 2`, `r k = m * η k`, `m_margin k = η k / L - η k ^ 2`, and
`n_noise k = η k ^ 2`. -/
theorem sgd_hasRobustConvergence (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hstar : g x_star = 0) (hm : 0 < m) (hmL : m ≤ L)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 x ε) (hx0 : MemLp (fun s ↦ x 0 s - x_star) 2 μ)
    (hstep : ∀ k s, x (k + 1) s = sgdStep (η k) (x k s) (g (x k s) + ε k (x k s) s))
    (hη : ∀ k, 0 < η k ∧ η k < 1 / L) :
    HasRobustConvergence μ 𝒢 g x ε (fun k s ↦ ‖x k s - x_star‖ ^ 2)
      (fun k ↦ m * η k) (fun k ↦ η k / L - (η k) ^ 2) (fun k ↦ (η k) ^ 2) := fun k ↦ by
  have hL : 0 < L := hm.trans_le hmL
  obtain ⟨hx_mem, hg_mem⟩ := sgd_memLp_sub_and_grad hsmooth hstar hnoise hx0 hstep k
  obtain ⟨hx_meas, _, hε_mem, _⟩ := hnoise k
  obtain ⟨hη_pos, hη_lt⟩ := hη k
  have hr_lt : m * η k < 1 := by
    have hmul := mul_lt_mul_of_pos_left hη_lt hL; rw [mul_one_div_cancel hL.ne'] at hmul; nlinarith
  have hm_pos : 0 < η k / L - (η k) ^ 2 := by
    linarith [mul_pos hη_pos (sub_pos.2 hη_lt),
      show η k * (1 / L - η k) = η k / L - (η k) ^ 2 by ring]
  exact ⟨((hx_meas.sub stronglyMeasurable_const).norm).pow 2, hx_meas,
    hx_mem.integrable_norm_pow two_ne_zero, hg_mem.integrable_norm_pow two_ne_zero,
    hε_mem.integrable_norm_pow two_ne_zero, integral_nonneg (fun _ ↦ sq_nonneg _),
    mul_pos hm hη_pos, hr_lt, hm_pos, sq_pos_of_pos hη_pos,
    sgd_expected_step_le hf hsmooth hstar hm.le hL hnoise hx_mem (hstep k) hη_pos.le⟩

/-- Multiplicative-noise cancellation for Stochastic Gradient Descent: when
`∫ s, ‖ε k (x k s) s‖ ^ 2 ∂μ ≤ ∫ s, ‖g (x k s)‖ ^ 2 ∂μ` and `0 < η k ≤ 1 / (2 * L)` (`0 < m ≤ L`),
the gradient margin dominates the noise variance, yielding
`∫ s, ‖x (k + 1) s - x_star‖ ^ 2 ∂μ ≤ (1 - m * η k) * ∫ s, ‖x k s - x_star‖ ^ 2 ∂μ`. -/
theorem sgd_norm_sub_sq_le_of_noise_le_grad {k : ℕ} (hf : StrongConvexOn univ m f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hstar : g x_star = 0) (hm : 0 < m) (hmL : m ≤ L)
    (hnoise : IsFilteredZeroMeanNoise μ 𝒢 x ε) (hx_mem : MemLp (fun s ↦ x k s - x_star) 2 μ)
    (hstep : ∀ s, x (k + 1) s = sgdStep (η k) (x k s) (g (x k s) + ε k (x k s) s))
    (hη_pos : 0 < η k) (hη_le : η k ≤ 1 / (2 * L))
    (hdom : ∫ s, ‖ε k (x k s) s‖ ^ 2 ∂μ ≤ ∫ s, ‖g (x k s)‖ ^ 2 ∂μ) :
    ∫ s, ‖x (k + 1) s - x_star‖ ^ 2 ∂μ ≤ (1 - m * η k) * ∫ s, ‖x k s - x_star‖ ^ 2 ∂μ := by
  have hL : 0 < L := hm.trans_le hmL
  have hint_le := sgd_expected_step_le hf hsmooth hstar hm.le hL hnoise hx_mem hstep hη_pos.le
  have hmargin_ge : η k ^ 2 ≤ η k / L - η k ^ 2 := by
    have h2 : 2 * η k ≤ 1 / L := by
      linarith [show 2 * (1 / (2 * L)) = 1 / L by have := hL.ne'; field_simp]
    linarith [mul_nonneg hη_pos.le (sub_nonneg.2 h2),
      show η k * (1 / L - 2 * η k) = η k / L - 2 * η k ^ 2 by ring]
  have hnoise_mul : η k ^ 2 * ∫ s, ‖ε k (x k s) s‖ ^ 2 ∂μ ≤
      (η k / L - η k ^ 2) * ∫ s, ‖g (x k s)‖ ^ 2 ∂μ :=
    (mul_le_mul_of_nonneg_left hdom (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hmargin_ge (integral_nonneg fun _ ↦ sq_nonneg _))
  linarith

end Complete
end StochasticSGD

section Witnesses

private lemma bool_eq_indicator_add {E : Type*} [AddCommMonoid E] (h : Bool → E) :
    h = ({true} : Set Bool).indicator (fun _ ↦ h true) +
      ({false} : Set Bool).indicator (fun _ ↦ h false) := by ext b; cases b <;> simp

private lemma stronglyMeasurable_top_bool {E : Type*} [NormedAddCommGroup E] (h : Bool → E) :
    StronglyMeasurable[⊤] h := by
  have ht : MeasurableSet[⊤] ({true} : Set Bool) := trivial
  have hf : MeasurableSet[⊤] ({false} : Set Bool) := trivial
  exact bool_eq_indicator_add h ▸ (stronglyMeasurable_const.indicator ht).add
    (stronglyMeasurable_const.indicator hf)

private lemma memLp_two_bool {E : Type*} [NormedAddCommGroup E]
    (μ : @Measure Bool ⊤) [IsFiniteMeasure μ] (h : Bool → E) : MemLp h 2 μ := by
  let : MeasurableSpace Bool := ⊤
  have ht : MeasurableSet ({true} : Set Bool) := trivial
  have hf : MeasurableSet ({false} : Set Bool) := trivial
  exact bool_eq_indicator_add h ▸ ((memLp_const (h true)).indicator ht.nullMeasurableSet).add
    ((memLp_const (h false)).indicator hf.nullMeasurableSet)

private lemma integral_rademacher_bool {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (h : Bool → F) :
    ∫ b, h b ∂((2⁻¹ : ℝ≥0∞) • (@Measure.dirac Bool ⊤ true + @Measure.dirac Bool ⊤ false)) =
      (2⁻¹ : ℝ) • (h true + h false) := by
  let : MeasurableSpace Bool := ⊤
  rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]; simp

/-- Negative non-tautology witness on any nontrivial real inner product space `E` and probability
space `(Ω, μ)`: for `g = id`, zero noise `ε = 0`, and over-large SGD stepsize `η = 3` from `v₀ ≠ 0`
(`x k s = (-2) ^ k • v₀`), `0 < ∫ s, ‖x 0 s‖ ^ 2 ∂μ` holds and `HasRobustConvergence` fails for
all `r, m_margin, n_noise : ℕ → ℝ`. -/
theorem exists_nontrivial_not_hasRobustConvergence {Ω E : Type*} [m0 : MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ (x : ℕ → Ω → E),
      (∀ k s, x (k + 1) s = sgdStep 3 (x k s) (x k s)) ∧ 0 < ∫ s, ‖x 0 s‖ ^ 2 ∂μ ∧
      ∀ r m_margin n_noise : ℕ → ℝ,
        ¬ HasRobustConvergence μ (Filtration.const ℕ m0 le_rfl) id x 0
          (fun k s ↦ ‖x k s‖ ^ 2) r m_margin n_noise := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let x : ℕ → Ω → E := fun k _ ↦ (-2 : ℝ) ^ k • v₀
  have hv_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv₀)
  have hstep : ∀ k s, x (k + 1) s = sgdStep 3 (x k s) (x k s) := fun k _ ↦ by
    simp only [x, sgdStep_apply, pow_succ, smul_smul]; rw [← sub_smul]; congr 1; ring
  refine ⟨x, hstep, by simpa [x] using hv_pos, fun r m_margin n_noise hrob ↦ ?_⟩
  have hle := hrob.energy_step_le 0
  have he1 : ∫ s, ‖x 1 s‖ ^ 2 ∂μ = 4 * ‖v₀‖ ^ 2 := by
    have hnorm : ∀ s : Ω, ‖x 1 s‖ ^ 2 = 4 * ‖v₀‖ ^ 2 := fun _ ↦ by
      simp only [x, pow_one, norm_smul, Real.norm_eq_abs, mul_pow]; norm_num
    simp [hnorm]
  rw [he1, show ∫ s, ‖x 0 s‖ ^ 2 ∂μ = ‖v₀‖ ^ 2 by simp [x],
    show ∫ s, ‖id (x 0 s)‖ ^ 2 ∂μ = ‖v₀‖ ^ 2 by simp [x],
    show ∫ s, ‖(0 : ℕ → E → Ω → E) 0 (x 0 s) s‖ ^ 2 ∂μ = 0 by simp] at hle
  nlinarith [hrob.rate_pos 0, hrob.margin_pos 0]

/-- Positive non-vacuity witness on any nontrivial real Hilbert space `E`: on the symmetric
Rademacher space `(Bool, (1/2) • (δ_true + δ_false))`, there exist a filtration `𝒢`, an adapted
SGD trajectory `x` on `f(z) = ‖z‖ ^ 2 / 2` (`g = id`) with stepsize `1 / 2`, and a filtered
zero-mean oracle `ε` with `0 < ∫ b, ‖x 0 b‖ ^ 2 ∂μ` and `0 < ∫ b, ‖ε 0 (x 0 b) b‖ ^ 2 ∂μ`
satisfying both `IsFilteredZeroMeanNoise` and `HasRobustConvergence`. -/
theorem exists_nontrivial_hasRobustConvergence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (μ : @Measure Bool ⊤) (_ : IsProbabilityMeasure μ)
      (𝒢 : Filtration ℕ (⊤ : MeasurableSpace Bool))
      (x : ℕ → Bool → E) (ε : ℕ → E → Bool → E),
      0 < ∫ b, ‖x 0 b‖ ^ 2 ∂μ ∧ 0 < ∫ b, ‖ε 0 (x 0 b) b‖ ^ 2 ∂μ ∧
      IsFilteredZeroMeanNoise μ 𝒢 x ε ∧
      HasRobustConvergence μ 𝒢 id x ε (fun k b ↦ ‖x k b‖ ^ 2)
        (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 4) := by
  let : MeasurableSpace Bool := ⊤
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
  have hμ_univ : μ univ = 2 * 2⁻¹ := by simp [μ, ← two_mul]
  have hprob : IsProbabilityMeasure μ :=
    ⟨hμ_univ.trans (ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top)⟩
  let 𝒢 : Filtration ℕ (⊤ : MeasurableSpace Bool) :=
    { seq := fun k ↦ match k with | 0 => ⊥ | _ + 1 => ⊤
      mono' := fun i j hij ↦ by
        cases i with
        | zero => exact bot_le
        | succ i' => cases j with
          | zero => exact absurd hij (Nat.not_succ_le_zero i')
          | succ _ => exact le_rfl
      le' := fun _ ↦ le_top }
  let ε : ℕ → E → Bool → E := fun k _ b ↦ match k with | 0 => if b then v₀ else -v₀ | _ + 1 => 0
  let x : ℕ → Bool → E := Nat.rec (fun _ ↦ v₀)
    (fun k xk b ↦ sgdStep (1 / 2) (xk b) (xk b + ε k (xk b) b))
  have hv_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv₀)
  have hx0_pos : 0 < ∫ b, ‖x 0 b‖ ^ 2 ∂μ := by
    rw [integral_rademacher_bool]; change 0 < (2⁻¹ : ℝ) * (‖v₀‖ ^ 2 + ‖v₀‖ ^ 2); linarith
  have hε0_pos : 0 < ∫ b, ‖ε 0 (x 0 b) b‖ ^ 2 ∂μ := by
    rw [integral_rademacher_bool]; change 0 < (2⁻¹ : ℝ) * (‖v₀‖ ^ 2 + ‖-v₀‖ ^ 2)
    rw [norm_neg]; linarith
  have hnoise : IsFilteredZeroMeanNoise μ 𝒢 x ε := fun k ↦ by
    cases k with
    | zero =>
      refine ⟨stronglyMeasurable_const, stronglyMeasurable_top_bool _, memLp_two_bool μ _, ?_⟩
      change μ[fun b : Bool ↦ if b then v₀ else -v₀ | ⊥] =ᵐ[μ] 0
      rw [condExp_bot, integral_rademacher_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false, add_neg_cancel, smul_zero]; rfl
    | succ k' =>
      refine ⟨stronglyMeasurable_top_bool _, stronglyMeasurable_zero, MemLp.zero, ?_⟩
      change μ[(0 : Bool → E) | 𝒢 (k' + 1)] =ᵐ[μ] 0; rw [condExp_zero]
  have hf_sc : StrongConvexOn univ 1 (fun z : E ↦ ‖z‖ ^ 2 / 2) :=
    (show (fun z : E ↦ ‖z‖ ^ 2 / 2) = fun z : E ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 by ext z; ring) ▸
      strongConvexOn_half_mul_norm_sq 1
  have hrob := sgd_hasRobustConvergence (μ := μ) (𝒢 := 𝒢) (m := 1) (L := 1)
    (f := fun z : E ↦ ‖z‖ ^ 2 / 2) (g := id) (x_star := 0) (x := x) (ε := ε)
    (η := fun _ ↦ 1 / 2) hf_sc TauCeti.hasLipschitzGrad_half_norm_sq rfl
    zero_lt_one le_rfl hnoise (memLp_two_bool μ _) (fun _ _ ↦ rfl)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩)
  rw [show (fun (k : ℕ) (b : Bool) ↦ ‖x k b - (0 : E)‖ ^ 2) = fun k b ↦ ‖x k b‖ ^ 2 by ext; simp,
    show (fun _ : ℕ ↦ (1 : ℝ) * (1 / 2)) = fun _ ↦ 1 / 2 by ext; norm_num,
    show (fun _ : ℕ ↦ (1 : ℝ) / 2 / 1 - (1 / 2) ^ 2) = fun _ ↦ 1 / 4 by ext; norm_num,
    show (fun _ : ℕ ↦ ((1 : ℝ) / 2) ^ 2) = fun _ ↦ 1 / 4 by ext; norm_num] at hrob
  exact ⟨μ, hprob, 𝒢, x, ε, hx0_pos, hε0_pos, hnoise, hrob⟩

end Witnesses
end SGD
end Papers.arxiv_2006_06782
end
